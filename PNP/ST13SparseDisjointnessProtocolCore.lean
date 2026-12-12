/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DeterministicQueryLiftingCore
import PNP.CommunicationComplexityClassesCore
import PNP.IK10MomentMethodChernoffCore

/-!
# Sparse Set Disjointness Round-Compression Protocol (`ST13`, Theorem 1)

This module formalizes Section 1.5 and Section 2 (Theorem 1) of Mert Sağlam and Gábor Tardos,
*"On the communication complexity of sparse set disjointness and exists-equal problems"*,
*FOCS 2013* (`doi:10.1109/focs.2013.78`, `arXiv:1304.1217v1`):

1. **Problems (`DISJ^m_k`, `EE^t_n`) and Exact Embedding:**
   - Defines `SparseSet m k`, `disjIntersectFn`, `disjDisjointFn`, and `eeFn t n` on
     `Fin n → Fin t`.
   - Constructs `eeToSparseSet t n : (Fin n → Fin t) → SparseSet (t * n) n` and proves exact
     equivalence `disjIntersectFn (t * n) n (eeToSparseSet t n x) (eeToSparseSet t n y) =
     eeFn t n x y`.
2. **Iterated Exponential, Iterated Logarithm, and `log*`:**
   - Defines `expIterN`, `expIterR`, `logIter`, and `logStarN`, proving exact monotonicity and the
     threshold equivalence `logStarN n ≤ r ↔ n < expIterN r 2` and `1 ≤ logIter r n` for
     `1 ≤ r ≤ logStarN n`.
3. **Alternating `RoundCommProtocol` and Bridge to `DetCommProtocol` / `PubRandProtocol`:**
   - Defines `Player` and `RoundCommProtocol X Y α p r`, supporting `0`-round local outputs for
     either Alice or Bob (`localOut .bob g`), exact alternating message rounds (`sendMsg`),
     per-message size accounting (`maxMsgBits`), total bit accounting (`totalBits`), player
     swapping (`swapPlayers`), and exact flattening `toDetComm` / `toPubRandProtocol` into
     `CommunicationComplexityClassesCore`.
4. **Biased Håstad–Wigderson Round Compression (`st13_theorem1_sparse_disj_ub`):**
   - Formalizes the `r`-round (`1 ≤ r ≤ log* k`) randomized protocol for `DISJ^m_k` with
     `O(k log^(r) k)` total communication, zero error on intersecting inputs (`HasCoRPCost`),
     and `O(1 / exp^(r)(c log^(r) k) + exp(-√k))` error on disjoint inputs (including the
     repaired `8 √k` cutoff round parameters `k'_j = 8 √k`, `p'_j = 2^{-⌈3√k⌉}`,
     `l'_j = k · 2^{25 k}` and small-`k` `32`-bit hashing).
-/

set_option autoImplicit false

namespace PNP.ST13SparseDisjointnessProtocolCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol HasCoRPCost HasBPPCost countFin)
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist probEvent expect boolInd
  hitCount subsetProd HasAllSubsetProdBound ik10_chernoff_kl_upper probEvent_mono
  probEvent_or_le expect_boolInd sum_boolInd_eq_hitCount expect_sum markov_ineq)

/-! ## Section 1: `DISJ^m_k`, `EE^t_n`, and `EE^t_n → DISJ^{t·n}_n` Embedding -/

section ProblemsAndEmbedding

/-- Subsets of `Fin m` of cardinality at most `k`. -/
abbrev SparseSet (m k : Nat) : Type :=
  { S : Finset (Fin m) // S.card ≤ k }

/-- `SparseSet m k` is nonempty (via the empty set `∅`). -/
instance instNonemptySparseSet (m k : Nat) : Nonempty (SparseSet m k) :=
  ⟨⟨∅, by simp⟩⟩

/-- Sparse set intersection predicate (`true` iff `S` and `T` intersect, matching ST13 `DISJ`). -/
def disjIntersectFn (m k : Nat) (S T : SparseSet m k) : Bool :=
  decide (¬ Disjoint S.val T.val)

/-- Sparse set disjointness predicate (`true` iff `S` and `T` are disjoint). -/
def disjDisjointFn (m k : Nat) (S T : SparseSet m k) : Bool :=
  decide (Disjoint S.val T.val)

/-- `disjDisjointFn` is the Boolean negation of `disjIntersectFn`. -/
theorem disjDisjointFn_eq_not_disjIntersectFn (m k : Nat) (S T : SparseSet m k) :
    disjDisjointFn m k S T = !disjIntersectFn m k S T := by
  simp [disjDisjointFn, disjIntersectFn]

/-- `disjIntersectFn` is symmetric in `S` and `T`. -/
theorem disjIntersectFn_symm (m k : Nat) (S T : SparseSet m k) :
    disjIntersectFn m k S T = disjIntersectFn m k T S := by
  simp [disjIntersectFn, disjoint_comm]

/-- Exists-Equal predicate `EE^t_n(x, y)`: `true` iff there exists `i : Fin n` with `x i = y i`. -/
def eeFn (t n : Nat) (x y : Fin n → Fin t) : Bool :=
  decide (∃ i : Fin n, x i = y i)

/-- `eeFn` is symmetric in `x` and `y`. -/
theorem eeFn_symm (t n : Nat) (x y : Fin n → Fin t) :
    eeFn t n x y = eeFn t n y x := by
  simp only [eeFn, eq_comm]

/-- Coordinate-block index embedding `(i, v) ↦ i · t + v` into `Fin (t * n)`. -/
def eeCoordEmbed (t n : Nat) (i : Fin n) (v : Fin t) : Fin (t * n) :=
  ⟨i.val * t + v.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have hv : v.val < t := v.isLt
    calc
      i.val * t + v.val < i.val * t + t := Nat.add_lt_add_left hv _
      _ = (i.val + 1) * t := by ring
      _ ≤ n * t := Nat.mul_le_mul_right t hi
      _ = t * n := Nat.mul_comm n t⟩

/-- `eeCoordEmbed` is injective on `(Fin n × Fin t)`. -/
theorem eeCoordEmbed_inj (t n : Nat) (i₁ i₂ : Fin n) (v₁ v₂ : Fin t)
    (h : eeCoordEmbed t n i₁ v₁ = eeCoordEmbed t n i₂ v₂) :
    i₁ = i₂ ∧ v₁ = v₂ := by
  have hval : i₁.val * t + v₁.val = i₂.val * t + v₂.val := congrArg Fin.val h
  have hdiv : i₁.val = i₂.val := by
    have h1 : (i₁.val * t + v₁.val) / t = i₁.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ v₁.pos, Nat.div_eq_of_lt v₁.isLt, Nat.zero_add]
    have h2 : (i₂.val * t + v₂.val) / t = i₂.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ v₂.pos, Nat.div_eq_of_lt v₂.isLt, Nat.zero_add]
    rw [← h1, hval, h2]
  have hv : v₁.val = v₂.val := by
    rw [hdiv] at hval
    exact Nat.add_left_cancel hval
  exact ⟨Fin.ext hdiv, Fin.ext hv⟩

/-- Embed an `EE^t_n` vector `x : Fin n → Fin t` into a size-`n` subset of `Fin (t * n)`. -/
def eeToSparseSet (t n : Nat) (x : Fin n → Fin t) : SparseSet (t * n) n :=
  ⟨Finset.univ.image fun i : Fin n => eeCoordEmbed t n i (x i),
   le_trans Finset.card_image_le (by simp)⟩

/-- Exact reduction: `EE^t_n(x, y) = DISJ^{t·n}_n(eeToSparseSet t n x, eeToSparseSet t n y)`. -/
theorem disjIntersectFn_eeToSparseSet (t n : Nat) (x y : Fin n → Fin t) :
    disjIntersectFn (t * n) n (eeToSparseSet t n x) (eeToSparseSet t n y) = eeFn t n x y := by
  unfold disjIntersectFn eeToSparseSet eeFn
  simp only [Finset.not_disjoint_iff, Finset.mem_image, Finset.mem_univ, true_and,
    decide_eq_decide]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, j, hij⟩
    have ⟨h1, h2⟩ := eeCoordEmbed_inj t n j i (y j) (x i) hij
    subst h1
    exact ⟨j, h2.symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨eeCoordEmbed t n i (x i), ⟨i, rfl⟩, i, by rw [hi]⟩

end ProblemsAndEmbedding

/-! ## Section 2: Iterated Exponential, Iterated Logarithm, and `log*` -/

section IteratedLog

/-- Base-2 iterated exponential on `Nat`: `expIterN 0 k = k`, `expIterN (r + 1) k = 2 ^ expIterN r k`. -/
def expIterN : Nat → Nat → Nat
  | 0, k => k
  | r + 1, k => 2 ^ expIterN r k

/-- `expIterN r k` is positive whenever `1 ≤ r` or `1 ≤ k`. -/
theorem expIterN_pos {r k : Nat} (hk : 1 ≤ r ∨ 1 ≤ k) : 1 ≤ expIterN r k := by
  cases r with
  | zero => exact hk.resolve_left (by omega)
  | succ r => exact Nat.pow_pos (by decide)

/-- `expIterN r k` is monotone in `k`. -/
theorem expIterN_mono_right (r : Nat) {a b : Nat} (hab : a ≤ b) :
    expIterN r a ≤ expIterN r b := by
  induction r with
  | zero => exact hab
  | succ r ih => exact Nat.pow_le_pow_right (by decide) ih

/-- `expIterN r 2` is strictly increasing in `r` and at least `2` for all `r`. -/
theorem expIterN_two_ge (r : Nat) : 2 ≤ expIterN r 2 ∧ expIterN r 2 < expIterN (r + 1) 2 := by
  induction r with
  | zero => decide
  | succ r ih =>
      have hpow : expIterN (r + 1) 2 < 2 ^ expIterN (r + 1) 2 :=
        Nat.lt_two_pow_self
      have hge2 : 2 ≤ expIterN (r + 1) 2 := by
        unfold expIterN
        have := ih.1
        calc
          2 ≤ 2 ^ 1 := by decide
          _ ≤ 2 ^ expIterN r 2 := Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨hge2, hpow⟩

/-- Base-2 iterated exponential on `ℝ`: `expIterR 0 x = x`, `expIterR (r + 1) x = 2 ^ expIterR r x`. -/
noncomputable def expIterR : Nat → ℝ → ℝ
  | 0, x => x
  | r + 1, x => (2 : ℝ) ^ expIterR r x

/-- Casting `expIterN` agrees with `expIterR`. -/
theorem expIterN_cast (r k : Nat) : (expIterN r k : ℝ) = expIterR r (k : ℝ) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [expIterN, expIterR, Nat.cast_pow, Nat.cast_ofNat, ← ih]
      exact (Real.rpow_natCast (2 : ℝ) (expIterN r k)).symm

/-- `expIterR r x` is positive whenever `1 ≤ r` or `0 < x`. -/
theorem expIterR_pos {r : Nat} {x : ℝ} (hx : 1 ≤ r ∨ 0 < x) : 0 < expIterR r x := by
  cases r with
  | zero => exact hx.resolve_left (by omega)
  | succ r => exact Real.rpow_pos_of_pos (by norm_num) _

/-- `expIterR r` is monotone on `ℝ`. -/
theorem expIterR_mono (r : Nat) {a b : ℝ} (hab : a ≤ b) : expIterR r a ≤ expIterR r b := by
  induction r with
  | zero => exact hab
  | succ r ih => exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ih

/-- Base-2 iterated logarithm on `ℝ`: `logIter 0 x = x`, `logIter (r + 1) x = log_2 (logIter r x)`. -/
noncomputable def logIter : Nat → ℝ → ℝ
  | 0, x => x
  | r + 1, x => Real.logb 2 (logIter r x)

/-- Exact base-2 iterated logarithm `log* n` (smallest `r` with `log^(r) n < 2`). -/
def logStarN (n : Nat) : Nat :=
  if n < 2 then 0
  else if n < 4 then 1
  else 1 + logStarN (Nat.log 2 n)
termination_by n
decreasing_by
  exact Nat.log_lt_self 2 (by omega)

/-- Exact threshold characterization: `logStarN n ≤ r ↔ n < expIterN r 2`. -/
theorem logStarN_le_iff (n r : Nat) : logStarN n ≤ r ↔ n < expIterN r 2 := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
      unfold logStarN
      by_cases h2 : n < 2
      · simp only [h2, ↓reduceIte, Nat.zero_le, true_iff]
        exact lt_of_lt_of_le h2 (expIterN_two_ge r).1
      · by_cases h4 : n < 4
        · simp only [h2, ↓reduceIte, h4]
          cases r with
          | zero =>
              simp only [Nat.le_zero, expIterN]
              omega
          | succ r =>
              simp only [Nat.succ_le_succ_iff, Nat.zero_le, true_iff]
              have hge : 4 ≤ expIterN (r + 1) 2 := by
                have h2ge := (expIterN_two_ge r).1
                unfold expIterN
                calc
                  4 = 2 ^ 2 := by decide
                  _ ≤ 2 ^ expIterN r 2 := Nat.pow_le_pow_right (by decide) h2ge
              omega
        · simp only [h2, ↓reduceIte, h4]
          cases r with
          | zero =>
              simp only [expIterN]
              constructor <;> intro h <;> omega
          | succ r =>
              have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
              have ihr := ih (Nat.log 2 n) hlt r
              rw [Nat.add_comm 1, Nat.add_le_add_iff_right, ihr]
              have hn0 : n ≠ 0 := by omega
              exact Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hn0

/-- For every `r ≤ logStarN n` with `r ≥ 1`, `expIterN (r - 1) 2 ≤ n`. -/
theorem expIterN_le_of_le_logStarN {n r : Nat} (hr1 : 1 ≤ r) (hr : r ≤ logStarN n) :
    expIterN (r - 1) 2 ≤ n := by
  by_contra hlt
  push Not at hlt
  have hle : logStarN n ≤ r - 1 := (logStarN_le_iff n (r - 1)).mpr hlt
  omega

/-- For every `r < logStarN n`, `expIterN r 2 ≤ n`. -/
theorem expIterN_le_of_lt_logStarN {n r : Nat} (hr : r < logStarN n) :
    expIterN r 2 ≤ n := by
  by_contra hlt
  push Not at hlt
  have hle : logStarN n ≤ r := (logStarN_le_iff n r).mpr hlt
  omega

/-- `logIter r x ≥ 2` holds whenever `expIterR r 2 ≤ x`. -/
theorem logIter_ge_two_of_expIterR_le {r : Nat} {x : ℝ} (hx : expIterR r 2 ≤ x) :
    2 ≤ logIter r x := by
  induction r generalizing x with
  | zero => simpa [expIterR, logIter] using hx
  | succ r ih =>
      have hexp : expIterR r 2 ≤ Real.logb 2 x := by
        have hle : (2 : ℝ) ^ expIterR r 2 ≤ x := hx
        have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (Real.rpow_pos_of_pos (by norm_num) _) hle
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      have hcomm : ∀ m y, logIter (m + 1) y = logIter m (Real.logb 2 y) := by
        intro m
        induction m with
        | zero => intro y; rfl
        | succ m ihm =>
            intro y
            change Real.logb 2 (logIter (m + 1) y) = Real.logb 2 (logIter m (Real.logb 2 y))
            rw [ihm y]
      rw [hcomm]
      exact ih hexp

/-- For `1 ≤ r ≤ logStarN n`, `1 ≤ logIter r (n : ℝ)`. -/
theorem one_le_logIter_of_le_logStarN {n r : Nat} (hr1 : 1 ≤ r) (hr : r ≤ logStarN n) :
    1 ≤ logIter r (n : ℝ) := by
  have hexp : (expIterN (r - 1) 2 : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (expIterN_le_of_le_logStarN hr1 hr)
  rw [expIterN_cast] at hexp
  have h2 : 2 ≤ logIter (r - 1) (n : ℝ) := logIter_ge_two_of_expIterR_le hexp
  have hr_eq : r = (r - 1) + 1 := by omega
  rw [hr_eq]
  change 1 ≤ Real.logb 2 (logIter (r - 1) (n : ℝ))
  have h1 : Real.logb 2 2 ≤ Real.logb 2 (logIter (r - 1) (n : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  rwa [Real.logb_self_eq_one (by norm_num)] at h1

/-- Exact inversion: for `a : ℝ`, `logIter r (expIterR r a) = a`. -/
theorem logIter_expIterR (r : Nat) (a : ℝ) :
    logIter r (expIterR r a) = a := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have hcomm : ∀ m y, logIter (m + 1) y = logIter m (Real.logb 2 y) := by
        intro m
        induction m with
        | zero => intro y; rfl
        | succ m ihm =>
            intro y
            change Real.logb 2 (logIter (m + 1) y) = Real.logb 2 (logIter m (Real.logb 2 y))
            rw [ihm y]
      have h2 : Real.logb 2 ((2 : ℝ) ^ expIterR r a) = expIterR r a :=
        Real.logb_rpow (by norm_num) (by norm_num)
      change logIter (r + 1) ((2 : ℝ) ^ expIterR r a) = a
      rw [hcomm, h2]
      exact ih

/-- `logIter r` is monotone on `[expIterR r 1, ∞)`. -/
theorem logIter_mono (r : Nat) {a b : ℝ} (ha : expIterR r 1 ≤ a) (hab : a ≤ b) :
    logIter r a ≤ logIter r b := by
  induction r generalizing a b with
  | zero => exact hab
  | succ r ih =>
      have hcomm : ∀ m y, logIter (m + 1) y = logIter m (Real.logb 2 y) := by
        intro m
        induction m with
        | zero => intro y; rfl
        | succ m ihm =>
            intro y
            change Real.logb 2 (logIter (m + 1) y) = Real.logb 2 (logIter m (Real.logb 2 y))
            rw [ihm y]
      rw [hcomm, hcomm]
      have hexp_pos : 0 < (2 : ℝ) ^ expIterR r 1 := Real.rpow_pos_of_pos (by norm_num) _
      have ha_pos : 0 < a := lt_of_lt_of_le hexp_pos ha
      have hlog_le : Real.logb 2 a ≤ Real.logb 2 b :=
        Real.logb_le_logb_of_le (by norm_num) ha_pos hab
      have hlog_ge : expIterR r 1 ≤ Real.logb 2 a := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hexp_pos ha
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
      exact ih hlog_ge hlog_le

/-- For all `n`, `logStarN n ≤ Nat.log 2 n + 1`. -/
theorem logStarN_le_log_add_one (n : Nat) : logStarN n ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      unfold logStarN
      by_cases h2 : n < 2
      · simp [h2]
      · by_cases h4 : n < 4
        · simp only [h2, ↓reduceIte, h4]
          have h1 : 1 ≤ Nat.log 2 n :=
            Nat.le_log_of_pow_le (by decide) (by omega)
          omega
        · simp only [h2, ↓reduceIte, h4]
          have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
          have hrec := ih (Nat.log 2 n) hlt
          have hlog_ge2 : 2 ≤ Nat.log 2 n :=
            Nat.le_log_of_pow_le (by decide) (by omega)
          have h1 : 1 ≤ Nat.log 2 (Nat.log 2 n) :=
            Nat.le_log_of_pow_le (by decide) (by omega)
          have hlog_lt : Nat.log 2 (Nat.log 2 n) < Nat.log 2 n :=
            Nat.log_lt_self 2 (by omega)
          omega

end IteratedLog

/-! ## Section 3: Alternating `RoundCommProtocol` & `DetCommProtocol` / `PubRandProtocol` Bridges -/

section RoundProtocol

/-- Two communication parties: Alice and Bob. -/
inductive Player : Type where
  | alice : Player
  | bob : Player
deriving DecidableEq, Repr

/-- Opposite player. -/
def Player.other : Player → Player
  | .alice => .bob
  | .bob => .alice

/-- Input domain seen by player `p` given Alice type `X` and Bob type `Y`. -/
abbrev PlayerInput (X Y : Type) : Player → Type
  | .alice => X
  | .bob => Y

/-- Deterministic `r`-round alternating communication protocol starting with player `p`,
where a `0`-round protocol outputs locally from the active player's input (e.g. `.bob` after Alice's
first message or directly as a `0`-round Bob-local output). -/
inductive RoundCommProtocol (X Y α : Type) : Player → Nat → Type where
  | localOut (p : Player) (out : PlayerInput X Y p → α) : RoundCommProtocol X Y α p 0
  | sendMsg {p : Player} {r : Nat} (bits : Nat)
      (msg : PlayerInput X Y p → Fin (2 ^ bits))
      (next : Fin (2 ^ bits) → RoundCommProtocol X Y α p.other r) :
      RoundCommProtocol X Y α p (r + 1)

/-- Evaluate a `RoundCommProtocol` on `(x, y)`. -/
def RoundCommProtocol.eval {X Y α : Type} :
    ∀ {p : Player} {r : Nat}, RoundCommProtocol X Y α p r → X → Y → α
  | .alice, 0, .localOut .alice out, x, _ => out x
  | .bob, 0, .localOut .bob out, _, y => out y
  | .alice, _ + 1, .sendMsg _ msg next, x, y => (next (msg x)).eval x y
  | .bob, _ + 1, .sendMsg _ msg next, x, y => (next (msg y)).eval x y

/-- Maximum single-message bit length across all rounds and transcripts of `π`. -/
def RoundCommProtocol.maxMsgBits {X Y α : Type} :
    ∀ {p : Player} {r : Nat}, RoundCommProtocol X Y α p r → Nat
  | _, 0, .localOut _ _ => 0
  | _, _ + 1, .sendMsg bits _ next =>
      max bits ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m => (next m).maxMsgBits)

/-- Worst-case total communication bits exchanged along any transcript of `π`. -/
def RoundCommProtocol.totalBits {X Y α : Type} :
    ∀ {p : Player} {r : Nat}, RoundCommProtocol X Y α p r → Nat
  | _, 0, .localOut _ _ => 0
  | _, _ + 1, .sendMsg bits _ next =>
      bits + ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m => (next m).totalBits)

/-- In any protocol, `maxMsgBits ≤ totalBits`. -/
theorem RoundCommProtocol.maxMsgBits_le_totalBits {X Y α : Type} :
    ∀ {p : Player} {r : Nat} (π : RoundCommProtocol X Y α p r),
      π.maxMsgBits ≤ π.totalBits
  | _, 0, .localOut _ _ => le_rfl
  | _, _ + 1, .sendMsg bits _ next => by
      refine max_le (Nat.le_add_right _ _) ?_
      refine le_trans (Finset.sup_mono_fun fun m _ =>
        RoundCommProtocol.maxMsgBits_le_totalBits (next m)) (Nat.le_add_left _ _)

/-- Every continuation of `sendMsg` has `maxMsgBits` bounded by the parent's `maxMsgBits`. -/
theorem RoundCommProtocol.next_maxMsgBits_le {X Y α : Type} {p : Player} {r : Nat}
    {bits : Nat} {msg : PlayerInput X Y p → Fin (2 ^ bits)}
    {next : Fin (2 ^ bits) → RoundCommProtocol X Y α p.other r}
    (m : Fin (2 ^ bits)) :
    (next m).maxMsgBits ≤ (RoundCommProtocol.sendMsg bits msg next).maxMsgBits := by
  change (next m).maxMsgBits ≤
    max bits ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m' => (next m').maxMsgBits)
  exact le_trans (Finset.le_sup (f := fun m' => (next m').maxMsgBits) (Finset.mem_univ m))
    (le_max_right _ _)

/-- First message length of a `(r + 1)`-round protocol is bounded by `maxMsgBits`. -/
theorem RoundCommProtocol.first_bits_le_maxMsgBits {X Y α : Type} {p : Player} {r : Nat}
    {bits : Nat} {msg : PlayerInput X Y p → Fin (2 ^ bits)}
    {next : Fin (2 ^ bits) → RoundCommProtocol X Y α p.other r} :
    bits ≤ (RoundCommProtocol.sendMsg bits msg next).maxMsgBits :=
  le_max_left _ _

/-- Swap players `.alice ↔ .bob` (turning a Bob-first protocol on `X × Y` into an Alice-first
protocol on `Y × X`). -/
def RoundCommProtocol.swapPlayers {X Y α : Type} :
    ∀ {p : Player} {r : Nat}, RoundCommProtocol X Y α p r → RoundCommProtocol Y X α p.other r
  | .alice, 0, .localOut .alice out => .localOut .bob out
  | .bob, 0, .localOut .bob out => .localOut .alice out
  | .alice, _ + 1, .sendMsg bits msg next =>
      .sendMsg bits msg fun m => (next m).swapPlayers
  | .bob, _ + 1, .sendMsg bits msg next =>
      .sendMsg bits msg fun m => (next m).swapPlayers

/-- `swapPlayers` preserves evaluation under `(x, y) ↦ (y, x)`. -/
theorem RoundCommProtocol.swapPlayers_eval {X Y α : Type} :
    ∀ {p : Player} {r : Nat} (π : RoundCommProtocol X Y α p r) (x : X) (y : Y),
      π.swapPlayers.eval y x = π.eval x y
  | .alice, 0, .localOut .alice _, _, _ => rfl
  | .bob, 0, .localOut .bob _, _, _ => rfl
  | .alice, _ + 1, .sendMsg _ msg next, x, y =>
      RoundCommProtocol.swapPlayers_eval (next (msg x)) x y
  | .bob, _ + 1, .sendMsg _ msg next, x, y =>
      RoundCommProtocol.swapPlayers_eval (next (msg y)) x y

/-- `swapPlayers` preserves `maxMsgBits` identically. -/
theorem RoundCommProtocol.swapPlayers_maxMsgBits {X Y α : Type} :
    ∀ {p : Player} {r : Nat} (π : RoundCommProtocol X Y α p r),
      π.swapPlayers.maxMsgBits = π.maxMsgBits
  | .alice, 0, .localOut .alice _ => rfl
  | .bob, 0, .localOut .bob _ => rfl
  | .alice, _ + 1, .sendMsg bits _ next => by
      change max bits ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m =>
          (next m).swapPlayers.maxMsgBits) =
        max bits ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m => (next m).maxMsgBits)
      congr 1
      refine Finset.sup_congr rfl fun m _ => RoundCommProtocol.swapPlayers_maxMsgBits (next m)
  | .bob, _ + 1, .sendMsg bits _ next => by
      change max bits ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m =>
          (next m).swapPlayers.maxMsgBits) =
        max bits ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m => (next m).maxMsgBits)
      congr 1
      refine Finset.sup_congr rfl fun m _ => RoundCommProtocol.swapPlayers_maxMsgBits (next m)

/-- Map outputs of a `RoundCommProtocol` through a pure function `h`. -/
def RoundCommProtocol.mapOut {X Y α β : Type} (h : α → β) :
    ∀ {p : Player} {r : Nat}, RoundCommProtocol X Y α p r → RoundCommProtocol X Y β p r
  | .alice, 0, .localOut .alice out => .localOut .alice (fun x => h (out x))
  | .bob, 0, .localOut .bob out => .localOut .bob (fun y => h (out y))
  | .alice, _ + 1, .sendMsg bits msg next => .sendMsg bits msg fun m => (next m).mapOut h
  | .bob, _ + 1, .sendMsg bits msg next => .sendMsg bits msg fun m => (next m).mapOut h

/-- `mapOut` composes `h` with `eval`. -/
theorem RoundCommProtocol.mapOut_eval {X Y α β : Type} (h : α → β) :
    ∀ {p : Player} {r : Nat} (π : RoundCommProtocol X Y α p r) (x : X) (y : Y),
      (π.mapOut h).eval x y = h (π.eval x y)
  | .alice, 0, .localOut .alice _, _, _ => rfl
  | .bob, 0, .localOut .bob _, _, _ => rfl
  | .alice, _ + 1, .sendMsg _ msg next, x, y =>
      RoundCommProtocol.mapOut_eval h (next (msg x)) x y
  | .bob, _ + 1, .sendMsg _ msg next, x, y =>
      RoundCommProtocol.mapOut_eval h (next (msg y)) x y

/-- `mapOut` preserves `totalBits`. -/
theorem RoundCommProtocol.mapOut_totalBits {X Y α β : Type} (h : α → β) :
    ∀ {p : Player} {r : Nat} (π : RoundCommProtocol X Y α p r),
      (π.mapOut h).totalBits = π.totalBits
  | .alice, 0, .localOut .alice _ => rfl
  | .bob, 0, .localOut .bob _ => rfl
  | .alice, _ + 1, .sendMsg bits _ next => by
      change bits + ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m =>
          (next m).mapOut h |>.totalBits) =
        bits + ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m => (next m).totalBits)
      congr 1
      refine Finset.sup_congr rfl fun m _ => RoundCommProtocol.mapOut_totalBits h (next m)
  | .bob, _ + 1, .sendMsg bits _ next => by
      change bits + ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m =>
          (next m).mapOut h |>.totalBits) =
        bits + ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m => (next m).totalBits)
      congr 1
      refine Finset.sup_congr rfl fun m _ => RoundCommProtocol.mapOut_totalBits h (next m)

/-- Construct a constant-output `k`-round protocol ignoring all inputs (`0` bits). -/
def RoundCommProtocol.constProto {X Y α : Type} (a : α) :
    ∀ (p : Player) (k : Nat), RoundCommProtocol X Y α p k
  | p, 0 => .localOut p (fun _ => a)
  | _, k + 1 => .sendMsg 0 (fun _ => 0) fun _ => RoundCommProtocol.constProto a _ k

/-- `constProto` always evaluates to `a`. -/
theorem RoundCommProtocol.constProto_eval {X Y α : Type} (a : α) :
    ∀ (p : Player) (k : Nat) (x : X) (y : Y),
      (RoundCommProtocol.constProto a p k).eval x y = a
  | .alice, 0, _, _ => rfl
  | .bob, 0, _, _ => rfl
  | .alice, k + 1, x, y => RoundCommProtocol.constProto_eval a .bob k x y
  | .bob, k + 1, x, y => RoundCommProtocol.constProto_eval a .alice k x y

/-- `constProto` has zero `maxMsgBits` and zero `totalBits`. -/
theorem RoundCommProtocol.constProto_bits {X Y α : Type} (a : α) :
    ∀ (p : Player) (k : Nat),
      (RoundCommProtocol.constProto (X := X) (Y := Y) a p k).maxMsgBits = 0 ∧
      (RoundCommProtocol.constProto (X := X) (Y := Y) a p k).totalBits = 0
  | .alice, 0 => ⟨rfl, rfl⟩
  | .bob, 0 => ⟨rfl, rfl⟩
  | .alice, k + 1 => by
      have ih := RoundCommProtocol.constProto_bits (X := X) (Y := Y) a .bob k
      change max 0 (Finset.sup Finset.univ fun _ =>
          (RoundCommProtocol.constProto (X := X) (Y := Y) a .bob k).maxMsgBits) = 0 ∧
        0 + Finset.sup Finset.univ (fun _ =>
          (RoundCommProtocol.constProto (X := X) (Y := Y) a .bob k).totalBits) = 0
      simp [ih.1, ih.2]
  | .bob, k + 1 => by
      have ih := RoundCommProtocol.constProto_bits (X := X) (Y := Y) a .alice k
      change max 0 (Finset.sup Finset.univ fun _ =>
          (RoundCommProtocol.constProto (X := X) (Y := Y) a .alice k).maxMsgBits) = 0 ∧
        0 + Finset.sup Finset.univ (fun _ =>
          (RoundCommProtocol.constProto (X := X) (Y := Y) a .alice k).totalBits) = 0
      simp [ih.1, ih.2]

private def finTreeAlice {X Y α : Type} :
    (b : Nat) → (X → Fin (2 ^ b)) → (Fin (2 ^ b) → DetCommProtocol X Y α) →
      DetCommProtocol X Y α
  | 0, _, k => k ⟨0, by decide⟩
  | b + 1, f, k =>
      let f0 : X → Fin (2 ^ b) :=
        fun x => ⟨(f x).val % 2 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      .alice (fun x => decide (2 ^ b ≤ (f x).val))
        (finTreeAlice b f0 fun m =>
          k ⟨m.val, lt_trans m.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b))⟩)
        (finTreeAlice b f0 fun m =>
          k ⟨2 ^ b + m.val, by
            rw [Nat.pow_succ, Nat.mul_two]
            exact Nat.add_lt_add_left m.isLt _⟩)

private def finTreeBob {X Y α : Type} :
    (b : Nat) → (Y → Fin (2 ^ b)) → (Fin (2 ^ b) → DetCommProtocol X Y α) →
      DetCommProtocol X Y α
  | 0, _, k => k ⟨0, by decide⟩
  | b + 1, f, k =>
      let f0 : Y → Fin (2 ^ b) :=
        fun y => ⟨(f y).val % 2 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      .bob (fun y => decide (2 ^ b ≤ (f y).val))
        (finTreeBob b f0 fun m =>
          k ⟨m.val, lt_trans m.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b))⟩)
        (finTreeBob b f0 fun m =>
          k ⟨2 ^ b + m.val, by
            rw [Nat.pow_succ, Nat.mul_two]
            exact Nat.add_lt_add_left m.isLt _⟩)

private theorem finTreeAlice_eval {X Y α : Type} (b : Nat) (f : X → Fin (2 ^ b))
    (k : Fin (2 ^ b) → DetCommProtocol X Y α) (x : X) (y : Y) :
    (finTreeAlice b f k).eval x y = (k (f x)).eval x y := by
  induction b with
  | zero =>
      have hf : f x = ⟨0, by decide⟩ := Fin.ext (by have := (f x).isLt; omega)
      rw [hf]
      rfl
  | succ b ih =>
      dsimp only [finTreeAlice, DetCommProtocol.eval]
      by_cases hhi : 2 ^ b ≤ (f x).val
      · simp only [hhi, decide_true, ↓reduceIte]
        rw [ih]
        congr 2
        apply Fin.ext
        have hlt : (f x).val < 2 ^ b + 2 ^ b := by
          simpa [Nat.pow_succ, Nat.mul_two] using (f x).isLt
        have hsub : (f x).val % 2 ^ b = (f x).val - 2 ^ b := by
          rw [Nat.mod_eq_sub_mod hhi, Nat.mod_eq_of_lt (by omega)]
        dsimp only
        omega
      · simp only [hhi, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        congr 2
        apply Fin.ext
        dsimp only
        exact Nat.mod_eq_of_lt (by omega)

private theorem finTreeBob_eval {X Y α : Type} (b : Nat) (f : Y → Fin (2 ^ b))
    (k : Fin (2 ^ b) → DetCommProtocol X Y α) (x : X) (y : Y) :
    (finTreeBob b f k).eval x y = (k (f y)).eval x y := by
  induction b with
  | zero =>
      have hf : f y = ⟨0, by decide⟩ := Fin.ext (by have := (f y).isLt; omega)
      rw [hf]
      rfl
  | succ b ih =>
      dsimp only [finTreeBob, DetCommProtocol.eval]
      by_cases hhi : 2 ^ b ≤ (f y).val
      · simp only [hhi, decide_true, ↓reduceIte]
        rw [ih]
        congr 2
        apply Fin.ext
        have hlt : (f y).val < 2 ^ b + 2 ^ b := by
          simpa [Nat.pow_succ, Nat.mul_two] using (f y).isLt
        have hsub : (f y).val % 2 ^ b = (f y).val - 2 ^ b := by
          rw [Nat.mod_eq_sub_mod hhi, Nat.mod_eq_of_lt (by omega)]
        dsimp only
        omega
      · simp only [hhi, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        congr 2
        apply Fin.ext
        dsimp only
        exact Nat.mod_eq_of_lt (by omega)

private theorem finTreeAlice_ccCost {X Y α : Type} (b : Nat) (f : X → Fin (2 ^ b))
    (k : Fin (2 ^ b) → DetCommProtocol X Y α) (C : Nat) (hk : ∀ m, (k m).ccCost ≤ C) :
    (finTreeAlice b f k).ccCost ≤ b + C := by
  induction b with
  | zero => simpa [finTreeAlice] using hk ⟨0, by decide⟩
  | succ b ih =>
      let f0 : X → Fin (2 ^ b) :=
        fun x => ⟨(f x).val % 2 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      have h1 := ih f0 (fun m =>
        k ⟨m.val, lt_trans m.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b))⟩)
        (fun m => hk _)
      have h2 := ih f0 (fun m =>
        k ⟨2 ^ b + m.val, by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_left m.isLt _⟩)
        (fun m => hk _)
      change max (finTreeAlice b f0 _).ccCost (finTreeAlice b f0 _).ccCost + 1 ≤ b + 1 + C
      omega

private theorem finTreeBob_ccCost {X Y α : Type} (b : Nat) (f : Y → Fin (2 ^ b))
    (k : Fin (2 ^ b) → DetCommProtocol X Y α) (C : Nat) (hk : ∀ m, (k m).ccCost ≤ C) :
    (finTreeBob b f k).ccCost ≤ b + C := by
  induction b with
  | zero => simpa [finTreeBob] using hk ⟨0, by decide⟩
  | succ b ih =>
      let f0 : Y → Fin (2 ^ b) :=
        fun y => ⟨(f y).val % 2 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      have h1 := ih f0 (fun m =>
        k ⟨m.val, lt_trans m.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b))⟩)
        (fun m => hk _)
      have h2 := ih f0 (fun m =>
        k ⟨2 ^ b + m.val, by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_left m.isLt _⟩)
        (fun m => hk _)
      change max (finTreeBob b f0 _).ccCost (finTreeBob b f0 _).ccCost + 1 ≤ b + 1 + C
      omega

/-- Convert a Boolean `RoundCommProtocol` into a `DetCommProtocol` (spending at most `totalBits + 1`
bits, where the `+ 1` announces the local Boolean output). -/
def RoundCommProtocol.toDetComm {X Y : Type} :
    ∀ {p : Player} {r : Nat}, RoundCommProtocol X Y Bool p r → DetCommProtocol X Y Bool
  | .alice, 0, .localOut .alice out => .alice out (.leaf false) (.leaf true)
  | .bob, 0, .localOut .bob out => .bob out (.leaf false) (.leaf true)
  | .alice, _ + 1, .sendMsg bits msg next =>
      finTreeAlice bits msg fun m => (next m).toDetComm
  | .bob, _ + 1, .sendMsg bits msg next =>
      finTreeBob bits msg fun m => (next m).toDetComm

/-- `toDetComm` evaluates identically to `RoundCommProtocol.eval`. -/
theorem RoundCommProtocol.toDetComm_eval {X Y : Type} :
    ∀ {p : Player} {r : Nat} (π : RoundCommProtocol X Y Bool p r) (x : X) (y : Y),
      π.toDetComm.eval x y = π.eval x y
  | .alice, 0, .localOut .alice out, x, _ => by
      dsimp only [RoundCommProtocol.toDetComm, DetCommProtocol.eval, RoundCommProtocol.eval]
      cases out x <;> rfl
  | .bob, 0, .localOut .bob out, _, y => by
      dsimp only [RoundCommProtocol.toDetComm, DetCommProtocol.eval, RoundCommProtocol.eval]
      cases out y <;> rfl
  | .alice, _ + 1, .sendMsg bits msg next, x, y => by
      change (finTreeAlice bits msg fun m => (next m).toDetComm).eval x y = (next (msg x)).eval x y
      rw [finTreeAlice_eval]
      exact RoundCommProtocol.toDetComm_eval (next (msg x)) x y
  | .bob, _ + 1, .sendMsg bits msg next, x, y => by
      change (finTreeBob bits msg fun m => (next m).toDetComm).eval x y = (next (msg y)).eval x y
      rw [finTreeBob_eval]
      exact RoundCommProtocol.toDetComm_eval (next (msg y)) x y

/-- `toDetComm` has `ccCost ≤ totalBits + 1`. -/
theorem RoundCommProtocol.toDetComm_ccCost {X Y : Type} :
    ∀ {p : Player} {r : Nat} (π : RoundCommProtocol X Y Bool p r),
      π.toDetComm.ccCost ≤ π.totalBits + 1
  | .alice, 0, .localOut .alice _ => by
      simp [RoundCommProtocol.toDetComm, DetCommProtocol.ccCost, RoundCommProtocol.totalBits]
  | .bob, 0, .localOut .bob _ => by
      simp [RoundCommProtocol.toDetComm, DetCommProtocol.ccCost, RoundCommProtocol.totalBits]
  | .alice, _ + 1, .sendMsg bits msg next => by
      let C := ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m => (next m).totalBits) + 1
      change (finTreeAlice bits msg fun m => (next m).toDetComm).ccCost ≤ bits + C
      refine Nat.le_trans (finTreeAlice_ccCost bits msg _ C fun m => ?_) (by dsimp only [C]; omega)
      have hsub := RoundCommProtocol.toDetComm_ccCost (next m)
      have hsup : (next m).totalBits ≤
          (Finset.univ : Finset (Fin (2 ^ bits))).sup fun m' => (next m').totalBits :=
        Finset.le_sup (f := fun m' => (next m').totalBits) (Finset.mem_univ m)
      dsimp only [C]
      omega
  | .bob, _ + 1, .sendMsg bits msg next => by
      let C := ((Finset.univ : Finset (Fin (2 ^ bits))).sup fun m => (next m).totalBits) + 1
      change (finTreeBob bits msg fun m => (next m).toDetComm).ccCost ≤ bits + C
      refine Nat.le_trans (finTreeBob_ccCost bits msg _ C fun m => ?_) (by dsimp only [C]; omega)
      have hsub := RoundCommProtocol.toDetComm_ccCost (next m)
      have hsup : (next m).totalBits ≤
          (Finset.univ : Finset (Fin (2 ^ bits))).sup fun m' => (next m').totalBits :=
        Finset.le_sup (f := fun m' => (next m').totalBits) (Finset.mem_univ m)
      dsimp only [C]
      omega

/-- Public-coin `r`-round randomized communication protocol starting with player `p`. -/
structure PubRandRoundProtocol (X Y α : Type) (p : Player) (r : Nat) where
  -- Number of equally likely public random outcomes (`0 < R`).
  R : Nat
  -- Nonemptiness of the coin space.
  hR : 0 < R
  -- Deterministic `r`-round protocol for each outcome.
  prot : Fin R → RoundCommProtocol X Y α p r
  -- Maximum single-message length bound.
  maxMsgBound : Nat
  -- Every branch sends messages of length at most `maxMsgBound`.
  maxMsg_le : ∀ s : Fin R, (prot s).maxMsgBits ≤ maxMsgBound
  -- Worst-case total communication bound.
  totalBound : Nat
  -- Every branch exchanges at most `totalBound` bits in total.
  total_le : ∀ s : Fin R, (prot s).totalBits ≤ totalBound

/-- Convert a Boolean `PubRandRoundProtocol` into a `PubRandProtocol` of cost at most
`totalBound + 1`. -/
def PubRandRoundProtocol.toPubRandProtocol {X Y : Type} {p : Player} {r : Nat}
    (P : PubRandRoundProtocol X Y Bool p r) : PubRandProtocol X Y Bool where
  R := P.R
  hR := P.hR
  prot s := (P.prot s).toDetComm
  cost := P.totalBound + 1
  cost_le s := Nat.le_trans (P.prot s).toDetComm_ccCost (Nat.add_le_add_right (P.total_le s) 1)

/-- `toPubRandProtocol` preserves evaluation on every random outcome `s`. -/
theorem PubRandRoundProtocol.toPubRandProtocol_eval {X Y : Type} {p : Player} {r : Nat}
    (P : PubRandRoundProtocol X Y Bool p r) (s : Fin P.R) (x : X) (y : Y) :
    (P.toPubRandProtocol.prot s).eval x y = (P.prot s).eval x y :=
  (P.prot s).toDetComm_eval x y

/-- Map inputs of a `RoundCommProtocol` via Alice map `fA` and Bob map `fB`. -/
def RoundCommProtocol.pullback {X Y X' Y' α : Type} (fA : X' → X) (fB : Y' → Y) :
    ∀ {p : Player} {r : Nat}, RoundCommProtocol X Y α p r → RoundCommProtocol X' Y' α p r
  | .alice, 0, .localOut .alice out => .localOut .alice (fun x' => out (fA x'))
  | .bob, 0, .localOut .bob out => .localOut .bob (fun y' => out (fB y'))
  | .alice, _ + 1, .sendMsg bits msg next =>
      .sendMsg bits (fun x' => msg (fA x')) fun m => (next m).pullback fA fB
  | .bob, _ + 1, .sendMsg bits msg next =>
      .sendMsg bits (fun y' => msg (fB y')) fun m => (next m).pullback fA fB

/-- `pullback` evaluates identically at `(fA x', fB y')`. -/
theorem RoundCommProtocol.pullback_eval {X Y X' Y' α : Type} (fA : X' → X) (fB : Y' → Y) :
    ∀ {p : Player} {r : Nat} (π : RoundCommProtocol X Y α p r) (x' : X') (y' : Y'),
      (π.pullback fA fB).eval x' y' = π.eval (fA x') (fB y')
  | .alice, 0, .localOut .alice _, _, _ => rfl
  | .bob, 0, .localOut .bob _, _, _ => rfl
  | .alice, _ + 1, .sendMsg _ msg next, x', y' =>
      RoundCommProtocol.pullback_eval fA fB (next (msg (fA x'))) x' y'
  | .bob, _ + 1, .sendMsg _ msg next, x', y' =>
      RoundCommProtocol.pullback_eval fA fB (next (msg (fB y'))) x' y'

/-- `pullback` preserves `maxMsgBits` and `totalBits`. -/
theorem RoundCommProtocol.pullback_bounds {X Y X' Y' α : Type} (fA : X' → X) (fB : Y' → Y) :
    ∀ {p : Player} {r : Nat} (π : RoundCommProtocol X Y α p r),
      (π.pullback fA fB).maxMsgBits = π.maxMsgBits ∧
      (π.pullback fA fB).totalBits = π.totalBits
  | .alice, 0, .localOut .alice _ => ⟨rfl, rfl⟩
  | .bob, 0, .localOut .bob _ => ⟨rfl, rfl⟩
  | .alice, _ + 1, .sendMsg _ _ next => by
      simp only [RoundCommProtocol.pullback, RoundCommProtocol.maxMsgBits,
        RoundCommProtocol.totalBits]
      refine ⟨?_, ?_⟩
      · congr 1
        exact Finset.sup_congr rfl fun m _ =>
          (RoundCommProtocol.pullback_bounds fA fB (next m)).1
      · congr 1
        exact Finset.sup_congr rfl fun m _ =>
          (RoundCommProtocol.pullback_bounds fA fB (next m)).2
  | .bob, _ + 1, .sendMsg _ _ next => by
      simp only [RoundCommProtocol.pullback, RoundCommProtocol.maxMsgBits,
        RoundCommProtocol.totalBits]
      refine ⟨?_, ?_⟩
      · congr 1
        exact Finset.sup_congr rfl fun m _ =>
          (RoundCommProtocol.pullback_bounds fA fB (next m)).1
      · congr 1
        exact Finset.sup_congr rfl fun m _ =>
          (RoundCommProtocol.pullback_bounds fA fB (next m)).2

/-- Reduce any `PubRandRoundProtocol` for `DISJ^{t·n}_n` to `EE^t_n` preserving rounds and cost. -/
def PubRandRoundProtocol.forEEFromDisj {t n : Nat} {p : Player} {r : Nat}
    (P : PubRandRoundProtocol (SparseSet (t * n) n) (SparseSet (t * n) n) Bool p r) :
    PubRandRoundProtocol (Fin n → Fin t) (Fin n → Fin t) Bool p r where
  R := P.R
  hR := P.hR
  prot s := (P.prot s).pullback (eeToSparseSet t n) (eeToSparseSet t n)
  maxMsgBound := P.maxMsgBound
  maxMsg_le s := by
    rw [(RoundCommProtocol.pullback_bounds _ _ _).1]
    exact P.maxMsg_le s
  totalBound := P.totalBound
  total_le s := by
    rw [(RoundCommProtocol.pullback_bounds _ _ _).2]
    exact P.total_le s

/-- Convert a `Bool` output at `p` into a `rem`-round protocol costing at most `1` bit. -/
def finishWithLocalOut {X Y : Type} :
    (p : Player) → (rem : Nat) → (PlayerInput X Y p → Bool) →
      RoundCommProtocol X Y Bool p rem
  | p, 0, out => .localOut p out
  | .alice, k + 1, out =>
      .sendMsg 1 (fun x => if out x then 1 else 0) fun m =>
        RoundCommProtocol.constProto (decide (m.val = 1)) .bob k
  | .bob, k + 1, out =>
      .sendMsg 1 (fun y => if out y then 1 else 0) fun m =>
        RoundCommProtocol.constProto (decide (m.val = 1)) .alice k

/-- `finishWithLocalOut` evaluates to `out` on the owning player's input. -/
theorem finishWithLocalOut_eval {X Y : Type} :
    ∀ (p : Player) (rem : Nat) (out : PlayerInput X Y p → Bool) (x : X) (y : Y),
      (finishWithLocalOut p rem out).eval x y =
        match p with
        | .alice => out x
        | .bob => out y
  | .alice, 0, _, _, _ => rfl
  | .bob, 0, _, _, _ => rfl
  | .alice, k + 1, out, x, y => by
      change (RoundCommProtocol.constProto
        (decide ((if out x then (1 : Fin 2) else 0).val = 1)) .bob k).eval x y = out x
      rw [RoundCommProtocol.constProto_eval]
      cases out x <;> decide
  | .bob, k + 1, out, x, y => by
      change (RoundCommProtocol.constProto
        (decide ((if out y then (1 : Fin 2) else 0).val = 1)) .alice k).eval x y = out y
      rw [RoundCommProtocol.constProto_eval]
      cases out y <;> decide

/-- `finishWithLocalOut` has `maxMsgBits ≤ 1` and `totalBits ≤ 1`. -/
theorem finishWithLocalOut_bits {X Y : Type} :
    ∀ (p : Player) (rem : Nat) (out : PlayerInput X Y p → Bool),
      (finishWithLocalOut p rem out).maxMsgBits ≤ 1 ∧
      (finishWithLocalOut p rem out).totalBits ≤ 1
  | .alice, 0, _ => ⟨Nat.zero_le 1, Nat.zero_le 1⟩
  | .bob, 0, _ => ⟨Nat.zero_le 1, Nat.zero_le 1⟩
  | .alice, k + 1, _ => by
      have h1 : ∀ m : Fin 2,
          (RoundCommProtocol.constProto (X := X) (Y := Y) (decide (m.val = 1)) .bob k).maxMsgBits = 0 :=
        fun m => (RoundCommProtocol.constProto_bits _ .bob k).1
      have h2 : ∀ m : Fin 2,
          (RoundCommProtocol.constProto (X := X) (Y := Y) (decide (m.val = 1)) .bob k).totalBits = 0 :=
        fun m => (RoundCommProtocol.constProto_bits _ .bob k).2
      change max 1 ((Finset.univ : Finset (Fin 2)).sup fun m =>
          (RoundCommProtocol.constProto (X := X) (Y := Y) (decide (m.val = 1)) .bob k).maxMsgBits) ≤ 1 ∧
        1 + (Finset.univ : Finset (Fin 2)).sup (fun m =>
          (RoundCommProtocol.constProto (X := X) (Y := Y) (decide (m.val = 1)) .bob k).totalBits) ≤ 1
      simp [h1, h2]
  | .bob, k + 1, _ => by
      have h1 : ∀ m : Fin 2,
          (RoundCommProtocol.constProto (X := X) (Y := Y) (decide (m.val = 1)) .alice k).maxMsgBits = 0 :=
        fun m => (RoundCommProtocol.constProto_bits _ .alice k).1
      have h2 : ∀ m : Fin 2,
          (RoundCommProtocol.constProto (X := X) (Y := Y) (decide (m.val = 1)) .alice k).totalBits = 0 :=
        fun m => (RoundCommProtocol.constProto_bits _ .alice k).2
      change max 1 ((Finset.univ : Finset (Fin 2)).sup fun m =>
          (RoundCommProtocol.constProto (X := X) (Y := Y) (decide (m.val = 1)) .alice k).maxMsgBits) ≤ 1 ∧
        1 + (Finset.univ : Finset (Fin 2)).sup (fun m =>
          (RoundCommProtocol.constProto (X := X) (Y := Y) (decide (m.val = 1)) .alice k).totalBits) ≤ 1
      simp [h1, h2]

end RoundProtocol

/-! ## Section 4: Small-`k` Hash Protocol, Finite Coin Probabilities, & `Theorem 1` -/

section Theorem1UpperBound

/-- Encode a `k`-tuple over `Fin B` (`0 < B`) as a single `Fin (B ^ k)`. -/
def packVec (B : Nat) (hB : 0 < B) : ∀ k : Nat, (Fin k → Fin B) → Fin (B ^ k)
  | 0, _ => ⟨0, Nat.pow_pos hB⟩
  | k + 1, v =>
      let tail := packVec B hB k (fun i => v i.succ)
      ⟨(v 0).val + B * tail.val, by
        have hv : (v 0).val < B := (v 0).isLt
        have ht : tail.val + 1 ≤ B ^ k := tail.isLt
        calc
          (v 0).val + B * tail.val < B + B * tail.val := Nat.add_lt_add_right hv _
          _ = B * (tail.val + 1) := by ring
          _ ≤ B * B ^ k := Nat.mul_le_mul_left B ht
          _ = B ^ (k + 1) := by rw [Nat.pow_succ']⟩

/-- Decode `Fin (B ^ k)` back into a `k`-tuple over `Fin B`. -/
def unpackVec (B : Nat) (hB : 0 < B) : ∀ k : Nat, Fin (B ^ k) → (Fin k → Fin B)
  | 0, _ => Fin.elim0
  | k + 1, n =>
      let head : Fin B := ⟨n.val % B, Nat.mod_lt _ hB⟩
      let tailFin : Fin (B ^ k) :=
        ⟨n.val / B, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact n.isLt)⟩
      Fin.cons head (unpackVec B hB k tailFin)

/-- Exact round-trip `unpackVec (packVec v) = v`. -/
theorem unpackVec_packVec (B : Nat) (hB : 0 < B) :
    ∀ (k : Nat) (v : Fin k → Fin B), unpackVec B hB k (packVec B hB k v) = v
  | 0, v => funext fun i => Fin.elim0 i
  | k + 1, v => by
      funext i
      refine Fin.cases ?_ ?_ i
      · apply Fin.ext
        simp only [unpackVec, packVec, Fin.cons_zero]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (v 0).isLt]
      · intro j
        simp only [unpackVec, packVec, Fin.cons_succ]
        have hdiv : ((v 0).val + B * (packVec B hB k (fun t => v t.succ)).val) / B =
            (packVec B hB k (fun t => v t.succ)).val := by
          rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (v 0).isLt, Nat.zero_add]
        have harg : (⟨((v 0).val + B * (packVec B hB k (fun t => v t.succ)).val) / B,
            Nat.div_lt_of_lt_mul (by
              rw [← Nat.pow_succ']
              exact (packVec B hB (k + 1) v).isLt)⟩ : Fin (B ^ k)) =
            packVec B hB k (fun t => v t.succ) := Fin.ext hdiv
        rw [harg, unpackVec_packVec B hB k]

private noncomputable def smallKMsg (w m k : Nat) (h : Fin m → Fin (2 ^ w))
    (S : SparseSet m k) : Fin (2 ^ (w * k + 1)) :=
  if hne : S.val.Nonempty then
    let e0 : Fin m := hne.choose
    let vec : Fin k → Fin (2 ^ w) := fun i => h (S.val.toList.getD i.val e0)
    let pv := packVec (2 ^ w) (Nat.pow_pos (by decide)) k vec
    ⟨1 + 2 * pv.val, by
      have hp : pv.val + 1 ≤ (2 ^ w) ^ k := pv.isLt
      have hpow : (2 ^ w) ^ k = 2 ^ (w * k) := by rw [← Nat.pow_mul]
      have hp2 : pv.val + 1 ≤ 2 ^ (w * k) := hpow ▸ hp
      rw [Nat.pow_succ 2 (w * k), Nat.mul_two]
      omega⟩
  else
    ⟨0, Nat.pow_pos (by decide)⟩

private def smallKBobOut (w m k : Nat) (h : Fin m → Fin (2 ^ w))
    (msgVal : Fin (2 ^ (w * k + 1))) (T : SparseSet m k) : Bool :=
  if msgVal.val = 0 then false
  else
    let pv : Fin ((2 ^ w) ^ k) :=
      ⟨msgVal.val / 2, by
        have hlt : msgVal.val < 2 * 2 ^ (w * k) := by
          simpa [Nat.pow_succ'] using msgVal.isLt
        have hdiv : msgVal.val / 2 < 2 ^ (w * k) := Nat.div_lt_of_lt_mul hlt
        rw [Nat.pow_mul] at hdiv
        exact hdiv⟩
    let vec := unpackVec (2 ^ w) (Nat.pow_pos (by decide)) k pv
    decide (∃ y ∈ T.val, ∃ i : Fin k, vec i = h y)

/-- One-round (`r' + 1`-round padded) `w`-bit hashing protocol for `DISJ^m_k`. -/
noncomputable def smallKHashProtocol (w m k r' : Nat) :
    PubRandRoundProtocol (SparseSet m k) (SparseSet m k) Bool .alice (r' + 1) :=
  let Seed := Fin m → Fin (2 ^ w)
  let eqv := (Fintype.equivFin Seed).symm
  { R := Fintype.card Seed
    hR := Fintype.card_pos
    prot s :=
      let h := eqv s
      .sendMsg (w * k + 1) (smallKMsg w m k h) fun mv =>
        finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k) .bob r' (smallKBobOut w m k h mv)
    maxMsgBound := w * k + 1
    maxMsg_le s := by
      change max (w * k + 1) (Finset.sup Finset.univ fun mv =>
        (finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k)
          .bob r' (smallKBobOut w m k (eqv s) mv)).maxMsgBits) ≤ w * k + 1
      exact max_le le_rfl (Finset.sup_le fun mv _ =>
        le_trans (finishWithLocalOut_bits (X := SparseSet m k) (Y := SparseSet m k) .bob r' _).1
          (by omega))
    totalBound := w * k + 2
    total_le s := by
      change w * k + 1 + (Finset.sup Finset.univ fun mv =>
        (finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k)
          .bob r' (smallKBobOut w m k (eqv s) mv)).totalBits) ≤ w * k + 2
      have hsup : (Finset.sup Finset.univ fun mv =>
          (finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k)
            .bob r' (smallKBobOut w m k (eqv s) mv)).totalBits) ≤ 1 :=
        Finset.sup_le fun mv _ =>
          (finishWithLocalOut_bits (X := SparseSet m k) (Y := SparseSet m k) .bob r' _).2
      omega }

/-- Zero error of `smallKHashProtocol` on intersecting sets. -/
theorem smallKHashProtocol_intersect_exact (w m k r' : Nat)
    (S T : SparseSet m k) (hInt : disjIntersectFn m k S T = true)
    (s : Fin (smallKHashProtocol w m k r').R) :
    ((smallKHashProtocol w m k r').prot s).eval S T = true := by
  unfold disjIntersectFn at hInt
  simp only [decide_eq_true_eq, Finset.not_disjoint_iff] at hInt
  obtain ⟨e, heS, heT⟩ := hInt
  change (finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k) .bob r'
    (smallKBobOut w m k ((Fintype.equivFin (Fin m → Fin (2 ^ w))).symm s)
      (smallKMsg w m k ((Fintype.equivFin (Fin m → Fin (2 ^ w))).symm s) S))).eval S T = true
  rw [finishWithLocalOut_eval]
  dsimp only [smallKMsg, smallKBobOut]
  have hne : S.val.Nonempty := ⟨e, heS⟩
  simp only [hne, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte]
  set h := (Fintype.equivFin (Fin m → Fin (2 ^ w))).symm s
  set e0 : Fin m := hne.choose
  set vec : Fin k → Fin (2 ^ w) := fun i => h (S.val.toList.getD i.val e0)
  set pv := packVec (2 ^ w) (Nat.pow_pos (by decide)) k vec
  have hpv_eq : (⟨(1 + 2 * pv.val) / 2, by
      have hlt : 1 + 2 * pv.val < 2 * 2 ^ (w * k) := by
        have hp : pv.val + 1 ≤ (2 ^ w) ^ k := pv.isLt
        have hpow : (2 ^ w) ^ k = 2 ^ (w * k) := by rw [← Nat.pow_mul]
        omega
      have hdiv : (1 + 2 * pv.val) / 2 < 2 ^ (w * k) := Nat.div_lt_of_lt_mul hlt
      rw [Nat.pow_mul] at hdiv
      exact hdiv⟩ : Fin ((2 ^ w) ^ k)) = pv := by
    apply Fin.ext; dsimp only; omega
  rw [hpv_eq, unpackVec_packVec]
  simp only [decide_eq_true_eq]
  have he_mem : e ∈ S.val.toList := Finset.mem_toList.mpr heS
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp he_mem
  have hidx_k : idx < k := lt_of_lt_of_le hidx_lt (by simpa [Finset.length_toList] using S.property)
  refine ⟨e, heT, ⟨idx, hidx_k⟩, ?_⟩
  dsimp only [vec]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq]

/-- Collision probability bound for `smallKHashProtocol` on disjoint sets. -/
theorem smallKHashProtocol_disjoint_err (w m k r' : Nat)
    (S T : SparseSet m k) (hDisj : disjIntersectFn m k S T = false) :
    (countFin (fun s => ((smallKHashProtocol w m k r').prot s).eval S T != false) : ℝ) /
      ((smallKHashProtocol w m k r').R : ℝ) ≤ ((k * k : Nat) : ℝ) / (2 ^ w : ℝ) := by
  unfold disjIntersectFn at hDisj
  simp only [decide_eq_false_iff_not, not_not] at hDisj
  dsimp only [smallKHashProtocol]
  set Seed := Fin m → Fin (2 ^ w)
  set eqv := (Fintype.equivFin Seed).symm
  by_cases hne : S.val.Nonempty
  · set e0 : Fin m := hne.choose
    have he0 : e0 ∈ S.val := hne.choose_spec
    have hbad_sub : ∀ s : Fin (Fintype.card Seed),
        (((RoundCommProtocol.sendMsg (p := .alice) (w * k + 1) (smallKMsg w m k (eqv s)) fun mv =>
          finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k) .bob r'
            (smallKBobOut w m k (eqv s) mv)).eval S T) != false) = true →
        ∃ x ∈ S.val, ∃ y ∈ T.val, eqv s x = eqv s y := by
      intro s hs
      change (((finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k) .bob r'
        (smallKBobOut w m k (eqv s) (smallKMsg w m k (eqv s) S))).eval S T) != false) = true at hs
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_false] at hs
      rw [finishWithLocalOut_eval] at hs
      dsimp only [smallKMsg, smallKBobOut] at hs
      simp only [hne, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte] at hs
      set pv := packVec (2 ^ w) (Nat.pow_pos (by decide)) k
        (fun i => eqv s (S.val.toList.getD i.val e0))
      have hpv_eq : (⟨(1 + 2 * pv.val) / 2, by
          have hlt : 1 + 2 * pv.val < 2 * 2 ^ (w * k) := by
            have hp : pv.val + 1 ≤ (2 ^ w) ^ k := pv.isLt
            have hpow : (2 ^ w) ^ k = 2 ^ (w * k) := by rw [← Nat.pow_mul]
            omega
          have hdiv : (1 + 2 * pv.val) / 2 < 2 ^ (w * k) := Nat.div_lt_of_lt_mul hlt
          rw [Nat.pow_mul] at hdiv
          exact hdiv⟩ : Fin ((2 ^ w) ^ k)) = pv := by
        apply Fin.ext; dsimp only; omega
      rw [hpv_eq, unpackVec_packVec] at hs
      simp only [decide_eq_true_eq] at hs
      obtain ⟨y, hyT, i, hi⟩ := hs
      refine ⟨S.val.toList.getD i.val e0, ?_, y, hyT, hi⟩
      rw [List.getD_eq_getElem?_getD]
      cases hopt : S.val.toList[i.val]? with
      | none => exact he0
      | some x => exact Finset.mem_toList.mp (List.mem_of_getElem? hopt)
    have hpair_cnt : ∀ x ∈ S.val, ∀ y ∈ T.val,
        (Finset.univ.filter fun h : Seed => h x = h y).card * 2 ^ w ≤ Fintype.card Seed := by
      intro x hx y hy
      have hxy : x ≠ y := fun heq => Finset.disjoint_left.mp hDisj hx (heq ▸ hy)
      let g : Seed → ({ a : Fin m // a ≠ x } → Fin (2 ^ w)) × Fin (2 ^ w) :=
        fun h => (fun a => h a.val, h x)
      have hg_inj : Function.Injective g := by
        intro h1 h2 hh
        funext a
        by_cases hax : a = x
        · subst hax; exact congrArg Prod.snd hh
        · exact congrFun (congrArg Prod.fst hh) ⟨a, hax⟩
      have hsub_img :
          (Finset.univ.filter fun h : Seed => h x = h y).image g ⊆
            Finset.univ.map ⟨fun f : { a : Fin m // a ≠ x } → Fin (2 ^ w) =>
              (f, f ⟨y, hxy.symm⟩), fun _ _ h => congrArg Prod.fst h⟩ := by
        rintro ⟨f, b⟩ hmem
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨h, hheq, hg⟩ := hmem
        dsimp only [g] at hg
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨fun a => h a.val, Prod.ext rfl hheq.symm⟩
      have hcard_le : (Finset.univ.filter fun h : Seed => h x = h y).card ≤
          Fintype.card ({ a : Fin m // a ≠ x } → Fin (2 ^ w)) := by
        calc
          (Finset.univ.filter fun h : Seed => h x = h y).card
              = ((Finset.univ.filter fun h : Seed => h x = h y).image g).card :=
                  (Finset.card_image_of_injective _ hg_inj).symm
          _ ≤ _ := Finset.card_le_card hsub_img
          _ = _ := by simp
      have hprod : Fintype.card ({ a : Fin m // a ≠ x } → Fin (2 ^ w)) * 2 ^ w =
          Fintype.card Seed := by
        have hcard_sub : Fintype.card { a : Fin m // a ≠ x } + 1 = m := by
          rw [Fintype.card_subtype_compl]
          simp only [Fintype.card_fin]
          have : Fintype.card { a : Fin m // a = x } = 1 := by simp
          omega
        simp only [Seed, Fintype.card_fun, Fintype.card_fin]
        rw [← Nat.pow_succ]; congr 1
      calc
        (Finset.univ.filter fun h : Seed => h x = h y).card * 2 ^ w
            ≤ Fintype.card ({ a : Fin m // a ≠ x } → Fin (2 ^ w)) * 2 ^ w :=
                Nat.mul_le_mul_right _ hcard_le
        _ = Fintype.card Seed := hprod
    have hcnt_le : countFin (fun s =>
        ((RoundCommProtocol.sendMsg (p := .alice) (w * k + 1) (smallKMsg w m k (eqv s)) fun mv =>
          finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k) .bob r'
            (smallKBobOut w m k (eqv s) mv)).eval S T) != false) * 2 ^ w ≤
        k * k * Fintype.card Seed := by
      unfold countFin
      have hmap :
          (Finset.univ.filter fun s : Fin (Fintype.card Seed) =>
            (((RoundCommProtocol.sendMsg (p := .alice) (w * k + 1) (smallKMsg w m k (eqv s)) fun mv =>
              finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k) .bob r'
            (smallKBobOut w m k (eqv s) mv)).eval S T) != false) =
              true).card ≤
          (Finset.univ.filter fun h : Seed => ∃ x ∈ S.val, ∃ y ∈ T.val, h x = h y).card := by
        have himg : ((Finset.univ.filter fun s : Fin (Fintype.card Seed) =>
            (((RoundCommProtocol.sendMsg (p := .alice) (w * k + 1) (smallKMsg w m k (eqv s)) fun mv =>
              finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k) .bob r'
            (smallKBobOut w m k (eqv s) mv)).eval S T) != false) =
              true).image eqv) ⊆
            Finset.univ.filter fun h : Seed => ∃ x ∈ S.val, ∃ y ∈ T.val, h x = h y := by
          intro h hh
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hh
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_sub s (Finset.mem_filter.mp hs).2⟩
        rw [← Finset.card_image_of_injective _ eqv.injective]
        exact Finset.card_le_card himg
      have hunion :
          (Finset.univ.filter fun h : Seed => ∃ x ∈ S.val, ∃ y ∈ T.val, h x = h y) ⊆
            S.val.biUnion (fun x => T.val.biUnion fun y =>
              Finset.univ.filter fun h : Seed => h x = h y) := by
        intro h hh
        obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.mem_filter.mp hh).2
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr
          ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩⟩
      have hcard_u :
          (Finset.univ.filter fun h : Seed => ∃ x ∈ S.val, ∃ y ∈ T.val, h x = h y).card *
            2 ^ w ≤ S.val.card * T.val.card * Fintype.card Seed := by
        calc
          (Finset.univ.filter fun h : Seed => ∃ x ∈ S.val, ∃ y ∈ T.val, h x = h y).card *
              2 ^ w
              ≤ (S.val.biUnion (fun x => T.val.biUnion fun y =>
                  Finset.univ.filter fun h : Seed => h x = h y)).card * 2 ^ w :=
                  Nat.mul_le_mul_right _ (Finset.card_le_card hunion)
          _ ≤ (∑ x ∈ S.val, ∑ y ∈ T.val,
                (Finset.univ.filter fun h : Seed => h x = h y).card) * 2 ^ w := by
                  refine Nat.mul_le_mul_right _ (le_trans Finset.card_biUnion_le ?_)
                  exact Finset.sum_le_sum fun x _ => Finset.card_biUnion_le
          _ = ∑ x ∈ S.val, ∑ y ∈ T.val,
                (Finset.univ.filter fun h : Seed => h x = h y).card * 2 ^ w := by
                  simp_rw [Finset.sum_mul]
          _ ≤ ∑ _x ∈ S.val, ∑ _y ∈ T.val, Fintype.card Seed :=
                  Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
                    hpair_cnt x hx y hy
          _ = S.val.card * T.val.card * Fintype.card Seed := by
                  simp [Finset.sum_const, mul_assoc]
      calc
        _ ≤ (Finset.univ.filter fun h : Seed => ∃ x ∈ S.val, ∃ y ∈ T.val, h x = h y).card *
              2 ^ w := Nat.mul_le_mul_right _ hmap
        _ ≤ S.val.card * T.val.card * Fintype.card Seed := hcard_u
        _ ≤ k * k * Fintype.card Seed :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul S.property T.property)
    have hR_pos : (0 : ℝ) < (Fintype.card Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_div_iff₀ hR_pos (by positivity)]
    exact_mod_cast hcnt_le
  · have h0 : countFin (fun s =>
        ((RoundCommProtocol.sendMsg (p := .alice) (w * k + 1) (smallKMsg w m k (eqv s)) fun mv =>
          finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k) .bob r'
            (smallKBobOut w m k (eqv s) mv)).eval S T) != false) = 0 := by
      unfold countFin
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _
      have hev : (finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k) .bob r'
          (smallKBobOut w m k (eqv s) (smallKMsg w m k (eqv s) S))).eval S T = false := by
        rw [finishWithLocalOut_eval]
        simp [smallKMsg, smallKBobOut, hne]
      change ¬ (((finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k) .bob r'
        (smallKBobOut w m k (eqv s) (smallKMsg w m k (eqv s) S))).eval S T != false) = true)
      rw [hev]
      decide
    rw [h0]
    simp only [Nat.cast_zero, zero_div]
    positivity

/-! ### Calculus, KL Upper-Tail, and Finite Coin-Distribution Lemmas -/

/-- Monotonicity of `klDiv γ ·` and explicit lower bound `(log 2 / 4) * γ ≤ klDiv γ δ`
whenever `0 < δ`, `2 * δ ≤ γ`, and `γ < 1`. -/
theorem klDiv_ge_log2_div4_mul {γ δ : ℝ} (hδ0 : 0 < δ) (h2δ : 2 * δ ≤ γ) (hγ1 : γ < 1) :
    (Real.log 2 / 4) * γ ≤ PNP.IK10MomentMethodChernoffCore.klDiv γ δ := by
  have hγ0 : 0 < γ := by linarith
  have hδγ : δ < γ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  let f : ℝ → ℝ := fun d => PNP.IK10MomentMethodChernoffCore.klDiv γ d
  let f' : ℝ → ℝ := fun d => (d - γ) / (d * (1 - d))
  have hf_deriv : ∀ d ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' d) d := by
    intro d hd
    have hd0 : d ≠ 0 := ne_of_gt hd.1
    have h1d : 1 - d ≠ 0 := by linarith [hd.2]
    have hlog1 : HasDerivAt (fun y => Real.log (γ / y)) (-(1 / d)) d := by
      have hdiv : HasDerivAt (fun y => γ / y) ((0 * d - γ * 1) / d ^ 2) d :=
        (hasDerivAt_const d γ).div (hasDerivAt_id d) hd0
      have hcomp := hdiv.log (div_ne_zero hγ0.ne' hd0)
      convert hcomp using 1
      field_simp [hd0, hγ0.ne']
      ring
    have hlog2 : HasDerivAt (fun y => Real.log ((1 - γ) / (1 - y))) (1 / (1 - d)) d := by
      have hsub : HasDerivAt (fun y => 1 - y) (0 - 1) d :=
        (hasDerivAt_const d (1 : ℝ)).sub (hasDerivAt_id d)
      have hdiv : HasDerivAt (fun y => (1 - γ) / (1 - y)) ((0 * (1 - d) - (1 - γ) * (0 - 1)) / (1 - d) ^ 2) d :=
        (hasDerivAt_const d (1 - γ)).div hsub h1d
      have hcomp := hdiv.log (div_ne_zero h1γ.ne' h1d)
      convert hcomp using 1
      field_simp [h1d, h1γ.ne']
      ring
    dsimp only [f, PNP.IK10MomentMethodChernoffCore.klDiv]
    have hcomb := (hlog1.const_mul γ).add (hlog2.const_mul (1 - γ))
    convert hcomb using 1
    dsimp only [f']
    field_simp [hd0, h1d]
    ring
  have hf_anti : AntitoneOn f (Set.Icc δ (γ / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc δ (γ / 2)) ?_ ?_ ?_
    · intro d hd
      have hd01 : d ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hδ0 hd.1, by linarith [hd.2]⟩
      exact (hf_deriv d hd01).continuousAt.continuousWithinAt
    · intro d hd
      have hdIcc : d ∈ Set.Icc δ (γ / 2) := interior_subset hd
      have hd01 : d ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hδ0 hdIcc.1, by linarith [hdIcc.2]⟩
      exact (hf_deriv d hd01).differentiableAt.differentiableWithinAt
    · intro d hd
      have hdIcc : d ∈ Set.Icc δ (γ / 2) := interior_subset hd
      have hd01 : d ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hδ0 hdIcc.1, by linarith [hdIcc.2]⟩
      rw [(hf_deriv d hd01).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hdIcc.2])
        (mul_nonneg hd01.1.le (by linarith [hd01.2]))
  have hmid : f (γ / 2) ≤ f δ :=
    hf_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hkl_mid : (Real.log 2 - 1 / 2) * γ ≤ f (γ / 2) := by
    dsimp only [f, PNP.IK10MomentMethodChernoffCore.klDiv]
    have hhalf_eq : γ / (γ / 2) = 2 := by field_simp [hγ0.ne']
    have h1g_pos : 0 < 1 - γ / 2 := by linarith
    have hx_pos : 0 < (1 - γ / 2) / (1 - γ) := div_pos h1g_pos h1γ
    have hlog_inv : Real.log ((1 - γ) / (1 - γ / 2)) = -Real.log ((1 - γ / 2) / (1 - γ)) := by
      rw [Real.log_div h1γ.ne' h1g_pos.ne', Real.log_div h1g_pos.ne' h1γ.ne']
      ring
    have hlog_le := Real.log_le_sub_one_of_pos hx_pos
    have hlog_ge : -((γ / 2) / (1 - γ)) ≤ Real.log ((1 - γ) / (1 - γ / 2)) := by
      rw [hlog_inv]
      have hx_sub : (1 - γ / 2) / (1 - γ) - 1 = (γ / 2) / (1 - γ) := by
        field_simp [h1γ.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_ge h1γ.le
    have hcancel : (1 - γ) * -((γ / 2) / (1 - γ)) = -γ / 2 := by
      field_simp [h1γ.ne']
    rw [hhalf_eq]
    linarith
  have hlog2_lb : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 < 8 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos 1]
    have he23 : Real.exp (2 / 3) ≤ 2 := by
      have hpow : (Real.exp (2 / 3)) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      by_contra hlt
      push Not at hlt
      have hpos := Real.exp_pos (2 / 3)
      have hgt8 : (8 : ℝ) < (Real.exp (2 / 3)) ^ 3 := by nlinarith [sq_nonneg (Real.exp (2 / 3) - 2)]
      linarith
    rw [← Real.log_exp (2 / 3)]
    exact Real.log_le_log (Real.exp_pos _) he23
  have hcoef : Real.log 2 / 4 ≤ Real.log 2 - 1 / 2 := by linarith
  exact le_trans (mul_le_mul_of_nonneg_right hcoef hγ0.le) (le_trans hkl_mid hmid)

/-- For `x ≥ 4`, `x^2 ≤ 2^x`. -/
theorem sq_le_two_rpow_of_four_le {x : ℝ} (hx : 4 ≤ x) : x ^ 2 ≤ (2 : ℝ) ^ x := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he12 : Real.exp (1 / 2) ≤ 2 := by
      have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      by_contra hlt
      push Not at hlt
      have hgt4 : (4 : ℝ) < (Real.exp (1 / 2)) ^ 2 := by
        nlinarith [Real.exp_pos (1 / 2)]
      linarith
    rw [← Real.log_exp (1 / 2)]
    exact Real.log_le_log (Real.exp_pos _) he12
  let g : ℝ → ℝ := fun t => t * Real.log 2 - 2 * Real.log t
  let g' : ℝ → ℝ := fun t => Real.log 2 - 2 / t
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun y => y * Real.log 2) (Real.log 2) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.log 2)
    have h2 : HasDerivAt (fun y => 2 * Real.log y) (2 / t) t := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht0).const_mul (2 : ℝ)
    exact h1.sub h2
  have hg_mono : MonotoneOn g (Set.Ici (4 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 4) ?_ ?_ ?_
    · intro t ht
      exact (hg_deriv t (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp ht))).continuousAt.continuousWithinAt
    · intro t ht
      have ht4 : 4 ≤ t := interior_subset ht
      exact (hg_deriv t (lt_of_lt_of_le (by norm_num) ht4)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht4 : 4 ≤ t := interior_subset ht
      rw [(hg_deriv t (lt_of_lt_of_le (by norm_num) ht4)).deriv]
      dsimp only [g']
      have h2t : 2 / t ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
  have hg4 : g 4 = 0 := by
    dsimp only [g]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      ring
    rw [h4]
    ring
  have hge0 : 0 ≤ g x := by
    rw [← hg4]
    exact hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hexp_le : Real.exp (2 * Real.log x) ≤ Real.exp (x * Real.log 2) := by
    apply Real.exp_le_exp.mpr
    dsimp only [g] at hge0
    linarith
  have h1 : x ^ 2 = Real.exp (2 * Real.log x) := by
    rw [← Real.rpow_natCast x 2, Real.rpow_def_of_pos hx_pos]
    congr 1
    ring
  have h2 : (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  rwa [← h1, ← h2] at hexp_le

/-- For `k ≥ 16`, `(k : ℝ) ≤ 2 ^ √k`, `4 * √k ≤ k`, and `(k : ℝ) * exp (-k) ≤ 2 ^ (-√k)`. -/
theorem st13_sqrt_bounds {k : Nat} (hk : 16 ≤ k) :
    (k : ℝ) ≤ (2 : ℝ) ^ Real.sqrt k ∧
    4 * Real.sqrt k ≤ (k : ℝ) ∧
    (k : ℝ) * Real.exp (-(k : ℝ)) ≤ (2 : ℝ) ^ (-Real.sqrt k) := by
  have hk_real : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4_le : 4 ≤ Real.sqrt k := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt (by linarith)
  have h1 : (k : ℝ) ≤ (2 : ℝ) ^ Real.sqrt k := by
    simpa [hsq] using sq_le_two_rpow_of_four_le h4_le
  have h2 : 4 * Real.sqrt k ≤ (k : ℝ) := by
    nlinarith [Real.sqrt_nonneg k]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2k_le : (2 : ℝ) ^ (k : ℝ) ≤ Real.exp (k : ℝ) := by
    have hnat : (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2e k
    calc
      (2 : ℝ) ^ (k : ℝ) = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
      _ ≤ (Real.exp 1) ^ k := hnat
      _ = Real.exp ((k : ℝ) * 1) := (Real.exp_nat_mul 1 k).symm
      _ = Real.exp (k : ℝ) := by rw [mul_one]
  have hexp_le : Real.exp (-(k : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [Real.exp_neg, Real.rpow_neg (by norm_num), ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by norm_num) _) h2k_le
  have h2sqrt : 2 * Real.sqrt k ≤ (k : ℝ) := by linarith
  have hpow_le : (2 : ℝ) ^ (2 * Real.sqrt k) ≤ (2 : ℝ) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h2sqrt
  have hneg_pow : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (-(2 * Real.sqrt k)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
  have h3 : (k : ℝ) * Real.exp (-(k : ℝ)) ≤ (2 : ℝ) ^ (-Real.sqrt k) := by
    calc
      (k : ℝ) * Real.exp (-(k : ℝ))
          ≤ (2 : ℝ) ^ Real.sqrt k * (2 : ℝ) ^ (-(2 * Real.sqrt k)) :=
              mul_le_mul h1 (le_trans hexp_le hneg_pow) (Real.exp_pos _).le
                (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = (2 : ℝ) ^ (Real.sqrt k + -(2 * Real.sqrt k)) :=
            (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (-Real.sqrt k) := by ring_nf
  exact ⟨h1, h2, h3⟩

/-- Helper: `expIterR (r + 1) x = expIterR r (2 ^ x)`. -/
theorem expIterR_succ_inner (r : Nat) (x : ℝ) :
    expIterR (r + 1) x = expIterR r ((2 : ℝ) ^ x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change (2 : ℝ) ^ expIterR (r + 1) x = (2 : ℝ) ^ expIterR r ((2 : ℝ) ^ x)
      rw [ih]

/-- Exact left-inverse `expIterR r (logIter r x) = x` whenever `logIter j x > 0` for `j < r`. -/
theorem expIterR_logIter_eq :
    ∀ (r : Nat) (x : ℝ), (∀ j < r, 0 < logIter j x) → expIterR r (logIter r x) = x
  | 0, _, _ => rfl
  | r + 1, x, hpos => by
      have hpos_r : 0 < logIter r x := hpos r (Nat.lt_succ_self r)
      have hpow : (2 : ℝ) ^ (logIter (r + 1) x) = logIter r x := by
        dsimp only [logIter]
        exact Real.rpow_logb (by norm_num) (by norm_num) hpos_r
      rw [expIterR_succ_inner, hpow]
      exact expIterR_logIter_eq r x fun j hj => hpos j (Nat.lt_succ_of_lt hj)

/-- For `1 ≤ r ≤ logStarN k`, `1 < c`, and `(c + 1) * logIter r k ≤ u`,
`k / expIterN r u ≤ 1 / expIterR r (c * logIter r k)`. -/
theorem expIterN_error_ratio {k r u : Nat} {c : ℝ}
    (_hk : 2 ≤ k) (hr : 1 ≤ r) (hr_ls : r ≤ logStarN k) (hc : 1 < c)
    (hu : (c + 1) * logIter r (k : ℝ) ≤ (u : ℝ)) :
    (k : ℝ) / (expIterN r u : ℝ) ≤ 1 / expIterR r (c * logIter r (k : ℝ)) := by
  let d := logIter r (k : ℝ)
  have hd : 1 ≤ d := one_le_logIter_of_le_logStarN hr hr_ls
  have hpos_all : ∀ j < r, 0 < logIter j (k : ℝ) := by
    intro j hj
    have hj_lt : j < logStarN k := lt_of_lt_of_le hj hr_ls
    have hexp : (expIterN j 2 : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (expIterN_le_of_lt_logStarN hj_lt)
    rw [expIterN_cast] at hexp
    linarith [logIter_ge_two_of_expIterR_le hexp]
  have hk_eq : (k : ℝ) = expIterR r d := (expIterR_logIter_eq r (k : ℝ) hpos_all).symm
  have hinv :
      ∀ m : Nat, 1 ≤ m →
        expIterR m (c * d) * expIterR m d ≤ expIterR m (u : ℝ) ∧
        expIterR m (c * d) + expIterR m d ≤ expIterR m (u : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          have hadd : expIterR 1 (c * d) * expIterR 1 d = (2 : ℝ) ^ ((c + 1) * d) := by
            dsimp only [expIterR]
            rw [← Real.rpow_add (by norm_num)]
            congr 1; ring
          have h1 : expIterR 1 (c * d) * expIterR 1 d ≤ expIterR 1 (u : ℝ) := by
            rw [hadd]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
          have hge2a : 2 ≤ expIterR 1 (c * d) := by
            have h1le : 1 ≤ c * d := by nlinarith
            simpa [expIterR] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1le
          have hge2b : 2 ≤ expIterR 1 d := by
            simpa [expIterR] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd
          have hsum_mul : expIterR 1 (c * d) + expIterR 1 d ≤
              expIterR 1 (c * d) * expIterR 1 d := by nlinarith
          exact ⟨h1, le_trans hsum_mul h1⟩
        · obtain ⟨_, ih_sum⟩ := ih (by omega)
          have hmul : expIterR (m + 1) (c * d) * expIterR (m + 1) d ≤
              expIterR (m + 1) (u : ℝ) := by
            change (2 : ℝ) ^ expIterR m (c * d) * (2 : ℝ) ^ expIterR m d ≤
              (2 : ℝ) ^ expIterR m (u : ℝ)
            rw [← Real.rpow_add (by norm_num)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ih_sum
          have hpos_a : 1 ≤ expIterR m (c * d) := by
            have : 1 ≤ m := by omega
            cases m with
            | zero => omega
            | succ m' =>
                change 1 ≤ (2 : ℝ) ^ expIterR m' (c * d)
                exact Real.one_le_rpow (by norm_num) (expIterR_pos (Or.inr (by nlinarith))).le
          have hpos_b : 1 ≤ expIterR m d := by
            cases m with
            | zero => omega
            | succ m' =>
                change 1 ≤ (2 : ℝ) ^ expIterR m' d
                exact Real.one_le_rpow (by norm_num) (expIterR_pos (Or.inr (by linarith))).le
          have h2a : 2 ≤ expIterR (m + 1) (c * d) := by
            simpa [expIterR] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hpos_a
          have h2b : 2 ≤ expIterR (m + 1) d := by
            simpa [expIterR] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hpos_b
          have hsum : expIterR (m + 1) (c * d) + expIterR (m + 1) d ≤
              expIterR (m + 1) (c * d) * expIterR (m + 1) d := by nlinarith
          exact ⟨hmul, le_trans hsum hmul⟩
  have hprod := (hinv r hr).1
  rw [← hk_eq, ← expIterN_cast] at hprod
  have hden_pos : (0 : ℝ) < (expIterN r u : ℝ) :=
    Nat.cast_pos.mpr (expIterN_pos (Or.inl hr))
  have hcd_pos : 0 < expIterR r (c * d) := expIterR_pos (Or.inl hr)
  rw [div_le_div_iff₀ hden_pos hcd_pos, one_mul, mul_comm]
  exact hprod

/-- Finite product coin space for one round of Håstad–Wigderson compression. -/
abbrev RoundCoins (m l D : Nat) : Type := Fin l → Fin m → Fin D

/-- Single-vector hitting probability: `Pr[∀ e ∈ A, f e = 0] = (1 / D) ^ |A|`. -/
theorem prob_all_eq_zero_single {m D : Nat} [NeZero D] (A : Finset (Fin m)) :
    probEvent (unifProbDist (Fin m → Fin D)) (fun f => ∀ e ∈ A, f e = 0) =
      (1 / (D : ℝ)) ^ A.card := by
  classical
  let eSplit : (Fin m → Fin D) ≃ (A → Fin D) × ({ e : Fin m // e ∉ A } → Fin D) :=
    { toFun := fun f => (fun a => f a.val, fun b => f b.val)
      invFun := fun p e => if h : e ∈ A then p.1 ⟨e, h⟩ else p.2 ⟨e, h⟩
      left_inv := fun f => by funext e; by_cases h : e ∈ A <;> simp [h]
      right_inv := by
        rintro ⟨f1, f2⟩
        ext x
        · simp [x.property]
        · simp [x.property] }
  have hcard_eq :
      (Finset.univ.filter fun f : Fin m → Fin D => ∀ e ∈ A, f e = 0).card =
        Fintype.card ({ e : Fin m // e ∉ A } → Fin D) := by
    have himg : (Finset.univ.filter fun f : Fin m → Fin D => ∀ e ∈ A, f e = 0).image eSplit =
        Finset.univ.map ⟨fun f2 : { e : Fin m // e ∉ A } → Fin D => (fun _ => 0, f2),
          fun _ _ h => congrArg Prod.snd h⟩ := by
      ext ⟨f1, f2⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨f, hf, hfeq⟩
        have h1 : f1 = fun _ => 0 := by
          have h1' : f1 = fun a => f a.val := (congrArg Prod.fst hfeq).symm
          rw [h1']
          funext a
          exact hf a.val a.property
        have h2 : f2 = fun b => f b.val := (congrArg Prod.snd hfeq).symm
        exact ⟨f2, Prod.ext h1.symm rfl⟩
      · rintro ⟨g, hg⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
        refine ⟨eSplit.symm (fun _ => 0, g), ?_, eSplit.apply_symm_apply _⟩
        intro e he
        simp [eSplit, he]
    calc
      (Finset.univ.filter fun f : Fin m → Fin D => ∀ e ∈ A, f e = 0).card
          = ((Finset.univ.filter fun f : Fin m → Fin D => ∀ e ∈ A, f e = 0).image eSplit).card :=
              (Finset.card_image_of_injective _ eSplit.injective).symm
      _ = _ := by rw [himg]; simp
  have hprod_card :
      Fintype.card (Fin m → Fin D) =
        D ^ A.card * Fintype.card ({ e : Fin m // e ∉ A } → Fin D) := by
    have hsplit := Fintype.card_congr eSplit
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hsplit
    simpa [Fintype.card_fun] using hsplit
  unfold probEvent unifProbDist
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_eq]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hcard_r :
      (Fintype.card (Fin m → Fin D) : ℝ) =
        (D : ℝ) ^ A.card * (Fintype.card ({ e : Fin m // e ∉ A } → Fin D) : ℝ) := by
    exact_mod_cast hprod_card
  have hrem_ne : (Fintype.card ({ e : Fin m // e ∉ A } → Fin D) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcard_r]
  field_simp [hD_pos.ne', hrem_ne]
  rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hD_pos.ne')]

/-- Probability that none of `l` independent random sets covers `A` is at most
`exp(-l * (1 / D) ^ |A|)`. -/
theorem prob_noCover_le {m l D : Nat} [NeZero D] (A : Finset (Fin m)) :
    probEvent (unifProbDist (RoundCoins m l D))
        (fun c => ∀ t : Fin l, ¬ ∀ e ∈ A, c t e = 0) ≤
      Real.exp (-(l : ℝ) * (1 / (D : ℝ)) ^ A.card) := by
  classical
  let q := probEvent (unifProbDist (Fin m → Fin D)) (fun f => ¬ ∀ e ∈ A, f e = 0)
  have hq_eq : q = 1 - (1 / (D : ℝ)) ^ A.card := by
    dsimp only [q]
    rw [PNP.IK10MomentMethodChernoffCore.probEvent_not, prob_all_eq_zero_single]
  have hprod_eq :
      probEvent (unifProbDist (RoundCoins m l D))
          (fun c => ∀ t : Fin l, ¬ ∀ e ∈ A, c t e = 0) = q ^ l := by
    unfold probEvent unifProbDist
    have hind : ∀ c : RoundCoins m l D,
        (if ∀ t : Fin l, ¬ ∀ e ∈ A, c t e = 0 then ((Fintype.card (RoundCoins m l D) : ℝ))⁻¹ else 0) =
        ∏ t : Fin l,
          if ¬ ∀ e ∈ A, c t e = 0 then ((Fintype.card (Fin m → Fin D) : ℝ))⁻¹ else 0 := by
      intro c
      by_cases h : ∀ t : Fin l, ¬ ∀ e ∈ A, c t e = 0
      · have hlhs :
            (if ∀ t : Fin l, ¬ ∀ e ∈ A, c t e = 0 then ((Fintype.card (RoundCoins m l D) : ℝ))⁻¹ else 0) =
              ((Fintype.card (Fin m → Fin D) : ℝ)⁻¹) ^ l := by
          split_ifs
          have hcard_c :
              (Fintype.card (RoundCoins m l D) : ℝ) = (Fintype.card (Fin m → Fin D) : ℝ) ^ l := by
            simp [RoundCoins]
          rw [hcard_c, inv_pow]
        have hrhs :
            (∏ t : Fin l,
              if ¬ ∀ e ∈ A, c t e = 0 then ((Fintype.card (Fin m → Fin D) : ℝ))⁻¹ else 0) =
              ((Fintype.card (Fin m → Fin D) : ℝ)⁻¹) ^ l := by
          calc
            (∏ t : Fin l,
              if ¬ ∀ e ∈ A, c t e = 0 then ((Fintype.card (Fin m → Fin D) : ℝ))⁻¹ else 0)
                = ∏ _t : Fin l, ((Fintype.card (Fin m → Fin D) : ℝ))⁻¹ :=
                    Finset.prod_congr rfl fun t _ => by have ht := h t; split_ifs; rfl
            _ = ((Fintype.card (Fin m → Fin D) : ℝ)⁻¹) ^ l := by
                  simp [Finset.prod_const, Fintype.card_fin]
        exact hlhs.trans hrhs.symm
      · have hlhs :
            (if ∀ t : Fin l, ¬ ∀ e ∈ A, c t e = 0 then ((Fintype.card (RoundCoins m l D) : ℝ))⁻¹ else 0) = 0 := by
          split_ifs; rfl
        push Not at h
        obtain ⟨t0, ht0⟩ := h
        have ht0_eq :
            (if ¬ ∀ e ∈ A, c t0 e = 0 then ((Fintype.card (Fin m → Fin D) : ℝ))⁻¹ else 0) = 0 := by
          split_ifs; rfl
        exact hlhs.trans (Finset.prod_eq_zero (Finset.mem_univ t0) ht0_eq).symm
    simp_rw [hind]
    rw [← Fintype.prod_sum (fun (_ : Fin l) (f : Fin m → Fin D) =>
      if ¬ ∀ e ∈ A, f e = 0 then ((Fintype.card (Fin m → Fin D) : ℝ))⁻¹ else 0)]
    simp [q, probEvent, unifProbDist]
  rw [hprod_eq, hq_eq]
  have hp_nn : 0 ≤ (1 / (D : ℝ)) ^ A.card := by positivity
  have hp_le1 : (1 / (D : ℝ)) ^ A.card ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    have h1D : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (NeZero.pos D)
    exact div_le_one_of_le₀ h1D (by positivity)
  have hstep : 1 - (1 / (D : ℝ)) ^ A.card ≤ Real.exp (-((1 / (D : ℝ)) ^ A.card)) := by
    linarith [Real.add_one_le_exp (-((1 / (D : ℝ)) ^ A.card))]
  calc
    (1 - (1 / (D : ℝ)) ^ A.card) ^ l
        ≤ (Real.exp (-((1 / (D : ℝ)) ^ A.card))) ^ l := pow_le_pow_left₀ (by linarith) hstep l
    _ = Real.exp (-(l : ℝ) * (1 / (D : ℝ)) ^ A.card) := by
          rw [← Real.exp_nat_mul]; congr 1; ring

/-- First index `t : Fin l` whose random row in `c` vanishes on `A`, if any exists. -/
def firstCoverOpt {m l D : Nat} [NeZero D] (c : RoundCoins m l D) (A : Finset (Fin m)) :
    Option (Fin l) :=
  (List.finRange l).find? (fun t => decide (∀ e ∈ A, c t e = 0))

/-- `firstCoverOpt c A = none` iff no row in `c` covers `A`. -/
theorem firstCoverOpt_eq_none {m l D : Nat} [NeZero D] (c : RoundCoins m l D)
    (A : Finset (Fin m)) :
    firstCoverOpt c A = none ↔ ∀ t : Fin l, ¬ ∀ e ∈ A, c t e = 0 := by
  simp [firstCoverOpt]

/-- If `firstCoverOpt c A = some t`, then row `t` covers `A`. -/
theorem firstCoverOpt_eq_some {m l D : Nat} [NeZero D] {c : RoundCoins m l D}
    {A : Finset (Fin m)} {t : Fin l} (h : firstCoverOpt c A = some t) :
    ∀ e ∈ A, c t e = 0 := by
  unfold firstCoverOpt at h
  simpa using List.find?_some h

/-- `firstCoverOpt c A` depends only on coordinates of `c` in `A`. -/
theorem firstCoverOpt_congr_on {m l D : Nat} [NeZero D] {c₁ c₂ : RoundCoins m l D}
    {A : Finset (Fin m)} (h : ∀ t e, e ∈ A → c₁ t e = c₂ t e) :
    firstCoverOpt c₁ A = firstCoverOpt c₂ A := by
  unfold firstCoverOpt
  congr 1
  funext t
  exact decide_eq_decide.mpr
    ⟨fun h1 e he => (h t e he) ▸ h1 e he, fun h2 e he => (h t e he) ▸ h2 e he⟩

/-- Invariance of uniform event probability under equivalences ignoring a nonempty second factor. -/
theorem probEvent_eq_of_equiv_fst {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Nonempty Ω] [Nonempty α] [Nonempty β] (e : Ω ≃ α × β) (P : Ω → Prop) (Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hiff : ∀ ω, P ω ↔ Q (e ω).1) :
    probEvent (unifProbDist Ω) P = probEvent (unifProbDist α) Q := by
  have hcard_prod : Fintype.card Ω = Fintype.card α * Fintype.card β := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hα : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold probEvent unifProbDist
  rw [Fintype.sum_equiv e _ (fun p : α × β => if Q p.1 then ((Fintype.card Ω : ℝ))⁻¹ else 0)
    (fun ω => by
      by_cases h : P ω
      · simp [h, (hiff ω).mp h]
      · simp [h, mt (hiff ω).mpr h])]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : α,
      (∑ _b : β, if Q a then ((Fintype.card Ω : ℝ))⁻¹ else 0) =
        if Q a then ((Fintype.card α : ℝ))⁻¹ else 0 := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases ha : Q a
    · simp only [ha, ↓reduceIte, hcard_prod]
      push_cast
      field_simp [hα, hβ]
    · simp [ha]
  simp_rw [hinner]

/-- Conditioning on the first coordinate of a uniform product distribution. -/
theorem probEvent_cond_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (P : α → β → Prop) [DecidablePred (fun p : α × β => P p.1 p.2)] [∀ a, DecidablePred (P a)]
    (B : ℝ) (hB : ∀ a : α, probEvent (unifProbDist β) (P a) ≤ B) :
    probEvent (unifProbDist (α × β)) (fun p => P p.1 p.2) ≤ B := by
  have hcard : (Fintype.card (α × β) : ℝ) = (Fintype.card α : ℝ) * (Fintype.card β : ℝ) := by
    simp [Fintype.card_prod]
  unfold probEvent unifProbDist
  calc
    ∑ p : α × β, (if P p.1 p.2 then ((Fintype.card (α × β) : ℝ))⁻¹ else 0)
        = ∑ a : α, ((Fintype.card α : ℝ))⁻¹ *
            ∑ b : β, (if P a b then ((Fintype.card β : ℝ))⁻¹ else 0) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases h : P a b
          · simp [h, mul_comm]
          · simp [h]
    _ ≤ ∑ _a : α, ((Fintype.card α : ℝ))⁻¹ * B := by
          refine Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hB a) (by positivity)
    _ = B := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hα : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hα]

/-- Every uniform `Fin m' → Fin D` vector satisfies `HasAllSubsetProdBound` for zeros with `1 / D`. -/
theorem hasAllSubsetProdBound_fin_zero (m' D : Nat) [NeZero D] :
    HasAllSubsetProdBound (unifProbDist (Fin m' → Fin D)) (fun i f => decide (f i = 0))
      (1 / (D : ℝ)) := by
  classical
  intro S
  have hind : ∀ f : Fin m' → Fin D,
      subsetProd (fun i g => decide (g i = 0)) S f =
        if ∀ e ∈ S, f e = 0 then (1 : ℝ) else 0 := by
    intro f
    unfold subsetProd boolInd
    by_cases h : ∀ e ∈ S, f e = 0
    · split_ifs
      exact Finset.prod_eq_one fun e he => by simp [h e he]
    · split_ifs
      push Not at h
      obtain ⟨e, heS, hene⟩ := h
      exact Finset.prod_eq_zero heS (by simp [hene])
  unfold expect
  simp_rw [hind]
  have hpe : (∑ f : Fin m' → Fin D, (unifProbDist (Fin m' → Fin D)).p f *
      if ∀ e ∈ S, f e = 0 then (1 : ℝ) else 0) =
      probEvent (unifProbDist (Fin m' → Fin D)) (fun f => ∀ e ∈ S, f e = 0) := by
    unfold probEvent
    refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
  rw [hpe]
  exact (prob_all_eq_zero_single S).le

/-- Markov bound: `Pr[hitCount ≥ 1] ≤ m' / D` for uniform `Fin m' → Fin D`. -/
theorem prob_hitCount_fin_ge_one_le (m' D : Nat) [NeZero D] :
    probEvent (unifProbDist (Fin m' → Fin D))
        (fun f => 1 ≤ hitCount (fun i g => decide (g i = 0)) f) ≤
      (m' : ℝ) / (D : ℝ) := by
  let X : Fin m' → (Fin m' → Fin D) → Bool := fun i g => decide (g i = 0)
  have hmarkov := markov_ineq (unifProbDist (Fin m' → Fin D)) (fun f => (hitCount X f : ℝ))
    (fun f => Nat.cast_nonneg _) (by norm_num : (0 : ℝ) < 1)
  have hmono :
      probEvent (unifProbDist (Fin m' → Fin D)) (fun f => 1 ≤ hitCount X f) ≤
        probEvent (unifProbDist (Fin m' → Fin D)) (fun f => (1 : ℝ) ≤ (hitCount X f : ℝ)) :=
    probEvent_mono _ fun f hf => by exact_mod_cast hf
  have hexp :
      expect (unifProbDist (Fin m' → Fin D)) (fun f => (hitCount X f : ℝ)) =
        (m' : ℝ) / (D : ℝ) := by
    have hfun : (fun f => (hitCount X f : ℝ)) =
        fun f => ∑ i : Fin m', boolInd (X i f) := by
      funext f
      exact (sum_boolInd_eq_hitCount X f).symm
    rw [hfun, expect_sum]
    have hterm : ∀ i : Fin m',
        expect (unifProbDist (Fin m' → Fin D)) (fun f => boolInd (X i f)) = (1 : ℝ) / (D : ℝ) := by
      intro i
      have heq : expect (unifProbDist (Fin m' → Fin D)) (fun f => boolInd (X i f)) =
          probEvent (unifProbDist (Fin m' → Fin D)) (fun f => ∀ e ∈ ({i} : Finset (Fin m')), f e = 0) := by
        unfold expect probEvent boolInd
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hfi : f i = 0
        · simp [X, hfi]
        · simp [X, hfi]
      rw [heq, prob_all_eq_zero_single]
      simp
    simp_rw [hterm]
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  linarith

/-- Chernoff tail: for `2 ≤ D` and `2 * m' / D ≤ K + 1`,
`Pr[K + 1 ≤ hitCount] ≤ 2 ^ (- (K + 1) / 4)`. -/
theorem prob_hitCount_fin_gt_le {m' D K : Nat} [NeZero D] (hD : 2 ≤ D)
    (hle : 2 * (m' : ℝ) / (D : ℝ) ≤ (K : ℝ) + 1) :
    probEvent (unifProbDist (Fin m' → Fin D))
        (fun f => K + 1 ≤ hitCount (fun i g => decide (g i = 0)) f) ≤
      (2 : ℝ) ^ (-(((K : ℝ) + 1) / 4)) := by
  let X : Fin m' → (Fin m' → Fin D) → Bool := fun i g => decide (g i = 0)
  by_cases hmK : m' ≤ K
  · have hzero :
        probEvent (unifProbDist (Fin m' → Fin D)) (fun f => K + 1 ≤ hitCount X f) = 0 := by
      unfold probEvent
      refine Finset.sum_eq_zero fun f _ => ?_
      have hle_m : hitCount X f ≤ m' := by
        unfold hitCount
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      split_ifs with hlt
      · omega
      · rfl
    rw [hzero]
    positivity
  · by_cases heq : m' = K + 1
    · have hmono :
          probEvent (unifProbDist (Fin m' → Fin D)) (fun f => K + 1 ≤ hitCount X f) ≤
            probEvent (unifProbDist (Fin m' → Fin D))
              (fun f => ∀ e ∈ (Finset.univ : Finset (Fin m')), f e = 0) := by
        refine probEvent_mono _ fun f hf => ?_
        have hall : (Finset.univ.filter fun i : Fin m' => X i f = true) = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hcard_le : (Finset.univ.filter fun i : Fin m' => X i f = true).card ≤ m' := by
            simpa using Finset.card_filter_le Finset.univ (fun i : Fin m' => X i f = true)
          have hge : m' ≤ (Finset.univ.filter fun i : Fin m' => X i f = true).card := by
            unfold hitCount PNP.IK10MomentMethodChernoffCore.hitSet at hf
            omega
          simp only [Fintype.card_fin]
          omega
        intro e (he : e ∈ (Finset.univ : Finset (Fin m')))
        have he' : e ∈ Finset.univ.filter (fun i : Fin m' => X i f = true) := by
          rw [hall]; exact he
        simpa [X] using (Finset.mem_filter.mp he').2
      rw [prob_all_eq_zero_single, Finset.card_univ, Fintype.card_fin] at hmono
      have h12 : (1 / (D : ℝ)) ^ m' ≤ (1 / 2 : ℝ) ^ m' := by
        refine pow_le_pow_left₀ (by positivity) ?_ m'
        have h2D : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2D
      have hpow2 : (1 / 2 : ℝ) ^ m' = (2 : ℝ) ^ (-((m' : ℝ))) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by norm_num)]
      have hexp_le : (2 : ℝ) ^ (-((m' : ℝ))) ≤ (2 : ℝ) ^ (-(((K : ℝ) + 1) / 4)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (m' : ℝ) = (K : ℝ) + 1 := by exact_mod_cast heq
        linarith
      exact le_trans hmono (le_trans h12 (hpow2 ▸ hexp_le))
    · have hm_gt : K + 1 < m' := by omega
      let γ : ℝ := ((K + 1 : Nat) : ℝ) / (m' : ℝ)
      let δ : ℝ := 1 / (D : ℝ)
      have hm_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
      have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
      have hγ0 : 0 < γ := div_pos (by exact_mod_cast Nat.succ_pos K) hm_pos
      have hγ1 : γ < 1 := by
        rw [div_lt_one hm_pos]
        exact_mod_cast hm_gt
      have hδ0 : 0 < δ := by positivity
      have h2δγ : 2 * δ ≤ γ := by
        dsimp only [δ, γ]
        rw [mul_one_div, div_le_div_iff₀ hD_pos hm_pos]
        have hmul := (div_le_iff₀ hD_pos).mp hle
        push_cast at hmul ⊢
        linarith
      have hδγ : δ < γ := by linarith
      have hch := ik10_chernoff_kl_upper (unifProbDist (Fin m' → Fin D)) X hδ0 hδγ hγ1
        (hasAllSubsetProdBound_fin_zero m' D)
      have hcast : probEvent (unifProbDist (Fin m' → Fin D)) (fun f => K + 1 ≤ hitCount X f) ≤
          probEvent (unifProbDist (Fin m' → Fin D)) (fun f => γ * (m' : ℝ) ≤ (hitCount X f : ℝ)) := by
        refine probEvent_mono _ fun f hf => ?_
        have hγm : γ * (m' : ℝ) = ((K + 1 : Nat) : ℝ) := by
          dsimp only [γ]; field_simp [hm_pos.ne']
        rw [hγm]
        exact_mod_cast hf
      have hkl := klDiv_ge_log2_div4_mul hδ0 h2δγ hγ1
      have hmul_kl : (Real.log 2 / 4) * ((K : ℝ) + 1) ≤
          (m' : ℝ) * PNP.IK10MomentMethodChernoffCore.klDiv γ δ := by
        have h1 := mul_le_mul_of_nonneg_left hkl hm_pos.le
        have hγm : (m' : ℝ) * ((Real.log 2 / 4) * γ) = (Real.log 2 / 4) * ((K : ℝ) + 1) := by
          dsimp only [γ]; push_cast; field_simp [hm_pos.ne']
        linarith
      have hexp_kl : Real.exp (-(m' : ℝ) * PNP.IK10MomentMethodChernoffCore.klDiv γ δ) ≤
          (2 : ℝ) ^ (-(((K : ℝ) + 1) / 4)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        linarith
      exact le_trans hcast (le_trans hch hexp_kl)

/-- Split a `RoundCoins m l D` event across `firstCoverOpt c A = some t₀` and a disjoint subset `B`
to reduce hitting probabilities directly to uniform `Fin B.card → Fin D` vectors. -/
theorem prob_roundCoins_hit_split_le {m l D : Nat} [NeZero D]
    (A B : Finset (Fin m)) (hDisj : Disjoint A B)
    (P : (Fin B.card → Fin D) → Prop) [DecidablePred P]
    (bound : ℝ) (hbound0 : 0 ≤ bound)
    (hP : probEvent (unifProbDist (Fin B.card → Fin D)) P ≤ bound) :
    probEvent (unifProbDist (RoundCoins m l D))
        (fun c => ∃ t₀ : Fin l, firstCoverOpt c A = some t₀ ∧
          P (fun j => c t₀ ((B.equivFin.symm j).val))) ≤ bound := by
  let eAll : RoundCoins m l D ≃ (Fin l → A → Fin D) × (Fin l → { e : Fin m // e ∉ A } → Fin D) :=
    { toFun := fun c => (fun t a => c t a.val, fun t u => c t u.val)
      invFun := fun p t e => if h : e ∈ A then p.1 t ⟨e, h⟩ else p.2 t ⟨e, h⟩
      left_inv := fun c => by funext t e; by_cases h : e ∈ A <;> simp [h]
      right_inv := by
        rintro ⟨c1, c2⟩
        ext t x
        · simp [x.property]
        · simp [x.property] }
  let eInv := eAll.symm
  let eAllUnit : RoundCoins m l D ≃
      ((Fin l → A → Fin D) × (Fin l → { e : Fin m // e ∉ A } → Fin D)) × Unit :=
    { toFun := fun c => (eAll c, ())
      invFun := fun p => eAll.symm p.1
      left_inv := fun c => eAll.symm_apply_apply c
      right_inv := fun ⟨p, _⟩ => Prod.ext (eAll.apply_symm_apply p) rfl }
  have hpe1 :
      probEvent (unifProbDist (RoundCoins m l D))
          (fun c => ∃ t₀ : Fin l, firstCoverOpt c A = some t₀ ∧
            P (fun j => c t₀ (B.equivFin.symm j).val)) =
        probEvent (unifProbDist ((Fin l → A → Fin D) × (Fin l → { e : Fin m // e ∉ A } → Fin D)))
          (fun p => ∃ t₀ : Fin l, firstCoverOpt (eInv p) A = some t₀ ∧
            P (fun j => p.2 t₀ ⟨(B.equivFin.symm j).val,
              Finset.disjoint_right.mp hDisj (B.equivFin.symm j).property⟩)) := by
    refine probEvent_eq_of_equiv_fst eAllUnit
      (fun c => ∃ t₀ : Fin l, firstCoverOpt c A = some t₀ ∧
        P (fun j => c t₀ (B.equivFin.symm j).val))
      (fun p => ∃ t₀ : Fin l, firstCoverOpt (eInv p) A = some t₀ ∧
        P (fun j => p.2 t₀ ⟨(B.equivFin.symm j).val,
          Finset.disjoint_right.mp hDisj (B.equivFin.symm j).property⟩))
      fun c => ?_
    change (∃ t₀ : Fin l, firstCoverOpt c A = some t₀ ∧ P fun j => c t₀ (B.equivFin.symm j).val) ↔
      (∃ t₀ : Fin l, firstCoverOpt (eAll.symm (eAll c)) A = some t₀ ∧
        P fun j => (eAll c).2 t₀ ⟨(B.equivFin.symm j).val,
          Finset.disjoint_right.mp hDisj (B.equivFin.symm j).property⟩)
    rw [eAll.symm_apply_apply]
    rfl
  rw [hpe1]
  refine probEvent_cond_fst
    (fun cA cRest => ∃ t₀ : Fin l, firstCoverOpt (eInv (cA, cRest)) A = some t₀ ∧
      P (fun j => cRest t₀ ⟨(B.equivFin.symm j).val,
        Finset.disjoint_right.mp hDisj (B.equivFin.symm j).property⟩))
    bound fun cA => ?_
  let c0 : RoundCoins m l D := eInv (cA, fun _ _ => 0)
  have hcongr : ∀ cRest : Fin l → { e : Fin m // e ∉ A } → Fin D,
      firstCoverOpt (eInv (cA, cRest)) A = firstCoverOpt c0 A := by
    intro cRest
    apply firstCoverOpt_congr_on
    intro t e he
    simp [c0, eInv, eAll, he]
  cases hfc : firstCoverOpt c0 A with
  | none =>
      have hzero : probEvent (unifProbDist (Fin l → { e : Fin m // e ∉ A } → Fin D))
          (fun cRest => ∃ t₀ : Fin l, firstCoverOpt (eInv (cA, cRest)) A = some t₀ ∧
            P (fun j => cRest t₀ ⟨(B.equivFin.symm j).val,
              Finset.disjoint_right.mp hDisj (B.equivFin.symm j).property⟩)) = 0 := by
        unfold probEvent
        refine Finset.sum_eq_zero fun cRest _ => ?_
        have hfalse : ¬ ∃ t₀, firstCoverOpt (eInv (cA, cRest)) A = some t₀ ∧
            P (fun j => cRest t₀ ⟨(B.equivFin.symm j).val,
              Finset.disjoint_right.mp hDisj (B.equivFin.symm j).property⟩) := by
          rintro ⟨t₀, ht₀, _⟩
          rw [hcongr cRest, hfc] at ht₀
          cases ht₀
        simp only [hfalse, ↓reduceIte]
      linarith
  | some t₀ =>
      let Bsub : Finset { e : Fin m // e ∉ A } :=
        Finset.univ.filter fun u => u.val ∈ B
      let eBsub : Bsub ≃ Fin B.card :=
        { toFun := fun ⟨x, hx⟩ => B.equivFin ⟨x.val, by
            simp only [Bsub, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact hx⟩
          invFun := fun j => ⟨⟨(B.equivFin.symm j).val,
            Finset.disjoint_right.mp hDisj (B.equivFin.symm j).property⟩, by
            simp only [Bsub, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (B.equivFin.symm j).property⟩
          left_inv := fun ⟨x, _⟩ => by ext; simp
          right_inv := fun j => by simp }
      let eSplitRest :
          (Fin l → { e : Fin m // e ∉ A } → Fin D) ≃
            (Fin B.card → Fin D) ×
            ((({ e : { x : Fin m // x ∉ A } // e ∉ Bsub } → Fin D)) ×
              ({ t : Fin l // t ≠ t₀ } → { e : Fin m // e ∉ A } → Fin D)) :=
        { toFun := fun cRest =>
            (fun j => cRest t₀ (eBsub.symm j).val,
              (fun u => cRest t₀ u.val, fun t' => cRest t'.val))
          invFun := fun q t u =>
            if ht : t = t₀ then
              if hu : u ∈ Bsub then q.1 (eBsub ⟨u, hu⟩) else q.2.1 ⟨u, hu⟩
            else q.2.2 ⟨t, ht⟩ u
          left_inv := fun cRest => by
            funext t u
            by_cases ht : t = t₀
            · subst ht
              by_cases hu : u ∈ Bsub
              · simp [eBsub, hu]
              · simp [hu]
            · simp [ht]
          right_inv := by
            rintro ⟨v, w1, w2⟩
            ext1
            · funext j
              have hj : (⟨(B.equivFin.symm j).val,
                  Finset.disjoint_right.mp hDisj (B.equivFin.symm j).property⟩ :
                  { e : Fin m // e ∉ A }) ∈ Bsub := (eBsub.symm j).property
              dsimp only [eBsub]
              simp [hj]
            · ext1
              · funext u
                simp [u.property]
              · funext t' u
                simp [t'.property] }
      have heq_prob :
          probEvent (unifProbDist (Fin l → { e : Fin m // e ∉ A } → Fin D))
              (fun cRest => ∃ t' : Fin l, firstCoverOpt (eInv (cA, cRest)) A = some t' ∧
                P (fun j => cRest t' ⟨(B.equivFin.symm j).val,
                  Finset.disjoint_right.mp hDisj (B.equivFin.symm j).property⟩)) =
            probEvent (unifProbDist (Fin B.card → Fin D)) P := by
        refine probEvent_eq_of_equiv_fst eSplitRest _ P fun cRest => ?_
        constructor
        · rintro ⟨t', ht', hP'⟩
          rw [hcongr cRest, hfc] at ht'
          obtain ⟨rfl⟩ := Option.some.inj ht'
          simpa [eSplitRest, eBsub] using hP'
        · intro hPc
          refine ⟨t₀, by rw [hcongr cRest, hfc], ?_⟩
          simpa [eSplitRest, eBsub] using hPc
      rw [heq_prob]
      exact hP

/-! ### Multi-Round Håstad–Wigderson List Protocol & Exact Schedule Analysis -/

/-- Parameters for one round of Håstad–Wigderson sparse-set compression. -/
private structure HWStepSpec where
  l : Nat
  hl : 1 ≤ l
  D : Nat
  hD : 2 ≤ D
  msgBits : Nat
  hl_bits : l + 1 ≤ 2 ^ msgBits
  targetK : Nat

private instance hwStepSpec_neZero (s : HWStepSpec) : NeZero s.D := ⟨by have := s.hD; omega⟩

/-- Recursive product coin space matching a list of compression rounds. -/
private def AllRoundCoins (m : Nat) : List HWStepSpec → Type
  | [] => Unit
  | step :: rest => RoundCoins m step.l step.D × AllRoundCoins m rest

private instance instFintypeAllRoundCoins (m : Nat) :
    ∀ steps : List HWStepSpec, Fintype (AllRoundCoins m steps)
  | [] => inferInstanceAs (Fintype Unit)
  | step :: rest =>
      letI := instFintypeAllRoundCoins m rest
      inferInstanceAs (Fintype (RoundCoins m step.l step.D × AllRoundCoins m rest))

private instance instNonemptyAllRoundCoins (m : Nat) :
    ∀ steps : List HWStepSpec, Nonempty (AllRoundCoins m steps)
  | [] => ⟨()⟩
  | _step :: rest =>
      letI := instNonemptyAllRoundCoins m rest
      ⟨⟨fun _ _ => 0, Classical.arbitrary _⟩⟩

private def activeSet {m k : Nat} (X : SparseSet m k) (mask : Fin m → Bool) : Finset (Fin m) :=
  X.val.filter fun e => mask e

private def playerInputSet {m k : Nat} (p : Player) (S T : SparseSet m k) : SparseSet m k :=
  match p with
  | .alice => S
  | .bob => T

private def maskOfPlayer {m : Nat} (p : Player) (maskA maskB : Fin m → Bool) : Fin m → Bool :=
  match p with
  | .alice => maskA
  | .bob => maskB

private def asSet {m k : Nat} :
    ∀ p : Player, PlayerInput (SparseSet m k) (SparseSet m k) p → SparseSet m k
  | .alice, x => x
  | .bob, y => y

-- Multi-round Håstad–Wigderson protocol parameterized by a list of round specs and public coins.
private noncomputable def hwProtoList {m k : Nat} :
    (steps : List HWStepSpec) → AllRoundCoins m steps → (p : Player) → (padRem : Nat) →
    (Fin m → Bool) → (Fin m → Bool) →
    RoundCommProtocol (SparseSet m k) (SparseSet m k) Bool p (padRem + steps.length)
  | [], _, p, padRem, maskA, maskB =>
      finishWithLocalOut (X := SparseSet m k) (Y := SparseSet m k) p padRem
        (fun inp => decide (activeSet (asSet p inp) (maskOfPlayer p maskA maskB)).Nonempty)
  | step :: rest, (c0, coinsTail), p, padRem, maskA, maskB =>
      .sendMsg step.msgBits
        (fun inp =>
          let curr := activeSet (asSet p inp) (maskOfPlayer p maskA maskB)
          match firstCoverOpt c0 curr with
          | none => ⟨0, Nat.pow_pos (by decide)⟩
          | some t => ⟨t.val + 1, lt_of_lt_of_le (Nat.add_lt_add_right t.isLt 1) step.hl_bits⟩)
        (fun mv =>
          if h0 : mv.val = 0 then
            RoundCommProtocol.constProto true p.other (padRem + rest.length)
          else if hlt : mv.val - 1 < step.l then
            let t : Fin step.l := ⟨mv.val - 1, hlt⟩
            let nextA := match p with
              | .alice => maskA
              | .bob => fun e => maskA e && decide ((c0 t e).val = 0)
            let nextB := match p with
              | .alice => fun e => maskB e && decide ((c0 t e).val = 0)
              | .bob => maskB
            hwProtoList rest coinsTail p.other padRem nextA nextB
          else
            RoundCommProtocol.constProto true p.other (padRem + rest.length))

private theorem hwProtoList_totalBits_le {m k : Nat} :
    ∀ (steps : List HWStepSpec) (coins : AllRoundCoins m steps) (p : Player) (padRem : Nat)
      (maskA maskB : Fin m → Bool),
      (hwProtoList (k := k) steps coins p padRem maskA maskB).totalBits ≤
        (steps.map (·.msgBits)).sum + if padRem = 0 then 0 else 1
  | [], _, p, padRem, maskA, maskB => by
      dsimp only [hwProtoList, List.map_nil, List.sum_nil, Nat.zero_add]
      by_cases hpad : padRem = 0
      · subst hpad; cases p <;> rfl
      · simpa [hpad] using
          (finishWithLocalOut_bits (X := SparseSet m k) (Y := SparseSet m k) p padRem _).2
  | step :: rest, (c0, coinsTail), p, padRem, maskA, maskB => by
      dsimp only [hwProtoList, List.map_cons, List.sum_cons]
      calc step.msgBits + Finset.sup Finset.univ (fun mv : Fin (2 ^ step.msgBits) =>
            (if h0 : mv.val = 0 then
              RoundCommProtocol.constProto (X := SparseSet m k) (Y := SparseSet m k)
                true p.other (padRem + rest.length)
            else if hlt : mv.val - 1 < step.l then
              let t : Fin step.l := ⟨mv.val - 1, hlt⟩
              hwProtoList rest coinsTail p.other padRem
                (match p with | .alice => maskA | .bob => fun e => maskA e && decide ((c0 t e).val = 0))
                (match p with | .alice => fun e => maskB e && decide ((c0 t e).val = 0) | .bob => maskB)
            else
              RoundCommProtocol.constProto (X := SparseSet m k) (Y := SparseSet m k)
                true p.other (padRem + rest.length)).totalBits)
          ≤ step.msgBits + ((rest.map (·.msgBits)).sum + if padRem = 0 then 0 else 1) := by
            refine Nat.add_le_add_left (Finset.sup_le fun mv _ => ?_) step.msgBits
            by_cases h0 : mv.val = 0
            · simp only [h0, ↓reduceDIte]
              rw [(RoundCommProtocol.constProto_bits (X := SparseSet m k) (Y := SparseSet m k)
                true p.other (padRem + rest.length)).2]; omega
            · by_cases hlt : mv.val - 1 < step.l
              · simp only [h0, ↓reduceDIte, hlt]; exact hwProtoList_totalBits_le rest coinsTail p.other padRem _ _
              · simp only [h0, ↓reduceDIte, hlt]
                rw [(RoundCommProtocol.constProto_bits (X := SparseSet m k) (Y := SparseSet m k)
                  true p.other (padRem + rest.length)).2]; omega
        _ = step.msgBits + (rest.map (·.msgBits)).sum + (if padRem = 0 then 0 else 1) := by omega

private def nextMaskA {m D : Nat} (p : Player) (row : Fin m → Fin D) (maskA : Fin m → Bool) : Fin m → Bool :=
  match p with | .alice => maskA | .bob => fun e => maskA e && decide ((row e).val = 0)

private def nextMaskB {m D : Nat} (p : Player) (row : Fin m → Fin D) (maskB : Fin m → Bool) : Fin m → Bool :=
  match p with | .alice => fun e => maskB e && decide ((row e).val = 0) | .bob => maskB

private theorem hwProtoList_step_eval {m k : Nat} (step : HWStepSpec) (rest : List HWStepSpec)
    (c0 : RoundCoins m step.l step.D) (coinsTail : AllRoundCoins m rest) (p : Player)
    (padRem : Nat) (maskA maskB : Fin m → Bool) (S T : SparseSet m k) :
    let curr := activeSet (playerInputSet p S T) (maskOfPlayer p maskA maskB)
    (hwProtoList (step :: rest) (c0, coinsTail) p padRem maskA maskB).eval S T =
      match firstCoverOpt c0 curr with
      | none => true
      | some t => (hwProtoList rest coinsTail p.other padRem
          (nextMaskA p (c0 t) maskA) (nextMaskB p (c0 t) maskB)).eval S T := by
  cases p <;> dsimp only [hwProtoList, asSet, playerInputSet, maskOfPlayer] <;>
    (change (RoundCommProtocol.sendMsg step.msgBits _ _).eval S T = _; rw [RoundCommProtocol.eval]) <;>
    · cases hfc : firstCoverOpt c0 _ with
      | none => simp only [↓reduceDIte]; exact RoundCommProtocol.constProto_eval true _ (padRem + rest.length) S T
      | some t =>
          have hne0 : t.val + 1 ≠ 0 := Nat.succ_ne_zero t.val
          have hlt : t.val + 1 - 1 < step.l := by simp [t.isLt]
          have ht_eq : (⟨t.val + 1 - 1, hlt⟩ : Fin step.l) = t := Fin.ext (by simp)
          dsimp only [nextMaskA, nextMaskB]; simp only [hne0, ↓reduceDIte, hlt, ht_eq]

private theorem hwProtoList_intersect_exact {m k : Nat} :
    ∀ (steps : List HWStepSpec) (coins : AllRoundCoins m steps) (p : Player) (padRem : Nat)
      (maskA maskB : Fin m → Bool) (S T : SparseSet m k) (e : Fin m),
      e ∈ activeSet S maskA → e ∈ activeSet T maskB →
      (hwProtoList steps coins p padRem maskA maskB).eval S T = true
  | [], _, p, padRem, maskA, maskB, S, T, e, heA, heB => by
      dsimp only [hwProtoList]
      cases p <;> [change (finishWithLocalOut .alice padRem _).eval S T = true;
          change (finishWithLocalOut .bob padRem _).eval S T = true] <;>
        rw [finishWithLocalOut_eval] <;> exact decide_eq_true ⟨e, by assumption⟩
  | step :: rest, (c0, coinsTail), p, padRem, maskA, maskB, S, T, e, heA, heB => by
      rw [hwProtoList_step_eval]
      cases hfc : firstCoverOpt c0 (activeSet (playerInputSet p S T) (maskOfPlayer p maskA maskB)) with
      | none => rfl
      | some t =>
          have he_curr : e ∈ activeSet (playerInputSet p S T) (maskOfPlayer p maskA maskB) := by
            cases p <;> assumption
          have hc0 : (c0 t e).val = 0 := congrArg Fin.val (firstCoverOpt_eq_some hfc e he_curr)
          have heA' : e ∈ activeSet S (nextMaskA p (c0 t) maskA) := by
            cases p
            · exact heA
            · simp only [nextMaskA, activeSet, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at heA ⊢
              exact ⟨heA.1, heA.2, hc0⟩
          have heB' : e ∈ activeSet T (nextMaskB p (c0 t) maskB) := by
            cases p
            · simp only [nextMaskB, activeSet, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at heB ⊢
              exact ⟨heB.1, heB.2, hc0⟩
            · exact heB
          exact hwProtoList_intersect_exact rest coinsTail p.other padRem _ _ S T e heA' heB'

private noncomputable def hwErrBound (k : Nat) : Nat → Nat → List HWStepSpec → ℝ
  | _, _, [] => 0
  | _, K_opp, [last] => Real.exp (-(k : ℝ)) + (K_opp : ℝ) / (last.D : ℝ)
  | K_curr, _, step :: nextStep :: rest' =>
      Real.exp (-(k : ℝ)) + (2 : ℝ) ^ (-(((step.targetK : ℝ) + 1) / 4)) +
        hwErrBound k step.targetK K_curr (nextStep :: rest')

private theorem hwErrBound_nonneg (k : Nat) : ∀ K_curr K_opp steps, 0 ≤ hwErrBound k K_curr K_opp steps
  | _, _, [] => le_rfl
  | _, _, [_] => by dsimp only [hwErrBound]; positivity
  | K_curr, _, step :: nextStep :: rest' => by
      dsimp only [hwErrBound]; have := hwErrBound_nonneg k step.targetK K_curr (nextStep :: rest'); positivity

private def HWSafe (k : Nat) : Nat → Nat → List HWStepSpec → Prop
  | _, _, [] => True
  | K_curr, _, [last] => (k : ℝ) ≤ (last.l : ℝ) * (1 / (last.D : ℝ)) ^ K_curr
  | K_curr, K_opp, step :: nextStep :: rest' =>
      (k : ℝ) ≤ (step.l : ℝ) * (1 / (step.D : ℝ)) ^ K_curr ∧
      2 * (K_opp : ℝ) / (step.D : ℝ) ≤ (step.targetK : ℝ) + 1 ∧
      HWSafe k step.targetK K_curr (nextStep :: rest')

private theorem filter_card_eq_hitCount {m D : Nat} [NeZero D] (B : Finset (Fin m)) (v : Fin m → Fin D) :
    (B.filter (fun e => decide (v e = 0) = true)).card =
      hitCount (fun j g => decide (g j = 0)) (fun j => v (B.equivFin.symm j).val) := by
  unfold hitCount PNP.IK10MomentMethodChernoffCore.hitSet
  refine Finset.card_bij (fun e _ => B.equivFin ⟨e, by simp_all⟩) ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, decide_eq_true_eq] at he; simp [he.2]
  · intro _ _ _ _ h; exact congrArg Subtype.val (B.equivFin.injective h)
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj
    refine ⟨(B.equivFin.symm j).val, Finset.mem_filter.mpr ⟨(B.equivFin.symm j).property, by simp [hj]⟩, by simp⟩

private theorem nextMasks_opp_card {m k D : Nat} [NeZero D] (p : Player)
    (row : Fin m → Fin D) (maskA maskB : Fin m → Bool) (S T : SparseSet m k) :
    activeSet (playerInputSet p.other S T) (maskOfPlayer p.other (nextMaskA p row maskA) (nextMaskB p row maskB)) =
      (activeSet (playerInputSet p.other S T) (maskOfPlayer p.other maskA maskB)).filter
        (fun e => decide (row e = 0) = true) := by
  have hmem : ∀ (X : Finset (Fin m)) (msk : Fin m → Bool) (e : Fin m),
      e ∈ X.filter (fun e => msk e && decide ((row e).val = 0)) ↔
        e ∈ ((X.filter fun e => msk e).filter fun e => decide (row e = 0) = true) :=
    fun X msk e => by
      simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, Fin.ext h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, congrArg Fin.val h3⟩⟩
  cases p <;> refine Finset.ext fun e => hmem _ _ e

private theorem nextMasks_curr_eq {m k D : Nat} [NeZero D] (p : Player)
    (row : Fin m → Fin D) (maskA maskB : Fin m → Bool) (S T : SparseSet m k) :
    activeSet (playerInputSet p.other.other S T)
      (maskOfPlayer p.other.other (nextMaskA p row maskA) (nextMaskB p row maskB)) =
      activeSet (playerInputSet p S T) (maskOfPlayer p maskA maskB) := by
  cases p <;> rfl

private theorem probEvent_unif_equiv {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (e : Ω₁ ≃ Ω₂) (P : Ω₁ → Prop) (Q : Ω₂ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ ω, P ω ↔ Q (e ω)) : probEvent (unifProbDist Ω₁) P = probEvent (unifProbDist Ω₂) Q := by
  have hc : (Fintype.card Ω₁ : ℝ) = (Fintype.card Ω₂ : ℝ) := congrArg Nat.cast (Fintype.card_congr e)
  unfold probEvent unifProbDist
  refine Fintype.sum_equiv e _ _ fun ω => ?_
  by_cases hP : P ω
  · have hQ : Q (e ω) := (h ω).mp hP; simp [hP, hQ, hc]
  · have hQ : ¬ Q (e ω) := mt (h ω).mpr hP; simp [hP, hQ]

private theorem probEvent_allRoundCoins_head {m : Nat} (step : HWStepSpec) (rest : List HWStepSpec)
    (P : AllRoundCoins m (step :: rest) → Prop) (Q : RoundCoins m step.l step.D → Prop)
    [DecidablePred P] [DecidablePred Q] (hiff : ∀ coins, P coins ↔ Q coins.1) :
    probEvent (unifProbDist (AllRoundCoins m (step :: rest))) P =
      probEvent (unifProbDist (RoundCoins m step.l step.D)) Q := by
  let e : AllRoundCoins m (step :: rest) ≃ RoundCoins m step.l step.D × AllRoundCoins m rest :=
    { toFun := fun c => c, invFun := fun c => c, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact probEvent_eq_of_equiv_fst e P Q hiff

private theorem hwProtoList_disjoint_err {m k : Nat} :
    ∀ (steps : List HWStepSpec) (p : Player) (padRem : Nat) (maskA maskB : Fin m → Bool)
      (S T : SparseSet m k) (K_curr K_opp : Nat),
      steps ≠ [] → Disjoint S.val T.val →
      (activeSet (playerInputSet p S T) (maskOfPlayer p maskA maskB)).card ≤ K_curr →
      (activeSet (playerInputSet p.other S T) (maskOfPlayer p.other maskA maskB)).card ≤ K_opp →
      HWSafe k K_curr K_opp steps →
      probEvent (unifProbDist (AllRoundCoins m steps))
          (fun coins => (hwProtoList steps coins p padRem maskA maskB).eval S T = true) ≤
        hwErrBound k K_curr K_opp steps
  | [], _, _, _, _, _, _, _, _, hne, _, _, _, _ => False.elim (hne rfl)
  | step :: rest, p, padRem, maskA, maskB, S, T, K_curr, K_opp, _, hDisj, hKc, hKo, hSafe => by
      classical
      let curr := activeSet (playerInputSet p S T) (maskOfPlayer p maskA maskB)
      let opp := activeSet (playerInputSet p.other S T) (maskOfPlayer p.other maskA maskB)
      have hDisj_co : Disjoint curr opp := by
        cases p
        · exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hDisj)
        · exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hDisj.symm)
      have hD_pos : (0 : ℝ) < (step.D : ℝ) := Nat.cast_pos.mpr (NeZero.pos step.D)
      have h1D_le1 : 1 / (step.D : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (by have := step.hD; omega : 1 ≤ step.D)) hD_pos.le
      have hnone_err : ∀ (hl_req : (k : ℝ) ≤ (step.l : ℝ) * (1 / (step.D : ℝ)) ^ K_curr),
          probEvent (unifProbDist (RoundCoins m step.l step.D))
              (fun c0 => firstCoverOpt c0 curr = none) ≤ Real.exp (-(k : ℝ)) := by
        intro hl_req
        have hnc := prob_noCover_le (m := m) (l := step.l) (D := step.D) curr
        have heq_none :
            probEvent (unifProbDist (RoundCoins m step.l step.D)) (fun c0 => firstCoverOpt c0 curr = none) =
              probEvent (unifProbDist (RoundCoins m step.l step.D))
                (fun c0 => ∀ t : Fin step.l, ¬ ∀ e ∈ curr, c0 t e = 0) :=
          by unfold probEvent; exact Finset.sum_congr rfl fun c0 _ => by simp [firstCoverOpt_eq_none]
        have hpow_le : (1 / (step.D : ℝ)) ^ K_curr ≤ (1 / (step.D : ℝ)) ^ curr.card :=
          pow_le_pow_of_le_one (by positivity) h1D_le1 hKc
        have hkl_ge := le_trans hl_req (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
        rw [heq_none]; exact le_trans hnc (Real.exp_le_exp.mpr (by linarith))
      match rest with
      | [] =>
          have hSafe1 : (k : ℝ) ≤ (step.l : ℝ) * (1 / (step.D : ℝ)) ^ K_curr := hSafe
          let E_hit_c0 : RoundCoins m step.l step.D → Prop := fun c0 =>
            ∃ t₀ : Fin step.l, firstCoverOpt c0 curr = some t₀ ∧
              1 ≤ hitCount (fun j g => decide (g j = 0)) (fun j => c0 t₀ (opp.equivFin.symm j).val)
          let E_none : AllRoundCoins m [step] → Prop := fun coins => firstCoverOpt coins.1 curr = none
          let E_hit : AllRoundCoins m [step] → Prop := fun coins => E_hit_c0 coins.1
          have hEvSub : ∀ coins : AllRoundCoins m [step],
              (hwProtoList [step] coins p padRem maskA maskB).eval S T = true →
              E_none coins ∨ E_hit coins := by
            rintro ⟨c0, _⟩ heval; rw [hwProtoList_step_eval] at heval
            cases hfc : firstCoverOpt c0 curr with
            | none => exact Or.inl hfc
            | some t₀ =>
                right; refine ⟨t₀, hfc, ?_⟩
                rw [hfc] at heval; dsimp only [hwProtoList] at heval
                change (finishWithLocalOut p.other padRem _).eval S T = true at heval
                rw [finishWithLocalOut_eval] at heval
                have hev_non : (activeSet (playerInputSet p.other S T)
                    (maskOfPlayer p.other (nextMaskA p (c0 t₀) maskA) (nextMaskB p (c0 t₀) maskB))).Nonempty := by
                  cases p <;> exact decide_eq_true_eq.mp heval
                rw [nextMasks_opp_card] at hev_non; rw [← filter_card_eq_hitCount opp (c0 t₀)]
                exact Finset.card_pos.mpr hev_non
          have hprob_none : probEvent (unifProbDist (AllRoundCoins m [step])) E_none ≤ Real.exp (-(k : ℝ)) := by
            rw [probEvent_allRoundCoins_head step [] E_none (fun c0 => firstCoverOpt c0 curr = none)
              (fun _ => Iff.rfl)]
            exact hnone_err hSafe1
          have hprob_hit : probEvent (unifProbDist (AllRoundCoins m [step])) E_hit ≤
              (K_opp : ℝ) / (step.D : ℝ) := by
            rw [probEvent_allRoundCoins_head step [] E_hit E_hit_c0 (fun _ => Iff.rfl)]
            exact prob_roundCoins_hit_split_le curr opp hDisj_co _ ((K_opp : ℝ) / (step.D : ℝ)) (by positivity)
              (le_trans (prob_hitCount_fin_ge_one_le opp.card step.D)
                (div_le_div_of_nonneg_right (by exact_mod_cast hKo) hD_pos.le))
          have hsub := probEvent_mono (unifProbDist (AllRoundCoins m [step])) hEvSub
          have hor := probEvent_or_le (unifProbDist (AllRoundCoins m [step])) E_none E_hit
          dsimp only [hwErrBound]; linarith
      | nextStep :: rest' =>
          obtain ⟨hl_req, hch_req, hSafe_tail⟩ := hSafe
          let restList := nextStep :: rest'
          let E_none : AllRoundCoins m (step :: restList) → Prop := fun coins => firstCoverOpt coins.1 curr = none
          let E_big : AllRoundCoins m (step :: restList) → Prop := fun coins =>
            ∃ t₀ : Fin step.l, firstCoverOpt coins.1 curr = some t₀ ∧
              step.targetK + 1 ≤ hitCount (fun j g => decide (g j = 0))
                (fun j => coins.1 t₀ (opp.equivFin.symm j).val)
          let E_rest : AllRoundCoins m (step :: restList) → Prop := fun coins =>
            ∃ t₀ : Fin step.l, firstCoverOpt coins.1 curr = some t₀ ∧
              hitCount (fun j g => decide (g j = 0)) (fun j => coins.1 t₀ (opp.equivFin.symm j).val) ≤ step.targetK ∧
              (hwProtoList restList coins.2 p.other padRem
                (nextMaskA p (coins.1 t₀) maskA) (nextMaskB p (coins.1 t₀) maskB)).eval S T = true
          have hEvSub : ∀ coins : AllRoundCoins m (step :: restList),
              (hwProtoList (step :: restList) coins p padRem maskA maskB).eval S T = true →
              E_none coins ∨ (E_big coins ∨ E_rest coins) := by
            rintro ⟨c0, coinsTail⟩ heval; rw [hwProtoList_step_eval] at heval
            cases hfc : firstCoverOpt c0 curr with
            | none => exact Or.inl hfc
            | some t₀ =>
                right; rw [hfc] at heval; dsimp only at heval
                by_cases hgt : step.targetK + 1 ≤ hitCount (fun j g => decide (g j = 0))
                    (fun j => c0 t₀ (opp.equivFin.symm j).val)
                · exact Or.inl ⟨t₀, hfc, hgt⟩
                · exact Or.inr ⟨t₀, hfc, Nat.le_of_not_lt hgt, heval⟩
          have hprob_none : probEvent (unifProbDist (AllRoundCoins m (step :: restList))) E_none ≤
              Real.exp (-(k : ℝ)) := by
            rw [probEvent_allRoundCoins_head step restList E_none (fun c0 => firstCoverOpt c0 curr = none)
              (fun _ => Iff.rfl)]
            exact hnone_err hl_req
          have hprob_big : probEvent (unifProbDist (AllRoundCoins m (step :: restList))) E_big ≤
              (2 : ℝ) ^ (-(((step.targetK : ℝ) + 1) / 4)) := by
            rw [probEvent_allRoundCoins_head step restList E_big (fun c0 => ∃ t₀ : Fin step.l,
              firstCoverOpt c0 curr = some t₀ ∧
              step.targetK + 1 ≤ hitCount (fun j g => decide (g j = 0))
                (fun j => c0 t₀ (opp.equivFin.symm j).val)) (fun _ => Iff.rfl)]
            exact prob_roundCoins_hit_split_le curr opp hDisj_co _ ((2 : ℝ) ^ (-(((step.targetK : ℝ) + 1) / 4)))
              (by positivity) (prob_hitCount_fin_gt_le step.hD
                (le_trans (div_le_div_of_nonneg_right
                  (by exact_mod_cast Nat.mul_le_mul_left 2 hKo) hD_pos.le) hch_req))
          have hprob_rest : probEvent (unifProbDist (AllRoundCoins m (step :: restList))) E_rest ≤
              hwErrBound k step.targetK K_curr restList := by
            let eProd : AllRoundCoins m (step :: restList) ≃
                RoundCoins m step.l step.D × AllRoundCoins m restList :=
              { toFun := fun c => c, invFun := fun c => c, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            rw [probEvent_unif_equiv eProd E_rest (fun p => E_rest p) (fun _ => Iff.rfl)]
            refine probEvent_cond_fst (P := fun c0 coinsTail => E_rest (c0, coinsTail))
              (hwErrBound k step.targetK K_curr restList) fun c0 => ?_
            cases hfc : firstCoverOpt c0 curr with
            | none =>
                rw [show probEvent (unifProbDist (AllRoundCoins m restList))
                    (fun coinsTail => E_rest (c0, coinsTail)) = 0 by
                  unfold probEvent; refine Finset.sum_eq_zero fun coinsTail _ => ?_
                  simp [show ¬ E_rest (c0, coinsTail) by rintro ⟨t₀, ht₀, _⟩; rw [hfc] at ht₀; cases ht₀]]
                exact hwErrBound_nonneg k step.targetK K_curr restList
            | some t₀ =>
                by_cases hcard : hitCount (fun j g => decide (g j = 0))
                    (fun j => c0 t₀ (opp.equivFin.symm j).val) ≤ step.targetK
                · have hsub_le : probEvent (unifProbDist (AllRoundCoins m restList))
                      (fun coinsTail => E_rest (c0, coinsTail)) ≤
                      probEvent (unifProbDist (AllRoundCoins m restList)) (fun coinsTail =>
                        (hwProtoList restList coinsTail p.other padRem
                          (nextMaskA p (c0 t₀) maskA) (nextMaskB p (c0 t₀) maskB)).eval S T = true) :=
                    probEvent_mono _ fun coinsTail ⟨t₁, ht₁, _, hev⟩ => by
                      rw [hfc] at ht₁; obtain ⟨rfl⟩ := Option.some.inj ht₁; exact hev
                  have hnew_c : (activeSet (playerInputSet p.other S T)
                      (maskOfPlayer p.other (nextMaskA p (c0 t₀) maskA)
                        (nextMaskB p (c0 t₀) maskB))).card ≤ step.targetK := by
                    rw [nextMasks_opp_card, filter_card_eq_hitCount opp (c0 t₀)]; exact hcard
                  have hnew_o : (activeSet (playerInputSet p.other.other S T)
                      (maskOfPlayer p.other.other (nextMaskA p (c0 t₀) maskA)
                        (nextMaskB p (c0 t₀) maskB))).card ≤ K_curr := by
                    rw [nextMasks_curr_eq]; exact hKc
                  exact le_trans hsub_le (hwProtoList_disjoint_err restList p.other padRem
                    (nextMaskA p (c0 t₀) maskA) (nextMaskB p (c0 t₀) maskB) S T
                    step.targetK K_curr (by simp [restList]) hDisj hnew_c hnew_o hSafe_tail)
                · rw [show probEvent (unifProbDist (AllRoundCoins m restList))
                      (fun coinsTail => E_rest (c0, coinsTail)) = 0 by
                    unfold probEvent; refine Finset.sum_eq_zero fun coinsTail _ => ?_
                    simp [show ¬ E_rest (c0, coinsTail) by
                      rintro ⟨t₁, ht₁, hle, _⟩; rw [hfc] at ht₁; obtain ⟨rfl⟩ := Option.some.inj ht₁; exact hcard hle]]
                  exact hwErrBound_nonneg k step.targetK K_curr restList
          have hsub := probEvent_mono (unifProbDist (AllRoundCoins m (step :: restList))) hEvSub
          have hor1 := probEvent_or_le (unifProbDist (AllRoundCoins m (step :: restList)))
            E_none (fun x => E_big x ∨ E_rest x)
          have hor2 := probEvent_or_le (unifProbDist (AllRoundCoins m (step :: restList))) E_big E_rest
          dsimp only [hwErrBound]; linarith

/-! ### Exact Parameter Schedule and `st13_theorem1_sparse_disj_ub` -/

private theorem expIterN_ge_three {r u : Nat} (hu : 3 ≤ u) : 3 ≤ expIterN r u := by
  induction r with
  | zero => simpa [expIterN] using hu
  | succ r _ => have := @Nat.lt_two_pow_self (expIterN r u); change 3 ≤ 2 ^ expIterN r u; omega

private theorem expIterN_ge_eight {r u : Nat} (hr : 1 ≤ r) (hu : 3 ≤ u) : 8 ≤ expIterN r u := by
  cases r with
  | zero => omega
  | succ r => calc 8 = 2 ^ 3 := by decide
    _ ≤ 2 ^ expIterN r u := Nat.pow_le_pow_right (by decide) (expIterN_ge_three hu)

private noncomputable def hwKReal (k u i : Nat) : ℝ :=
  if i ≤ 1 then (k : ℝ) else (16 * (k : ℝ)) / ((2 : ℝ) ^ i * (expIterN (i - 1) u : ℝ))

private noncomputable def hwKFloor (k u i : Nat) : Nat := Nat.floor (hwKReal k u i)

private theorem hwKReal_nonneg (k u i : Nat) : 0 ≤ hwKReal k u i := by
  unfold hwKReal; split_ifs <;> positivity

private theorem hwKReal_le_k {k u i : Nat} (hu : 3 ≤ u) : hwKReal k u i ≤ (k : ℝ) := by
  unfold hwKReal
  split_ifs with hi
  · exact le_rfl
  · have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ i)
    have hexp : (8 : ℝ) ≤ (expIterN (i - 1) u : ℝ) := by exact_mod_cast expIterN_ge_eight (by omega) hu
    have hden : (16 : ℝ) ≤ (2 : ℝ) ^ i * (expIterN (i - 1) u : ℝ) := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]

private theorem two_mul_hwKReal_div_exp_le {k u i : Nat} (hi : 1 ≤ i) (hu : 3 ≤ u) :
    2 * hwKReal k u (i - 1) / (expIterN i u : ℝ) ≤ hwKReal k u (i + 1) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hEi_pos : (0 : ℝ) < (expIterN i u : ℝ) := Nat.cast_pos.mpr (expIterN_pos (Or.inl hi))
  by_cases hi1 : i = 1
  · subst hi1
    simp only [hwKReal, Nat.sub_self, Nat.zero_le, ↓reduceIte, show ¬ (2 ≤ 1) by omega, Nat.add_sub_cancel]
    rw [div_le_div_iff₀ hEi_pos (by positivity)]
    have h22 : (2 : ℝ) ^ (1 + 1) = 4 := by norm_num
    rw [h22]; nlinarith
  · by_cases hi2 : i = 2
    · subst hi2
      simp only [hwKReal, show 2 - 1 ≤ 1 by omega, ↓reduceIte, show ¬ (2 + 1 ≤ 1) by omega, Nat.add_sub_cancel]
      rw [div_le_div_iff₀ hEi_pos (by positivity)]
      have h23 : (2 : ℝ) ^ (2 + 1) = 8 := by norm_num
      rw [h23]; nlinarith
    · have hE2 : (8 : ℝ) ≤ (expIterN (i - 2) u : ℝ) := by exact_mod_cast expIterN_ge_eight (by omega) hu
      have hE2_pos : (0 : ℝ) < (expIterN (i - 2) u : ℝ) := by linarith
      simp only [hwKReal, show ¬ (i - 1 ≤ 1) by omega, show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [show i - 1 - 1 = i - 2 by omega, mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2_eq : (2 : ℝ) ^ (i + 1) = 4 * (2 : ℝ) ^ (i - 1) := by
        rw [show i + 1 = 2 + (i - 1) by omega, pow_add]; norm_num
      rw [h2_eq]
      have hmul : 64 * (k : ℝ) ≤ 8 * (expIterN (i - 2) u : ℝ) * (k : ℝ) := by nlinarith
      have hpos : 0 ≤ (2 : ℝ) ^ (i - 1) * (expIterN i u : ℝ) := by positivity
      nlinarith

private theorem two_mul_nat_ge_eight_le_two_pow {m : Nat} (hm : 8 ≤ m) : 4 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem hwKReal_step_ratio {k u s : Nat} (hs : 2 ≤ s) (hu : 3 ≤ u) :
    8 * hwKReal k u (s + 1) ≤ hwKReal k u s := by
  simp only [hwKReal, show ¬ (s ≤ 1) by omega, show ¬ (s + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
  have hm8 : 8 ≤ expIterN (s - 1) u := expIterN_ge_eight (by omega) hu
  have h4m : 4 * expIterN (s - 1) u ≤ 2 ^ expIterN (s - 1) u := two_mul_nat_ge_eight_le_two_pow hm8
  have hEs : expIterN s u = 2 ^ expIterN (s - 1) u := by obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩; rfl
  have h4m_r : 4 * (expIterN (s - 1) u : ℝ) ≤ (expIterN s u : ℝ) := by exact_mod_cast hEs ▸ h4m
  have hEs_pos : (0 : ℝ) < (expIterN s u : ℝ) := Nat.cast_pos.mpr (expIterN_pos (Or.inl (by omega)))
  have hEm1_pos : (0 : ℝ) < (expIterN (s - 1) u : ℝ) := Nat.cast_pos.mpr (expIterN_pos (Or.inl (by omega)))
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc 8 * (16 * (k : ℝ)) * ((2 : ℝ) ^ s * (expIterN (s - 1) u : ℝ))
      = 16 * (k : ℝ) * (2 : ℝ) ^ s * (2 * (4 * (expIterN (s - 1) u : ℝ))) := by ring
    _ ≤ 16 * (k : ℝ) * (2 : ℝ) ^ s * (2 * (expIterN s u : ℝ)) := by gcongr
    _ = 16 * (k : ℝ) * ((2 : ℝ) ^ (s + 1) * (expIterN s u : ℝ)) := by rw [pow_succ]; ring

private theorem sum_div_two_pow_le_eight_mul (k n : Nat) :
    (∑ j ∈ Finset.range n, (16 * k) / 2 ^ (j + 2)) + (16 * k) / 2 ^ (n + 1) ≤ 8 * k := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
      rw [Finset.sum_range_succ, show n + 1 + 1 = n + 2 by omega]
      have hhalf : 2 * ((16 * k) / 2 ^ (n + 2)) ≤ (16 * k) / 2 ^ (n + 1) := by
        rw [show 2 ^ (n + 2) = 2 ^ (n + 1) * 2 by rw [Nat.pow_succ], ← Nat.div_div_eq_div_mul]; omega
      omega

private theorem clog_mul_two_pow_add_one_le (a b : Nat) (_ha : 1 ≤ a) :
    Nat.clog 2 (a * 2 ^ b + 1) ≤ b + Nat.log 2 a + 1 := by
  refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
  have hmul : a * 2 ^ b < 2 ^ (b + Nat.log 2 a + 1) := by
    calc a * 2 ^ b < 2 ^ (Nat.log 2 a + 1) * 2 ^ b :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) a) (Nat.pow_pos (by decide))
      _ = 2 ^ (b + Nat.log 2 a + 1) := by rw [← pow_add]; congr 1; omega
  omega

private theorem log_add_one_le_of_ge64 {k : Nat} (hk : 64 ≤ k) : Nat.log 2 k + 1 ≤ k := by
  have hL6 : 6 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hind : ∀ L, 6 ≤ L → L + 1 ≤ 2 ^ L := fun L hL => by
    induction L, hL using Nat.le_induction with
    | base => decide
    | succ L _ ih => rw [Nat.pow_succ]; omega
  exact le_trans (hind _ hL6) (Nat.pow_log_le_self 2 (by omega))

private theorem two_mul_log_sq_le {k : Nat} (hk : 64 ≤ k) : (Nat.log 2 k + 1) * (Nat.log 2 k + 3) ≤ 2 * k := by
  have hL6 : 6 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hind : ∀ L, 6 ≤ L → (L + 1) * (L + 3) ≤ 2 * 2 ^ L := fun L hL => by
    induction L, hL using Nat.le_induction with
    | base => decide
    | succ L _ ih =>
        rw [show 2 * 2 ^ (L + 1) = 2 * (2 * 2 ^ L) by rw [Nat.pow_succ]; ring]
        nlinarith
  exact le_trans (hind _ hL6) (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))

private theorem geom_half_sum_le {f : Nat → ℝ} {len : Nat} {B : ℝ}
    (hB : 0 ≤ B) (hstep : ∀ j, j + 1 < len → 0 ≤ f j ∧ f j ≤ f (j + 1) / 2)
    (hlast : 0 < len → 0 ≤ f (len - 1) ∧ f (len - 1) ≤ B) :
    ∑ j ∈ Finset.range len, f j ≤ 2 * B := by
  have hmain : ∀ m ≤ len, m = 0 ∨ ∑ j ∈ Finset.range m, f j ≤ 2 * f (m - 1) := by
    intro m hm
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
        right
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self]
          by_cases h1 : 1 < len
          · linarith [(hstep 0 h1).1]
          · obtain rfl : len = 1 := by omega
            linarith [show 0 ≤ f 0 from by simpa using (hlast Nat.one_pos).1]
        · rcases ih (Nat.le_of_succ_le hm) with h0 | ihm
          · exact absurd h0 hm0
          · have hprev := hstep (m - 1) (by omega)
            have hm1 : m - 1 + 1 = m := by omega
            rw [hm1] at hprev; rw [Finset.sum_range_succ, Nat.add_sub_cancel]; linarith
  cases Nat.eq_zero_or_pos len with
  | inl h0 => subst h0; simp; linarith
  | inr hpos =>
      rcases hmain len le_rfl with h0 | hle
      · omega
      · exact le_trans hle (by linarith [(hlast hpos).2])

private theorem four_pow_neg_le_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    (2 : ℝ) ^ (-(2 * x)) ≤ Real.exp (-x) := by
  have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he12 : Real.exp (1 / 2) ≤ 2 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    by_contra hlt; push Not at hlt
    have hgt4 : (4 : ℝ) < (Real.exp (1 / 2)) ^ 2 := by nlinarith [Real.exp_pos (1 / 2)]
    linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    rw [← Real.log_exp (1 / 2)]; exact Real.log_le_log (Real.exp_pos _) he12
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by nlinarith)

private theorem exp_eight_le_6561 : Real.exp 8 ≤ 6561 := by
  have he1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hpow : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]; calc (Real.exp 1) ^ 8 ≤ (3 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le he1 8
    _ = 6561 := by norm_num

private noncomputable def hwStepAt (k u r_eff : Nat) (hasCut : Bool)
    (hk : 64 ≤ k) (hu : 3 ≤ u) (i : Nat) (hi : 1 ≤ i) : HWStepSpec :=
  if _hcut : i = r_eff ∧ hasCut = true then
    let b := Nat.ceil (3 * Real.sqrt k)
    let l := k * 2 ^ (25 * k)
    { l := l, hl := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
      D := 2 ^ b
      hD := by
        have hsqrt : (8 : ℝ) ≤ Real.sqrt k := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
        have hb : 24 ≤ b := by
          exact_mod_cast le_trans (by norm_num : (24 : ℝ) ≤ 3 * 8) (le_trans (by linarith) (Nat.le_ceil _))
        calc 2 ≤ 2 ^ 24 := by decide
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
      msgBits := Nat.clog 2 (l + 1), hl_bits := Nat.le_pow_clog (by decide) _, targetK := 0 }
  else if _hi1 : i = 1 then
    let D := expIterN 1 u
    let l := k * D ^ k
    { l := l, hl := Nat.mul_pos (by omega) (Nat.pow_pos (expIterN_pos (Or.inl (by omega))))
      D := D, hD := by have := expIterN_ge_eight (r := 1) (by omega) hu; omega
      msgBits := Nat.clog 2 (l + 1), hl_bits := Nat.le_pow_clog (by decide) _
      targetK := if r_eff = 1 then 0 else if r_eff = 2 ∧ hasCut = true then Nat.floor (8 * Real.sqrt k)
        else hwKFloor k u 2 }
  else
    let D := expIterN i u
    let l := k * 2 ^ (16 * k / 2 ^ i + 1)
    { l := l, hl := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
      D := D, hD := by have := expIterN_ge_eight hi hu; omega
      msgBits := Nat.clog 2 (l + 1), hl_bits := Nat.le_pow_clog (by decide) _
      targetK := if i = r_eff then 0 else if i + 1 = r_eff ∧ hasCut = true then Nat.floor (8 * Real.sqrt k)
        else hwKFloor k u (i + 1) }

private noncomputable def hwStepsFrom (k u r_eff : Nat) (hasCut : Bool)
    (hk : 64 ≤ k) (hu : 3 ≤ u) : (i rem : Nat) → 1 ≤ i → List HWStepSpec
  | _, 0, _ => []
  | i, rem + 1, hi => hwStepAt k u r_eff hasCut hk hu i hi :: hwStepsFrom k u r_eff hasCut hk hu (i + 1) rem (by omega)

private theorem hwStepsFrom_length (k u r_eff : Nat) (hasCut : Bool) (hk : 64 ≤ k) (hu : 3 ≤ u) :
    ∀ (i rem : Nat) (hi : 1 ≤ i), (hwStepsFrom k u r_eff hasCut hk hu i rem hi).length = rem
  | _, 0, _ => rfl
  | i, rem + 1, hi => by dsimp only [hwStepsFrom, List.length_cons]; rw [hwStepsFrom_length _ _ _ _ _ _ (i + 1) rem]

private theorem hwStep_targetK_eq {k u r_eff : Nat} {hasCut : Bool} {hk : 64 ≤ k} {hu : 3 ≤ u}
    {i : Nat} (hi : 1 ≤ i) (hlt : i < r_eff) :
    (hwStepAt k u r_eff hasCut hk hu i hi).targetK =
      (if i + 1 = r_eff ∧ hasCut = true then Nat.floor (8 * Real.sqrt k) else hwKFloor k u (i + 1)) := by
  have hnc : ¬ (i = r_eff ∧ hasCut = true) := by omega
  by_cases hi1 : i = 1
  · subst hi1
    simp only [hwStepAt, hnc, ↓reduceDIte, ↓reduceIte, show r_eff ≠ 1 by omega]
    by_cases hr2 : r_eff = 2 ∧ hasCut = true <;> simp [hr2, eq_comm]
  · simp only [hwStepAt, hnc, ↓reduceDIte, hi1]
    split_ifs with h1 <;> first | exact absurd h1 (by omega) | rfl

private theorem hwStepAt_cover_safe {k u r_eff : Nat} (hasCut : Bool) (hk : 64 ≤ k) (hu : 3 ≤ u)
    {i : Nat} (hi : 1 ≤ i) :
    let step := hwStepAt k u r_eff hasCut hk hu i hi
    let K_curr := if i = r_eff ∧ hasCut = true then Nat.floor (8 * Real.sqrt k) else hwKFloor k u i
    (k : ℝ) ≤ (step.l : ℝ) * (1 / (step.D : ℝ)) ^ K_curr := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt k := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have h8sqrt : 8 * Real.sqrt k ≤ (k : ℝ) := by nlinarith [Real.sq_sqrt hk_pos.le]
  by_cases hcut : i = r_eff ∧ hasCut = true
  · simp only [hwStepAt, hcut, and_self, ↓reduceDIte, ↓reduceIte]
    set b := Nat.ceil (3 * Real.sqrt k); set K := Nat.floor (8 * Real.sqrt k)
    have hexp_le : (b : ℝ) * (K : ℝ) ≤ ((25 * k : Nat) : ℝ) := by
      have h1 : (b : ℝ) * (K : ℝ) ≤ (3 * Real.sqrt k + 1) * (8 * Real.sqrt k) :=
        mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le (Nat.floor_le (by positivity))
          (Nat.cast_nonneg _) (by positivity)
      rw [show (3 * Real.sqrt k + 1) * (8 * Real.sqrt k) = 24 * Real.sqrt k ^ 2 + 8 * Real.sqrt k by ring,
        Real.sq_sqrt hk_pos.le] at h1
      push_cast; linarith
    have hpow_le : (2 ^ b) ^ K ≤ 2 ^ (25 * k) := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by exact_mod_cast hexp_le)
    have hnat_mul : k * (2 ^ b) ^ K ≤ k * 2 ^ (25 * k) := Nat.mul_le_mul_left k hpow_le
    have hD_pos : (0 : ℝ) < ((2 ^ b : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hD_pos _)]
    exact_mod_cast hnat_mul
  · by_cases hi1 : i = 1
    · subst hi1; simp only [hwStepAt, hcut, ↓reduceDIte, ↓reduceIte]
      have hK1 : hwKFloor k u 1 = k := by simp [hwKFloor, hwKReal]
      have hD_pos : (0 : ℝ) < (expIterN 1 u : ℝ) := Nat.cast_pos.mpr (expIterN_pos (Or.inl (by omega)))
      rw [hK1]; push_cast; rw [one_div, inv_pow, ← div_eq_mul_inv, mul_div_cancel_right₀ _ (pow_ne_zero _ hD_pos.ne')]
    · simp only [hwStepAt, hcut, ↓reduceDIte, hi1, ↓reduceIte]
      have hEm1_pos : (0 : ℝ) < (expIterN (i - 1) u : ℝ) := by exact_mod_cast expIterN_pos (Or.inl (by omega))
      have hEi_eq : expIterN i u = 2 ^ expIterN (i - 1) u := by
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩; rfl
      have hD_pos : (0 : ℝ) < (expIterN i u : ℝ) := Nat.cast_pos.mpr (expIterN_pos (Or.inl hi))
      have hDK_le : (expIterN i u : ℝ) ^ (hwKFloor k u i) ≤ (expIterN i u : ℝ) ^ hwKReal k u i := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_of_lt (expIterN_pos (Or.inl hi)))
          (Nat.floor_le (hwKReal_nonneg k u i))
      have hDrpow : (expIterN i u : ℝ) ^ hwKReal k u i = (2 : ℝ) ^ ((16 * (k : ℝ)) / (2 : ℝ) ^ i) := by
        have hEi_r : (expIterN i u : ℝ) = (2 : ℝ) ^ (expIterN (i - 1) u : ℝ) := by rw [hEi_eq]; norm_cast
        rw [hEi_r, ← Real.rpow_mul (by norm_num)]
        simp only [hwKReal, show ¬ (i ≤ 1) by omega, ↓reduceIte]; congr 1; field_simp [hEm1_pos.ne']
      have hdiv_lt : (16 * (k : ℝ)) / (2 : ℝ) ^ i < ((16 * k / 2 ^ i : Nat) : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        exact_mod_cast (by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.lt_div_mul_add (a := 16 * k) (Nat.pow_pos (by decide)) :
          16 * k < (16 * k / 2 ^ i + 1) * 2 ^ i)
      have h2pow_le : (2 : ℝ) ^ ((16 * (k : ℝ)) / (2 : ℝ) ^ i) ≤ ((2 ^ (16 * k / 2 ^ i + 1) : Nat) : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hdiv_lt.le
        have h2 : (2 : ℝ) ^ (((16 * k / 2 ^ i : Nat) : ℝ) + 1) = ((2 ^ (16 * k / 2 ^ i + 1) : Nat) : ℝ) := by
          rw [show (((16 * k / 2 ^ i : Nat) : ℝ) + 1) = ((16 * k / 2 ^ i + 1 : Nat) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
          push_cast; rfl
        exact h1.trans h2.le
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hD_pos _)]
      calc (k : ℝ) * (expIterN i u : ℝ) ^ hwKFloor k u i
          ≤ (k : ℝ) * ((2 ^ (16 * k / 2 ^ i + 1) : Nat) : ℝ) :=
              mul_le_mul_of_nonneg_left (hDK_le.trans (hDrpow.trans_le h2pow_le)) hk_pos.le
        _ = ((k * 2 ^ (16 * k / 2 ^ i + 1) : Nat) : ℝ) := by push_cast; rfl

private theorem hwStepsFrom_safe {k u r_eff : Nat} (hasCut : Bool) (hk : 64 ≤ k) (hu : 3 ≤ u)
    (hcut_lt : hasCut = true → hwKReal k u r_eff < 8 * Real.sqrt k) :
    ∀ (i rem : Nat) (hi : 1 ≤ i), i + rem = r_eff + 1 →
      let K_curr := if i = r_eff ∧ hasCut = true then Nat.floor (8 * Real.sqrt k) else hwKFloor k u i
      HWSafe k K_curr (hwKFloor k u (i - 1)) (hwStepsFrom k u r_eff hasCut hk hu i rem hi)
  | _, 0, _, _ => trivial
  | i, rem + 1, hi, hsum => by
      dsimp only [hwStepsFrom]
      have hcov := hwStepAt_cover_safe (r_eff := r_eff) hasCut hk hu hi
      cases rem with
      | zero => exact hcov
      | succ rem' =>
          have hnotcut : ¬ (i = r_eff ∧ hasCut = true) := by omega
          have hih := hwStepsFrom_safe hasCut hk hu hcut_lt (i + 1) (rem' + 1) (by omega) (by omega)
          have ht_eq := hwStep_targetK_eq (hk := hk) (hu := hu) (hasCut := hasCut) hi (by omega : i < r_eff)
          refine ⟨hcov, ?_, ?_⟩
          · have hKopp : (hwKFloor k u (i - 1) : ℝ) ≤ hwKReal k u (i - 1) := Nat.floor_le (hwKReal_nonneg k u (i - 1))
            have htarget_gt : hwKReal k u (i + 1) < ((hwStepAt k u r_eff hasCut hk hu i hi).targetK : ℝ) + 1 := by
              rw [ht_eq]; split_ifs with hnext
              · rw [hnext.1]; exact lt_trans (hcut_lt hnext.2) (Nat.lt_floor_add_one _)
              · exact Nat.lt_floor_add_one _
            have hD_eq : (hwStepAt k u r_eff hasCut hk hu i hi).D = expIterN i u := by
              by_cases hi1 : i = 1
              · simp [hwStepAt, hi1 ▸ hnotcut, hi1]
              · simp [hwStepAt, hnotcut, hi1]
            rw [hD_eq]
            have hdiv_le :
                2 * (hwKFloor k u (i - 1) : ℝ) / (expIterN i u : ℝ) ≤
                  2 * hwKReal k u (i - 1) / (expIterN i u : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
            exact ((hdiv_le.trans (two_mul_hwKReal_div_exp_le hi hu)).trans_lt htarget_gt).le
          · have hK_eq : (if i = r_eff ∧ hasCut = true then Nat.floor (8 * Real.sqrt k) else hwKFloor k u i) =
                hwKFloor k u i := by simp [hnotcut]
            rw [ht_eq, hK_eq]; rw [hwStepsFrom.eq_2, Nat.add_sub_cancel] at hih; exact hih

private theorem hwStepsFrom_tail_msgBits_le {k u r_eff : Nat} (hasCut : Bool) (hk : 64 ≤ k) (hu : 3 ≤ u) :
    ∀ (i rem : Nat) (hi : 2 ≤ i), i + rem = r_eff + 1 →
      ((hwStepsFrom k u r_eff hasCut hk hu i rem (by omega)).map (·.msgBits)).sum ≤
        (∑ j ∈ Finset.range rem, (16 * k) / 2 ^ (i + j)) +
          rem * (Nat.log 2 k + 2) + (if hasCut = true ∧ 1 ≤ rem then 25 * k else 0)
  | _, 0, _, _ => by simp [hwStepsFrom]
  | i, rem + 1, hi, hsum => by
      simp only [hwStepsFrom, List.map_cons, List.sum_cons]
      have ih := hwStepsFrom_tail_msgBits_le (r_eff := r_eff) hasCut hk hu (i + 1) rem (by omega) (by omega)
      have hstep_le : (hwStepAt k u r_eff hasCut hk hu i (by omega)).msgBits ≤
          (if i = r_eff ∧ hasCut = true then 25 * k else (16 * k) / 2 ^ i) + (Nat.log 2 k + 2) := by
        have hk_pos : 1 ≤ k := by omega
        have hi1 : i ≠ 1 := by omega
        dsimp only [hwStepAt]
        by_cases hcut : i = r_eff ∧ hasCut = true
        · simp only [hcut, and_self, ↓reduceDIte, ↓reduceIte]
          exact le_trans (clog_mul_two_pow_add_one_le k (25 * k) hk_pos) (by omega)
        · simp only [hcut, ↓reduceDIte, hi1, ↓reduceIte]
          have hcl := clog_mul_two_pow_add_one_le k (16 * k / 2 ^ i + 1) hk_pos; omega
      have hsum_split : (∑ j ∈ Finset.range (rem + 1), (16 * k) / 2 ^ (i + j)) =
          (16 * k) / 2 ^ i + ∑ j ∈ Finset.range rem, (16 * k) / 2 ^ (i + 1 + j) := by
        rw [Finset.sum_range_succ', Nat.add_zero]
        have : (∑ j ∈ Finset.range rem, (16 * k) / 2 ^ (i + (j + 1))) =
            ∑ j ∈ Finset.range rem, (16 * k) / 2 ^ (i + 1 + j) :=
          Finset.sum_congr rfl fun j _ => by congr 2; omega
        omega
      rw [hsum_split]
      by_cases hrem0 : rem = 0
      · subst hrem0
        rw [hwStepsFrom.eq_1]
        simp only [List.map_nil, List.sum_nil, Finset.range_zero, Finset.sum_empty, Nat.zero_add, Nat.add_zero]
        have h1 : (1 : Nat) ≤ 0 + 1 := by decide
        have hdiv_nn : 0 ≤ (16 * k) / 2 ^ r_eff := Nat.zero_le _
        by_cases hcut : hasCut = true
        · have hir : i = r_eff := by omega
          simp only [hir, hcut, h1, and_self, ↓reduceIte] at hstep_le ⊢; omega
        · have hcf : hasCut = false := Bool.eq_false_iff.mpr hcut
          simp only [hcf, Bool.false_eq_true, and_false, false_and, ↓reduceIte] at hstep_le ⊢; omega
      · have hnotcut : ¬ (i = r_eff ∧ hasCut = true) := by omega
        simp only [hnotcut, ↓reduceIte] at hstep_le
        have hsm : (rem + 1) * (Nat.log 2 k + 2) = rem * (Nat.log 2 k + 2) + (Nat.log 2 k + 2) :=
          Nat.succ_mul rem _
        rw [hsm]
        by_cases hcut : hasCut = true <;>
          simp only [hcut, Bool.false_eq_true, false_and, show 1 ≤ rem by omega,
            show 1 ≤ rem + 1 by omega, and_self, ↓reduceIte] at hstep_le ih ⊢ <;> omega

private theorem hwStepsFrom_msgBits_sum_le {k u r_eff : Nat} (hasCut : Bool)
    (hk : 64 ≤ k) (hu : 3 ≤ u) (hr_eff : 1 ≤ r_eff) (hr_log : r_eff ≤ Nat.log 2 k + 1)
    (hcut2 : hasCut = true → 2 ≤ r_eff) :
    ((hwStepsFrom k u r_eff hasCut hk hu 1 r_eff (by omega)).map (·.msgBits)).sum ≤ u * k + 37 * k := by
  have hk_pos : 1 ≤ k := by omega
  have hlog_le_k : Nat.log 2 k + 1 ≤ k := log_add_one_le_of_ge64 hk
  cases r_eff with
  | zero => omega
  | succ r' =>
      have hnotcut1 : ¬ (1 = r' + 1 ∧ hasCut = true) := fun ⟨h1, hc⟩ => by have := hcut2 hc; omega
      have hmsg1 : (hwStepAt k u (r' + 1) hasCut hk hu 1 le_rfl).msgBits ≤ u * k + k := by
        dsimp only [hwStepAt]; simp only [hnotcut1, ↓reduceDIte]
        have hpow : (expIterN 1 u) ^ k = 2 ^ (u * k) := by rw [show expIterN 1 u = 2 ^ u from rfl, ← Nat.pow_mul]
        rw [hpow]; exact le_trans (clog_mul_two_pow_add_one_le k (u * k) hk_pos) (by omega)
      simp only [hwStepsFrom, List.map_cons, List.sum_cons]
      change (hwStepAt k u (r' + 1) hasCut hk hu 1 le_rfl).msgBits +
        ((hwStepsFrom k u (r' + 1) hasCut hk hu 2 r' (by omega)).map (·.msgBits)).sum ≤ u * k + 37 * k
      by_cases hr'0 : r' = 0
      · subst hr'0; simp only [hwStepsFrom, List.map_nil, List.sum_nil, Nat.add_zero]
        exact le_trans hmsg1 (by omega)
      · have htail := hwStepsFrom_tail_msgBits_le (r_eff := r' + 1) hasCut hk hu 2 r' (by omega) (by omega)
        have heq_sum : (∑ j ∈ Finset.range r', (16 * k) / 2 ^ (2 + j)) =
            ∑ j ∈ Finset.range r', (16 * k) / 2 ^ (j + 2) :=
          Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm 2 j]
        have hgeom : (∑ j ∈ Finset.range r', (16 * k) / 2 ^ (2 + j)) ≤ 8 * k := by
          rw [heq_sum]; exact le_trans (Nat.le_add_right _ _) (sum_div_two_pow_le_eight_mul k r')
        have hlogsq : r' * (Nat.log 2 k + 2) ≤ 2 * k := le_trans (Nat.mul_le_mul_right _ (by omega))
          (le_trans (Nat.mul_le_mul_left _ (by omega : Nat.log 2 k + 2 ≤ Nat.log 2 k + 3)) (two_mul_log_sq_le hk))
        have h25 : (if hasCut = true ∧ 1 ≤ r' then 25 * k else 0) ≤ 25 * k := by split_ifs <;> omega
        omega

private theorem hwErrBound_split_le {k u r_eff : Nat} (hasCut : Bool) (hk : 64 ≤ k) (hu : 3 ≤ u) :
    ∀ (i rem : Nat) (hi : 1 ≤ i), i + rem = r_eff + 1 → 1 ≤ rem →
      let K_curr := if i = r_eff ∧ hasCut = true then Nat.floor (8 * Real.sqrt k) else hwKFloor k u i
      hwErrBound k K_curr (hwKFloor k u (i - 1)) (hwStepsFrom k u r_eff hasCut hk hu i rem hi) ≤
        (rem : ℝ) * Real.exp (-(k : ℝ)) +
        (∑ s ∈ Finset.Ico (max 2 (i + 1)) r_eff, (2 : ℝ) ^ (-(((hwKFloor k u s : ℝ) + 1) / 4))) +
        (if 1 < rem then
          (if hasCut = true then Real.exp (-Real.sqrt k) else (2 : ℝ) ^ (-(((hwKFloor k u r_eff : ℝ) + 1) / 4)))
         else 0) +
        (if hasCut = true then Real.exp (-Real.sqrt k) else (k : ℝ) / (expIterN r_eff u : ℝ))
  | _, 0, _, _, hpos => False.elim (by omega)
  | i, 1, hi, hsum, _ => by
      have hir : i = r_eff := by omega
      dsimp only [hwStepsFrom, hwErrBound]
      have hIco : Finset.Ico (max 2 (i + 1)) r_eff = ∅ :=
        Finset.Ico_eq_empty_of_le (le_trans (by omega) (le_max_right _ _))
      rw [hIco, Finset.sum_empty]
      simp only [show ¬ (1 < 1) by omega, ↓reduceIte, add_zero, Nat.cast_one, one_mul]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hKopp_le : (hwKFloor k u (i - 1) : ℝ) ≤ (k : ℝ) :=
        le_trans (Nat.floor_le (hwKReal_nonneg k u (i - 1))) (hwKReal_le_k hu)
      by_cases hcut : hasCut = true
      · have hD_eq : (hwStepAt k u r_eff true hk hu r_eff (by omega)).D = 2 ^ Nat.ceil (3 * Real.sqrt k) := by
          simp [hwStepAt]
        have hD_ge : (2 : ℝ) ^ (3 * Real.sqrt k) ≤ ((2 ^ Nat.ceil (3 * Real.sqrt k) : Nat) : ℝ) := by
          push_cast; rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        have hdiv :
            (hwKFloor k u (i - 1) : ℝ) / ((2 ^ Nat.ceil (3 * Real.sqrt k) : Nat) : ℝ) ≤
              Real.exp (-Real.sqrt k) := by
          calc (hwKFloor k u (i - 1) : ℝ) / ((2 ^ Nat.ceil (3 * Real.sqrt k) : Nat) : ℝ)
              ≤ (k : ℝ) / (2 : ℝ) ^ (3 * Real.sqrt k) := div_le_div₀ hk_pos.le hKopp_le (by positivity) hD_ge
            _ ≤ (2 : ℝ) ^ Real.sqrt k / (2 : ℝ) ^ (3 * Real.sqrt k) :=
                  div_le_div_of_nonneg_right (st13_sqrt_bounds (by omega : 16 ≤ k)).1 (by positivity)
            _ = (2 : ℝ) ^ (-(2 * Real.sqrt k)) := by rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
            _ ≤ Real.exp (-Real.sqrt k) := four_pow_neg_le_exp_neg (Real.sqrt_nonneg k)
        simp only [hcut, ↓reduceIte, hir]; rw [hD_eq]; linarith [hir ▸ hdiv]
      · have hcutF : hasCut = false := Bool.eq_false_iff.mpr hcut
        have hD_eq : (hwStepAt k u r_eff false hk hu r_eff (by omega)).D = expIterN r_eff u := by
          by_cases hr1 : r_eff = 1 <;> simp [hwStepAt, hr1]
        have hdiv := div_le_div_of_nonneg_right hKopp_le (Nat.cast_nonneg (expIterN r_eff u))
        simp only [hcutF, Bool.false_eq_true, ↓reduceIte, hir]; rw [hD_eq]; linarith [hir ▸ hdiv]
  | i, rem' + 2, hi, hsum, _ => by
      have hnotcut : ¬ (i = r_eff ∧ hasCut = true) := by omega
      have ih := hwErrBound_split_le (r_eff := r_eff) hasCut hk hu (i + 1) (rem' + 1) (by omega) (by omega) (by omega)
      have ht_eq := hwStep_targetK_eq (hk := hk) (hu := hu) (hasCut := hasCut) hi (by omega : i < r_eff)
      have hcurr_eq : (if i = r_eff ∧ hasCut = true then Nat.floor (8 * Real.sqrt k) else hwKFloor k u i) =
          hwKFloor k u i := by simp only [hnotcut, ↓reduceIte]
      dsimp only [hwStepsFrom]
      change hwErrBound k (if i = r_eff ∧ hasCut = true then Nat.floor (8 * Real.sqrt k) else hwKFloor k u i)
          (hwKFloor k u (i - 1))
          (hwStepAt k u r_eff hasCut hk hu i hi ::
            hwStepAt k u r_eff hasCut hk hu (i + 1) (by omega) ::
              hwStepsFrom k u r_eff hasCut hk hu (i + 2) rem' (by omega)) ≤ _
      dsimp only [hwErrBound]; rw [ht_eq, hcurr_eq]
      rw [show ((rem' + 2 : Nat) : ℝ) = 1 + ((rem' + 1 : Nat) : ℝ) by push_cast; ring, add_mul, one_mul]
      have hih' := ih
      rw [hwStepsFrom.eq_2, Nat.add_sub_cancel] at hih'
      by_cases hrem0 : rem' = 0
      · subst hrem0
        have hir : i + 1 = r_eff := by omega
        rw [hwStepsFrom.eq_1] at hih' ⊢
        rw [Finset.Ico_eq_empty_of_le (by omega : r_eff ≤ max 2 (i + 1)), Finset.sum_empty, add_zero]
        rw [Finset.Ico_eq_empty_of_le (by omega : r_eff ≤ max 2 (i + 1 + 1)), Finset.sum_empty] at hih'
        simp only [show 1 < 0 + 2 by omega, show ¬ (1 < 0 + 1) by omega, ↓reduceIte, add_zero] at hih' ⊢
        by_cases hcut : hasCut = true
        · simp only [hir, hcut, and_self, ↓reduceIte] at hih' ⊢
          have hpow8 : (2 : ℝ) ^ (-(((Nat.floor (8 * Real.sqrt k) : ℝ) + 1) / 4)) ≤
              Real.exp (-Real.sqrt k) :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [Nat.lt_floor_add_one (8 * Real.sqrt k)])).trans
                (four_pow_neg_le_exp_neg (Real.sqrt_nonneg k))
          exact (add_le_add (add_le_add le_rfl hpow8) hih').trans_eq (by ring)
        · have hcutF : hasCut = false := Bool.eq_false_iff.mpr hcut
          simp only [hcutF, Bool.false_eq_true, and_false, ↓reduceIte, hir] at hih' ⊢
          exact (add_le_add le_rfl hih').trans_eq (by ring)
      · have hnotcut_next : ¬ (i + 1 = r_eff ∧ hasCut = true) := by omega
        have hIco_split : Finset.Ico (max 2 (i + 1)) r_eff = insert (i + 1) (Finset.Ico (max 2 (i + 1 + 1)) r_eff) := by
          rw [max_eq_right (by omega : 2 ≤ i + 1), max_eq_right (by omega : 2 ≤ i + 1 + 1),
            Finset.insert_Ico_add_one_left_eq_Ico (by omega : i + 1 < r_eff)]
        have hnotin : i + 1 ∉ Finset.Ico (max 2 (i + 1 + 1)) r_eff := by
          rw [max_eq_right (by omega : 2 ≤ i + 1 + 1), Finset.mem_Ico]; omega
        rw [hIco_split, Finset.sum_insert hnotin]
        simp only [hnotcut_next, ↓reduceIte, show 1 < rem' + 2 by omega, show 1 < rem' + 1 by omega] at hih' ⊢
        linarith

private def RoundCommProtocol.castRounds {X Y α : Type} {p : Player} {r₁ r₂ : Nat} (h : r₁ = r₂)
    (π : RoundCommProtocol X Y α p r₁) : RoundCommProtocol X Y α p r₂ := h ▸ π

private theorem RoundCommProtocol.castRounds_spec {X Y α : Type} {p : Player} {r₁ r₂ : Nat} (h : r₁ = r₂)
    (π : RoundCommProtocol X Y α p r₁) :
    (∀ x y, (π.castRounds h).eval x y = π.eval x y) ∧
    (π.castRounds h).maxMsgBits = π.maxMsgBits ∧ (π.castRounds h).totalBits = π.totalBits := by
  subst h; exact ⟨fun _ _ => rfl, rfl, rfl⟩

/-- **ST13 Theorem 1 (Biased Håstad–Wigderson Round Compression for `DISJ^m_k`):**
For any `m`, `k`, `1 ≤ r ≤ logStarN k`, and constant `c > 1`, there is an explicit `r`-round
public-coin randomized protocol for `DISJ^m_k` with total communication at most
`(c + 40) * k * logIter r k`, zero error on intersecting sets, and disjoint-input error at most
`5 * (1 / expIterR r (c * logIter r k) + exp (-√k))`. -/
theorem st13_theorem1_sparse_disj_ub (m k r : Nat) (hr : 1 ≤ r) (hr_ls : r ≤ logStarN k)
    {c : ℝ} (hc : 1 < c) :
    ∃ P : PubRandRoundProtocol (SparseSet m k) (SparseSet m k) Bool .alice r,
      (P.totalBound : ℝ) ≤ (c + 40) * (k : ℝ) * logIter r (k : ℝ) ∧
      (∀ S T : SparseSet m k, disjIntersectFn m k S T = true →
        ∀ s : Fin P.R, (P.prot s).eval S T = true) ∧
      (∀ S T : SparseSet m k, disjIntersectFn m k S T = false →
        (countFin (fun s => (P.prot s).eval S T != false) : ℝ) / (P.R : ℝ) ≤
          5 * (1 / expIterR r (c * logIter r (k : ℝ)) + Real.exp (-Real.sqrt k))) := by
  by_cases hk0 : k = 0
  · subst hk0
    let P0 : PubRandRoundProtocol (SparseSet m 0) (SparseSet m 0) Bool .alice r :=
      { R := 1, hR := Nat.one_pos, prot := fun _ => RoundCommProtocol.constProto false .alice r
        maxMsgBound := 0, maxMsg_le := fun _ => (RoundCommProtocol.constProto_bits false .alice r).1.le
        totalBound := 0, total_le := fun _ => (RoundCommProtocol.constProto_bits false .alice r).2.le }
    refine ⟨P0, by simp, ?_, ?_⟩
    · intro S T hInt
      unfold disjIntersectFn at hInt; simp only [decide_eq_true_eq, Finset.not_disjoint_iff] at hInt
      obtain ⟨e, heS, _⟩ := hInt
      have := Finset.card_eq_zero.mp (by have := S.property; omega : S.val.card = 0)
      rw [this] at heS; simp at heS
    · intro S T _
      have hem : (Finset.univ.filter fun s : Fin 1 =>
          ((RoundCommProtocol.constProto (X := SparseSet m 0) (Y := SparseSet m 0)
            false .alice r).eval S T != false) = true) = ∅ := by
        ext s; simp [RoundCommProtocol.constProto_eval]
      have hz : countFin (fun _ : Fin 1 =>
          (RoundCommProtocol.constProto (X := SparseSet m 0) (Y := SparseSet m 0)
            false .alice r).eval S T != false) = 0 := by
        simp [countFin, RoundCommProtocol.constProto_eval]
      change ((countFin _ : Nat) : ℝ) / ((1 : Nat) : ℝ) ≤ _
      rw [hz, Nat.cast_zero, zero_div]
      exact mul_nonneg (by norm_num)
        (add_nonneg (div_nonneg zero_le_one (expIterR_pos (Or.inl hr)).le) (Real.exp_pos _).le)
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hlog_ge1 : 1 ≤ logIter r (k : ℝ) := one_le_logIter_of_le_logStarN hr hr_ls
    by_cases hk64 : k < 64
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      let P := smallKHashProtocol 32 m k r'
      refine ⟨P, ?_, fun S T hInt s => smallKHashProtocol_intersect_exact 32 m k r' S T hInt s, ?_⟩
      · change ((32 * k + 2 : Nat) : ℝ) ≤ (c + 40) * (k : ℝ) * logIter (r' + 1) (k : ℝ)
        have h34 : ((32 * k + 2 : Nat) : ℝ) ≤ 34 * (k : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk1]
        have hc40 : 34 * (k : ℝ) ≤ (c + 40) * (k : ℝ) := by
          nlinarith [show (0 : ℝ) < (k : ℝ) from by exact_mod_cast hk1]
        exact h34.trans (hc40.trans (le_mul_of_one_le_right (by positivity) hlog_ge1))
      · intro S T hDisj
        have herr := smallKHashProtocol_disjoint_err 32 m k r' S T hDisj
        have hk_sqrt : Real.sqrt k < 8 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
          exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hk64)
        have h6561 : (1 : ℝ) / 6561 ≤ Real.exp (-8) := by
          rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]; exact exp_eight_le_6561
        have hkk : ((k * k : Nat) : ℝ) / (2 ^ 32 : ℝ) ≤ 1 / 6561 := by
          have hk_r : ((k * k : Nat) : ℝ) ≤ 3969 := by
            exact_mod_cast (Nat.mul_le_mul (by omega : k ≤ 63) (by omega : k ≤ 63) : k * k ≤ 3969)
          rw [show (2 ^ 32 : ℝ) = 4294967296 by norm_num]; linarith
        have hexp_ub : ((k * k : Nat) : ℝ) / (2 ^ 32 : ℝ) ≤ Real.exp (-Real.sqrt k) :=
          hkk.trans (h6561.trans (Real.exp_le_exp.mpr (by linarith)))
        have herr_ub : (countFin (fun s => (P.prot s).eval S T != false) : ℝ) / (P.R : ℝ) ≤
            Real.exp (-Real.sqrt k) := herr.trans hexp_ub
        have hpos_r : 0 ≤ 1 / expIterR (r' + 1) (c * logIter (r' + 1) (k : ℝ)) :=
          div_nonneg zero_le_one (expIterR_pos (Or.inl (Nat.succ_pos r'))).le
        linarith [(Real.exp_pos (-Real.sqrt k)).le]
    · have hk_ge64 : 64 ≤ k := by omega
      classical
      let u := max 3 (Nat.ceil ((c + 1) * logIter r (k : ℝ)))
      have hu3 : 3 ≤ u := le_max_left _ _
      have hu_ceil : (c + 1) * logIter r (k : ℝ) ≤ (u : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _)
      let hasCutProp : Prop := ∃ j, 2 ≤ j ∧ j ≤ r ∧ hwKReal k u j < 8 * Real.sqrt k
      let r_eff := if h : hasCutProp then Nat.find h else r
      let hasCut : Bool := decide hasCutProp
      have hr_eff_bounds : 1 ≤ r_eff ∧ r_eff ≤ r := by
        by_cases h : hasCutProp
        · have hs := Nat.find_spec h; simp only [r_eff, h, ↓reduceDIte]; exact ⟨by omega, hs.2.1⟩
        · simp only [r_eff, h, ↓reduceDIte]; exact ⟨hr, le_rfl⟩
      have hcut2 : hasCut = true → 2 ≤ r_eff := fun hc' => by
        have h := decide_eq_true_eq.mp hc'; simp only [r_eff, h, ↓reduceDIte]; exact (Nat.find_spec h).1
      have hcut_lt : hasCut = true → hwKReal k u r_eff < 8 * Real.sqrt k := fun hc' => by
        have h := decide_eq_true_eq.mp hc'; simp only [r_eff, h, ↓reduceDIte]; exact (Nat.find_spec h).2.2
      have hno_cut_ge : ∀ j, 2 ≤ j → j < r_eff → 8 * Real.sqrt k ≤ hwKReal k u j := by
        intro j hj2 hj_lt; by_contra hlt; push Not at hlt
        by_cases h : hasCutProp
        · simp only [r_eff, h, ↓reduceDIte] at hj_lt
          exact Nat.find_min h hj_lt ⟨hj2, le_trans hj_lt.le (Nat.find_spec h).2.1, hlt⟩
        · exact h ⟨j, hj2, hj_lt.le.trans hr_eff_bounds.2, hlt⟩
      have hnocut_end : hasCut = false → ∀ j, 2 ≤ j → j ≤ r_eff → 8 * Real.sqrt k ≤ hwKReal k u j := by
        intro hnc j hj2 hj_le; by_contra hlt; push Not at hlt
        exact (decide_eq_false_iff_not.mp hnc) ⟨j, hj2, hj_le.trans hr_eff_bounds.2, hlt⟩
      let steps := hwStepsFrom k u r_eff hasCut hk_ge64 hu3 1 r_eff le_rfl
      let padRem := r - r_eff
      have hlen_pad : padRem + steps.length = r := by rw [hwStepsFrom_length]; omega
      let eqv := (Fintype.equivFin (AllRoundCoins m steps)).symm
      let P : PubRandRoundProtocol (SparseSet m k) (SparseSet m k) Bool .alice r :=
        { R := Fintype.card (AllRoundCoins m steps), hR := Fintype.card_pos
          prot s := (hwProtoList steps (eqv s) .alice padRem (fun _ => true) (fun _ => true)).castRounds hlen_pad
          maxMsgBound := (steps.map (·.msgBits)).sum + if padRem = 0 then 0 else 1
          maxMsg_le s := by
            rw [(RoundCommProtocol.castRounds_spec hlen_pad _).2.1]
            exact le_trans (RoundCommProtocol.maxMsgBits_le_totalBits _)
              (hwProtoList_totalBits_le steps (eqv s) .alice padRem _ _)
          totalBound := (steps.map (·.msgBits)).sum + if padRem = 0 then 0 else 1
          total_le s := by
            rw [(RoundCommProtocol.castRounds_spec hlen_pad _).2.2]
            exact hwProtoList_totalBits_le steps (eqv s) .alice padRem _ _ }
      refine ⟨P, ?_, ?_, ?_⟩
      · have hsum_bits := hwStepsFrom_msgBits_sum_le hasCut hk_ge64 hu3 hr_eff_bounds.1
          (le_trans hr_eff_bounds.2 (le_trans hr_ls (logStarN_le_log_add_one k))) hcut2
        have hpad_le : (if padRem = 0 then 0 else 1) ≤ k := by split_ifs <;> omega
        have htot_nat : P.totalBound ≤ u * k + 38 * k := le_trans (Nat.add_le_add hsum_bits hpad_le) (by omega)
        have hu_le : (u : ℝ) ≤ (c + 2) * logIter r (k : ℝ) := by
          dsimp only [u]; by_cases hcase : 3 ≤ Nat.ceil ((c + 1) * logIter r (k : ℝ))
          · rw [max_eq_right hcase]
            linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (c + 1) * logIter r (k : ℝ))).le]
          · rw [max_eq_left (by omega)]
            have h3 : (3 : ℝ) ≤ (c + 2) * 1 := by linarith
            exact h3.trans (mul_le_mul_of_nonneg_left hlog_ge1 (by linarith))
        have htot_r : (P.totalBound : ℝ) ≤ ((u : ℝ) + 38) * (k : ℝ) := by
          have : (P.totalBound : ℝ) ≤ ((u * k + 38 * k : Nat) : ℝ) := by exact_mod_cast htot_nat
          push_cast at this; linarith
        nlinarith [show (0 : ℝ) < (k : ℝ) from by exact_mod_cast hk1]
      · intro S T hInt s
        unfold disjIntersectFn at hInt; simp only [decide_eq_true_eq, Finset.not_disjoint_iff] at hInt
        obtain ⟨e, heS, heT⟩ := hInt
        dsimp only [P]; rw [(RoundCommProtocol.castRounds_spec hlen_pad _).1]
        exact hwProtoList_intersect_exact steps (eqv s) .alice padRem _ _ S T e
          (by simp [activeSet, heS]) (by simp [activeSet, heT])
      · intro S T hDisj
        unfold disjIntersectFn at hDisj; simp only [decide_eq_false_iff_not, not_not] at hDisj
        have hprob_eq : (countFin (fun s => (P.prot s).eval S T != false) : ℝ) / (P.R : ℝ) =
            probEvent (unifProbDist (AllRoundCoins m steps))
              (fun coins =>
                (hwProtoList steps coins .alice padRem (fun _ => true) (fun _ => true)).eval S T = true) := by
          have hc_eq : (countFin (fun s => (P.prot s).eval S T != false) : ℝ) / (P.R : ℝ) =
              probEvent (unifProbDist (Fin P.R)) (fun s => (P.prot s).eval S T = true) := by
            unfold countFin probEvent unifProbDist
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
            have hfc : (Finset.univ.filter fun s : Fin P.R => ((P.prot s).eval S T != false) = true) =
                Finset.univ.filter fun s : Fin P.R => (P.prot s).eval S T = true := by ext s; simp
            change ((Finset.univ.filter fun s : Fin P.R =>
                ((P.prot s).eval S T != false) = true).card : ℝ) * (P.R : ℝ)⁻¹ =
              ((Finset.univ.filter fun s : Fin P.R => (P.prot s).eval S T = true).card : ℝ) *
                (Fintype.card (Fin P.R) : ℝ)⁻¹
            rw [hfc, Fintype.card_fin]
          rw [hc_eq]
          exact probEvent_unif_equiv eqv (fun s => (P.prot s).eval S T = true) _ fun s => by
            dsimp only [P]; rw [(RoundCommProtocol.castRounds_spec hlen_pad _).1]
        have hnotcut1 : ¬ (1 = r_eff ∧ hasCut = true) := fun ⟨h1, hc'⟩ => by have := hcut2 hc'; omega
        have hK1_eq : hwKFloor k u 1 = k := by simp [hwKFloor, hwKReal]
        have hK0_eq : hwKFloor k u (1 - 1) = k := by simp [hwKFloor, hwKReal]
        have hif1 : (if 1 = r_eff ∧ hasCut = true then Nat.floor (8 * Real.sqrt k) else hwKFloor k u 1) =
            hwKFloor k u 1 := by simp [hnotcut1]
        have hsafe_all := hwStepsFrom_safe (r_eff := r_eff) hasCut hk_ge64 hu3 hcut_lt 1 r_eff le_rfl (by omega)
        rw [hif1, hK1_eq, hK0_eq] at hsafe_all
        have hlen : steps.length = r_eff := hwStepsFrom_length k u r_eff hasCut hk_ge64 hu3 1 r_eff le_rfl
        have hne_steps : steps ≠ [] := fun hnil => by rw [hnil, List.length_nil] at hlen; omega
        have herr_coins := hwProtoList_disjoint_err steps .alice padRem (fun _ => true) (fun _ => true)
          S T k k hne_steps hDisj
          (by simpa [activeSet, playerInputSet, maskOfPlayer] using S.property)
          (by simpa [activeSet, playerInputSet, Player.other, maskOfPlayer] using T.property)
          hsafe_all
        have hsplit_err :=
          hwErrBound_split_le (r_eff := r_eff) hasCut hk_ge64 hu3 1 r_eff le_rfl (by omega) hr_eff_bounds.1
        rw [hif1, hK1_eq, hK0_eq, show max 2 (1 + 1) = 2 by decide] at hsplit_err
        have h_expk : (r_eff : ℝ) * Real.exp (-(k : ℝ)) ≤ Real.exp (-Real.sqrt k) := by
          have hr_le_k : (r_eff : ℝ) ≤ (k : ℝ) := by
            have := logStarN_le_log_add_one k; have := log_add_one_le_of_ge64 hk_ge64
            exact_mod_cast (by omega : r_eff ≤ k)
          have h2_exp : (2 : ℝ) ^ Real.sqrt k ≤ Real.exp (Real.sqrt k) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact Real.exp_le_exp.mpr
              (mul_le_of_le_one_left (Real.sqrt_nonneg _)
                (by linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]))
          have hk_8sqrt : 8 * Real.sqrt k ≤ (k : ℝ) := by
            have h8 : (8 : ℝ) ≤ Real.sqrt k := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk_ge64)
            nlinarith [Real.sq_sqrt (Nat.cast_nonneg k)]
          calc (r_eff : ℝ) * Real.exp (-(k : ℝ))
              ≤ Real.exp (Real.sqrt k) * Real.exp (-(8 * Real.sqrt k)) :=
                  mul_le_mul (hr_le_k.trans ((st13_sqrt_bounds (by omega : 16 ≤ k)).1.trans h2_exp))
                    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
            _ = Real.exp (-(7 * Real.sqrt k)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-Real.sqrt k) := Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg k])
        have h_geom : (∑ s ∈ Finset.Ico 2 r_eff, (2 : ℝ) ^ (-(((hwKFloor k u s : ℝ) + 1) / 4))) ≤
            2 * Real.exp (-Real.sqrt k) := by
          by_cases hr2 : r_eff ≤ 2
          · rw [Finset.Ico_eq_empty_of_le hr2, Finset.sum_empty]; positivity
          · let f : Nat → ℝ := fun j => (2 : ℝ) ^ (-(((hwKFloor k u (j + 2) : ℝ) + 1) / 4))
            have hsum_eq : (∑ s ∈ Finset.Ico 2 r_eff, (2 : ℝ) ^ (-(((hwKFloor k u s : ℝ) + 1) / 4))) =
                ∑ j ∈ Finset.range (r_eff - 2), f j := by
              refine Finset.sum_bij (fun s _ => s - 2) ?_ ?_ ?_ ?_
              · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
              · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Ico] at hs₁ hs₂; omega
              · intro j hj; rw [Finset.mem_range] at hj
                refine ⟨j + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro s hs; rw [Finset.mem_Ico] at hs; dsimp only [f]; rw [Nat.sub_add_cancel hs.1]
            rw [hsum_eq]; refine geom_half_sum_le (Real.exp_pos _).le ?_ ?_
            · intro j hj; refine ⟨by positivity, ?_⟩
              have hge_sqrt : 8 * Real.sqrt k ≤ hwKReal k u (j + 3) := hno_cut_ge (j + 3) (by omega) (by omega)
              have hsqrt8 : (8 : ℝ) ≤ Real.sqrt k := by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk_ge64)
              have hrat := hwKReal_step_ratio (k := k) (u := u) (s := j + 2) (by omega) hu3
              rw [show j + 2 + 1 = j + 3 by omega] at hrat
              have hlt2 : hwKReal k u (j + 2) < (hwKFloor k u (j + 2) : ℝ) + 1 := Nat.lt_floor_add_one _
              have hle3 : (hwKFloor k u (j + 3) : ℝ) ≤ hwKReal k u (j + 3) :=
                Nat.floor_le (hwKReal_nonneg k u (j + 3))
              have hgap : ((hwKFloor k u (j + 3) : ℝ) + 1) + 4 ≤ (hwKFloor k u (j + 2) : ℝ) + 1 := by linarith
              rw [show f (j + 1) / 2 = (2 : ℝ) ^ (-(((hwKFloor k u (j + 3) : ℝ) + 1) / 4) - 1) by
                rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
                congr 2]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            · intro _; refine ⟨by positivity, ?_⟩
              have hge_sqrt : 8 * Real.sqrt k ≤ hwKReal k u (r_eff - 1) := hno_cut_ge (r_eff - 1) (by omega) (by omega)
              have hlt_fl : hwKReal k u (r_eff - 1) < (hwKFloor k u (r_eff - 1) : ℝ) + 1 := Nat.lt_floor_add_one _
              have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                (by linarith : -(((hwKFloor k u (r_eff - 1) : ℝ) + 1) / 4) ≤ -(2 * Real.sqrt k))
              dsimp only [f]; rw [show r_eff - 2 - 1 + 2 = r_eff - 1 by omega]
              exact hpow.trans (four_pow_neg_le_exp_neg (Real.sqrt_nonneg k))
        have h_tail_parts : (if 1 < r_eff then (if hasCut = true then Real.exp (-Real.sqrt k)
              else (2 : ℝ) ^ (-(((hwKFloor k u r_eff : ℝ) + 1) / 4))) else 0) +
            (if hasCut = true then Real.exp (-Real.sqrt k) else (k : ℝ) / (expIterN r_eff u : ℝ)) ≤
              1 / expIterR r (c * logIter r (k : ℝ)) + 2 * Real.exp (-Real.sqrt k) := by
          by_cases hcut : hasCut = true
          · simp only [hcut, ↓reduceIte]
            have h1 : (if 1 < r_eff then Real.exp (-Real.sqrt k) else 0) ≤ Real.exp (-Real.sqrt k) := by
              split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
            have h2 := expIterR_pos (Or.inl hr) (x := c * logIter r (k : ℝ))
            have hnn : 0 ≤ 1 / expIterR r (c * logIter r (k : ℝ)) := by positivity
            linarith
          · have hnc := Bool.eq_false_iff.mpr hcut
            have hreff_eq : r_eff = r := by simp only [r_eff, decide_eq_false_iff_not.mp hnc, ↓reduceDIte]
            have h_end_exp : (k : ℝ) / (expIterN r_eff u : ℝ) ≤ 1 / expIterR r (c * logIter r (k : ℝ)) := by
              rw [hreff_eq]; exact expIterN_error_ratio (by omega : 2 ≤ k) hr hr_ls hc hu_ceil
            have h_ch_end : (if 1 < r_eff then (2 : ℝ) ^ (-(((hwKFloor k u r_eff : ℝ) + 1) / 4)) else 0) ≤
                Real.exp (-Real.sqrt k) := by
              by_cases hr1' : 1 < r_eff
              · simp only [hr1', ↓reduceIte]
                have h8 := hnocut_end hnc r_eff (by omega) le_rfl
                have hlt_fl : hwKReal k u r_eff < (hwKFloor k u r_eff : ℝ) + 1 := Nat.lt_floor_add_one _
                exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
                  (four_pow_neg_le_exp_neg (Real.sqrt_nonneg k))
              · simp only [hr1', ↓reduceIte]; exact (Real.exp_pos _).le
            have hif_cut1 : (if hasCut = true then Real.exp (-Real.sqrt k)
                else (2 : ℝ) ^ (-(((hwKFloor k u r_eff : ℝ) + 1) / 4))) =
                (2 : ℝ) ^ (-(((hwKFloor k u r_eff : ℝ) + 1) / 4)) := by simp [hcut]
            have hif_cut2 : (if hasCut = true then Real.exp (-Real.sqrt k)
                else (k : ℝ) / (expIterN r_eff u : ℝ)) = (k : ℝ) / (expIterN r_eff u : ℝ) := by simp [hcut]
            rw [hif_cut1, hif_cut2]; linarith [(Real.exp_pos (-Real.sqrt k)).le]
        have hinv_nn : 0 ≤ 1 / expIterR r (c * logIter r (k : ℝ)) := by
          have := expIterR_pos (Or.inl hr) (x := c * logIter r (k : ℝ)); positivity
        have hcomb : hwErrBound k k k steps ≤ 1 / expIterR r (c * logIter r (k : ℝ)) + 5 * Real.exp (-Real.sqrt k) := by
          linarith
        rw [hprob_eq]; exact (herr_coins.trans hcomb).trans (by linarith)

/-- **ST13 Theorem 1 `HasCoRPCost` Bridge (`O(k log^(r) k)` randomized complexity for `DISJ^m_k`):**
For every `m`, `k`, `1 ≤ r ≤ logStarN k`, and `c > 1`, `disjIntersectFn m k` has `HasCoRPCost`
at cost at most `(c + 40) * k * logIter r k + 1`. -/
theorem st13_theorem1_hasCoRPCost (m k r : Nat) (hr : 1 ≤ r) (hr_ls : r ≤ logStarN k)
    {c : ℝ} (hc : 1 < c) :
    ∃ cost : Nat, (cost : ℝ) ≤ (c + 40) * (k : ℝ) * logIter r (k : ℝ) + 1 ∧
      HasCoRPCost (disjIntersectFn m k) cost := by
  by_cases hk0 : k = 0
  · subst hk0
    let π0 : PubRandProtocol (SparseSet m 0) (SparseSet m 0) Bool :=
      { R := 1, hR := Nat.one_pos, prot := fun _ => .leaf false, cost := 1, cost_le := fun _ => Nat.zero_le 1 }
    refine ⟨1, by simp, π0, le_rfl, ?_, ?_⟩
    · intro S T hInt
      unfold disjIntersectFn at hInt; simp only [decide_eq_true_eq, Finset.not_disjoint_iff] at hInt
      obtain ⟨e, heS, _⟩ := hInt
      have := Finset.card_eq_zero.mp (by have := S.property; omega : S.val.card = 0)
      rw [this] at heS; simp at heS
    · intro _ _ _; simp [π0, countFin, DeterministicQueryLiftingCore.DetCommProtocol.eval]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hlog_ge1 : 1 ≤ logIter r (k : ℝ) := one_le_logIter_of_le_logStarN hr hr_ls
    by_cases hk64 : k < 64
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      let P := smallKHashProtocol 32 m k r'
      refine ⟨P.toPubRandProtocol.cost, ?_, P.toPubRandProtocol, le_rfl, ?_, ?_⟩
      · change ((32 * k + 3 : Nat) : ℝ) ≤ (c + 40) * (k : ℝ) * logIter (r' + 1) (k : ℝ) + 1
        have h34 : ((32 * k + 2 : Nat) : ℝ) ≤ 34 * (k : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk1]
        have h41 : 34 * (k : ℝ) ≤ (c + 40) * (k : ℝ) := by
          nlinarith [show (0 : ℝ) < (k : ℝ) from by exact_mod_cast hk1]
        have h42 := h41.trans (le_mul_of_one_le_right (by positivity) hlog_ge1)
        push_cast at h34 ⊢; linarith
      · intro S T hST s
        change ((P.prot s).toDetComm).eval S T = true
        rw [RoundCommProtocol.toDetComm_eval]; exact smallKHashProtocol_intersect_exact 32 m k r' S T hST s
      · intro S T hST
        have herr := smallKHashProtocol_disjoint_err 32 m k r' S T hST
        have hkk : ((k * k : Nat) : ℝ) / (2 ^ 32 : ℝ) ≤ 1 / 3 := by
          have hk_r : ((k * k : Nat) : ℝ) ≤ 3969 := by
            exact_mod_cast Nat.mul_le_mul (by omega : k ≤ 63) (by omega : k ≤ 63)
          rw [show (2 ^ 32 : ℝ) = 4294967296 by norm_num]; linarith
        have hcnt : countFin (fun s => (P.toPubRandProtocol.prot s).eval S T) =
            countFin (fun s => (P.prot s).eval S T != false) := by
          unfold countFin
          change (Finset.univ.filter fun s : Fin P.R => ((P.prot s).toDetComm).eval S T = true).card =
            (Finset.univ.filter fun s : Fin P.R => ((P.prot s).eval S T != false) = true).card
          congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [RoundCommProtocol.toDetComm_eval]; simp
        rw [hcnt]
        have hdiv := (div_le_iff₀ (Nat.cast_pos.mpr P.hR)).mp (herr.trans hkk)
        exact_mod_cast (by linarith : 3 * (countFin (fun s => (P.prot s).eval S T != false) : ℝ) ≤ (P.R : ℝ))
    · have hk_ge64 : 64 ≤ k := by omega
      obtain ⟨P, hbound, hInt, hDisj⟩ := st13_theorem1_sparse_disj_ub m k r hr hr_ls hc
      refine ⟨P.toPubRandProtocol.cost, by change ((P.totalBound + 1 : Nat) : ℝ) ≤ _; push_cast; linarith,
        P.toPubRandProtocol, le_rfl,
        fun S T hST s => by
          change ((P.prot s).toDetComm).eval S T = true
          rw [RoundCommProtocol.toDetComm_eval]; exact hInt S T hST s,
        ?_⟩
      intro S T hST
      have herr := hDisj S T hST
      have hpos_all : ∀ j < r, 0 < logIter j (k : ℝ) := fun j hj => by
        have hexp : (expIterN j 2 : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.mpr (expIterN_le_of_lt_logStarN (lt_of_lt_of_le hj hr_ls))
        rw [expIterN_cast] at hexp; linarith [logIter_ge_two_of_expIterR_le hexp]
      have hexp_ge_k : (64 : ℝ) ≤ expIterR r (c * logIter r (k : ℝ)) := by
        have h1 : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge64
        have h2 : (k : ℝ) = expIterR r (logIter r (k : ℝ)) := (expIterR_logIter_eq r (k : ℝ) hpos_all).symm
        have h3 : expIterR r (logIter r (k : ℝ)) ≤ expIterR r (c * logIter r (k : ℝ)) :=
          expIterR_mono r (by nlinarith)
        linarith
      have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt k := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk_ge64)
      have hexp_neg : Real.exp (-Real.sqrt k) ≤ 1 / 256 := by
        have h256 : (256 : ℝ) ≤ Real.exp 8 := by
          rw [show Real.exp 8 = (Real.exp 1) ^ 8 by rw [← Real.exp_nat_mul]; norm_num]
          calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
            _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 8
        have hle : Real.exp (-Real.sqrt k) ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith)
        exact hle.trans (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h256)
      have hinv64 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 64) hexp_ge_k
      have h13 : (countFin (fun s => (P.prot s).eval S T != false) : ℝ) / (P.R : ℝ) ≤ 1 / 3 := by linarith
      have hcnt : countFin (fun s => (P.toPubRandProtocol.prot s).eval S T) =
          countFin (fun s => (P.prot s).eval S T != false) := by
        unfold countFin
        change (Finset.univ.filter fun s : Fin P.R => ((P.prot s).toDetComm).eval S T = true).card =
          (Finset.univ.filter fun s : Fin P.R => ((P.prot s).eval S T != false) = true).card
        congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [RoundCommProtocol.toDetComm_eval]; simp
      rw [hcnt]
      have hdiv := (div_le_iff₀ (Nat.cast_pos.mpr P.hR)).mp h13
      exact_mod_cast (by linarith : 3 * (countFin (fun s => (P.prot s).eval S T != false) : ℝ) ≤ (P.R : ℝ))

/-- **ST13 Theorem 1 `HasBPPCost` Bridge (`O(k log^(r) k)` bounded-error complexity for `DISJ^m_k`):** -/
theorem st13_theorem1_hasBPPCost (m k r : Nat) (hr : 1 ≤ r) (hr_ls : r ≤ logStarN k)
    {c : ℝ} (hc : 1 < c) :
    ∃ cost : Nat, (cost : ℝ) ≤ (c + 40) * (k : ℝ) * logIter r (k : ℝ) + 1 ∧
      HasBPPCost (disjIntersectFn m k) cost := by
  obtain ⟨cost, hle, π, hcost, h1, h0⟩ := st13_theorem1_hasCoRPCost m k r hr hr_ls hc
  refine ⟨cost, hle, π, hcost, fun S T => ?_⟩
  cases hfv : disjIntersectFn m k S T with
  | true =>
      have hz : countFin (fun s => (π.prot s).eval S T != true) = 0 := by
        unfold countFin; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _; simp [h1 S T hfv s]
      rw [hz]; omega
  | false => simpa using h0 S T hfv

/-- Public-coin `1`-round (`2`-bit) equality protocol for `Fin t` with error `0` on `x = y` and
`1 / 4` on `x ≠ y`, giving `HasBPPCost (fun x y : Fin t => decide (x = y)) 3`. -/
noncomputable def eqOneRoundProtocol (t : Nat) :
    PubRandRoundProtocol (Fin t) (Fin t) Bool .alice 1 :=
  let Seed := (Fin t → Fin 2) × (Fin t → Fin 2)
  let eqv := (Fintype.equivFin Seed).symm
  { R := Fintype.card Seed, hR := Fintype.card_pos
    prot s :=
      let h := eqv s
      .sendMsg 2 (fun x => ⟨(h.1 x).val + 2 * (h.2 x).val, by omega⟩) fun mv =>
        .localOut .bob fun y => decide ((h.1 y).val + 2 * (h.2 y).val = mv.val)
    maxMsgBound := 2
    maxMsg_le _ := by change max 2 (Finset.sup Finset.univ fun _ : Fin 4 => 0) ≤ 2; simp
    totalBound := 2
    total_le _ := by change 2 + Finset.sup Finset.univ (fun _ : Fin 4 => 0) ≤ 2; simp }

/-- `EQ_t` (`fun x y : Fin t => decide (x = y)`) has `1`-round constant `HasBPPCost 3`
(`2`-bit public-coin equality hashing). -/
theorem eq_one_round_const_bpp (t : Nat) :
    HasBPPCost (fun x y : Fin t => decide (x = y)) 3 := by
  let P := eqOneRoundProtocol t
  refine ⟨P.toPubRandProtocol, le_rfl, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have hz : countFin (fun s => (P.toPubRandProtocol.prot s).eval x x != decide (x = x)) = 0 := by
      unfold countFin; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro (s : Fin P.R) _
      have hev : (P.toPubRandProtocol.prot s).eval x x = true := by
        change ((P.prot s).toDetComm).eval x x = true; rw [RoundCommProtocol.toDetComm_eval]
        change ((eqOneRoundProtocol t).prot s).eval x x = true
        dsimp only [eqOneRoundProtocol, RoundCommProtocol.eval]; exact decide_eq_true rfl
      simp [hev]
    change 3 * countFin (fun s => (P.toPubRandProtocol.prot s).eval x x != decide (x = x)) ≤ P.R
    rw [hz]; omega
  · have heq_cnt : countFin (fun s => (P.toPubRandProtocol.prot s).eval x y != decide (x = y)) =
        countFin (fun s => ((eqOneRoundProtocol t).prot s).eval x y) := by
      unfold countFin
      change (Finset.univ.filter fun s : Fin P.R =>
          (((P.prot s).toDetComm).eval x y != decide (x = y)) = true).card =
        (Finset.univ.filter fun s : Fin P.R => ((eqOneRoundProtocol t).prot s).eval x y = true).card
      congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [RoundCommProtocol.toDetComm_eval, decide_eq_false hxy]; simp [P]
    change 3 * countFin (fun s => (P.toPubRandProtocol.prot s).eval x y != decide (x = y)) ≤ P.R
    rw [heq_cnt]
    let eqv := (Fintype.equivFin ((Fin t → Fin 2) × (Fin t → Fin 2))).symm
    have hsingle : 2 * (Finset.univ.filter fun f : Fin t → Fin 2 => f x = f y).card =
        Fintype.card (Fin t → Fin 2) := by
      let flipX : (Fin t → Fin 2) → (Fin t → Fin 2) := fun f z => if z = x then ⟨1 - (f x).val, by omega⟩ else f z
      have hflip_inv : Function.Involutive flipX := fun f => funext fun z => by
        by_cases hzx : z = x
        · subst hzx; apply Fin.ext; simp only [flipX, ↓reduceIte]; omega
        · simp [flipX, hzx]
      let eSwap : ({ f : Fin t → Fin 2 // f x = f y }) ≃ ({ f : Fin t → Fin 2 // f x ≠ f y }) :=
        { toFun := fun ⟨f, hf⟩ => ⟨flipX f, by
            simp only [flipX, ↓reduceIte, Ne.symm hxy]; intro heq
            have := congrArg Fin.val heq; have hf' := congrArg Fin.val hf; dsimp only at this; omega⟩
          invFun := fun ⟨f, hf⟩ => ⟨flipX f, by
            simp only [flipX, ↓reduceIte, Ne.symm hxy]; apply Fin.ext; dsimp only
            have := (f x).isLt; have := (f y).isLt; have : (f x).val ≠ (f y).val := fun h => hf (Fin.ext h); omega⟩
          left_inv := fun ⟨f, _⟩ => Subtype.ext (hflip_inv f), right_inv := fun ⟨f, _⟩ => Subtype.ext (hflip_inv f) }
      have hcard_eq : (Finset.univ.filter fun f : Fin t → Fin 2 => f x = f y).card =
          (Finset.univ.filter fun f : Fin t → Fin 2 => f x ≠ f y).card := by
        simpa [Fintype.card_subtype] using Fintype.card_congr eSwap
      simp only [ne_eq] at hcard_eq
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun f : Fin t → Fin 2 => f x = f y)
      rw [Finset.card_univ] at hsum; omega
    have h4 : 4 * countFin (fun s => ((eqOneRoundProtocol t).prot s).eval x y) = P.R := by
      have himg : (Finset.univ.filter fun s : Fin P.R => ((eqOneRoundProtocol t).prot s).eval x y = true).card =
          (Finset.univ.filter fun h : (Fin t → Fin 2) × (Fin t → Fin 2) => h.1 x = h.1 y ∧ h.2 x = h.2 y).card := by
        refine Finset.card_bij (fun s _ => eqv s) ?_ (fun _ _ _ _ h => eqv.injective h) ?_
        · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          change decide (((eqv s).1 y).val + 2 * ((eqv s).2 y).val =
            ((eqv s).1 x).val + 2 * ((eqv s).2 x).val) = true at hs
          simp only [decide_eq_true_eq] at hs
          exact ⟨Fin.ext (by have := ((eqv s).1 x).isLt; have := ((eqv s).1 y).isLt; omega),
            Fin.ext (by have := ((eqv s).2 x).isLt; have := ((eqv s).2 y).isLt; omega)⟩
        · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
          refine ⟨eqv.symm h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eqv.apply_symm_apply h⟩
          have heq : eqv (eqv.symm h) = h := Equiv.apply_symm_apply _ _
          change decide (((eqv (eqv.symm h)).1 y).val + 2 * ((eqv (eqv.symm h)).2 y).val =
            ((eqv (eqv.symm h)).1 x).val + 2 * ((eqv (eqv.symm h)).2 x).val) = true
          rw [heq]; simp [hh.1, hh.2]
      have hprod : (Finset.univ.filter fun h : (Fin t → Fin 2) × (Fin t → Fin 2) =>
            h.1 x = h.1 y ∧ h.2 x = h.2 y).card =
          (Finset.univ.filter fun f : Fin t → Fin 2 => f x = f y).card *
          (Finset.univ.filter fun f : Fin t → Fin 2 => f x = f y).card := by
        rw [show (Finset.univ.filter fun h : (Fin t → Fin 2) × (Fin t → Fin 2) => h.1 x = h.1 y ∧ h.2 x = h.2 y) =
            (Finset.univ.filter fun f : Fin t → Fin 2 => f x = f y) ×ˢ
            (Finset.univ.filter fun f : Fin t → Fin 2 => f x = f y) by ext ⟨f1, f2⟩; simp, Finset.card_product]
      change 4 * (Finset.univ.filter fun s : Fin P.R => ((eqOneRoundProtocol t).prot s).eval x y = true).card = P.R
      rw [himg, hprod, show P.R = Fintype.card (Fin t → Fin 2) * Fintype.card (Fin t → Fin 2) by
        simp [P, eqOneRoundProtocol, Fintype.card_prod], ← hsingle]
      ring
    omega

end Theorem1UpperBound

end PNP.ST13SparseDisjointnessProtocolCore
