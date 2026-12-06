/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CFL83ExactlyNBehrendProtocol
import PNP.SherstovDirectionalDerivNOFDisjCore

/-!
# A Constant-Cost Public-Coin Protocol for Three-Party `Exactly-N`

Player 0 sees `x₁, x₂` and can compute the only value `t = N - x₁ - x₂` that `x₀` would need;
player 1 sees `x₀`. Hence `Exactly-N` reduces to an equality test between player 0 and player 1,
which public randomness solves with constant communication. This module builds that protocol as
a `RandNOFProtocol` (public coins as a finite distribution over deterministic `NOFProtocol`s,
from `PNP.SherstovDirectionalDerivNOFDisjCore`) and proves the resulting separation from the
deterministic complexity of `PNP.CFL83ExactlyNBehrendProtocol`.

1. **Inner-product hashing (Section 1).** `ipBit s z = ⟨s, z⟩ mod 2` for a random mask
   `s : Fin (N + 1) → Bool`. For `t ≠ x₀` (both `< 2 ^ (N + 1)`), flipping `s` at a bit where
   `t` and `x₀` differ swaps agreement and disagreement, so exactly half of all masks make the
   hashes agree (`card_ipAgree`).

2. **The protocol (Section 2).** Player 0 checks `x₁ + x₂ ≤ N`; then for each of `k` independent
   masks, player 0 announces `⟨s, t⟩` and player 1 reports whether `⟨s, x₀⟩` differs.
   `randExactlyN N k` has cost `2 * k + 1` (`randExactlyN_cost`), never errs on yes-inputs, and
   errs with probability exactly `(1 / 2) ^ k` on no-inputs with `x₁ + x₂ ≤ N`
   (`randExactlyN_errProb_eq`), so its error is at most `(1 / 2) ^ k` everywhere.

3. **Separation (Section 3).** `randCCExactlyN N (1 / 3) ≤ 5` for every `N`
   (`randCCExactlyN_le_five`), while `detCCExactlyN N → ∞` and
   `detCCExactlyN N ≤ 4 * ⌊√(log₂ (N + 1))⌋ + 11` (`deterministic_vs_randomized_separation`).

4. **Scope guards (Section 4).**
   - *No uniform-measure discrepancy ceiling.* The yes-inputs are at most `(N + 1) ^ 2` of the
     `(N + 1) ^ 3` inputs (`card_yes_le`), so under the uniform measure `Exactly-N` is almost
     constant: every valid uniform cylinder-discrepancy bound `D` (`HasCylDiscBound`) satisfies
     `(N + 1) ^ 3 ≤ D + 2 * (N + 1) ^ 2` (`hasCylDiscBound_exactlyN_large`), and the discrepancy
     inequality `|domain| ≤ 2 ^ c * D` already holds at `c = 1` for `N ≥ 3`
     (`uniform_discrepancy_certifies_at_most_one_bit`). A genuine discrepancy argument for
     `Exactly-N` would need a non-uniform measure together with Yao's minimax principle; no such
     ceiling is claimed here, and the `ω(1)` lower bound comes from the corners theorem instead.
   - *Three players only.* For `k ≥ 4` players the analogous lower bound needs the
     multidimensional Szemerédi theorem (not in Mathlib), and lower bounds for `ω(log n)`
     players, which would separate `ACC⁰`, remain open.

## References

- Ashok K. Chandra, Merrick L. Furst, and Richard J. Lipton, *Multi-party protocols*,
  STOC 1983, pp. 94–99, `doi:10.1145/800061.808737`.
- Eyal Kushilevitz and Noam Nisan, *Communication Complexity*, Cambridge University Press, 1997
  (public-coin equality testing by random inner products).
-/

namespace PNP.ExactlyNRandomizedEqualityCore

open Finset
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.SherstovDirectionalDerivNOFDisjCore
open PNP.CFL83BehrendCornerFreeColoringCore
open PNP.CFL83ExactlyNBehrendProtocol

/-! ## Section 1: Inner-Product Hashing -/

section Hashing

/-- The inner product `⟨s, z⟩ mod 2` of a mask with the binary digits of `z`. -/
def ipBit {B : ℕ} (s : Fin B → Bool) (z : ℕ) : ZMod 2 :=
  ∑ j, if (s j && z.testBit j) = true then 1 else 0

/-- Flip one coordinate of a mask. -/
def flipAt {B : ℕ} (j : Fin B) (s : Fin B → Bool) : Fin B → Bool := Function.update s j (!s j)

/-- Flipping twice is the identity. -/
theorem flipAt_flipAt {B : ℕ} (j : Fin B) (s : Fin B → Bool) : flipAt j (flipAt j s) = s := by
  funext i
  by_cases h : i = j
  · subst h
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

/-- Flipping coordinate `j` adds the `j`-th bit of `z` to the inner product. -/
theorem ipBit_flipAt {B : ℕ} (j : Fin B) (s : Fin B → Bool) (z : ℕ) :
    ipBit (flipAt j s) z = ipBit s z + if z.testBit j = true then 1 else 0 := by
  simp only [ipBit]
  rw [← Finset.add_sum_erase _ _ (mem_univ j), ← Finset.add_sum_erase _ _ (mem_univ j)]
  have hrest : ∑ i ∈ univ.erase j, (if (flipAt j s i && z.testBit i) = true then (1 : ZMod 2) else 0) =
      ∑ i ∈ univ.erase j, (if (s i && z.testBit i) = true then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [flipAt, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  simp only [flipAt, Function.update_self]
  generalize ∑ i ∈ univ.erase j, (if (s i && z.testBit i) = true then (1 : ZMod 2) else 0) = R
  generalize s j = a
  generalize z.testBit j = b
  revert R a b
  decide

/-- The masks on which the hashes of `t` and `u` agree. -/
def ipAgree (B t u : ℕ) : Finset (Fin B → Bool) := univ.filter (fun s => ipBit s t = ipBit s u)

/-- If `t` and `u` differ at bit `j`, flipping at `j` swaps agreement and disagreement. -/
theorem ipAgree_flip_iff {B t u : ℕ} {j : Fin B} (hj : t.testBit j ≠ u.testBit j)
    (s : Fin B → Bool) : ipBit (flipAt j s) t = ipBit (flipAt j s) u ↔ ¬ ipBit s t = ipBit s u := by
  rw [ipBit_flipAt, ipBit_flipAt]
  generalize ipBit s t = a
  generalize ipBit s u = b
  cases ht : t.testBit j <;> cases hu : u.testBit j <;> simp_all <;> revert a b <;> decide

/-- Distinct numbers below `2 ^ B` differ at some bit `< B`. -/
theorem exists_testBit_ne {B t u : ℕ} (ht : t < 2 ^ B) (hu : u < 2 ^ B) (hne : t ≠ u) :
    ∃ j : Fin B, t.testBit j ≠ u.testBit j := by
  by_contra h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < B
  · by_contra hc
    exact h ⟨⟨i, hi⟩, hc⟩
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- **Half of all masks agree.** For distinct `t, u < 2 ^ B`, exactly `2 ^ B / 2` masks make the
inner-product hashes agree: `2 * #agree = 2 ^ B`. -/
theorem card_ipAgree {B t u : ℕ} (ht : t < 2 ^ B) (hu : u < 2 ^ B) (hne : t ≠ u) :
    2 * (ipAgree B t u).card = 2 ^ B := by
  obtain ⟨j, hj⟩ := exists_testBit_ne ht hu hne
  have hswap : (ipAgree B t u).card = (univ.filter (fun s : Fin B → Bool => ¬ ipBit s t = ipBit s u)).card := by
    refine Finset.card_nbij' (flipAt j) (flipAt j) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [ipAgree, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      exact fun h => ((ipAgree_flip_iff hj s).1 h) hs
    · intro s hs
      simp only [ipAgree, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      rw [← flipAt_flipAt j s] at hs
      by_contra hc
      exact hs (by rwa [← ipAgree_flip_iff hj (flipAt j s)] at hc)
    · intro s _
      exact flipAt_flipAt j s
    · intro s _
      exact flipAt_flipAt j s
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin B → Bool)))
    (fun s => ipBit s t = ipBit s u)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  rw [ipAgree] at hswap ⊢
  omega

end Hashing

/-! ## Section 2: The Public-Coin Protocol -/

section Protocol

/-- The bit width used for inputs in `{0, …, N}`. -/
abbrev width (N : ℕ) : ℕ := N + 1

/-- Inputs are below `2 ^ width N`. -/
theorem lt_two_pow_width {N v : ℕ} (hv : v ≤ N) : v < 2 ^ width N :=
  lt_of_le_of_lt hv (lt_trans (Nat.lt_succ_self N) Nat.lt_two_pow_self)

/-- Player 0's target value `t = N - x₁ - x₂`. -/
def p0Target (N : ℕ) (w : NOFView 3 (ExactlyNX N) 0) : ℕ := N - (w 1 (by decide) : ℕ) - w 2 (by decide)

/-- Player 0's hash bit `⟨s, t⟩`. -/
def p0Hash (N : ℕ) (s : Fin (width N) → Bool) (w : NOFView 3 (ExactlyNX N) 0) : Bool :=
  decide (ipBit s (p0Target N w) = 1)

/-- Player 1's hash bit `⟨s, x₀⟩`. -/
def p1Hash (N : ℕ) (s : Fin (width N) → Bool) (w : NOFView 3 (ExactlyNX N) 1) : Bool :=
  decide (ipBit s (w 0 (by decide) : ℕ) = 1)

/-- One equality round: player 0 announces its hash bit, player 1 reports a mismatch. -/
def eqRound (N : ℕ) (s : Fin (width N) → Bool) (cont : NOFProtocol 3 (ExactlyNX N) Bool) :
    NOFProtocol 3 (ExactlyNX N) Bool :=
  .speak 0 (p0Hash N s) (.speak 1 (p1Hash N s) cont (.leaf false))
    (.speak 1 (p1Hash N s) (.leaf false) cont)

/-- `k` independent equality rounds. -/
def eqRounds (N : ℕ) : (k : ℕ) → (Fin k → Fin (width N) → Bool) → NOFProtocol 3 (ExactlyNX N) Bool
  | 0, _ => .leaf true
  | k + 1, r => eqRound N (r 0) (eqRounds N k (fun i => r i.succ))

/-- The deterministic protocol run on public seed `r`. -/
def seedProtocol (N k : ℕ) (r : Fin k → Fin (width N) → Bool) : NOFProtocol 3 (ExactlyNX N) Bool :=
  .speak 0 (p0Valid N) (.leaf false) (eqRounds N k r)

/-- The hashes of player 0's target and of `x₀` agree on mask `s`. -/
def HashAgree (N : ℕ) (s : Fin (width N) → Bool) (x : NOFDomain 3 (ExactlyNX N)) : Prop :=
  ipBit s (N - (x 1 : ℕ) - x 2) = ipBit s (x 0 : ℕ)

/-- Decidability of hash agreement. -/
instance (N : ℕ) (s : Fin (width N) → Bool) (x : NOFDomain 3 (ExactlyNX N)) :
    Decidable (HashAgree N s x) := by
  unfold HashAgree; infer_instance

/-- An equality round continues exactly when the hashes agree. -/
theorem eqRound_eval (N : ℕ) (s : Fin (width N) → Bool) (cont : NOFProtocol 3 (ExactlyNX N) Bool)
    (x : NOFDomain 3 (ExactlyNX N)) :
    (eqRound N s cont).eval x = (decide (HashAgree N s x) && cont.eval x) := by
  simp only [eqRound, NOFProtocol.eval, p0Hash, p1Hash, p0Target, HashAgree]
  have key : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases key (ipBit s (N - (x 1 : ℕ) - x 2)) with ha | ha <;>
    rcases key (ipBit s (x 0 : ℕ)) with hb | hb <;> simp [ha, hb]

/-- The rounds accept exactly when every mask's hashes agree. -/
theorem eqRounds_eval (N : ℕ) :
    ∀ (k : ℕ) (r : Fin k → Fin (width N) → Bool) (x : NOFDomain 3 (ExactlyNX N)),
      (eqRounds N k r).eval x = decide (∀ i, HashAgree N (r i) x)
  | 0, r, x => by simp [eqRounds, NOFProtocol.eval]
  | k + 1, r, x => by
      rw [eqRounds, eqRound_eval, eqRounds_eval N k]
      simp only [Fin.forall_fin_succ, Bool.decide_and]

/-- The rounds cost `2 * k` bits. -/
theorem eqRounds_cost (N : ℕ) :
    ∀ (k : ℕ) (r : Fin k → Fin (width N) → Bool), (eqRounds N k r).cost = 2 * k
  | 0, r => rfl
  | k + 1, r => by
      simp only [eqRounds, eqRound, NOFProtocol.cost, eqRounds_cost N k]
      omega

/-- Closed form of the seed protocol's output. -/
theorem seedProtocol_eval (N k : ℕ) (r : Fin k → Fin (width N) → Bool)
    (x : NOFDomain 3 (ExactlyNX N)) :
    (seedProtocol N k r).eval x =
      (decide ((x 1 : ℕ) + x 2 ≤ N) && decide (∀ i, HashAgree N (r i) x)) := by
  simp only [seedProtocol, NOFProtocol.eval, eqRounds_eval, p0Valid]
  cases decide ((x 1 : ℕ) + x 2 ≤ N) <;> simp

/-- The seed protocols cost `2 * k + 1` bits. -/
theorem seedProtocol_cost (N k : ℕ) (r : Fin k → Fin (width N) → Bool) :
    (seedProtocol N k r).cost = 2 * k + 1 := by
  simp only [seedProtocol, NOFProtocol.cost, eqRounds_cost]
  omega

/-- The public seed space: `k` independent masks. -/
abbrev Seed (N k : ℕ) : Type := Fin k → Fin (width N) → Bool

/-- Number of public seeds. -/
theorem card_seed (N k : ℕ) : Fintype.card (Seed N k) = (2 ^ width N) ^ k := by
  simp [Seed]

/-- An enumeration of the public seeds. -/
noncomputable def seedEquiv (N k : ℕ) : Seed N k ≃ Fin (Fintype.card (Seed N k)) :=
  Fintype.equivFin _

/-- **The public-coin protocol** `randExactlyN N k` with uniform seeds. -/
noncomputable def randExactlyN (N k : ℕ) : RandNOFProtocol 3 (ExactlyNX N) Bool where
  numSeeds := Fintype.card (Seed N k)
  numSeeds_pos := Fintype.card_pos
  weight := fun _ => 1 / (Fintype.card (Seed N k) : ℝ)
  weight_nonneg := fun _ => by positivity
  weight_sum := by
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (0 : ℝ) < Fintype.card (Seed N k) := by exact_mod_cast Fintype.card_pos
    field_simp
  proto := fun i => seedProtocol N k ((seedEquiv N k).symm i)
  cost := 2 * k + 1
  cost_le := fun i => le_of_eq (seedProtocol_cost N k _)

/-- The protocol has cost `2 * k + 1`. -/
theorem randExactlyN_cost (N k : ℕ) : (randExactlyN N k).cost = 2 * k + 1 := rfl

/-- The error probability written as an average over seeds. -/
theorem randExactlyN_errProb (N k : ℕ) (x : NOFDomain 3 (ExactlyNX N)) :
    (randExactlyN N k).errProb (exactlyN N) x =
      ∑ r : Seed N k, if (seedProtocol N k r).eval x = exactlyN N x then 0
        else 1 / (Fintype.card (Seed N k) : ℝ) := by
  simp only [RandNOFProtocol.errProb, randExactlyN]
  exact Equiv.sum_comp (seedEquiv N k).symm
    (fun r => if (seedProtocol N k r).eval x = exactlyN N x then (0 : ℝ)
      else 1 / (Fintype.card (Seed N k) : ℝ))

/-- **One-sided error.** The protocol never errs on yes-inputs. -/
theorem randExactlyN_errProb_yes {N : ℕ} (k : ℕ) {x : NOFDomain 3 (ExactlyNX N)}
    (hx : exactlyN N x = true) : (randExactlyN N k).errProb (exactlyN N) x = 0 := by
  rw [randExactlyN_errProb]
  refine Finset.sum_eq_zero (fun r _ => ?_)
  have hs : (x 0 : ℕ) + x 1 + x 2 = N := by simpa [exactlyN] using hx
  have e : N - (x 1 : ℕ) - x 2 = x 0 := by omega
  rw [seedProtocol_eval, hx]
  simp [HashAgree, e, show (x 1 : ℕ) + x 2 ≤ N by omega]

/-- The protocol never errs on no-inputs with `x₁ + x₂ > N`. -/
theorem randExactlyN_errProb_invalid {N : ℕ} (k : ℕ) {x : NOFDomain 3 (ExactlyNX N)}
    (hx : N < (x 1 : ℕ) + x 2) : (randExactlyN N k).errProb (exactlyN N) x = 0 := by
  rw [randExactlyN_errProb]
  refine Finset.sum_eq_zero (fun r _ => ?_)
  have hno : exactlyN N x = false := by simp [exactlyN]; omega
  rw [seedProtocol_eval, hno]
  simp [show ¬ ((x 1 : ℕ) + x 2 ≤ N) by omega]

/-- **Exact error on hard no-inputs.** For a no-input with `x₁ + x₂ ≤ N` the protocol errs with
probability exactly `(1 / 2) ^ k`. -/
theorem randExactlyN_errProb_eq {N : ℕ} (k : ℕ) {x : NOFDomain 3 (ExactlyNX N)}
    (hno : exactlyN N x = false) (hv : (x 1 : ℕ) + x 2 ≤ N) :
    (randExactlyN N k).errProb (exactlyN N) x = (1 / 2) ^ k := by
  rw [randExactlyN_errProb]
  have hs : (x 0 : ℕ) + x 1 + x 2 ≠ N := by simpa [exactlyN] using hno
  set t := N - (x 1 : ℕ) - x 2
  have hne : t ≠ (x 0 : ℕ) := by omega
  have hhalf := card_ipAgree (lt_two_pow_width (N := N) (v := t) (by omega))
    (lt_two_pow_width (N := N) (v := x 0) (by have := (x 0).isLt; omega)) hne
  -- Rewrite every term as a product of per-mask indicators.
  set g : (Fin (width N) → Bool) → ℝ := fun s => if HashAgree N s x then 1 / (2 : ℝ) ^ width N else 0
  have hterm : ∀ r : Seed N k,
      (if (seedProtocol N k r).eval x = exactlyN N x then (0 : ℝ)
        else 1 / (Fintype.card (Seed N k) : ℝ)) = ∏ i, g (r i) := by
    intro r
    rw [seedProtocol_eval, hno, card_seed]
    by_cases h : ∀ i, HashAgree N (r i) x
    · have hp : ∏ i, g (r i) = ∏ _i : Fin k, 1 / (2 : ℝ) ^ width N :=
        Finset.prod_congr rfl (fun i _ => by simp [g, h i])
      have hc : (decide ((x 1 : ℕ) + x 2 ≤ N) && decide (∀ i, HashAgree N (r i) x)) = true := by
        simp [h, hv]
      rw [hp, Finset.prod_const, card_univ, Fintype.card_fin, hc]
      simp only [Bool.true_eq_false, ↓reduceIte]
      push_cast
      rw [one_div_pow]
    · obtain ⟨i, hi⟩ : ∃ i, ¬ HashAgree N (r i) x := by
        by_contra hc
        exact h (fun i => by by_contra hi; exact hc ⟨i, hi⟩)
      have hc : decide (∀ i, HashAgree N (r i) x) = false := by simpa using h
      rw [hc, Bool.and_false]
      simp only [↓reduceIte]
      exact (Finset.prod_eq_zero (mem_univ i) (by simp [g, hi])).symm
  rw [Finset.sum_congr rfl (fun r _ => hterm r), ← Fintype.sum_pow]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((univ.filter (fun s : Fin (width N) → Bool => HashAgree N s x)).card : ℝ) =
      (2 : ℝ) ^ width N / 2 := by
    have : (2 : ℝ) * (ipAgree (width N) t (x 0 : ℕ)).card = (2 : ℝ) ^ width N := by exact_mod_cast hhalf
    have heq : univ.filter (fun s : Fin (width N) → Bool => HashAgree N s x) =
        ipAgree (width N) t (x 0 : ℕ) := rfl
    rw [heq]
    linarith
  rw [hcard]
  field_simp

/-- **Error bound.** The protocol errs with probability at most `(1 / 2) ^ k` on every input. -/
theorem randExactlyN_errProb_le (N k : ℕ) (x : NOFDomain 3 (ExactlyNX N)) :
    (randExactlyN N k).errProb (exactlyN N) x ≤ (1 / 2) ^ k := by
  have hpos : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  cases hx : exactlyN N x
  · by_cases hv : (x 1 : ℕ) + x 2 ≤ N
    · exact le_of_eq (randExactlyN_errProb_eq k hx hv)
    · rw [randExactlyN_errProb_invalid k (by omega)]
      exact hpos
  · rw [randExactlyN_errProb_yes k hx]
    exact hpos

end Protocol

/-! ## Section 3: Deterministic vs. Randomized Separation -/

section Separation

/-- The public-coin randomized complexity of `Exactly-N` at error `ε`. -/
noncomputable def randCCExactlyN (N : ℕ) (ε : ℝ) : ℕ :=
  sInf {c | ∃ R : RandNOFProtocol 3 (ExactlyNX N) Bool, R.cost ≤ c ∧
    ∀ x, R.errProb (exactlyN N) x ≤ ε}

/-- **`R^pub(Exactly-N) ≤ 5` at error `1 / 4`.** -/
theorem randCCExactlyN_le_five_quarter (N : ℕ) : randCCExactlyN N (1 / 4) ≤ 5 := by
  refine Nat.sInf_le (show ∃ R : RandNOFProtocol 3 (ExactlyNX N) Bool, R.cost ≤ 5 ∧
    ∀ x, R.errProb (exactlyN N) x ≤ 1 / 4 from ⟨randExactlyN N 2, le_rfl, fun x => ?_⟩)
  have h := randExactlyN_errProb_le N 2 x
  norm_num at h ⊢
  exact h

/-- **`R^pub_{1/3}(Exactly-N) ≤ 5`** for every `N`. -/
theorem randCCExactlyN_le_five (N : ℕ) : randCCExactlyN N (1 / 3) ≤ 5 := by
  refine Nat.sInf_le (show ∃ R : RandNOFProtocol 3 (ExactlyNX N) Bool, R.cost ≤ 5 ∧
    ∀ x, R.errProb (exactlyN N) x ≤ 1 / 3 from ⟨randExactlyN N 2, le_rfl, fun x => ?_⟩)
  have h := randExactlyN_errProb_le N 2 x
  have : ((1 : ℝ) / 2) ^ 2 ≤ 1 / 3 := by norm_num
  linarith

/-- **Deterministic vs. randomized three-party NOF separation for `Exactly-N`.**
`R^pub_{1/3}(Exactly-N) ≤ 5` for all `N`, while `D(Exactly-N)` is unbounded and
`D(Exactly-N) ≤ 4 * ⌊√(log₂ (N + 1))⌋ + 11`. -/
theorem deterministic_vs_randomized_separation :
    (∀ N, randCCExactlyN N (1 / 3) ≤ 5) ∧
    (∀ c, ∃ N₀, ∀ N ≥ N₀, c < detCCExactlyN N) ∧
    (∀ N, detCCExactlyN N ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 11) ∧
    (∃ N₀, ∀ N ≥ N₀, randCCExactlyN N (1 / 3) < detCCExactlyN N) := by
  refine ⟨randCCExactlyN_le_five, detCCExactlyN_unbounded, detCCExactlyN_le_behrend, ?_⟩
  obtain ⟨N₀, hN₀⟩ := detCCExactlyN_unbounded 5
  exact ⟨N₀, fun N hN => lt_of_le_of_lt (randCCExactlyN_le_five N) (hN₀ N hN)⟩

/-- Amplification: for every `k`, a protocol of cost `2 * k + 1` with error at most `(1 / 2) ^ k`
and zero error on yes-inputs. -/
theorem exactlyN_amplified (N k : ℕ) :
    ∃ R : RandNOFProtocol 3 (ExactlyNX N) Bool, R.cost = 2 * k + 1 ∧
      (∀ x, R.errProb (exactlyN N) x ≤ (1 / 2) ^ k) ∧
      (∀ x, exactlyN N x = true → R.errProb (exactlyN N) x = 0) :=
  ⟨randExactlyN N k, rfl, randExactlyN_errProb_le N k, fun _ hx => randExactlyN_errProb_yes k hx⟩

end Separation

/-! ## Section 4: Scope Guards -/

section ScopeGuards

/-- The number of inputs, `(N + 1) ^ 3`. -/
theorem card_domain (N : ℕ) : Fintype.card (NOFDomain 3 (ExactlyNX N)) = (N + 1) ^ 3 := by
  simp [NOFDomain]

/-- The yes-inputs are determined by `(x₀, x₁)`, so there are at most `(N + 1) ^ 2` of them. -/
theorem card_yes_le (N : ℕ) : (univ.filter (fun x : NOFDomain 3 (ExactlyNX N) => exactlyN N x = true)).card ≤
    (N + 1) ^ 2 := by
  have h := Finset.card_le_card_of_injOn
    (s := univ.filter (fun x : NOFDomain 3 (ExactlyNX N) => exactlyN N x = true))
    (t := (univ : Finset (Fin (N + 1) × Fin (N + 1))))
    (fun x : NOFDomain 3 (ExactlyNX N) => (x 0, x 1)) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  · simpa [sq] using h
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, exactlyN,
      decide_eq_true_eq] at hx hy
    simp only [Prod.mk.injEq] at hxy
    funext i
    fin_cases i
    · exact hxy.1
    · exact hxy.2
    · apply Fin.ext
      have h0 := congrArg Fin.val hxy.1
      have h1 := congrArg Fin.val hxy.2
      show (x 2 : ℕ) = y 2
      omega

/-- The uniform correlation of `Exactly-N` with the whole domain is `|domain| - 2 * #yes`. -/
theorem cylCorr_univ_exactlyN (N : ℕ) :
    cylCorr (exactlyN N) (CylPred.univ 3 (ExactlyNX N)) =
      ((N + 1) ^ 3 : ℤ) -
        2 * (univ.filter (fun x : NOFDomain 3 (ExactlyNX N) => exactlyN N x = true)).card := by
  simp only [cylCorr, cylInterEval_univ, ↓reduceIte]
  have hs : ∀ x : NOFDomain 3 (ExactlyNX N), sgn (exactlyN N x) =
      1 - 2 * (if exactlyN N x = true then 1 else 0) := by
    intro x
    cases exactlyN N x <;> simp [sgn]
  rw [Finset.sum_congr rfl (fun x _ => hs x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_const, card_univ, card_domain]
  simp

/-- **No uniform-measure discrepancy ceiling.** Every uniform cylinder-discrepancy bound `D` for
`Exactly-N` is within `2 * (N + 1) ^ 2` of the trivial bound `(N + 1) ^ 3`. -/
theorem hasCylDiscBound_exactlyN_large {N D : ℕ} (h : HasCylDiscBound (exactlyN N) D) :
    (N + 1) ^ 3 ≤ D + 2 * (N + 1) ^ 2 := by
  have hD := h (CylPred.univ 3 (ExactlyNX N))
  rw [cylCorr_univ_exactlyN] at hD
  have hcast : ((N : ℤ) + 1) ^ 3 = (((N + 1) ^ 3 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast] at hD
  have hy := card_yes_le N
  omega

/-- **Uniform discrepancy certifies at most one bit.** For `N ≥ 3` and every valid uniform
discrepancy bound `D`, the discrepancy inequality `|domain| ≤ 2 ^ c * D` of
`nof_comm_lb_of_discrepancy` already holds at `c = 1`, so the uniform-measure method cannot
certify any lower bound beyond one bit for `Exactly-N`. -/
theorem uniform_discrepancy_certifies_at_most_one_bit {N D : ℕ} (hN : 3 ≤ N)
    (h : HasCylDiscBound (exactlyN N) D) : Fintype.card (NOFDomain 3 (ExactlyNX N)) ≤ 2 ^ 1 * D := by
  have hD := hasCylDiscBound_exactlyN_large h
  rw [card_domain]
  have h4 : 4 * (N + 1) ^ 2 ≤ (N + 1) ^ 3 :=
    calc 4 * (N + 1) ^ 2 = (N + 1) ^ 2 * 4 := by ring
      _ ≤ (N + 1) ^ 2 * (N + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (N + 1) ^ 3 := by ring
  rw [pow_one]
  omega

/-- The number of players in this development: all results concern exactly three players. -/
def exactlyNPlayers : ℕ := 3

/-- **Three-player scope.** The protocol model used throughout is `NOFProtocol exactlyNPlayers`;
extending the corners lower bound to `k ≥ 4` players needs the multidimensional Szemerédi
theorem, which is not formalized here. -/
theorem exactlyN_three_player_scope :
    exactlyNPlayers = 3 ∧ ∀ N, ExactlyNX N = fun _ : Fin exactlyNPlayers => Fin (N + 1) :=
  ⟨rfl, fun _ => rfl⟩

end ScopeGuards

end PNP.ExactlyNRandomizedEqualityCore
