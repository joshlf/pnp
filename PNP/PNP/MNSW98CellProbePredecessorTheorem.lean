/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MNSW98RoundEliminationCore

/-!
# Unconditional Round-Elimination & Richness Lower Bounds: Iterated Index, Predecessor Search, & Inner Product

This module derives the three main lower-bound theorems of Peter Bro Miltersen, Noam Nisan, Shmuel
Safra, and Avi Wigderson, *"On Data Structures and Asymmetric Communication Complexity"*
(*Journal of Computer and System Sciences* **57**(1):37–49, 1998, `doi:10.1006/jcss.1998.1577`;
preliminary version *STOC 1995*, pp. 103–111):

1. **Main Theorem 1 — Strict `r`-Round vs. `(r - 1)`-Round Exponential Separation (`IterBlockSelect`):**
   - Defines the alternating `r`-round iterated block-selection game `iterBlockSelect ks t` with
     branching sequence `ks : List Nat`.
   - Proves `iterBlockSelect_right_player_ub`: starting with `t.other`, an exact deterministic
     `r`-round protocol solves `iterBlockSelect (List.replicate r k) t` using `Nat.clog 2 k` bits
     per round.
   - Proves `iterBlockSelect_wrong_player_rand_lb` and `iterBlockSelect_r_minus_1_lb`: any
     randomized `r`-round protocol starting with the wrong player `t` — or any `(r - 1)`-round
     protocol starting with `t.other` — with error at most `1 / 6` requires
     `2 * k ≤ 9 * r ^ 2 * max a b` (hence `k ≤ 5 * r ^ 2 * (a + b)`), establishing an unconditional
     `O(log k)` vs. `Ω(k / r ^ 2)` exponential round-hierarchy separation for every `r ≥ 1`.
2. **Main Theorem 2 — Static Predecessor Search Cell-Probe Lower Bound (`Pred(n, 2 ^ ℓ)`):**
   - Defines standard static Predecessor Search `predFn n ℓ` and Colored Predecessor `colorPredFn n ℓ`,
     with exact zero-probe reduction `predDS_to_colorPredDS` (`colorPredFn n ℓ` reduces to
     `predFn n (ℓ + 1)`).
   - Formalizes MNSW's bit-prefix chunk packing (`packChunks`, `packAtChunk`) and block-prefix
     embedding (`packBlockQuery`, `packBlockDB`), constructs the inductive coupled hard joint
     distribution `predHardDist kA cB t`, and applies `mnsw_round_elimination_joint_prefix_alice`
     and `mnsw_round_elimination_joint_block_bob` iteratively `2 * t` times.
   - Proves `mnsw_predecessor_cell_probe_master_lb`: any randomized `t`-probe cell-probe data
     structure (`s ≤ 2 ^ a` cells of `w` bits, error `≤ 1 / 6`) solving `predFn n (ℓ + 1)` must
     satisfy `n < (2 ^ cB) ^ t ∨ ℓ < predBits kA cB t` where `kA = 18 * t ^ 2 * a + 1` and
     `cB = Nat.clog 2 (18 * t ^ 2 * w + 1)`, together with explicit `Ω(log log U / log log s)`,
     `Ω(log n / (log w + log t))`, and word-RAM `w = ℓ + 1` (`Ω(√(log n / log log n))`) corollaries.
3. **Main Theorem 3 — Richness Cell-Probe Lower Bounds for Inner Product & Static Membership:**
   - Proves Lindsey's rectangle discrepancy bound (`ipBool_rect_walsh_bound`) for `ipBool m` via
     Walsh–Hadamard orthogonality and Cauchy–Schwarz, and applies `mnsw_richness_lemma_det` and
     `mnsw_richness_lemma_two_sided` to prove unconditional `m ≤ t * (2 * a + w) + 4` (deterministic)
     and `m ≤ t * (2 * a + w) + 10` (two-sided error `≤ 1 / 40`) cell-probe lower bounds.
   - Applies `mnsw_richness_lemma_det` to `indexBool n` (`mnsw_index_cell_probe_det_lb`) showing the
     exponential `a` vs. `b` asymmetry `n ≤ 2 * (t * (a + w) + 2) * 2 ^ (t * a + 1)`.

## References

- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson (1998), *On Data Structures
  and Asymmetric Communication Complexity*, *Journal of Computer and System Sciences*
  **57**(1):37–49, `doi:10.1006/jcss.1998.1577`.
- Paul Beame and Faith E. Fich (2002), *Optimal bounds for the predecessor problem and related
  problems*, *Journal of Computer and System Sciences* 65(1):38–72.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MNSW98CellProbePredecessorTheorem

open Finset Real
open PNP.MNSW98AsymmetricCommCore
open PNP.MNSW98RoundEliminationCore

/-! ## Section 1: Strict `r`-Round vs. `(r - 1)`-Round Exponential Separation (`IterBlockSelect`) -/

/-- Alice's input type for the alternating iterated block-selection game with branching sequence
`ks` and wrong starting player `t`. -/
def IterAlice : List Nat → Turn → Type
  | [], .alice => Unit
  | [], .bob => Bool
  | k :: ks, .alice => Fin k → IterAlice ks .bob
  | k :: ks, .bob => Fin k × IterAlice ks .alice

/-- Bob's input type for the alternating iterated block-selection game with branching sequence
`ks` and wrong starting player `t`. -/
def IterBob : List Nat → Turn → Type
  | [], .alice => Bool
  | [], .bob => Unit
  | k :: ks, .alice => Fin k × IterBob ks .bob
  | k :: ks, .bob => Fin k → IterBob ks .alice

/-- Structural `Fintype` instance for `IterAlice ks t`. -/
@[instance_reducible]
def iterAliceFintype : ∀ (ks : List Nat) (t : Turn), Fintype (IterAlice ks t)
  | [], .alice => inferInstanceAs (Fintype Unit)
  | [], .bob => inferInstanceAs (Fintype Bool)
  | k :: ks, .alice =>
      letI := iterAliceFintype ks .bob
      inferInstanceAs (Fintype (Fin k → IterAlice ks .bob))
  | k :: ks, .bob =>
      letI := iterAliceFintype ks .alice
      inferInstanceAs (Fintype (Fin k × IterAlice ks .alice))

/-- Structural `Fintype` instance for `IterBob ks t`. -/
@[instance_reducible]
def iterBobFintype : ∀ (ks : List Nat) (t : Turn), Fintype (IterBob ks t)
  | [], .alice => inferInstanceAs (Fintype Bool)
  | [], .bob => inferInstanceAs (Fintype Unit)
  | k :: ks, .alice =>
      letI := iterBobFintype ks .bob
      inferInstanceAs (Fintype (Fin k × IterBob ks .bob))
  | k :: ks, .bob =>
      letI := iterBobFintype ks .alice
      inferInstanceAs (Fintype (Fin k → IterBob ks .alice))

attribute [local instance] iterAliceFintype iterBobFintype

/-- Canonical uniform product distribution on `IterAlice ks t`. -/
noncomputable def iterAliceDist : ∀ (ks : List Nat) (t : Turn), IterAlice ks t → ℝ
  | [], .alice => @unifDist Unit _
  | [], .bob => @unifDist Bool _
  | k :: ks, .alice => prodDist (iterAliceDist ks .bob) k
  | k :: ks, .bob => pairDist (@unifDist (Fin k) _) (iterAliceDist ks .alice)

/-- Canonical uniform product distribution on `IterBob ks t`. -/
noncomputable def iterBobDist : ∀ (ks : List Nat) (t : Turn), IterBob ks t → ℝ
  | [], .alice => @unifDist Bool _
  | [], .bob => @unifDist Unit _
  | k :: ks, .alice => pairDist (@unifDist (Fin k) _) (iterBobDist ks .bob)
  | k :: ks, .bob => prodDist (iterBobDist ks .alice) k

/-- `iterAliceDist ks t` is a valid probability distribution whenever all branching factors are
positive. -/
theorem isDist_iterAliceDist : ∀ (ks : List Nat) (t : Turn),
    (∀ k ∈ ks, 0 < k) → IsDist (iterAliceDist ks t)
  | [], .alice, _ => @isDist_unifDist Unit _ _
  | [], .bob, _ => @isDist_unifDist Bool _ _
  | k :: ks, .alice, hpos =>
      isDist_prodDist
        (isDist_iterAliceDist ks .bob (fun m hm => hpos m (List.mem_cons_of_mem k hm))) k
  | k :: ks, .bob, hpos =>
      have hk : 0 < k := hpos k List.mem_cons_self
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      isDist_pairDist (@isDist_unifDist (Fin k) _ this)
        (isDist_iterAliceDist ks .alice (fun m hm => hpos m (List.mem_cons_of_mem k hm)))

/-- `iterBobDist ks t` is a valid probability distribution whenever all branching factors are
positive. -/
theorem isDist_iterBobDist : ∀ (ks : List Nat) (t : Turn),
    (∀ k ∈ ks, 0 < k) → IsDist (iterBobDist ks t)
  | [], .alice, _ => @isDist_unifDist Bool _ _
  | [], .bob, _ => @isDist_unifDist Unit _ _
  | k :: ks, .alice, hpos =>
      have hk : 0 < k := hpos k List.mem_cons_self
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      isDist_pairDist (@isDist_unifDist (Fin k) _ this)
        (isDist_iterBobDist ks .bob (fun m hm => hpos m (List.mem_cons_of_mem k hm)))
  | k :: ks, .bob, hpos =>
      isDist_prodDist
        (isDist_iterBobDist ks .alice (fun m hm => hpos m (List.mem_cons_of_mem k hm))) k

/-- The alternating iterated block-selection Boolean function `iterBlockSelect ks t`:
at `ks = []`, the player `t.other` holds the target bit; each step `k :: ks` wraps the game in
`blockSelectA` (for `.alice`) or `blockSelectB` (for `.bob`). -/
def iterBlockSelect : ∀ (ks : List Nat) (t : Turn), IterAlice ks t → IterBob ks t → Bool
  | [], .alice => fun _ y => y
  | [], .bob => fun x _ => x
  | k :: ks, .alice => blockSelectA (iterBlockSelect ks .bob) k
  | k :: ks, .bob => blockSelectB (iterBlockSelect ks .alice) k

/-- Accumulated per-round Pinsker error budget for eliminating `ks.length` rounds starting at `t`. -/
noncomputable def iterErrorSum (a b : Nat) : List Nat → Turn → ℝ
  | [], _ => 0
  | k :: ks, .alice =>
      Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) + iterErrorSum a b ks .bob
  | k :: ks, .bob =>
      Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ))) + iterErrorSum a b ks .alice

/-- Base case (`ks = []`): any `0`-round protocol starting at the wrong player `t` has exact
distributional error `1 / 2` on `iterBlockSelect [] t`. -/
theorem iterBlockSelect_nil_wrong_lb {a b : Nat} (t : Turn)
    (P : AsymDetProto (IterAlice [] t) (IterBob [] t) Bool a b 0 t) :
    distErr (iterAliceDist [] t) (iterBobDist [] t) P (iterBlockSelect [] t) = 1 / 2 := by
  cases t with
  | alice =>
      cases P with
      | leafA out =>
          unfold distErr
          dsimp only [iterAliceDist, iterBobDist, iterBlockSelect, AsymDetProto.eval]
          unfold unifDist
          simp only [Fintype.card_unit, Fintype.card_bool, Nat.cast_one,
            Nat.cast_ofNat, div_one, one_mul]
          change (∑ x : Unit, ∑ y : Bool, (1 : ℝ) / 2 * (if out x = y then 0 else 1)) = 1 / 2
          rw [Fintype.sum_unique, Fintype.sum_bool]
          cases out () <;> norm_num
  | bob =>
      cases P with
      | leafB out =>
          unfold distErr
          dsimp only [iterAliceDist, iterBobDist, iterBlockSelect, AsymDetProto.eval]
          unfold unifDist
          simp only [Fintype.card_unit, Fintype.card_bool, Nat.cast_one,
            Nat.cast_ofNat, div_one, mul_one]
          change (∑ x : Bool, ∑ y : Unit, (1 : ℝ) / 2 * (if out y = x then 0 else 1)) = 1 / 2
          rw [Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_unique]
          cases out PUnit.unit <;> norm_num

/-- **Iterated Distributional Round-Elimination Lower Bound (`iterBlockSelect`):**
Any `ks.length`-round deterministic protocol starting with the wrong player `t` satisfies
`1 / 2 ≤ distErr (iterAliceDist ks t) (iterBobDist ks t) P (iterBlockSelect ks t)
  + iterErrorSum a b ks t`. -/
theorem iterBlockSelect_wrong_player_dist_lb {a b : Nat} :
    ∀ (ks : List Nat) (t : Turn) (_hpos : ∀ k ∈ ks, 0 < k)
      (P : AsymDetProto (IterAlice ks t) (IterBob ks t) Bool a b ks.length t),
      (1 : ℝ) / 2 ≤
        distErr (iterAliceDist ks t) (iterBobDist ks t) P (iterBlockSelect ks t) +
          iterErrorSum a b ks t
  | [], t, _, P => by
      rw [iterBlockSelect_nil_wrong_lb t P]
      simp [iterErrorSum]
  | k :: ks, .alice, hpos, P => by
      have hk : 0 < k := hpos k List.mem_cons_self
      have hrest : ∀ m ∈ ks, 0 < m := fun m hm => hpos m (List.mem_cons_of_mem k hm)
      obtain ⟨Q, hQ⟩ := mnsw_round_elimination_alice_dist hk
        (isDist_iterAliceDist ks .bob hrest) (isDist_iterBobDist ks .bob hrest)
        P (iterBlockSelect ks .bob)
      have hQ' : distErr (iterAliceDist ks .bob) (iterBobDist ks .bob) Q (iterBlockSelect ks .bob) ≤
          distErr (iterAliceDist (k :: ks) .alice) (iterBobDist (k :: ks) .alice) P
            (iterBlockSelect (k :: ks) .alice) +
          Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
        have hEq : @distErr (Fin k → IterAlice ks .bob) (Fin k × IterBob ks .bob) Bool
            (@Pi.instFintype _ _ _ _ (fun _ => iterAliceFintype ks .bob))
            (@instFintypeProd _ _ _ (iterBobFintype ks .bob)) _ a b (ks.length + 1) .alice
            (prodDist (iterAliceDist ks .bob) k)
            (pairDist (@unifDist (Fin k) _) (iterBobDist ks .bob)) P
            (blockSelectA (iterBlockSelect ks .bob) k) =
            distErr (iterAliceDist (k :: ks) .alice) (iterBobDist (k :: ks) .alice) P
              (iterBlockSelect (k :: ks) .alice) := by
          congr 1
        rwa [← hEq]
      have ih := iterBlockSelect_wrong_player_dist_lb ks .bob hrest Q
      dsimp only [iterErrorSum]
      linarith
  | k :: ks, .bob, hpos, P => by
      have hk : 0 < k := hpos k List.mem_cons_self
      have hrest : ∀ m ∈ ks, 0 < m := fun m hm => hpos m (List.mem_cons_of_mem k hm)
      obtain ⟨Q, hQ⟩ := mnsw_round_elimination_bob_dist hk
        (isDist_iterAliceDist ks .alice hrest) (isDist_iterBobDist ks .alice hrest)
        P (iterBlockSelect ks .alice)
      have hQ' : distErr (iterAliceDist ks .alice) (iterBobDist ks .alice) Q (iterBlockSelect ks .alice) ≤
          distErr (iterAliceDist (k :: ks) .bob) (iterBobDist (k :: ks) .bob) P
            (iterBlockSelect (k :: ks) .bob) +
          Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
        have hEq : @distErr (Fin k × IterAlice ks .alice) (Fin k → IterBob ks .alice) Bool
            (@instFintypeProd _ _ _ (iterAliceFintype ks .alice))
            (@Pi.instFintype _ _ _ _ (fun _ => iterBobFintype ks .alice)) _ a b (ks.length + 1) .bob
            (pairDist (@unifDist (Fin k) _) (iterAliceDist ks .alice))
            (prodDist (iterBobDist ks .alice) k) P
            (blockSelectB (iterBlockSelect ks .alice) k) =
            distErr (iterAliceDist (k :: ks) .bob) (iterBobDist (k :: ks) .bob) P
              (iterBlockSelect (k :: ks) .bob) := by
          congr 1
        rwa [← hEq]
      have ih := iterBlockSelect_wrong_player_dist_lb ks .alice hrest Q
      dsimp only [iterErrorSum]
      linarith

private theorem iterErrorSum_replicate_le (a b r k : Nat) (t : Turn) :
    iterErrorSum a b (List.replicate r k) t ≤
      (r : ℝ) * Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  induction r generalizing t with
  | zero => simp [iterErrorSum]
  | succ r ih =>
      have hmaxA : (a : ℝ) ≤ (max a b : ℝ) := by exact_mod_cast le_max_left a b
      have hmaxB : (b : ℝ) ≤ (max a b : ℝ) := by exact_mod_cast le_max_right a b
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
      cases t with
      | alice =>
          dsimp only [List.replicate, iterErrorSum]
          have h1 : Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) ≤
              Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ))) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmaxA hlog) hk0)
          have h2 := ih .bob
          push_cast
          linarith
      | bob =>
          dsimp only [List.replicate, iterErrorSum]
          have h1 : Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ))) ≤
              Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ))) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmaxB hlog) hk0)
          have h2 := ih .alice
          push_cast
          linarith

private def castRounds {X Y α : Type} {a b r r' : Nat} {t : Turn}
    (hr : r = r') (P : AsymDetProto X Y α a b r t) : AsymDetProto X Y α a b r' t :=
  hr ▸ P

private theorem castRounds_eval {X Y α : Type} {a b r r' : Nat} {t : Turn}
    (hr : r = r') (P : AsymDetProto X Y α a b r t) (x : X) (y : Y) :
    (castRounds hr P).eval x y = P.eval x y := by
  subst hr; rfl

/-- **Main Theorem 1A (Unconditional Randomized Wrong-Player Lower Bound for `IterBlockSelect`):**
For any `0 < k`, `0 < r`, and any `r`-round randomized `[a, b]^t_r` protocol starting with the wrong
player `t` with worst-case error at most `1 / 6`:
`2 * k ≤ 9 * r ^ 2 * max a b` (and consequently `k ≤ 5 * r ^ 2 * (a + b)`). -/
theorem iterBlockSelect_wrong_player_rand_lb {a b r k R : Nat} (hk : 0 < k) (t : Turn)
    (P : AsymRandProto (IterAlice (List.replicate r k) t) (IterBob (List.replicate r k) t)
      Bool a b r t R)
    (hP : P.HasErrorLe (iterBlockSelect (List.replicate r k) t) 1 6) :
    2 * k ≤ 9 * r ^ 2 * max a b := by
  have hpos : ∀ m ∈ List.replicate r k, 0 < m := fun m hm => by
    rw [List.mem_replicate] at hm; exact hm.2 ▸ hk
  have hlen : r = (List.replicate r k).length := List.length_replicate.symm
  obtain ⟨c, hc⟩ := randProto_to_det_distErr (by decide : 0 < 6)
    (isDist_iterAliceDist _ t hpos) (isDist_iterBobDist _ t hpos) P hP
  have hdet := iterBlockSelect_wrong_player_dist_lb (List.replicate r k) t hpos
    (castRounds hlen (P.proto c))
  have hcast : distErr (iterAliceDist (List.replicate r k) t) (iterBobDist (List.replicate r k) t)
      (castRounds hlen (P.proto c)) (iterBlockSelect (List.replicate r k) t) =
      distErr (iterAliceDist (List.replicate r k) t) (iterBobDist (List.replicate r k) t)
        (P.proto c) (iterBlockSelect (List.replicate r k) t) := by
    unfold distErr
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    rw [castRounds_eval]
  rw [hcast] at hdet
  have hsum := iterErrorSum_replicate_le a b r k t
  have h13 : (1 : ℝ) / 3 ≤ (r : ℝ) * Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
    push_cast at hc
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq_le : (1 / 3 : ℝ) ^ 2 ≤
      ((r : ℝ) * Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h13 2
  have hnn : 0 ≤ (max a b : ℝ) * Real.log 2 / (2 * (k : ℝ)) := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  rw [mul_pow, Real.sq_sqrt hnn] at hsq_le
  have hbound : (1 : ℝ) / 9 ≤ (r : ℝ) ^ 2 * ((max a b : ℝ) / (2 * (k : ℝ))) := by
    have hlog_le : (max a b : ℝ) * Real.log 2 / (2 * (k : ℝ)) ≤ (max a b : ℝ) / (2 * (k : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hm0 : (0 : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_max_of_le_left (Nat.cast_nonneg a)
      nlinarith
    have hr2 : (0 : ℝ) ≤ (r : ℝ) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hlog_le hr2
    linarith
  have hreal : (2 * k : ℝ) ≤ (9 * r ^ 2 * max a b : ℝ) := by
    have h2k : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ 9 * (2 * (k : ℝ)))
    have hlhs : (1 : ℝ) / 9 * (9 * (2 * (k : ℝ))) = 2 * (k : ℝ) := by ring
    have hrhs : (r : ℝ) ^ 2 * ((max a b : ℝ) / (2 * (k : ℝ))) * (9 * (2 * (k : ℝ))) =
        9 * (r : ℝ) ^ 2 * (max a b : ℝ) := by field_simp [h2k.ne']
    rw [Nat.cast_max]
    linarith
  exact_mod_cast hreal

/-- **Main Theorem 1B (`(r - 1)`-Round Lower Bound Regardless of Starting Player):**
Even starting with the favorable player `t.other`, any `(r - 1)`-round randomized protocol for
`iterBlockSelect (List.replicate r k) t` with error at most `1 / 6` requires
`2 * k ≤ 9 * r ^ 2 * max a b` (by padding one dummy round to obtain an `r`-round protocol starting
with `t`). -/
theorem iterBlockSelect_r_minus_1_lb {a b r k R : Nat} (hk : 0 < k) (hr : 0 < r) (t : Turn)
    (P : AsymRandProto (IterAlice (List.replicate r k) t) (IterBob (List.replicate r k) t)
      Bool a b (r - 1) t.other R)
    (hP : P.HasErrorLe (iterBlockSelect (List.replicate r k) t) 1 6) :
    2 * k ≤ 9 * r ^ 2 * max a b := by
  have heq : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  let Ppad : AsymRandProto (IterAlice (List.replicate r k) t) (IterBob (List.replicate r k) t)
      Bool a b r t R :=
    ⟨P.hR, fun c => castRounds heq (P.proto c).padRound⟩
  have hPpad : Ppad.HasErrorLe (iterBlockSelect (List.replicate r k) t) 1 6 := by
    intro x y
    have herr : Ppad.errCount (iterBlockSelect (List.replicate r k) t) x y =
        P.errCount (iterBlockSelect (List.replicate r k) t) x y := by
      unfold AsymRandProto.errCount
      congr 1; ext c
      have hev : (Ppad.proto c).eval x y = (P.proto c).eval x y := by
        dsimp only [Ppad]
        rw [castRounds_eval, AsymDetProto.padRound_eval]
      simp [hev]
    rw [herr]
    exact hP x y
  exact iterBlockSelect_wrong_player_rand_lb hk t Ppad hPpad

/-- **Main Theorem 1C (Exact Deterministic `r`-Round Upper Bound Starting with the Right Player):**
Starting with `t.other`, `iterBlockSelect (List.replicate r k) t` is solved deterministically with
zero error in `r` rounds using `c` bits per round whenever `0 < k` and `k ≤ 2 ^ c` (in particular
`c = Nat.clog 2 k`). -/
def iterBlockSelect_right_player_ub {k c : Nat} (hk : 0 < k) (hkc : k ≤ 2 ^ c) :
    ∀ (r : Nat) (t : Turn),
      AsymDetProto (IterAlice (List.replicate r k) t) (IterBob (List.replicate r k) t)
        Bool c c r t.other
  | 0, .alice => .leafB (fun y => y)
  | 0, .bob => .leafA (fun x => x)
  | r + 1, .alice =>
      .bobSend (fun (iy : Fin k × IterBob (List.replicate r k) .bob) =>
          ⟨iy.1.val, Nat.lt_of_lt_of_le iy.1.isLt hkc⟩) fun idx =>
        if h : idx.val < k then
          (iterBlockSelect_right_player_ub hk hkc r .bob).mapInputs
            (fun (xs : Fin k → IterAlice (List.replicate r k) .bob) => xs ⟨idx.val, h⟩)
            (fun (iy : Fin k × IterBob (List.replicate r k) .bob) => iy.2)
        else
          (iterBlockSelect_right_player_ub hk hkc r .bob).mapInputs
            (fun (xs : Fin k → IterAlice (List.replicate r k) .bob) => xs ⟨0, hk⟩)
            (fun (iy : Fin k × IterBob (List.replicate r k) .bob) => iy.2)
  | r + 1, .bob =>
      .aliceSend (fun (ix : Fin k × IterAlice (List.replicate r k) .alice) =>
          ⟨ix.1.val, Nat.lt_of_lt_of_le ix.1.isLt hkc⟩) fun idx =>
        if h : idx.val < k then
          (iterBlockSelect_right_player_ub hk hkc r .alice).mapInputs
            (fun (ix : Fin k × IterAlice (List.replicate r k) .alice) => ix.2)
            (fun (ys : Fin k → IterBob (List.replicate r k) .alice) => ys ⟨idx.val, h⟩)
        else
          (iterBlockSelect_right_player_ub hk hkc r .alice).mapInputs
            (fun (ix : Fin k × IterAlice (List.replicate r k) .alice) => ix.2)
            (fun (ys : Fin k → IterBob (List.replicate r k) .alice) => ys ⟨0, hk⟩)

/-- Correctness of the `r`-round `O(log k)`-bit upper bound `iterBlockSelect_right_player_ub`. -/
theorem iterBlockSelect_right_player_ub_spec {k c : Nat} (hk : 0 < k) (hkc : k ≤ 2 ^ c) :
    ∀ (r : Nat) (t : Turn),
      (iterBlockSelect_right_player_ub hk hkc r t).ComputesFn
        (iterBlockSelect (List.replicate r k) t)
  | 0, .alice => fun _ _ => rfl
  | 0, .bob => fun _ _ => rfl
  | r + 1, .alice => fun xs iy => by
      let xs' : Fin k → IterAlice (List.replicate r k) .bob := xs
      let iy' : Fin k × IterBob (List.replicate r k) .bob := iy
      change (iterBlockSelect_right_player_ub hk hkc (r + 1) .alice).eval xs' iy' =
        iterBlockSelect (List.replicate (r + 1) k) .alice xs' iy'
      dsimp only [iterBlockSelect_right_player_ub, AsymDetProto.eval, iterBlockSelect,
        blockSelectA]
      have hlt : iy'.1.val < k := iy'.1.isLt
      simp only [hlt, ↓reduceDIte]
      have hev := AsymDetProto.mapInputs_eval
        (fun (xs0 : Fin k → IterAlice (List.replicate r k) .bob) => xs0 ⟨iy'.1.val, hlt⟩)
        (fun (iy0 : Fin k × IterBob (List.replicate r k) .bob) => iy0.2)
        (iterBlockSelect_right_player_ub hk hkc r .bob) xs' iy'
      exact hev.trans (by
        simp only [Fin.eta]
        exact iterBlockSelect_right_player_ub_spec hk hkc r .bob (xs' iy'.1) iy'.2)
  | r + 1, .bob => fun ix ys => by
      let ix' : Fin k × IterAlice (List.replicate r k) .alice := ix
      let ys' : Fin k → IterBob (List.replicate r k) .alice := ys
      change (iterBlockSelect_right_player_ub hk hkc (r + 1) .bob).eval ix' ys' =
        iterBlockSelect (List.replicate (r + 1) k) .bob ix' ys'
      dsimp only [iterBlockSelect_right_player_ub, AsymDetProto.eval, iterBlockSelect,
        blockSelectB]
      have hlt : ix'.1.val < k := ix'.1.isLt
      simp only [hlt, ↓reduceDIte]
      have hev := AsymDetProto.mapInputs_eval
        (fun (ix0 : Fin k × IterAlice (List.replicate r k) .alice) => ix0.2)
        (fun (ys0 : Fin k → IterBob (List.replicate r k) .alice) => ys0 ⟨ix'.1.val, hlt⟩)
        (iterBlockSelect_right_player_ub hk hkc r .alice) ix' ys'
      exact hev.trans (by
        simp only [Fin.eta]
        exact iterBlockSelect_right_player_ub_spec hk hkc r .alice ix'.2 (ys' ix'.1))

/-! ## Section 2: MNSW Static Predecessor Search Cell-Probe Lower Bound (`Pred(n, 2 ^ ℓ)`) -/

/-- Predecessor value of query `x : Fin (2 ^ ℓ)` in database `S : Fin n → Fin (2 ^ ℓ)`:
the maximum key `(S j).val ≤ x.val`, or `0` if no key is `≤ x.val`. -/
def predVal {n ℓ : Nat} (x : Fin (2 ^ ℓ)) (S : Fin n → Fin (2 ^ ℓ)) : Nat :=
  let below := (Finset.univ.filter fun j : Fin n => (S j).val ≤ x.val).image fun j => (S j).val
  below.max.unbotD 0

private theorem predVal_lt {n ℓ : Nat} (x : Fin (2 ^ ℓ)) (S : Fin n → Fin (2 ^ ℓ)) :
    predVal x S < 2 ^ ℓ := by
  unfold predVal
  dsimp only
  let below := (Finset.univ.filter fun j : Fin n => (S j).val ≤ x.val).image fun j => (S j).val
  cases hm : below.max with
  | bot => exact Nat.two_pow_pos ℓ
  | coe v =>
      have hv : v ∈ below := Finset.mem_of_max hm
      simp only [below, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨j, _, rfl⟩ := hv
      exact (S j).isLt

/-- Standard uncolored Static Predecessor Search `predFn n ℓ`: given query `x : Fin (2 ^ ℓ)` and
`n`-key database `S : Fin n → Fin (2 ^ ℓ)`, return `max {y ∈ S : y ≤ x}` (or `0` if empty). -/
def predFn (n ℓ : Nat) (x : Fin (2 ^ ℓ)) (S : Fin n → Fin (2 ^ ℓ)) : Fin (2 ^ ℓ) :=
  ⟨predVal x S, predVal_lt x S⟩

/-- Exact characterization of `predVal`: if `jStar : Fin n` attains the maximum key value `≤ x`,
then `predVal x S = (S jStar).val`. -/
theorem predVal_eq_of_isMax {n ℓ : Nat} {x : Fin (2 ^ ℓ)} {S : Fin n → Fin (2 ^ ℓ)}
    (jStar : Fin n) (hle : (S jStar).val ≤ x.val)
    (hmax : ∀ j : Fin n, (S j).val ≤ x.val → (S j).val ≤ (S jStar).val) :
    predVal x S = (S jStar).val := by
  unfold predVal
  dsimp only
  let below := (Finset.univ.filter fun j : Fin n => (S j).val ≤ x.val).image fun j => (S j).val
  have hmem : (S jStar).val ∈ below :=
    Finset.mem_image.mpr ⟨jStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
  have htop : ∀ v ∈ below, v ≤ (S jStar).val := by
    intro v hv
    simp only [below, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨j, hjle, rfl⟩ := hv
    exact hmax j hjle
  have hmax_eq : below.max = ↑((S jStar).val) :=
    le_antisymm (Finset.max_le (fun v hv => WithBot.coe_le_coe.mpr (htop v hv)))
      (Finset.le_max hmem)
  rw [hmax_eq]
  rfl

/-- Colored database of `n` keys in `Fin (2 ^ ℓ)`, each carrying a `Bool` color. -/
abbrev ColorDB (n ℓ : Nat) : Type := Fin n → Fin (2 ^ ℓ) × Bool

/-- Embed a query `x : Fin (2 ^ ℓ)` into `Fin (2 ^ (ℓ + 1))` as `2 * x + 1`. -/
def embedColorQuery {ℓ : Nat} (x : Fin (2 ^ ℓ)) : Fin (2 ^ (ℓ + 1)) :=
  ⟨2 * x.val + 1, by
    have hlt : x.val < 2 ^ ℓ := x.isLt
    rw [Nat.pow_succ]; omega⟩

/-- Embed a colored key `(y, c)` into `Fin (2 ^ (ℓ + 1))` as `2 * y + (if c then 1 else 0)`. -/
def embedColorKey {ℓ : Nat} (yc : Fin (2 ^ ℓ) × Bool) : Fin (2 ^ (ℓ + 1)) :=
  ⟨2 * yc.1.val + (if yc.2 then 1 else 0), by
    have hlt : yc.1.val < 2 ^ ℓ := yc.1.isLt
    rw [Nat.pow_succ]
    cases yc.2
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; omega⟩

/-- Colored Predecessor Search `colorPredFn n ℓ`: defined directly via the 1-bit LSB encoding into
standard uncolored `predFn n (ℓ + 1)`. -/
def colorPredFn (n ℓ : Nat) (x : Fin (2 ^ ℓ)) (S : ColorDB n ℓ) : Bool :=
  (predFn n (ℓ + 1) (embedColorQuery x) (fun j => embedColorKey (S j))).val % 2 == 1

private def mapColorQuery {ℓ s w : Nat} :
    ∀ {t' : Nat}, CellProbeQuery (Fin (2 ^ (ℓ + 1))) (Fin (2 ^ (ℓ + 1))) s w t' →
      CellProbeQuery (Fin (2 ^ ℓ)) Bool s w t'
  | _, .answer out => .answer (fun x => (out (embedColorQuery x)).val % 2 == 1)
  | _, .probe addr next => .probe (fun x => addr (embedColorQuery x)) (fun v => mapColorQuery (next v))

private theorem mapColorQuery_eval {ℓ s w : Nat} :
    ∀ {t' : Nat} (Q : CellProbeQuery (Fin (2 ^ (ℓ + 1))) (Fin (2 ^ (ℓ + 1))) s w t')
      (x : Fin (2 ^ ℓ)) (mem : Fin s → Fin (2 ^ w)),
      (mapColorQuery Q).eval x mem = ((Q.eval (embedColorQuery x) mem).val % 2 == 1)
  | _, .answer _, _, _ => rfl
  | _, .probe addr next, x, mem => mapColorQuery_eval (next (mem (addr (embedColorQuery x)))) x mem

/-- Zero-probe reduction: any randomized cell-probe data structure solving standard uncolored
`predFn n (ℓ + 1)` yields a cell-probe data structure with identical `(s, w, t, R)` and error rate
solving `colorPredFn n ℓ`. -/
def predDS_to_colorPredDS {n ℓ s w t R : Nat}
    (D : RandCellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
      (Fin (2 ^ (ℓ + 1))) s w t R) :
    RandCellProbeDS (Fin (2 ^ ℓ)) (ColorDB n ℓ) Bool s w t R :=
  ⟨D.hR, fun c =>
    { table := fun S => (D.ds c).table (fun j => embedColorKey (S j))
      query := mapColorQuery (D.ds c).query }⟩

/-- Error-bound preservation of `predDS_to_colorPredDS`. -/
theorem predDS_to_colorPredDS_hasErrorLe {n ℓ s w t R p q : Nat}
    (D : RandCellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
      (Fin (2 ^ (ℓ + 1))) s w t R)
    (hD : D.HasErrorLe (predFn n (ℓ + 1)) p q) :
    (predDS_to_colorPredDS D).HasErrorLe (colorPredFn n ℓ) p q := by
  intro x S
  have hle : (predDS_to_colorPredDS D).errCount (colorPredFn n ℓ) x S ≤
      D.errCount (predFn n (ℓ + 1)) (embedColorQuery x) (fun j => embedColorKey (S j)) := by
    unfold RandCellProbeDS.errCount
    apply Finset.card_le_card; intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    intro heq
    apply hc
    unfold predDS_to_colorPredDS CellProbeDS.eval colorPredFn
    dsimp only
    rw [mapColorQuery_eval]
    unfold CellProbeDS.eval at heq
    rw [heq]
  exact Nat.le_trans (Nat.mul_le_mul_right q hle)
    (hD (embedColorQuery x) (fun j => embedColorKey (S j)))

/-- Validity invariant on a colored predecessor instance `(x, S)`:
all keys in `S` are pairwise distinct, and at least one key in `S` is `≤ x`. -/
def ValidColorPred {n ℓ : Nat} (x : Fin (2 ^ ℓ)) (S : ColorDB n ℓ) : Prop :=
  (∀ j1 j2 : Fin n, (S j1).1 = (S j2).1 → j1 = j2) ∧ (∃ j : Fin n, (S j).1.val ≤ x.val)

/-- On any valid colored predecessor instance `(x, S)`, there exists a unique predecessor index
`jStar` whose color equals `colorPredFn n ℓ x S`. -/
theorem colorPredFn_eq_of_valid {n ℓ : Nat} {x : Fin (2 ^ ℓ)} {S : ColorDB n ℓ}
    (hv : ValidColorPred x S) (jStar : Fin n) (hle : (S jStar).1.val ≤ x.val)
    (hmax : ∀ j : Fin n, (S j).1.val ≤ x.val → (S j).1.val ≤ (S jStar).1.val) :
    colorPredFn n ℓ x S = (S jStar).2 := by
  unfold colorPredFn predFn
  dsimp only
  have hleE : (embedColorKey (S jStar)).val ≤ (embedColorQuery x).val := by
    dsimp only [embedColorKey, embedColorQuery]
    cases (S jStar).2 <;> simp <;> omega
  have hmaxE : ∀ j : Fin n, (embedColorKey (S j)).val ≤ (embedColorQuery x).val →
      (embedColorKey (S j)).val ≤ (embedColorKey (S jStar)).val := by
    intro j hj
    have hjle : (S j).1.val ≤ x.val := by
      dsimp only [embedColorKey, embedColorQuery] at hj
      cases hc : (S j).2
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hj; omega
      · simp only [hc, ↓reduceIte] at hj; omega
    have hkey : (S j).1.val ≤ (S jStar).1.val := hmax j hjle
    by_cases heq : (S j).1.val = (S jStar).1.val
    · have hj_eq : j = jStar := hv.1 j jStar (Fin.ext heq)
      subst hj_eq; exact le_rfl
    · dsimp only [embedColorKey]
      cases (S j).2 <;> cases (S jStar).2 <;> simp <;> omega
  rw [predVal_eq_of_isMax jStar hleE hmaxE]
  dsimp only [embedColorKey]
  cases (S jStar).2 <;> simp

/-- Every valid colored predecessor instance possesses a key attaining the maximum value `≤ x`. -/
theorem exists_max_of_valid {n ℓ : Nat} {x : Fin (2 ^ ℓ)} {S : ColorDB n ℓ}
    (hv : ValidColorPred x S) :
    ∃ jStar : Fin n, (S jStar).1.val ≤ x.val ∧
      ∀ j : Fin n, (S j).1.val ≤ x.val → (S j).1.val ≤ (S jStar).1.val := by
  classical
  let below := Finset.univ.filter fun j : Fin n => (S j).1.val ≤ x.val
  obtain ⟨j0, hj0⟩ := hv.2
  have hne : below.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  obtain ⟨jStar, hjStar, hmax⟩ := Finset.exists_max_image below (fun j => (S j).1.val) hne
  exact ⟨jStar, (Finset.mem_filter.mp hjStar).2,
    fun j hj => hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩

/-- Pack `k` chunks of `ℓ` bits (`Fin k → Fin (2 ^ ℓ)`) in big-endian order into `Fin (2 ^ (k * ℓ))`. -/
def packChunks : ∀ (k ℓ : Nat), (Fin k → Fin (2 ^ ℓ)) → Fin (2 ^ (k * ℓ))
  | 0, _, _ => ⟨0, by rw [Nat.zero_mul]; exact Nat.two_pow_pos 0⟩
  | k + 1, ℓ, xs =>
      let rest := packChunks k ℓ (fun j => xs j.succ)
      ⟨(xs 0).val * 2 ^ (k * ℓ) + rest.val, by
        have h1 : (xs 0).val < 2 ^ ℓ := (xs 0).isLt
        have h2 : rest.val < 2 ^ (k * ℓ) := rest.isLt
        have hpow : 2 ^ ((k + 1) * ℓ) = 2 ^ ℓ * 2 ^ (k * ℓ) := by
          have : (k + 1) * ℓ = ℓ + k * ℓ := by ring
          rw [this, Nat.pow_add]
        rw [hpow]
        have h3 : ((xs 0).val + 1) * 2 ^ (k * ℓ) ≤ 2 ^ ℓ * 2 ^ (k * ℓ) :=
          Nat.mul_le_mul_right _ h1
        have h4 : (xs 0).val * 2 ^ (k * ℓ) + 2 ^ (k * ℓ) = ((xs 0).val + 1) * 2 ^ (k * ℓ) := by
          ring
        omega⟩

/-- Place key `y : Fin (2 ^ ℓ)` at chunk `i`, prefix values from `pref` at chunks `< i`, and `0`
at chunks `> i`, then pack into `Fin (2 ^ (k * ℓ))`. -/
def packAtChunk (k ℓ : Nat) (i : Fin k) (pref : Fin k → Option (Fin (2 ^ ℓ)))
    (y : Fin (2 ^ ℓ)) : Fin (2 ^ (k * ℓ)) :=
  packChunks k ℓ fun j =>
    if j.val < i.val then (pref j).getD ⟨0, Nat.two_pow_pos ℓ⟩
    else if j = i then y
    else ⟨0, Nat.two_pow_pos ℓ⟩

private theorem packChunks_zero_all : ∀ (k ℓ : Nat),
    (packChunks k ℓ (fun _ => ⟨0, Nat.two_pow_pos ℓ⟩)).val = 0
  | 0, _ => rfl
  | k + 1, ℓ => by
      dsimp only [packChunks]
      rw [Nat.zero_mul, Nat.zero_add]
      exact packChunks_zero_all k ℓ

/-- **Lexicographic Comparison Lemma for `packAtChunk`:**
`(packAtChunk k ℓ i (prefixOf i xs) y).val ≤ (packChunks k ℓ xs).val ↔ y.val ≤ (xs i).val`. -/
theorem packAtChunk_le_packChunks_iff :
    ∀ (k ℓ : Nat) (i : Fin k) (xs : Fin k → Fin (2 ^ ℓ)) (y : Fin (2 ^ ℓ)),
      (packAtChunk k ℓ i (prefixOf i xs) y).val ≤ (packChunks k ℓ xs).val ↔
        y.val ≤ (xs i).val
  | 0, _, i, _, _ => Fin.elim0 i
  | k + 1, ℓ, i, xs, y => by
      refine Fin.cases ?_ ?_ i
      · -- `i = 0`: most significant chunk!
        dsimp only [packAtChunk, packChunks]
        have hhead : (if (0 : Fin (k + 1)).val < (0 : Fin (k + 1)).val then
            (prefixOf 0 xs 0).getD ⟨0, Nat.two_pow_pos ℓ⟩
            else if (0 : Fin (k + 1)) = 0 then y else ⟨0, Nat.two_pow_pos ℓ⟩) = y := by
          simp
        have htail : (fun j : Fin k =>
            if j.succ.val < (0 : Fin (k + 1)).val then
              (prefixOf 0 xs j.succ).getD ⟨0, Nat.two_pow_pos ℓ⟩
            else if j.succ = 0 then y else ⟨0, Nat.two_pow_pos ℓ⟩) =
            (fun _ => ⟨0, Nat.two_pow_pos ℓ⟩) := by
          funext j; simp [Fin.succ_ne_zero]
        rw [hhead, htail, packChunks_zero_all, Nat.add_zero]
        have hrest : (packChunks k ℓ (fun j => xs j.succ)).val < 2 ^ (k * ℓ) :=
          (packChunks k ℓ (fun j => xs j.succ)).isLt
        have hpow_pos : 0 < 2 ^ (k * ℓ) := Nat.two_pow_pos _
        constructor
        · intro hle
          by_contra hgt
          have h1 : (xs 0).val + 1 ≤ y.val := by omega
          have h2 : ((xs 0).val + 1) * 2 ^ (k * ℓ) ≤ y.val * 2 ^ (k * ℓ) :=
            Nat.mul_le_mul_right _ h1
          have h3 : ((xs 0).val + 1) * 2 ^ (k * ℓ) =
              (xs 0).val * 2 ^ (k * ℓ) + 2 ^ (k * ℓ) := by ring
          omega
        · intro hle
          have h1 : y.val * 2 ^ (k * ℓ) ≤ (xs 0).val * 2 ^ (k * ℓ) :=
            Nat.mul_le_mul_right _ hle
          omega
      · -- `i = j.succ`: head chunk `0` agrees (`xs 0`), recurse on tail!
        intro j
        dsimp only [packAtChunk, packChunks]
        have hhead : (if (0 : Fin (k + 1)).val < j.succ.val then
            (prefixOf j.succ xs 0).getD ⟨0, Nat.two_pow_pos ℓ⟩
            else if (0 : Fin (k + 1)) = j.succ then y else ⟨0, Nat.two_pow_pos ℓ⟩) = xs 0 := by
          simp [prefixOf]
        have htail : (fun m : Fin k =>
            if m.succ.val < j.succ.val then
              (prefixOf j.succ xs m.succ).getD ⟨0, Nat.two_pow_pos ℓ⟩
            else if m.succ = j.succ then y else ⟨0, Nat.two_pow_pos ℓ⟩) =
            (fun m : Fin k =>
              if m.val < j.val then (prefixOf j (fun t => xs t.succ) m).getD ⟨0, Nat.two_pow_pos ℓ⟩
              else if m = j then y else ⟨0, Nat.two_pow_pos ℓ⟩) := by
          funext m
          by_cases hlt : m.val < j.val
          · have hlt' : m.succ.val < j.succ.val := Nat.succ_lt_succ hlt
            simp [hlt, hlt', prefixOf]
          · have hlt' : ¬ (m.succ.val < j.succ.val) := by
              simp only [Fin.val_succ]; omega
            by_cases heq : m = j
            · subst heq; simp [hlt, hlt']
            · have heq' : m.succ ≠ j.succ := fun h => heq (Fin.succ_inj.mp h)
              simp [hlt, hlt', heq, heq']
        rw [hhead, htail]
        have ih := packAtChunk_le_packChunks_iff k ℓ j (fun t => xs t.succ) y
        dsimp only [packAtChunk] at ih
        omega

/-- `packAtChunk` is strictly monotone in `y` for any fixed `(i, pref)`. -/
theorem packAtChunk_strictMono :
    ∀ (k ℓ : Nat) (i : Fin k) (pref : Fin k → Option (Fin (2 ^ ℓ)))
      {y1 y2 : Fin (2 ^ ℓ)}, y1.val < y2.val →
      (packAtChunk k ℓ i pref y1).val < (packAtChunk k ℓ i pref y2).val
  | 0, _, i, _, _, _, _ => Fin.elim0 i
  | k + 1, ℓ, i, pref, y1, y2, hlt => by
      refine Fin.cases ?_ ?_ i
      · dsimp only [packAtChunk, packChunks]
        have hhead : ∀ y : Fin (2 ^ ℓ), (if (0 : Fin (k + 1)).val < (0 : Fin (k + 1)).val then
            (pref 0).getD ⟨0, Nat.two_pow_pos ℓ⟩
            else if (0 : Fin (k + 1)) = 0 then y else ⟨0, Nat.two_pow_pos ℓ⟩) = y := fun _ => by simp
        have htail : ∀ y : Fin (2 ^ ℓ), (fun j : Fin k =>
            if j.succ.val < (0 : Fin (k + 1)).val then
              (pref j.succ).getD ⟨0, Nat.two_pow_pos ℓ⟩
            else if j.succ = 0 then y else ⟨0, Nat.two_pow_pos ℓ⟩) =
            (fun _ => ⟨0, Nat.two_pow_pos ℓ⟩) := fun y => by
          funext j; simp [Fin.succ_ne_zero]
        rw [hhead y1, hhead y2, htail y1, htail y2, packChunks_zero_all, Nat.add_zero, Nat.add_zero]
        exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      · intro j
        dsimp only [packAtChunk, packChunks]
        have hhead : ∀ y : Fin (2 ^ ℓ), (if (0 : Fin (k + 1)).val < j.succ.val then
            (pref 0).getD ⟨0, Nat.two_pow_pos ℓ⟩
            else if (0 : Fin (k + 1)) = j.succ then y else ⟨0, Nat.two_pow_pos ℓ⟩) =
            (pref 0).getD ⟨0, Nat.two_pow_pos ℓ⟩ := fun _ => by simp
        have htail : ∀ y : Fin (2 ^ ℓ), (fun m : Fin k =>
            if m.succ.val < j.succ.val then
              (pref m.succ).getD ⟨0, Nat.two_pow_pos ℓ⟩
            else if m.succ = j.succ then y else ⟨0, Nat.two_pow_pos ℓ⟩) =
            (fun m : Fin k =>
              if m.val < j.val then (pref m.succ).getD ⟨0, Nat.two_pow_pos ℓ⟩
              else if m = j then y else ⟨0, Nat.two_pow_pos ℓ⟩) := fun y => by
          funext m
          by_cases hm : m.val < j.val
          · have hm' : m.succ.val < j.succ.val := Nat.succ_lt_succ hm
            simp [hm, hm']
          · have hm' : ¬ (m.succ.val < j.succ.val) := by simp only [Fin.val_succ]; omega
            by_cases heq : m = j
            · subst heq; simp [hm, hm']
            · have heq' : m.succ ≠ j.succ := fun h => heq (Fin.succ_inj.mp h)
              simp [hm, hm', heq, heq']
        rw [hhead y1, hhead y2, htail y1, htail y2]
        have ih := packAtChunk_strictMono k ℓ j (fun m => pref m.succ) hlt
        dsimp only [packAtChunk] at ih
        omega

/-- Lift a colored database `S` into chunk `i` with prefix `pref`. -/
def packAtChunkDB (k ℓ n : Nat) (i : Fin k) (pref : Fin k → Option (Fin (2 ^ ℓ)))
    (S : ColorDB n ℓ) : ColorDB n (k * ℓ) :=
  fun j => (packAtChunk k ℓ i pref (S j).1, (S j).2)

/-- Chunk packing preserves `ValidColorPred` and `colorPredFn` identically. -/
theorem colorPredFn_packChunks {k ℓ n : Nat} (i : Fin k) (xs : Fin k → Fin (2 ^ ℓ))
    (S : ColorDB n ℓ) (hv : ValidColorPred (xs i) S) :
    ValidColorPred (packChunks k ℓ xs) (packAtChunkDB k ℓ n i (prefixOf i xs) S) ∧
    colorPredFn n (k * ℓ) (packChunks k ℓ xs) (packAtChunkDB k ℓ n i (prefixOf i xs) S) =
      colorPredFn n ℓ (xs i) S := by
  have hv' : ValidColorPred (packChunks k ℓ xs) (packAtChunkDB k ℓ n i (prefixOf i xs) S) := by
    constructor
    · intro j1 j2 heq
      by_contra hne
      have hkne : (S j1).1 ≠ (S j2).1 := fun h => hne (hv.1 j1 j2 h)
      rcases lt_or_gt_of_ne (fun h => hkne (Fin.ext h)) with hlt | hgt
      · have := packAtChunk_strictMono k ℓ i (prefixOf i xs) hlt
        dsimp only [packAtChunkDB] at heq; rw [heq] at this; omega
      · have := packAtChunk_strictMono k ℓ i (prefixOf i xs) hgt
        dsimp only [packAtChunkDB] at heq; rw [heq] at this; omega
    · obtain ⟨j0, hj0⟩ := hv.2
      exact ⟨j0, (packAtChunk_le_packChunks_iff k ℓ i xs (S j0).1).mpr hj0⟩
  refine ⟨hv', ?_⟩
  obtain ⟨jStar, hle, hmax⟩ := exists_max_of_valid hv
  have h1 := colorPredFn_eq_of_valid hv jStar hle hmax
  have h2 := colorPredFn_eq_of_valid hv' jStar
    ((packAtChunk_le_packChunks_iff k ℓ i xs (S jStar).1).mpr hle)
    (fun j hj => by
      have hj' := (packAtChunk_le_packChunks_iff k ℓ i xs (S j).1).mp hj
      have hkm := hmax j hj'
      rcases eq_or_lt_of_le hkm with heq | hlt
      · have : (S j).1 = (S jStar).1 := Fin.ext heq
        dsimp only [packAtChunkDB]; rw [this]
      · exact Nat.le_of_lt (packAtChunk_strictMono k ℓ i (prefixOf i xs) hlt))
  rw [h1, h2]
  rfl

/-- Prefix a query `x : Fin (2 ^ ℓ)` with a `c`-bit block index `i : Fin (2 ^ c)`. -/
def packBlockQuery (c ℓ : Nat) (i : Fin (2 ^ c)) (x : Fin (2 ^ ℓ)) : Fin (2 ^ (c + ℓ)) :=
  ⟨i.val * 2 ^ ℓ + x.val, by
    have hi : i.val < 2 ^ c := i.isLt
    have hx : x.val < 2 ^ ℓ := x.isLt
    rw [Nat.pow_add]
    have h1 : (i.val + 1) * 2 ^ ℓ ≤ 2 ^ c * 2 ^ ℓ := Nat.mul_le_mul_right _ hi
    have h2 : i.val * 2 ^ ℓ + 2 ^ ℓ = (i.val + 1) * 2 ^ ℓ := by ring
    omega⟩

/-- Combine `2 ^ c` colored databases of size `n` in `ℓ` bits into one database of size
`2 ^ c * n` in `c + ℓ` bits. -/
def packBlockDB (c ℓ n : Nat) (Ss : Fin (2 ^ c) → ColorDB n ℓ) : ColorDB (2 ^ c * n) (c + ℓ) :=
  fun idx =>
    let jr := finProdFinEquiv.symm idx
    (packBlockQuery c ℓ jr.1 (Ss jr.1 jr.2).1, (Ss jr.1 jr.2).2)

/-- Block-prefix embedding preserves `ValidColorPred` and `colorPredFn` identically. -/
theorem colorPredFn_packBlock {c ℓ n : Nat} (i : Fin (2 ^ c)) (x : Fin (2 ^ ℓ))
    (Ss : Fin (2 ^ c) → ColorDB n ℓ)
    (hvalidAll : ∀ j : Fin (2 ^ c), ∀ r1 r2 : Fin n, (Ss j r1).1 = (Ss j r2).1 → r1 = r2)
    (hvi : ValidColorPred x (Ss i)) :
    ValidColorPred (packBlockQuery c ℓ i x) (packBlockDB c ℓ n Ss) ∧
    colorPredFn (2 ^ c * n) (c + ℓ) (packBlockQuery c ℓ i x) (packBlockDB c ℓ n Ss) =
      colorPredFn n ℓ x (Ss i) := by
  have hlt_pow : ∀ (a b : Fin (2 ^ c)) (u v : Fin (2 ^ ℓ)),
      a.val * 2 ^ ℓ + u.val = b.val * 2 ^ ℓ + v.val → a = b ∧ u = v := by
    intro a b u v heq
    have hu := u.isLt; have hv := v.isLt
    have hab : a.val = b.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (a.val + 1) * 2 ^ ℓ ≤ b.val * 2 ^ ℓ := Nat.mul_le_mul_right _ hlt
        have h2 : a.val * 2 ^ ℓ + 2 ^ ℓ = (a.val + 1) * 2 ^ ℓ := by ring
        omega
      · have h1 : (b.val + 1) * 2 ^ ℓ ≤ a.val * 2 ^ ℓ := Nat.mul_le_mul_right _ hgt
        have h2 : b.val * 2 ^ ℓ + 2 ^ ℓ = (b.val + 1) * 2 ^ ℓ := by ring
        omega
    exact ⟨Fin.ext hab, Fin.ext (by rw [hab] at heq; omega)⟩
  have hv' : ValidColorPred (packBlockQuery c ℓ i x) (packBlockDB c ℓ n Ss) := by
    constructor
    · intro idx1 idx2 heq
      dsimp only [packBlockDB, packBlockQuery] at heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      obtain ⟨hj, hk⟩ := hlt_pow _ _ _ _ hval
      have h1 : (finProdFinEquiv.symm idx1).1 = (finProdFinEquiv.symm idx2).1 := hj
      have h2 : (finProdFinEquiv.symm idx1).2 = (finProdFinEquiv.symm idx2).2 := by
        apply hvalidAll (finProdFinEquiv.symm idx2).1
        rw [h1] at hk
        exact hk
      exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
    · obtain ⟨r0, hr0⟩ := hvi.2
      refine ⟨finProdFinEquiv (i, r0), ?_⟩
      dsimp only [packBlockDB, packBlockQuery]
      simp only [Equiv.symm_apply_apply]
      omega
  refine ⟨hv', ?_⟩
  obtain ⟨rStar, hrle, hrmax⟩ := exists_max_of_valid hvi
  have h1 := colorPredFn_eq_of_valid hvi rStar hrle hrmax
  let idxStar := finProdFinEquiv (i, rStar)
  have h2 := colorPredFn_eq_of_valid hv' idxStar
    (by dsimp only [idxStar, packBlockDB, packBlockQuery]; simp; omega)
    (fun idx hidx => by
      dsimp only [idxStar, packBlockDB, packBlockQuery] at hidx ⊢
      simp only [Equiv.symm_apply_apply]
      let j := (finProdFinEquiv.symm idx).1
      let r := (finProdFinEquiv.symm idx).2
      change j.val * 2 ^ ℓ + (Ss j r).1.val ≤ i.val * 2 ^ ℓ + x.val at hidx
      change j.val * 2 ^ ℓ + (Ss j r).1.val ≤ i.val * 2 ^ ℓ + (Ss i rStar).1.val
      rcases lt_trichotomy j.val i.val with hlt | heq | hgt
      · have h1 : (j.val + 1) * 2 ^ ℓ ≤ i.val * 2 ^ ℓ := Nat.mul_le_mul_right _ hlt
        have h2 : j.val * 2 ^ ℓ + 2 ^ ℓ = (j.val + 1) * 2 ^ ℓ := by ring
        have hlt2 : (Ss j r).1.val < 2 ^ ℓ := (Ss j r).1.isLt
        omega
      · have hji : j = i := Fin.ext heq
        subst hji
        have : (Ss j r).1.val ≤ x.val := by omega
        have := hrmax r this
        omega
      · have h1 : (i.val + 1) * 2 ^ ℓ ≤ j.val * 2 ^ ℓ := Nat.mul_le_mul_right _ hgt
        have h2 : i.val * 2 ^ ℓ + 2 ^ ℓ = (i.val + 1) * 2 ^ ℓ := by ring
        have hxlt : x.val < 2 ^ ℓ := x.isLt
        omega)
  rw [h1, h2]
  simp [idxStar, packBlockDB]

/-- Number of keys `predSize cB t = (2 ^ cB) ^ t` at recursion depth `t`. -/
def predSize (cB : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => 2 ^ cB * predSize cB t

/-- Exact formula `predSize cB t = (2 ^ cB) ^ t`. -/
theorem predSize_eq_pow (cB : Nat) : ∀ t : Nat, predSize cB t = (2 ^ cB) ^ t
  | 0 => rfl
  | t + 1 => by
      dsimp only [predSize]
      rw [predSize_eq_pow cB t, Nat.pow_succ, Nat.mul_comm]

/-- Universe bit-width `predBits kA cB t` at recursion depth `t`:
`predBits kA cB 0 = 0`, `predBits kA cB (t + 1) = kA * (cB + predBits kA cB t)`. -/
def predBits (kA cB : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => kA * (cB + predBits kA cB t)

/-- Explicit upper bound `predBits kA cB t ≤ cB * (kA + 1) ^ t` (for `0 < kA`). -/
theorem predBits_le (kA cB : Nat) (hkA : 0 < kA) :
    ∀ t : Nat, predBits kA cB t ≤ cB * (kA + 1) ^ t
  | 0 => Nat.zero_le _
  | t + 1 => by
      have ih := predBits_le kA cB hkA t
      dsimp only [predBits]
      have h1 : cB + predBits kA cB t ≤ cB * (kA + 1) ^ t + cB := by omega
      have h2 : 1 ≤ (kA + 1) ^ t := Nat.one_le_pow t (kA + 1) (Nat.succ_pos kA)
      have h3 : kA * (cB + predBits kA cB t) ≤ kA * (cB * (kA + 1) ^ t + cB) :=
        Nat.mul_le_mul_left kA h1
      have h4 : cB * (kA + 1) ^ (t + 1) = kA * (cB * (kA + 1) ^ t) + cB * (kA + 1) ^ t := by
        rw [Nat.pow_succ]; ring
      have h5 : kA * cB ≤ cB * (kA + 1) ^ t ∨ t = 0 := by
        cases t with
        | zero => right; rfl
        | succ m =>
            left
            have hpow : kA + 1 ≤ (kA + 1) ^ (m + 1) :=
              Nat.le_self_pow (Nat.succ_ne_zero m) (kA + 1)
            have : kA * cB ≤ cB * (kA + 1) := by
              calc
                kA * cB = cB * kA := Nat.mul_comm _ _
                _ ≤ cB * (kA + 1) := Nat.mul_le_mul_left cB (Nat.le_succ kA)
            exact Nat.le_trans this (Nat.mul_le_mul_left cB hpow)
      rcases h5 with hle | rfl
      · have hmul : kA * (cB * (kA + 1) ^ t + cB) = kA * (cB * (kA + 1) ^ t) + kA * cB := by ring
        omega
      · simp only [predBits, Nat.add_zero, Nat.zero_add, Nat.pow_one]
        calc
          kA * cB = cB * kA := Nat.mul_comm _ _
          _ ≤ cB * (kA + 1) := Nat.mul_le_mul_left cB (Nat.le_succ kA)

/-- Inductive coupled hard joint distribution `predHardDist kA cB t` on
`Fin (2 ^ predBits kA cB t) × ColorDB (predSize cB t) (predBits kA cB t)`. -/
noncomputable def predHardDist (kA cB : Nat) :
    ∀ t : Nat, Fin (2 ^ predBits kA cB t) × ColorDB (predSize cB t) (predBits kA cB t) → ℝ
  | 0 => @unifDist (Fin (2 ^ 0) × ColorDB 1 0) _
  | t + 1 =>
      let νPrev := predHardDist kA cB t
      let νBob := liftBlockBobDist (2 ^ cB) νPrev
      let νMid := pushDist
        (fun ixy => (packBlockQuery cB (predBits kA cB t) ixy.1.1 ixy.1.2,
          packBlockDB cB (predBits kA cB t) (predSize cB t) ixy.2))
        νBob
      let νAlice := liftPrefixAliceDist kA νMid
      pushDist
        (fun xipy => (packChunks kA (cB + predBits kA cB t) xipy.1,
          packAtChunkDB kA (cB + predBits kA cB t) (predSize cB (t + 1))
            xipy.2.1 xipy.2.2.1 xipy.2.2.2))
        νAlice

private theorem isDist_and_valid_predHardDist (kA cB : Nat) (hkA : 0 < kA) :
    ∀ t : Nat,
      IsDist (predHardDist kA cB t) ∧
      ∀ x S, 0 < predHardDist kA cB t (x, S) → ValidColorPred x S
  | 0 => by
      refine ⟨isDist_unifDist, fun x S _ => ?_⟩
      constructor
      · intro j1 j2 _
        exact Fin.ext (by have h1 : j1.val < 1 := j1.isLt; have h2 : j2.val < 1 := j2.isLt; omega)
      · refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
        have h1 : (S ⟨0, Nat.zero_lt_one⟩).1.val < 1 := (S ⟨0, Nat.zero_lt_one⟩).1.isLt
        omega
  | t + 1 => by
      obtain ⟨hDist, hValid⟩ := isDist_and_valid_predHardDist kA cB hkA t
      have hcB : 0 < 2 ^ cB := Nat.two_pow_pos cB
      let νPrev := predHardDist kA cB t
      let νBob := liftBlockBobDist (2 ^ cB) νPrev
      let gBob := fun (ixy : (Fin (2 ^ cB) × Fin (2 ^ predBits kA cB t)) ×
          (Fin (2 ^ cB) → ColorDB (predSize cB t) (predBits kA cB t))) =>
        (packBlockQuery cB (predBits kA cB t) ixy.1.1 ixy.1.2,
          packBlockDB cB (predBits kA cB t) (predSize cB t) ixy.2)
      let νMid := pushDist gBob νBob
      let νAlice := liftPrefixAliceDist kA νMid
      let gAlice := fun (xipy : (Fin kA → Fin (2 ^ (cB + predBits kA cB t))) ×
          (Fin kA × (Fin kA → Option (Fin (2 ^ (cB + predBits kA cB t)))) ×
            ColorDB (predSize cB (t + 1)) (cB + predBits kA cB t))) =>
        (packChunks kA (cB + predBits kA cB t) xipy.1,
          packAtChunkDB kA (cB + predBits kA cB t) (predSize cB (t + 1))
            xipy.2.1 xipy.2.2.1 xipy.2.2.2)
      have hBobDist : IsDist νBob := isDist_liftBlockBobDist hcB hDist
      have hMidDist : IsDist νMid := isDist_pushDist gBob hBobDist
      have hAliceDist : IsDist νAlice := isDist_liftPrefixAliceDist hkA hMidDist
      refine ⟨isDist_pushDist gAlice hAliceDist, fun x S hpos => ?_⟩
      -- Extract preimage in `νAlice` with positive mass.
      have hpreA : ∃ xipy, gAlice xipy = (x, S) ∧ 0 < νAlice xipy := by
        by_contra hnone
        push Not at hnone
        have hzero : predHardDist kA cB (t + 1) (x, S) = 0 := by
          change pushDist gAlice νAlice (x, S) = 0
          unfold pushDist
          apply Finset.sum_eq_zero; intro xipy _
          split_ifs with heq
          · exact le_antisymm (hnone xipy heq) (hAliceDist.nonneg xipy)
          · rfl
        linarith
      obtain ⟨⟨xs, i, pref, Smid⟩, hAeq, hApos⟩ := hpreA
      have hpref_eq : pref = prefixOf i xs := by
        by_contra hne
        unfold νAlice liftPrefixAliceDist at hApos
        simp [hne] at hApos
      have hMidPos : 0 < νMid (xs i, Smid) := by
        unfold νAlice liftPrefixAliceDist at hApos
        simp only [hpref_eq, ↓reduceIte] at hApos
        have hcpos : 0 < condY νMid (xs i) Smid := by
          by_contra hc0
          push Not at hc0
          have hc0' : condY νMid (xs i) Smid = 0 :=
            le_antisymm hc0 (condY_nonneg hMidDist _ _)
          rw [hc0', mul_zero] at hApos; linarith
        unfold condY at hcpos
        split_ifs at hcpos with hm0
        · linarith
        · have hmpos : 0 < margX νMid (xs i) :=
            lt_of_le_of_ne ((isDist_margX hMidDist).nonneg _) (Ne.symm hm0)
          exact (div_pos_iff_of_pos_right hmpos).mp hcpos
      -- Extract preimage in `νBob` with positive mass.
      have hpreB : ∃ ixy, gBob ixy = (xs i, Smid) ∧ 0 < νBob ixy := by
        by_contra hnone
        push Not at hnone
        have hzero : νMid (xs i, Smid) = 0 := by
          unfold νMid pushDist
          apply Finset.sum_eq_zero; intro ixy _
          split_ifs with heq
          · exact le_antisymm (hnone ixy heq) (hBobDist.nonneg ixy)
          · rfl
        linarith
      obtain ⟨⟨⟨ib, xb⟩, Ss⟩, hBeq, hBpos⟩ := hpreB
      have hAllDistinct : ∀ j : Fin (2 ^ cB), ∀ r1 r2 : Fin (predSize cB t),
          (Ss j r1).1 = (Ss j r2).1 → r1 = r2 := by
        intro j
        have hmj : 0 < margY νPrev (Ss j) := by
          by_contra hm0
          push Not at hm0
          have hm0' : margY νPrev (Ss j) = 0 :=
            le_antisymm hm0 ((isDist_margY hDist).nonneg _)
          have hp0 : prodDist (margY νPrev) (2 ^ cB) Ss = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) hm0'
          unfold νBob liftBlockBobDist at hBpos
          simp [hp0] at hBpos
        have hex : ∃ x0, 0 < νPrev (x0, Ss j) := by
          by_contra hnone
          push Not at hnone
          have : margY νPrev (Ss j) = 0 := by
            unfold margY
            apply Finset.sum_eq_zero; intro x0 _
            exact le_antisymm (hnone x0) (hDist.nonneg (x0, Ss j))
          linarith
        obtain ⟨x0, hx0⟩ := hex
        exact (hValid x0 (Ss j) hx0).1
      have hPrevPos : 0 < νPrev (xb, Ss ib) := by
        unfold νBob liftBlockBobDist at hBpos
        have hcpos : 0 < condX νPrev (Ss ib) xb := by
          by_contra hc0
          push Not at hc0
          have hnn : 0 ≤ condX νPrev (Ss ib) xb := by
            unfold condX; split_ifs; exact le_rfl
            exact div_nonneg (hDist.nonneg _) ((isDist_margY hDist).nonneg _)
          have hc0' : condX νPrev (Ss ib) xb = 0 := le_antisymm hc0 hnn
          rw [hc0', mul_zero] at hBpos; linarith
        unfold condX at hcpos
        split_ifs at hcpos with hm0
        · linarith
        · have hmpos : 0 < margY νPrev (Ss ib) :=
            lt_of_le_of_ne ((isDist_margY hDist).nonneg _) (Ne.symm hm0)
          exact (div_pos_iff_of_pos_right hmpos).mp hcpos
      have hMidValid : ValidColorPred (xs i) Smid := by
        have hB1 : packBlockQuery cB (predBits kA cB t) ib xb = xs i := (Prod.mk.inj hBeq).1
        have hB2 : packBlockDB cB (predBits kA cB t) (predSize cB t) Ss = Smid :=
          (Prod.mk.inj hBeq).2
        rw [← hB1, ← hB2]
        exact (colorPredFn_packBlock ib xb Ss hAllDistinct (hValid xb (Ss ib) hPrevPos)).1
      have hA1 : packChunks kA (cB + predBits kA cB t) xs = x := (Prod.mk.inj hAeq).1
      have hA2 : packAtChunkDB kA (cB + predBits kA cB t) (predSize cB (t + 1)) i pref Smid = S :=
        (Prod.mk.inj hAeq).2
      rw [← hA1, ← hA2, hpref_eq]
      exact (colorPredFn_packChunks i xs Smid hMidValid).1

/-- **Inductive Round-Elimination Lower Bound for Colored Predecessor Search:**
For any `a b kA cB t : Nat` (`0 < kA`) and any deterministic `(2 * t)`-round Alice-first protocol
`P` for `colorPredFn (predSize cB t) (predBits kA cB t)`:
`1 / 2 ≤ jointDistErr (predHardDist kA cB t) P (colorPredFn _ _)
  + t * (√(a * ln 2 / (2 * kA)) + √(b * ln 2 / (2 * 2 ^ cB)))`. -/
theorem colorPred_asymComm_round_elim_lb {a b kA cB : Nat} (hkA : 0 < kA) :
    ∀ (t : Nat)
      (P : AsymDetProto (Fin (2 ^ predBits kA cB t))
        (ColorDB (predSize cB t) (predBits kA cB t)) Bool a b (2 * t) .alice),
      (1 : ℝ) / 2 ≤
        jointDistErr (predHardDist kA cB t) P (colorPredFn (predSize cB t) (predBits kA cB t)) +
          (t : ℝ) * (Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
            Real.sqrt ((b : ℝ) * Real.log 2 / (2 * ((2 ^ cB : Nat) : ℝ))))
  | 0, P => by
      cases P with
      | leafA out =>
          simp only [Nat.cast_zero, zero_mul, add_zero]
          unfold jointDistErr predHardDist unifDist
          rw [Fintype.sum_prod_type]
          have hcard : Fintype.card (Fin (2 ^ 0) × ColorDB 1 0) = 2 := by
            simp [ColorDB]
          rw [hcard]
          have hxuniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, Nat.zero_lt_one⟩} := by
            ext x
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (by have := x.isLt; simp at this; omega)
          change (1 : ℝ) / 2 ≤ ∑ x : Fin (2 ^ 0), ∑ S : ColorDB 1 0,
            (1 : ℝ) / 2 * (if out x = colorPredFn 1 0 x S then 0 else 1)
          rw [hxuniv, Finset.sum_singleton]
          let S0 : ColorDB 1 0 := fun _ => (⟨0, Nat.zero_lt_one⟩, false)
          let S1 : ColorDB 1 0 := fun _ => (⟨0, Nat.zero_lt_one⟩, true)
          have hne : S0 ≠ S1 := by
            intro h
            have := congrFun h ⟨0, Nat.zero_lt_one⟩
            simp [S0, S1] at this
          have huniv : (Finset.univ : Finset (ColorDB 1 0)) = {S0, S1} := by
            ext S
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            cases hc : (S ⟨0, Nat.zero_lt_one⟩).2 with
            | false =>
                left; funext j
                have hj : j = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
                subst hj
                apply Prod.ext
                · exact Fin.ext (by have := (S ⟨0, Nat.zero_lt_one⟩).1.isLt; simp at this; omega)
                · exact hc
            | true =>
                right; funext j
                have hj : j = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
                subst hj
                apply Prod.ext
                · exact Fin.ext (by have := (S ⟨0, Nat.zero_lt_one⟩).1.isLt; simp at this; omega)
                · exact hc
          rw [huniv, Finset.sum_pair hne]
          have hc0 : colorPredFn 1 0 ⟨0, Nat.zero_lt_one⟩ S0 = false := by decide
          have hc1 : colorPredFn 1 0 ⟨0, Nat.zero_lt_one⟩ S1 = true := by decide
          rw [hc0, hc1]
          let b : Bool := out ⟨0, Nat.zero_lt_one⟩
          change (1 : ℝ) / 2 ≤
            (1 : ℝ) / 2 * (if b = false then 0 else 1) +
              (1 : ℝ) / 2 * (if b = true then 0 else 1)
          cases b <;> norm_num
  | t + 1, P => by
      obtain ⟨hDistPrev, hValidPrev⟩ := isDist_and_valid_predHardDist kA cB hkA t
      have hcB : 0 < 2 ^ cB := Nat.two_pow_pos cB
      let νPrev := predHardDist kA cB t
      let νBob := liftBlockBobDist (2 ^ cB) νPrev
      let gBobX := fun (ix : Fin (2 ^ cB) × Fin (2 ^ predBits kA cB t)) =>
        packBlockQuery cB (predBits kA cB t) ix.1 ix.2
      let gBobY := fun (Ss : Fin (2 ^ cB) → ColorDB (predSize cB t) (predBits kA cB t)) =>
        packBlockDB cB (predBits kA cB t) (predSize cB t) Ss
      let νMid := pushDist (fun ixy => (gBobX ixy.1, gBobY ixy.2)) νBob
      let νAlice := liftPrefixAliceDist kA νMid
      let gAliceX := fun (xs : Fin kA → Fin (2 ^ (cB + predBits kA cB t))) =>
        packChunks kA (cB + predBits kA cB t) xs
      let gAliceY := fun (ipy : Fin kA × (Fin kA → Option (Fin (2 ^ (cB + predBits kA cB t)))) ×
          ColorDB (predSize cB (t + 1)) (cB + predBits kA cB t)) =>
        packAtChunkDB kA (cB + predBits kA cB t) (predSize cB (t + 1)) ipy.1 ipy.2.1 ipy.2.2
      have hBobDist : IsDist νBob := isDist_liftBlockBobDist hcB hDistPrev
      have hMidDist : IsDist νMid := isDist_pushDist _ hBobDist
      have hAliceDist : IsDist νAlice := isDist_liftPrefixAliceDist hkA hMidDist
      -- Helper: every pair in the support of `νMid` is valid!
      have hMidValid : ∀ xM SM, 0 < νMid (xM, SM) → ValidColorPred xM SM := by
        intro xM SM hpos
        have hpre : ∃ ixy, (gBobX ixy.1, gBobY ixy.2) = (xM, SM) ∧ 0 < νBob ixy := by
          by_contra hnone; push Not at hnone
          have h0 : νMid (xM, SM) = 0 := by
            unfold νMid pushDist; apply Finset.sum_eq_zero; intro ixy _
            split_ifs with heq
            · exact le_antisymm (hnone ixy heq) (hBobDist.nonneg ixy)
            · rfl
          linarith
        obtain ⟨⟨⟨ib, xb⟩, Ss⟩, heq, hBpos⟩ := hpre
        have hAllD : ∀ j r1 r2, (Ss j r1).1 = (Ss j r2).1 → r1 = r2 := by
          intro j
          have hmj : 0 < margY νPrev (Ss j) := by
            by_contra hm0; push Not at hm0
            have hp0 : prodDist (margY νPrev) (2 ^ cB) Ss = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j)
                (le_antisymm hm0 ((isDist_margY hDistPrev).nonneg _))
            unfold νBob liftBlockBobDist at hBpos; simp [hp0] at hBpos
          have hex : ∃ x0, 0 < νPrev (x0, Ss j) := by
            by_contra hnone; push Not at hnone
            have : margY νPrev (Ss j) = 0 := by
              unfold margY; apply Finset.sum_eq_zero; intro x0 _
              exact le_antisymm (hnone x0) (hDistPrev.nonneg _)
            linarith
          obtain ⟨x0, hx0⟩ := hex; exact (hValidPrev x0 (Ss j) hx0).1
        have hPrevPos : 0 < νPrev (xb, Ss ib) := by
          unfold νBob liftBlockBobDist at hBpos
          have hcpos : 0 < condX νPrev (Ss ib) xb := by
            by_contra hc0; push Not at hc0
            have hnn : 0 ≤ condX νPrev (Ss ib) xb := by
              unfold condX; split_ifs; exact le_rfl
              exact div_nonneg (hDistPrev.nonneg _) ((isDist_margY hDistPrev).nonneg _)
            rw [le_antisymm hc0 hnn, mul_zero] at hBpos; linarith
          unfold condX at hcpos; split_ifs at hcpos with hm0
          · linarith
          · exact (div_pos_iff_of_pos_right
              (lt_of_le_of_ne ((isDist_margY hDistPrev).nonneg _) (Ne.symm hm0))).mp hcpos
        rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
        exact (colorPredFn_packBlock ib xb Ss hAllD (hValidPrev xb (Ss ib) hPrevPos)).1
      -- Step 1: Eliminate Alice's first round (`2 * (t + 1) → 2 * t + 1`, `.alice → .bob`).
      have h2t : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      let P1 : AsymDetProto _ _ Bool a b ((2 * t + 1) + 1) .alice :=
        (castRounds h2t P).mapInputs gAliceX gAliceY
      have hP1_err : jointDistErr (predHardDist kA cB (t + 1)) P
          (colorPredFn (predSize cB (t + 1)) (predBits kA cB (t + 1))) =
          jointDistErr νAlice P1
            (fun xs ipy => colorPredFn (predSize cB (t + 1)) (cB + predBits kA cB t)
              (xs ipy.1) ipy.2.2) := by
        have hcastP : jointDistErr (predHardDist kA cB (t + 1)) P
            (colorPredFn (predSize cB (t + 1)) (predBits kA cB (t + 1))) =
            jointDistErr (predHardDist kA cB (t + 1)) (castRounds h2t P)
              (colorPredFn (predSize cB (t + 1)) (predBits kA cB (t + 1))) := by
          unfold jointDistErr
          apply Finset.sum_congr rfl; intro xy _
          rw [castRounds_eval]
        rw [hcastP]
        exact jointDistErr_pushDist gAliceX gAliceY νAlice (castRounds h2t P)
          (colorPredFn (predSize cB (t + 1)) (predBits kA cB (t + 1)))
          (fun xs ipy => colorPredFn (predSize cB (t + 1)) (cB + predBits kA cB t)
            (xs ipy.1) ipy.2.2)
          (fun xs ipy hpos => by
            rcases ipy with ⟨i, pref, Smid⟩
            have hpeq : pref = prefixOf i xs := by
              by_contra hne; unfold νAlice liftPrefixAliceDist at hpos; simp [hne] at hpos
            have hmpos : 0 < νMid (xs i, Smid) := by
              unfold νAlice liftPrefixAliceDist at hpos; simp only [hpeq, ↓reduceIte] at hpos
              have hcpos : 0 < condY νMid (xs i) Smid := by
                by_contra hc0; push Not at hc0
                rw [le_antisymm hc0 (condY_nonneg hMidDist _ _), mul_zero] at hpos; linarith
              unfold condY at hcpos; split_ifs at hcpos with hm0
              · linarith
              · exact (div_pos_iff_of_pos_right
                  (lt_of_le_of_ne ((isDist_margX hMidDist).nonneg _) (Ne.symm hm0))).mp hcpos
            subst hpeq
            exact (colorPredFn_packChunks i xs Smid (hMidValid (xs i) Smid hmpos)).2)
          hAliceDist
      obtain ⟨Qmid, hQmid⟩ := mnsw_round_elimination_joint_prefix_alice hkA hMidDist P1
        (colorPredFn (predSize cB (t + 1)) (cB + predBits kA cB t))
      -- Step 2: Eliminate Bob's round (`2 * t + 1 → 2 * t`, `.bob → .alice`).
      let P2 : AsymDetProto _ _ Bool a b (2 * t + 1) .bob := Qmid.mapInputs gBobX gBobY
      have hP2_err : jointDistErr νMid Qmid
          (colorPredFn (predSize cB (t + 1)) (cB + predBits kA cB t)) =
          jointDistErr νBob P2
            (blockSelectB (colorPredFn (predSize cB t) (predBits kA cB t)) (2 ^ cB)) := by
        exact jointDistErr_pushDist gBobX gBobY νBob Qmid
          (colorPredFn (predSize cB (t + 1)) (cB + predBits kA cB t))
          (blockSelectB (colorPredFn (predSize cB t) (predBits kA cB t)) (2 ^ cB))
          (fun ix Ss hBpos => by
            rcases ix with ⟨ib, xb⟩
            have hAllD : ∀ j r1 r2, (Ss j r1).1 = (Ss j r2).1 → r1 = r2 := by
              intro j
              have hmj : 0 < margY νPrev (Ss j) := by
                by_contra hm0; push Not at hm0
                have hp0 : prodDist (margY νPrev) (2 ^ cB) Ss = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ j)
                    (le_antisymm hm0 ((isDist_margY hDistPrev).nonneg _))
                unfold νBob liftBlockBobDist at hBpos; simp [hp0] at hBpos
              have hex : ∃ x0, 0 < νPrev (x0, Ss j) := by
                by_contra hnone; push Not at hnone
                have : margY νPrev (Ss j) = 0 := by
                  unfold margY; apply Finset.sum_eq_zero; intro x0 _
                  exact le_antisymm (hnone x0) (hDistPrev.nonneg _)
                linarith
              obtain ⟨x0, hx0⟩ := hex; exact (hValidPrev x0 (Ss j) hx0).1
            have hPrevPos : 0 < νPrev (xb, Ss ib) := by
              unfold νBob liftBlockBobDist at hBpos
              have hcpos : 0 < condX νPrev (Ss ib) xb := by
                by_contra hc0; push Not at hc0
                have hnn : 0 ≤ condX νPrev (Ss ib) xb := by
                  unfold condX; split_ifs; exact le_rfl
                  exact div_nonneg (hDistPrev.nonneg _) ((isDist_margY hDistPrev).nonneg _)
                rw [le_antisymm hc0 hnn, mul_zero] at hBpos; linarith
              unfold condX at hcpos; split_ifs at hcpos with hm0
              · linarith
              · exact (div_pos_iff_of_pos_right
                  (lt_of_le_of_ne ((isDist_margY hDistPrev).nonneg _) (Ne.symm hm0))).mp hcpos
            exact (colorPredFn_packBlock ib xb Ss hAllD (hValidPrev xb (Ss ib) hPrevPos)).2)
          hBobDist
      obtain ⟨Qprev, hQprev⟩ := mnsw_round_elimination_joint_block_bob hcB hDistPrev P2
        (colorPredFn (predSize cB t) (predBits kA cB t))
      have ih := colorPred_asymComm_round_elim_lb hkA t Qprev
      push_cast at ih hQmid hQprev ⊢
      linarith

private def mapMonoQuery {ℓ0 ℓ s w : Nat}
    (embX : Fin (2 ^ ℓ0) → Fin (2 ^ ℓ)) (clamp : Fin (2 ^ ℓ) → Fin (2 ^ ℓ0)) :
    ∀ {t' : Nat}, CellProbeQuery (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) s w t' →
      CellProbeQuery (Fin (2 ^ ℓ0)) (Fin (2 ^ ℓ0)) s w t'
  | _, .answer out => .answer (fun x => clamp (out (embX x)))
  | _, .probe addr next =>
      .probe (fun x => addr (embX x)) (fun v => mapMonoQuery embX clamp (next v))

private theorem mapMonoQuery_eval {ℓ0 ℓ s w : Nat}
    (embX : Fin (2 ^ ℓ0) → Fin (2 ^ ℓ)) (clamp : Fin (2 ^ ℓ) → Fin (2 ^ ℓ0)) :
    ∀ {t' : Nat} (Q : CellProbeQuery (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) s w t')
      (x : Fin (2 ^ ℓ0)) (mem : Fin s → Fin (2 ^ w)),
      (mapMonoQuery embX clamp Q).eval x mem = clamp (Q.eval (embX x) mem)
  | _, .answer _, _, _ => rfl
  | _, .probe addr next, x, mem =>
      mapMonoQuery_eval embX clamp (next (mem (addr (embX x)))) x mem

/-- Monotonicity of static predecessor search in `(n, ℓ)`: any randomized `t`-probe data structure
for `predFn n ℓ` also solves `predFn n0 ℓ0` whenever `0 < n0 ≤ n` and `ℓ0 ≤ ℓ`, with identical
`(s, w, t, R)` and error rate. -/
theorem predDS_monotone {n0 n ℓ0 ℓ s w t R p q : Nat} (hn0 : 0 < n0) (hn : n0 ≤ n) (hℓ : ℓ0 ≤ ℓ)
    (D : RandCellProbeDS (Fin (2 ^ ℓ)) (Fin n → Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) s w t R)
    (hD : D.HasErrorLe (predFn n ℓ) p q) :
    ∃ D0 : RandCellProbeDS (Fin (2 ^ ℓ0)) (Fin n0 → Fin (2 ^ ℓ0)) (Fin (2 ^ ℓ0)) s w t R,
      D0.HasErrorLe (predFn n0 ℓ0) p q := by
  have hpow : 2 ^ ℓ0 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
  let embX (x : Fin (2 ^ ℓ0)) : Fin (2 ^ ℓ) := ⟨x.val, Nat.lt_of_lt_of_le x.isLt hpow⟩
  let embS (S : Fin n0 → Fin (2 ^ ℓ0)) : Fin n → Fin (2 ^ ℓ) :=
    fun j => if h : j.val < n0 then embX (S ⟨j.val, h⟩) else embX (S ⟨0, hn0⟩)
  let clamp (y : Fin (2 ^ ℓ)) : Fin (2 ^ ℓ0) :=
    if h : y.val < 2 ^ ℓ0 then ⟨y.val, h⟩ else ⟨0, Nat.two_pow_pos ℓ0⟩
  have hpred_eq : ∀ (x : Fin (2 ^ ℓ0)) (S : Fin n0 → Fin (2 ^ ℓ0)),
      clamp (predFn n ℓ (embX x) (embS S)) = predFn n0 ℓ0 x S := by
    intro x S
    have hval : predVal (embX x) (embS S) = predVal x S := by
      have hset : ((Finset.univ.filter fun j : Fin n => (embS S j).val ≤ (embX x).val).image
          fun j => (embS S j).val) =
          ((Finset.univ.filter fun j : Fin n0 => (S j).val ≤ x.val).image fun j => (S j).val) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hjle, rfl⟩
          by_cases hlt : j.val < n0
          · refine ⟨⟨j.val, hlt⟩, ?_, ?_⟩
            · dsimp only [embS, embX] at hjle; simp [hlt] at hjle; exact hjle
            · dsimp only [embS, embX]; simp [hlt]
          · refine ⟨⟨0, hn0⟩, ?_, ?_⟩
            · dsimp only [embS, embX] at hjle; simp [hlt] at hjle; exact hjle
            · dsimp only [embS, embX]; simp [hlt]
        · rintro ⟨j, hjle, rfl⟩
          refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩, ?_, ?_⟩
          · dsimp only [embS, embX]; simp [j.isLt]; exact hjle
          · dsimp only [embS, embX]; simp [j.isLt]
      unfold predVal
      dsimp only
      rw [hset]
    dsimp only [clamp, predFn]
    have hlt : predVal (embX x) (embS S) < 2 ^ ℓ0 := hval ▸ predVal_lt x S
    simp only [hlt, ↓reduceDIte]
    exact Fin.ext hval
  let D0 : RandCellProbeDS (Fin (2 ^ ℓ0)) (Fin n0 → Fin (2 ^ ℓ0)) (Fin (2 ^ ℓ0)) s w t R :=
    ⟨D.hR, fun c =>
      { table := fun S => (D.ds c).table (embS S)
        query := mapMonoQuery embX clamp (D.ds c).query }⟩
  refine ⟨D0, fun x S => ?_⟩
  have hle : D0.errCount (predFn n0 ℓ0) x S ≤ D.errCount (predFn n ℓ) (embX x) (embS S) := by
    unfold RandCellProbeDS.errCount
    apply Finset.card_le_card; intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    intro heq
    apply hc
    dsimp only [D0, CellProbeDS.eval]
    rw [mapMonoQuery_eval]
    unfold CellProbeDS.eval at heq
    rw [heq, hpred_eq]
  exact Nat.le_trans (Nat.mul_le_mul_right q hle) (hD (embX x) (embS S))

/-- **Main Theorem 2 (MNSW Static Predecessor Search Cell-Probe Master Lower Bound):**
Let `0 < t`, `s ≤ 2 ^ a`, and set `kA := 18 * t ^ 2 * a + 1` and
`cB := Nat.clog 2 (18 * t ^ 2 * w + 1)`. If there exists a randomized `t`-probe cell-probe data
structure with `s` cells of `w` bits solving standard uncolored Predecessor Search `predFn n (ℓ + 1)`
with worst-case error at most `1 / 6`, then:
`n < (2 ^ cB) ^ t ∨ ℓ < predBits kA cB t`. -/
theorem mnsw_predecessor_cell_probe_master_lb {n ℓ s w t a R : Nat} (ht : 0 < t) (hs : s ≤ 2 ^ a)
    (D : RandCellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
      (Fin (2 ^ (ℓ + 1))) s w t R)
    (hD : D.HasErrorLe (predFn n (ℓ + 1)) 1 6) :
    let kA := 18 * t ^ 2 * a + 1
    let cB := Nat.clog 2 (18 * t ^ 2 * w + 1)
    n < (2 ^ cB) ^ t ∨ ℓ < predBits kA cB t := by
  intro kA cB
  by_contra hboth
  push Not at hboth
  obtain ⟨hn_ge, hℓ_ge⟩ := hboth
  have hkA_pos : 0 < kA := Nat.succ_pos _
  have hn0_pos : 0 < predSize cB t := by
    rw [predSize_eq_pow]; exact Nat.pow_pos (Nat.two_pow_pos cB)
  have hn0_le : predSize cB t ≤ n := by rw [predSize_eq_pow]; exact hn_ge
  have hℓ0_le : predBits kA cB t + 1 ≤ ℓ + 1 := Nat.succ_le_succ hℓ_ge
  obtain ⟨D0, hD0⟩ := predDS_monotone hn0_pos hn0_le hℓ0_le D hD
  let Dcol := predDS_to_colorPredDS D0
  have hDcol : Dcol.HasErrorLe (colorPredFn (predSize cB t) (predBits kA cB t)) 1 6 :=
    predDS_to_colorPredDS_hasErrorLe D0 hD0
  let P := cellProbe_to_asymComm_rand hs Dcol
  have hP : P.HasErrorLe (colorPredFn (predSize cB t) (predBits kA cB t)) 1 6 := by
    intro x S
    rw [cellProbe_to_asymComm_rand_errCount]
    exact hDcol x S
  have hHardDist : IsDist (predHardDist kA cB t) :=
    (isDist_and_valid_predHardDist kA cB hkA_pos t).1
  obtain ⟨c, hc⟩ := randProto_to_det_jointDistErr (by decide : 0 < 6) hHardDist P hP
  have hlb := colorPred_asymComm_round_elim_lb hkA_pos t (P.proto c)
  -- Show each square-root error term is `< 1 / (6 * t)`.
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA_lt : Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) < 1 / (6 * (t : ℝ)) := by
    have hsq : (a : ℝ) * Real.log 2 / (2 * (kA : ℝ)) < (1 / (6 * (t : ℝ))) ^ 2 := by
      have hkA_posR : (0 : ℝ) < 2 * (kA : ℝ) := by positivity
      have h36 : (0 : ℝ) < (6 * (t : ℝ)) ^ 2 := by positivity
      rw [one_div, inv_pow, ← one_div, div_lt_div_iff₀ hkA_posR h36]
      have hkA_def : (kA : ℝ) = 18 * (t : ℝ) ^ 2 * (a : ℝ) + 1 := by
        dsimp only [kA]; push_cast; ring
      rw [hkA_def]
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have h1 : (a : ℝ) * Real.log 2 ≤ (a : ℝ) := by nlinarith
      nlinarith [sq_nonneg (t : ℝ)]
    have hsqrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at hsqrt
  have hB_lt : Real.sqrt ((w : ℝ) * Real.log 2 / (2 * ((2 ^ cB : Nat) : ℝ))) < 1 / (6 * (t : ℝ)) := by
    have h2cB_ge : 18 * t ^ 2 * w + 1 ≤ 2 ^ cB := Nat.le_pow_clog (by decide : 1 < 2) _
    have h2cB_geR : 18 * (t : ℝ) ^ 2 * (w : ℝ) + 1 ≤ ((2 ^ cB : Nat) : ℝ) := by
      exact_mod_cast h2cB_ge
    have hsq : (w : ℝ) * Real.log 2 / (2 * ((2 ^ cB : Nat) : ℝ)) < (1 / (6 * (t : ℝ))) ^ 2 := by
      have hposR : (0 : ℝ) < 2 * ((2 ^ cB : Nat) : ℝ) := by positivity
      have h36 : (0 : ℝ) < (6 * (t : ℝ)) ^ 2 := by positivity
      rw [one_div, inv_pow, ← one_div, div_lt_div_iff₀ hposR h36]
      have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
      have h1 : (w : ℝ) * Real.log 2 ≤ (w : ℝ) := by nlinarith
      nlinarith [sq_nonneg (t : ℝ)]
    have hsqrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at hsqrt
  have hsum_lt : (t : ℝ) * (Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
      Real.sqrt ((w : ℝ) * Real.log 2 / (2 * ((2 ^ cB : Nat) : ℝ)))) < 1 / 3 := by
    have hadd : Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
        Real.sqrt ((w : ℝ) * Real.log 2 / (2 * ((2 ^ cB : Nat) : ℝ))) <
        1 / (6 * (t : ℝ)) + 1 / (6 * (t : ℝ)) := add_lt_add hA_lt hB_lt
    have hmul := mul_lt_mul_of_pos_left hadd htpos
    have hrhs : (t : ℝ) * (1 / (6 * (t : ℝ)) + 1 / (6 * (t : ℝ))) = 1 / 3 := by
      field_simp [htpos.ne']; ring
    linarith
  push_cast at hc
  linarith

/-- **Predecessor Corollary 1 (`Ω(log log U / log log s)` Lower Bound):**
Whenever `n ≥ (2 ^ Nat.clog 2 (18 * t ^ 2 * w + 1)) ^ t`, any `t`-probe `[s, w]` randomized
predecessor data structure (`s ≤ 2 ^ a`, error `≤ 1 / 6`) requires
`ℓ < Nat.clog 2 (18 * t ^ 2 * w + 1) * (18 * t ^ 2 * a + 2) ^ t`. -/
theorem mnsw_predecessor_loglogU_lb {n ℓ s w t a R : Nat} (ht : 0 < t) (hs : s ≤ 2 ^ a)
    (hn : (2 ^ Nat.clog 2 (18 * t ^ 2 * w + 1)) ^ t ≤ n)
    (D : RandCellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
      (Fin (2 ^ (ℓ + 1))) s w t R)
    (hD : D.HasErrorLe (predFn n (ℓ + 1)) 1 6) :
    ℓ < Nat.clog 2 (18 * t ^ 2 * w + 1) * (18 * t ^ 2 * a + 2) ^ t := by
  have h := mnsw_predecessor_cell_probe_master_lb ht hs D hD
  dsimp only at h
  rcases h with hlt | hℓ
  · omega
  · exact Nat.lt_of_lt_of_le hℓ
      (predBits_le (18 * t ^ 2 * a + 1) (Nat.clog 2 (18 * t ^ 2 * w + 1)) (Nat.succ_pos _) t)

/-- **Predecessor Corollary 2 (`Ω(log n / (log w + log t))` Lower Bound):**
Whenever `ℓ ≥ predBits (18 * t ^ 2 * a + 1) (Nat.clog 2 (18 * t ^ 2 * w + 1)) t`, any `t`-probe
`[s, w]` randomized predecessor data structure (`s ≤ 2 ^ a`, error `≤ 1 / 6`) requires
`n < (36 * t ^ 2 * w + 2) ^ t`. -/
theorem mnsw_predecessor_logn_lb {n ℓ s w t a R : Nat} (ht : 0 < t) (hs : s ≤ 2 ^ a)
    (hℓ : predBits (18 * t ^ 2 * a + 1) (Nat.clog 2 (18 * t ^ 2 * w + 1)) t ≤ ℓ)
    (D : RandCellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
      (Fin (2 ^ (ℓ + 1))) s w t R)
    (hD : D.HasErrorLe (predFn n (ℓ + 1)) 1 6) :
    n < (36 * t ^ 2 * w + 2) ^ t := by
  have h := mnsw_predecessor_cell_probe_master_lb ht hs D hD
  dsimp only at h
  rcases h with hlt | hℓlt
  · have hclog : 2 ^ Nat.clog 2 (18 * t ^ 2 * w + 1) ≤ 36 * t ^ 2 * w + 2 := by
      have hpos : 0 < 18 * t ^ 2 * w + 1 := Nat.succ_pos _
      have hpow : 2 ^ Nat.clog 2 (18 * t ^ 2 * w + 1) < 2 * (18 * t ^ 2 * w + 1) := by
        cases hc : Nat.clog 2 (18 * t ^ 2 * w + 1) with
        | zero => simp; omega
        | succ m =>
            have hlt' : 2 ^ m < 18 * t ^ 2 * w + 1 := by
              by_contra hge
              have hle : Nat.clog 2 (18 * t ^ 2 * w + 1) ≤ m :=
                (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
              omega
            rw [Nat.pow_succ]; omega
      have hlin : 36 * t ^ 2 * w + 2 = 2 * (18 * t ^ 2 * w + 1) := by ring
      omega
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_left hclog t)
  · omega

/-- **Predecessor Corollary 3 (Word-RAM `w = ℓ + 1` ⇒ `t = Ω(√(log n / log log n))` Lower Bound):**
In the word-RAM model where each cell holds one `(ℓ + 1)`-bit universe element (`w = ℓ + 1`) and
space is `s ≤ 2 ^ a`, choosing the hard universe bit-width `ℓ = predBits kA cB t` (for any fixed
`cB` satisfying `18 * t ^ 2 * (predBits kA cB t + 1) + 1 ≤ 2 ^ cB`, e.g.
`cB = Nat.clog 2 (18 * t ^ 2 * (ℓ + 1) + 1)`) forces `n < (2 ^ cB) ^ t`: specifically, for ANY
universe width `ℓ` with `ℓ = predBits (18 * t ^ 2 * a + 1) (Nat.clog 2 (18 * t ^ 2 * (ℓ + 1) + 1)) t`,
no `t`-probe data structure with `s ≤ 2 ^ a` cells of `ℓ + 1` bits solves `predFn n (ℓ + 1)`
unless `n < (36 * t ^ 2 * (ℓ + 1) + 2) ^ t` (which for `ℓ = 2 ^ Θ(t * log(t * a))` gives
`log n = O(t ^ 2 * log(t * a))`, i.e., `t = Ω(√(log n / log log n))`). -/
theorem mnsw_predecessor_word_ram_lb {n ℓ s t a R : Nat} (ht : 0 < t) (hs : s ≤ 2 ^ a)
    (hℓ : predBits (18 * t ^ 2 * a + 1) (Nat.clog 2 (18 * t ^ 2 * (ℓ + 1) + 1)) t ≤ ℓ)
    (D : RandCellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
      (Fin (2 ^ (ℓ + 1))) s (ℓ + 1) t R)
    (hD : D.HasErrorLe (predFn n (ℓ + 1)) 1 6) :
    n < (36 * t ^ 2 * (ℓ + 1) + 2) ^ t :=
  mnsw_predecessor_logn_lb ht hs hℓ D hD

/-! ## Section 3: Richness Cell-Probe Lower Bounds for Inner Product & Static Membership -/

/-- Inner Product mod 2 (`IP_m`) on `m`-bit Boolean vectors. -/
def ipBool (m : Nat) (x y : Fin m → Bool) : Bool :=
  (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card % 2 == 1

/-- Real `±1` Walsh character `(-1) ^ ⟨x, y⟩`. -/
def ipSign (m : Nat) (x y : Fin m → Bool) : ℝ :=
  if ipBool m x y then -1 else 1

private theorem ipBool_xor_right (m : Nat) (x y1 y2 : Fin m → Bool) :
    ipSign m x y1 * ipSign m x y2 = ipSign m x (fun i => xor (y1 i) (y2 i)) := by
  have hmod : ∀ (A B : Finset (Fin m)),
      (A.card + B.card) % 2 = ((A \ B) ∪ (B \ A)).card % 2 := by
    intro A B
    have h1 : A.card = (A \ B).card + (A ∩ B).card := (Finset.card_sdiff_add_card_inter A B).symm
    have h2 : B.card = (B \ A).card + (B ∩ A).card := (Finset.card_sdiff_add_card_inter B A).symm
    have hcomm : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
    have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      rw [Finset.mem_sdiff] at hi1 hi2; exact hi1.2 hi2.1
    rw [Finset.card_union_of_disjoint hdisj, h1, h2, hcomm]
    omega
  let A := Finset.univ.filter fun i : Fin m => x i = true ∧ y1 i = true
  let B := Finset.univ.filter fun i : Fin m => x i = true ∧ y2 i = true
  have hsym : (A \ B) ∪ (B \ A) =
      Finset.univ.filter fun i : Fin m => x i = true ∧ xor (y1 i) (y2 i) = true := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases x i <;> cases y1 i <;> cases y2 i <;> simp
  have hpar := hmod A B
  rw [hsym] at hpar
  unfold ipSign ipBool
  dsimp only [A, B] at hpar
  have hA : A.card % 2 = 0 ∨ A.card % 2 = 1 := by omega
  have hB : B.card % 2 = 0 ∨ B.card % 2 = 1 := by omega
  have hC : (Finset.univ.filter fun i : Fin m => x i = true ∧ xor (y1 i) (y2 i) = true).card % 2
      = (A.card + B.card) % 2 := hpar.symm
  rcases hA with ha | ha <;> rcases hB with hb | hb
  · have h0 : (A.card + B.card) % 2 = 0 := by omega
    rw [hC, h0]; simp [A, B, ha, hb]
  · have h1 : (A.card + B.card) % 2 = 1 := by omega
    rw [hC, h1]; simp [A, B, ha, hb]
  · have h1 : (A.card + B.card) % 2 = 1 := by omega
    rw [hC, h1]; simp [A, B, ha, hb]
  · have h0 : (A.card + B.card) % 2 = 0 := by omega
    rw [hC, h0]; simp [A, B, ha, hb]

private theorem sum_ipSign_eq (m : Nat) (z : Fin m → Bool) :
    ∑ x : Fin m → Bool, ipSign m x z = if z = (fun _ => false) then (2 ^ m : ℝ) else 0 := by
  by_cases hz : z = (fun _ => false)
  · subst hz
    simp only [↓reduceIte]
    have h1 : ∀ x : Fin m → Bool, ipSign m x (fun _ => false) = 1 := fun x => by
      simp [ipSign, ipBool]
    simp_rw [h1]
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · simp only [hz, ↓reduceIte]
    have hex : ∃ i0 : Fin m, z i0 = true := by
      by_contra hnone; push Not at hnone
      apply hz; funext i
      cases hzi : z i with
      | false => rfl
      | true => exact False.elim (hnone i hzi)
    obtain ⟨i0, hi0⟩ := hex
    let flip (x : Fin m → Bool) : Fin m → Bool := Function.update x i0 (!x i0)
    have hinv : Function.Involutive flip := by
      intro x; funext i
      by_cases hi : i = i0
      · subst hi; simp [flip]
      · simp [flip, hi]
    have hneg : ∀ x : Fin m → Bool, ipSign m (flip x) z = -ipSign m x z := by
      intro x
      have hcard : (Finset.univ.filter fun i : Fin m => flip x i = true ∧ z i = true).card + 1 =
          (Finset.univ.filter fun i : Fin m => x i = true ∧ z i = true).card ∨
          (Finset.univ.filter fun i : Fin m => x i = true ∧ z i = true).card + 1 =
          (Finset.univ.filter fun i : Fin m => flip x i = true ∧ z i = true).card := by
        let Sx := Finset.univ.filter fun i : Fin m => x i = true ∧ z i = true
        let Sf := Finset.univ.filter fun i : Fin m => flip x i = true ∧ z i = true
        cases hxi : x i0 with
        | true =>
            left
            have hmem : i0 ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi, hi0⟩
            have heq : Sf = Sx.erase i0 := by
              ext i; simp only [Sf, Sx, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                true_and]
              by_cases hi : i = i0
              · subst hi; simp [flip, hxi]
              · simp [flip, hi]
            change Sf.card + 1 = Sx.card
            rw [heq, Finset.card_erase_add_one hmem]
        | false =>
            right
            have hmem : i0 ∈ Sf := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hi0⟩
              simp [flip, hxi]
            have heq : Sx = Sf.erase i0 := by
              ext i; simp only [Sf, Sx, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                true_and]
              by_cases hi : i = i0
              · subst hi; simp [hxi]
              · simp [flip, hi]
            change Sx.card + 1 = Sf.card
            rw [heq, Finset.card_erase_add_one hmem]
      unfold ipSign ipBool
      rcases hcard with h1 | h2
      · by_cases hp : (Finset.univ.filter fun i : Fin m => flip x i = true ∧ z i = true).card % 2 = 1
        · have hp' : (Finset.univ.filter fun i : Fin m => x i = true ∧ z i = true).card % 2 = 0 := by
            omega
          simp [hp, hp']
        · have hp' : (Finset.univ.filter fun i : Fin m => x i = true ∧ z i = true).card % 2 = 1 := by
            omega
          simp [hp, hp']
      · by_cases hp : (Finset.univ.filter fun i : Fin m => x i = true ∧ z i = true).card % 2 = 1
        · have hp' : (Finset.univ.filter fun i : Fin m => flip x i = true ∧ z i = true).card % 2 = 0 := by
            omega
          simp [hp, hp']
        · have hp' : (Finset.univ.filter fun i : Fin m => flip x i = true ∧ z i = true).card % 2 = 1 := by
            omega
          simp [hp, hp']
    let σ : Equiv.Perm (Fin m → Bool) := Function.Involutive.toPerm flip hinv
    have hsum : ∑ x : Fin m → Bool, ipSign m x z = ∑ x : Fin m → Bool, ipSign m (σ x) z :=
      (Equiv.sum_comp σ _).symm
    have hneg_sum : ∑ x : Fin m → Bool, ipSign m (σ x) z = -(∑ x : Fin m → Bool, ipSign m x z) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro x _; exact hneg x
    linarith

/-- **Lindsey's Lemma for Inner Product Mod 2 (`ipBool_rect_walsh_bound`):**
For every rectangle `A × B ⊆ (Fin m → Bool) × (Fin m → Bool)`,
`(|{(x, y) ∈ A × B : ipBool m x y = false}| - |{(x, y) ∈ A × B : ipBool m x y = true}|)^2
  ≤ A.card * B.card * 2 ^ m`. -/
theorem ipBool_rect_walsh_bound (m : Nat) (A B : Finset (Fin m → Bool)) :
    ((((A ×ˢ B).filter fun xy => ipBool m xy.1 xy.2 = false).card : ℝ) -
      (((A ×ˢ B).filter fun xy => ipBool m xy.1 xy.2 = true).card : ℝ)) ^ 2 ≤
      (A.card : ℝ) * (B.card : ℝ) * (2 ^ m : ℝ) := by
  have hS : ∑ x ∈ A, ∑ y ∈ B, ipSign m x y =
      (((A ×ˢ B).filter fun xy => ipBool m xy.1 xy.2 = false).card : ℝ) -
      (((A ×ˢ B).filter fun xy => ipBool m xy.1 xy.2 = true).card : ℝ) := by
    rw [← Finset.sum_product']
    have hsplit : ∀ xy : (Fin m → Bool) × (Fin m → Bool),
        ipSign m xy.1 xy.2 =
          (if ipBool m xy.1 xy.2 = false then (1 : ℝ) else 0) -
          (if ipBool m xy.1 xy.2 = true then (1 : ℝ) else 0) := by
      intro xy; unfold ipSign; cases ipBool m xy.1 xy.2 <;> norm_num
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp
  rw [← hS]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun x => ∑ y ∈ B, ipSign m x y)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hfull : ∑ x ∈ A, (∑ y ∈ B, ipSign m x y) ^ 2 ≤
      ∑ x : Fin m → Bool, (∑ y ∈ B, ipSign m x y) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have heval : ∑ x : Fin m → Bool, (∑ y ∈ B, ipSign m x y) ^ 2 = (B.card : ℝ) * (2 ^ m : ℝ) := by
    have hsq : ∀ x : Fin m → Bool, (∑ y ∈ B, ipSign m x y) ^ 2 =
        ∑ y1 ∈ B, ∑ y2 ∈ B, ipSign m x (fun i => xor (y1 i) (y2 i)) := by
      intro x
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro y1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y2 _
      exact ipBool_xor_right m x y1 y2
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hsw : ∀ y1 ∈ B, ∑ x : Fin m → Bool, ∑ y2 ∈ B,
        ipSign m x (fun i => xor (y1 i) (y2 i)) =
        ∑ y2 ∈ B, ∑ x : Fin m → Bool, ipSign m x (fun i => xor (y1 i) (y2 i)) :=
      fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hsw]
    have hinner : ∀ y1 ∈ B, ∑ y2 ∈ B, ∑ x : Fin m → Bool,
        ipSign m x (fun i => xor (y1 i) (y2 i)) = (2 ^ m : ℝ) := by
      intro y1 hy1
      simp_rw [sum_ipSign_eq]
      have hiff : ∀ y2 : Fin m → Bool, ((fun i => xor (y1 i) (y2 i)) = fun _ => false) ↔ y2 = y1 := by
        intro y2; constructor
        · intro h; funext i
          have hi : xor (y1 i) (y2 i) = false := congrFun h i
          cases h1 : y1 i <;> cases h2 : y2 i <;> simp_all
        · intro h; subst h; funext i; cases y2 i <;> simp
      have heq : ∑ y2 ∈ B, (if (fun i => xor (y1 i) (y2 i)) = (fun _ => false) then (2 ^ m : ℝ)
          else 0) = ∑ y2 ∈ B, (if y2 = y1 then (2 ^ m : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro y2 _
        by_cases h : y2 = y1
        · simp [h, (hiff y2).mpr h]
        · have h' : (fun i => xor (y1 i) (y2 i)) ≠ fun _ => false := fun hh => h ((hiff y2).mp hh)
          simp [h, h']
      rw [heq, Finset.sum_ite_eq']
      simp [hy1]
    rw [Finset.sum_congr rfl hinner]
    simp
  have h1 : (∑ x ∈ A, ∑ y ∈ B, ipSign m x y) ^ 2 ≤ (A.card : ℝ) * ((B.card : ℝ) * (2 ^ m : ℝ)) :=
    le_trans hcs (mul_le_mul_of_nonneg_left (heval ▸ hfull) (Nat.cast_nonneg _))
  linarith

/-- `ipBool m` is `(2 ^ (m - 1), 2 ^ m - 1)`-rich for every `0 < m`: every nonzero `y` has exactly
`2 ^ (m - 1)` vectors `x` with `ipBool m x y = true`. -/
theorem ipBool_isRich {m : Nat} (hm : 0 < m) :
    IsRich (ipBool m) (2 ^ (m - 1)) (2 ^ m - 1) := by
  unfold IsRich
  have hcol : ∀ y : Fin m → Bool, y ≠ (fun _ => false) →
      (Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = true).card = 2 ^ (m - 1) := by
    intro y hy
    have hsum := sum_ipSign_eq m y
    simp only [hy, ↓reduceIte] at hsum
    have hsplit : ∑ x : Fin m → Bool, ipSign m x y =
        ((Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = false).card : ℝ) -
        ((Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = true).card : ℝ) := by
      have hp : ∀ x, ipSign m x y =
          (if ipBool m x y = false then (1 : ℝ) else 0) -
          (if ipBool m x y = true then (1 : ℝ) else 0) := fun x => by
        unfold ipSign; cases ipBool m x y <;> norm_num
      simp_rw [hp]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp
    have htot : (Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = false).card +
        (Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = true).card = 2 ^ m := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = false)
          (Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = true) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact Bool.false_ne_true h2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hun : (Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = false) ∪
          (Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = true) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases ipBool m x y <;> simp
      rw [hun, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have heq : (Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = false).card =
        (Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = true).card := by
      have hR : ((Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = false).card : ℝ) =
          ((Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = true).card : ℝ) := by
        linarith
      exact_mod_cast hR
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm1, Nat.pow_succ]
      ring
    omega
  have hsub : (Finset.univ.erase (fun _ : Fin m => false)) ⊆
      Finset.univ.filter (fun y : Fin m → Bool =>
        2 ^ (m - 1) ≤ (Finset.univ.filter fun x : Fin m → Bool => ipBool m x y = true).card) := by
    intro y hy
    rw [Finset.mem_erase] at hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcol y hy.1]⟩
  have hcard : (Finset.univ.erase (fun _ : Fin m => false)).card = 2 ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- **Main Theorem 3A (Deterministic Richness Cell-Probe Lower Bound for `IP_m`):**
Any deterministic `t`-probe cell-probe data structure with `s ≤ 2 ^ a` cells of `w` bits solving
`ipBool m` satisfies `m ≤ t * (2 * a + w) + 4` (hence `t = Ω(m / (w + log s))`). -/
theorem mnsw_ip_cell_probe_det_lb {m s w t a : Nat} (hm : 2 ≤ m) (hs : s ≤ 2 ^ a)
    (D : CellProbeDS (Fin m → Bool) (Fin m → Bool) Bool s w t)
    (hD : D.ComputesFn (ipBool m)) :
    m ≤ t * (2 * a + w) + 4 := by
  let P := cellProbe_to_asymTotalDet hs D
  have hP : P.ComputesFn (ipBool m) := fun x y => by
    rw [cellProbe_to_asymTotalDet_eval]; exact hD x y
  have hRich := ipBool_isRich (by omega : 0 < m)
  obtain ⟨A, B, hmono, huA, hvB⟩ := mnsw_richness_lemma_det hRich (Nat.two_pow_pos _)
    (by have : 2 ≤ 2 ^ m := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega)); omega) P hP
  have hwalsh := ipBool_rect_walsh_bound m A B
  have hfalse0 : ((A ×ˢ B).filter fun xy => ipBool m xy.1 xy.2 = false).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro xy hxy
    have ht := hmono xy.1 (Finset.mem_product.mp hxy).1 xy.2 (Finset.mem_product.mp hxy).2
    simp [ht]
  have htrueAll : ((A ×ˢ B).filter fun xy => ipBool m xy.1 xy.2 = true).card = A.card * B.card := by
    rw [← Finset.card_product]
    congr 1; ext xy; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hxy; exact hmono xy.1 (Finset.mem_product.mp hxy).1 xy.2 (Finset.mem_product.mp hxy).2
  rw [hfalse0, htrueAll] at hwalsh
  have hAB_pos : 0 < A.card * B.card := by
    have hA : 0 < A.card := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0
      rw [h0, Nat.zero_mul] at huA; exact absurd huA (Nat.not_le_of_lt (Nat.two_pow_pos _))
    have hB : 0 < B.card := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0
      rw [h0, Nat.zero_mul] at hvB
      have : 2 ≤ 2 ^ m := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    exact Nat.mul_pos hA hB
  have hAB_le : A.card * B.card ≤ 2 ^ m := by
    have hR : ((A.card * B.card : Nat) : ℝ) ^ 2 ≤ ((A.card * B.card : Nat) : ℝ) * (2 ^ m : ℝ) := by
      push_cast at hwalsh ⊢; linarith
    have hposR : (0 : ℝ) < ((A.card * B.card : Nat) : ℝ) := by exact_mod_cast hAB_pos
    have hR' : ((A.card * B.card : Nat) : ℝ) ≤ (2 ^ m : ℝ) := by nlinarith
    exact_mod_cast hR'
  -- Multiply `huA` and `hvB` and cancel `2 ^ m`.
  have hv_ge : 2 ^ (m - 1) ≤ 2 ^ m - 1 := by
    have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ]
      ring
    have h2 : 2 ≤ 2 ^ (m - 1) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hprod : 2 ^ (m - 1) * 2 ^ (m - 1) ≤ 2 ^ m * (2 ^ (t * a + 1) * 2 ^ (t * a + 1 + t * w)) := by
    calc
      2 ^ (m - 1) * 2 ^ (m - 1)
          ≤ (A.card * 2 ^ (t * a + 1)) * (B.card * 2 ^ (t * a + 1 + t * w)) :=
            Nat.mul_le_mul huA (Nat.le_trans hv_ge hvB)
      _ = (A.card * B.card) * (2 ^ (t * a + 1) * 2 ^ (t * a + 1 + t * w)) := by ring
      _ ≤ 2 ^ m * (2 ^ (t * a + 1) * 2 ^ (t * a + 1 + t * w)) := Nat.mul_le_mul_right _ hAB_le
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at hprod
  have hexp : (m - 1) + (m - 1) ≤ m + ((t * a + 1) + (t * a + 1 + t * w)) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hprod
  have hlin : t * (2 * a + w) = t * a + (t * a + t * w) := by ring
  omega

/-- **Main Theorem 3B (Two-Sided Randomized Richness Cell-Probe Lower Bound for `IP_m`):**
Any public-coin randomized `t`-probe cell-probe data structure with `s ≤ 2 ^ a` cells of `w` bits
solving `ipBool m` with two-sided error at most `1 / 40` satisfies `m ≤ t * (2 * a + w) + 10`. -/
theorem mnsw_ip_cell_probe_rand_lb {m s w t a R : Nat} (hm : 2 ≤ m) (hs : s ≤ 2 ^ a)
    (D : RandCellProbeDS (Fin m → Bool) (Fin m → Bool) Bool s w t R)
    (hD : D.HasErrorLe (ipBool m) 1 40) :
    m ≤ t * (2 * a + w) + 10 := by
  let P := cellProbe_to_asymTotalRand hs D
  have hP : P.HasErrorLe (ipBool m) 1 40 := by
    intro x y; rw [cellProbe_to_asymTotalRand_errCount]; exact hD x y
  have hRich := ipBool_isRich (by omega : 0 < m)
  have hcardX : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hDens : 4 * 1 * 5 * Fintype.card (Fin m → Bool) ≤ 40 * 1 * 2 ^ (m - 1) := by
    rw [hcardX]
    have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ]
      ring
    omega
  obtain ⟨A, B, hratio, huA, hvB⟩ := mnsw_richness_lemma_two_sided hRich (Nat.two_pow_pos _)
    (by have : 2 ≤ 2 ^ m := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega)); omega)
    (by decide : 0 < 40) (by decide : 0 < 1) (by decide : 4 * 1 ≤ 40) hDens P hP
  have hwalsh := ipBool_rect_walsh_bound m A B
  let n0 := ((A ×ˢ B).filter fun xy => ipBool m xy.1 xy.2 = false).card
  let n1 := ((A ×ˢ B).filter fun xy => ipBool m xy.1 xy.2 = true).card
  have htot : n0 + n1 = A.card * B.card := by
    have hdisj : Disjoint
        ((A ×ˢ B).filter fun xy => ipBool m xy.1 xy.2 = false)
        ((A ×ˢ B).filter fun xy => ipBool m xy.1 xy.2 = true) := by
      rw [Finset.disjoint_left]; intro xy h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact Bool.false_ne_true h2.2
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_product]
    congr 1; ext xy; simp only [Finset.mem_union, Finset.mem_filter, and_iff_left_iff_imp]
    cases ipBool m xy.1 xy.2 <;> simp
  -- Since `5 * n0 ≤ n1` and `n0 + n1 = |A| * |B|`, we have `3 * (n1 - n0) ≥ 2 * |A| * |B|`.
  have hdiff : 2 * (A.card * B.card) ≤ 3 * (n1 - n0) := by
    dsimp only [n0, n1] at hratio htot ⊢
    omega
  have hAB_pos : 0 < A.card * B.card := by
    have hA : 0 < A.card := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0
      rw [h0, Nat.zero_mul] at huA; exact absurd huA (Nat.not_le_of_lt (Nat.two_pow_pos _))
    have hB : 0 < B.card := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0
      rw [h0, Nat.zero_mul] at hvB
      have : 2 ≤ 2 ^ m := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    exact Nat.mul_pos hA hB
  have hAB_le : A.card * B.card ≤ 4 * 2 ^ m := by
    have hn01 : n0 ≤ n1 := by dsimp only [n0, n1] at hratio ⊢; omega
    have hR1 : (2 : ℝ) * ((A.card * B.card : Nat) : ℝ) ≤ 3 * ((n1 : ℝ) - (n0 : ℝ)) := by
      have hcast : (2 * (A.card * B.card) : ℝ) ≤ (3 * (n1 - n0) : ℝ) := by exact_mod_cast hdiff
      have hsub : ((n1 - n0 : Nat) : ℝ) = (n1 : ℝ) - (n0 : ℝ) := Nat.cast_sub hn01
      push_cast at hcast ⊢
      linarith
    have hsq : (4 : ℝ) * ((A.card * B.card : Nat) : ℝ) ^ 2 ≤
        9 * ((A.card * B.card : Nat) : ℝ) * (2 ^ m : ℝ) := by
      have hW : ((n0 : ℝ) - (n1 : ℝ)) ^ 2 ≤ ((A.card * B.card : Nat) : ℝ) * (2 ^ m : ℝ) := by
        push_cast at hwalsh ⊢; linarith
      have hW' : ((n1 : ℝ) - (n0 : ℝ)) ^ 2 ≤ ((A.card * B.card : Nat) : ℝ) * (2 ^ m : ℝ) := by
        linarith [show ((n1 : ℝ) - (n0 : ℝ)) ^ 2 = ((n0 : ℝ) - (n1 : ℝ)) ^ 2 by ring]
      nlinarith
    have hposR : (0 : ℝ) < ((A.card * B.card : Nat) : ℝ) := by exact_mod_cast hAB_pos
    have hR2 : ((A.card * B.card : Nat) : ℝ) ≤ 4 * (2 ^ m : ℝ) := by nlinarith
    exact_mod_cast hR2
  have hv_ge : 2 ^ (m - 1) ≤ 2 ^ m - 1 := by
    have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ]
      ring
    have h2 : 2 ≤ 2 ^ (m - 1) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hprod : 2 ^ (m - 1) * 2 ^ (m - 1) ≤
      (4 * 2 ^ m) * (2 ^ (t * a + 1 + 2) * 2 ^ (t * a + 1 + t * w + 2)) := by
    calc
      2 ^ (m - 1) * 2 ^ (m - 1)
          ≤ (A.card * 2 ^ (t * a + 1 + 2)) * (B.card * 2 ^ (t * a + 1 + t * w + 2)) :=
            Nat.mul_le_mul huA (Nat.le_trans hv_ge hvB)
      _ = (A.card * B.card) * (2 ^ (t * a + 1 + 2) * 2 ^ (t * a + 1 + t * w + 2)) := by ring
      _ ≤ (4 * 2 ^ m) * (2 ^ (t * a + 1 + 2) * 2 ^ (t * a + 1 + t * w + 2)) :=
            Nat.mul_le_mul_right _ hAB_le
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  rw [h4, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at hprod
  have hexp : (m - 1) + (m - 1) ≤ (2 + m) + ((t * a + 1 + 2) + (t * a + 1 + t * w + 2)) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hprod
  have hlin : t * (2 * a + w) = t * a + (t * a + t * w) := by ring
  omega

/-- Static Bit-Vector / Exact Membership function `indexBool n`: Alice queries `i : Fin n`, Bob
holds bit-vector `y : Fin n → Bool`, and the output is `y i`. -/
def indexBool (n : Nat) (i : Fin n) (y : Fin n → Bool) : Bool :=
  y i

/-- `indexBool n` is `((n + 1) / 2, 2 ^ (n - 1))`-rich for every `0 < n`: in every complementary pair
`{y, ¬ y}`, at least one vector has weight `≥ (n + 1) / 2`. -/
theorem indexBool_isRich {n : Nat} (hn : 0 < n) :
    IsRich (indexBool n) ((n + 1) / 2) (2 ^ (n - 1)) := by
  unfold IsRich
  let Heavy := Finset.univ.filter fun y : Fin n → Bool =>
    (n + 1) / 2 ≤ (Finset.univ.filter fun i : Fin n => indexBool n i y = true).card
  let Light := Finset.univ.filter fun y : Fin n → Bool =>
    ¬ ((n + 1) / 2 ≤ (Finset.univ.filter fun i : Fin n => indexBool n i y = true).card)
  have htot : Heavy.card + Light.card = 2 ^ n := by
    have hdisj : Disjoint Heavy Light := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Heavy, Light, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : Heavy ∪ Light = Finset.univ := by
      ext y; simp only [Heavy, Light, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    rw [hun, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcompl : Light.card ≤ Heavy.card := by
    let neg (y : Fin n → Bool) : Fin n → Bool := fun i => !y i
    have hinj : Function.Injective neg := by
      intro y1 y2 h; funext i
      have hi : (!y1 i) = (!y2 i) := congrFun h i
      cases h1 : y1 i <;> cases h2 : y2 i <;> simp_all
    have hsub : Light.image neg ⊆ Heavy := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      simp only [Light, Heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hsum : (Finset.univ.filter fun i : Fin n => indexBool n i y = true).card +
          (Finset.univ.filter fun i : Fin n => indexBool n i (neg y) = true).card = n := by
        have hd : Disjoint (Finset.univ.filter fun i : Fin n => indexBool n i y = true)
            (Finset.univ.filter fun i : Fin n => indexBool n i (neg y) = true) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          dsimp only [indexBool, neg] at h1' h2'
          rw [h1'] at h2'; simp at h2'
        rw [← Finset.card_union_of_disjoint hd]
        have hu : (Finset.univ.filter fun i : Fin n => indexBool n i y = true) ∪
            (Finset.univ.filter fun i : Fin n => indexBool n i (neg y) = true) = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          dsimp only [indexBool, neg]
          cases y i <;> simp
        rw [hu, Finset.card_univ, Fintype.card_fin]
      omega
    rw [← Finset.card_image_of_injective Light hinj]
    exact Finset.card_le_card hsub
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hn1, Nat.pow_succ]
    ring
  change 2 ^ (n - 1) ≤ Heavy.card
  omega

/-- Every `1`-monochromatic rectangle `A × B` of `indexBool n` satisfies
`B.card * 2 ^ A.card ≤ 2 ^ n` (fixing all coordinates in `A` to `true` leaves `n - |A|` free bits). -/
theorem indexBool_mono_rect_bound (n : Nat) (A : Finset (Fin n)) (B : Finset (Fin n → Bool))
    (hmono : ∀ i ∈ A, ∀ y ∈ B, indexBool n i y = true) :
    B.card * 2 ^ A.card ≤ 2 ^ n := by
  let S : Finset (Fin n → Bool) := Finset.univ.filter fun y => ∀ i ∈ A, y i = true
  have hBsub : B ⊆ S := fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => hmono i hi y hy⟩
  -- Biject `S × (A → Bool)` with `Fin n → Bool` by overwriting coordinates in `A`!
  let combine : (Fin n → Bool) × (A → Bool) → (Fin n → Bool) :=
    fun yf i => if h : i ∈ A then yf.2 ⟨i, h⟩ else yf.1 i
  have hinj : Set.InjOn combine (↑(S ×ˢ (Finset.univ : Finset (A → Bool))) : Set _) := by
    rintro ⟨y1, f1⟩ h1 ⟨y2, f2⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, S, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ A
      · dsimp only; rw [h1.1 i hi, h2.1 i hi]
      · have := congrFun heq i; simp [combine, hi] at this; exact this
    · funext ⟨i, hi⟩
      have := congrFun heq i; simp [combine, hi] at this; exact this
  have hcard_le : (S ×ˢ (Finset.univ : Finset (A → Bool))).card ≤
      (Finset.univ : Finset (Fin n → Bool)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_product, Finset.card_univ, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe] at hcard_le
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hBsub)) hcard_le

/-- **Main Theorem 3C (Asymmetric Richness Cell-Probe Lower Bound for `Index_n`):**
Any deterministic `t`-probe cell-probe data structure with `s ≤ 2 ^ a` cells of `w` bits solving
`indexBool n` satisfies `n ≤ 2 * (t * (a + w) + 2) * 2 ^ (t * a + 1)` — showing the sharp
exponential asymmetry between address size `a` and word size `w`. -/
theorem mnsw_index_cell_probe_det_lb {n s w t a : Nat} (hn : 0 < n) (hs : s ≤ 2 ^ a)
    (D : CellProbeDS (Fin n) (Fin n → Bool) Bool s w t)
    (hD : D.ComputesFn (indexBool n)) :
    n ≤ 2 * (t * (a + w) + 2) * 2 ^ (t * a + 1) := by
  let P := cellProbe_to_asymTotalDet hs D
  have hP : P.ComputesFn (indexBool n) := fun x y => by
    rw [cellProbe_to_asymTotalDet_eval]; exact hD x y
  obtain ⟨A, B, hmono, huA, hvB⟩ := mnsw_richness_lemma_det (indexBool_isRich hn)
    (by omega : 0 < (n + 1) / 2) (Nat.two_pow_pos _) P hP
  have hrect := indexBool_mono_rect_bound n A B hmono
  have hpow_le : 2 ^ (n - 1) * 2 ^ A.card ≤ 2 ^ n * 2 ^ (t * a + 1 + t * w) := by
    calc
      2 ^ (n - 1) * 2 ^ A.card
          ≤ (B.card * 2 ^ (t * a + 1 + t * w)) * 2 ^ A.card := Nat.mul_le_mul_right _ hvB
      _ = (B.card * 2 ^ A.card) * 2 ^ (t * a + 1 + t * w) := by ring
      _ ≤ 2 ^ n * 2 ^ (t * a + 1 + t * w) := Nat.mul_le_mul_right _ hrect
  rw [← Nat.pow_add, ← Nat.pow_add] at hpow_le
  have hA_le : A.card ≤ t * (a + w) + 2 := by
    have hexp : (n - 1) + A.card ≤ n + (t * a + 1 + t * w) :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
    have hlin : t * (a + w) = t * a + t * w := by ring
    omega
  have h1 : (n + 1) / 2 ≤ (t * (a + w) + 2) * 2 ^ (t * a + 1) :=
    Nat.le_trans huA (Nat.mul_le_mul_right _ hA_le)
  have h2 : 2 * ((t * (a + w) + 2) * 2 ^ (t * a + 1)) =
      2 * (t * (a + w) + 2) * 2 ^ (t * a + 1) := by ring
  omega

end PNP.MNSW98CellProbePredecessorTheorem
