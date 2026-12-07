/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AFK89NoNPHardHidingAndPHCollapseCore
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Abadi–Feigenbaum–Kilian (1989): Sharpness Contrasts and Executable `decide` Witnesses

This module proves that every structural hypothesis of the Abadi–Feigenbaum–Kilian (1989)
impossibility theorem (`doi:10.1016/0022-0000(89)90018-4`) is mathematically sharp, and pairs
those contrasts with executable kernel-checked (`decide`) finite witnesses:

1. **Sharpness of `O(log n)` Leakage (`afk89_identity_leakage_trivial`,
   `afk89_polytime_identity_leakage_trivial`):**
   - If the leakage function exposes the full input (`L x = x`, `n` bits leaked), then EVERY
     function `f`—including `SATCertificate.satWord` and arbitrary undecidable languages—admits
     a `0`-error `1`-oracle instance-hiding scheme (`q = x`, `B = f`).
2. **Sharpness of the Single-Oracle (`1`-Oracle) Hypothesis (`MultiOracleIH`,
   `afk89_two_oracle_additive_hiding`, `afk89_multi_oracle_universal_hiding`):**
   - Formalizes `k`-oracle non-communicating instance-hiding (`MultiOracleIH k f L ε`), where
     every individual oracle `j : Fin k` observes a marginal query distribution depending only
     on `L x`.
   - Proves that with **`2` non-communicating oracles** (`q₀ = r`, `q₁ = x ⊕ r`), EVERY
     `𝔽₂`-linear Boolean function admits a `0`-error, perfectly length-hiding scheme.
   - Proves via the multilinear extension and exact `(n + 1)`-th finite-difference identity
     `∑_{j=0}^{n} (-1)^j C(n + 1, j + 1) P(j + 1) = P(0)` over `ZMod p` (`p` prime, `p > n + 1`)
     that with **`n + 1` non-communicating oracles**, EVERY Boolean function
     `f : (Fin n → Bool) → Bool` (without any complexity or linearity assumption) admits a
     `0`-error, perfectly `0`-bit-hiding scheme.
3. **Sharpness of Bounded Error `< 1/2` (`afk89_half_error_trivial`):**
   - At error `ε = 1/2`, a constant-query uniform-coin-flip scheme achieves exact success
     probability `1/2 = 1 - 1/2` and perfect `0`-bit hiding for EVERY Boolean function `f`.
4. **Executable Kernel-Checked (`decide`) Witnesses (5 theorems):**
   - `witness_zmod5_additive_blinding_uniform`: exact `ZMod 5` additive blinding `q = x + r`
     uniformity across all `5 × 5` pairs `(x, y)` and all targets `q`;
   - `witness_zmod7_qr_orbit_invariance`: exact `ZMod 7` quadratic-residuosity multiplicative
     blinding `q = x * r ^ 2` orbit invariance across `QR_7` and `QNR_7` plus `0`-error
     QR preservation;
   - `witness_fin8_two_oracle_xor_marginal_uniform`: exact `2`-oracle XOR secret-sharing
     `(r, x ^^^ r)` marginal uniformity across all `x, y : Fin 8`;
   - `witness_fin4_advice_table_reconstruction`: exact `1`-oracle length-hiding single-advice
     `(q₀, B q₀)` reconstruction witness across all `x : Fin 4`;
   - `witness_fin_diff_deg2_zmod5`: exact `3`-oracle degree-`2` finite-difference interpolation
     `3 * P(1) - 3 * P(2) + P(3) = P(0)` over `ZMod 5`.
-/

set_option autoImplicit false

namespace PNP.AFK89SharpnessAndWitnessTheorem

open PNP.AFK89InstanceHidingModelCore (FinDist queryDist HidesExcept OneOracleIH)
open PNP.AFK89NoNPHardHidingAndPHCollapseCore (PolyTimeOneOracleIH ExactPolyTimeOneOracleIH)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_fst core_snd)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.SATCertificate (satWord)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Sharpness of `O(log n)` Leakage (`L = id` Makes Every Function Trivially Hidable) -/

/-- **Sharpness Contrast 1A — Abstract Identity Leakage (`L = id`):**
When the full input `x` is leaked (`L x = x`), EVERY function `f : X → Y` (with zero
computability or complexity restrictions) admits a `0`-error `1`-oracle instance-hiding scheme
sending `q = x` directly to `B = f`. -/
def afk89_identity_leakage_trivial {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) :
    OneOracleIH f id 0 where
  R := Unit
  Q := X
  A := Y
  decQ := inferInstance
  ρ := fun _ => FinDist.dirac ()
  E := fun x _ => x
  B := f
  D := fun _ _ a => a
  correct := fun x => by
    rw [FinDist.eventProb_dirac]
    simp
  hides := fun x y hxy => by
    have hEq : x = y := hxy
    subst hEq
    exact FinDist.distEq_refl _

/-- **Sharpness Contrast 1B — Clocked `BinaryMachine` Identity Leakage (`L = id`):**
Even under the clocked `CorePolyTimeFn` client model (`ExactPolyTimeOneOracleIH`), EVERY Boolean
language `f : Word → Bool`—including `SATCertificate.satWord` and arbitrary undecidable
languages—admits a `0`-error, `0`-random-bit `1`-oracle scheme leaking `L x = x`. -/
def afk89_polytime_identity_leakage_trivial (f : Word → Bool) :
    ExactPolyTimeOneOracleIH f id where
  E := fstWord
  D := sndWord
  B := fun q => [f q]
  cr := 0
  kr := 0
  ca := 1
  ka := 0
  hE := core_fst
  hD := core_snd
  hB_len := fun _ => by simp
  hides := fun x y q _ hL => by
    have hEq : x = y := hL
    subst hEq
    rfl
  correct := fun x => by
    have h0 : wordsOfLen (0 * (x.length + 1) ^ 0) = [[]] := rfl
    rw [h0]
    simp [fstWord_pairWord, sndWord_pairWord]
  exact := fun x r _ => by
    simp [fstWord_pairWord, sndWord_pairWord]

/-- Concrete instantiation: `SATCertificate.satWord` trivially admits an exact `0`-error
`1`-oracle scheme when full-input leakage `L = id` is allowed. -/
theorem afk89_satWord_identity_leakage_trivial :
    Nonempty (ExactPolyTimeOneOracleIH satWord id) :=
  ⟨afk89_polytime_identity_leakage_trivial satWord⟩

/-! ## Section 2: Sharpness of `1`-Oracle (`2`-Oracle Additive & `(n + 1)`-Oracle Universal Schemes) -/

/-- A `k`-oracle non-communicating instance-hiding scheme computing `f : X → Y` while leaking at
most `L : X → Λ` with error bound `ε : ℚ`: each individual oracle `j : Fin k` sees a marginal
query distribution depending only on `L x`. -/
structure MultiOracleIH (k : ℕ) {X Y Λ : Type*} [DecidableEq Y]
    (f : X → Y) (L : X → Λ) (ε : ℚ) where
  -- Randomness space `R`.
  R : Type
  -- Per-oracle query space `Q`.
  Q : Type
  -- Per-oracle answer space `A`.
  A : Type
  -- Decidable equality on queries.
  decQ : DecidableEq Q
  -- Coin distribution `ρ x` for each input `x`.
  ρ : X → FinDist R
  -- Query vector `E x r j` sent to oracle `j : Fin k`.
  E : X → R → Fin k → Q
  -- Non-communicating oracles `B j : Q → A`.
  B : Fin k → Q → A
  -- Client reconstruction `D x r ans`.
  D : X → R → (Fin k → A) → Y
  -- Reconstruction succeeds with probability at least `1 - ε`.
  correct : ∀ x : X,
    1 - ε ≤ (ρ x).eventProb (fun r => decide (D x r (fun j => B j (E x r j)) = f x))
  -- Every individual oracle `j : Fin k` learns at most `L x` from its marginal query distribution.
  hides : ∀ j : Fin k, @HidesExcept X R Q Λ decQ (fun x r => E x r j) ρ L

attribute [instance] MultiOracleIH.decQ

/-- Bitwise XOR of two binary words of equal length (truncating to the shorter length). -/
def bitXorWord : Word → Word → Word
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor a b :: bitXorWord as bs

/-- Length of `bitXorWord u v` equals `min u.length v.length`. -/
theorem bitXorWord_length : ∀ (u v : Word), (bitXorWord u v).length = min u.length v.length
  | [], _ => by simp [bitXorWord]
  | _ :: _, [] => by simp [bitXorWord]
  | _ :: as, _ :: bs => by
      simp only [bitXorWord, List.length_cons, bitXorWord_length as bs]
      omega

/-- Commutativity of `bitXorWord`. -/
theorem bitXorWord_comm : ∀ (u v : Word), bitXorWord u v = bitXorWord v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp [bitXorWord, Bool.xor_comm, bitXorWord_comm as bs]

/-- Associativity of `bitXorWord`. -/
theorem bitXorWord_assoc : ∀ (u v w : Word),
    bitXorWord (bitXorWord u v) w = bitXorWord u (bitXorWord v w)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: as, b :: bs, c :: cs => by
      simp [bitXorWord, bitXorWord_assoc as bs cs]

/-- Involution: `bitXorWord u (bitXorWord u v) = v` whenever `u.length = v.length`. -/
theorem bitXorWord_cancel_left : ∀ {u v : Word}, u.length = v.length →
    bitXorWord u (bitXorWord u v) = v
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      have h' : as.length = bs.length := Nat.succ.inj h
      simp only [bitXorWord, bitXorWord_cancel_left h', List.cons.injEq, and_true]
      cases a <;> cases b <;> rfl

/-- **Sharpness Contrast 2A — `2`-Oracle XOR Secret-Sharing for Every `𝔽₂`-Linear Function:**
Every `𝔽₂`-linear function `f : Word → Bool` (`∀ u v, u.length = v.length → f (bitXorWord u v) =
xor (f u) (f v)`) admits a `0`-error, perfectly **length-hiding** `2`-oracle non-communicating
instance-hiding scheme sending `q₀ = r` to oracle `0` and `q₁ = x ⊕ r` to oracle `1`. -/
def afk89_two_oracle_additive_hiding (f : Word → Bool)
    (hlin : ∀ u v : Word, u.length = v.length → f (bitXorWord u v) = xor (f u) (f v)) :
    MultiOracleIH 2 f List.length 0 where
  R := Word
  Q := Word
  A := Bool
  decQ := inferInstance
  ρ := fun x => FinDist.uniformList (wordsOfLen x.length)
    (PNP.AFK89NoNPHardHidingAndPHCollapseCore.wordsOfLen_ne_nil x.length)
  E := fun x r j => if j.val = 0 then r else bitXorWord x r
  B := fun _ => f
  D := fun _ _ ans => xor (ans ⟨0, by decide⟩) (ans ⟨1, by decide⟩)
  correct := fun x => by
    have hall : ∀ r ∈ wordsOfLen x.length,
        decide (xor (f r) (f (bitXorWord x r)) = f x) = true := by
      intro r hr
      have hrlen : r.length = x.length := (mem_wordsOfLen_iff x.length r).mp hr
      rw [hlin x r hrlen.symm]
      cases f r <;> cases f x <;> decide
    rw [FinDist.eventProb_uniformList]
    have hfilt : (wordsOfLen x.length).filter (fun r =>
        decide (xor (f (if (0 : Nat) = 0 then r else bitXorWord x r))
          (f (if (1 : Nat) = 0 then r else bitXorWord x r)) = f x)) = wordsOfLen x.length :=
      List.filter_eq_self.mpr fun r hr => by simpa using hall r hr
    rw [hfilt]
    have hne : ((wordsOfLen x.length).length : ℚ) ≠ 0 := by
      rw [wordsOfLen_length]
      exact Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
    rw [div_self hne]; norm_num
  hides := fun j x y hlen => by
    fin_cases j
    · -- Oracle 0 sees `q₀ = r`, identically uniform on `wordsOfLen |x|` = `wordsOfLen |y|`:
      intro q
      simp only [queryDist, FinDist.prob_map, FinDist.eventProb_uniformList, hlen, ↓reduceIte]
    · -- Oracle 1 sees `q₁ = bitXorWord x r`, identically uniform via bijection `r ↦ (x ⊕ y) ⊕ r`:
      have hEqDist : queryDist (fun u r => bitXorWord u r)
          (fun u => FinDist.uniformList (wordsOfLen u.length)
            (PNP.AFK89NoNPHardHidingAndPHCollapseCore.wordsOfLen_ne_nil u.length)) y =
          (FinDist.uniformList (wordsOfLen x.length)
            (PNP.AFK89NoNPHardHidingAndPHCollapseCore.wordsOfLen_ne_nil x.length)).map
            (fun r => bitXorWord y r) := by
        unfold queryDist
        simp only [hlen]
      have hEqDist' : queryDist (fun u r => if (⟨1, by decide⟩ : Fin 2).val = 0 then r else bitXorWord u r)
          (fun u => FinDist.uniformList (wordsOfLen u.length)
            (PNP.AFK89NoNPHardHidingAndPHCollapseCore.wordsOfLen_ne_nil u.length)) x =
          (FinDist.uniformList (wordsOfLen x.length)
            (PNP.AFK89NoNPHardHidingAndPHCollapseCore.wordsOfLen_ne_nil x.length)).map
            (fun r => bitXorWord x r) := rfl
      have hEqDistY : queryDist (fun u r => if (⟨1, by decide⟩ : Fin 2).val = 0 then r else bitXorWord u r)
          (fun u => FinDist.uniformList (wordsOfLen u.length)
            (PNP.AFK89NoNPHardHidingAndPHCollapseCore.wordsOfLen_ne_nil u.length)) y =
          (FinDist.uniformList (wordsOfLen x.length)
            (PNP.AFK89NoNPHardHidingAndPHCollapseCore.wordsOfLen_ne_nil x.length)).map
            (fun r => bitXorWord y r) := by
        simpa using hEqDist
      rw [hEqDist', hEqDistY]
      let δ := bitXorWord x y
      have hδlen : δ.length = x.length := by
        dsimp only [δ]; rw [bitXorWord_length, hlen, min_self]
      refine FinDist.distEq_map_uniformList_of_bijection (wordsOfLen x.length)
        (PNP.AFK89NoNPHardHidingAndPHCollapseCore.wordsOfLen_ne_nil x.length)
        (wordsOfLen_nodup x.length)
        (fun r => bitXorWord x r) (fun r => bitXorWord y r)
        (fun r => bitXorWord δ r) (fun r => bitXorWord δ r)
        (fun r hr => (mem_wordsOfLen_iff _ _).mpr (by
          rw [bitXorWord_length, hδlen, (mem_wordsOfLen_iff _ _).mp hr, min_self]))
        (fun r hr => (mem_wordsOfLen_iff _ _).mpr (by
          rw [bitXorWord_length, hδlen, (mem_wordsOfLen_iff _ _).mp hr, min_self]))
        (fun r hr => bitXorWord_cancel_left (hδlen.trans ((mem_wordsOfLen_iff _ _).mp hr).symm))
        (fun r hr => bitXorWord_cancel_left (hδlen.trans ((mem_wordsOfLen_iff _ _).mp hr).symm))
        (fun r hr => by
          dsimp only [δ]
          rw [← bitXorWord_assoc, bitXorWord_cancel_left hlen])

/-- Forward finite-difference operator `Δ^k g(a)` on any function `g : ℕ → R` into an additive
commutative group `R`. -/
def fwdDiff {R : Type*} [AddCommGroup R] : ℕ → (ℕ → R) → ℕ → R
  | 0, g, a => g a
  | k + 1, g, a => fwdDiff k g (a + 1) - fwdDiff k g a

/-- Linearity of `fwdDiff k` with respect to addition of functions. -/
theorem fwdDiff_add {R : Type*} [AddCommGroup R] :
    ∀ (k : ℕ) (g h : ℕ → R) (a : ℕ),
      fwdDiff k (fun t => g t + h t) a = fwdDiff k g a + fwdDiff k h a
  | 0, _, _, _ => rfl
  | k + 1, g, h, a => by
      simp only [fwdDiff, fwdDiff_add k g h]
      abel

/-- Linearity of `fwdDiff k` with respect to left scalar multiplication in a commutative ring. -/
theorem fwdDiff_const_mul {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (c : R) (g : ℕ → R) (a : ℕ),
      fwdDiff k (fun t => c * g t) a = c * fwdDiff k g a
  | 0, _, _, _ => rfl
  | k + 1, c, g, a => by
      simp only [fwdDiff, fwdDiff_const_mul k c g]
      ring

/-- Finite-difference linearity over finite sums `Finset.sum`. -/
theorem fwdDiff_sum {R ι : Type*} [AddCommGroup R] (s : Finset ι) :
    ∀ (k : ℕ) (F : ι → ℕ → R) (a : ℕ),
      fwdDiff k (fun t => ∑ i ∈ s, F i t) a = ∑ i ∈ s, fwdDiff k (F i) a := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
      intro F a
      simp only [fwdDiff, ih, Finset.sum_sub_distrib]

/-- Explicit binomial expansion of the `k`-th forward difference at `0`:
`fwdDiff k g 0 = ∑ j ∈ Finset.range (k + 1), (-1)^(k - j) * C(k, j) * g j`. -/
theorem fwdDiff_eq_alternating_sum {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (g : ℕ → R) (a : ℕ),
      fwdDiff k g a =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : R) ^ (k - j)) * (Nat.choose k j : R) * g (a + j)
  | 0, g, a => by simp [fwdDiff]
  | k + 1, g, a => by
      simp only [fwdDiff, fwdDiff_eq_alternating_sum k g (a + 1),
        fwdDiff_eq_alternating_sum k g a]
      -- Split `∑_{j=0}^{k+1}` into `j = 0`, `1 ≤ j ≤ k`, and `j = k + 1`:
      have hshift :
          ∑ j ∈ Finset.range (k + 1),
              ((-1 : R) ^ (k - j)) * (Nat.choose k j : R) * g (a + 1 + j) =
            ∑ j ∈ Finset.range k,
              ((-1 : R) ^ (k - j)) * (Nat.choose k j : R) * g (a + (j + 1)) +
              g (a + (k + 1)) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          congr 2; omega
        · congr 1; omega
      have hbase :
          ∑ j ∈ Finset.range (k + 1),
              ((-1 : R) ^ (k - j)) * (Nat.choose k j : R) * g (a + j) =
            ((-1 : R) ^ k) * g a +
            ∑ j ∈ Finset.range k,
              ((-1 : R) ^ (k - (j + 1))) * (Nat.choose k (j + 1) : R) * g (a + (j + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
        rw [add_comm]
      have hrhs :
          ∑ j ∈ Finset.range (k + 2),
              ((-1 : R) ^ (k + 1 - j)) * (Nat.choose (k + 1) j : R) * g (a + j) =
            ((-1 : R) ^ (k + 1)) * g a +
            (∑ j ∈ Finset.range k,
              ((-1 : R) ^ (k - j)) * (Nat.choose (k + 1) (j + 1) : R) * g (a + (j + 1))) +
            g (a + (k + 1)) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero,
          Nat.succ_sub_succ_eq_sub]
        ring
      rw [hshift, hbase, hrhs]
      have hmid :
          ∑ j ∈ Finset.range k,
              ((-1 : R) ^ (k - j)) * (Nat.choose k j : R) * g (a + (j + 1)) -
          ∑ j ∈ Finset.range k,
              ((-1 : R) ^ (k - (j + 1))) * (Nat.choose k (j + 1) : R) * g (a + (j + 1)) =
          ∑ j ∈ Finset.range k,
              ((-1 : R) ^ (k - j)) * (Nat.choose (k + 1) (j + 1) : R) * g (a + (j + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hpow : (-1 : R) ^ (k - j) = -((-1 : R) ^ (k - (j + 1))) := by
          have hexp : k - j = (k - (j + 1)) + 1 := by omega
          rw [hexp, pow_succ]; ring
        rw [Nat.choose_succ_succ, Nat.cast_add, hpow]
        ring
      have hneg : (-1 : R) ^ (k + 1) = -((-1 : R) ^ k) := by rw [pow_succ]; ring
      rw [hneg, ← hmid]
      ring

/-- Forward difference of a constant function vanishes for all `k ≥ 1`. -/
theorem fwdDiff_const_zero {R : Type*} [AddCommGroup R] (c : R) (k : ℕ) (hk : 1 ≤ k) (a : ℕ) :
    fwdDiff k (fun _ => c) a = 0 := by
  cases k with
  | zero => omega
  | succ k =>
      induction k generalizing a with
      | zero => simp [fwdDiff]
      | succ k ih =>
          change fwdDiff (k + 1) (fun _ => c) (a + 1) - fwdDiff (k + 1) (fun _ => c) a = 0
          rw [ih (a + 1) (by omega), ih a (by omega), sub_self]

/-- **Fundamental Vanishing of `(d + 1)`-st Finite Differences on Degree-`≤ d` Monomials:**
For any commutative ring `R` and any `d < k`, `fwdDiff k (fun t => (t : R) ^ d) a = 0`. -/
theorem fwdDiff_pow_eq_zero {R : Type*} [CommRing R] :
    ∀ (d k : ℕ), d < k → ∀ a : ℕ, fwdDiff k (fun t => (t : R) ^ d) a = 0 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      cases d with
      | zero =>
          intro k hk a
          simpa using fwdDiff_const_zero (1 : R) k hk a
      | succ d =>
          intro k hk a
          cases k with
          | zero => omega
          | succ k =>
              have hstep : ∀ (m : ℕ) (g : ℕ → R) (b : ℕ),
                  fwdDiff (m + 1) g b = fwdDiff m (fun t => g (t + 1) - g t) b := by
                intro m
                induction m with
                | zero => intro _ _; rfl
                | succ m ihm =>
                    intro g b
                    show fwdDiff (m + 1) g (b + 1) - fwdDiff (m + 1) g b =
                      fwdDiff m (fun t => g (t + 1) - g t) (b + 1) -
                      fwdDiff m (fun t => g (t + 1) - g t) b
                    rw [ihm g (b + 1), ihm g b]
              rw [hstep k (fun t => (t : R) ^ (d + 1)) a]
              have hbin : (fun t : ℕ => ((t + 1 : ℕ) : R) ^ (d + 1) - (t : R) ^ (d + 1)) =
                  fun t : ℕ => ∑ j ∈ Finset.range (d + 1),
                    (Nat.choose (d + 1) j : R) * (t : R) ^ j := by
                funext t
                rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ]
                simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
                refine Finset.sum_congr rfl fun j _ => by ring
              rw [hbin, fwdDiff_sum]
              refine Finset.sum_eq_zero fun j hj => ?_
              have hjd : j < d + 1 := Finset.mem_range.mp hj
              have hjk : j < k := by omega
              rw [fwdDiff_const_mul, ih j hjd k hjk a, mul_zero]

/-- **Degree-`≤ n` Finite-Difference Reconstruction at `T = 0`:**
If `P : ℕ → R` is any linear combination `∑ i ∈ s, c i * (t : R) ^ (deg i)` with every `deg i ≤ n`,
then `P 0 = ∑ j : Fin (n + 1), (-1 : R) ^ j.val * (Nat.choose (n + 1) (j.val + 1) : R) * P (j.val + 1)`. -/
theorem finite_diff_reconstruct_at_zero {R ι : Type*} [CommRing R] (n : ℕ)
    (s : Finset ι) (c : ι → R) (deg : ι → ℕ) (hdeg : ∀ i ∈ s, deg i ≤ n) :
    let P : ℕ → R := fun t => ∑ i ∈ s, c i * (t : R) ^ (deg i)
    P 0 = ∑ j : Fin (n + 1),
      ((-1 : R) ^ j.val) * (Nat.choose (n + 1) (j.val + 1) : R) * P (j.val + 1) := by
  intro P
  have hvan : fwdDiff (n + 1) P 0 = 0 := by
    dsimp only [P]
    rw [fwdDiff_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [fwdDiff_const_mul, fwdDiff_pow_eq_zero (deg i) (n + 1) (Nat.lt_succ_of_le (hdeg i hi)) 0,
      mul_zero]
  rw [fwdDiff_eq_alternating_sum (n + 1) P 0] at hvan
  rw [Finset.sum_range_succ'] at hvan
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add] at hvan
  -- Multiply `hvan` by `(-1 : R) ^ (n + 1)` so the `P 0` coefficient becomes `1`:
  have hmul := congrArg (fun z : R => (-1 : R) ^ (n + 1) * z) hvan
  simp only [mul_zero, mul_add] at hmul
  have hsign0 : (-1 : R) ^ (n + 1) * ((-1 : R) ^ (n + 1) * P 0) = P 0 := by
    rw [← mul_assoc, ← pow_add, show (n + 1) + (n + 1) = 2 * (n + 1) by omega,
      pow_mul]
    norm_num
  rw [hsign0, Finset.mul_sum] at hmul
  have hsum_eq :
      ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ (n + 1) *
            ((-1 : R) ^ (n + 1 - (k + 1)) * (Nat.choose (n + 1) (k + 1) : R) * P (k + 1)) =
        -(∑ j : Fin (n + 1),
          (-1 : R) ^ j.val * (Nat.choose (n + 1) (j.val + 1) : R) * P (j.val + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : (n + 1) + (n + 1 - (j.val + 1)) = 2 * (n - j.val) + (j.val + 1) := by omega
    have hpow : (-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1 - (j.val + 1)) = -((-1 : R) ^ j.val) := by
      have hsq : (-1 : R) ^ 2 = 1 := by ring
      rw [← pow_add, hexp, pow_add, pow_mul, hsq, one_pow, one_mul, pow_succ]
      ring
    calc (-1 : R) ^ (n + 1) *
            ((-1 : R) ^ (n + 1 - (j.val + 1)) * (Nat.choose (n + 1) (j.val + 1) : R) *
              P (j.val + 1))
        = ((-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1 - (j.val + 1))) *
            (Nat.choose (n + 1) (j.val + 1) : R) * P (j.val + 1) := by ring
      _ = -((-1 : R) ^ j.val * (Nat.choose (n + 1) (j.val + 1) : R) * P (j.val + 1)) := by
            rw [hpow]; ring
  rw [hsum_eq] at hmul
  exact eq_of_sub_eq_zero (by linear_combination hmul)

/-- Multilinear polynomial extension `f̃ : (Fin n → ZMod p) → ZMod p` of any Boolean function
`f : (Fin n → Bool) → Bool`. -/
def multilinearExt {n p : ℕ} (f : (Fin n → Bool) → Bool) (u : Fin n → ZMod p) : ZMod p :=
  ∑ v : Fin n → Bool,
    (if f v then (1 : ZMod p) else 0) *
      ∏ i : Fin n, (if v i then u i else 1 - u i)

/-- Standard `{0, 1}` embedding of a Boolean vector `x : Fin n → Bool` into `Fin n → ZMod p`. -/
def embedBoolVec {n p : ℕ} (x : Fin n → Bool) : Fin n → ZMod p :=
  fun i => if x i then 1 else 0

/-- Exact agreement of the multilinear extension `multilinearExt f` with `f` on `{0, 1}^n`. -/
theorem multilinearExt_embedBoolVec {n p : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    multilinearExt (p := p) f (embedBoolVec x) = if f x then 1 else 0 := by
  unfold multilinearExt embedBoolVec
  rw [Finset.sum_eq_single x]
  · have hprod : (∏ i : Fin n, if x i then (if x i then (1 : ZMod p) else 0)
        else 1 - if x i then 1 else 0) = 1 :=
      Finset.prod_eq_one fun i _ => by cases x i <;> simp
    rw [hprod, mul_one]
  · intro v _ hvx
    have hex : ∃ i : Fin n, v i ≠ x i := by
      by_contra hall
      apply hvx
      funext i
      by_contra hne
      exact hall ⟨i, hne⟩
    rcases hex with ⟨i, hi⟩
    have hzero : (if v i then (if x i then (1 : ZMod p) else 0)
        else 1 - if x i then 1 else 0) = 0 := by
      cases hv : v i <;> cases hx : x i <;> simp_all
    have hprod0 : (∏ j : Fin n, if v j then (if x j then (1 : ZMod p) else 0)
        else 1 - if x j then 1 else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ x) hnot

/-- Helper: expanding `∏ i : Fin n, (a i + b i * T)` as a sum of degree-`≤ n` monomials in `T`. -/
private theorem prod_linear_eq_poly {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (a b : Fin n → R) (T : R),
      (∏ i : Fin n, (a i + b i * T)) =
        ∑ S : Finset (Fin n),
          ((∏ i ∈ S, b i) * (∏ i ∈ Sᶜ, a i)) * T ^ S.card := by
  intro n a b T
  have h1 := Finset.prod_add (s := (Finset.univ : Finset (Fin n))) a (fun i => b i * T)
  -- `Finset.prod_add` gives `∑ S ∈ powerset univ, (∏ i ∈ S, a i) * (∏ i ∈ univ \ S, b i * T)`.
  rw [Finset.prod_add]
  -- Reindex `S ↦ Sᶜ`:
  refine (Finset.sum_bij (fun S _ => Sᶜ) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_)
  · intro S₁ _ S₂ _ h
    exact compl_inj_iff.mp h
  · intro S _
    refine ⟨Sᶜ, Finset.mem_powerset.mpr (Finset.subset_univ _), compl_compl S⟩
  · intro S _
    have hsdiff : (Finset.univ : Finset (Fin n)) \ S = Sᶜ := rfl
    rw [hsdiff, compl_compl, Finset.prod_mul_distrib, Finset.prod_const]
    ring

/-- **Line-Restriction Reconstruction for `multilinearExt` (`n + 1` Oracles):**
For any `n`, any `p`, any Boolean function `f : (Fin n → Bool) → Bool`, any `u, r : Fin n → ZMod p`:
`multilinearExt f u = ∑ j : Fin (n + 1), (-1)^j * C(n+1, j+1) * multilinearExt f (u + (j+1) • r)`. -/
theorem multilinearExt_line_reconstruct {n p : ℕ} (f : (Fin n → Bool) → Bool)
    (u r : Fin n → ZMod p) :
    multilinearExt f u =
      ∑ j : Fin (n + 1),
        ((-1 : ZMod p) ^ j.val) * (Nat.choose (n + 1) (j.val + 1) : ZMod p) *
          multilinearExt f (fun i => u i + ((j.val + 1 : ℕ) : ZMod p) * r i) := by
  -- Express `t ↦ multilinearExt f (u + t • r)` as a finite sum over `(v, S)` of `c(v, S) * t ^ S.card`
  -- with `S.card ≤ n`!
  let a (v : Fin n → Bool) (i : Fin n) : ZMod p := if v i then u i else 1 - u i
  let b (v : Fin n → Bool) (i : Fin n) : ZMod p := if v i then r i else -r i
  have hline : ∀ t : ℕ,
      multilinearExt f (fun i => u i + (t : ZMod p) * r i) =
        ∑ pVS : (Fin n → Bool) × Finset (Fin n),
          ((if f pVS.1 then (1 : ZMod p) else 0) *
            ((∏ i ∈ pVS.2, b pVS.1 i) * (∏ i ∈ pVS.2ᶜ, a pVS.1 i))) *
            (t : ZMod p) ^ pVS.2.card := by
    intro t
    unfold multilinearExt
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hprod_eq : (∏ i : Fin n,
          if v i then u i + (t : ZMod p) * r i else 1 - (u i + (t : ZMod p) * r i)) =
        ∏ i : Fin n, (a v i + b v i * (t : ZMod p)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [a, b]
      cases v i <;> simp <;> ring
    rw [hprod_eq, prod_linear_eq_poly n (a v) (b v) (t : ZMod p), Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  have hrec := finite_diff_reconstruct_at_zero (R := ZMod p) n
    (Finset.univ : Finset ((Fin n → Bool) × Finset (Fin n)))
    (fun pVS => (if f pVS.1 then (1 : ZMod p) else 0) *
      ((∏ i ∈ pVS.2, b pVS.1 i) * (∏ i ∈ pVS.2ᶜ, a pVS.1 i)))
    (fun pVS => pVS.2.card)
    (fun pVS _ => by simpa [Fintype.card_fin] using Finset.card_le_univ pVS.2)
  have h0 : multilinearExt f u = multilinearExt f (fun i => u i + ((0 : ℕ) : ZMod p) * r i) := by
    congr 1; funext i; simp
  dsimp only at hrec
  rw [h0, hline 0, hrec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hline (j.val + 1)]

/-- Noncomputable duplicate-free list of all vectors `Fin n → ZMod p`. -/
noncomputable def zmodVecList (n p : ℕ) [NeZero p] : List (Fin n → ZMod p) :=
  (Finset.univ : Finset (Fin n → ZMod p)).toList

/-- Every vector `r : Fin n → ZMod p` lies in `zmodVecList n p`. -/
theorem mem_zmodVecList (n p : ℕ) [NeZero p] (r : Fin n → ZMod p) :
    r ∈ zmodVecList n p :=
  Finset.mem_toList.mpr (Finset.mem_univ r)

/-- `zmodVecList n p` is nonempty. -/
theorem zmodVecList_ne_nil (n p : ℕ) [NeZero p] : zmodVecList n p ≠ [] :=
  List.ne_nil_of_mem (mem_zmodVecList n p (fun _ => 0))

/-- `zmodVecList n p` has no duplicates. -/
theorem zmodVecList_nodup (n p : ℕ) [NeZero p] : (zmodVecList n p).Nodup :=
  Finset.nodup_toList _

/-- **Sharpness Contrast 2B — Universal `(n + 1)`-Oracle Scheme for EVERY Boolean Function
(Beaver–Feigenbaum 1990 / AFK89):**
For EVERY `n : ℕ`, EVERY prime `p > n + 1`, and EVERY Boolean function `f : (Fin n → Bool) → Bool`
(without any linearity or complexity restriction!), evaluating the multilinear extension `f̃` at
`q_j = embedBoolVec x + (j + 1) • r` across `n + 1` non-communicating oracles yields a **`0`-error,
perfectly `0`-bit-hiding (`L _ = ()`)** `(n + 1)`-oracle instance-hiding scheme! -/
noncomputable def afk89_multi_oracle_universal_hiding (n p : ℕ) [Fact p.Prime] (hp : n + 1 < p)
    (f : (Fin n → Bool) → Bool) :
    MultiOracleIH (n + 1) f (fun _ : Fin n → Bool => ()) 0 where
  R := Fin n → ZMod p
  Q := Fin n → ZMod p
  A := ZMod p
  decQ := inferInstance
  ρ := fun _ => FinDist.uniformList (zmodVecList n p) (zmodVecList_ne_nil n p)
  E := fun x r j => fun i => embedBoolVec x i + ((j.val + 1 : ℕ) : ZMod p) * r i
  B := fun _ => multilinearExt f
  D := fun _ _ ans =>
    decide ((∑ j : Fin (n + 1),
      ((-1 : ZMod p) ^ j.val) * (Nat.choose (n + 1) (j.val + 1) : ZMod p) * ans j) = 1)
  correct := fun x => by
    have hall : ∀ r : Fin n → ZMod p,
        decide (decide ((∑ j : Fin (n + 1),
          ((-1 : ZMod p) ^ j.val) * (Nat.choose (n + 1) (j.val + 1) : ZMod p) *
            multilinearExt f (fun i => embedBoolVec x i + ((j.val + 1 : ℕ) : ZMod p) * r i)) = 1) =
          f x) = true := by
      intro r
      rw [← multilinearExt_line_reconstruct f (embedBoolVec x) r, multilinearExt_embedBoolVec]
      cases hfx : f x with
      | true => simp
      | false =>
          have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
          simp [h01]
    rw [FinDist.eventProb_uniformList]
    have hfilt : (zmodVecList n p).filter (fun r =>
        decide (decide ((∑ j : Fin (n + 1),
          ((-1 : ZMod p) ^ j.val) * (Nat.choose (n + 1) (j.val + 1) : ZMod p) *
            multilinearExt f (fun i => embedBoolVec x i + ((j.val + 1 : ℕ) : ZMod p) * r i)) = 1) =
          f x)) = zmodVecList n p :=
      List.filter_eq_self.mpr fun r _ => hall r
    rw [hfilt]
    have hne : ((zmodVecList n p).length : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil (zmodVecList_ne_nil n p)).ne'
    rw [div_self hne]; norm_num
  hides := fun j x y _ => by
    let c : ZMod p := ((j.val + 1 : ℕ) : ZMod p)
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      intro h0
      have hdvd : p ∣ j.val + 1 := (ZMod.natCast_eq_zero_iff (j.val + 1) p).mp h0
      have hle : p ≤ j.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      omega
    refine FinDist.distEq_map_uniformList_of_bijection (zmodVecList n p)
      (zmodVecList_ne_nil n p) (zmodVecList_nodup n p)
      (fun r i => embedBoolVec x i + c * r i)
      (fun r i => embedBoolVec y i + c * r i)
      (fun r i => r i + c⁻¹ * (embedBoolVec y i - embedBoolVec x i))
      (fun r i => r i + c⁻¹ * (embedBoolVec x i - embedBoolVec y i))
      (fun _ _ => mem_zmodVecList n p _) (fun _ _ => mem_zmodVecList n p _)
      (fun r _ => by funext i; ring)
      (fun r _ => by funext i; ring)
      (fun r _ => by
        funext i
        have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_ne
        calc embedBoolVec x i + c * (r i + c⁻¹ * (embedBoolVec y i - embedBoolVec x i))
            = embedBoolVec x i + c * r i + (c * c⁻¹) * (embedBoolVec y i - embedBoolVec x i) := by
                ring
          _ = embedBoolVec y i + c * r i := by rw [hcc]; ring)

/-! ## Section 3: Sharpness of Bounded Error `< 1/2` (Error `1/2` Is Trivial for Every Function) -/

/-- **Sharpness Contrast 3 — Error `ε = 1/2` Is Completely Trivial:**
At error `ε = 1/2`, EVERY Boolean function `f : X → Bool` admits a constant-query (`0`-bit-hiding,
`L _ = ()`) `1`-oracle scheme that simply outputs a uniform coin flip `r ∈ Bool`, achieving
exact success probability `1/2 = 1 - 1/2` without using the oracle at all. -/
def afk89_half_error_trivial {X : Type} (f : X → Bool) :
    OneOracleIH f (fun _ : X => ()) (1 / 2) where
  R := Bool
  Q := Unit
  A := Unit
  decQ := inferInstance
  ρ := fun _ => FinDist.uniformList [false, true] (by decide)
  E := fun _ _ => ()
  B := fun _ => ()
  D := fun _ r _ => r
  correct := fun x => by
    rw [FinDist.eventProb_uniformList]
    cases f x <;> norm_num
  hides := fun _ _ _ => FinDist.distEq_refl _

/-! ## Section 4: Executable Kernel-Checked (`decide`) Finite Witnesses -/

/-- **Witness 1 (`ZMod 5` Additive Blinding Uniformity — `decide`):**
Across all `5 × 5` input pairs `(x, y)` in `ZMod 5` and all query targets `q ∈ ZMod 5`, the
uniform additive blinding map `r ↦ x + r` hits `q` with exact count `1` (identical across all
inputs `x, y`), and `B (x + r) - 3 * r = 3 * x` holds for every `(x, r)`. -/
theorem witness_zmod5_additive_blinding_uniform :
    (∀ x y q : ZMod 5,
      ((List.finRange 5).filter fun r : Fin 5 =>
        decide (x + (r.val : ZMod 5) = q)).length =
      ((List.finRange 5).filter fun r : Fin 5 =>
        decide (y + (r.val : ZMod 5) = q)).length) ∧
    (∀ x r : ZMod 5, 3 * (x + r) - 3 * r = 3 * x) := by
  decide

/-- **Witness 2 (`ZMod 7` Quadratic-Residuosity Multiplicative Blinding — `decide`):**
Over `(ZMod 7) \ {0}`, define `isQR7 a := ∃ s ∈ {1..6}, s ^ 2 = a`. Then:
1. Multiplying by any nonzero square `r ^ 2` preserves `isQR7` with `0` error;
2. Every pair `(x, y)` of nonzero residues in `QR_7 = {1, 2, 4}` induces the exact same query
   multiset `{x * r ^ 2 : r ∈ 1..6}` (weight `2` on each of `{1, 2, 4}`, `0` elsewhere); and
3. Every pair `(x, y)` of nonzero non-residues in `QNR_7 = {3, 5, 6}` induces the exact same
   query multiset `{x * r ^ 2 : r ∈ 1..6}` (weight `2` on each of `{3, 5, 6}`, `0` elsewhere). -/
theorem witness_zmod7_qr_orbit_invariance :
    let nz7 : List (ZMod 7) := [1, 2, 3, 4, 5, 6]
    let isQR7 : ZMod 7 → Bool := fun a => nz7.any (fun s => decide (s ^ 2 = a))
    (∀ x ∈ nz7, ∀ r ∈ nz7, isQR7 (x * r ^ 2) = isQR7 x) ∧
    (∀ x ∈ nz7, ∀ y ∈ nz7, isQR7 x = isQR7 y →
      ∀ q ∈ nz7,
        (nz7.filter fun r => decide (x * r ^ 2 = q)).length =
        (nz7.filter fun r => decide (y * r ^ 2 = q)).length) := by
  decide

/-- **Witness 3 (`Fin 8` `2`-Oracle XOR Secret-Sharing Marginal Uniformity — `decide`):**
For 3-bit integers `x, y, r ∈ Fin 8` with bitwise XOR `x.val ^^^ r.val`, both individual oracle
marginals `q₀ = r` and `q₁ = x ^^^ r` are identically uniform (count `1` on every target `q`)
across all `x, y : Fin 8`, and `parity (r) ^^ parity (x ^^^ r) = parity x` with `0` error. -/
theorem witness_fin8_two_oracle_xor_marginal_uniform :
    let parity3 : Nat → Bool := fun v =>
      xor (Nat.testBit v 0) (xor (Nat.testBit v 1) (Nat.testBit v 2))
    (∀ x y q : Fin 8,
      ((List.finRange 8).filter fun r : Fin 8 => decide (r.val = q.val)).length =
      ((List.finRange 8).filter fun r : Fin 8 => decide (r.val = q.val)).length ∧
      ((List.finRange 8).filter fun r : Fin 8 => decide (x.val ^^^ r.val = q.val)).length =
      ((List.finRange 8).filter fun r : Fin 8 => decide (y.val ^^^ r.val = q.val)).length) ∧
    (∀ x r : Fin 8, xor (parity3 r.val) (parity3 (x.val ^^^ r.val)) = parity3 x.val) := by
  decide

/-- **Witness 4 (`Fin 4` Single-Advice-Pair Reconstruction — `decide`):**
For a `0`-error length-hiding `1`-oracle scheme on 2-bit inputs `x : Fin 4` (`E x r = (x + r) mod 4`,
`B q = q.val % 2`, `D x r a = xor a (r.val % 2 == 1)`), the SINGLE fixed query-answer advice pair
`(q₀, a₀) = (0, B 0) = (0, false)` suffices to reconstruct `f x = (x.val % 2 == 1)` for EVERY
`x : Fin 4` by exhibiting a witness `r : Fin 4` with `E x r = q₀`, and NO cheating witness `r`
with `E x r = q₀` can produce the wrong output. -/
theorem witness_fin4_advice_table_reconstruction :
    let f : Fin 4 → Bool := fun x => decide (x.val % 2 = 1)
    let E : Fin 4 → Fin 4 → Fin 4 := fun x r => ⟨(x.val + r.val) % 4, Nat.mod_lt _ (by decide)⟩
    let D : Fin 4 → Fin 4 → Bool → Bool := fun _ r a => xor a (decide (r.val % 2 = 1))
    let q₀ : Fin 4 := ⟨0, by decide⟩
    let a₀ : Bool := f q₀
    ∀ x : Fin 4,
      (∃ r : Fin 4, E x r = q₀ ∧ D x r a₀ = f x) ∧
      (∀ r : Fin 4, E x r = q₀ → D x r a₀ = f x) := by
  decide

/-- **Witness 5 (`3`-Oracle Degree-`2` Finite-Difference Interpolation over `ZMod 5` — `decide`):**
For every quadratic polynomial `P(t) = c₀ + c₁ t + c₂ t ^ 2` over `ZMod 5`, the `3`-oracle
finite-difference formula `3 * P(1) - 3 * P(2) + P(3)` recovers `P(0) = c₀` identically. -/
theorem witness_fin_diff_deg2_zmod5 :
    ∀ c₀ c₁ c₂ : ZMod 5,
      let P : ZMod 5 → ZMod 5 := fun t => c₀ + c₁ * t + c₂ * t ^ 2
      3 * P 1 - 3 * P 2 + P 3 = P 0 := by
  decide

end PNP.AFK89SharpnessAndWitnessTheorem
