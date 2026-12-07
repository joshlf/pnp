/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NisanStochasticMatrixPowerCore
import PNP.VLAndVNLMachineCore
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bits

/-!
# Pairwise-Independent Toeplitz Hashing and Nisan (1994) Hash-Squaring Approximation

This module constructs an explicit `O(r)`-bit pairwise-independent (`2`-universal) hash family
over `{0, 1}^r` and proves Nisan's *RL ⊆ SC* (*Comput. Complex.* 4(1):1–11, 1994; *STOC* 1992)
hash-averaging squaring theorem:

1. **Bitwise Packing & Explicit Toeplitz Hash Family (`toeplitzPairwiseIndep`):**
   - Bijectively identifies `Fin (2 ^ r)` with `Fin r → Bool` (`natToBits` / `bitsToNat`) and
     `Fin (2 ^ (3 * r))` with `(Fin (2 * r) → Bool) × (Fin r → Bool)` (`3 * r` key bits).
   - Defines Toeplitz affine maps `toeplitzEval r (k, b) x := T_k x ⊕ b` over `𝔽₂^r` and proves
     exact 1-universality (`toeplitz_one_universal`) and 2-universality (`toeplitz_two_universal`)
     via an explicit upper-triangular invertible bijection `toeplitzShiftEquiv` on key bits.
2. **Expectation, Variance, & Existence of a Good Hash (`exists_good_nisan_hash`):**
   - For any `PairwiseIndepHash D K` and deterministic transition `f : Fin N → Fin D → Fin N` with
     hash-squared transition `hashSqStep f h u x := f (f u x) (h x)`, proves:
     - `hash_sq_expect_eq_mat_sq`: `𝔼_h[P_{f_h}(u, w)] = (P_f²)(u, w)`,
     - `hash_sq_var_le`: `Var_h[P_{f_h}(u, w)] ≤ 1 / (4 · D) ≤ 1 / D`,
     - `exists_good_nisan_hash`: whenever `2 · N⁴ ≤ D · δ²`, some key `h` achieves
       `‖P_{f_h} - P_f²‖_∞ ≤ δ`.
3. **Matrix-Free Streaming Tester & Total Computable `findGoodHash`:**
   - Defines the pure-integer streaming error tester `isGoodHash` (requiring no `N × N` matrix
     storage), proves exact equivalence with `‖P_{f_h} - P_f²‖_∞ ≤ 1 / deltaDen`
     (`isGoodHash_iff_rowL1Norm_le`), and proves totality and soundness of `findGoodHash`
     (`findGoodHash_spec`).
4. **Recursive `k`-Level Hash Simulator & Bounded-Depth Iterative Evaluator (`nisanSCSim`):**
   - Defines `evalHashTree`, `evalFLevel`, `nisanKeyList`, and `nisanSCSim` (`nisan_sc_sim_correct`:
     `|nisanEstProb - walkAcceptProb| < 1 / 6`), together with the explicit stack-based evaluator
     `evalStackStep` (`evalStackStep_validLvlStk`, `validLvlStk_length_le`, `evalStackStep_iter_eq`).
5. **Arithmetic & Prefix Combinators (`xorSumPrefix`, `bitsPrefix`, `encodeCfgPrefix`, `scMulPow`):**
   - Connects prefix encodings and verified deterministic arithmetic/loop blocks on `SCMachine`.
6. **Nisan (1994) Parameter Initialization & Toeplitz Hash Circuit (`scInitParams`, `scToeplitzHash`):**
   - Compiles and verifies `O(log n)` parameter setup (`NisanInitOut`) and Toeplitz hash circuit evaluation.
-/

set_option autoImplicit false

namespace PNP.NisanRLInSC

private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem dite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬ p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem dite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬ p → α}
    (h : ¬ p) : (if hp : p then a hp else b hp) = b h := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-! ## Section 1: Bitwise Packing and Explicit Pairwise-Independent Toeplitz Hash Family -/

/-- Recursive `𝔽₂` sum (`xor`) over `Fin n → Bool`. -/
def xorSum : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f ⟨0, Nat.zero_lt_succ n⟩) (xorSum n fun i => f i.succ)

/-- `xorSum` of the constant `false` vector is `false`. -/
theorem xorSum_false : ∀ (n : Nat), xorSum n (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by simp [xorSum, xorSum_false n]

/-- `xorSum` is linear with respect to pointwise `xor`. -/
theorem xorSum_xor : ∀ (n : Nat) (f g : Fin n → Bool),
    xorSum n (fun i => xor (f i) (g i)) = xor (xorSum n f) (xorSum n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
      dsimp only [xorSum]; rw [xorSum_xor n (fun i => f i.succ) (fun i => g i.succ)]
      cases f ⟨0, Nat.zero_lt_succ n⟩ <;> cases g ⟨0, Nat.zero_lt_succ n⟩ <;>
        cases xorSum n (fun i => f i.succ) <;> cases xorSum n (fun i => g i.succ) <;> rfl

/-- Congruence of `xorSum` under pointwise agreement. -/
theorem xorSum_congr : ∀ {n : Nat} {f g : Fin n → Bool}, (∀ i, f i = g i) →
    xorSum n f = xorSum n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by dsimp only [xorSum]; rw [h ⟨0, Nat.zero_lt_succ n⟩, xorSum_congr (fun i => h i.succ)]

/-- If `f` vanishes away from `j₀`, then `xorSum n f = f j₀`. -/
theorem xorSum_single : ∀ {n : Nat} (j₀ : Fin n) (f : Fin n → Bool),
    (∀ j : Fin n, j ≠ j₀ → f j = false) → xorSum n f = f j₀
  | 0, j₀, _, _ => j₀.elim0
  | n + 1, ⟨0, _⟩, f, h => by
      dsimp only [xorSum]; have hz : (fun i : Fin n => f i.succ) = fun _ => false := by
        funext i; exact h i.succ (Fin.ne_of_val_ne (by simp))
      rw [hz, xorSum_false, Bool.xor_false]
  | n + 1, ⟨k + 1, hk⟩, f, h => by
      dsimp only [xorSum]
      have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = false := h ⟨0, Nat.zero_lt_succ n⟩ (Fin.ne_of_val_ne (by simp))
      have ih := xorSum_single ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i => f i.succ) fun j hj =>
        h j.succ (Fin.ne_of_val_ne (by intro heq; apply hj; exact Fin.ext (Nat.succ.inj heq)))
      rw [h0, Bool.false_xor, ih]; rfl

/-- Extracts the lowest `n` bits of natural number `m` as a vector `Fin n → Bool`. -/
def natToBits (n m : Nat) : Fin n → Bool :=
  fun i => Nat.testBit m i.val

/-- Packs a bit vector `Fin n → Bool` (LSB first) into a natural number `< 2 ^ n`. -/
def bitsToNat : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + 2 * bitsToNat n (fun i => f i.succ)

/-- `bitsToNat n f` is always strictly less than `2 ^ n`. -/
theorem bitsToNat_lt : ∀ (n : Nat) (f : Fin n → Bool), bitsToNat n f < 2 ^ n
  | 0, _ => by simp [bitsToNat]
  | n + 1, f => by
      dsimp only [bitsToNat]; have ih := bitsToNat_lt n (fun i => f i.succ); rw [Nat.pow_succ, Nat.mul_comm]
      cases f ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega

private theorem testBit_add_two_mul_zero (b : Bool) (q : Nat) :
    Nat.testBit ((if b then 1 else 0) + 2 * q) 0 = b := by
  cases b
  · simp [Nat.testBit_zero]
  · simp [Nat.testBit_zero]

private theorem testBit_add_two_mul_succ (b : Bool) (q k : Nat) :
    Nat.testBit ((if b then 1 else 0) + 2 * q) (k + 1) = Nat.testBit q k := by
  have hdiv : ((if b then 1 else 0) + 2 * q) / 2 = q := by
    cases b
    · simp
    · simp; omega
  rw [Nat.testBit_succ, hdiv]

/-- `natToBits` inverts `bitsToNat` bit-for-bit. -/
theorem natToBits_bitsToNat : ∀ (n : Nat) (f : Fin n → Bool),
    natToBits n (bitsToNat n f) = f
  | 0, f => by funext i; exact i.elim0
  | n + 1, f => by
      funext ⟨i, hi⟩; dsimp only [natToBits, bitsToNat]; cases i with
      | zero => exact testBit_add_two_mul_zero _ _
      | succ k =>
          rw [testBit_add_two_mul_succ]; have ih := congrFun (natToBits_bitsToNat n (fun j => f j.succ))
            ⟨k, Nat.lt_of_succ_lt_succ hi⟩
          exact ih

/-- `bitsToNat` inverts `natToBits` for every `m < 2 ^ n`. -/
theorem bitsToNat_natToBits : ∀ (n m : Nat), m < 2 ^ n → bitsToNat n (natToBits n m) = m
  | 0, m, hm => by simp only [Nat.pow_zero] at hm; have : m = 0 := (by omega); subst this; rfl
  | n + 1, m, hm => by
      dsimp only [bitsToNat, natToBits]; have hdiv_lt : m / 2 < 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm] at hm; omega
      have ih := bitsToNat_natToBits n (m / 2) hdiv_lt; have htail : (fun i : Fin n => Nat.testBit m i.succ.val) =
          fun i : Fin n => Nat.testBit (m / 2) i.val := by
        funext i; exact Nat.testBit_succ m i.val
      change (if Nat.testBit m 0 then 1 else 0) +
          2 * bitsToNat n (fun i => Nat.testBit m i.succ.val) = m
      rw [htail]; change (if Nat.testBit m 0 then 1 else 0) + 2 * bitsToNat n (natToBits n (m / 2)) = m
      rw [ih, Nat.testBit_zero]; have hmmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
      rcases hmmod with h0 | h1 <;> [(simp [h0]; omega); (simp [h1]; omega)]

/-- Explicit equivalence between `Fin n → Bool` and `Fin (2 ^ n)`. -/
def bitsFinEquiv (n : Nat) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun f := ⟨bitsToNat n f, bitsToNat_lt n f⟩; invFun x := natToBits n x.val; left_inv f := natToBits_bitsToNat n f
  right_inv x := Fin.ext (bitsToNat_natToBits n x.val x.isLt)

/-- Toeplitz binary matrix-vector product `(T_k x)_i = ⊕_{j < r} (k_{i + j} ∧ x_j)`. -/
def toeplitzMul (r : Nat) (k : Fin (2 * r) → Bool) (x : Fin r → Bool) : Fin r → Bool :=
  fun i => xorSum r fun j : Fin r => k ⟨i.val + j.val, by omega⟩ && x j

/-- Toeplitz affine hash evaluation `h_{(k, b)}(x) = T_k x ⊕ b`. -/
def toeplitzEval (r : Nat) (key : (Fin (2 * r) → Bool) × (Fin r → Bool))
    (x : Fin r → Bool) : Fin r → Bool :=
  fun i => xor (toeplitzMul r key.1 x i) (key.2 i)

/-- Evaluates the Toeplitz hash indexed by `key < 2 ^ (3 * r)` on seed `x < 2 ^ r` directly on
natural numbers. -/
def toeplitzHashNat (r key x : Nat) : Nat :=
  let D := 2 ^ r; let k := natToBits (2 * r) (key / D); let b := natToBits r (key % D)
  bitsToNat r (toeplitzEval r (k, b) (natToBits r x))

/-- `toeplitzHashNat r key x` is always strictly less than `2 ^ r`. -/
theorem toeplitzHashNat_lt (r key x : Nat) : toeplitzHashNat r key x < 2 ^ r :=
  bitsToNat_lt r _

private def keySplitEquiv (r : Nat) :
    Fin (2 ^ (3 * r)) ≃ (Fin (2 * r) → Bool) × (Fin r → Bool) where
  toFun key := (natToBits (2 * r) (key.val / 2 ^ r), natToBits r (key.val % 2 ^ r))
  invFun p := ⟨bitsToNat (2 * r) p.1 * 2 ^ r + bitsToNat r p.2, by
    have h1 := bitsToNat_lt (2 * r) p.1; have h2 := bitsToNat_lt r p.2
    have hpow : 2 ^ (3 * r) = 2 ^ (2 * r) * 2 ^ r := (by rw [← Nat.pow_add, show 2 * r + r = 3 * r by omega])
    rw [hpow]; have hmul : (bitsToNat (2 * r) p.1 + 1) * 2 ^ r ≤ 2 ^ (2 * r) * 2 ^ r := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩
  left_inv key := Fin.ext (by
    dsimp; have hpow : 2 ^ (3 * r) = 2 ^ r * 2 ^ (2 * r) := by rw [← Nat.pow_add, show r + 2 * r = 3 * r by omega]
    have hdiv_lt : key.val / 2 ^ r < 2 ^ (2 * r) := Nat.div_lt_of_lt_mul (by rw [← hpow]; exact key.isLt)
    have hmod_lt : key.val % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.pow_pos (by decide))
    rw [bitsToNat_natToBits (2 * r) _ hdiv_lt, bitsToNat_natToBits r _ hmod_lt]; rw [Nat.mul_comm]
    exact Nat.div_add_mod key.val (2 ^ r))
  right_inv p := by
    have h1 := bitsToNat_lt (2 * r) p.1; have h2 := bitsToNat_lt r p.2; have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have hdiv : (bitsToNat (2 * r) p.1 * 2 ^ r + bitsToNat r p.2) / 2 ^ r = bitsToNat (2 * r) p.1 := by
      rw [Nat.mul_comm (bitsToNat (2 * r) p.1) (2 ^ r), Nat.mul_add_div hpos, Nat.div_eq_of_lt h2, Nat.add_zero]
    have hmod : (bitsToNat (2 * r) p.1 * 2 ^ r + bitsToNat r p.2) % 2 ^ r = bitsToNat r p.2 := by
      rw [Nat.mul_comm (bitsToNat (2 * r) p.1) (2 ^ r), Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    exact Prod.ext
      (by dsimp; rw [hdiv, natToBits_bitsToNat]) (by dsimp; rw [hmod, natToBits_bitsToNat])

private theorem toeplitzMul_xor_right (r : Nat) (k : Fin (2 * r) → Bool) (x x' : Fin r → Bool) :
    toeplitzMul r k (fun i => xor (x i) (x' i)) =
      fun i => xor (toeplitzMul r k x i) (toeplitzMul r k x' i) := by
  funext i; dsimp only [toeplitzMul]; rw [← xorSum_xor]; refine xorSum_congr fun j => ?_
  cases k ⟨i.val + j.val, by omega⟩ <;> cases x j <;> cases x' j <;> rfl

private theorem bool_xor_left_cancel : ∀ a b c : Bool, xor c a = xor c b → a = b := by
  decide

private theorem toeplitz_one_universal (r : Nat) (x y : Fin r → Bool) :
    (Finset.univ.filter (fun key : (Fin (2 * r) → Bool) × (Fin r → Bool) =>
      toeplitzEval r key x = y)).card = 2 ^ (2 * r) := by
  have hbij :
      (Finset.univ.filter (fun key : (Fin (2 * r) → Bool) × (Fin r → Bool) => toeplitzEval r key x = y)).card =
      (Finset.univ : Finset (Fin (2 * r) → Bool)).card := by
    refine Finset.card_bij (fun key _ => key.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; refine Prod.ext hab ?_
      funext i; have ha_i := congrFun ha i; have hb_i := congrFun hb i; dsimp only [toeplitzEval] at ha_i hb_i
      rw [hab] at ha_i; exact bool_xor_left_cancel _ _ _ (ha_i.trans hb_i.symm)
    · intro k _
      refine ⟨(k, fun i => xor (y i) (toeplitzMul r k x i)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; funext i; dsimp only [toeplitzEval]
      cases toeplitzMul r k x i <;> cases y i <;> rfl
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private def toeplitzTail (r : Nat) (Δ : Fin r → Bool) (j₀ : Fin r)
    (f : Fin (2 * r) → Bool) (i : Nat) (_hi : i < r) : Bool :=
  xorSum r fun j : Fin r => if j₀.val < j.val then f ⟨i + j.val, by omega⟩ && Δ j else false

private theorem toeplitzMul_eq_xor_tail (r : Nat) (Δ : Fin r → Bool) (j₀ : Fin r)
    (hmin : ∀ j : Fin r, j.val < j₀.val → Δ j = false) (hj₀ : Δ j₀ = true) (f : Fin (2 * r) → Bool) (i : Fin r) :
    toeplitzMul r f Δ i =
      xor (f ⟨j₀.val + i.val, by omega⟩) (toeplitzTail r Δ j₀ f i.val i.isLt) := by
  let g0 : Fin r → Bool := fun j => if j = j₀ then f ⟨j₀.val + i.val, by omega⟩ else false
  let g1 : Fin r → Bool := fun j => if j₀.val < j.val then f ⟨i.val + j.val, by omega⟩ && Δ j else false
  have hcongr : ∀ j : Fin r,
      (f ⟨i.val + j.val, by omega⟩ && Δ j) = xor (g0 j) (g1 j) := by
    intro j; rcases Nat.lt_trichotomy j.val j₀.val with hlt | heq | hgt
    · have hj_ne : j ≠ j₀ := Fin.ne_of_val_ne hlt.ne
      have hnot : ¬ j₀.val < j.val := (by omega); dsimp only [g0, g1]
      rw [ite_neg_eq hj_ne, ite_neg_eq hnot, hmin j hlt, Bool.and_false]; rfl
    · have hj_eq : j = j₀ := Fin.ext heq
      have hnot : ¬ j₀.val < j.val := by omega
      have hidx : (⟨i.val + j.val, by omega⟩ : Fin (2 * r)) = ⟨j₀.val + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      have hΔj : Δ j = true := (by rw [hj_eq]; exact hj₀); dsimp only [g0, g1]
      rw [ite_pos_eq hj_eq, ite_neg_eq hnot, hidx, hΔj]; cases f ⟨j₀.val + i.val, by omega⟩ <;> rfl
    · have hj_ne : j ≠ j₀ := Fin.ne_of_val_ne hgt.ne'
      dsimp only [g0, g1]; rw [ite_neg_eq hj_ne, ite_pos_eq hgt, Bool.false_xor]
  dsimp only [toeplitzMul, toeplitzTail]
  rw [xorSum_congr hcongr, xorSum_xor, xorSum_single j₀ g0 (fun j hj => by simp [g0, hj])]
  have hg0 : g0 j₀ = f ⟨j₀.val + i.val, by omega⟩ := (by simp [g0]); rw [hg0]

private def toeplitzFwd (r : Nat) (Δ : Fin r → Bool) (j₀ : Fin r)
    (k : Fin (2 * r) → Bool) : Fin (2 * r) → Bool :=
  fun m =>
    if _h : j₀.val ≤ m.val ∧ m.val < j₀.val + r then
      toeplitzMul r k Δ ⟨m.val - j₀.val, by omega⟩
    else k m

private def toeplitzInvAux (r : Nat) (Δ : Fin r → Bool) (j₀ : Fin r)
    (y : Fin (2 * r) → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | dist + 1, m =>
      if hm : m < 2 * r then
        if _hwin : j₀.val ≤ m ∧ m < j₀.val + r then
          let i := m - j₀.val; let tail := xorSum r fun j : Fin r =>
            if _hj : j₀.val < j.val then
              let m' := i + j.val; toeplitzInvAux r Δ j₀ y dist m' && Δ j
            else false
          xor (y ⟨m, hm⟩) tail
        else y ⟨m, hm⟩
      else false

private theorem toeplitzInvAux_mono (r : Nat) (Δ : Fin r → Bool) (j₀ : Fin r)
    (y : Fin (2 * r) → Bool) :
    ∀ (d₁ d₂ m : Nat), m < 2 * r → 2 * r - m ≤ d₁ → d₁ ≤ d₂ →
      toeplitzInvAux r Δ j₀ y d₁ m = toeplitzInvAux r Δ j₀ y d₂ m
  | 0, _, m, hm, hle, _ => by omega
  | d₁ + 1, 0, m, hm, hle, hd => by omega
  | d₁ + 1, d₂ + 1, m, hm, hle, hd => by
      dsimp only [toeplitzInvAux]; rw [dite_pos_eq hm, dite_pos_eq hm]; by_cases hwin : j₀.val ≤ m ∧ m < j₀.val + r
      · rw [dite_pos_eq hwin, dite_pos_eq hwin]
        congr 1; refine xorSum_congr fun j => ?_
        by_cases hj : j₀.val < j.val
        · rw [dite_pos_eq hj, dite_pos_eq hj]
          congr 1; have hm'_lt : m - j₀.val + j.val < 2 * r := (by omega)
          have hm'_le : 2 * r - (m - j₀.val + j.val) ≤ d₁ := by omega
          exact toeplitzInvAux_mono r Δ j₀ y d₁ d₂ (m - j₀.val + j.val) hm'_lt hm'_le (by omega)
        · rw [dite_neg_eq hj, dite_neg_eq hj]
      · rw [dite_neg_eq hwin, dite_neg_eq hwin]

private def toeplitzInv (r : Nat) (Δ : Fin r → Bool) (j₀ : Fin r)
    (y : Fin (2 * r) → Bool) : Fin (2 * r) → Bool :=
  fun m => toeplitzInvAux r Δ j₀ y (2 * r - m.val) m.val

private theorem toeplitzInv_step (r : Nat) (Δ : Fin r → Bool) (j₀ : Fin r)
    (y : Fin (2 * r) → Bool) (m : Fin (2 * r)) (hwin : j₀.val ≤ m.val ∧ m.val < j₀.val + r) :
    toeplitzInv r Δ j₀ y m =
      xor (y m) (toeplitzTail r Δ j₀ (toeplitzInv r Δ j₀ y) (m.val - j₀.val) (by omega)) := by
  have hm_pos : 0 < 2 * r - m.val := (by omega); obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  dsimp only [toeplitzInv]; rw [hd]; dsimp only [toeplitzInvAux]; rw [dite_pos_eq m.isLt, dite_pos_eq hwin]; congr 1
  dsimp only [toeplitzTail]; refine xorSum_congr fun j => ?_
  by_cases hj : j₀.val < j.val
  · rw [dite_pos_eq hj, ite_pos_eq hj]
    congr 1; have hm'_lt : m.val - j₀.val + j.val < 2 * r := (by omega)
    have hm'_le : 2 * r - (m.val - j₀.val + j.val) ≤ d := by omega
    exact (toeplitzInvAux_mono r Δ j₀ y (2 * r - (m.val - j₀.val + j.val)) d
      (m.val - j₀.val + j.val) hm'_lt le_rfl hm'_le).symm
  · rw [dite_neg_eq hj, ite_neg_eq hj]

private theorem toeplitzInv_out (r : Nat) (Δ : Fin r → Bool) (j₀ : Fin r)
    (y : Fin (2 * r) → Bool) (m : Fin (2 * r)) (hnot : ¬ (j₀.val ≤ m.val ∧ m.val < j₀.val + r)) :
    toeplitzInv r Δ j₀ y m = y m := by
  have hm_pos : 0 < 2 * r - m.val := (by omega); obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  dsimp only [toeplitzInv]; rw [hd]; dsimp only [toeplitzInvAux]; rw [dite_pos_eq m.isLt, dite_neg_eq hnot]

private def toeplitzShiftEquiv (r : Nat) (Δ : Fin r → Bool) (j₀ : Fin r)
    (hmin : ∀ j : Fin r, j.val < j₀.val → Δ j = false) (hj₀ : Δ j₀ = true) :
    (Fin (2 * r) → Bool) ≃ (Fin (2 * r) → Bool) where
  toFun := toeplitzFwd r Δ j₀; invFun := toeplitzInv r Δ j₀; left_inv k := by
    funext ⟨m, hm⟩; have hdown : ∀ (d : Nat) (m : Nat) (hm : m < 2 * r), 2 * r - m ≤ d →
        toeplitzInv r Δ j₀ (toeplitzFwd r Δ j₀ k) ⟨m, hm⟩ = k ⟨m, hm⟩ := by
      intro d; induction d with
      | zero => intro m hm hle; omega
      | succ d ih =>
          intro m hm hle; by_cases hwin : j₀.val ≤ m ∧ m < j₀.val + r
          · rw [toeplitzInv_step r Δ j₀ (toeplitzFwd r Δ j₀ k) ⟨m, hm⟩ hwin]
            have hfwd : toeplitzFwd r Δ j₀ k ⟨m, hm⟩ =
                xor (k ⟨j₀.val + (m - j₀.val), by omega⟩)
                  (toeplitzTail r Δ j₀ k (m - j₀.val) (by omega)) := by
              dsimp only [toeplitzFwd]; split_ifs
              exact toeplitzMul_eq_xor_tail r Δ j₀ hmin hj₀ k ⟨m - j₀.val, by omega⟩
            have htail : toeplitzTail r Δ j₀ (toeplitzInv r Δ j₀ (toeplitzFwd r Δ j₀ k))
                (m - j₀.val) (by omega) =
                toeplitzTail r Δ j₀ k (m - j₀.val) (by omega) := by
              dsimp only [toeplitzTail]; refine xorSum_congr fun j => ?_
              split_ifs with hj
              · have hm'_lt : m - j₀.val + j.val < 2 * r := by omega
                have hm'_le : 2 * r - (m - j₀.val + j.val) ≤ d := (by omega); rw [ih (m - j₀.val + j.val) hm'_lt hm'_le]
              · rfl
            have hk_idx : (⟨j₀.val + (m - j₀.val), by omega⟩ : Fin (2 * r)) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
            rw [hfwd, htail, hk_idx]; cases k ⟨m, hm⟩ <;> cases toeplitzTail r Δ j₀ k (m - j₀.val) (by omega) <;> rfl
          · rw [toeplitzInv_out r Δ j₀ (toeplitzFwd r Δ j₀ k) ⟨m, hm⟩ hwin]
            dsimp only [toeplitzFwd]; split_ifs; rfl
    exact hdown (2 * r - m) m hm le_rfl
  right_inv y := by
    funext ⟨m, hm⟩; by_cases hwin : j₀.val ≤ m ∧ m < j₀.val + r
    · dsimp only [toeplitzFwd]
      split_ifs; rw [toeplitzMul_eq_xor_tail r Δ j₀ hmin hj₀ (toeplitzInv r Δ j₀ y) ⟨m - j₀.val, by omega⟩]
      have hm_idx : (⟨j₀.val + (m - j₀.val), by omega⟩ : Fin (2 * r)) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
      rw [hm_idx, toeplitzInv_step r Δ j₀ y ⟨m, hm⟩ hwin]; cases y ⟨m, hm⟩ <;>
        cases toeplitzTail r Δ j₀ (toeplitzInv r Δ j₀ y) (m - j₀.val) (by omega) <;> rfl
    · dsimp only [toeplitzFwd]
      split_ifs; exact toeplitzInv_out r Δ j₀ y ⟨m, hm⟩ hwin

private theorem toeplitz_two_universal (r : Nat) (x x' : Fin r → Bool) (hne : x ≠ x')
    (y y' : Fin r → Bool) :
    (Finset.univ.filter (fun key : (Fin (2 * r) → Bool) × (Fin r → Bool) =>
      toeplitzEval r key x = y ∧ toeplitzEval r key x' = y')).card = 2 ^ r := by
  let Δ : Fin r → Bool := fun i => xor (x i) (x' i)
  have hex : ∃ idx : Nat, ∃ h : idx < r, Δ ⟨idx, h⟩ = true := by
    by_contra hnone; apply hne; funext i; have hi : Δ i = false := by
      cases hΔ : Δ i with
      | false => rfl
      | true => exact False.elim (hnone ⟨i.val, i.isLt, hΔ⟩)
    dsimp only [Δ] at hi; cases hx : x i <;> cases hx' : x' i <;> simp_all
  let j₀Nat := Nat.find hex; have hj₀_spec : ∃ h : j₀Nat < r, Δ ⟨j₀Nat, h⟩ = true := Nat.find_spec hex
  let j₀ : Fin r := ⟨j₀Nat, hj₀_spec.1⟩; have hj₀_true : Δ j₀ = true := hj₀_spec.2
  have hj₀_min : ∀ j : Fin r, j.val < j₀.val → Δ j = false := by
    intro j hj; by_contra hnt; have htrue : Δ j = true := Bool.eq_true_of_not_eq_false hnt
    exact Nat.find_min hex hj ⟨j.isLt, htrue⟩
  let e := toeplitzShiftEquiv r Δ j₀ hj₀_min hj₀_true; let target : Fin r → Bool := fun i => xor (y i) (y' i)
  let otherIdx : Type := Fin r; let freeEmbed : (Fin (2 * r) → Bool) → (otherIdx → Bool) := fun z i =>
    if i.val < j₀.val then z ⟨i.val, by omega⟩ else z ⟨r + i.val, by omega⟩
  have hfree_card :
      (Finset.univ.filter (fun z : Fin (2 * r) → Bool =>
        ∀ i : Fin r, z ⟨j₀.val + i.val, by omega⟩ = target i)).card = 2 ^ r := by
    have hbij :
        (Finset.univ.filter (fun z : Fin (2 * r) → Bool => ∀ i : Fin r, z ⟨j₀.val + i.val, by omega⟩ = target i)).card =
        (Finset.univ : Finset (Fin r → Bool)).card := by
      refine Finset.card_bij (fun z _ => freeEmbed z) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; funext ⟨m, hm⟩; by_cases h1 : m < j₀.val
        · have h := congrFun hab ⟨m, by omega⟩
          dsimp only [freeEmbed] at h; split_ifs at h; exact h
        · by_cases h2 : m < j₀.val + r
          · let i : Fin r := ⟨m - j₀.val, by omega⟩
            have hm_eq : (⟨j₀.val + i.val, by omega⟩ : Fin (2 * r)) = ⟨m, hm⟩ := Fin.ext (by dsimp [i]; omega)
            have ha' := ha i; have hb' := hb i; rw [hm_eq] at ha' hb'; exact ha'.trans hb'.symm
          · have hlt : m - r < r := by omega
            have h := congrFun hab ⟨m - r, hlt⟩; have hm_eq : (⟨r + (m - r), by omega⟩ : Fin (2 * r)) = ⟨m, hm⟩ :=
              Fin.ext (by dsimp; omega)
            dsimp only [freeEmbed] at h; split_ifs at h
            · omega
            · simp only [hm_eq] at h
              exact h
      · intro w _
        refine ⟨fun m =>
          if h1 : m.val < j₀.val then w ⟨m.val, by omega⟩
          else if h2 : m.val < j₀.val + r then target ⟨m.val - j₀.val, by omega⟩
          else w ⟨m.val - r, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i; rw [dite_neg_eq (by omega), dite_pos_eq (by omega)]
          exact congrArg target (Fin.ext (by dsimp; omega))
        · funext i
          dsimp only [freeEmbed]; by_cases hi : i.val < j₀.val
          · rw [ite_pos_eq hi, dite_pos_eq hi]
          · rw [ite_neg_eq hi, dite_neg_eq (by omega), dite_neg_eq (by omega)]
            exact congrArg w (Fin.ext (by dsimp; omega))
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hbij_key :
      (Finset.univ.filter (fun key : (Fin (2 * r) → Bool) × (Fin r → Bool) =>
        toeplitzEval r key x = y ∧ toeplitzEval r key x' = y')).card =
      (Finset.univ.filter (fun z : Fin (2 * r) → Bool =>
        ∀ i : Fin r, z ⟨j₀.val + i.val, by omega⟩ = target i)).card := by
    refine Finset.card_bij (fun key _ => e key.1) ?_ ?_ ?_
    · intro key hkey
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkey ⊢; intro i
      change toeplitzFwd r Δ j₀ key.1 ⟨j₀.val + i.val, by omega⟩ = xor (y i) (y' i); dsimp only [toeplitzFwd]
      rw [dite_pos_eq (by omega)]
      have hid : (⟨j₀.val + i.val - j₀.val, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega); rw [hid]
      have hmul : toeplitzMul r key.1 Δ i =
          xor (toeplitzMul r key.1 x i) (toeplitzMul r key.1 x' i) := by
        simpa [Δ] using congrFun (toeplitzMul_xor_right r key.1 x x') i
      have h1 := congrFun hkey.1 i; have h2 := congrFun hkey.2 i; dsimp only [toeplitzEval] at h1 h2
      rw [hmul, ← h1, ← h2]; cases toeplitzMul r key.1 x i <;> cases toeplitzMul r key.1 x' i <;> cases key.2 i <;> rfl
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; have hk : a.1 = b.1 := e.injective hab
      refine Prod.ext hk ?_
      funext i; have ha1 := congrFun ha.1 i; have hb1 := congrFun hb.1 i; dsimp only [toeplitzEval] at ha1 hb1
      rw [hk] at ha1; exact bool_xor_left_cancel _ _ _ (ha1.trans hb1.symm)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz; let k := e.symm z
      let b : Fin r → Bool := fun i => xor (y i) (toeplitzMul r k x i)
      refine ⟨(k, b), ?_, e.apply_symm_apply z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · funext i
        dsimp only [toeplitzEval, b]; cases toeplitzMul r k x i <;> cases y i <;> rfl
      · funext i
        have hez : e k = z := e.apply_symm_apply z; have he_i := congrFun hez ⟨j₀.val + i.val, by omega⟩
        change toeplitzFwd r Δ j₀ k ⟨j₀.val + i.val, by omega⟩ = z ⟨j₀.val + i.val, by omega⟩ at he_i
        dsimp only [toeplitzFwd] at he_i; rw [dite_pos_eq (by omega)] at he_i
        have hid : (⟨j₀.val + i.val - j₀.val, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
        rw [hid, hz i] at he_i; have hmul : toeplitzMul r k Δ i =
            xor (toeplitzMul r k x i) (toeplitzMul r k x' i) := by
          simpa [Δ] using congrFun (toeplitzMul_xor_right r k x x') i
        rw [hmul] at he_i; dsimp only [toeplitzEval, b]; dsimp only [target] at he_i; revert he_i
        cases toeplitzMul r k x i <;> cases toeplitzMul r k x' i <;> cases y i <;> cases y' i <;>
          decide
  rw [hbij_key, hfree_card]

/-- Abstract pairwise-independent (`2`-universal) hash family `Fin K → Fin D → Fin D`. -/
structure PairwiseIndepHash (D K : Nat) where
  -- Evaluates key `k` on seed `x`.
  eval : Fin K → Fin D → Fin D
  -- Exact 1-universality: `|{k | eval k x = y}| · D = K`.
  one_univ : ∀ x y : Fin D, (Finset.univ.filter (fun k : Fin K => eval k x = y)).card * D = K
  -- Exact 2-universality: for `x ≠ x'`, `|{k | eval k x = y ∧ eval k x' = y'}| · D² = K`.
  two_univ : ∀ x x' : Fin D, x ≠ x' → ∀ y y' : Fin D,
    (Finset.univ.filter (fun k : Fin K => eval k x = y ∧ eval k x' = y')).card * (D * D) = K

/-- Explicit computable Toeplitz pairwise-independent hash family on `Fin (2 ^ r)` with
key space `Fin (2 ^ (3 * r))`. -/
def toeplitzPairwiseIndep (r : Nat) : PairwiseIndepHash (2 ^ r) (2 ^ (3 * r)) where
  eval k x := ⟨toeplitzHashNat r k.val x.val, toeplitzHashNat_lt r k.val x.val⟩; one_univ x y := by
    have hpow : 2 ^ (3 * r) = 2 ^ (2 * r) * 2 ^ r := (by rw [← Nat.pow_add, show 2 * r + r = 3 * r by omega])
    have hcard :
        (Finset.univ.filter (fun k : Fin (2 ^ (3 * r)) =>
          (⟨toeplitzHashNat r k.val x.val, toeplitzHashNat_lt r k.val x.val⟩ : Fin (2 ^ r)) = y)).card =
        (Finset.univ.filter (fun key : (Fin (2 * r) → Bool) × (Fin r → Bool) =>
          toeplitzEval r key (natToBits r x.val) = natToBits r y.val)).card := by
      refine Finset.card_bij (fun k _ => keySplitEquiv r k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; have hk' := congrArg Fin.val hk
        dsimp only [toeplitzHashNat] at hk'; have hEq := congrArg (natToBits r) hk'; rw [natToBits_bitsToNat] at hEq
        exact hEq
      · intro a _ b _ hab
        exact (keySplitEquiv r).injective hab
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(keySplitEquiv r).symm p, ?_, (keySplitEquiv r).apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; apply Fin.ext
        dsimp only [toeplitzHashNat]; have hsp := (keySplitEquiv r).apply_symm_apply p
        change (natToBits (2 * r) (((keySplitEquiv r).symm p).val / 2 ^ r),
          natToBits r (((keySplitEquiv r).symm p).val % 2 ^ r)) = p at hsp
        rw [hsp, hp]; exact bitsToNat_natToBits r y.val y.isLt
    rw [hcard, toeplitz_one_universal r (natToBits r x.val) (natToBits r y.val)]; exact hpow.symm
  two_univ x x' hne y y' := by
    have hpow : 2 ^ (3 * r) = 2 ^ r * (2 ^ r * 2 ^ r) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show r + (r + r) = 3 * r by omega]
    have hne_bits : natToBits r x.val ≠ natToBits r x'.val := by
      intro heq; apply hne; apply Fin.ext; have := congrArg (bitsToNat r) heq
      rwa [bitsToNat_natToBits r x.val x.isLt, bitsToNat_natToBits r x'.val x'.isLt] at this
    have hcard :
        (Finset.univ.filter (fun k : Fin (2 ^ (3 * r)) =>
          (⟨toeplitzHashNat r k.val x.val, toeplitzHashNat_lt r k.val x.val⟩ : Fin (2 ^ r)) = y ∧
          (⟨toeplitzHashNat r k.val x'.val, toeplitzHashNat_lt r k.val x'.val⟩ : Fin (2 ^ r)) = y')).card =
        (Finset.univ.filter (fun key : (Fin (2 * r) → Bool) × (Fin r → Bool) =>
          toeplitzEval r key (natToBits r x.val) = natToBits r y.val ∧
          toeplitzEval r key (natToBits r x'.val) = natToBits r y'.val)).card := by
      refine Finset.card_bij (fun k _ => keySplitEquiv r k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have h1 := congrArg (natToBits r) (congrArg Fin.val hk.1)
        have h2 := congrArg (natToBits r) (congrArg Fin.val hk.2); dsimp only [toeplitzHashNat] at h1 h2
        rw [natToBits_bitsToNat] at h1 h2; exact ⟨h1, h2⟩
      · intro a _ b _ hab
        exact (keySplitEquiv r).injective hab
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(keySplitEquiv r).symm p, ?_, (keySplitEquiv r).apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have hsp := (keySplitEquiv r).apply_symm_apply p
        change (natToBits (2 * r) (((keySplitEquiv r).symm p).val / 2 ^ r),
          natToBits r (((keySplitEquiv r).symm p).val % 2 ^ r)) = p at hsp
        constructor
        · apply Fin.ext
          dsimp only [toeplitzHashNat]; rw [hsp, hp.1]; exact bitsToNat_natToBits r y.val y.isLt
        · apply Fin.ext
          dsimp only [toeplitzHashNat]; rw [hsp, hp.2]; exact bitsToNat_natToBits r y'.val y'.isLt
    rw [hcard, toeplitz_two_universal r (natToBits r x.val) (natToBits r x'.val)
      hne_bits (natToBits r y.val) (natToBits r y'.val)]
    exact hpow.symm

/-! ## Section 2: Hash-Squaring Expectation, Chebyshev Variance, and Good-Hash Existence -/

/-- Hash-coupled squared transition operator `f_h(u, x) = f(f(u, x), h(x))`. -/
def hashSqStep {N D : Nat} (f : Fin N → Fin D → Fin N) (h : Fin D → Fin D) :
    Fin N → Fin D → Fin N :=
  fun u x => f (f u x) (h x)

/-- Stochastic matrix induced by `hashSqStep f (H.eval k)`. -/
def hashSqMat {N D K : Nat} (H : PairwiseIndepHash D K) (hD : 0 < D)
    (f : Fin N → Fin D → Fin N) (k : Fin K) : QMat N :=
  (transMat (hashSqStep f (H.eval k)) hD).mat

private def indQ {α : Type} (p : α → Prop) [DecidablePred p] (a : α) : ℚ :=
  if p a then 1 else 0

private theorem sum_indQ_filter {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ a ∈ s, indQ p a = ((s.filter p).card : ℚ) := by
  simp [indQ]

private theorem sum_indQ_univ_filter {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ a : α, indQ p a) = ((Finset.univ.filter p).card : ℚ) :=
  sum_indQ_filter Finset.univ p

private theorem sum_hashSqMat_entry_eq {N D K : Nat} (H : PairwiseIndepHash D K) (hD : 0 < D)
    (hK : 0 < K) (f : Fin N → Fin D → Fin N) (u w : Fin N) :
    (∑ k : Fin K, hashSqMat H hD f k u w) / (K : ℚ) =
      ((transMat f hD).mat * (transMat f hD).mat) u w := by
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'; have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hinner : ∀ x : Fin D,
      (∑ k : Fin K, indQ (fun k => f (f u x) (H.eval k x) = w) k) / (K : ℚ) =
        (transMat f hD).mat (f u x) w := by
    intro x; have hpart :
        (∑ k : Fin K, indQ (fun k => f (f u x) (H.eval k x) = w) k) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin D => f (f u x) y = w),
          ((Finset.univ.filter (fun k : Fin K => H.eval k x = y)).card : ℚ) := by
      have hswap :
          (∑ k : Fin K, indQ (fun k => f (f u x) (H.eval k x) = w) k) =
          ∑ k : Fin K, ∑ y ∈ Finset.univ.filter (fun y : Fin D => f (f u x) y = w),
            indQ (fun y => H.eval k x = y) y := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [indQ]; by_cases h : f (f u x) (H.eval k x) = w
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
          rw [Finset.sum_eq_single (H.eval k x)]
          · simp
          · intro y _ hy
            simp [hy.symm]
          · intro hnot
            exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
          symm; refine Finset.sum_eq_zero fun y hy => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hne : H.eval k x ≠ y := fun heq => h (heq ▸ hy)
          simp [hne]
      rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
      exact sum_indQ_univ_filter (fun k => H.eval k x = y)
    rw [hpart]; have h1u : ∀ y : Fin D,
        ((Finset.univ.filter (fun k : Fin K => H.eval k x = y)).card : ℚ) = (K : ℚ) / (D : ℚ) := by
      intro y; have hnat : (Finset.univ.filter (fun k : Fin K => H.eval k x = y)).card * D = K := H.one_univ x y
      have hq : ((Finset.univ.filter (fun k : Fin K => H.eval k x = y)).card : ℚ) * (D : ℚ) =
          (K : ℚ) := by exact_mod_cast hnat
      exact eq_div_of_mul_eq hD0 hq
    calc (∑ y ∈ Finset.univ.filter (fun y : Fin D => f (f u x) y = w),
            ((Finset.univ.filter (fun k : Fin K => H.eval k x = y)).card : ℚ)) / (K : ℚ)
        = (∑ _y ∈ Finset.univ.filter (fun y : Fin D => f (f u x) y = w), ((K : ℚ) / (D : ℚ))) / (K : ℚ) := by
            congr 1; refine Finset.sum_congr rfl fun y _ => h1u y
      _ = (((Finset.univ.filter (fun y : Fin D => f (f u x) y = w)).card : ℚ) * ((K : ℚ) / (D : ℚ))) / (K : ℚ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((Finset.univ.filter (fun y : Fin D => f (f u x) y = w)).card : ℚ) / (D : ℚ) := by field_simp [hK0, hD0]
      _ = (transMat f hD).mat (f u x) w := by rfl
  have hexp_lhs :
      (∑ k : Fin K, hashSqMat H hD f k u w) / (K : ℚ) =
      (∑ x : Fin D, (∑ k : Fin K, indQ (fun k => f (f u x) (H.eval k x) = w) k) / (K : ℚ)) /
        (D : ℚ) := by
    have h1 : ∀ k : Fin K,
        hashSqMat H hD f k u w =
          (∑ x : Fin D, indQ (fun k => f (f u x) (H.eval k x) = w) k) / (D : ℚ) := by
      intro k; simp only [hashSqMat, transMat, Matrix.of_apply, transCount]; congr 1
      rw [← sum_indQ_univ_filter (fun x : Fin D => hashSqStep f (H.eval k) u x = w)]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [indQ, hashSqStep]; split_ifs <;> simp_all
    simp_rw [h1, ← Finset.sum_div]; rw [Finset.sum_comm, div_right_comm, Finset.sum_div]
  rw [hexp_lhs]; simp_rw [hinner]; have hcollapse :
      (∑ x : Fin D, (transMat f hD).mat (f u x) w) / (D : ℚ) =
      ((transMat f hD).mat * (transMat f hD).mat) u w := by
    rw [Matrix.mul_apply]; have hsplit : (∑ x : Fin D, (transMat f hD).mat (f u x) w) =
        ∑ v : Fin N, (transCount f u v : ℚ) * (transMat f hD).mat v w := by
      have hswap : (∑ x : Fin D, (transMat f hD).mat (f u x) w) =
          ∑ x : Fin D, ∑ v : Fin N, (if f u x = v then (transMat f hD).mat v w else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (f u x)]
        · simp
        · intro v _ hv
          simp [hv.symm]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      simp [transCount, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, Finset.sum_div]; refine Finset.sum_congr rfl fun v _ => ?_
    change ((transCount f u v : ℚ) * (transMat f hD).mat v w) / (D : ℚ) =
      ((transCount f u v : ℚ) / (D : ℚ)) * (transMat f hD).mat v w
    ring
  exact hcollapse

/-- **Nisan Expectation Identity (`hash_sq_expect_eq_mat_sq`):**
Averaging `P_{f_h}` over a pairwise-independent (even 1-universal) hash family recovers `P_f²`
entrywise. -/
theorem hash_sq_expect_eq_mat_sq {N D K : Nat} (H : PairwiseIndepHash D K) (hD : 0 < D)
    (hK : 0 < K) (f : Fin N → Fin D → Fin N) (u w : Fin N) :
    (∑ k : Fin K, hashSqMat H hD f k u w) / (K : ℚ) =
      ((transMat f hD).mat * (transMat f hD).mat) u w :=
  sum_hashSqMat_entry_eq H hD hK f u w

private theorem sum_pair_indQ_eq {N D K : Nat} (H : PairwiseIndepHash D K) (hD : 0 < D)
    (hK : 0 < K) (f : Fin N → Fin D → Fin N) (u w : Fin N) {x x' : Fin D} (hne : x ≠ x') :
    (∑ k : Fin K,
        indQ (fun k => f (f u x) (H.eval k x) = w) k *
          indQ (fun k => f (f u x') (H.eval k x') = w) k) / (K : ℚ) =
      (transMat f hD).mat (f u x) w * (transMat f hD).mat (f u x') w := by
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'; have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  let S₁ := Finset.univ.filter (fun y : Fin D => f (f u x) y = w)
  let S₂ := Finset.univ.filter (fun y' : Fin D => f (f u x') y' = w); have hrewrite :
      (∑ k : Fin K, indQ (fun k => f (f u x) (H.eval k x) = w) k * indQ (fun k => f (f u x') (H.eval k x') = w) k) =
      ∑ p ∈ S₁ ×ˢ S₂,
        ((Finset.univ.filter (fun k : Fin K => H.eval k x = p.1 ∧ H.eval k x' = p.2)).card : ℚ) := by
    have hswap :
        (∑ k : Fin K, indQ (fun k => f (f u x) (H.eval k x) = w) k * indQ (fun k => f (f u x') (H.eval k x') = w) k) =
        ∑ k : Fin K, ∑ p ∈ S₁ ×ˢ S₂,
          indQ (fun p : Fin D × Fin D => H.eval k x = p.1 ∧ H.eval k x' = p.2) p := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [indQ]; by_cases h1 : f (f u x) (H.eval k x) = w <;> by_cases h2 : f (f u x') (H.eval k x') = w
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn => absurd h2 hn), one_mul]
        rw [Finset.sum_eq_single (H.eval k x, H.eval k x')]
        · simp
        · intro p _ hp
          have hne_p : ¬ (H.eval k x = p.1 ∧ H.eval k x' = p.2) := by
            intro ⟨ha, hb⟩; apply hp; exact Prod.ext ha.symm hb.symm
          simp [hne_p]
        · intro hnot
          exact False.elim (hnot (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩))
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
          ite_eq_right_iff.mpr (fun hp => absurd hp h2), mul_zero]
        symm; refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hp
        have hnot : ¬ (H.eval k x = p.1 ∧ H.eval k x' = p.2) := fun ⟨_, hb⟩ => h2 (hb ▸ hp.2)
        simp [hnot]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
          ite_eq_left_iff.mpr (fun hn => absurd h2 hn), zero_mul]
        symm; refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hp
        have hnot : ¬ (H.eval k x = p.1 ∧ H.eval k x' = p.2) := fun ⟨ha, _⟩ => h1 (ha ▸ hp.1)
        simp [hnot]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
          ite_eq_right_iff.mpr (fun hp => absurd hp h2), zero_mul]
        symm; refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hp
        have hnot : ¬ (H.eval k x = p.1 ∧ H.eval k x' = p.2) := fun ⟨ha, _⟩ => h1 (ha ▸ hp.1)
        simp [hnot]
    rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    exact sum_indQ_univ_filter (fun k => H.eval k x = p.1 ∧ H.eval k x' = p.2)
  rw [hrewrite]; have h2u : ∀ p : Fin D × Fin D,
      ((Finset.univ.filter (fun k : Fin K => H.eval k x = p.1 ∧ H.eval k x' = p.2)).card : ℚ) =
        (K : ℚ) / ((D : ℚ) * (D : ℚ)) := by
    intro p; have hnat := H.two_univ x x' hne p.1 p.2
    have hq : ((Finset.univ.filter (fun k : Fin K =>
        H.eval k x = p.1 ∧ H.eval k x' = p.2)).card : ℚ) * ((D : ℚ) * (D : ℚ)) = (K : ℚ) := by
      exact_mod_cast hnat
    exact eq_div_of_mul_eq (mul_ne_zero hD0 hD0) hq
  calc (∑ p ∈ S₁ ×ˢ S₂,
          ((Finset.univ.filter (fun k : Fin K =>
            H.eval k x = p.1 ∧ H.eval k x' = p.2)).card : ℚ)) / (K : ℚ)
      = (∑ _p ∈ S₁ ×ˢ S₂, (K : ℚ) / ((D : ℚ) * (D : ℚ))) / (K : ℚ) := by
          congr 1; refine Finset.sum_congr rfl fun p _ => h2u p
    _ = (((S₁ ×ˢ S₂).card : ℚ) * ((K : ℚ) / ((D : ℚ) * (D : ℚ)))) / (K : ℚ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((S₁.card : ℚ) * (S₂.card : ℚ)) / ((D : ℚ) * (D : ℚ)) := by
          rw [Finset.card_product]; push_cast; field_simp [hK0, hD0]
    _ = ((S₁.card : ℚ) / (D : ℚ)) * ((S₂.card : ℚ) / (D : ℚ)) := by ring
    _ = (transMat f hD).mat (f u x) w * (transMat f hD).mat (f u x') w := rfl

private theorem sum_diag_indQ_eq {N D K : Nat} (H : PairwiseIndepHash D K) (hD : 0 < D)
    (hK : 0 < K) (f : Fin N → Fin D → Fin N) (u w : Fin N) (x : Fin D) :
    (∑ k : Fin K,
        indQ (fun k => f (f u x) (H.eval k x) = w) k *
          indQ (fun k => f (f u x) (H.eval k x) = w) k) / (K : ℚ) =
      (transMat f hD).mat (f u x) w := by
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'; have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsq : ∀ k : Fin K,
      indQ (fun k => f (f u x) (H.eval k x) = w) k *
        indQ (fun k => f (f u x) (H.eval k x) = w) k =
      indQ (fun k => f (f u x) (H.eval k x) = w) k := by
    intro k; dsimp only [indQ]; split_ifs <;> simp
  simp_rw [hsq]; have hpart :
      (∑ k : Fin K, indQ (fun k => f (f u x) (H.eval k x) = w) k) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin D => f (f u x) y = w),
        ((Finset.univ.filter (fun k : Fin K => H.eval k x = y)).card : ℚ) := by
    have hswap :
        (∑ k : Fin K, indQ (fun k => f (f u x) (H.eval k x) = w) k) =
        ∑ k : Fin K, ∑ y ∈ Finset.univ.filter (fun y : Fin D => f (f u x) y = w),
          indQ (fun y => H.eval k x = y) y := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [indQ]; by_cases h : f (f u x) (H.eval k x) = w
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
        rw [Finset.sum_eq_single (H.eval k x)]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]; symm
        refine Finset.sum_eq_zero fun y hy => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hne : H.eval k x ≠ y := fun heq => h (heq ▸ hy)
        simp [hne]
    rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
    exact sum_indQ_univ_filter (fun k => H.eval k x = y)
  rw [hpart]; have h1u : ∀ y : Fin D,
      ((Finset.univ.filter (fun k : Fin K => H.eval k x = y)).card : ℚ) = (K : ℚ) / (D : ℚ) := by
    intro y; have hq : ((Finset.univ.filter (fun k : Fin K => H.eval k x = y)).card : ℚ) * (D : ℚ) =
        (K : ℚ) := by exact_mod_cast H.one_univ x y
    exact eq_div_of_mul_eq hD0 hq
  calc (∑ y ∈ Finset.univ.filter (fun y : Fin D => f (f u x) y = w),
          ((Finset.univ.filter (fun k : Fin K => H.eval k x = y)).card : ℚ)) / (K : ℚ)
      = (∑ _y ∈ Finset.univ.filter (fun y : Fin D => f (f u x) y = w), ((K : ℚ) / (D : ℚ))) / (K : ℚ) := by
          congr 1; refine Finset.sum_congr rfl fun y _ => h1u y
    _ = (((Finset.univ.filter (fun y : Fin D => f (f u x) y = w)).card : ℚ) *
          ((K : ℚ) / (D : ℚ))) / (K : ℚ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (transMat f hD).mat (f u x) w := by dsimp only [transMat, Matrix.of_apply, transCount]; field_simp [hK0, hD0]

/-- **Nisan (1994) Variance Identity & Chebyshev Upper Bound (`hash_sq_var_le`):**
For every pair `(u, w)`, the variance over a pairwise-independent hash family satisfies
`Var_h[P_{f_h}(u, w)] = (1 / D²) ∑_x P_f(f u x, w)(1 - P_f(f u x, w)) ≤ 1 / (4 · D) ≤ 1 / D`. -/
theorem hash_sq_var_le {N D K : Nat} (H : PairwiseIndepHash D K) (hD : 0 < D) (hK : 0 < K)
    (f : Fin N → Fin D → Fin N) (u w : Fin N) :
    (∑ k : Fin K, (hashSqMat H hD f k u w - ((transMat f hD).mat * (transMat f hD).mat) u w) ^ 2) /
        (K : ℚ) ≤
      (1 : ℚ) / (D : ℚ) := by
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'; have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  let μ := ((transMat f hD).mat * (transMat f hD).mat) u w; have hexp := hash_sq_expect_eq_mat_sq H hD hK f u w
  have hsum_exp : ∑ k : Fin K, hashSqMat H hD f k u w = (K : ℚ) * μ := by
    change (∑ k : Fin K, hashSqMat H hD f k u w) / (K : ℚ) = μ at hexp; rw [← hexp]; field_simp [hK0]
  have hvar_expand :
      (∑ k : Fin K, (hashSqMat H hD f k u w - μ) ^ 2) / (K : ℚ) =
      (∑ k : Fin K, (hashSqMat H hD f k u w) ^ 2) / (K : ℚ) - μ ^ 2 := by
    have h1 : ∀ k : Fin K, (hashSqMat H hD f k u w - μ) ^ 2 =
        (hashSqMat H hD f k u w) ^ 2 - 2 * μ * hashSqMat H hD f k u w + μ ^ 2 := fun k => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_exp]
    field_simp [hK0]; ring
  let I : Fin D → Fin K → ℚ := fun x k => indQ (fun k => f (f u x) (H.eval k x) = w) k
  have hP_eq : ∀ k : Fin K, (hashSqMat H hD f k u w) ^ 2 =
      (∑ x : Fin D, ∑ x' : Fin D, I x k * I x' k) / ((D : ℚ) ^ 2) := by
    intro k; have hk : hashSqMat H hD f k u w = (∑ x : Fin D, I x k) / (D : ℚ) := by
      simp only [hashSqMat, transMat, Matrix.of_apply, transCount, I]; congr 1
      rw [← sum_indQ_univ_filter (fun x : Fin D => hashSqStep f (H.eval k) u x = w)]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [indQ, hashSqStep]; split_ifs <;> simp_all
    rw [hk, div_pow, pow_two (∑ x : Fin D, I x k), Finset.sum_mul_sum]
  have h2nd :
      (∑ k : Fin K, (hashSqMat H hD f k u w) ^ 2) / (K : ℚ) =
      (∑ x : Fin D, ∑ x' : Fin D, (∑ k : Fin K, I x k * I x' k) / (K : ℚ)) / ((D : ℚ) ^ 2) := by
    simp_rw [hP_eq, ← Finset.sum_div]; rw [Finset.sum_comm]
    have hswap : (∑ x : Fin D, ∑ k : Fin K, ∑ x' : Fin D, I x k * I x' k) =
        ∑ x : Fin D, ∑ x' : Fin D, ∑ k : Fin K, I x k * I x' k :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hswap, div_right_comm, Finset.sum_div]
  have hpair_eval :
      (∑ x : Fin D, ∑ x' : Fin D, (∑ k : Fin K, I x k * I x' k) / (K : ℚ)) =
      ∑ x : Fin D, ∑ x' : Fin D,
        (transMat f hD).mat (f u x) w * (transMat f hD).mat (f u x') w +
      ∑ x : Fin D, (transMat f hD).mat (f u x) w * (1 - (transMat f hD).mat (f u x) w) := by
    have hsplit_x : ∀ x : Fin D,
        (∑ x' : Fin D, (∑ k : Fin K, I x k * I x' k) / (K : ℚ)) =
        (∑ x' : Fin D, (transMat f hD).mat (f u x) w * (transMat f hD).mat (f u x') w) +
          (transMat f hD).mat (f u x) w * (1 - (transMat f hD).mat (f u x) w) := by
      intro x; have hterm : ∀ x' : Fin D,
          (∑ k : Fin K, I x k * I x' k) / (K : ℚ) =
          (transMat f hD).mat (f u x) w * (transMat f hD).mat (f u x') w +
            (if x' = x then (transMat f hD).mat (f u x) w * (1 - (transMat f hD).mat (f u x) w) else 0) := by
        intro x'; by_cases hx : x' = x
        · subst hx
          rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), sum_diag_indQ_eq H hD hK f u w x']; ring
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hx), add_zero]
          exact sum_pair_indQ_eq H hD hK f u w (Ne.symm hx)
      simp_rw [hterm, Finset.sum_add_distrib]; congr 1; simp
    simp_rw [hsplit_x, Finset.sum_add_distrib]
  have hμ_sq :
      (∑ x : Fin D, ∑ x' : Fin D,
        (transMat f hD).mat (f u x) w * (transMat f hD).mat (f u x') w) / ((D : ℚ) ^ 2) = μ ^ 2 := by
    have hmean_x : (∑ x : Fin D, (transMat f hD).mat (f u x) w) / (D : ℚ) = μ := by
      have hsplit : (∑ x : Fin D, (transMat f hD).mat (f u x) w) =
          ∑ v : Fin N, (transCount f u v : ℚ) * (transMat f hD).mat v w := by
        have hswap : (∑ x : Fin D, (transMat f hD).mat (f u x) w) =
            ∑ x : Fin D, ∑ v : Fin N, (if f u x = v then (transMat f hD).mat v w else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (f u x)]
          · simp
          · intro v _ hv; simp [hv.symm]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
        simp [transCount, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      rw [hsplit, Finset.sum_div]; change ∑ v : Fin N, ((transCount f u v : ℚ) * (transMat f hD).mat v w) / (D : ℚ) =
        ((transMat f hD).mat * (transMat f hD).mat) u w
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun v _ => ?_
      change ((transCount f u v : ℚ) * (transMat f hD).mat v w) / (D : ℚ) =
        ((transCount f u v : ℚ) / (D : ℚ)) * (transMat f hD).mat v w
      ring
    rw [← Finset.sum_mul_sum, ← pow_two, ← div_pow, hmean_x]
  rw [hvar_expand, h2nd, hpair_eval, add_div]; rw [hμ_sq, add_sub_cancel_left]; have hterm_le : ∀ x : Fin D,
      (transMat f hD).mat (f u x) w * (1 - (transMat f hD).mat (f u x) w) ≤ 1 := fun x => by
    have h0 := (transMat f hD).nonneg (f u x) w; have h1 := (transMat f hD).le_one (f u x) w; nlinarith
  calc (∑ x : Fin D, (transMat f hD).mat (f u x) w * (1 - (transMat f hD).mat (f u x) w)) /
          (D : ℚ) ^ 2
      ≤ (∑ _x : Fin D, (1 : ℚ)) / (D : ℚ) ^ 2 :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hterm_le x) (by positivity)
    _ = (D : ℚ) / (D : ℚ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = 1 / (D : ℚ) := by rw [pow_two]; field_simp [hD0]

/-- **Existence of a Good Hash Function (`exists_good_nisan_hash`):**
Whenever `0 < N`, `0 < D`, `0 < K`, `0 < δ`, and `2 · N⁴ ≤ D · δ²`, at least half of all keys in
`H` satisfy both `|P_{f_h}(u, w) - P_f²(u, w)| ≤ δ / N` for all `(u, w)` and
`‖P_{f_h} - P_f²‖_∞ ≤ δ`. -/
theorem exists_good_nisan_hash {N D K : Nat} (H : PairwiseIndepHash D K) (hN : 0 < N)
    (hD : 0 < D) (hK : 0 < K) (f : Fin N → Fin D → Fin N) (δ : ℚ) (hδ : 0 < δ)
    (hD_ge : 2 * (N : ℚ) ^ 4 ≤ (D : ℚ) * δ ^ 2) :
    ∃ k : Fin K,
      (∀ u w : Fin N,
        |hashSqMat H hD f k u w - ((transMat f hD).mat * (transMat f hD).mat) u w| ≤
          δ / (N : ℚ)) ∧
      rowL1Norm (hashSqMat H hD f k - (transMat f hD).mat * (transMat f hD).mat) ≤ δ := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'; let P2 := (transMat f hD).mat * (transMat f hD).mat
  let Bad : Fin N → Fin N → Finset (Fin K) := fun u w =>
    Finset.univ.filter (fun k : Fin K => δ / (N : ℚ) < |hashSqMat H hD f k u w - P2 u w|)
  have hbad_entry : ∀ u w : Fin N,
      ((Bad u w).card : ℚ) ≤ (K : ℚ) * (N : ℚ) ^ 2 / ((D : ℚ) * δ ^ 2) := by
    intro u w; have hthr_pos : 0 < (δ / (N : ℚ)) ^ 2 := (by positivity)
    have hcheb : ((Bad u w).card : ℚ) * (δ / (N : ℚ)) ^ 2 ≤
        ∑ k : Fin K, (hashSqMat H hD f k u w - P2 u w) ^ 2 := by
      calc ((Bad u w).card : ℚ) * (δ / (N : ℚ)) ^ 2
          = ∑ _k ∈ Bad u w, (δ / (N : ℚ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Bad u w, (hashSqMat H hD f k u w - P2 u w) ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hlt : δ / (N : ℚ) < |hashSqMat H hD f k u w - P2 u w| := hk
            have hle : (δ / (N : ℚ)) ^ 2 ≤ |hashSqMat H hD f k u w - P2 u w| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlt.le 2
            simpa [sq_abs] using hle
        _ ≤ ∑ k : Fin K, (hashSqMat H hD f k u w - P2 u w) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hvar := hash_sq_var_le H hD hK f u w
    have hsum_le : ∑ k : Fin K, (hashSqMat H hD f k u w - P2 u w) ^ 2 ≤ (K : ℚ) / (D : ℚ) := by
      calc ∑ k : Fin K, (hashSqMat H hD f k u w - P2 u w) ^ 2
          = ((∑ k : Fin K, (hashSqMat H hD f k u w - P2 u w) ^ 2) / (K : ℚ)) * (K : ℚ) := by field_simp [hK0]
        _ ≤ ((1 : ℚ) / (D : ℚ)) * (K : ℚ) := mul_le_mul_of_nonneg_right hvar (by positivity)
        _ = (K : ℚ) / (D : ℚ) := by ring
    have hcomb : ((Bad u w).card : ℚ) * (δ / (N : ℚ)) ^ 2 ≤ (K : ℚ) / (D : ℚ) := le_trans hcheb hsum_le
    have hdiv := (le_div_iff₀ hthr_pos).mpr hcomb; rw [div_pow] at hdiv
    calc ((Bad u w).card : ℚ)
        ≤ (K : ℚ) / (D : ℚ) / (δ ^ 2 / (N : ℚ) ^ 2) := hdiv
      _ = (K : ℚ) * (N : ℚ) ^ 2 / ((D : ℚ) * δ ^ 2) := by field_simp [hD0, hδ.ne', hN0]
  let BadAll : Finset (Fin K) := Finset.univ.biUnion fun p : Fin N × Fin N => Bad p.1 p.2
  have hcard_union : (BadAll.card : ℚ) ≤ (K : ℚ) / 2 := by
    have hcard_nat : BadAll.card ≤ ∑ p : Fin N × Fin N, (Bad p.1 p.2).card := Finset.card_biUnion_le
    have hsum_q : (BadAll.card : ℚ) ≤ ∑ p : Fin N × Fin N, ((Bad p.1 p.2).card : ℚ) := (by exact_mod_cast hcard_nat)
    have hbound : ∑ p : Fin N × Fin N, ((Bad p.1 p.2).card : ℚ) ≤
        ((N : ℚ) ^ 2) * ((K : ℚ) * (N : ℚ) ^ 2 / ((D : ℚ) * δ ^ 2)) := by
      calc ∑ p : Fin N × Fin N, ((Bad p.1 p.2).card : ℚ)
          ≤ ∑ _p : Fin N × Fin N, ((K : ℚ) * (N : ℚ) ^ 2 / ((D : ℚ) * δ ^ 2)) :=
              Finset.sum_le_sum fun p _ => hbad_entry p.1 p.2
        _ = ((Finset.univ : Finset (Fin N × Fin N)).card : ℚ) *
              ((K : ℚ) * (N : ℚ) ^ 2 / ((D : ℚ) * δ ^ 2)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((N : ℚ) ^ 2) * ((K : ℚ) * (N : ℚ) ^ 2 / ((D : ℚ) * δ ^ 2)) := by
              simp [Fintype.card_prod, Fintype.card_fin, pow_two]
    have hle_half : ((N : ℚ) ^ 2) * ((K : ℚ) * (N : ℚ) ^ 2 / ((D : ℚ) * δ ^ 2)) ≤ (K : ℚ) / 2 := by
      rw [show ((N : ℚ) ^ 2) * ((K : ℚ) * (N : ℚ) ^ 2 / ((D : ℚ) * δ ^ 2)) =
        (K : ℚ) * (N : ℚ) ^ 4 / ((D : ℚ) * δ ^ 2) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [show (0 : ℚ) < (K : ℚ) by positivity]
    exact le_trans (le_trans hsum_q hbound) hle_half
  have hlt_K : BadAll.card < K := by
    have hK_pos : (0 : ℚ) < (K : ℚ) := by positivity
    have hlt_q : (BadAll.card : ℚ) < (K : ℚ) := lt_of_le_of_lt hcard_union (by linarith); exact_mod_cast hlt_q
  have hne_good : (Finset.univ \ BadAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hsub : Finset.univ ⊆ BadAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : (Finset.univ : Finset (Fin K)).card ≤ BadAll.card := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨k, hk⟩ := hne_good; have hnot_bad : k ∉ BadAll := (Finset.mem_sdiff.mp hk).2
  have hentry : ∀ u w : Fin N, |hashSqMat H hD f k u w - P2 u w| ≤ δ / (N : ℚ) := by
    intro u w; by_contra hgt; apply hnot_bad; refine Finset.mem_biUnion.mpr ⟨(u, w), Finset.mem_univ _, ?_⟩
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]; exact lt_of_not_ge hgt
  refine ⟨k, hentry, ?_⟩
  exact rowL1Norm_le_of_entry_le hN hδ.le fun u w => by simpa [Matrix.sub_apply] using hentry u w

/-! ## Section 3: Matrix-Free Streaming Tester and Total Computable `findGoodHash` -/

/-- Exact integer numerator `∑ x y, [f (f u x) y = w]` for `D² · (P_f²)(u, w)`, computed
without allocating an `N × N` intermediate matrix. -/
def sqWalkCount {N D : Nat} (f : Fin N → Fin D → Fin N) (u w : Fin N) : Nat :=
  (List.finRange D).foldl
    (fun acc x => acc + (List.finRange D).foldl (fun acc2 y => if f (f u x) y = w then acc2 + 1 else acc2) 0) 0

/-- Exact integer numerator `∑ x, [f (f u x) (h x) = w]` for `D · P_{f_h}(u, w)`. -/
def hashWalkCount {N D : Nat} (f : Fin N → Fin D → Fin N) (h : Fin D → Fin D)
    (u w : Fin N) : Nat :=
  (List.finRange D).foldl
    (fun acc x => if f (f u x) (h x) = w then acc + 1 else acc) 0

private theorem foldl_add_list {α : Type} (l : List α) (g : α → Nat) :
    ∀ init : Nat, l.foldl (fun acc a => acc + g a) init = init + (l.map g).sum := by
  induction l with
  | nil => intro init; simp
  | cons a tl ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih (init + g a), Nat.add_assoc]

private theorem sum_finRange_eq_univ {α : Type} [Fintype α] [DecidableEq α] (l : List α)
    (hnd : l.Nodup) (g : α → Nat) (hall : ∀ a : α, a ∈ l) :
    (l.map g).sum = ∑ a : α, g a := by
  have heq : l.toFinset = Finset.univ := (by ext a; simp [hall a]); rw [← heq, List.sum_toFinset _ hnd]

private theorem sum_ite_one_zero_eq {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ a : α, (if p a then 1 else 0)) = (Finset.univ.filter p).card := by
  rw [Finset.sum_boole, Nat.cast_id]

private theorem hashWalkCount_eq_transCount {N D : Nat} (f : Fin N → Fin D → Fin N)
    (h : Fin D → Fin D) (u w : Fin N) :
    hashWalkCount f h u w = transCount (hashSqStep f h) u w := by
  unfold hashWalkCount transCount hashSqStep; have hf :
      (fun acc (x : Fin D) => if f (f u x) (h x) = w then acc + 1 else acc) =
      (fun acc (x : Fin D) => acc + if f (f u x) (h x) = w then 1 else 0) := by
    funext acc x; by_cases hp : f (f u x) (h x) = w
    · rw [ite_pos_eq hp, ite_pos_eq hp]
    · rw [ite_neg_eq hp, ite_neg_eq hp, Nat.add_zero]
  rw [hf, foldl_add_list, Nat.zero_add,
    sum_finRange_eq_univ (List.finRange D) (List.nodup_finRange D) _ List.mem_finRange]
  convert sum_ite_one_zero_eq (fun x : Fin D => f (f u x) (h x) = w)

private theorem sqWalkCount_eq_sum_transCount {N D : Nat} (f : Fin N → Fin D → Fin N)
    (u w : Fin N) :
    sqWalkCount f u w = ∑ v : Fin N, transCount f u v * transCount f v w := by
  unfold sqWalkCount; have hinner : ∀ x : Fin D,
      (List.finRange D).foldl (fun acc2 y => if f (f u x) y = w then acc2 + 1 else acc2) 0 =
        transCount f (f u x) w := by
    intro x; have hf :
        (fun acc2 (y : Fin D) => if f (f u x) y = w then acc2 + 1 else acc2) =
        (fun acc2 (y : Fin D) => acc2 + if f (f u x) y = w then 1 else 0) := by
      funext acc2 y; by_cases hp : f (f u x) y = w
      · rw [ite_pos_eq hp, ite_pos_eq hp]
      · rw [ite_neg_eq hp, ite_neg_eq hp, Nat.add_zero]
    rw [hf, foldl_add_list, Nat.zero_add,
      sum_finRange_eq_univ (List.finRange D) (List.nodup_finRange D) _ List.mem_finRange]
    exact sum_ite_one_zero_eq (fun y => f (f u x) y = w)
  simp_rw [hinner]
  rw [foldl_add_list, Nat.zero_add, sum_finRange_eq_univ (List.finRange D) (List.nodup_finRange D) _ List.mem_finRange]
  have hswap : (∑ x : Fin D, transCount f (f u x) w) =
      ∑ x : Fin D, ∑ v : Fin N, (if f u x = v then transCount f v w else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (f u x)]
    · simp
    · intro v _ hv; simp [hv.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
  have hsplit : ∀ x : Fin D, (if f u x = v then transCount f v w else 0) =
      (if f u x = v then 1 else 0) * transCount f v w := fun x => by
    split_ifs <;> omega
  simp_rw [hsplit, ← Finset.sum_mul]; rw [sum_ite_one_zero_eq]; rfl

/-- Entrywise integer error `|D · hashWalkCount - sqWalkCount|` equal to `D² · |P_{f_h}(u,w) - P_f²(u,w)|`. -/
def sqEntryErrNat {N D : Nat} (f : Fin N → Fin D → Fin N) (h : Fin D → Fin D)
    (u w : Fin N) : Nat :=
  Int.natAbs ((hashWalkCount f h u w : Int) * (D : Int) - (sqWalkCount f u w : Int))

/-- Row-wise `L₁` integer error `∑ w, |D · hashWalkCount - sqWalkCount|`. -/
def streamingRowErrNat {N D : Nat} (f : Fin N → Fin D → Fin N) (h : Fin D → Fin D)
    (u : Fin N) : Nat :=
  (List.finRange N).foldl (fun acc w => acc + sqEntryErrNat f h u w) 0

/-- Maximum row-wise `L₁` integer error over `u : Fin N`. -/
def streamingMaxRowErrNat {N D : Nat} (f : Fin N → Fin D → Fin N) (h : Fin D → Fin D) : Nat :=
  (List.finRange N).foldl (fun acc u => max acc (streamingRowErrNat f h u)) 0

/-- Computable matrix-free check verifying `‖P_{f_h} - P_f²‖_∞ ≤ 1 / deltaDen`. -/
def isGoodHash {N D : Nat} (f : Fin N → Fin D → Fin N) (deltaDen : Nat)
    (h : Fin D → Fin D) : Bool :=
  decide (streamingMaxRowErrNat f h * deltaDen ≤ D * D)

private theorem foldl_max_nat_fn_le_iff {α : Type} (l : List α) (g : α → Nat) (init c : Nat) :
    l.foldl (fun acc a => max acc (g a)) init ≤ c ↔ init ≤ c ∧ ∀ a ∈ l, g a ≤ c := by
  induction l generalizing init with
  | nil => simp
  | cons x rest ih =>
      dsimp only [List.foldl_cons]; rw [ih (max init (g x)), Nat.max_le]; constructor
      · rintro ⟨⟨hi, hx⟩, hall⟩
        exact ⟨hi, fun a ha => by rcases List.mem_cons.mp ha with rfl | hr; exact hx; exact hall a hr⟩
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall x List.mem_cons_self⟩, fun a ha => hall a (List.mem_cons_of_mem x ha)⟩

private theorem streamingRowErrNat_eq_rat {N D : Nat} (hD : 0 < D) (f : Fin N → Fin D → Fin N)
    (h : Fin D → Fin D) (u : Fin N) :
    (streamingRowErrNat f h u : ℚ) =
      ((D : ℚ) ^ 2) * rowAbsSum ((transMat (hashSqStep f h) hD).mat - (transMat f hD).mat * (transMat f hD).mat) u := by
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hrow : streamingRowErrNat f h u = ∑ w : Fin N, sqEntryErrNat f h u w := by
    unfold streamingRowErrNat
    rw [foldl_add_list, Nat.zero_add,
      sum_finRange_eq_univ (List.finRange N) (List.nodup_finRange N) _ List.mem_finRange]
  rw [hrow]; push_cast; unfold rowAbsSum; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  have hentry :
      ((transMat (hashSqStep f h) hD).mat - (transMat f hD).mat * (transMat f hD).mat) u w =
      ((hashWalkCount f h u w : ℚ) * (D : ℚ) - (sqWalkCount f u w : ℚ)) / (D : ℚ) ^ 2 := by
    rw [Matrix.sub_apply, Matrix.mul_apply]; simp only [transMat, Matrix.of_apply]
    rw [hashWalkCount_eq_transCount, sqWalkCount_eq_sum_transCount]; push_cast
    have hsum : (∑ v : Fin N, ((transCount f u v : ℚ) / (D : ℚ)) * ((transCount f v w : ℚ) / (D : ℚ))) =
        (∑ v : Fin N, (transCount f u v : ℚ) * (transCount f v w : ℚ)) / (D : ℚ) ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_two]; ring
    rw [hsum]; rw [pow_two]; field_simp [hD0]
  rw [hentry, abs_div, abs_of_nonneg (by positivity : 0 ≤ (D : ℚ) ^ 2)]; have hcast_abs :
      ((sqEntryErrNat f h u w : Nat) : ℚ) =
        |(hashWalkCount f h u w : ℚ) * (D : ℚ) - (sqWalkCount f u w : ℚ)| := by
    dsimp only [sqEntryErrNat]
    have hq : ((Int.natAbs ((hashWalkCount f h u w : Int) * (D : Int) - (sqWalkCount f u w : Int)) : Nat) : ℚ) =
        ((|(hashWalkCount f h u w : Int) * (D : Int) - (sqWalkCount f u w : Int)| : Int) : ℚ) :=
      congrArg (Int.cast : Int → ℚ) (Int.natCast_natAbs _)
    rw [hq, Int.cast_abs]; push_cast; rfl
  rw [hcast_abs]; field_simp [hD0]

/-- Exact equivalence between the pure-integer streaming check `isGoodHash f deltaDen h = true`
and `‖P_{f_h} - P_f²‖_∞ ≤ 1 / deltaDen`. -/
theorem isGoodHash_iff_rowL1Norm_le {N D : Nat} (hD : 0 < D) (f : Fin N → Fin D → Fin N)
    {deltaDen : Nat} (hd : 0 < deltaDen) (h : Fin D → Fin D) :
    isGoodHash f deltaDen h = true ↔
      rowL1Norm ((transMat (hashSqStep f h) hD).mat - (transMat f hD).mat * (transMat f hD).mat) ≤
        (1 : ℚ) / (deltaDen : ℚ) := by
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'; have hd0 : (deltaDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold isGoodHash; rw [decide_eq_true_eq, rowL1Norm_le_iff]; have hfold :
      (streamingMaxRowErrNat f h * deltaDen ≤ D * D) ↔
      (∀ u : Fin N, streamingRowErrNat f h u * deltaDen ≤ D * D) := by
    have hle_dd : streamingMaxRowErrNat f h * deltaDen ≤ D * D ↔
        streamingMaxRowErrNat f h ≤ (D * D) / deltaDen := by
      exact (Nat.le_div_iff_mul_le hd).symm
    have hfold' : streamingMaxRowErrNat f h ≤ (D * D) / deltaDen ↔
        0 ≤ (D * D) / deltaDen ∧ ∀ u : Fin N, streamingRowErrNat f h u ≤ (D * D) / deltaDen := by
      unfold streamingMaxRowErrNat; rw [foldl_max_nat_fn_le_iff]
      exact ⟨fun ⟨h0, hall⟩ => ⟨h0, fun u => hall u (List.mem_finRange u)⟩, fun ⟨h0, hall⟩ => ⟨h0, fun u _ => hall u⟩⟩
    rw [hle_dd, hfold']; constructor
    · rintro ⟨_, hall⟩ u
      exact (Nat.le_div_iff_mul_le hd).mp (hall u)
    · intro hall
      refine ⟨Nat.zero_le _, fun u => (Nat.le_div_iff_mul_le hd).mpr (hall u)⟩
  rw [hfold]; constructor
  · intro hall
    refine ⟨by positivity, fun u => ?_⟩
    have hq : ((streamingRowErrNat f h u : ℚ) * (deltaDen : ℚ)) ≤ (D : ℚ) ^ 2 := by
      have : streamingRowErrNat f h u * deltaDen ≤ D * D := hall u; exact_mod_cast (by simpa [pow_two] using this)
    rw [streamingRowErrNat_eq_rat hD f h u] at hq; have hD2 : 0 < (D : ℚ) ^ 2 := (by positivity)
    have hq2 : rowAbsSum ((transMat (hashSqStep f h) hD).mat -
        (transMat f hD).mat * (transMat f hD).mat) u * (deltaDen : ℚ) ≤ 1 := by
      have hmul : (D : ℚ) ^ 2 * (rowAbsSum ((transMat (hashSqStep f h) hD).mat -
          (transMat f hD).mat * (transMat f hD).mat) u * (deltaDen : ℚ)) ≤ (D : ℚ) ^ 2 * 1 := by
        linarith
      exact le_of_mul_le_mul_left hmul hD2
    exact (le_div_iff₀ (by positivity : (0 : ℚ) < (deltaDen : ℚ))).mpr (by linarith)
  · rintro ⟨_, hall⟩ u
    have hq := hall u
    have hmul : rowAbsSum ((transMat (hashSqStep f h) hD).mat -
        (transMat f hD).mat * (transMat f hD).mat) u * (deltaDen : ℚ) ≤ 1 :=
      (le_div_iff₀ (by positivity : (0 : ℚ) < (deltaDen : ℚ))).mp hq
    have hq2 : (D : ℚ) ^ 2 * rowAbsSum ((transMat (hashSqStep f h) hD).mat -
        (transMat f hD).mat * (transMat f hD).mat) u * (deltaDen : ℚ) ≤ (D : ℚ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (D : ℚ) ^ 2); linarith
    rw [← streamingRowErrNat_eq_rat hD f h u] at hq2
    have hnat : ((streamingRowErrNat f h u * deltaDen : Nat) : ℚ) ≤ ((D * D : Nat) : ℚ) := by
      push_cast; simpa [pow_two] using hq2
    exact_mod_cast hnat

/-- Total computable deterministic search returning the first key `k : Fin K` in `H` satisfying
`isGoodHash f deltaDen (H.eval k) = true` (defaulting to `⟨0, hK⟩` when vacuously empty). -/
def findGoodHash {N D K : Nat} (H : PairwiseIndepHash D K) (hK : 0 < K)
    (f : Fin N → Fin D → Fin N) (deltaDen : Nat) : Fin K :=
  ((List.finRange K).find? (fun k => isGoodHash f deltaDen (H.eval k))).getD ⟨0, hK⟩

/-- **Total Soundness of `findGoodHash` (`findGoodHash_spec`):**
Whenever `0 < N`, `0 < D`, `0 < K`, `0 < deltaDen`, and `2 · N⁴ · deltaDen² ≤ D`,
`findGoodHash H hK f deltaDen` deterministically returns a key `k*` satisfying
`‖P_{f_{k*}} - P_f²‖_∞ ≤ 1 / deltaDen`. -/
theorem findGoodHash_spec {N D K : Nat} (H : PairwiseIndepHash D K) (hN : 0 < N)
    (hD : 0 < D) (hK : 0 < K) (f : Fin N → Fin D → Fin N) {deltaDen : Nat} (hd : 0 < deltaDen)
    (hD_ge : 2 * N ^ 4 * deltaDen ^ 2 ≤ D) :
    rowL1Norm ((transMat (hashSqStep f (H.eval (findGoodHash H hK f deltaDen))) hD).mat -
      (transMat f hD).mat * (transMat f hD).mat) ≤ (1 : ℚ) / (deltaDen : ℚ) := by
  have hd0 : (deltaDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hD_q : 2 * (N : ℚ) ^ 4 ≤ (D : ℚ) * ((1 : ℚ) / (deltaDen : ℚ)) ^ 2 := by
    have hnat_q : 2 * (N : ℚ) ^ 4 * (deltaDen : ℚ) ^ 2 ≤ (D : ℚ) := by exact_mod_cast hD_ge
    rw [div_pow, one_pow, mul_div_assoc', le_div_iff₀ (by positivity)]; simpa [mul_assoc] using hnat_q
  obtain ⟨k0, _, hk0⟩ := exists_good_nisan_hash H hN hD hK f ((1 : ℚ) / (deltaDen : ℚ))
    (by positivity) hD_q
  have hgood0 : isGoodHash f deltaDen (H.eval k0) = true := (isGoodHash_iff_rowL1Norm_le hD f hd (H.eval k0)).mpr hk0
  unfold findGoodHash; cases hfind : (List.finRange K).find? (fun k => isGoodHash f deltaDen (H.eval k)) with
  | none => exfalso; have hfalse := List.find?_eq_none.mp hfind k0 (List.mem_finRange k0); exact absurd hgood0 hfalse
  | some k =>
      have hgood : isGoodHash f deltaDen (H.eval k) = true :=
        List.find?_some (p := fun k => isGoodHash f deltaDen (H.eval k)) hfind
      exact (isGoodHash_iff_rowL1Norm_le hD f hd (H.eval k)).mp hgood

/-- Specialization of `findGoodHash` to the explicit `3r`-bit Toeplitz family `toeplitzPairwiseIndep r`. -/
def findGoodToeplitzHash {N : Nat} (r : Nat) (f : Fin N → Fin (2 ^ r) → Fin N)
    (deltaDen : Nat) : Fin (2 ^ (3 * r)) :=
  findGoodHash (toeplitzPairwiseIndep r) (Nat.pow_pos (by decide)) f deltaDen

/-- Soundness of `findGoodToeplitzHash`: whenever `0 < N`, `0 < deltaDen`, and
`2 · N⁴ · deltaDen² ≤ 2^r`, `findGoodToeplitzHash r f deltaDen` achieves `‖P_{f_h} - P_f²‖_∞ ≤ 1 / deltaDen`. -/
theorem findGoodToeplitzHash_spec {N : Nat} (r : Nat) (hN : 0 < N)
    (f : Fin N → Fin (2 ^ r) → Fin N) {deltaDen : Nat} (hd : 0 < deltaDen) (hD_ge : 2 * N ^ 4 * deltaDen ^ 2 ≤ 2 ^ r) :
    rowL1Norm ((transMat (hashSqStep f ((toeplitzPairwiseIndep r).eval
      (findGoodToeplitzHash r f deltaDen))) (Nat.pow_pos (by decide))).mat -
      (transMat f (Nat.pow_pos (by decide))).mat *
        (transMat f (Nat.pow_pos (by decide))).mat) ≤ (1 : ℚ) / (deltaDen : ℚ) :=
  findGoodHash_spec (toeplitzPairwiseIndep r) hN (Nat.pow_pos (by decide))
    (Nat.pow_pos (by decide)) f hd hD_ge

/-! ## Section 5: Recursive `k`-Level Nisan (1994) Simulator & Bounded-Stack Traversal -/

/-- Evaluates the `d`-level Toeplitz hash tree over 1-coin transition `step1` padded to
`D = 2^r` (`d = keys.length`), starting from level-0 transition `padStep1 step1`. -/
def evalHashTree {N : Nat} (r : Nat) (step1 : Fin N → Bool → Fin N) :
    List Nat → Fin N → Fin (2 ^ r) → Fin N
  | [], u, x => padStep1 step1 u x.val
  | k :: rest, u, x =>
      hashSqStep (evalHashTree r step1 rest)
        (fun y => ⟨toeplitzHashNat r k y.val, toeplitzHashNat_lt r k y.val⟩) u x

/-- Equivalent level-indexed transition `f_i` driven by hash-key schedule `keyFn : Nat → Nat`. -/
def evalFLevel {N : Nat} (r : Nat) (step1 : Fin N → Bool → Fin N) (keyFn : Nat → Nat) :
    Nat → Fin N → Fin (2 ^ r) → Fin N
  | 0, u, x => padStep1 step1 u x.val
  | i + 1, u, x =>
      hashSqStep (evalFLevel r step1 keyFn i)
        (fun y => ⟨toeplitzHashNat r (keyFn i) y.val, toeplitzHashNat_lt r (keyFn i) y.val⟩) u x

/-- Sequentially selects `i` Toeplitz hash keys `[k_{i-1}, …, k₀]` using `findGoodToeplitzHash`
with relative error denominator `deltaDen`. -/
def nisanKeyList {N : Nat} (r deltaDen : Nat) (step1 : Fin N → Bool → Fin N) : Nat → List Nat
  | 0 => []
  | i + 1 =>
      let prev := nisanKeyList r deltaDen step1 i
      (findGoodToeplitzHash r (evalHashTree r step1 prev) deltaDen).val :: prev

/-- Length of `nisanKeyList r deltaDen step1 i` equals `i`. -/
@[simp] theorem nisanKeyList_length {N : Nat} (r deltaDen : Nat) (step1 : Fin N → Bool → Fin N) :
    ∀ i : Nat, (nisanKeyList r deltaDen step1 i).length = i
  | 0 => rfl
  | i + 1 => by simp [nisanKeyList, nisanKeyList_length r deltaDen step1 i]

/-- Key `j` selected at recursion level `j` (`j < i`) sits at index `i - 1 - j` of
`nisanKeyList r deltaDen step1 i`. -/
theorem nisanKeyList_getD {N : Nat} (r deltaDen : Nat) (step1 : Fin N → Bool → Fin N)
    (keyFn : Nat → Nat)
    (hkey : ∀ j : Nat,
      keyFn j = (findGoodToeplitzHash r (evalHashTree r step1
        (nisanKeyList r deltaDen step1 j)) deltaDen).val) :
    ∀ (i j : Nat), j < i → (nisanKeyList r deltaDen step1 i).getD (i - 1 - j) 0 = keyFn j
  | 0, _, hj => by omega
  | i + 1, j, hj => by
      dsimp only [nisanKeyList]; by_cases hji : j = i
      · subst hji; simp only [Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero]; exact (hkey j).symm
      · have hlt : j < i := by omega
        have hpos : (i + 1) - 1 - j = (i - 1 - j) + 1 := (by omega); rw [hpos, List.getD_cons_succ]
        exact nisanKeyList_getD r deltaDen step1 keyFn hkey i j hlt

/-- `evalHashTree` on `nisanKeyList … i` matches `evalFLevel` at level `i`. -/
theorem evalHashTree_nisanKeyList_eq_evalFLevel {N : Nat} (r deltaDen : Nat)
    (step1 : Fin N → Bool → Fin N) :
    ∀ i : Nat,
      evalHashTree r step1 (nisanKeyList r deltaDen step1 i) =
        evalFLevel r step1
          (fun j => (findGoodToeplitzHash r (evalHashTree r step1 (nisanKeyList r deltaDen step1 j)) deltaDen).val) i
  | 0 => rfl
  | i + 1 => by
      dsimp only [nisanKeyList, evalHashTree, evalFLevel]
      exact congrArg (hashSqStep · _) (evalHashTree_nisanKeyList_eq_evalFLevel r deltaDen step1 i)

/-- `findGoodToeplitzHash` returns a key bounded by `2 ^ (3 * r)`. -/
theorem findGoodToeplitzHash_val_lt {N : Nat} (r : Nat) (f : Fin N → Fin (2 ^ r) → Fin N)
    (deltaDen : Nat) : (findGoodToeplitzHash r f deltaDen).val < 2 ^ (3 * r) :=
  (findGoodToeplitzHash r f deltaDen).isLt

/-- Count of seeds `x : Fin (2 ^ r)` for which `evalHashTree` lands in `acc`. -/
def nisanAcceptSeedCount {N : Nat} (r k : Nat) (step1 : Fin N → Bool → Fin N)
    (u0 : Fin N) (acc : Fin N → Bool) : Nat :=
  let keys := nisanKeyList r (6 * 2 ^ k) step1 k; (List.finRange (2 ^ r)).foldl
    (fun cnt x => if acc (evalHashTree r step1 keys u0 x) then cnt + 1 else cnt) 0

/-- Estimated acceptance probability computed by the `k`-level Nisan (1994) simulator. -/
def nisanEstProb {N : Nat} (r k : Nat) (step1 : Fin N → Bool → Fin N)
    (u0 : Fin N) (acc : Fin N → Bool) : ℚ :=
  (nisanAcceptSeedCount r k step1 u0 acc : ℚ) / (2 ^ r : ℚ)

/-- Deterministic Boolean decision output (`estProb > 1 / 2`) of the Nisan (1994) simulator. -/
def nisanSCSim {N : Nat} (r k : Nat) (step1 : Fin N → Bool → Fin N)
    (u0 : Fin N) (acc : Fin N → Bool) : Bool :=
  decide (2 ^ r < 2 * nisanAcceptSeedCount r k step1 u0 acc)

private theorem foldl_count_eq_filter_card {α : Type} [Fintype α] [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (hall : ∀ a : α, a ∈ l) (p : α → Bool) :
    l.foldl (fun cnt a => if p a = true then cnt + 1 else cnt) 0 =
      (Finset.univ.filter (fun a : α => p a = true)).card := by
  have hfold : ∀ init : Nat, ∀ ls : List α,
      ls.foldl (fun cnt a => if p a = true then cnt + 1 else cnt) init =
        init + (ls.map fun a => if p a = true then 1 else 0).sum := by
    intro init ls; induction ls generalizing init with
    | nil => simp
    | cons a tl ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]; by_cases ha : p a = true <;> simp [ha, ih]; omega
  rw [hfold 0 l, Nat.zero_add]; have hto : l.toFinset = Finset.univ := (by ext a; simp [hall a])
  rw [← List.sum_toFinset _ hnd, hto]; simp only [Finset.sum_boole, Nat.cast_id]

/-- `nisanEstProb` equals the exact row sum of `transMat (evalHashTree … keys)` over `acc`. -/
theorem nisanEstProb_eq_mat_sum {N : Nat} (r k : Nat) (step1 : Fin N → Bool → Fin N)
    (u0 : Fin N) (acc : Fin N → Bool) :
    nisanEstProb r k step1 u0 acc =
      ∑ v ∈ Finset.univ.filter (fun v : Fin N => acc v = true),
        (transMat (evalHashTree r step1 (nisanKeyList r (6 * 2 ^ k) step1 k)) (Nat.pow_pos (by decide))).mat u0 v := by
  let f := evalHashTree r step1 (nisanKeyList r (6 * 2 ^ k) step1 k); have hD : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hcnt : nisanAcceptSeedCount r k step1 u0 acc =
      (Finset.univ.filter (fun x : Fin (2 ^ r) => acc (f u0 x) = true)).card :=
    foldl_count_eq_filter_card (List.finRange (2 ^ r)) (List.nodup_finRange _)
      List.mem_finRange (fun x => acc (f u0 x))
  have hsum1 := transMat_pow_sum_subset_eq f hD u0 1 (Finset.univ.filter (fun v : Fin N => acc v = true))
  rw [pow_one, show ((2 ^ r : Nat) : ℚ) ^ (1 : Nat) = (2 ^ r : ℚ) from by simp] at hsum1
  have hwalk1 : ∀ xs : Fin 1 → Fin (2 ^ r), walkStep f u0 1 xs = f u0 (xs ⟨0, by decide⟩) := fun _ => rfl
  have hbij : (Finset.univ.filter (fun xs : Fin 1 → Fin (2 ^ r) =>
        walkStep f u0 1 xs ∈ Finset.univ.filter (fun v : Fin N => acc v = true))).card =
      (Finset.univ.filter (fun x : Fin (2 ^ r) => acc (f u0 x) = true)).card := by
    refine Finset.card_bij (fun xs _ => xs ⟨0, by decide⟩)
      (fun xs hxs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxs ⊢; simpa [hwalk1 xs] using hxs)
      (fun a _ b _ hab => funext fun i => by rw [show i = ⟨0, by decide⟩ from Fin.ext (by omega)]; exact hab)
      (fun x hx => ⟨fun _ => x, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simpa [hwalk1 (fun _ => x)] using hx, rfl⟩)
  unfold nisanEstProb; rw [hcnt, hsum1, hbij]

/-- **Core Simulator Approximation Theorem (`nisan_est_error_lt_one_sixth`):**
Whenever `0 < N` and `2 · N⁴ · (6 · 2^k)² ≤ 2^r`, `nisanEstProb` approximates the `2^k`-step
acceptance probability of `step1` within strictly less than `1 / 6`. -/
theorem nisan_est_error_lt_one_sixth {N : Nat} (hN : 0 < N) (r k : Nat)
    (step1 : Fin N → Bool → Fin N) (u0 : Fin N) (acc : Fin N → Bool) (hD_ge : 2 * N ^ 4 * (6 * 2 ^ k) ^ 2 ≤ 2 ^ r) :
    |nisanEstProb r k step1 u0 acc - walkAcceptProb step1 u0 (2 ^ k) acc| < (1 : ℚ) / 6 := by
  have hD : 0 < 2 ^ r := Nat.pow_pos (by decide); have hr : 1 ≤ r := by
    by_contra h0; obtain rfl : r = 0 := by omega
    have hN4 : 1 ≤ N ^ 4 := Nat.pow_pos hN; have h2k : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    have h6 : 36 ≤ (6 * 2 ^ k) ^ 2 := by rw [pow_two]; nlinarith
    have hle1 : 2 * N ^ 4 * (6 * 2 ^ k) ^ 2 ≤ 1 := (by simpa using hD_ge); nlinarith
  have hhd : 0 < 6 * 2 ^ k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  let M : Nat → StochMat N := fun i => transMat (evalHashTree r step1 (nisanKeyList r (6 * 2 ^ k) step1 i)) hD
  let M0 : StochMat N := transMat (fun u (x : Fin (2 ^ r)) => padStep1 step1 u x.val) hD
  have herr := nisan_subset_accept_error_le M0 M rfl ((1 : ℚ) / ((6 * 2 ^ k : Nat) : ℚ)) (by positivity) k
    (fun i _ => findGoodToeplitzHash_spec r hN _ hhd hD_ge) (Finset.univ.filter fun v : Fin N => acc v = true) u0
  rw [nisanEstProb_eq_mat_sum, walkAcceptProb_eq_mat_sum,
    show (transMat (boolStepToFin2 step1) (by decide)).mat = M0.mat from (transMat_padStep1_eq hr step1).symm]
  have hlt_bound : ((2 ^ k - 1 : Nat) : ℚ) * ((1 : ℚ) / ((6 * 2 ^ k : Nat) : ℚ)) < (1 : ℚ) / 6 := by
    have h2k : (2 : ℚ) ^ k ≠ 0 := (by positivity); push_cast
    calc ((2 ^ k - 1 : Nat) : ℚ) * (1 / (6 * (2 : ℚ) ^ k))
        < (2 : ℚ) ^ k * (1 / (6 * (2 : ℚ) ^ k)) :=
          mul_lt_mul_of_pos_right (by exact_mod_cast Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) (by positivity)
      _ = 1 / 6 := by field_simp [h2k]
  exact lt_of_le_of_lt herr hlt_bound

/-- **Nisan (1994) `SC` Decision Theorem (`nisan_sc_sim_correct`):**
Assuming every walk halts in an absorbing state by step `T ≤ 2 ^ k` and `2 · N⁴ · (6 · 2^k)² ≤ 2^r`:
- If `walkAcceptProb step1 u0 T acc ≥ 2 / 3`, then `nisanSCSim r k step1 u0 acc = true`.
- If `walkAcceptProb step1 u0 T acc ≤ 1 / 3`, then `nisanSCSim r k step1 u0 acc = false`. -/
theorem nisan_sc_sim_correct {N : Nat} (hN : 0 < N) (r k T : Nat)
    (step1 : Fin N → Bool → Fin N) (u0 : Fin N) (isHalted acc : Fin N → Bool)
    (habs : ∀ w : Fin N, isHalted w = true → ∀ b : Bool, step1 w b = w) (hle : T ≤ 2 ^ k)
    (hhalted : ∀ xs : Fin T → Fin 2, isHalted (walkStep (boolStepToFin2 step1) u0 T xs) = true)
    (hD_ge : 2 * N ^ 4 * (6 * 2 ^ k) ^ 2 ≤ 2 ^ r) :
    ((2 : ℚ) / 3 ≤ walkAcceptProb step1 u0 T acc → nisanSCSim r k step1 u0 acc = true) ∧
    (walkAcceptProb step1 u0 T acc ≤ (1 : ℚ) / 3 → nisanSCSim r k step1 u0 acc = false) := by
  have herr := nisan_est_error_lt_one_sixth hN r k step1 u0 acc hD_ge
  rw [walkAcceptProb_absorbing_eq step1 u0 isHalted acc habs hle hhalted] at herr
  have hD : (0 : ℚ) < (2 ^ r : ℚ) := (by positivity); constructor
  · intro hhi; have hgt : (1 : ℚ) / 2 < nisanEstProb r k step1 u0 acc := by linarith [(abs_sub_lt_iff.mp herr).2]
    unfold nisanEstProb at hgt; have hmul : (2 ^ r : ℚ) < 2 * (nisanAcceptSeedCount r k step1 u0 acc : ℚ) := by
      have := (lt_div_iff₀ hD).mp hgt; linarith
    exact decide_eq_true (by exact_mod_cast (by simpa using hmul :
      ((2 ^ r : Nat) : ℚ) < ((2 * nisanAcceptSeedCount r k step1 u0 acc : Nat) : ℚ)))
  · intro hlo; have hlt : nisanEstProb r k step1 u0 acc < (1 : ℚ) / 2 := by linarith [(abs_sub_lt_iff.mp herr).1]
    unfold nisanEstProb at hlt; have hmul : 2 * (nisanAcceptSeedCount r k step1 u0 acc : ℚ) < (2 ^ r : ℚ) := by
      have := (div_lt_iff₀ hD).mp hlt; linarith
    have hq : 2 * nisanAcceptSeedCount r k step1 u0 acc < 2 ^ r := by
      exact_mod_cast (by simpa using hmul :
        ((2 * nisanAcceptSeedCount r k step1 u0 acc : Nat) : ℚ) < ((2 ^ r : Nat) : ℚ))
    exact decide_eq_false (by omega)

/-- Denotational continuation value of stack `stk` applied to current state `u`. -/
def evalStackVal {N : Nat} (r : Nat) (step1 : Fin N → Bool → Fin N) (keyFn : Nat → Nat)
    (u : Fin N) : List (Nat × Fin (2 ^ r)) → Fin N
  | [] => u
  | (l, x) :: rest => evalStackVal r step1 keyFn (evalFLevel r step1 keyFn l u x) rest

/-- Single iterative stack-machine step eliminating one `(l, x)` frame using `0` heap
recursion and strictly bounded stack depth. -/
def evalStackStep {N : Nat} (r : Nat) (step1 : Fin N → Bool → Fin N) (keyFn : Nat → Nat) :
    Fin N × List (Nat × Fin (2 ^ r)) → Fin N × List (Nat × Fin (2 ^ r))
  | (u, []) => (u, [])
  | (u, (0, x) :: rest) => (padStep1 step1 u x.val, rest)
  | (u, (l + 1, x) :: rest) =>
      let hx : Fin (2 ^ r) := ⟨toeplitzHashNat r (keyFn l) x.val, toeplitzHashNat_lt r (keyFn l) x.val⟩
      (u, (l, x) :: (l, hx) :: rest)

/-- `evalStackStep` preserves `evalStackVal`. -/
theorem evalStackStep_preserves {N : Nat} (r : Nat) (step1 : Fin N → Bool → Fin N)
    (keyFn : Nat → Nat) : ∀ st : Fin N × List (Nat × Fin (2 ^ r)),
    evalStackVal r step1 keyFn (evalStackStep r step1 keyFn st).1 (evalStackStep r step1 keyFn st).2 =
      evalStackVal r step1 keyFn st.1 st.2
  | (_, []) | (_, (0, _) :: _) | (_, (_ + 1, _) :: _) => rfl

/-- Exact step potential `∑_{(l, _)} (2^(l + 1) - 1)` counting remaining `evalStackStep` moves. -/
def evalStackPot {r : Nat} : List (Nat × Fin (2 ^ r)) → Nat
  | [] => 0
  | (l, _) :: rest => (2 ^ (l + 1) - 1) + evalStackPot rest

/-- `evalStackPot` is `0` iff the stack is empty. -/
theorem evalStackPot_eq_zero_iff {r : Nat} : ∀ stk : List (Nat × Fin (2 ^ r)), evalStackPot stk = 0 ↔ stk = []
  | [] => by simp [evalStackPot]
  | (l, _) :: rest => by
      have h2 : 2 ≤ 2 ^ (l + 1) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ l + 1))
      simp only [evalStackPot, reduceCtorEq, iff_false]; omega

/-- Every non-empty `evalStackStep` decrements `evalStackPot` by `1`. -/
theorem evalStackStep_pot {N : Nat} (r : Nat) (step1 : Fin N → Bool → Fin N)
    (keyFn : Nat → Nat) {u : Fin N} {stk : List (Nat × Fin (2 ^ r))} (hne : stk ≠ []) :
    evalStackPot (evalStackStep r step1 keyFn (u, stk)).2 = evalStackPot stk - 1 := by
  rcases stk with _ | ⟨⟨_ | l, x⟩, rest⟩
  · exact absurd rfl hne
  · simp [evalStackStep, evalStackPot]
  · have hpow : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hge : 1 ≤ 2 ^ (l + 1) := Nat.pow_pos (by decide); dsimp only [evalStackStep, evalStackPot]; omega

/-- Strictly increasing upper-bounded tail predicate for stack levels. -/
def StrictlyIncLevels (lo hi : Nat) : List Nat → Prop
  | [] => lo ≤ hi
  | a :: tl => lo < a ∧ StrictlyIncLevels a hi tl

/-- `StrictlyIncLevels lo hi ls` implies `lo ≤ hi` and all elements `≤ hi`. -/
theorem strictlyIncLevels_le_hi :
    ∀ {lo hi : Nat} {ls : List Nat}, StrictlyIncLevels lo hi ls → lo ≤ hi ∧ ∀ z ∈ ls, z ≤ hi
  | _, _, [], h => ⟨h, fun _ hz => by cases hz⟩
  | _, hi, _ :: _, ⟨_, htl⟩ => by
      obtain ⟨ha, hall⟩ := strictlyIncLevels_le_hi htl
      exact ⟨by omega, fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ ha) (hall z)⟩

/-- Length bound for `StrictlyIncLevels lo hi ls`: `ls.length ≤ hi - lo`. -/
theorem strictlyIncLevels_length_le :
    ∀ {lo hi : Nat} {ls : List Nat}, StrictlyIncLevels lo hi ls → ls.length ≤ hi - lo
  | _, _, [], _ => Nat.zero_le _
  | _, _, _ :: _, ⟨_, htl⟩ => by
      have := strictlyIncLevels_length_le htl; have := (strictlyIncLevels_le_hi htl).1
      simp only [List.length_cons]; omega

/-- Admissible stack-level shape invariant preserving `≤ hi + 2` frames across `evalStackStep`. -/
def ValidLvlStk (hi : Nat) : List Nat → Prop
  | [] => True
  | [a] => a ≤ hi
  | a :: b :: tl => a ≤ b ∧ StrictlyIncLevels b hi tl

/-- Every valid level stack of max level `hi` has at most `hi + 2` frames. -/
theorem validLvlStk_length_le {hi : Nat} : ∀ {ls : List Nat}, ValidLvlStk hi ls → ls.length ≤ hi + 2
  | [], _ | [_], _ => by simp
  | _ :: _ :: _, ⟨_, hinc⟩ => by have := strictlyIncLevels_length_le hinc; simp only [List.length_cons]; omega

/-- `ValidLvlStk` is preserved by `evalStackStep`, and guarantees all frame levels are `≤ hi`. -/
theorem evalStackStep_validLvlStk {N : Nat} (r : Nat) (step1 : Fin N → Bool → Fin N)
    (keyFn : Nat → Nat) (hi : Nat) {u : Fin N} {stk : List (Nat × Fin (2 ^ r))}
    (hv : ValidLvlStk hi (stk.map Prod.fst)) :
    ValidLvlStk hi ((evalStackStep r step1 keyFn (u, stk)).2.map Prod.fst) ∧ (∀ p ∈ stk, p.1 ≤ hi) := by
  have hall : ∀ p ∈ stk, p.1 ≤ hi := by
    intro p hp; have hmem : p.1 ∈ stk.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩; cases hls : stk.map Prod.fst with
    | nil => rw [hls] at hmem; cases hmem
    | cons a tl =>
        rw [hls] at hmem hv; cases tl with
        | nil => rcases List.mem_singleton.mp hmem with rfl; exact hv
        | cons b rest =>
            have hab : a ≤ b := hv.1; obtain ⟨hb_hi, hrest⟩ := strictlyIncLevels_le_hi hv.2
            rcases List.mem_cons.mp hmem with rfl | h2
            · omega
            · rcases List.mem_cons.mp h2 with rfl | h3; exact hb_hi; exact hrest p.1 h3
  refine ⟨?_, hall⟩
  rcases stk with _ | ⟨⟨_ | l, x⟩, rest⟩
  · simp [evalStackStep, ValidLvlStk]
  · cases rest with
    | nil => simp [evalStackStep, ValidLvlStk]
    | cons _ tl2 =>
        cases tl2 with
        | nil => simp only [evalStackStep, List.map_cons, List.map_nil, ValidLvlStk] at hv ⊢
                 exact (strictlyIncLevels_le_hi hv.2).1
        | cons _ _ => simp only [evalStackStep, List.map_cons, ValidLvlStk] at hv ⊢; exact ⟨hv.2.1.le, hv.2.2⟩
  · cases rest with
    | nil =>
        have hl1 : l + 1 ≤ hi := hv; simp only [evalStackStep, List.map_cons, List.map_nil, ValidLvlStk]
        exact ⟨le_rfl, Nat.le_of_succ_le hl1⟩
    | cons hd2 tl2 =>
        have hl1 : l + 1 ≤ hd2.1 := hv.1; simp only [evalStackStep, List.map_cons, ValidLvlStk] at hv ⊢
        exact ⟨le_rfl, ⟨Nat.lt_of_succ_le hl1, hv.2⟩⟩

/-- Iterating `evalStackStep` `2^(lvl + 1) - 1` times from `(u, [(lvl, x)])` terminates with
`(evalFLevel r step1 keyFn lvl u x, [])`. -/
theorem evalStackStep_iter_eq {N : Nat} (r : Nat) (step1 : Fin N → Bool → Fin N)
    (keyFn : Nat → Nat) (lvl : Nat) (u : Fin N) (x : Fin (2 ^ r)) :
    (evalStackStep r step1 keyFn)^[2 ^ (lvl + 1) - 1] (u, [(lvl, x)]) =
      (evalFLevel r step1 keyFn lvl u x, []) := by
  have hgen : ∀ (t : Nat) (st : Fin N × List (Nat × Fin (2 ^ r))), evalStackPot st.2 = t →
      (evalStackStep r step1 keyFn)^[t] st = (evalStackVal r step1 keyFn st.1 st.2, []) := by
    intro t; induction t with
    | zero => intro ⟨u', stk'⟩ hpot; rw [(evalStackPot_eq_zero_iff stk').mp hpot]; rfl
    | succ t ih =>
        intro ⟨u', stk'⟩ hpot; have hne : stk' ≠ [] := fun h => by rw [h] at hpot; simp [evalStackPot] at hpot
        rw [Function.iterate_succ_apply, ih _ (by rw [evalStackStep_pot r step1 keyFn hne, hpot]; omega),
          evalStackStep_preserves]
  exact hgen _ (u, [(lvl, x)]) (by simp [evalStackPot])

open PNP.VLVNLSecondOrder
open PNP.ParisWilkieAC0FregeIndependence (Word)

/-! ## Section 6: Arithmetic/Encoding Compiler Combinators -/

/-- Structured `SCMachine` compiler combinator or invariant `xorSumPrefix`. -/
def xorSumPrefix (n : Nat) (g : Fin n → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => xorSumPrefix n g k + (if hk : k < n then if g ⟨k, hk⟩ then 1 else 0 else 0)

private theorem xorSumPrefix_succ_shift (n : Nat) (g : Fin (n + 1) → Bool) :
    ∀ k ≤ n, xorSumPrefix (n + 1) g (k + 1) =
      (if g 0 then 1 else 0) + xorSumPrefix n (fun i => g i.succ) k
  | 0, _ => by simp [xorSumPrefix]; rfl
  | k + 1, hk => by
      have ih := xorSumPrefix_succ_shift n g k (by omega); change xorSumPrefix (n + 1) g (k + 1) +
          (if hk' : k + 1 < n + 1 then if g ⟨k + 1, hk'⟩ then 1 else 0 else 0) =
        (if g 0 then 1 else 0) +
          (xorSumPrefix n (fun i => g i.succ) k + if hk' : k < n then if g ⟨k + 1, by omega⟩ then 1 else 0 else 0)
      rw [ih]; simp only [show k + 1 < n + 1 by omega, show k < n by omega, ↓reduceDIte]; omega

/-- Structured `SCMachine` compiler combinator or invariant `xorSumPrefix_eq_xorSum`. -/
theorem xorSumPrefix_eq_xorSum : ∀ (n : Nat) (g : Fin n → Bool),
    xorSumPrefix n g n % 2 = if xorSum n g then 1 else 0
  | 0, _ => rfl
  | n + 1, g => by
      rw [xorSumPrefix_succ_shift n g n le_rfl]; have ih := xorSumPrefix_eq_xorSum n (fun i => g i.succ)
      dsimp only [xorSum]; have hmod := Nat.add_mod (if g 0 then 1 else 0)
        (xorSumPrefix n (fun i => g i.succ) n) 2
      rw [ih] at hmod; rw [hmod]
      by_cases h0 : g 0 = true <;> by_cases h1 : xorSum n (fun i => g i.succ) = true <;> simp [h0, h1]

/-- Structured `SCMachine` compiler combinator or invariant `bitsPrefix`. -/
def bitsPrefix (n : Nat) (f : Fin n → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => bitsPrefix n f k + (if hk : k < n then if f ⟨k, hk⟩ then 2 ^ k else 0 else 0)

private theorem bitsPrefix_succ_shift (n : Nat) (f : Fin (n + 1) → Bool) :
    ∀ k ≤ n, bitsPrefix (n + 1) f (k + 1) =
      (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + 2 * bitsPrefix n (fun i => f i.succ) k
  | 0, _ => by simp [bitsPrefix]; rfl
  | k + 1, hk => by
      have ih := bitsPrefix_succ_shift n f k (by omega)
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := (by rw [Nat.pow_succ, Nat.mul_comm]); change bitsPrefix (n + 1) f (k + 1) +
          (if hk' : k + 1 < n + 1 then if f ⟨k + 1, hk'⟩ then 2 ^ (k + 1) else 0 else 0) =
        (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
          2 * (bitsPrefix n (fun i => f i.succ) k + if hk' : k < n then if f ⟨k + 1, by omega⟩ then 2 ^ k else 0 else 0)
      rw [ih]; simp only [show k + 1 < n + 1 by omega, show k < n by omega, ↓reduceDIte]
      by_cases hfk : f ⟨k + 1, by omega⟩ = true <;> simp [hfk, hp]; omega

/-- Structured `SCMachine` compiler combinator or invariant `bitsPrefix_eq_bitsToNat`. -/
theorem bitsPrefix_eq_bitsToNat : ∀ (n : Nat) (f : Fin n → Bool),
    bitsPrefix n f n = bitsToNat n f
  | 0, _ => rfl
  | n + 1, f => by rw [bitsPrefix_succ_shift n f n le_rfl, bitsPrefix_eq_bitsToNat n (fun i => f i.succ)]; rfl

/-- Structured `SCMachine` compiler combinator or invariant `encodeCfgPrefix`. -/
def encodeCfgPrefix (B r pc : Nat) (regs : Nat → Nat) : Nat → Nat
  | 0 => pc
  | j + 1 => encodeCfgPrefix B r pc regs j * B + (regs (r - 1 - j) % B)

private theorem encodeCfgPrefix_spec (B r pc : Nat) (regs : Nat → Nat) :
    ∀ m ≤ r, encodeCfgPrefix B r pc regs m * B ^ (r - m) + encodeRegs B (r - m) regs = encodeCfg B r pc regs
  | 0, _ => rfl
  | m + 1, hm => by
      have ih := encodeCfgPrefix_spec B r pc regs m (by omega); have hsplit : r - m = (r - (m + 1)) + 1 := (by omega)
      have hidx : r - 1 - m = r - (m + 1) := (by omega); dsimp only [encodeCfgPrefix]
      rw [← ih, hsplit, encodeRegs, Nat.pow_succ, Nat.mul_comm (B ^ (r - (m + 1))) B, hidx]; ring

/-- Structured `SCMachine` compiler combinator or invariant `encodeCfgPrefix_eq`. -/
theorem encodeCfgPrefix_eq (B r pc : Nat) (regs : Nat → Nat) :
    encodeCfgPrefix B r pc regs r = encodeCfg B r pc regs := by
  have h := encodeCfgPrefix_spec B r pc regs r le_rfl; simpa [Nat.sub_self, encodeRegs] using h

/-- Structured `SCMachine` compiler combinator or invariant `encodeCfgPrefix_le`. -/
theorem encodeCfgPrefix_le (B : Nat) (hB : 0 < B) (r pc : Nat) (regs : Nat → Nat) :
    ∀ m ≤ r, encodeCfgPrefix B r pc regs m ≤ encodeCfg B r pc regs := by
  intro m hm; have hsp := encodeCfgPrefix_spec B r pc regs m hm; have hpos : 1 ≤ B ^ (r - m) := Nat.pow_pos hB
  nlinarith

/-- Structured `SCMachine` compiler combinator or invariant `mod_regBound_dvd_eq`. -/
theorem mod_regBound_dvd_eq {e1 e2 n v : Nat} (hle : e1 ≤ e2) :
    (v % lsRegBound e2 n) % lsRegBound e1 n = v % lsRegBound e1 n :=
  Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow (n + 2) hle)

/-- Structured `SCMachine` compiler combinator or invariant `scMulPow`. -/
def scMulPow (rRes rBase e : Nat) : SCBlock :=
  .seq (scDet (.setConst rRes 1)) (scForRange e fun _ => scDet (.mul rRes rRes rBase))

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_mulPow`. -/
theorem scBlock_valid_mulPow {r off lim rRes rBase e : Nat} (h0 : 1 ≤ r)
    (h1 : rRes < r) (h2 : rBase < r) (hExit : off + (scMulPow rRes rBase e).len < lim) :
    (scMulPow rRes rBase e).Valid r off lim := by
  have hlen : (scMulPow rRes rBase e).len =
      (scDet (.setConst rRes 1)).len + (scForRange e fun _ => scDet (.mul rRes rRes rBase)).len := rfl
  have hp := scBlock_len_pos (scForRange e fun _ => scDet (.mul rRes rRes rBase))
  refine scBlock_valid_seq (scBlock_valid_det (by
      simp only [LSInstr.valid, h1, Bool.and_eq_true, decide_eq_true_eq, true_and]
      dsimp [scDet, SCBlock.len] at hlen; omega))
    (scBlock_valid_forRange h0 e _ (fun _ _ o l ho =>
      scBlock_valid_det (by
        simp only [LSInstr.valid, h1, h2, Bool.and_eq_true, decide_eq_true_eq, true_and]
        dsimp [scDet, SCBlock.len] at ho; exact ho)) _ _
      (by rw [hlen] at hExit; omega))

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_mulPow`. -/
theorem scReaches_mulPow {M : SCMachine} {x : Word} {off rRes rBase e : Nat}
    (hr1 : rRes < M.numRegs) (_hr2 : rBase < M.numRegs) (hne : rRes ≠ rBase)
    (hFits : SCFits M.prog off (scMulPow rRes rBase e)) (hExit : off + (scMulPow rRes rBase e).len < M.prog.length)
    (s : SCState) (hpc : s.pc = off) (hB1 : 1 < lsRegBound M.spaceExp x.length)
    (hbnd : s.regs rBase ^ e < lsRegBound M.spaceExp x.length) :
    SCReachesBounded M x s (fun s' =>
      s'.pc = off + (scMulPow rRes rBase e).len ∧
      s'.regs = updateReg M.numRegs (lsRegBound M.spaceExp x.length) s.regs rRes (s.regs rBase ^ e) ∧
      s'.keys = s.keys ∧ s'.stk = s.stk) (1 + (e * 2 + 1)) := by
  let B := lsRegBound M.spaceExp x.length; have h1_len : (scDet (.setConst rRes 1)).len = 1 := rfl
  have hlen : (scMulPow rRes rBase e).len = 1 + (scForRange e fun _ => scDet (.mul rRes rRes rBase)).len := rfl
  rw [hlen] at hExit; have hp := scBlock_len_pos (scForRange e fun _ => scDet (.mul rRes rRes rBase))
  have h1_lt : off + 1 < M.prog.length := by omega
  refine scReaches_seq_block (fun hf => scReaches_detAtom hf s hpc) (fun hf s1 hs1 => ?_) hFits
  dsimp only [lsExecInstr] at hs1; simp only [h1_lt, ↓reduceIte] at hs1
  have hb := scReaches_forRange (M := M) (x := x) e (fun _ => scDet (.mul rRes rRes rBase))
    (fun i regs keys stk => regs = updateReg M.numRegs B s.regs rRes (s.regs rBase ^ i) ∧ keys = s.keys ∧ stk = s.stk) 1
    (fun i hi o si hfi hExi hpci ⟨hri, hki, hsi⟩ => by
      dsimp [scDet, SCBlock.len] at hExi; refine scReaches_mono (scReaches_detAtom hfi si hpci) le_rfl fun sf hsf => ?_
      dsimp only [lsExecInstr] at hsf; simp only [hExi, ↓reduceIte] at hsf; subst hsf
      have hi_lt : s.regs rBase ^ i < B := by
        cases hrz : s.regs rBase with
        | zero => cases i with | zero => simpa using hB1 | succ _ => simpa using Nat.zero_lt_of_lt hB1
        | succ k =>
            rw [hrz] at hbnd; exact lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.succ_pos k) (Nat.le_of_lt hi)) hbnd
      have hm_lt : s.regs rBase ^ i * s.regs rBase < B := by
        cases hrz : s.regs rBase with
        | zero => simpa using Nat.zero_lt_of_lt hB1
        | succ k =>
            rw [hrz] at hbnd; rw [← Nat.pow_succ]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.succ_pos k) hi) hbnd
      refine ⟨rfl, ?_, hki, hsi⟩
      funext j; dsimp only; rw [hri]; by_cases hj : j = rRes
      · subst hj; dsimp only [B] at hi_lt hm_lt ⊢
        have hm2 : s.regs rBase ^ (i + 1) < B := by rw [Nat.pow_succ]; exact hm_lt
        rw [updateReg_same hr1, updateReg_same hr1, updateReg_ne hne.symm,
          Nat.mod_eq_of_lt hi_lt, ← Nat.pow_succ, Nat.mod_eq_of_lt hm2,
          updateReg_same hr1, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; exact hm_lt)]
      · rw [updateReg_ne hj, updateReg_ne hj, updateReg_ne hj])
    (off + 1) s1 (by rw [← h1_len]; exact hf) (by omega) (by rw [hs1]) ⟨by rw [hs1]; rfl, by rw [hs1], by rw [hs1]⟩
  exact scReaches_mono hb le_rfl fun sf ⟨hpcf, hrf, hkf, hsf⟩ => ⟨by rw [hlen]; omega, hrf, hkf, hsf⟩

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_seqList`. -/
theorem scReaches_seqList {M : SCMachine} {x : Word} : ∀ (bs : List SCBlock) (off : Nat)
    (P : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop) (B : List Nat), bs.length = B.length →
    (∀ i (hi : i < bs.length), ∀ (b : SCBlock), bs[i] = b → ∀ o, SCFits M.prog o b →
      o + b.len < M.prog.length → ∀ s, P i s.regs s.keys s.stk → s.pc = o →
      SCReachesBounded M x s (fun s' => s'.pc = o + b.len ∧ P (i + 1) s'.regs s'.keys s'.stk) (B.getD i 0)) →
    ∀ s, SCFits M.prog off (scSeqList bs) → off + (scSeqList bs).len < M.prog.length →
    P 0 s.regs s.keys s.stk → s.pc = off →
    SCReachesBounded M x s (fun s' => s'.pc = off + (scSeqList bs).len ∧ P bs.length s'.regs s'.keys s'.stk)
      (B.sum + bs.length + 1)
  | [], off, P, [], _, _, s, hf, hEx, hP, hpc =>
      scReaches_mono (scReaches_skip hf hEx s hpc) (by simp) fun s' hs => by subst hs; exact ⟨rfl, hP⟩
  | [b], off, P, [bB], _, hStep, s, hf, hEx, hP, hpc =>
      scReaches_mono (hStep 0 (by simp) b rfl off hf hEx s hP hpc) (by simp; omega) fun s' h => h
  | b1 :: b2 :: bs, off, P, bB :: Bs, hlen, hStep, s, hf, hEx, hP, hpc => by
      have hsc : scSeqList (b1 :: b2 :: bs) = .seq b1 (scSeqList (b2 :: bs)) := rfl
      have hlen1 : (scSeqList (b1 :: b2 :: bs)).len = b1.len + (scSeqList (b2 :: bs)).len := rfl
      have hp2 := scBlock_len_pos (scSeqList (b2 :: bs)); have hrec := scReaches_seq_block
        (fun hf1 => hStep 0 (by simp) b1 rfl off hf1 (by rw [hlen1] at hEx; omega) s hP hpc)
        (fun hf2 s1 ⟨hpc1, hP1⟩ =>
          scReaches_seqList (b2 :: bs) (off + b1.len) (fun i => P (i + 1)) Bs (by simp at hlen; exact hlen)
            (fun i hi bx hbx o hfb hExb si hPi hpci =>
              hStep (i + 1) (by simp at hi ⊢; omega) bx (by simpa using hbx) o hfb hExb si hPi hpci)
            s1 hf2 (by rw [hlen1] at hEx; omega) hP1 hpc1)
        (by rwa [← hsc])
      exact scReaches_mono hrec (by simp [List.sum_cons]; omega) fun s' ⟨hpc', hPf⟩ =>
        ⟨by rw [hlen1]; omega, by simpa using hPf⟩
  | _ :: _, _, _, [], hlen, _, _, _, _, _, _ => by simp at hlen
  | [], _, _, _ :: _, hlen, _, _, _, _, _, _ => by simp at hlen

private theorem scReaches_detUpd {M : SCMachine} {x : Word} {off d v : Nat} {mk : Nat → LSInstr}
    (hFits : SCFits M.prog off (scDet mk)) (s : SCState) (hpc : s.pc = off)
    (heq : lsExecInstr M.prog.length M.numRegs (lsRegBound M.spaceExp x.length) x off s.regs (mk (off + 1)) =
      (off + 1, updateReg M.numRegs (lsRegBound M.spaceExp x.length) s.regs d v))
    (hd : d < M.numRegs) (hv : v < lsRegBound M.spaceExp x.length) :
    SCReachesBounded M x s (fun s' => s'.pc = off + 1 ∧
      s'.regs d = v ∧ (∀ j, j ≠ d → s'.regs j = s.regs j) ∧
      s'.keys = s.keys ∧ s'.stk = s.stk) 1 := by
  refine scReaches_mono (scReaches_detAtom hFits s hpc) le_rfl fun s' hs' => ?_
  dsimp only at hs'; rw [heq] at hs'; subst hs'; dsimp only
  exact ⟨rfl, by rw [updateReg_same hd, Nat.mod_eq_of_lt hv], fun j hj => updateReg_ne hj _, rfl, rfl⟩

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_detSetConst`. -/
theorem scReaches_detSetConst {M : SCMachine} {x : Word} {off d v : Nat}
    (hf : SCFits M.prog off (scDet (.setConst d v))) (hx : off + 1 < M.prog.length) (s : SCState) (hp : s.pc = off)
    (hd : d < M.numRegs) (hv : v < lsRegBound M.spaceExp x.length) :
    SCReachesBounded M x s (fun s' => s'.pc = off + 1 ∧ s'.regs d = v ∧
      (∀ j, j ≠ d → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 1 :=
  scReaches_detUpd hf s hp (by dsimp [lsExecInstr]; simp [hx]) hd hv

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_detSetLen`. -/
theorem scReaches_detSetLen {M : SCMachine} {x : Word} {off d : Nat}
    (hf : SCFits M.prog off (scDet (.setLen d))) (hx : off + 1 < M.prog.length) (s : SCState) (hp : s.pc = off)
    (hd : d < M.numRegs) (hv : x.length < lsRegBound M.spaceExp x.length) :
    SCReachesBounded M x s (fun s' => s'.pc = off + 1 ∧ s'.regs d = x.length ∧
      (∀ j, j ≠ d → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 1 :=
  scReaches_detUpd hf s hp (by dsimp [lsExecInstr]; simp [hx]) hd hv

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_detCopy`. -/
theorem scReaches_detCopy {M : SCMachine} {x : Word} {off d src : Nat}
    (hf : SCFits M.prog off (scDet (.copy d src))) (hx : off + 1 < M.prog.length) (s : SCState) (hp : s.pc = off)
    (hd : d < M.numRegs) (hv : s.regs src < lsRegBound M.spaceExp x.length) :
    SCReachesBounded M x s (fun s' => s'.pc = off + 1 ∧ s'.regs d = s.regs src ∧
      (∀ j, j ≠ d → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 1 :=
  scReaches_detUpd hf s hp (by dsimp [lsExecInstr]; simp [hx]) hd hv

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_detInc`. -/
theorem scReaches_detInc {M : SCMachine} {x : Word} {off d : Nat}
    (hf : SCFits M.prog off (scDet (.inc d))) (hx : off + 1 < M.prog.length) (s : SCState) (hp : s.pc = off)
    (hd : d < M.numRegs) (hv : s.regs d + 1 < lsRegBound M.spaceExp x.length) :
    SCReachesBounded M x s (fun s' => s'.pc = off + 1 ∧ s'.regs d = s.regs d + 1 ∧
      (∀ j, j ≠ d → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 1 :=
  scReaches_detUpd hf s hp (by dsimp [lsExecInstr]; simp [hx]) hd hv

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_detDec`. -/
theorem scReaches_detDec {M : SCMachine} {x : Word} {off d : Nat}
    (hf : SCFits M.prog off (scDet (.dec d))) (hx : off + 1 < M.prog.length) (s : SCState) (hp : s.pc = off)
    (hd : d < M.numRegs) (hv : s.regs d - 1 < lsRegBound M.spaceExp x.length) :
    SCReachesBounded M x s (fun s' => s'.pc = off + 1 ∧ s'.regs d = s.regs d - 1 ∧
      (∀ j, j ≠ d → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 1 :=
  scReaches_detUpd hf s hp (by dsimp [lsExecInstr]; simp [hx]) hd hv

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_detAdd`. -/
theorem scReaches_detAdd {M : SCMachine} {x : Word} {off d a b : Nat}
    (hf : SCFits M.prog off (scDet (.add d a b))) (hx : off + 1 < M.prog.length) (s : SCState) (hp : s.pc = off)
    (hd : d < M.numRegs) (hv : s.regs a + s.regs b < lsRegBound M.spaceExp x.length) :
    SCReachesBounded M x s (fun s' => s'.pc = off + 1 ∧ s'.regs d = s.regs a + s.regs b ∧
      (∀ j, j ≠ d → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 1 :=
  scReaches_detUpd hf s hp (by dsimp [lsExecInstr]; simp [hx]) hd hv

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_detMul`. -/
theorem scReaches_detMul {M : SCMachine} {x : Word} {off d a b : Nat}
    (hf : SCFits M.prog off (scDet (.mul d a b))) (hx : off + 1 < M.prog.length) (s : SCState) (hp : s.pc = off)
    (hd : d < M.numRegs) (hv : s.regs a * s.regs b < lsRegBound M.spaceExp x.length) :
    SCReachesBounded M x s (fun s' => s'.pc = off + 1 ∧ s'.regs d = s.regs a * s.regs b ∧
      (∀ j, j ≠ d → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 1 :=
  scReaches_detUpd hf s hp (by dsimp [lsExecInstr]; simp [hx]) hd hv

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_detDivMod`. -/
theorem scReaches_detDivMod {M : SCMachine} {x : Word} {off q rm a b : Nat}
    (hf : SCFits M.prog off (scDet (.divMod q rm a b))) (hx : off + 1 < M.prog.length)
    (s : SCState) (hp : s.pc = off) (hq : q < M.numRegs) (hrm : rm < M.numRegs) (hne : q ≠ rm)
    (hb : 0 < s.regs b) (hvq : s.regs a / s.regs b < lsRegBound M.spaceExp x.length)
    (hvr : s.regs a % s.regs b < lsRegBound M.spaceExp x.length) :
    SCReachesBounded M x s (fun s' => s'.pc = off + 1 ∧
      s'.regs q = s.regs a / s.regs b ∧ s'.regs rm = s.regs a % s.regs b ∧
      (∀ j, j ≠ q → j ≠ rm → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 1 := by
  refine scReaches_mono (scReaches_detAtom hf s hp) le_rfl fun s' hs' => ?_
  dsimp only [lsExecInstr] at hs'; simp only [hx, ↓reduceIte, hb.ne', ↓reduceIte] at hs'; subst hs'; dsimp only
  exact ⟨rfl, by rw [updateReg_ne hne, updateReg_same hq, Nat.mod_eq_of_lt hvq],
    by rw [updateReg_same hrm, Nat.mod_eq_of_lt hvr],
    fun j hj1 hj2 => by rw [updateReg_ne hj2, updateReg_ne hj1], rfl, rfl⟩

/-! ## Section 6.5: Nisan (1994) Parameter Initialization & Toeplitz Hash Circuit -/

/-- Shared simulator register index `rZero`. -/
abbrev rZero : Nat := 0
/-- Shared simulator register index `rOne`. -/
abbrev rOne : Nat := 1
/-- Shared simulator register index `rTwo`. -/
abbrev rTwo : Nat := 2
private abbrev rN2 : Nat := 3
/-- Shared simulator register index `rBold`. -/
abbrev rBold : Nat := 4
/-- Shared simulator register index `rN`. -/
abbrev rN : Nat := 5
private abbrev rT : Nat := 6
/-- Shared simulator register index `rK`. -/
abbrev rK : Nat := 7
private abbrev rTwoK : Nat := 8
/-- Shared simulator register index `rRB`. -/
abbrev rRB : Nat := 9
/-- Shared simulator register index `rD`. -/
abbrev rD : Nat := 10
/-- Shared simulator register index `rDeltaDen`. -/
abbrev rDeltaDen : Nat := 11
private abbrev rCandLim : Nat := 12
/-- Shared simulator register index `rD2`. -/
abbrev rD2 : Nat := 13
private abbrev rLvl : Nat := 14
/-- Shared simulator register index `rBoldPow`. -/
abbrev rBoldPow : Nat := 15
/-- Shared simulator register index `rPadPC`. -/
abbrev rPadPC : Nat := 16
/-- Shared simulator register index `rPadCoin`. -/
abbrev rPadCoin : Nat := 17
/-- Shared simulator register index `rPadTmp`. -/
abbrev rPadTmp : Nat := 18
/-- Shared simulator register index `rPadIdx`. -/
abbrev rPadIdx : Nat := 19
/-- Shared simulator register index `rEvalU`. -/
abbrev rEvalU : Nat := 20
/-- Shared simulator register index `rPopL`. -/
abbrev rPopL : Nat := 21
/-- Shared simulator register index `rPopS`. -/
abbrev rPopS : Nat := 22
/-- Shared simulator register index `rEvalLvl`. -/
abbrev rEvalLvl : Nat := 23
/-- Shared simulator register index `rEvalSeed`. -/
abbrev rEvalSeed : Nat := 24
/-- Shared simulator register index `rEvalKey`. -/
abbrev rEvalKey : Nat := 25
/-- Shared simulator register index `rHashOut`. -/
abbrev rHashOut : Nat := 26
private abbrev rMatKey : Nat := 27
/-- Shared simulator register index `rVecB`. -/
abbrev rVecB : Nat := 28
private abbrev rPow2i : Nat := 29
private abbrev rLoopI : Nat := 30
private abbrev rLoopJ : Nat := 31
private abbrev rParity : Nat := 32
private abbrev rHTmp1 : Nat := 33
private abbrev rHTmp2 : Nat := 34
/-- Shared simulator register index `rHTmp3`. -/
abbrev rHTmp3 : Nat := 35
/-- Shared simulator register index `rCand`. -/
abbrev rCand : Nat := 36
/-- Shared simulator register index `rIsGood`. -/
abbrev rIsGood : Nat := 37
/-- Shared simulator register index `rU`. -/
abbrev rU : Nat := 38
/-- Shared simulator register index `rW`. -/
abbrev rW : Nat := 39
/-- Shared simulator register index `rX`. -/
abbrev rX : Nat := 40
/-- Shared simulator register index `rY`. -/
abbrev rY : Nat := 41
/-- Shared simulator register index `rRowErr`. -/
abbrev rRowErr : Nat := 42
/-- Shared simulator register index `rHashCnt`. -/
abbrev rHashCnt : Nat := 43
/-- Shared simulator register index `rSqCnt`. -/
abbrev rSqCnt : Nat := 44
/-- Shared simulator register index `rMidV`. -/
abbrev rMidV : Nat := 45
/-- Shared simulator register index `rGTmp1`. -/
abbrev rGTmp1 : Nat := 46
/-- Shared simulator register index `rGTmp2`. -/
abbrev rGTmp2 : Nat := 47

/-- Base polynomial exponent for Nisan (1994) simulation space and time bounds. -/
def nisanE0 (M : RLMachine) : Nat :=
  4 * (M.prog.length + M.spaceExp * (M.numRegs + 1)) + 2 * (M.timeCoeff + M.timeExp) + 10

/-- Word-length exponent `4 * nisanE0 M + 1` of the `SCMachine` simulator. -/
def nisanSpaceExp (M : RLMachine) : Nat := 4 * nisanE0 M + 1

/-- Key-store capacity coefficient `2 * (M.timeCoeff + M.timeExp + 2)`. -/
def nisanMemCoeff (M : RLMachine) : Nat := 2 * (M.timeCoeff + M.timeExp + 2)

/-- Traversal-stack capacity coefficient `nisanMemCoeff M + 2`. -/
def nisanStkCoeff (M : RLMachine) : Nat := nisanMemCoeff M + 2

/-- Leading `O(log² n)` total-bit-space coefficient of `nisanSCMachine`. -/
def nisanSpaceCoeff (M : RLMachine) : Nat :=
  (M.numRegs + 48 + nisanMemCoeff M + 2 * nisanStkCoeff M) * nisanSpaceExp M

/-- Polynomial time exponent `14 * nisanE0 M + 4` of `nisanSCMachine`. -/
def nisanTimeExp (M : RLMachine) : Nat := 14 * nisanE0 M + 4

private def scInitBase1 : SCBlock :=
  scSeqList [scDet (.setConst rOne 1), scDet (.setConst rTwo 2), scDet (.setLen rN2), scDet (.add rN2 rN2 rTwo)]

private def scInitBase2 (M : RLMachine) : SCBlock :=
  scSeqList [scMulPow rBold rN2 M.spaceExp, scMulPow rBoldPow rBold M.numRegs,
    scDet (.setConst rN M.prog.length), scDet (.mul rN rN rBoldPow)]

private def scInitBase3 (M : RLMachine) : SCBlock :=
  scSeqList [scMulPow rGTmp1 rN2 M.timeExp, scDet (.setConst rT M.timeCoeff),
    scDet (.mul rT rT rGTmp1), scDet (.setConst rK 0), scDet (.setConst rTwoK 1)]

private def scInitBase (M : RLMachine) : SCBlock :=
  .seq scInitBase1 (.seq (scInitBase2 M) (scInitBase3 M))

private def scInitTwoK : SCBlock :=
  .whileLt rTwoK rT (.seq (scDet (.mul rTwoK rTwoK rTwo)) (scDet (.inc rK)))

private def scInitReq1 : SCBlock :=
  scSeqList
    [ scDet (.mul rD2 rN rN), scDet (.mul rD2 rD2 rD2),
      scDet (.mul rGTmp2 rTwoK rTwoK), scDet (.mul rGTmp1 rD2 rGTmp2) ]

private def scInitReq2 : SCBlock :=
  scSeqList
    [ scDet (.setConst rGTmp2 72), scDet (.mul rGTmp1 rGTmp1 rGTmp2), scDet (.setConst rRB 1), scDet (.setConst rD 2) ]

private def scInitReq : SCBlock := .seq scInitReq1 scInitReq2

private def scInitFinLoop : SCBlock :=
  .whileLt rD rGTmp1 (.seq (scDet (.mul rD rD rTwo)) (scDet (.inc rRB)))

private def scInitFinTail : SCBlock :=
  scSeqList
    [ scDet (.setConst rDeltaDen 6), scDet (.mul rDeltaDen rDeltaDen rTwoK),
      scDet (.mul rD2 rD rD), scDet (.mul rCandLim rD2 rD), scDet (.setConst rLvl 0) ]

private def scInitFin : SCBlock := .seq scInitFinLoop scInitFinTail

/-- Compiled block initializing all workspace registers (`NisanInitOut`). -/
def scInitParams (M : RLMachine) : SCBlock :=
  .seq (scInitBase M) (.seq scInitTwoK (.seq scInitReq scInitFin))

private theorem scBlock_valid_initBase (M : RLMachine) {r off lim : Nat} (hr : 48 ≤ r)
    (hExit : off + (scInitBase M).len < lim) : (scInitBase M).Valid r off lim := by
  have hlen : (scInitBase M).len = scInitBase1.len + ((scInitBase2 M).len + (scInitBase3 M).len) := rfl
  have hp2 := scBlock_len_pos (scInitBase2 M); have hp3 := scBlock_len_pos (scInitBase3 M); rw [hlen] at hExit
  refine scBlock_valid_seq (scBlock_valid_seqList (by omega) _ _ lim
      (by change off + scInitBase1.len < lim; omega) fun b hb o l ho => ?_)
    (scBlock_valid_seq (scBlock_valid_seqList (by omega) _ _ lim
        (by change _ + (scInitBase2 M).len < lim; omega) fun b hb o l ho => ?_)
      (scBlock_valid_seqList (by omega) _ _ lim
        (by change _ + (scInitBase3 M).len < lim; omega) fun b hb o l ho => ?_))
  · rcases (by simpa [scInitBase1, List.mem_cons] using hb :
        b = scDet (.setConst rOne 1) ∨ b = scDet (.setConst rTwo 2) ∨
        b = scDet (.setLen rN2) ∨ b = scDet (.add rN2 rN2 rTwo)) with rfl | rfl | rfl | rfl
    all_goals dsimp [rOne, rTwo, rN2, SCBlock.len, scDet] at *
    all_goals exact scBlock_valid_det (by simp [LSInstr.valid]; omega)
  · rcases (by simpa [scInitBase2, List.mem_cons] using hb :
        b = scMulPow rBold rN2 M.spaceExp ∨ b = scMulPow rBoldPow rBold M.numRegs ∨
        b = scDet (.setConst rN M.prog.length) ∨ b = scDet (.mul rN rN rBoldPow)) with rfl | rfl | rfl | rfl
    all_goals dsimp [rBold, rN2, rBoldPow, rN, SCBlock.len, scDet] at *
    all_goals first
      | exact scBlock_valid_det (by simp [LSInstr.valid]; omega)
      | exact scBlock_valid_mulPow (by omega) (by omega) (by omega) ho
  · rcases (by simpa [scInitBase3, List.mem_cons] using hb :
        b = scMulPow rGTmp1 rN2 M.timeExp ∨ b = scDet (.setConst rT M.timeCoeff) ∨
        b = scDet (.mul rT rT rGTmp1) ∨ b = scDet (.setConst rK 0) ∨ b = scDet (.setConst rTwoK 1)) with
      rfl | rfl | rfl | rfl | rfl
    all_goals dsimp [rGTmp1, rN2, rT, rK, rTwoK, SCBlock.len, scDet] at *
    all_goals first
      | exact scBlock_valid_det (by simp [LSInstr.valid]; omega)
      | exact scBlock_valid_mulPow (by omega) (by omega) (by omega) ho

/-- Length of an atomic deterministic block `scDet mk` is `1`. -/
theorem scDet_len (mk : Nat → LSInstr) : (scDet mk).len = 1 := rfl

/-- Compiled length of a `forRange` loop over unit-length body blocks. -/
theorem scForRange_unit_len (f : Nat → SCBlock) (hf : ∀ i, (f i).len = 1) :
    ∀ n, (scForRange n f).len = n + 1
  | 0 => rfl
  | n + 1 => by change (scForRange n f).len + (f n).len = n + 2; rw [scForRange_unit_len f hf n, hf n]

private theorem scMulPow_len (rRes rBase e : Nat) : (scMulPow rRes rBase e).len = e + 2 := by
  change 1 + (scForRange e fun _ => scDet (.mul rRes rRes rBase)).len = e + 2
  rw [scForRange_unit_len _ (fun _ => rfl) e]; omega

private theorem scBlock_valid_initTwoK {r off lim : Nat} (hr : 48 ≤ r)
    (hExit : off + scInitTwoK.len < lim) : scInitTwoK.Valid r off lim := by
  have h2 : scInitTwoK.len = 4 := rfl; rw [h2] at hExit
  refine scBlock_valid_whileLt (by omega) (Nat.lt_of_lt_of_le (by decide) hr)
    (Nat.lt_of_lt_of_le (by decide) hr) (by change off + 4 < lim; exact hExit) ?_
  refine scBlock_valid_seq
    (scBlock_valid_det (by
      dsimp [rTwoK, rTwo, SCBlock.len, scDet, LSInstr.valid]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega))
    (scBlock_valid_det (by
      dsimp [rK, SCBlock.len, scDet, LSInstr.valid]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega))

private theorem scBlock_valid_initReq {r off lim : Nat} (hr : 48 ≤ r)
    (hExit : off + scInitReq.len < lim) : scInitReq.Valid r off lim := by
  have hlen : scInitReq.len = 4 + 4 := rfl; rw [hlen] at hExit; refine scBlock_valid_seq
    (scBlock_valid_seqList (by omega) _ _ lim (by change off + 4 < lim; omega) fun b hb o l ho => ?_)
    (scBlock_valid_seqList (by omega) _ _ lim (by change off + 4 + 4 < lim; omega) fun b hb o l ho => ?_)
  · rcases (by simpa [scInitReq1, List.mem_cons] using hb :
        b = scDet (.mul rD2 rN rN) ∨ b = scDet (.mul rD2 rD2 rD2) ∨
        b = scDet (.mul rGTmp2 rTwoK rTwoK) ∨ b = scDet (.mul rGTmp1 rD2 rGTmp2)) with rfl | rfl | rfl | rfl
    all_goals dsimp [rD2, rN, rGTmp2, rTwoK, rGTmp1, SCBlock.len, scDet] at *
    all_goals exact scBlock_valid_det (by simp [LSInstr.valid]; omega)
  · rcases (by simpa [scInitReq2, List.mem_cons] using hb :
        b = scDet (.setConst rGTmp2 72) ∨ b = scDet (.mul rGTmp1 rGTmp1 rGTmp2) ∨
        b = scDet (.setConst rRB 1) ∨ b = scDet (.setConst rD 2)) with rfl | rfl | rfl | rfl
    all_goals dsimp [rGTmp2, rGTmp1, rRB, rD, SCBlock.len, scDet] at *
    all_goals exact scBlock_valid_det (by simp [LSInstr.valid]; omega)

private theorem scBlock_valid_initFin {r off lim : Nat} (hr : 48 ≤ r)
    (hExit : off + scInitFin.len < lim) : scInitFin.Valid r off lim := by
  have hf : scInitFin.len = 4 + 5 := rfl; rw [hf] at hExit
  refine scBlock_valid_seq (scBlock_valid_whileLt (by omega) (Nat.lt_of_lt_of_le (by decide) hr)
      (Nat.lt_of_lt_of_le (by decide) hr) (by change off + 4 < lim; omega) (by
        refine scBlock_valid_seq
          (scBlock_valid_det (by
            dsimp [rD, rTwo, SCBlock.len, scDet, LSInstr.valid]
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega))
          (scBlock_valid_det (by
            dsimp [rRB, SCBlock.len, scDet, LSInstr.valid]
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)))) ?_
  refine scBlock_valid_seqList (by omega) _ _ lim (by change off + 4 + 5 < lim; omega)
      fun b hb o l ho => ?_
  rcases (by simpa [scInitFinTail, List.mem_cons] using hb :
      b = scDet (.setConst rDeltaDen 6) ∨ b = scDet (.mul rDeltaDen rDeltaDen rTwoK) ∨
      b = scDet (.mul rD2 rD rD) ∨ b = scDet (.mul rCandLim rD2 rD) ∨ b = scDet (.setConst rLvl 0)) with
    rfl | rfl | rfl | rfl | rfl
  all_goals dsimp [rDeltaDen, rTwoK, rD2, rD, rCandLim, rLvl, SCBlock.len, scDet] at *
  all_goals exact scBlock_valid_det (by simp [LSInstr.valid]; omega)

/-- Register and jump validity of `scInitParams M`. -/
theorem scBlock_valid_initParams (M : RLMachine) {r off lim : Nat} (hr : 48 ≤ r)
    (hExit : off + (scInitParams M).len < lim) : (scInitParams M).Valid r off lim := by
  have h1 : (scInitParams M).len = (scInitBase M).len + (scInitTwoK.len + (scInitReq.len + scInitFin.len)) := rfl
  have h2 : scInitTwoK.len = 4 := rfl; have h3 : scInitReq.len = 8 := rfl; have h4 : scInitFin.len = 9 := rfl
  rw [h1] at hExit; exact scBlock_valid_seq (scBlock_valid_initBase M hr (by omega))
    (scBlock_valid_seq (scBlock_valid_initTwoK hr (by omega))
      (scBlock_valid_seq (scBlock_valid_initReq hr (by omega)) (scBlock_valid_initFin hr (by omega))))

/-- Output register invariants established by `scInitParams M`. -/
structure NisanInitOut (M : RLMachine) (S : SCMachine) (n k rBits : Nat) (regs : Nat → Nat) : Prop where
  zero_eq : regs rZero = 0
  one_eq : regs rOne = 1
  two_eq : regs rTwo = 2
  n2_eq : regs rN2 = n + 2
  bold_eq : regs rBold = lsRegBound M.spaceExp n
  boldPow_eq : regs rBoldPow = (lsRegBound M.spaceExp n) ^ M.numRegs
  n_eq : regs rN = M.configCount n
  t_eq : regs rT = M.timeBound n
  k_eq : regs rK = k
  twoK_eq : regs rTwoK = 2 ^ k
  rb_eq : regs rRB = rBits
  rb_pos : 1 ≤ rBits
  d_eq : regs rD = 2 ^ rBits
  deltaDen_eq : regs rDeltaDen = 6 * 2 ^ k
  d2_eq : regs rD2 = (2 ^ rBits) ^ 2
  candLim_eq : regs rCandLim = (2 ^ rBits) ^ 3
  lvl_eq : regs rLvl = 0
  t_le_twoK : M.timeBound n ≤ 2 ^ k
  twoK_lt_2T : 2 ^ k < 2 * M.timeBound n
  d_ge : 2 * (M.configCount n) ^ 4 * (6 * 2 ^ k) ^ 2 ≤ 2 ^ rBits
  d_lt_e0 : 2 ^ rBits < (n + 2) ^ nisanE0 M
  k_lt_memCap : k < S.memCap n
  k_add2_le_stkCap : k + 2 ≤ S.stkCap n

/-- Exponential word-size and runtime domination bounds from `nisanE0 M`. -/
theorem nisan_word_bounds (M : RLMachine) (hM : M.WellFormed) (n : Nat) :
    let m := n + 2; let e0 := nisanE0 M; let B := lsRegBound (nisanSpaceExp M) n
    m ≤ lsRegBound M.spaceExp n ∧ 2 ≤ lsRegBound M.spaceExp n ∧
    M.configCount n ≤ m ^ (M.prog.length + M.spaceExp * M.numRegs) ∧
    M.timeBound n ≤ m ^ (M.timeCoeff + M.timeExp) ∧
    2 * M.timeBound n ≤ m ^ (M.timeCoeff + M.timeExp + 1) ∧
    m ^ e0 < B ∧ m ^ (2 * e0) < B ∧ m ^ (3 * e0) < B ∧ m ^ (4 * e0) < B ∧ 1 < B := by
  intro m e0 B; have hm2 : 2 ≤ m := (by omega); have hm1 : 1 < m := (by omega)
  have hBold : m ≤ lsRegBound M.spaceExp n := lsRegBound_ge_add_two hM.2.1 n
  have hPL : M.prog.length ≤ m ^ M.prog.length := pow_add_two_ge_coeff M.prog.length n
  have hTC : M.timeCoeff ≤ m ^ M.timeCoeff := pow_add_two_ge_coeff M.timeCoeff n
  have hN : M.configCount n ≤ m ^ (M.prog.length + M.spaceExp * M.numRegs) := by
    dsimp only [RLMachine.configCount, lsConfigCount, lsRegBound]
    rw [Nat.pow_add, ← Nat.pow_mul]; exact Nat.mul_le_mul_right _ hPL
  have hT : M.timeBound n ≤ m ^ (M.timeCoeff + M.timeExp) := by
    dsimp only [RLMachine.timeBound]; rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hTC
  have h2T : 2 * M.timeBound n ≤ m ^ (M.timeCoeff + M.timeExp + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm _ m]; exact Nat.mul_le_mul hm2 hT
  have he0_pos : 10 ≤ e0 := (by dsimp [e0, nisanE0]; omega); have hB_exp : B = m ^ (4 * e0 + 1) := rfl
  refine ⟨hBold, le_trans hm2 hBold, hN, hT, h2T, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB_exp]; exact Nat.pow_lt_pow_right hm1 (by omega)
  · rw [hB_exp]; exact Nat.pow_lt_pow_right hm1 (by omega)
  · rw [hB_exp]; exact Nat.pow_lt_pow_right hm1 (by omega)
  · rw [hB_exp]; exact Nat.pow_lt_pow_right hm1 (by omega)
  · rw [hB_exp]; exact lt_of_lt_of_le hm1 (Nat.le_self_pow (by omega) m)

private theorem scInitBase1_spec (S : SCMachine) (hRegs : 48 ≤ S.numRegs) (x : Word)
    {off : Nat} (hB : x.length + 2 < lsRegBound S.spaceExp x.length)
    (hFits : SCFits S.prog off scInitBase1) (hExit : off + scInitBase1.len < S.prog.length)
    (s : SCState) (hpc : s.pc = off) (hz : s.regs rZero = 0) :
    SCReachesBounded S x s (fun s' => s'.pc = off + scInitBase1.len ∧ s'.regs rZero = 0 ∧
      s'.regs rOne = 1 ∧ s'.regs rTwo = 2 ∧ s'.regs rN2 = x.length + 2 ∧
      s'.keys = s.keys ∧ s'.stk = s.stk) 4 := by
  have hl1 : scInitBase1.len = 4 := rfl; rw [hl1] at hExit ⊢
  have h1B : 1 < lsRegBound S.spaceExp x.length := lt_of_le_of_lt (by omega) hB
  have h2B : 2 < lsRegBound S.spaceExp x.length := lt_of_le_of_lt (by omega) hB
  have hxB : x.length < lsRegBound S.spaceExp x.length := lt_trans (by omega) hB
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ hr0 => Nat.lt_of_lt_of_le hr0 hRegs
  obtain ⟨hf1, hf234⟩ := scFits_seq (hFits : SCFits S.prog off (.seq (scDet (.setConst rOne 1))
    (.seq (scDet (.setConst rTwo 2)) (.seq (scDet (.setLen rN2)) (scDet (.add rN2 rN2 rTwo))))))
  rw [scDet_len] at hf234; obtain ⟨hf2, hf34⟩ := scFits_seq hf234
  rw [scDet_len] at hf34; obtain ⟨hf3, hf4⟩ := scFits_seq hf34; rw [scDet_len] at hf4
  have h1 := scReaches_detSetConst hf1 (by omega) s hpc (hk_lt _ (by decide)) h1B
  have h2 := scReaches_seq h1 fun s1 ⟨hp1, ho1, hne1, hk1, hs1⟩ =>
    scReaches_mono (scReaches_detSetConst hf2 (by omega) s1 hp1 (hk_lt _ (by decide)) h2B) le_rfl
      fun s2 ⟨hp2, ho2, hne2, hk2, hs2⟩ =>
        (⟨hp2, by rw [hne2 _ (by decide), hne1 _ (by decide), hz],
          by rw [hne2 _ (by decide), ho1], ho2, hk2.trans hk1, hs2.trans hs1⟩ :
          s2.pc = off + 1 + 1 ∧ s2.regs rZero = 0 ∧ s2.regs rOne = 1 ∧ s2.regs rTwo = 2 ∧
          s2.keys = s.keys ∧ s2.stk = s.stk)
  have h3 := scReaches_seq h2 fun s2 ⟨hp2, hz2, ho2, ht2, hk2, hs2⟩ =>
    scReaches_mono (scReaches_detSetLen hf3 (by omega) s2 hp2 (hk_lt _ (by decide)) hxB) le_rfl
      fun s3 ⟨hp3, ho3, hne3, hk3, hs3⟩ =>
        (⟨hp3, by rw [hne3 _ (by decide), hz2], by rw [hne3 _ (by decide), ho2],
          by rw [hne3 _ (by decide), ht2], ho3, hk3.trans hk2, hs3.trans hs2⟩ :
          s3.pc = off + 1 + 1 + 1 ∧ s3.regs rZero = 0 ∧ s3.regs rOne = 1 ∧ s3.regs rTwo = 2 ∧
          s3.regs rN2 = x.length ∧ s3.keys = s.keys ∧ s3.stk = s.stk)
  exact scReaches_mono (scReaches_seq h3 fun s3 ⟨hp3, hz3, ho3, ht3, hn3, hk3, hs3⟩ =>
    scReaches_mono (scReaches_detAdd hf4 (by omega) s3 hp3 (hk_lt _ (by decide)) (by rw [hn3, ht3]; exact hB))
      le_rfl fun s4 ⟨hp4, ho4, hne4, hk4, hs4⟩ =>
        ⟨by omega, by rw [hne4 _ (by decide), hz3], by rw [hne4 _ (by decide), ho3],
          by rw [hne4 _ (by decide), ht3], by rw [ho4, hn3, ht3], hk4.trans hk3, hs4.trans hs3⟩)
    (by omega) fun _ h => h

private theorem scInitBase2_spec (M : RLMachine) (S : SCMachine) (hRegs : 48 ≤ S.numRegs) (x : Word)
    (hmB : x.length + 2 < lsRegBound S.spaceExp x.length)
    (hBoldB : lsRegBound M.spaceExp x.length < lsRegBound S.spaceExp x.length)
    (hBPB : (lsRegBound M.spaceExp x.length) ^ M.numRegs < lsRegBound S.spaceExp x.length)
    (hPLB : M.prog.length < lsRegBound S.spaceExp x.length)
    (hNB : M.configCount x.length < lsRegBound S.spaceExp x.length)
    {off : Nat} (hFits : SCFits S.prog off (scInitBase2 M)) (hExit : off + (scInitBase2 M).len < S.prog.length)
    (s : SCState) (hpc : s.pc = off)
    (hz : s.regs rZero = 0) (ho : s.regs rOne = 1) (ht : s.regs rTwo = 2) (hn2 : s.regs rN2 = x.length + 2) :
    SCReachesBounded S x s (fun s' => s'.pc = off + (scInitBase2 M).len ∧
      s'.regs rZero = 0 ∧ s'.regs rOne = 1 ∧ s'.regs rTwo = 2 ∧ s'.regs rN2 = x.length + 2 ∧
      s'.regs rBold = lsRegBound M.spaceExp x.length ∧
      s'.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧
      s'.regs rN = M.configCount x.length ∧ s'.keys = s.keys ∧ s'.stk = s.stk)
      (2 * M.spaceExp + 2 * M.numRegs + 8) := by
  have h1B : 1 < lsRegBound S.spaceExp x.length := lt_of_le_of_lt (by omega) hmB
  have hlen : (scInitBase2 M).len = M.spaceExp + 2 + (M.numRegs + 2 + 2) := by
    change (scMulPow rBold rN2 M.spaceExp).len + ((scMulPow rBoldPow rBold M.numRegs).len + (1 + 1)) = _
    rw [scMulPow_len, scMulPow_len]
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ hr0 => Nat.lt_of_lt_of_le hr0 hRegs
  rw [hlen] at hExit ⊢
  obtain ⟨hf1, hf234⟩ := scFits_seq (hFits : SCFits S.prog off (.seq (scMulPow rBold rN2 M.spaceExp)
    (.seq (scMulPow rBoldPow rBold M.numRegs) (.seq (scDet (.setConst rN M.prog.length))
      (scDet (.mul rN rN rBoldPow))))))
  rw [scMulPow_len] at hf234; obtain ⟨hf2, hf34⟩ := scFits_seq hf234
  rw [scMulPow_len] at hf34; obtain ⟨hf3, hf4⟩ := scFits_seq hf34; rw [scDet_len] at hf4
  have h1 := scReaches_mulPow (hk_lt _ (by decide)) (hk_lt _ (by decide)) (by decide) hf1
    (by rw [scMulPow_len]; omega) s hpc h1B (by rw [hn2]; exact hBoldB)
  have h2 := scReaches_seq h1 fun s1 ⟨hp1, hr1, hk1, hs1⟩ => by
    rw [scMulPow_len] at hp1; have hBold1 : s1.regs rBold = lsRegBound M.spaceExp x.length := by
      rw [hr1, updateReg_same (hk_lt _ (by decide)), Nat.mod_eq_of_lt (by rw [hn2]; exact hBoldB), hn2]; rfl
    refine scReaches_mono (scReaches_mulPow (hk_lt _ (by decide)) (hk_lt _ (by decide)) (by decide) hf2
      (by rw [scMulPow_len]; omega) s1 hp1 h1B (by rw [hBold1]; exact hBPB)) le_rfl
      fun s2 ⟨hp2, hr2, hk2, hs2⟩ =>
        (⟨by rw [scMulPow_len] at hp2; exact hp2,
          by rw [hr2, updateReg_ne (by decide), hr1, updateReg_ne (by decide), hz],
          by rw [hr2, updateReg_ne (by decide), hr1, updateReg_ne (by decide), ho],
          by rw [hr2, updateReg_ne (by decide), hr1, updateReg_ne (by decide), ht],
          by rw [hr2, updateReg_ne (by decide), hr1, updateReg_ne (by decide), hn2],
          by rw [hr2, updateReg_ne (by decide), hBold1],
          by rw [hr2, updateReg_same (hk_lt _ (by decide)), Nat.mod_eq_of_lt (by rw [hBold1]; exact hBPB), hBold1],
          hk2.trans hk1, hs2.trans hs1⟩ :
          s2.pc = off + (M.spaceExp + 2) + (M.numRegs + 2) ∧ s2.regs rZero = 0 ∧ s2.regs rOne = 1 ∧
          s2.regs rTwo = 2 ∧ s2.regs rN2 = x.length + 2 ∧ s2.regs rBold = lsRegBound M.spaceExp x.length ∧
          s2.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧ s2.keys = s.keys ∧ s2.stk = s.stk)
  have h3 := scReaches_seq h2 fun s2 ⟨hp2, hz2, ho2, ht2, hn22, hB2, hBP2, hk2, hs2⟩ =>
    scReaches_mono (scReaches_detSetConst hf3 (by omega) s2 hp2 (hk_lt _ (by decide)) hPLB) le_rfl
      fun s3 ⟨hp3, ho3, hne3, hk3, hs3⟩ =>
        (⟨hp3, by rw [hne3 _ (by decide), hz2], by rw [hne3 _ (by decide), ho2],
          by rw [hne3 _ (by decide), ht2], by rw [hne3 _ (by decide), hn22],
          by rw [hne3 _ (by decide), hB2], by rw [hne3 _ (by decide), hBP2],
          ho3, hk3.trans hk2, hs3.trans hs2⟩ :
          s3.pc = off + (M.spaceExp + 2) + (M.numRegs + 2) + 1 ∧ s3.regs rZero = 0 ∧ s3.regs rOne = 1 ∧
          s3.regs rTwo = 2 ∧ s3.regs rN2 = x.length + 2 ∧ s3.regs rBold = lsRegBound M.spaceExp x.length ∧
          s3.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧ s3.regs rN = M.prog.length ∧
          s3.keys = s.keys ∧ s3.stk = s.stk)
  exact scReaches_mono (scReaches_seq h3 fun s3 ⟨hp3, hz3, ho3, ht3, hn23, hB3, hBP3, hN3, hk3, hs3⟩ =>
    scReaches_mono (scReaches_detMul hf4 (by omega) s3 hp3 (hk_lt _ (by decide)) (by rw [hN3, hBP3]; exact hNB))
      le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨by omega, by rw [hnef _ (by decide), hz3], by rw [hnef _ (by decide), ho3],
          by rw [hnef _ (by decide), ht3], by rw [hnef _ (by decide), hn23],
          by rw [hnef _ (by decide), hB3], by rw [hnef _ (by decide), hBP3],
          by rw [hof, hN3, hBP3]; rfl, hkf.trans hk3, hsf.trans hs3⟩)
    (by omega) fun _ h => h

private theorem scInitBase3_spec (M : RLMachine) (S : SCMachine) (hRegs : 48 ≤ S.numRegs) (x : Word)
    (hmB : x.length + 2 < lsRegBound S.spaceExp x.length)
    (hmTB : (x.length + 2) ^ M.timeExp < lsRegBound S.spaceExp x.length)
    (hTCB : M.timeCoeff < lsRegBound S.spaceExp x.length) (hTB : M.timeBound x.length < lsRegBound S.spaceExp x.length)
    {off : Nat} (hFits : SCFits S.prog off (scInitBase3 M)) (hExit : off + (scInitBase3 M).len < S.prog.length)
    (s : SCState) (hpc : s.pc = off)
    (hPres : s.regs rZero = 0 ∧ s.regs rOne = 1 ∧ s.regs rTwo = 2 ∧ s.regs rN2 = x.length + 2 ∧
      s.regs rBold = lsRegBound M.spaceExp x.length ∧
      s.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧ s.regs rN = M.configCount x.length) :
    SCReachesBounded S x s (fun s' => s'.pc = off + (scInitBase3 M).len ∧
      s'.regs rZero = 0 ∧ s'.regs rOne = 1 ∧ s'.regs rTwo = 2 ∧ s'.regs rN2 = x.length + 2 ∧
      s'.regs rBold = lsRegBound M.spaceExp x.length ∧
      s'.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧
      s'.regs rN = M.configCount x.length ∧ s'.regs rT = M.timeBound x.length ∧
      s'.regs rK = 0 ∧ s'.regs rTwoK = 1 ∧ s'.keys = s.keys ∧ s'.stk = s.stk)
      (2 * M.timeExp + 8) := by
  have h1B : 1 < lsRegBound S.spaceExp x.length := lt_of_le_of_lt (by omega) hmB
  have hlen : (scInitBase3 M).len = M.timeExp + 2 + 4 := by
    change (scMulPow rGTmp1 rN2 M.timeExp).len + 4 = _; rw [scMulPow_len]
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ hr0 => Nat.lt_of_lt_of_le hr0 hRegs
  rw [hlen] at hExit ⊢
  obtain ⟨hf1, hf2345⟩ := scFits_seq (hFits : SCFits S.prog off (.seq (scMulPow rGTmp1 rN2 M.timeExp)
    (.seq (scDet (.setConst rT M.timeCoeff)) (.seq (scDet (.mul rT rT rGTmp1))
      (.seq (scDet (.setConst rK 0)) (scDet (.setConst rTwoK 1)))))))
  rw [scMulPow_len] at hf2345; obtain ⟨hf2, hf345⟩ := scFits_seq hf2345
  rw [scDet_len] at hf345; obtain ⟨hf3, hf45⟩ := scFits_seq hf345
  rw [scDet_len] at hf45; obtain ⟨hf4, hf5⟩ := scFits_seq hf45; rw [scDet_len] at hf5
  have h1 := scReaches_mulPow (hk_lt _ (by decide)) (hk_lt _ (by decide)) (by decide) hf1
    (by rw [scMulPow_len]; omega) s hpc h1B (by rw [hPres.2.2.2.1]; exact hmTB)
  have h2 := scReaches_seq h1 fun s1 ⟨hp1, hr1, hk1, hs1⟩ => by
    rw [scMulPow_len] at hp1; have hG1 : s1.regs rGTmp1 = (x.length + 2) ^ M.timeExp := by
      rw [hr1, updateReg_same (hk_lt _ (by decide)),
        Nat.mod_eq_of_lt (by rw [hPres.2.2.2.1]; exact hmTB), hPres.2.2.2.1]
    refine scReaches_mono (scReaches_detSetConst hf2 (by omega) s1 hp1 (hk_lt _ (by decide)) hTCB) le_rfl
      fun s2 ⟨hp2, ho2, hne2, hk2, hs2⟩ =>
        (⟨hp2, by rw [hne2 _ (by decide), hr1, updateReg_ne (by decide), hPres.1],
          by rw [hne2 _ (by decide), hr1, updateReg_ne (by decide), hPres.2.1],
          by rw [hne2 _ (by decide), hr1, updateReg_ne (by decide), hPres.2.2.1],
          by rw [hne2 _ (by decide), hr1, updateReg_ne (by decide), hPres.2.2.2.1],
          by rw [hne2 _ (by decide), hr1, updateReg_ne (by decide), hPres.2.2.2.2.1],
          by rw [hne2 _ (by decide), hr1, updateReg_ne (by decide), hPres.2.2.2.2.2.1],
          by rw [hne2 _ (by decide), hr1, updateReg_ne (by decide), hPres.2.2.2.2.2.2],
          ho2, by rw [hne2 _ (by decide), hG1], hk2.trans hk1, hs2.trans hs1⟩ :
          s2.pc = off + (M.timeExp + 2) + 1 ∧ s2.regs rZero = 0 ∧ s2.regs rOne = 1 ∧
          s2.regs rTwo = 2 ∧ s2.regs rN2 = x.length + 2 ∧ s2.regs rBold = lsRegBound M.spaceExp x.length ∧
          s2.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧ s2.regs rN = M.configCount x.length ∧
          s2.regs rT = M.timeCoeff ∧ s2.regs rGTmp1 = (x.length + 2) ^ M.timeExp ∧
          s2.keys = s.keys ∧ s2.stk = s.stk)
  have h3 := scReaches_seq h2 fun s2 ⟨hp2, hz2, ho2, ht2, hn2, hB2, hBP2, hN2, hT2, hG2, hk2, hs2⟩ =>
    scReaches_mono (scReaches_detMul hf3 (by omega) s2 hp2 (hk_lt _ (by decide)) (by rw [hT2, hG2]; exact hTB))
      le_rfl fun s3 ⟨hp3, ho3, hne3, hk3, hs3⟩ =>
        (⟨hp3, by rw [hne3 _ (by decide), hz2], by rw [hne3 _ (by decide), ho2],
          by rw [hne3 _ (by decide), ht2], by rw [hne3 _ (by decide), hn2],
          by rw [hne3 _ (by decide), hB2], by rw [hne3 _ (by decide), hBP2],
          by rw [hne3 _ (by decide), hN2], by rw [ho3, hT2, hG2]; rfl, hk3.trans hk2, hs3.trans hs2⟩ :
          s3.pc = off + (M.timeExp + 2) + 1 + 1 ∧ s3.regs rZero = 0 ∧ s3.regs rOne = 1 ∧
          s3.regs rTwo = 2 ∧ s3.regs rN2 = x.length + 2 ∧ s3.regs rBold = lsRegBound M.spaceExp x.length ∧
          s3.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧ s3.regs rN = M.configCount x.length ∧
          s3.regs rT = M.timeBound x.length ∧ s3.keys = s.keys ∧ s3.stk = s.stk)
  have h4 := scReaches_seq h3 fun s3 ⟨hp3, hz3, ho3, ht3, hn3, hB3, hBP3, hN3, hT3, hk3, hs3⟩ =>
    scReaches_mono (scReaches_detSetConst hf4 (by omega) s3 hp3 (hk_lt _ (by decide)) (lt_trans Nat.zero_lt_one h1B))
      le_rfl fun s4 ⟨hp4, ho4, hne4, hk4, hs4⟩ =>
        (⟨hp4, by rw [hne4 _ (by decide), hz3], by rw [hne4 _ (by decide), ho3],
          by rw [hne4 _ (by decide), ht3], by rw [hne4 _ (by decide), hn3],
          by rw [hne4 _ (by decide), hB3], by rw [hne4 _ (by decide), hBP3],
          by rw [hne4 _ (by decide), hN3], by rw [hne4 _ (by decide), hT3],
          ho4, hk4.trans hk3, hs4.trans hs3⟩ :
          s4.pc = off + (M.timeExp + 2) + 1 + 1 + 1 ∧ s4.regs rZero = 0 ∧ s4.regs rOne = 1 ∧
          s4.regs rTwo = 2 ∧ s4.regs rN2 = x.length + 2 ∧ s4.regs rBold = lsRegBound M.spaceExp x.length ∧
          s4.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧ s4.regs rN = M.configCount x.length ∧
          s4.regs rT = M.timeBound x.length ∧ s4.regs rK = 0 ∧ s4.keys = s.keys ∧ s4.stk = s.stk)
  exact scReaches_mono (scReaches_seq h4 fun s4 ⟨hp4, hz4, ho4, ht4, hn4, hB4, hBP4, hN4, hT4, hK4, hk4, hs4⟩ =>
    scReaches_mono (scReaches_detSetConst hf5 (by omega) s4 hp4 (hk_lt _ (by decide)) h1B)
      le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨by omega, by rw [hnef _ (by decide), hz4], by rw [hnef _ (by decide), ho4],
          by rw [hnef _ (by decide), ht4], by rw [hnef _ (by decide), hn4],
          by rw [hnef _ (by decide), hB4], by rw [hnef _ (by decide), hBP4],
          by rw [hnef _ (by decide), hN4], by rw [hnef _ (by decide), hT4],
          by rw [hnef _ (by decide), hK4], hof, hkf.trans hk4, hsf.trans hs4⟩)
    (by omega) fun _ h => h

private theorem scInitBase_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine)
    (hRegs : S.numRegs = M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M)
    (x : Word) {off : Nat} (hFits : SCFits S.prog off (scInitBase M))
    (hExit : off + (scInitBase M).len < S.prog.length) (s : SCState) (hpc : s.pc = off) (hz : s.regs rZero = 0) :
    SCReachesBounded S x s (fun s' => s'.pc = off + (scInitBase M).len ∧
      s'.regs rZero = 0 ∧ s'.regs rOne = 1 ∧ s'.regs rTwo = 2 ∧ s'.regs rN2 = x.length + 2 ∧
      s'.regs rBold = lsRegBound M.spaceExp x.length ∧
      s'.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧
      s'.regs rN = M.configCount x.length ∧ s'.regs rT = M.timeBound x.length ∧
      s'.regs rK = 0 ∧ s'.regs rTwoK = 1 ∧ s'.keys = s.keys ∧ s'.stk = s.stk)
      (2 * M.spaceExp + 2 * M.numRegs + 2 * M.timeExp + 20) := by
  let m := x.length + 2; let B := lsRegBound S.spaceExp x.length
  obtain ⟨_, _, hN_le, hT_le, _, hm_e0, _, _, _, _⟩ := nisan_word_bounds M hM x.length
  have hm_e0' : m ^ nisanE0 M < B := by dsimp only [B]; rw [hExp]; exact hm_e0
  have he_le : ∀ a, a ≤ M.prog.length + M.spaceExp * (M.numRegs + 1) + M.timeCoeff + M.timeExp →
      m ^ a < B := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by have := hM.2.1; dsimp [nisanE0]; nlinarith)) hm_e0'
  have hm_B : m < B := lt_of_le_of_lt (Nat.le_self_pow (by dsimp [nisanE0]; omega) m) hm_e0'
  have hBoldB : lsRegBound M.spaceExp x.length < B := by
    dsimp [lsRegBound]; exact he_le _ (by nlinarith [Nat.zero_le M.numRegs])
  have hBPB : (lsRegBound M.spaceExp x.length) ^ M.numRegs < B := by
    dsimp [lsRegBound]; rw [← Nat.pow_mul]; exact he_le _ (by nlinarith)
  have hNB : M.configCount x.length < B := lt_of_le_of_lt hN_le (he_le _ (by nlinarith))
  have hPLB : M.prog.length < B := lt_of_le_of_lt (pow_add_two_ge_coeff _ _) (he_le _ (by omega))
  have hmTB : m ^ M.timeExp < B := he_le _ (by omega)
  have hTCB : M.timeCoeff < B := lt_of_le_of_lt (pow_add_two_ge_coeff _ _) (he_le _ (by omega))
  have hTB : M.timeBound x.length < B := lt_of_le_of_lt hT_le (he_le _ (by omega))
  have hlen : (scInitBase M).len = scInitBase1.len + ((scInitBase2 M).len + (scInitBase3 M).len) := rfl
  have hp2 := scBlock_len_pos (scInitBase2 M); have hp3 := scBlock_len_pos (scInitBase3 M); rw [hlen] at hExit ⊢
  obtain ⟨hf1, hf23⟩ := scFits_seq (hFits : SCFits S.prog off (.seq scInitBase1 (.seq (scInitBase2 M) (scInitBase3 M))))
  obtain ⟨hf2, hf3⟩ := scFits_seq hf23; have h1 := scInitBase1_spec S (by omega) x hm_B hf1 (by omega) s hpc hz
  have h2 := scReaches_seq h1 fun s1 ⟨hp1, hz1, ho1, ht1, hn21, hk1, hs1⟩ =>
    scReaches_mono (scInitBase2_spec M S (by omega) x hm_B hBoldB hBPB hPLB hNB hf2
      (by omega) s1 hp1 hz1 ho1 ht1 hn21) le_rfl
      fun s2 ⟨hp2', hz2, ho2, ht2, hn22, hB2, hBP2, hN2, hk2, hs2⟩ =>
        (⟨hp2', hz2, ho2, ht2, hn22, hB2, hBP2, hN2, hk2.trans hk1, hs2.trans hs1⟩ :
          s2.pc = off + scInitBase1.len + (scInitBase2 M).len ∧ s2.regs rZero = 0 ∧ s2.regs rOne = 1 ∧
          s2.regs rTwo = 2 ∧ s2.regs rN2 = x.length + 2 ∧ s2.regs rBold = lsRegBound M.spaceExp x.length ∧
          s2.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧
          s2.regs rN = M.configCount x.length ∧ s2.keys = s.keys ∧ s2.stk = s.stk)
  exact scReaches_mono (scReaches_seq h2 fun s2 ⟨hp2', hz2, ho2, ht2, hn22, hB2, hBP2, hN2, hk2, hs2⟩ =>
    scReaches_mono (scInitBase3_spec M S (by omega) x hm_B hmTB hTCB hTB hf3
      (by omega) s2 (by simpa [Nat.add_assoc] using hp2') ⟨hz2, ho2, ht2, hn22, hB2, hBP2, hN2⟩)
      le_rfl fun sf ⟨hpf, hz3, ho3, ht3, hn23, hB3, hBP3, hN3, hT3, hK3, h2K3, hkf, hsf⟩ =>
        ⟨by omega, hz3, ho3, ht3, hn23, hB3, hBP3, hN3, hT3, hK3, h2K3, hkf.trans hk2, hsf.trans hs2⟩)
    (by omega) fun _ h => h

private theorem scInitTwoK_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine)
    (hRegs : S.numRegs = M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M)
    (hMem : S.memCoeff = nisanMemCoeff M) (hStk : S.stkCoeff = nisanStkCoeff M)
    (x : Word) {off : Nat} (hFits : SCFits S.prog off scInitTwoK)
    (hExit : off + scInitTwoK.len < S.prog.length) (s : SCState) (hpc : s.pc = off)
    (hTwo : s.regs rTwo = 2) (hT : s.regs rT = M.timeBound x.length) (hK : s.regs rK = 0) (h2K : s.regs rTwoK = 1) :
    SCReachesBounded S x s (fun s' => s'.pc = off + scInitTwoK.len ∧ ∃ k,
      s'.regs rK = k ∧ s'.regs rTwoK = 2 ^ k ∧ M.timeBound x.length ≤ 2 ^ k ∧
      2 ^ k < 2 * M.timeBound x.length ∧ k < S.memCap x.length ∧ k + 2 ≤ S.stkCap x.length ∧
      (∀ j, j ≠ rK → j ≠ rTwoK → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk)
      (4 * M.timeBound x.length + 1) := by
  let m := x.length + 2; let B := lsRegBound S.spaceExp x.length; let T := M.timeBound x.length
  have hTpos : 1 ≤ T := M.timeBound_pos hM x.length
  obtain ⟨_, _, _, _, h2T, hm_e0, _, _, _, _⟩ := nisan_word_bounds M hM x.length; have h2T_B : 2 * T < B := by
    have hle : M.timeCoeff + M.timeExp + 1 ≤ nisanE0 M := by dsimp [nisanE0]; omega
    exact lt_of_le_of_lt (le_trans h2T (Nat.pow_le_pow_right (by omega) hle)) (by dsimp [B]; rw [hExp]; exact hm_e0)
  have hInv0 : ∃ k, s.regs rK = k ∧ s.regs rTwoK = 2 ^ k ∧ 2 ^ k < 2 * T ∧
      (∀ j, j ≠ rK → j ≠ rTwoK → s.regs j = s.regs j) ∧ s.keys = s.keys ∧ s.stk = s.stk :=
    ⟨0, hK, h2K, by omega, fun _ _ _ => rfl, rfl, rfl⟩
  have hlen4 : scInitTwoK.len = 4 := rfl
  have hlenW : (SCBlock.whileLt rTwoK rT (.seq (scDet (.mul rTwoK rTwoK rTwo)) (scDet (.inc rK)))).len = 4 := rfl
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ hr0 => Nat.lt_of_lt_of_le hr0 (by omega)
  have hwhile := scReaches_whileLt (M := S) (x := x) (off := off) (iReg := rTwoK) (bndReg := rT)
    (body := .seq (scDet (.mul rTwoK rTwoK rTwo)) (scDet (.inc rK))) hFits hExit
    (fun regs keys stk => ∃ k, regs rK = k ∧ regs rTwoK = 2 ^ k ∧ 2 ^ k < 2 * T ∧
      (∀ j, j ≠ rK → j ≠ rTwoK → regs j = s.regs j) ∧ keys = s.keys ∧ stk = s.stk)
    (fun s' => ∃ k, s'.regs rK = k ∧ s'.regs rTwoK = 2 ^ k ∧ T ≤ 2 ^ k ∧ 2 ^ k < 2 * T ∧
      k < S.memCap x.length ∧ k + 2 ≤ S.stkCap x.length ∧
      (∀ j, j ≠ rK → j ≠ rTwoK → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk)
    2
    (fun si hpsi ⟨k, hKi, h2Ki, h2Klt, hother, hki, hsi⟩ hlt => by
      have hTi : si.regs rT = T := by rw [hother _ (by decide) (by decide), hT]
      have hTwoi : si.regs rTwo = 2 := by rw [hother _ (by decide) (by decide), hTwo]
      have h2k_lt_T : 2 ^ k < T := by rw [h2Ki, hTi] at hlt; exact hlt
      have h2k1_B : 2 ^ (k + 1) < B := lt_trans (by rw [Nat.pow_succ]; omega) h2T_B
      have hk1_B : k + 1 < B := lt_of_le_of_lt (by have := pow_add_two_ge_coeff (k + 1) 0; simpa using this) h2k1_B
      have hExB : off + 4 < S.prog.length := by rw [← hlen4]; exact hExit
      have hfBody := (scFits_while_parts (.whileLt rTwoK rT)
        (fun nB nE => .det (.branchLt rTwoK rT nB nE)) _ rfl rfl hFits).2.1
      obtain ⟨hf1, hf2⟩ := scFits_seq hfBody; rw [scDet_len] at hf2
      have hb1 := scReaches_detMul hf1 (by omega) si hpsi (hk_lt _ (by decide))
        (by rw [h2Ki, hTwoi, ← Nat.pow_succ]; exact h2k1_B)
      let Pstep : SCState → Prop := fun sf =>
        sf.pc = off + 1 + (1 + 1) ∧
        (∃ k, sf.regs rK = k ∧ sf.regs rTwoK = 2 ^ k ∧ 2 ^ k < 2 * T ∧
          (∀ j, j ≠ rK → j ≠ rTwoK → sf.regs j = s.regs j) ∧ sf.keys = s.keys ∧ sf.stk = s.stk) ∧
        sf.regs rT - sf.regs rTwoK < si.regs rT - si.regs rTwoK
      exact scReaches_seq (R := Pstep) hb1 fun s1 ⟨hp1, ho1, hne1, hk1, hs1⟩ => by
        have hk_s1 : s1.regs rK = k := by rw [hne1 _ (by decide), hKi]
        refine scReaches_mono (scReaches_detInc hf2 (by omega) s1 hp1 (hk_lt _ (by decide))
          (by rw [hk_s1]; exact hk1_B)) le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ => ?_
        have hTf : sf.regs rT = T := by
          rw [hnef _ (by decide), hne1 _ (by decide), hother _ (by decide) (by decide), hT]
        have h2Kf : sf.regs rTwoK = 2 ^ (k + 1) := (by rw [hnef _ (by decide), ho1, h2Ki, hTwoi, Nat.pow_succ])
        have hp_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        exact (⟨by omega,
          ⟨k + 1, by rw [hof, hk_s1], h2Kf, by rw [Nat.pow_succ]; omega,
            fun j hj1 hj2 => by rw [hnef _ hj1, hne1 _ hj2, hother _ hj1 hj2],
            by rw [hkf, hk1, hki], by rw [hsf, hs1, hsi]⟩,
          by rw [hTf, h2Kf, hTi, h2Ki, Nat.pow_succ]; omega⟩ : Pstep sf))
    (fun sf _ ⟨k, hKf, h2Kf, h2Klt, hother, hkf, hsf⟩ hn => by
      have hTf : sf.regs rT = T := by rw [hother _ (by decide) (by decide), hT]
      have hTle : T ≤ 2 ^ k := by rw [h2Kf, hTf] at hn; omega
      have hpow_k : 2 ^ k < 2 ^ ((M.timeCoeff + M.timeExp + 1) * (Nat.log2 m + 1)) := by
        calc 2 ^ k < 2 * T := h2Klt
          _ ≤ m ^ (M.timeCoeff + M.timeExp + 1) := h2T
          _ < (2 ^ (Nat.log2 m + 1)) ^ (M.timeCoeff + M.timeExp + 1) :=
              Nat.pow_lt_pow_left (lt_pow_succ_log2_cn m) (by omega)
          _ = 2 ^ ((M.timeCoeff + M.timeExp + 1) * (Nat.log2 m + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hk_lt_mul : k < (M.timeCoeff + M.timeExp + 1) * (Nat.log2 m + 1) :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_k
      have hl_pos : 1 ≤ Nat.log2 m + 1 := Nat.succ_pos _
      have hm_le : (M.timeCoeff + M.timeExp + 1) * (Nat.log2 m + 1) + 2 ≤ S.stkCap x.length := by
        rw [SCMachine.stkCap, hStk, nisanStkCoeff, nisanMemCoeff]
        have h1 : (M.timeCoeff + M.timeExp + 1) * (Nat.log2 m + 1) + 2 ≤
            (M.timeCoeff + M.timeExp + 1) * (Nat.log2 m + 1) + 2 * (Nat.log2 m + 1) := by nlinarith
        have h2 : M.timeCoeff + M.timeExp + 1 + 2 ≤ 2 * (M.timeCoeff + M.timeExp + 2) + 2 := by omega
        calc (M.timeCoeff + M.timeExp + 1) * (Nat.log2 m + 1) + 2
            ≤ (M.timeCoeff + M.timeExp + 1) * (Nat.log2 m + 1) + 2 * (Nat.log2 m + 1) := h1
          _ = (M.timeCoeff + M.timeExp + 1 + 2) * (Nat.log2 m + 1) := by ring
          _ ≤ (2 * (M.timeCoeff + M.timeExp + 2) + 2) * (Nat.log2 m + 1) := Nat.mul_le_mul_right _ h2
      have hmem_le : (M.timeCoeff + M.timeExp + 1) * (Nat.log2 m + 1) ≤ S.memCap x.length := by
        rw [SCMachine.memCap, hMem, nisanMemCoeff]; exact Nat.mul_le_mul_right _ (by omega)
      exact ⟨k, hKf, h2Kf, hTle, h2Klt, lt_of_lt_of_le hk_lt_mul hmem_le, by omega, hother, hkf, hsf⟩)
    T s hpc hInv0 (by omega)
  exact scReaches_mono hwhile (by omega) fun sf ⟨hpc', hex⟩ => ⟨by change sf.pc = off + 4; exact hpc', hex⟩

private theorem scInitReq1_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine)
    (hRegs : S.numRegs = M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M)
    (x : Word) {off k : Nat} (hFits : SCFits S.prog off scInitReq1)
    (hExit : off + scInitReq1.len < S.prog.length) (s : SCState) (hpc : s.pc = off)
    (hN : s.regs rN = M.configCount x.length) (h2K : s.regs rTwoK = 2 ^ k)
    (h2K_lt : 2 ^ k < 2 * M.timeBound x.length) :
    SCReachesBounded S x s (fun s' => s'.pc = off + scInitReq1.len ∧
      s'.regs rD2 = (M.configCount x.length) ^ 4 ∧
      s'.regs rGTmp1 = (M.configCount x.length) ^ 4 * (2 ^ k) ^ 2 ∧
      (∀ j, j ≠ rD2 → j ≠ rGTmp2 → j ≠ rGTmp1 → s'.regs j = s.regs j) ∧
      s'.keys = s.keys ∧ s'.stk = s.stk) 4 := by
  let m := x.length + 2; let B := lsRegBound S.spaceExp x.length; let N := M.configCount x.length
  obtain ⟨_, _, hN_le, _, h2T, hm_e0, _, _, _, _⟩ := nisan_word_bounds M hM x.length
  have hm_e0' : m ^ nisanE0 M < B := by dsimp only [B]; rw [hExp]; exact hm_e0
  have he_le : ∀ a, a ≤ 4 * (M.prog.length + M.spaceExp * M.numRegs) + 2 * (M.timeCoeff + M.timeExp + 1) →
      m ^ a < B := fun a ha =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by have := hM.2.1; dsimp [nisanE0]; nlinarith)) hm_e0'
  have h2k_le : 2 ^ k ≤ m ^ (M.timeCoeff + M.timeExp + 1) := le_of_lt (lt_of_lt_of_le h2K_lt h2T)
  have hN2_B : N * N < B := by
    have : N * N ≤ m ^ (2 * (M.prog.length + M.spaceExp * M.numRegs)) := by
      calc N * N = N ^ 2 := (pow_two N).symm
        _ ≤ (m ^ (M.prog.length + M.spaceExp * M.numRegs)) ^ 2 := Nat.pow_le_pow_left hN_le 2
        _ = m ^ (2 * (M.prog.length + M.spaceExp * M.numRegs)) := by rw [← Nat.pow_mul, Nat.mul_comm _ 2]
    exact lt_of_le_of_lt this (he_le _ (by omega))
  have hN4_B : N ^ 4 < B := by
    have : N ^ 4 ≤ m ^ (4 * (M.prog.length + M.spaceExp * M.numRegs)) := by
      calc N ^ 4 ≤ (m ^ (M.prog.length + M.spaceExp * M.numRegs)) ^ 4 := Nat.pow_le_pow_left hN_le 4
        _ = m ^ (4 * (M.prog.length + M.spaceExp * M.numRegs)) := by rw [← Nat.pow_mul, Nat.mul_comm _ 4]
    exact lt_of_le_of_lt this (he_le _ (by omega))
  have h2k2_B : (2 ^ k) * (2 ^ k) < B := by
    have : (2 ^ k) * (2 ^ k) ≤ m ^ (2 * (M.timeCoeff + M.timeExp + 1)) := by
      rw [← pow_two]; calc (2 ^ k) ^ 2 ≤ (m ^ (M.timeCoeff + M.timeExp + 1)) ^ 2 := Nat.pow_le_pow_left h2k_le 2
        _ = m ^ (2 * (M.timeCoeff + M.timeExp + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm _ 2]
    exact lt_of_le_of_lt this (he_le _ (by omega))
  have hprod_B : N ^ 4 * (2 ^ k) ^ 2 < B := by
    have : N ^ 4 * (2 ^ k) ^ 2 ≤ m ^ (4 * (M.prog.length + M.spaceExp * M.numRegs) +
        2 * (M.timeCoeff + M.timeExp + 1)) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul (by
        calc N ^ 4 ≤ (m ^ (M.prog.length + M.spaceExp * M.numRegs)) ^ 4 := Nat.pow_le_pow_left hN_le 4
          _ = m ^ (4 * (M.prog.length + M.spaceExp * M.numRegs)) := by rw [← Nat.pow_mul, Nat.mul_comm _ 4])
        (by
          calc (2 ^ k) ^ 2 ≤ (m ^ (M.timeCoeff + M.timeExp + 1)) ^ 2 := Nat.pow_le_pow_left h2k_le 2
            _ = m ^ (2 * (M.timeCoeff + M.timeExp + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm _ 2])
    exact lt_of_le_of_lt this (he_le _ le_rfl)
  have hl : scInitReq1.len = 4 := rfl
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ hr0 => Nat.lt_of_lt_of_le hr0 (by omega)
  rw [hl] at hExit ⊢
  obtain ⟨hf1, hf234⟩ := scFits_seq (hFits : SCFits S.prog off (.seq (scDet (.mul rD2 rN rN))
    (.seq (scDet (.mul rD2 rD2 rD2)) (.seq (scDet (.mul rGTmp2 rTwoK rTwoK)) (scDet (.mul rGTmp1 rD2 rGTmp2))))))
  rw [scDet_len] at hf234; obtain ⟨hf2, hf34⟩ := scFits_seq hf234
  rw [scDet_len] at hf34; obtain ⟨hf3, hf4⟩ := scFits_seq hf34; rw [scDet_len] at hf4
  have h1 := scReaches_detMul hf1 (by omega) s hpc (hk_lt _ (by decide)) (by rw [hN]; exact hN2_B)
  let P1 : SCState → Prop := fun s2 =>
    s2.pc = off + 1 + 1 ∧ s2.regs rD2 = N ^ 4 ∧
    (∀ j, j ≠ rD2 → s2.regs j = s.regs j) ∧ s2.keys = s.keys ∧ s2.stk = s.stk
  have hN4_B' : N * N * (N * N) < B := by rw [show N * N * (N * N) = N ^ 4 by ring]; exact hN4_B
  have h2 := scReaches_seq (R := P1) h1 fun s1 ⟨hp1, ho1, hne1, hk1, hs1⟩ =>
    scReaches_mono (scReaches_detMul hf2 (by omega) s1 hp1 (hk_lt _ (by decide)) (by rw [ho1, hN]; exact hN4_B')) le_rfl
      fun s2 ⟨hp2, ho2, hne2, hk2, hs2⟩ =>
        (⟨hp2, by rw [ho2, ho1, hN]; ring, fun j hj => by rw [hne2 _ hj, hne1 _ hj],
          hk2.trans hk1, hs2.trans hs1⟩ : P1 s2)
  let P2 : SCState → Prop := fun s3 =>
    s3.pc = off + 1 + 1 + 1 ∧ s3.regs rD2 = N ^ 4 ∧ s3.regs rGTmp2 = (2 ^ k) ^ 2 ∧
    (∀ j, j ≠ rD2 → j ≠ rGTmp2 → s3.regs j = s.regs j) ∧ s3.keys = s.keys ∧ s3.stk = s.stk
  have h3 := scReaches_seq (R := P2) h2 fun s2 ⟨hp2, hD2, hother2, hk2, hs2⟩ => by
    have h2K2 : s2.regs rTwoK = 2 ^ k := by rw [hother2 _ (by decide), h2K]
    refine scReaches_mono (scReaches_detMul hf3 (by omega) s2 hp2 (hk_lt _ (by decide))
      (by rw [h2K2]; exact h2k2_B)) le_rfl fun s3 ⟨hp3, ho3, hne3, hk3, hs3⟩ =>
        (⟨hp3, by rw [hne3 _ (by decide), hD2], by rw [ho3, h2K2, ← pow_two],
          fun j hj1 hj2 => by rw [hne3 _ hj2, hother2 _ hj1],
          hk3.trans hk2, hs3.trans hs2⟩ : P2 s3)
  let P3 : SCState → Prop := fun sf => sf.pc = off + 4 ∧
    sf.regs rD2 = (M.configCount x.length) ^ 4 ∧
    sf.regs rGTmp1 = (M.configCount x.length) ^ 4 * (2 ^ k) ^ 2 ∧
    (∀ j, j ≠ rD2 → j ≠ rGTmp2 → j ≠ rGTmp1 → sf.regs j = s.regs j) ∧
    sf.keys = s.keys ∧ sf.stk = s.stk
  exact scReaches_mono (scReaches_seq (R := P3) h3 fun s3 ⟨hp3, hD2_3, hG2_3, hother3, hk3, hs3⟩ =>
    scReaches_mono (scReaches_detMul hf4 (by omega) s3 hp3 (hk_lt _ (by decide))
      (by rw [hD2_3, hG2_3]; exact hprod_B)) le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        (⟨by omega, by rw [hnef _ (by decide), hD2_3], by rw [hof, hD2_3, hG2_3],
          fun j hj1 hj2 hj3 => by rw [hnef _ hj3, hother3 _ hj1 hj2],
          hkf.trans hk3, hsf.trans hs3⟩ : P3 sf)) (by omega) fun _ h => h

private theorem scInitReq_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine)
    (hRegs : S.numRegs = M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M)
    (x : Word) {off k : Nat} (hFits : SCFits S.prog off scInitReq)
    (hExit : off + scInitReq.len < S.prog.length) (s : SCState) (hpc : s.pc = off)
    (hN : s.regs rN = M.configCount x.length) (h2K : s.regs rTwoK = 2 ^ k)
    (h2K_lt : 2 ^ k < 2 * M.timeBound x.length) :
    SCReachesBounded S x s (fun s' => s'.pc = off + scInitReq.len ∧
      s'.regs rGTmp1 = 2 * (M.configCount x.length) ^ 4 * (6 * 2 ^ k) ^ 2 ∧
      s'.regs rRB = 1 ∧ s'.regs rD = 2 ∧
      (∀ j, j ≠ rD2 → j ≠ rGTmp2 → j ≠ rGTmp1 → j ≠ rRB → j ≠ rD → s'.regs j = s.regs j) ∧
      s'.keys = s.keys ∧ s'.stk = s.stk) 8 := by
  let m := x.length + 2; let B := lsRegBound S.spaceExp x.length; let N := M.configCount x.length
  obtain ⟨_, _, hN_le, _, h2T, hm_e0, _, _, _, h1B⟩ := nisan_word_bounds M hM x.length
  have hm_e0' : m ^ nisanE0 M < B := (by dsimp only [B]; rw [hExp]; exact hm_e0); have h144 : 144 ≤ m ^ 8 := by
    have : 2 ^ 8 ≤ m ^ 8 := Nat.pow_le_pow_left (by omega : 2 ≤ m) 8; omega
  have h72B : 72 < B := by
    have : 72 ≤ m ^ nisanE0 M := le_trans (by omega) (le_trans h144
      (Nat.pow_le_pow_right (by omega) (by dsimp [nisanE0]; omega)))
    exact lt_of_le_of_lt this hm_e0'
  have h2req_e0 : 2 * (2 * N ^ 4 * (6 * 2 ^ k) ^ 2) < m ^ nisanE0 M := by
    have h2k_le : 2 ^ k ≤ m ^ (M.timeCoeff + M.timeExp + 1) := le_of_lt (lt_of_lt_of_le h2K_lt h2T)
    have h1 : 2 * (2 * N ^ 4 * (6 * 2 ^ k) ^ 2) = 144 * (N ^ 4 * (2 ^ k) ^ 2) := by ring
    have h2 : N ^ 4 ≤ m ^ (4 * (M.prog.length + M.spaceExp * M.numRegs)) := by
      calc N ^ 4 ≤ (m ^ (M.prog.length + M.spaceExp * M.numRegs)) ^ 4 := Nat.pow_le_pow_left hN_le 4
        _ = m ^ (4 * (M.prog.length + M.spaceExp * M.numRegs)) := by rw [← Nat.pow_mul, Nat.mul_comm _ 4]
    have h3 : (2 ^ k) ^ 2 ≤ m ^ (2 * (M.timeCoeff + M.timeExp + 1)) := by
      calc (2 ^ k) ^ 2 ≤ (m ^ (M.timeCoeff + M.timeExp + 1)) ^ 2 := Nat.pow_le_pow_left h2k_le 2
        _ = m ^ (2 * (M.timeCoeff + M.timeExp + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm _ 2]
    have hexp_lt : 8 + (4 * (M.prog.length + M.spaceExp * M.numRegs) +
        2 * (M.timeCoeff + M.timeExp + 1)) < nisanE0 M := by
      have := hM.2.1; dsimp [nisanE0]; nlinarith
    calc 2 * (2 * N ^ 4 * (6 * 2 ^ k) ^ 2)
        = 144 * (N ^ 4 * (2 ^ k) ^ 2) := h1
      _ ≤ m ^ 8 * (m ^ (4 * (M.prog.length + M.spaceExp * M.numRegs)) * m ^ (2 * (M.timeCoeff + M.timeExp + 1))) :=
          Nat.mul_le_mul h144 (Nat.mul_le_mul h2 h3)
      _ = m ^ (8 + (4 * (M.prog.length + M.spaceExp * M.numRegs) +
            2 * (M.timeCoeff + M.timeExp + 1))) := by rw [Nat.pow_add, Nat.pow_add]
      _ < m ^ nisanE0 M := Nat.pow_lt_pow_right (by omega : 1 < m) hexp_lt
  have hreq_pos : 0 < 2 * N ^ 4 * (6 * 2 ^ k) ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (M.configCount_pos hM x.length)))
      (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
  have hreq_B : 2 * N ^ 4 * (6 * 2 ^ k) ^ 2 < B := lt_trans (by omega) (lt_trans h2req_e0 hm_e0')
  have h2B : 2 < B := lt_trans (by decide : 2 < 72) h72B; have hlen : scInitReq.len = 4 + 4 := rfl
  have hl1 : scInitReq1.len = 4 := rfl; have hl2 : scInitReq2.len = 4 := rfl
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ hr0 => Nat.lt_of_lt_of_le hr0 (by omega)
  rw [hlen] at hExit ⊢; obtain ⟨hfA, hfB⟩ := scFits_seq (hFits : SCFits S.prog off (.seq scInitReq1 scInitReq2))
  rw [hl1] at hfB; have hA := scInitReq1_spec M hM S hRegs hExp x hfA (by rw [hl1]; omega) s hpc hN h2K h2K_lt
  rw [hl1] at hA
  obtain ⟨hfB1, hfB234⟩ := scFits_seq (hfB : SCFits S.prog (off + 4) (.seq (scDet (.setConst rGTmp2 72))
    (.seq (scDet (.mul rGTmp1 rGTmp1 rGTmp2)) (.seq (scDet (.setConst rRB 1)) (scDet (.setConst rD 2))))))
  rw [scDet_len] at hfB234; obtain ⟨hfB2, hfB34⟩ := scFits_seq hfB234; rw [scDet_len] at hfB34
  obtain ⟨hfB3, hfB4⟩ := scFits_seq hfB34; rw [scDet_len] at hfB4
  have h1 := scReaches_seq hA fun s1 ⟨hp1, _, hG1, hother1, hk1, hs1⟩ =>
    scReaches_mono (scReaches_detSetConst hfB1 (by omega) s1 hp1 (hk_lt _ (by decide)) h72B) le_rfl
      fun s2 ⟨hp2, ho2, hne2, hk2, hs2⟩ =>
        (⟨hp2, by rw [hne2 _ (by decide), hG1], ho2,
          fun j hj1 hj2 hj3 => by rw [hne2 _ hj2, hother1 _ hj1 hj2 hj3],
          hk2.trans hk1, hs2.trans hs1⟩ :
          s2.pc = off + 4 + 1 ∧ s2.regs rGTmp1 = N ^ 4 * (2 ^ k) ^ 2 ∧ s2.regs rGTmp2 = 72 ∧
          (∀ j, j ≠ rD2 → j ≠ rGTmp2 → j ≠ rGTmp1 → s2.regs j = s.regs j) ∧
          s2.keys = s.keys ∧ s2.stk = s.stk)
  have h2 := scReaches_seq h1 fun s2 ⟨hp2, hG2, h72, hother2, hk2, hs2⟩ =>
    scReaches_mono (scReaches_detMul hfB2 (by omega) s2 hp2 (hk_lt _ (by decide))
      (by rw [hG2, h72]; simpa [show N ^ 4 * (2 ^ k) ^ 2 * 72 = 2 * N ^ 4 * (6 * 2 ^ k) ^ 2 by ring]
            using hreq_B)) le_rfl fun s3 ⟨hp3, ho3, hne3, hk3, hs3⟩ =>
        (⟨hp3, by rw [ho3, hG2, h72]; ring,
          fun j hj1 hj2 hj3 => by rw [hne3 _ hj3, hother2 _ hj1 hj2 hj3],
          hk3.trans hk2, hs3.trans hs2⟩ :
          s3.pc = off + 4 + 1 + 1 ∧ s3.regs rGTmp1 = 2 * N ^ 4 * (6 * 2 ^ k) ^ 2 ∧
          (∀ j, j ≠ rD2 → j ≠ rGTmp2 → j ≠ rGTmp1 → s3.regs j = s.regs j) ∧
          s3.keys = s.keys ∧ s3.stk = s.stk)
  let P3 : SCState → Prop := fun s4 =>
    s4.pc = off + 4 + 1 + 1 + 1 ∧ s4.regs rGTmp1 = 2 * N ^ 4 * (6 * 2 ^ k) ^ 2 ∧ s4.regs rRB = 1 ∧
    (∀ j, j ≠ rD2 → j ≠ rGTmp2 → j ≠ rGTmp1 → j ≠ rRB → s4.regs j = s.regs j) ∧
    s4.keys = s.keys ∧ s4.stk = s.stk
  have h3 := scReaches_seq (R := P3) h2 fun s3 ⟨hp3, hG3, hother3, hk3, hs3⟩ =>
    scReaches_mono (scReaches_detSetConst hfB3 (by omega) s3 hp3 (hk_lt _ (by decide))
      (by rw [hExp]; exact h1B)) le_rfl fun s4 ⟨hp4, ho4, hne4, hk4, hs4⟩ =>
        (⟨hp4, by rw [hne4 _ (by decide), hG3], ho4,
          fun j hj1 hj2 hj3 hj4 => by rw [hne4 _ hj4, hother3 _ hj1 hj2 hj3],
          by rw [hk4, hk3], by rw [hs4, hs3]⟩ : P3 s4)
  let P4 : SCState → Prop := fun sf =>
    sf.pc = off + (4 + 4) ∧ sf.regs rGTmp1 = 2 * N ^ 4 * (6 * 2 ^ k) ^ 2 ∧
    sf.regs rRB = 1 ∧ sf.regs rD = 2 ∧
    (∀ j, j ≠ rD2 → j ≠ rGTmp2 → j ≠ rGTmp1 → j ≠ rRB → j ≠ rD → sf.regs j = s.regs j) ∧
    sf.keys = s.keys ∧ sf.stk = s.stk
  exact scReaches_mono (scReaches_seq (R := P4) h3 fun s4 ⟨hp4, hG4, hRB4, hother4, hk4, hs4⟩ =>
    scReaches_mono (scReaches_detSetConst hfB4 (by omega) s4 hp4 (hk_lt _ (by decide)) h2B) le_rfl
      fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        (⟨by omega, by rw [hnef _ (by decide), hG4], by rw [hnef _ (by decide), hRB4], hof,
          fun j hj1 hj2 hj3 hj4 hj5 => by rw [hnef _ hj5, hother4 _ hj1 hj2 hj3 hj4],
          hkf.trans hk4, hsf.trans hs4⟩ : P4 sf))
    (by omega) fun _ h => h

private theorem scInitFinLoop_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine)
    (hRegs : S.numRegs = M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M)
    (x : Word) {off k : Nat} (hFits : SCFits S.prog off scInitFinLoop)
    (hExit : off + scInitFinLoop.len < S.prog.length) (s : SCState) (hpc : s.pc = off)
    (hTwo : s.regs rTwo = 2) (h2K_lt : 2 ^ k < 2 * M.timeBound x.length)
    (hReq : s.regs rGTmp1 = 2 * (M.configCount x.length) ^ 4 * (6 * 2 ^ k) ^ 2)
    (hRB1 : s.regs rRB = 1) (hD2 : s.regs rD = 2) :
    SCReachesBounded S x s (fun s' => s'.pc = off + scInitFinLoop.len ∧ ∃ rBits,
      1 ≤ rBits ∧ s'.regs rRB = rBits ∧ s'.regs rD = 2 ^ rBits ∧
      2 * (M.configCount x.length) ^ 4 * (6 * 2 ^ k) ^ 2 ≤ 2 ^ rBits ∧
      2 ^ rBits < (x.length + 2) ^ nisanE0 M ∧
      (∀ j, j ≠ rRB → j ≠ rD → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk)
      (4 * (x.length + 2) ^ nisanE0 M + 2) := by
  let m := x.length + 2; let B := lsRegBound S.spaceExp x.length; let N := M.configCount x.length
  let req := 2 * N ^ 4 * (6 * 2 ^ k) ^ 2
  obtain ⟨_, _, hN_le, _, h2T, hm_e0, _, _, _, _⟩ := nisan_word_bounds M hM x.length
  have hm_e0' : m ^ nisanE0 M < B := (by dsimp only [B]; rw [hExp]; exact hm_e0); have h144 : 144 ≤ m ^ 8 := by
    have : 2 ^ 8 ≤ m ^ 8 := Nat.pow_le_pow_left (by omega : 2 ≤ m) 8; omega
  have h2req_e0 : 2 * req < m ^ nisanE0 M := by
    have h2k_le : 2 ^ k ≤ m ^ (M.timeCoeff + M.timeExp + 1) := le_of_lt (lt_of_lt_of_le h2K_lt h2T)
    have h2 : N ^ 4 ≤ m ^ (4 * (M.prog.length + M.spaceExp * M.numRegs)) := by
      calc N ^ 4 ≤ (m ^ (M.prog.length + M.spaceExp * M.numRegs)) ^ 4 := Nat.pow_le_pow_left hN_le 4
        _ = m ^ (4 * (M.prog.length + M.spaceExp * M.numRegs)) := by rw [← Nat.pow_mul, Nat.mul_comm _ 4]
    have h3 : (2 ^ k) ^ 2 ≤ m ^ (2 * (M.timeCoeff + M.timeExp + 1)) := by
      calc (2 ^ k) ^ 2 ≤ (m ^ (M.timeCoeff + M.timeExp + 1)) ^ 2 := Nat.pow_le_pow_left h2k_le 2
        _ = m ^ (2 * (M.timeCoeff + M.timeExp + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm _ 2]
    have hexp_lt : 8 + (4 * (M.prog.length + M.spaceExp * M.numRegs) +
        2 * (M.timeCoeff + M.timeExp + 1)) < nisanE0 M := by
      have := hM.2.1; dsimp [nisanE0]; nlinarith
    calc 2 * req = 144 * (N ^ 4 * (2 ^ k) ^ 2) := by dsimp [req]; ring
      _ ≤ m ^ 8 * (m ^ (4 * (M.prog.length + M.spaceExp * M.numRegs)) *
            m ^ (2 * (M.timeCoeff + M.timeExp + 1))) := Nat.mul_le_mul h144 (Nat.mul_le_mul h2 h3)
      _ = m ^ (8 + (4 * (M.prog.length + M.spaceExp * M.numRegs) +
            2 * (M.timeCoeff + M.timeExp + 1))) := by rw [Nat.pow_add, Nat.pow_add]
      _ < m ^ nisanE0 M := Nat.pow_lt_pow_right (by omega : 1 < m) hexp_lt
  have h2req_B : 2 * req < B := lt_trans h2req_e0 hm_e0'; have hreq_72 : 72 ≤ req := by
    have hN1 : 1 ≤ N := M.configCount_pos hM x.length; have h2k1 : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    have : 1 ≤ N ^ 4 * (2 ^ k) ^ 2 := Nat.mul_pos (Nat.pow_pos hN1) (Nat.pow_pos h2k1)
    dsimp [req]; rw [show 2 * N ^ 4 * (6 * 2 ^ k) ^ 2 = 72 * (N ^ 4 * (2 ^ k) ^ 2) by ring]; omega
  have hlen4 : scInitFinLoop.len = 4 := rfl
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ hr0 => Nat.lt_of_lt_of_le hr0 (by omega)
  have hInv0 : ∃ rb, 1 ≤ rb ∧ s.regs rRB = rb ∧ s.regs rD = 2 ^ rb ∧ 2 ^ rb < 2 * req ∧
      (∀ j, j ≠ rRB → j ≠ rD → s.regs j = s.regs j) ∧ s.keys = s.keys ∧ s.stk = s.stk :=
    ⟨1, le_rfl, hRB1, by simpa using hD2, by omega, fun _ _ _ => rfl, rfl, rfl⟩
  have hwhile := scReaches_whileLt (M := S) (x := x) (off := off) (iReg := rD) (bndReg := rGTmp1)
    (body := .seq (scDet (.mul rD rD rTwo)) (scDet (.inc rRB))) hFits hExit
    (fun regs keys stk => ∃ rb, 1 ≤ rb ∧ regs rRB = rb ∧ regs rD = 2 ^ rb ∧ 2 ^ rb < 2 * req ∧
      (∀ j, j ≠ rRB → j ≠ rD → regs j = s.regs j) ∧ keys = s.keys ∧ stk = s.stk)
    (fun s' => ∃ rb, 1 ≤ rb ∧ s'.regs rRB = rb ∧ s'.regs rD = 2 ^ rb ∧ req ≤ 2 ^ rb ∧ 2 ^ rb < m ^ nisanE0 M ∧
      (∀ j, j ≠ rRB → j ≠ rD → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk)
    2
    (fun si hpsi ⟨rb, hrb1, hRBi, hDi, h2rb_lt, hother, hki, hsi⟩ hlt => by
      have hReqi : si.regs rGTmp1 = req := by rw [hother _ (by decide) (by decide), hReq]
      have hTwoi : si.regs rTwo = 2 := by rw [hother _ (by decide) (by decide), hTwo]
      have h2rb_lt_req : 2 ^ rb < req := by rw [hDi, hReqi] at hlt; exact hlt
      have h2rb1_B : 2 ^ (rb + 1) < B := lt_trans (by rw [Nat.pow_succ]; omega) h2req_B
      have hrb1_B : rb + 1 < B := lt_of_le_of_lt (by have := pow_add_two_ge_coeff (rb + 1) 0; simpa using this) h2rb1_B
      have hfBody := (scFits_while_parts (.whileLt rD rGTmp1)
        (fun nB nE => .det (.branchLt rD rGTmp1 nB nE)) _ rfl rfl hFits).2.1
      obtain ⟨hfB1, hfB2⟩ := scFits_seq hfBody; rw [scDet_len] at hfB2
      have hEx4 : off + 4 < S.prog.length := by rw [← hlen4]; exact hExit
      have hb1 := scReaches_detMul hfB1 (by omega) si hpsi (hk_lt _ (by decide))
        (by rw [hDi, hTwoi, ← Nat.pow_succ]; exact h2rb1_B)
      let Pstep : SCState → Prop := fun sf =>
        sf.pc = off + 1 + (1 + 1) ∧
        (∃ rb, 1 ≤ rb ∧ sf.regs rRB = rb ∧ sf.regs rD = 2 ^ rb ∧ 2 ^ rb < 2 * req ∧
          (∀ j, j ≠ rRB → j ≠ rD → sf.regs j = s.regs j) ∧ sf.keys = s.keys ∧ sf.stk = s.stk) ∧
        sf.regs rGTmp1 - sf.regs rD < si.regs rGTmp1 - si.regs rD
      exact scReaches_seq (R := Pstep) hb1 fun s1 ⟨hp1, ho1, hne1, hk1, hs1⟩ => by
        have hRBs1 : s1.regs rRB = rb := by rw [hne1 _ (by decide), hRBi]
        refine scReaches_mono (scReaches_detInc hfB2 (by omega) s1 hp1 (hk_lt _ (by decide))
          (by rw [hRBs1]; exact hrb1_B)) le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ => ?_
        have hD_f : sf.regs rD = 2 ^ (rb + 1) := by rw [hnef _ (by decide), ho1, hDi, hTwoi, Nat.pow_succ]
        have hReq_f : sf.regs rGTmp1 = req := (by rw [hnef _ (by decide), hne1 _ (by decide), hReqi])
        exact (⟨by omega,
          ⟨rb + 1, by omega, by rw [hof, hRBs1], hD_f, by rw [Nat.pow_succ]; omega,
            fun j hj1 hj2 => by rw [hnef _ hj1, hne1 _ hj2, hother _ hj1 hj2],
            hkf.trans (hk1.trans hki), hsf.trans (hs1.trans hsi)⟩,
          by rw [hReq_f, hD_f, hReqi, hDi, Nat.pow_succ]; have := Nat.pow_pos (by decide : 0 < 2) (n := rb); omega⟩ :
          Pstep sf))
    (fun sf _ ⟨rb, hrb1, hRBf, hDf, h2rb_lt, hother, hkf, hsf⟩ hn => by
      have hReqf : sf.regs rGTmp1 = req := by rw [hother _ (by decide) (by decide), hReq]
      have hle : req ≤ 2 ^ rb := by rw [hDf, hReqf] at hn; omega
      exact ⟨rb, hrb1, hRBf, hDf, hle, lt_trans h2rb_lt h2req_e0, hother, hkf, hsf⟩)
    (m ^ nisanE0 M) s hpc hInv0 (by dsimp only [req, N] at h2req_e0 ⊢; rw [hReq, hD2]; omega)
  exact scReaches_mono hwhile (by dsimp only [m]; omega) fun sf ⟨hpc', hex⟩ =>
    ⟨by change sf.pc = off + 4; exact hpc', hex⟩

private theorem scInitFinTail_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine)
    (hRegs : S.numRegs = M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M)
    (x : Word) {off k rBits : Nat} (hFits : SCFits S.prog off scInitFinTail)
    (hExit : off + scInitFinTail.len < S.prog.length) (s : SCState) (hpc : s.pc = off)
    (h2K : s.regs rTwoK = 2 ^ k) (h2K_lt : 2 ^ k < 2 * M.timeBound x.length)
    (hD : s.regs rD = 2 ^ rBits) (hDe0 : 2 ^ rBits < (x.length + 2) ^ nisanE0 M) :
    SCReachesBounded S x s (fun s' => s'.pc = off + scInitFinTail.len ∧
      s'.regs rDeltaDen = 6 * 2 ^ k ∧ s'.regs rD2 = (2 ^ rBits) ^ 2 ∧
      s'.regs rCandLim = (2 ^ rBits) ^ 3 ∧ s'.regs rLvl = 0 ∧
      (∀ j, j ≠ rDeltaDen → j ≠ rD2 → j ≠ rCandLim → j ≠ rLvl → s'.regs j = s.regs j) ∧
      s'.keys = s.keys ∧ s'.stk = s.stk) 5 := by
  let m := x.length + 2; let B := lsRegBound S.spaceExp x.length
  obtain ⟨_, _, _, _, h2T, hm_e0, hm_2e0, hm_3e0, _, h1B⟩ := nisan_word_bounds M hM x.length
  have hm_e0' : m ^ nisanE0 M < B := by dsimp only [B]; rw [hExp]; exact hm_e0
  have hm_2e0' : m ^ (2 * nisanE0 M) < B := by dsimp only [B]; rw [hExp]; exact hm_2e0
  have hm_3e0' : m ^ (3 * nisanE0 M) < B := by dsimp only [B]; rw [hExp]; exact hm_3e0
  have h6B : 6 < B := lt_of_le_of_lt (by
    have : 2 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have := Nat.pow_le_pow_right (by omega : 1 ≤ m) (by dsimp [nisanE0]; omega : 3 ≤ nisanE0 M); omega) hm_e0'
  have hdelta_B : 6 * 2 ^ k < B := by
    have h1 : 6 ≤ m ^ 3 := by
      have : 2 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega
    have h2k_le : 2 ^ k ≤ m ^ (M.timeCoeff + M.timeExp + 1) := le_of_lt (lt_of_lt_of_le h2K_lt h2T)
    have hlt : 3 + (M.timeCoeff + M.timeExp + 1) ≤ nisanE0 M := by dsimp [nisanE0]; omega
    calc 6 * 2 ^ k ≤ m ^ 3 * m ^ (M.timeCoeff + M.timeExp + 1) := Nat.mul_le_mul h1 h2k_le
      _ = m ^ (3 + (M.timeCoeff + M.timeExp + 1)) := (Nat.pow_add _ _ _).symm
      _ ≤ m ^ nisanE0 M := Nat.pow_le_pow_right (by omega) hlt
      _ < B := hm_e0'
  have hD2_B : 2 ^ rBits * 2 ^ rBits < B := by
    rw [← pow_two]
    calc (2 ^ rBits) ^ 2 < (m ^ nisanE0 M) ^ 2 := Nat.pow_lt_pow_left hDe0 (by decide)
      _ = m ^ (2 * nisanE0 M) := by rw [← Nat.pow_mul, Nat.mul_comm _ 2]
      _ < B := hm_2e0'
  have hD3_B : (2 ^ rBits) ^ 2 * 2 ^ rBits < B := by
    rw [show (2 ^ rBits) ^ 2 * 2 ^ rBits = (2 ^ rBits) ^ 3 by ring]
    calc (2 ^ rBits) ^ 3 < (m ^ nisanE0 M) ^ 3 := Nat.pow_lt_pow_left hDe0 (by decide)
      _ = m ^ (3 * nisanE0 M) := by rw [← Nat.pow_mul, Nat.mul_comm _ 3]
      _ < B := hm_3e0'
  have hlen5 : scInitFinTail.len = 5 := rfl
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ hr0 => Nat.lt_of_lt_of_le hr0 (by omega)
  rw [hlen5] at hExit ⊢
  obtain ⟨hf1, hf2345⟩ := scFits_seq (hFits : SCFits S.prog off (.seq (scDet (.setConst rDeltaDen 6))
    (.seq (scDet (.mul rDeltaDen rDeltaDen rTwoK)) (.seq (scDet (.mul rD2 rD rD))
      (.seq (scDet (.mul rCandLim rD2 rD)) (scDet (.setConst rLvl 0)))))))
  rw [scDet_len] at hf2345; obtain ⟨hf2, hf345⟩ := scFits_seq hf2345
  rw [scDet_len] at hf345; obtain ⟨hf3, hf45⟩ := scFits_seq hf345
  rw [scDet_len] at hf45; obtain ⟨hf4, hf5⟩ := scFits_seq hf45; rw [scDet_len] at hf5
  have h1 := scReaches_detSetConst hf1 (by omega) s hpc (hk_lt _ (by decide)) h6B
  have h2 := scReaches_seq h1 fun s2 ⟨hp2, ho2, hne2, hk2, hs2⟩ => by
    have h2Ks2 : s2.regs rTwoK = 2 ^ k := by rw [hne2 _ (by decide), h2K]
    refine scReaches_mono (scReaches_detMul hf2 (by omega) s2 hp2 (hk_lt _ (by decide))
      (by rw [ho2, h2Ks2]; exact hdelta_B)) le_rfl fun s3 ⟨hp3, ho3, hne3, hk3, hs3⟩ =>
        (⟨hp3, by rw [ho3, ho2, h2Ks2],
          fun j hj1 => by rw [hne3 _ hj1, hne2 _ hj1],
          hk3.trans hk2, hs3.trans hs2⟩ :
          s3.pc = off + 1 + 1 ∧ s3.regs rDeltaDen = 6 * 2 ^ k ∧
          (∀ j, j ≠ rDeltaDen → s3.regs j = s.regs j) ∧ s3.keys = s.keys ∧ s3.stk = s.stk)
  have h3 := scReaches_seq h2 fun s3 ⟨hp3, hdd3, hother3, hk3, hs3⟩ => by
    have hD3 : s3.regs rD = 2 ^ rBits := by rw [hother3 _ (by decide), hD]
    refine scReaches_mono (scReaches_detMul hf3 (by omega) s3 hp3 (hk_lt _ (by decide))
      (by rw [hD3]; exact hD2_B)) le_rfl fun s4 ⟨hp4, ho4, hne4, hk4, hs4⟩ =>
        (⟨hp4, by rw [hne4 _ (by decide), hdd3], by rw [ho4, hD3, ← pow_two],
          fun j hj1 hj2 => by rw [hne4 _ hj2, hother3 _ hj1],
          hk4.trans hk3, hs4.trans hs3⟩ :
          s4.pc = off + 1 + 1 + 1 ∧ s4.regs rDeltaDen = 6 * 2 ^ k ∧ s4.regs rD2 = (2 ^ rBits) ^ 2 ∧
          (∀ j, j ≠ rDeltaDen → j ≠ rD2 → s4.regs j = s.regs j) ∧ s4.keys = s.keys ∧ s4.stk = s.stk)
  have h4 := scReaches_seq h3 fun s4 ⟨hp4, hdd4, hD24, hother4, hk4, hs4⟩ => by
    have hD4 : s4.regs rD = 2 ^ rBits := by rw [hother4 _ (by decide) (by decide), hD]
    refine scReaches_mono (scReaches_detMul hf4 (by omega) s4 hp4 (hk_lt _ (by decide))
      (by rw [hD24, hD4]; exact hD3_B)) le_rfl fun s5 ⟨hp5, ho5, hne5, hk5, hs5⟩ =>
        (⟨hp5, by rw [hne5 _ (by decide), hdd4], by rw [hne5 _ (by decide), hD24],
          by rw [ho5, hD24, hD4]; ring,
          fun j hj1 hj2 hj3 => by rw [hne5 _ hj3, hother4 _ hj1 hj2],
          hk5.trans hk4, hs5.trans hs4⟩ :
          s5.pc = off + 1 + 1 + 1 + 1 ∧ s5.regs rDeltaDen = 6 * 2 ^ k ∧
          s5.regs rD2 = (2 ^ rBits) ^ 2 ∧ s5.regs rCandLim = (2 ^ rBits) ^ 3 ∧
          (∀ j, j ≠ rDeltaDen → j ≠ rD2 → j ≠ rCandLim → s5.regs j = s.regs j) ∧
          s5.keys = s.keys ∧ s5.stk = s.stk)
  exact scReaches_mono (scReaches_seq h4 fun s5 ⟨hp5, hdd5, hD25, hC5, hother5, hk5, hs5⟩ =>
    scReaches_mono (scReaches_detSetConst hf5 (by omega) s5 hp5 (hk_lt _ (by decide))
      (lt_trans Nat.zero_lt_one (by rw [hExp]; exact h1B))) le_rfl
      fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨by omega, by rw [hnef _ (by decide), hdd5], by rw [hnef _ (by decide), hD25],
          by rw [hnef _ (by decide), hC5], hof,
          fun j hj1 hj2 hj3 hj4 => by rw [hnef _ hj4, hother5 _ hj1 hj2 hj3],
          hkf.trans hk5, hsf.trans hs5⟩)
    (by omega) fun _ h => h

private theorem scInitFin_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine)
    (hRegs : S.numRegs = M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M)
    (x : Word) {off k : Nat} (hFits : SCFits S.prog off scInitFin)
    (hExit : off + scInitFin.len < S.prog.length) (s : SCState) (hpc : s.pc = off)
    (hTwo : s.regs rTwo = 2) (h2K : s.regs rTwoK = 2 ^ k) (h2K_lt : 2 ^ k < 2 * M.timeBound x.length)
    (hReq : s.regs rGTmp1 = 2 * (M.configCount x.length) ^ 4 * (6 * 2 ^ k) ^ 2)
    (hRB1 : s.regs rRB = 1) (hD2 : s.regs rD = 2) :
    SCReachesBounded S x s (fun s' => s'.pc = off + scInitFin.len ∧ ∃ rBits,
      1 ≤ rBits ∧ s'.regs rRB = rBits ∧ s'.regs rD = 2 ^ rBits ∧
      s'.regs rDeltaDen = 6 * 2 ^ k ∧ s'.regs rD2 = (2 ^ rBits) ^ 2 ∧
      s'.regs rCandLim = (2 ^ rBits) ^ 3 ∧ s'.regs rLvl = 0 ∧
      2 * (M.configCount x.length) ^ 4 * (6 * 2 ^ k) ^ 2 ≤ 2 ^ rBits ∧
      2 ^ rBits < (x.length + 2) ^ nisanE0 M ∧
      (∀ j, j ≠ rRB → j ≠ rD → j ≠ rDeltaDen → j ≠ rD2 → j ≠ rCandLim → j ≠ rLvl → s'.regs j = s.regs j) ∧
      s'.keys = s.keys ∧ s'.stk = s.stk) (4 * (x.length + 2) ^ nisanE0 M + 8) := by
  have hlen : scInitFin.len = 4 + 5 := rfl
  have hl1 : scInitFinLoop.len = 4 := rfl; have hl2 : scInitFinTail.len = 5 := rfl; rw [hlen] at hExit ⊢
  obtain ⟨hfL, hfT⟩ := scFits_seq (hFits : SCFits S.prog off (.seq scInitFinLoop scInitFinTail)); rw [hl1] at hfT
  have hL := scInitFinLoop_spec M hM S hRegs hExp x hfL (by rw [hl1]; omega) s hpc hTwo h2K_lt hReq hRB1 hD2
  rw [hl1] at hL
  exact scReaches_mono (scReaches_seq hL fun s1 ⟨hp1, rBits, hrb1, hRB1', hD1, hge, he0, hother1, hk1, hs1⟩ => by
    have h2Ks1 : s1.regs rTwoK = 2 ^ k := by rw [hother1 _ (by decide) (by decide), h2K]
    have hT' := scInitFinTail_spec M hM S hRegs hExp x hfT (by rw [hl2]; omega) s1 hp1 h2Ks1 h2K_lt hD1 he0
    rw [hl2] at hT'; exact scReaches_mono hT' le_rfl fun sf ⟨hpf, hddf, hD2f, hCf, hLf, hother2, hkf, hsf⟩ =>
      ⟨hpf, rBits, hrb1, by rw [hother2 _ (by decide) (by decide) (by decide) (by decide), hRB1'],
        by rw [hother2 _ (by decide) (by decide) (by decide) (by decide), hD1],
        hddf, hD2f, hCf, hLf, hge, he0,
        fun j hj1 hj2 hj3 hj4 hj5 hj6 => by rw [hother2 _ hj3 hj4 hj5 hj6, hother1 _ hj1 hj2],
        hkf.trans hk1, hsf.trans hs1⟩) (by omega) fun _ h => h

/-- Correctness and polynomial step bound for `scInitParams M`. -/
theorem scInitParams_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine)
    (hRegs : S.numRegs = M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M)
    (hMem : S.memCoeff = nisanMemCoeff M) (hStk : S.stkCoeff = nisanStkCoeff M)
    (x : Word) {off : Nat} (hFits : SCFits S.prog off (scInitParams M))
    (hExit : off + (scInitParams M).len < S.prog.length) (s : SCState) (hpc : s.pc = off) (hz : s.regs rZero = 0) :
    SCReachesBounded S x s (fun s' => s'.pc = off + (scInitParams M).len ∧
      ∃ k rBits, NisanInitOut M S x.length k rBits s'.regs ∧ s'.keys = s.keys ∧ s'.stk = s.stk)
      (5 * (x.length + 2) ^ nisanE0 M + 4 * M.timeBound x.length + 2 * M.spaceExp + 2 * M.numRegs +
        2 * M.timeExp + 40) := by
  have h1 : (scInitParams M).len = (scInitBase M).len + (4 + (8 + 9)) := rfl; have hl2K : scInitTwoK.len = 4 := rfl
  have hlReq : scInitReq.len = 8 := rfl; have hlFin : scInitFin.len = 9 := rfl; rw [h1] at hExit ⊢
  obtain ⟨hfB, hf2KR⟩ := scFits_seq (hFits : SCFits S.prog off (.seq (scInitBase M)
    (.seq scInitTwoK (.seq scInitReq scInitFin))))
  obtain ⟨hf2K, hfRF⟩ := scFits_seq hf2KR; rw [hl2K] at hfRF; obtain ⟨hfReq, hfFin⟩ := scFits_seq hfRF
  rw [hlReq] at hfFin; have hb := scInitBase_spec M hM S hRegs hExp x hfB (by omega) s hpc hz
  have h2 := scReaches_seq hb fun s1 ⟨hp1, hz1, ho1, ht1, hn21, hB1, hBP1, hN1, hT1, hK1, h2K1, hk1, hs1⟩ => by
    have h2K' := scInitTwoK_spec M hM S hRegs hExp hMem hStk x hf2K (by rw [hl2K]; omega) s1 hp1 ht1 hT1 hK1 h2K1
    rw [hl2K] at h2K'
    refine scReaches_mono h2K' le_rfl fun s2 ⟨hp2, k, hK2, h2K2, hTle2, h2Klt2, hkm, hks, hoth, hk2, hs2⟩ => by
      have he : ∀ j, j ≠ rK → j ≠ rTwoK → s2.regs j = s1.regs j := hoth
      exact (⟨hp2, by rw [he _ (by decide) (by decide), hz1], by rw [he _ (by decide) (by decide), ho1],
        by rw [he _ (by decide) (by decide), ht1], by rw [he _ (by decide) (by decide), hn21],
        by rw [he _ (by decide) (by decide), hB1], by rw [he _ (by decide) (by decide), hBP1],
        by rw [he _ (by decide) (by decide), hN1], by rw [he _ (by decide) (by decide), hT1],
        k, hK2, h2K2, hTle2, h2Klt2, hkm, hks, hk2.trans hk1, hs2.trans hs1⟩ :
        s2.pc = off + (scInitBase M).len + 4 ∧ s2.regs rZero = 0 ∧ s2.regs rOne = 1 ∧ s2.regs rTwo = 2 ∧
        s2.regs rN2 = x.length + 2 ∧ s2.regs rBold = lsRegBound M.spaceExp x.length ∧
        s2.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧
        s2.regs rN = M.configCount x.length ∧ s2.regs rT = M.timeBound x.length ∧
        ∃ k, s2.regs rK = k ∧ s2.regs rTwoK = 2 ^ k ∧ M.timeBound x.length ≤ 2 ^ k ∧
        2 ^ k < 2 * M.timeBound x.length ∧ k < S.memCap x.length ∧ k + 2 ≤ S.stkCap x.length ∧
        s2.keys = s.keys ∧ s2.stk = s.stk)
  have h3 := scReaches_seq h2 fun s2 ⟨hp2, hz2, ho2, ht2, hn22, hB2, hBP2, hN2, hT2, k,
      hK2, h2K2, hTle2, h2Klt2, hkm, hks, hk2, hs2⟩ => by
    have hr' := scInitReq_spec M hM S hRegs hExp x hfReq (by rw [hlReq]; omega) s2 hp2 hN2 h2K2 h2Klt2
    rw [hlReq] at hr'; refine scReaches_mono hr' le_rfl fun s3 ⟨hp3, hReq3, hRB3, hD3, hoth, hk3, hs3⟩ => by
      have he : ∀ j, j ≠ rD2 → j ≠ rGTmp2 → j ≠ rGTmp1 → j ≠ rRB → j ≠ rD → s3.regs j = s2.regs j := hoth
      have hc : ∀ j, j ≤ rTwoK ∨ j = rBoldPow → s3.regs j = s2.regs j := fun j hj =>
        he j (by dsimp [rD2, rTwoK, rBoldPow] at hj ⊢; omega) (by dsimp [rGTmp2, rTwoK, rBoldPow] at hj ⊢; omega)
          (by dsimp [rGTmp1, rTwoK, rBoldPow] at hj ⊢; omega) (by dsimp [rRB, rTwoK, rBoldPow] at hj ⊢; omega)
          (by dsimp [rD, rTwoK, rBoldPow] at hj ⊢; omega)
      exact (⟨hp3, by rw [hc _ (Or.inl (by decide)), hz2], by rw [hc _ (Or.inl (by decide)), ho2],
        by rw [hc _ (Or.inl (by decide)), ht2], by rw [hc _ (Or.inl (by decide)), hn22],
        by rw [hc _ (Or.inl (by decide)), hB2], by rw [hc _ (Or.inr rfl), hBP2],
        by rw [hc _ (Or.inl (by decide)), hN2], by rw [hc _ (Or.inl (by decide)), hT2],
        k, by rw [hc _ (Or.inl (by decide)), hK2], by rw [hc _ (Or.inl (by decide)), h2K2],
        hReq3, hRB3, hD3, hTle2, h2Klt2, hkm, hks, hk3.trans hk2, hs3.trans hs2⟩ :
        s3.pc = off + (scInitBase M).len + 4 + 8 ∧ s3.regs rZero = 0 ∧ s3.regs rOne = 1 ∧ s3.regs rTwo = 2 ∧
        s3.regs rN2 = x.length + 2 ∧ s3.regs rBold = lsRegBound M.spaceExp x.length ∧
        s3.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs ∧
        s3.regs rN = M.configCount x.length ∧ s3.regs rT = M.timeBound x.length ∧
        ∃ k, s3.regs rK = k ∧ s3.regs rTwoK = 2 ^ k ∧
        s3.regs rGTmp1 = 2 * (M.configCount x.length) ^ 4 * (6 * 2 ^ k) ^ 2 ∧
        s3.regs rRB = 1 ∧ s3.regs rD = 2 ∧ M.timeBound x.length ≤ 2 ^ k ∧
        2 ^ k < 2 * M.timeBound x.length ∧ k < S.memCap x.length ∧ k + 2 ≤ S.stkCap x.length ∧
        s3.keys = s.keys ∧ s3.stk = s.stk)
  let Pfin : SCState → Prop := fun s' => s'.pc = off + ((scInitBase M).len + (4 + (8 + 9))) ∧
    ∃ k rBits, NisanInitOut M S x.length k rBits s'.regs ∧ s'.keys = s.keys ∧ s'.stk = s.stk
  have h4 := scReaches_seq h3 fun s3 ⟨hp3, hz3, ho3, ht3, hn23, hB3, hBP3, hN3, hT3, k,
      hK3, h2K3, hReq3, hRB3, hD3, hTle3, h2Klt3, hkm, hks, hk3, hs3⟩ => by
    have hfin' := scInitFin_spec M hM S hRegs hExp x hfFin (by rw [hlFin]; omega) s3 hp3 ht3 h2K3 h2Klt3 hReq3 hRB3 hD3
    rw [hlFin] at hfin'; refine scReaches_mono hfin' le_rfl
      fun sf ⟨hpf, rBits, hrb1, hRBf, hDf, hddf, hD2f, hCf, hLf, hge, he0, hoth, hkf, hsf⟩ => by
        have hc : ∀ j, j ≤ rTwoK ∨ j = rBoldPow → sf.regs j = s3.regs j := fun j hj =>
          hoth j (by dsimp [rRB, rTwoK, rBoldPow] at hj ⊢; omega) (by dsimp [rD, rTwoK, rBoldPow] at hj ⊢; omega)
            (by dsimp [rDeltaDen, rTwoK, rBoldPow] at hj ⊢; omega) (by dsimp [rD2, rTwoK, rBoldPow] at hj ⊢; omega)
            (by dsimp [rCandLim, rTwoK, rBoldPow] at hj ⊢; omega) (by dsimp [rLvl, rTwoK, rBoldPow] at hj ⊢; omega)
        exact (⟨by omega, k, rBits,
          ⟨by rw [hc _ (Or.inl (by decide)), hz3], by rw [hc _ (Or.inl (by decide)), ho3],
           by rw [hc _ (Or.inl (by decide)), ht3], by rw [hc _ (Or.inl (by decide)), hn23],
           by rw [hc _ (Or.inl (by decide)), hB3], by rw [hc _ (Or.inr rfl), hBP3],
           by rw [hc _ (Or.inl (by decide)), hN3], by rw [hc _ (Or.inl (by decide)), hT3],
           by rw [hc _ (Or.inl (by decide)), hK3], by rw [hc _ (Or.inl (by decide)), h2K3],
           hRBf, hrb1, hDf, hddf, hD2f, hCf, hLf, hTle3, h2Klt3, hge, he0, hkm, hks⟩,
          hkf.trans hk3, hsf.trans hs3⟩ : Pfin sf)
  exact scReaches_mono h4 (by omega) fun _ h => h

/-! ## Section 7: Compiled Toeplitz Hash Circuit & Parameter Bounds -/

private abbrev toeplitzInnerList : List SCBlock :=
  [ scDet (.add rHTmp1 rLoopI rLoopJ),
    .atom (fun nxt => .bitTest rHTmp1 rMatKey rHTmp1 nxt),
    .atom (fun nxt => .bitTest rHTmp2 rVecB rLoopJ nxt),
    scDet (.mul rHTmp1 rHTmp1 rHTmp2),
    scDet (.add rParity rParity rHTmp1),
    scDet (.inc rLoopJ) ]

private def scToeplitzInner : SCBlock :=
  .whileLt rLoopJ rRB (scSeqList toeplitzInnerList)

private abbrev toeplitzOuterList : List SCBlock :=
  [ scDet (.setConst rParity 0),
    scDet (.setConst rLoopJ 0),
    scToeplitzInner,
    scDet (.divMod rHTmp1 rParity rParity rTwo),
    .atom (fun nxt => .bitTest rHTmp1 rHTmp3 rLoopI nxt),
    .ifEq rParity rHTmp1 (scDet (.setConst rParity 0)) (scDet (.setConst rParity 1)),
    scDet (.mul rHTmp1 rParity rPow2i),
    scDet (.add rHashOut rHashOut rHTmp1),
    scDet (.mul rPow2i rPow2i rTwo),
    scDet (.inc rLoopI) ]

private def scToeplitzOuterBody : SCBlock := scSeqList toeplitzOuterList

private abbrev toeplitzHashList : List SCBlock :=
  [ scDet (.divMod rMatKey rHTmp3 rEvalKey rD),
    scDet (.setConst rHashOut 0),
    scDet (.setConst rPow2i 1),
    scDet (.setConst rLoopI 0),
    .whileLt rLoopI rRB scToeplitzOuterBody ]

/-- Compiled block computing `toeplitzHashNat` in `O(rBits²)` steps. -/
def scToeplitzHash : SCBlock := scSeqList toeplitzHashList

private theorem scBlock_valid_atom' {r off lim : Nat} {mk : Nat → SCInstr}
    (h : (mk (off + 1)).valid r lim = true) : (SCBlock.atom mk).Valid r off lim := by
  intro ins hins; simp only [scCompile, List.mem_singleton] at hins; subst hins; exact h

/-- Register and jump validity of `scToeplitzHash`. -/
theorem scBlock_valid_toeplitzHash {r off lim : Nat} (hr : 48 ≤ r)
    (hExit : off + scToeplitzHash.len < lim) : scToeplitzHash.Valid r off lim := by
  have hr0 : ∀ x0, x0 < 48 → x0 < r := fun _ hx => Nat.lt_of_lt_of_le hx hr
  have hvInner : ∀ o l, o + scToeplitzInner.len < l → scToeplitzInner.Valid r o l := by
    intro o l ho; have hli : scToeplitzInner.len = 1 + 6 + 1 := rfl; rw [hli] at ho
    refine scBlock_valid_whileLt (by omega) (hr0 rLoopJ (by decide)) (hr0 rRB (by decide))
      (by change o + (1 + 6 + 1) < l; exact ho)
      (scBlock_valid_seqList (by omega) toeplitzInnerList _ l (by change o + 1 + 6 < l; omega) fun b hb o' l' ho' => ?_)
    rcases (by simpa [toeplitzInnerList, List.mem_cons] using hb :
        b = scDet (.add rHTmp1 rLoopI rLoopJ) ∨ b = .atom (fun nxt => .bitTest rHTmp1 rMatKey rHTmp1 nxt) ∨
        b = .atom (fun nxt => .bitTest rHTmp2 rVecB rLoopJ nxt) ∨ b = scDet (.mul rHTmp1 rHTmp1 rHTmp2) ∨
        b = scDet (.add rParity rParity rHTmp1) ∨ b = scDet (.inc rLoopJ)) with
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp [SCBlock.len, scDet] at ho'; all_goals first
      | exact scBlock_valid_det (by simp [LSInstr.valid, hr0 rHTmp1 (by decide), hr0 rLoopI (by decide),
          hr0 rLoopJ (by decide), hr0 rHTmp2 (by decide), hr0 rParity (by decide)]; omega)
      | exact scBlock_valid_atom' (by simp [SCInstr.valid, hr0 rHTmp1 (by decide), hr0 rMatKey (by decide),
          hr0 rHTmp2 (by decide), hr0 rVecB (by decide), hr0 rLoopJ (by decide)]; omega)
  have hvOuter : ∀ o l, o + scToeplitzOuterBody.len < l → scToeplitzOuterBody.Valid r o l := by
    intro o l ho; dsimp only [scToeplitzOuterBody] at ho ⊢
    refine scBlock_valid_seqList (by omega) toeplitzOuterList _ l ho fun b hb o' l' ho' => ?_
    rcases (by simpa [toeplitzOuterList, List.mem_cons] using hb :
        b = scDet (.setConst rParity 0) ∨ b = scDet (.setConst rLoopJ 0) ∨ b = scToeplitzInner ∨
        b = scDet (.divMod rHTmp1 rParity rParity rTwo) ∨
        b = .atom (fun nxt => .bitTest rHTmp1 rHTmp3 rLoopI nxt) ∨
        b = .ifEq rParity rHTmp1 (scDet (.setConst rParity 0)) (scDet (.setConst rParity 1)) ∨
        b = scDet (.mul rHTmp1 rParity rPow2i) ∨ b = scDet (.add rHashOut rHashOut rHTmp1) ∨
        b = scDet (.mul rPow2i rPow2i rTwo) ∨ b = scDet (.inc rLoopI)) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact scBlock_valid_det (by
        dsimp [SCBlock.len, scDet] at ho'; simp [LSInstr.valid, hr0 rParity (by decide)]; omega)
    · exact scBlock_valid_det (by
        dsimp [SCBlock.len, scDet] at ho'; simp [LSInstr.valid, hr0 rLoopJ (by decide)]; omega)
    · exact hvInner o' l' ho'
    · exact scBlock_valid_det (by
        dsimp [SCBlock.len, scDet] at ho'
        simp [LSInstr.valid, hr0 rHTmp1 (by decide), hr0 rParity (by decide), hr0 rTwo (by decide)]; omega)
    · exact scBlock_valid_atom' (by
        dsimp [SCBlock.len] at ho'; simp [SCInstr.valid, hr0 rHTmp1 (by decide), hr0 rHTmp3 (by decide),
          hr0 rLoopI (by decide)]; omega)
    · have hc : (SCBlock.ifEq rParity rHTmp1 (scDet (.setConst rParity 0))
          (scDet (.setConst rParity 1))).len = 4 := rfl
      rw [hc] at ho'
      exact scBlock_valid_ifEq (by omega) (hr0 rParity (by decide)) (hr0 rHTmp1 (by decide)) (by rw [hc]; exact ho')
        (scBlock_valid_det (by simp [LSInstr.valid, hr0 rParity (by decide)]; omega))
        (scBlock_valid_det (by
          dsimp [SCBlock.len, scDet] at ho' ⊢; simp [LSInstr.valid, hr0 rParity (by decide)]; omega))
    · exact scBlock_valid_det (by
        dsimp [SCBlock.len, scDet] at ho'
        simp [LSInstr.valid, hr0 rHTmp1 (by decide), hr0 rParity (by decide), hr0 rPow2i (by decide)]; omega)
    · exact scBlock_valid_det (by
        dsimp [SCBlock.len, scDet] at ho'; simp [LSInstr.valid, hr0 rHashOut (by decide), hr0 rHTmp1 (by decide)];
          omega)
    · exact scBlock_valid_det (by
        dsimp [SCBlock.len, scDet] at ho'; simp [LSInstr.valid, hr0 rPow2i (by decide), hr0 rTwo (by decide)]; omega)
    · exact scBlock_valid_det (by
        dsimp [SCBlock.len, scDet] at ho'; simp [LSInstr.valid, hr0 rLoopI (by decide)]; omega)
  dsimp only [scToeplitzHash] at hExit ⊢
  refine scBlock_valid_seqList (by omega) toeplitzHashList _ lim hExit fun b hb o' l' ho' => ?_
  rcases (by simpa [toeplitzHashList, List.mem_cons] using hb :
      b = scDet (.divMod rMatKey rHTmp3 rEvalKey rD) ∨ b = scDet (.setConst rHashOut 0) ∨
      b = scDet (.setConst rPow2i 1) ∨ b = scDet (.setConst rLoopI 0) ∨
      b = .whileLt rLoopI rRB scToeplitzOuterBody) with rfl | rfl | rfl | rfl | rfl
  · exact scBlock_valid_det (by
      dsimp [SCBlock.len, scDet] at ho'
      simp [LSInstr.valid, hr0 rMatKey (by decide), hr0 rHTmp3 (by decide), hr0 rEvalKey (by decide),
        hr0 rD (by decide)]; omega)
  · exact scBlock_valid_det (by
      dsimp [SCBlock.len, scDet] at ho'; simp [LSInstr.valid, hr0 rHashOut (by decide)]; omega)
  · exact scBlock_valid_det (by dsimp [SCBlock.len, scDet] at ho'; simp [LSInstr.valid, hr0 rPow2i (by decide)]; omega)
  · exact scBlock_valid_det (by dsimp [SCBlock.len, scDet] at ho'; simp [LSInstr.valid, hr0 rLoopI (by decide)]; omega)
  · have hwl : (SCBlock.whileLt rLoopI rRB scToeplitzOuterBody).len = 1 + scToeplitzOuterBody.len + 1 := rfl
    rw [hwl] at ho'; exact scBlock_valid_whileLt (by omega) (hr0 rLoopI (by decide)) (hr0 rRB (by decide))
      (by rw [hwl]; exact ho') (hvOuter _ _ (by omega))

private theorem bitsPrefix_lt_pow2 (n : Nat) (f : Fin n → Bool) :
    ∀ k ≤ n, bitsPrefix n f k < 2 ^ k
  | 0, _ => by simp [bitsPrefix]
  | k + 1, hk => by
      have ih := bitsPrefix_lt_pow2 n f k (by omega); dsimp only [bitsPrefix]
      simp only [show k < n by omega, ↓reduceDIte]; rw [Nat.pow_succ, Nat.mul_comm]
      cases f ⟨k, by omega⟩ <;> simp <;> omega

private theorem xorSumPrefix_le (n : Nat) (g : Fin n → Bool) :
    ∀ k, xorSumPrefix n g k ≤ k
  | 0 => Nat.zero_le _
  | k + 1 => by
      have ih := xorSumPrefix_le n g k; dsimp only [xorSumPrefix]; split_ifs <;> omega

private theorem scToeplitzInner_spec (S : SCMachine) (hRegs : 48 ≤ S.numRegs) (x : Word)
    {off rBits matKey xSeed i : Nat} (hFits : SCFits S.prog off scToeplitzInner)
    (hExit : off + scToeplitzInner.len < S.prog.length) (s : SCState) (hpc : s.pc = off)
    (hrRB_B : 2 * rBits < lsRegBound S.spaceExp x.length) (hi : i < rBits)
    (hRB : s.regs rRB = rBits) (hI : s.regs rLoopI = i) (hJ : s.regs rLoopJ = 0)
    (hP : s.regs rParity = 0) (hMK : s.regs rMatKey = matKey) (hVB : s.regs rVecB = xSeed) :
    let g : Fin rBits → Bool := fun j => natToBits (2 * rBits) matKey ⟨i + j.val, by omega⟩ && natToBits rBits xSeed j
    SCReachesBounded S x s (fun s' => s'.pc = off + scToeplitzInner.len ∧
      s'.regs rParity = xorSumPrefix rBits g rBits ∧
      (∀ j0, j0 ≠ rLoopJ → j0 ≠ rParity → j0 ≠ rHTmp1 → j0 ≠ rHTmp2 → s'.regs j0 = s.regs j0) ∧
      s'.keys = s.keys ∧ s'.stk = s.stk) (15 * rBits + 1) := by
  intro g; let B := lsRegBound S.spaceExp x.length
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h hRegs
  have hrB : rBits < B := (by omega); have h1B : 1 < B := (by omega); have h2B : 2 ≤ B := (by omega)
  let body : SCBlock := scSeqList toeplitzInnerList; have hlenI : scToeplitzInner.len = 1 + body.len + 1 := rfl
  let Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
    ∃ j ≤ rBits, regs rRB = rBits ∧ regs rLoopI = i ∧ regs rLoopJ = j ∧
    regs rMatKey = matKey ∧ regs rVecB = xSeed ∧ regs rParity = xorSumPrefix rBits g j ∧
    (∀ j0, j0 ≠ rLoopJ → j0 ≠ rParity → j0 ≠ rHTmp1 → j0 ≠ rHTmp2 → regs j0 = s.regs j0) ∧
    keys = s.keys ∧ stk = s.stk
  have hw := scReaches_whileLt (M := S) (x := x) (off := off) (iReg := rLoopJ) (bndReg := rRB)
    (body := body) hFits hExit Inv
    (fun sf => sf.regs rParity = xorSumPrefix rBits g rBits ∧
      (∀ j0, j0 ≠ rLoopJ → j0 ≠ rParity → j0 ≠ rHTmp1 → j0 ≠ rHTmp2 → sf.regs j0 = s.regs j0) ∧
      sf.keys = s.keys ∧ sf.stk = s.stk)
    13
    (fun s0 hp0 ⟨j, hjle, hRB0, hI0, hJ0, hMK0, hVB0, hP0, hoth0, hk0, hst0⟩ hlt => by
      have hjlt : j < rBits := by rw [hJ0, hRB0] at hlt; exact hlt
      have hfBody := (scFits_while_parts (.whileLt rLoopJ rRB)
        (fun nB nE => .det (.branchLt rLoopJ rRB nB nE)) body rfl rfl hFits).2.1
      have hExBody : off + 1 + body.len < S.prog.length := by rw [hlenI] at hExit; omega
      let b1 := if Nat.testBit matKey (i + j) then 1 else 0; let b2 := if Nat.testBit xSeed j then 1 else 0
      let P : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun step regs keys stk =>
        regs rRB = rBits ∧ regs rLoopI = i ∧ regs rMatKey = matKey ∧ regs rVecB = xSeed ∧
        (∀ j0, j0 ≠ rLoopJ → j0 ≠ rParity → j0 ≠ rHTmp1 → j0 ≠ rHTmp2 → regs j0 = s.regs j0) ∧
        keys = s.keys ∧ stk = s.stk ∧
        match step with
        | 0 => regs rLoopJ = j ∧ regs rParity = xorSumPrefix rBits g j
        | 1 => regs rLoopJ = j ∧ regs rParity = xorSumPrefix rBits g j ∧ regs rHTmp1 = i + j
        | 2 => regs rLoopJ = j ∧ regs rParity = xorSumPrefix rBits g j ∧ regs rHTmp1 = b1
        | 3 => regs rLoopJ = j ∧ regs rParity = xorSumPrefix rBits g j ∧ regs rHTmp1 = b1 ∧ regs rHTmp2 = b2
        | 4 => regs rLoopJ = j ∧ regs rParity = xorSumPrefix rBits g j ∧ regs rHTmp1 = b1 * b2
        | 5 => regs rLoopJ = j ∧ regs rParity = xorSumPrefix rBits g (j + 1)
        | _ => regs rLoopJ = j + 1 ∧ regs rParity = xorSumPrefix rBits g (j + 1)
      have hb_step : ∀ stp (hstp : stp < toeplitzInnerList.length) (b : SCBlock),
          toeplitzInnerList[stp] = b →
          ∀ o, SCFits S.prog o b → o + b.len < S.prog.length → ∀ s1, P stp s1.regs s1.keys s1.stk →
          s1.pc = o → SCReachesBounded S x s1 (fun sf => sf.pc = o + b.len ∧ P (stp + 1) sf.regs sf.keys sf.stk)
            ([1, 1, 1, 1, 1, 1].getD stp 0) := by
        intro stp hstp b hb o hfb hExb s1 ⟨hRB1, hI1, hMK1, hVB1, hoth1, hk1, hst1, hmid⟩ hpc1
        rcases stp with _ | _ | _ | _ | _ | _ | _ <;>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb
        · subst hb; rcases hmid with ⟨hJ1, hP1⟩
          refine scReaches_mono (scReaches_detAdd hfb hExb s1 hpc1 (hk_lt _ (by decide))
            (by rw [hI1, hJ1]; omega)) le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
            ⟨hpf, by rw [hnef _ (by decide), hRB1], by rw [hnef _ (by decide), hI1], by rw [hnef _ (by decide), hMK1],
              by rw [hnef _ (by decide), hVB1], fun j0 h1 h2 h3 h4 => by rw [hnef _ h3, hoth1 j0 h1 h2 h3 h4],
              hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hJ1],
              by rw [hnef _ (by decide), hP1], by rw [hof, hI1, hJ1]⟩
        · subst hb; rcases hmid with ⟨hJ1, hP1, hT1⟩
          refine scReaches_mono (scReaches_bitTestAtom hfb hExb s1 hpc1) le_rfl fun sf hsf => ?_
          rw [hsf]; dsimp only; have hmb : (if Nat.testBit matKey (i + j) then 1 else 0) < B := (by split_ifs <;> omega)
          exact ⟨rfl, by rw [updateReg_ne (by decide), hRB1], by rw [updateReg_ne (by decide), hI1],
            by rw [updateReg_ne (by decide), hMK1], by rw [updateReg_ne (by decide), hVB1],
            fun j0 h1 h2 h3 h4 => by rw [updateReg_ne h3, hoth1 j0 h1 h2 h3 h4], hk1, hst1,
            by rw [updateReg_ne (by decide), hJ1], by rw [updateReg_ne (by decide), hP1],
            by rw [updateReg_same (hk_lt _ (by decide)), hMK1, hT1, Nat.mod_eq_of_lt hmb]⟩
        · subst hb; rcases hmid with ⟨hJ1, hP1, hT1⟩
          refine scReaches_mono (scReaches_bitTestAtom hfb hExb s1 hpc1) le_rfl fun sf hsf => ?_
          rw [hsf]; dsimp only; have hmb : (if Nat.testBit xSeed j then 1 else 0) < B := (by split_ifs <;> omega)
          exact ⟨rfl, by rw [updateReg_ne (by decide), hRB1], by rw [updateReg_ne (by decide), hI1],
            by rw [updateReg_ne (by decide), hMK1], by rw [updateReg_ne (by decide), hVB1],
            fun j0 h1 h2 h3 h4 => by rw [updateReg_ne h4, hoth1 j0 h1 h2 h3 h4], hk1, hst1,
            by rw [updateReg_ne (by decide), hJ1], by rw [updateReg_ne (by decide), hP1],
            by rw [updateReg_ne (by decide), hT1],
            by rw [updateReg_same (hk_lt _ (by decide)), hVB1, hJ1, Nat.mod_eq_of_lt hmb]⟩
        · subst hb; rcases hmid with ⟨hJ1, hP1, hT1, hT2⟩
          refine scReaches_mono (scReaches_detMul hfb hExb s1 hpc1 (hk_lt _ (by decide))
            (by rw [hT1, hT2]; dsimp [b1, b2]; split_ifs <;> omega)) le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
            ⟨hpf, by rw [hnef _ (by decide), hRB1], by rw [hnef _ (by decide), hI1], by rw [hnef _ (by decide), hMK1],
              by rw [hnef _ (by decide), hVB1], fun j0 h1 h2 h3 h4 => by rw [hnef _ h3, hoth1 j0 h1 h2 h3 h4],
              hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hJ1],
              by rw [hnef _ (by decide), hP1], by rw [hof, hT1, hT2]⟩
        · subst hb; rcases hmid with ⟨hJ1, hP1, hT1⟩
          have hstep_eq : xorSumPrefix rBits g j + b1 * b2 = xorSumPrefix rBits g (j + 1) := by
            dsimp only [xorSumPrefix, g, b1, b2, natToBits]; simp only [hjlt, ↓reduceDIte]
            by_cases h1 : Nat.testBit matKey (i + j) = true <;> by_cases h2 : Nat.testBit xSeed j = true <;>
              simp [h1, h2]
          have hle_B : xorSumPrefix rBits g j + b1 * b2 < B := by
            rw [hstep_eq]; exact lt_of_le_of_lt (xorSumPrefix_le rBits g (j + 1)) (by omega)
          refine scReaches_mono (scReaches_detAdd hfb hExb s1 hpc1 (hk_lt _ (by decide))
            (by rw [hP1, hT1]; exact hle_B)) le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
            ⟨hpf, by rw [hnef _ (by decide), hRB1], by rw [hnef _ (by decide), hI1], by rw [hnef _ (by decide), hMK1],
              by rw [hnef _ (by decide), hVB1], fun j0 h1 h2 h3 h4 => by rw [hnef _ h2, hoth1 j0 h1 h2 h3 h4],
              hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hJ1], by rw [hof, hP1, hT1, hstep_eq]⟩
        · subst hb; rcases hmid with ⟨hJ1, hP1⟩
          refine scReaches_mono (scReaches_detInc hfb hExb s1 hpc1 (hk_lt _ (by decide)) (by rw [hJ1]; omega))
            le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
            ⟨hpf, by rw [hnef _ (by decide), hRB1], by rw [hnef _ (by decide), hI1], by rw [hnef _ (by decide), hMK1],
              by rw [hnef _ (by decide), hVB1], fun j0 h1 h2 h3 h4 => by rw [hnef _ h1, hoth1 j0 h1 h2 h3 h4],
              hkf.trans hk1, hsf.trans hst1, by rw [hof, hJ1], by rw [hnef _ (by decide), hP1]⟩
        · simp [toeplitzInnerList] at hstp; omega
      have hseq := scReaches_seqList toeplitzInnerList (off + 1) P [1, 1, 1, 1, 1, 1] rfl hb_step s0 hfBody
        hExBody ⟨hRB0, hI0, hMK0, hVB0, hoth0, hk0, hst0, hJ0, hP0⟩ hp0
      exact scReaches_mono hseq (by simp) fun sf ⟨hpf, hRBf, hIf, hMKf, hVBf, hothf, hkf, hsf, hJf, hPf⟩ =>
        ⟨hpf, ⟨j + 1, by omega, hRBf, hIf, hJf, hMKf, hVBf, hPf, hothf, hkf, hsf⟩,
          by rw [hRBf, hJf, hRB0, hJ0]; omega⟩)
    (fun sf _ ⟨j, hjle, hRBf, _, hJf, _, _, hPf, hothf, hkf, hsf⟩ hn => by
      have hj_eq : j = rBits := by rw [hJf, hRBf] at hn; omega
      subst hj_eq; exact ⟨hPf, hothf, hkf, hsf⟩)
    rBits s hpc ⟨0, Nat.zero_le _, hRB, hI, hJ, hMK, hVB, hP, fun _ _ _ _ _ => rfl, rfl, rfl⟩ (by rw [hRB, hJ]; omega)
  exact scReaches_mono hw (by omega) fun sf ⟨hpf, hex⟩ => ⟨by rw [hlenI]; exact hpf, hex⟩

private theorem scToeplitzOuterBody_spec (S : SCMachine) (hRegs : 48 ≤ S.numRegs) (x : Word)
    {off rBits key xSeed i : Nat} (hFits : SCFits S.prog off scToeplitzOuterBody)
    (hExit : off + scToeplitzOuterBody.len < S.prog.length) (s : SCState) (hpc : s.pc = off)
    (hi : i < rBits) (h2rB : 2 * rBits < lsRegBound S.spaceExp x.length)
    (hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length) (hTwo : s.regs rTwo = 2) (hRB : s.regs rRB = rBits)
    (hMK : s.regs rMatKey = key / 2 ^ rBits) (hHT3 : s.regs rHTmp3 = key % 2 ^ rBits)
    (hVB : s.regs rVecB = xSeed) (hI : s.regs rLoopI = i) (hPow : s.regs rPow2i = 2 ^ i)
    (hHO : s.regs rHashOut = bitsPrefix rBits
      (toeplitzEval rBits (natToBits (2 * rBits) (key / 2 ^ rBits), natToBits rBits (key % 2 ^ rBits))
        (natToBits rBits xSeed)) i) :
    let D := 2 ^ rBits
    let hBits : Fin rBits → Bool :=
      toeplitzEval rBits (natToBits (2 * rBits) (key / D), natToBits rBits (key % D)) (natToBits rBits xSeed)
    SCReachesBounded S x s (fun sf => sf.pc = off + scToeplitzOuterBody.len ∧
      sf.regs rHashOut = bitsPrefix rBits hBits (i + 1) ∧ sf.regs rPow2i = 2 ^ (i + 1) ∧
      sf.regs rLoopI = i + 1 ∧ sf.regs rMatKey = key / D ∧ sf.regs rVecB = xSeed ∧ sf.regs rHTmp3 = key % D ∧
      (∀ j0, j0 < rHashOut ∨ rHTmp3 < j0 → sf.regs j0 = s.regs j0) ∧
      sf.keys = s.keys ∧ sf.stk = s.stk) (15 * rBits + 25) := by
  intro D hBits; let B := lsRegBound S.spaceExp x.length
  let kBits := natToBits (2 * rBits) (key / D); let bBits := natToBits rBits (key % D)
  let g : Fin rBits → Bool := fun j => kBits ⟨i + j.val, by omega⟩ && natToBits rBits xSeed j
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h hRegs
  have h1B : 1 < B := lt_of_le_of_lt (Nat.pow_pos (by decide)) hD_ltB
  have h2B : 2 < B := lt_of_le_of_lt (Nat.le_self_pow (by omega : rBits ≠ 0) 2) hD_ltB
  have hPow1_le : 2 ^ (i + 1) ≤ 2 ^ rBits := Nat.pow_le_pow_right (by decide) (by omega)
  have hPow1_B : 2 ^ (i + 1) < B := lt_of_le_of_lt hPow1_le hD_ltB
  let P : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun stp regs keys stk =>
    regs rTwo = 2 ∧ regs rRB = rBits ∧ regs rMatKey = key / D ∧ regs rVecB = xSeed ∧ regs rHTmp3 = key % D ∧
    (∀ j0, j0 < rHashOut ∨ rHTmp3 < j0 → regs j0 = s.regs j0) ∧ keys = s.keys ∧ stk = s.stk ∧
    match stp with
    | 0 => regs rHashOut = bitsPrefix rBits hBits i ∧ regs rPow2i = 2 ^ i ∧ regs rLoopI = i
    | 1 => regs rHashOut = bitsPrefix rBits hBits i ∧ regs rPow2i = 2 ^ i ∧ regs rLoopI = i ∧ regs rParity = 0
    | 2 => regs rHashOut = bitsPrefix rBits hBits i ∧ regs rPow2i = 2 ^ i ∧ regs rLoopI = i ∧
        regs rParity = 0 ∧ regs rLoopJ = 0
    | 3 => regs rHashOut = bitsPrefix rBits hBits i ∧ regs rPow2i = 2 ^ i ∧ regs rLoopI = i ∧
        regs rParity = xorSumPrefix rBits g rBits
    | 4 => regs rHashOut = bitsPrefix rBits hBits i ∧ regs rPow2i = 2 ^ i ∧ regs rLoopI = i ∧
        regs rParity = if xorSum rBits g then 1 else 0
    | 5 => regs rHashOut = bitsPrefix rBits hBits i ∧ regs rPow2i = 2 ^ i ∧ regs rLoopI = i ∧
        regs rParity = (if xorSum rBits g then 1 else 0) ∧ regs rHTmp1 = if bBits ⟨i, hi⟩ then 1 else 0
    | 6 => regs rHashOut = bitsPrefix rBits hBits i ∧ regs rPow2i = 2 ^ i ∧ regs rLoopI = i ∧
        regs rParity = if hBits ⟨i, hi⟩ then 1 else 0
    | 7 => regs rHashOut = bitsPrefix rBits hBits i ∧ regs rPow2i = 2 ^ i ∧ regs rLoopI = i ∧
        regs rHTmp1 = if hBits ⟨i, hi⟩ then 2 ^ i else 0
    | 8 => regs rHashOut = bitsPrefix rBits hBits (i + 1) ∧ regs rPow2i = 2 ^ i ∧ regs rLoopI = i
    | 9 => regs rHashOut = bitsPrefix rBits hBits (i + 1) ∧ regs rPow2i = 2 ^ (i + 1) ∧ regs rLoopI = i
    | _ => regs rHashOut = bitsPrefix rBits hBits (i + 1) ∧ regs rPow2i = 2 ^ (i + 1) ∧ regs rLoopI = i + 1
  have hStep : ∀ stp (hstp : stp < toeplitzOuterList.length) (b : SCBlock),
      toeplitzOuterList[stp] = b →
      ∀ o, SCFits S.prog o b → o + b.len < S.prog.length → ∀ s1, P stp s1.regs s1.keys s1.stk →
      s1.pc = o → SCReachesBounded S x s1 (fun sf => sf.pc = o + b.len ∧ P (stp + 1) sf.regs sf.keys sf.stk)
        ([1, 1, 15 * rBits + 1, 1, 1, 3, 1, 1, 1, 1].getD stp 0) := by
    intro stp hstp b hb o hfb hExb s1 ⟨hTwo1, hRB1, hMK1, hVB1, hHT3_1, hoth1, hk1, hst1, hmid⟩ hpc1
    rcases stp with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb
    · subst hb; rcases hmid with ⟨hHO1, hPow1, hI1⟩
      refine scReaches_mono (scReaches_detSetConst hfb hExb s1 hpc1 (hk_lt _ (by decide)) (by omega))
        le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hnef _ (by decide), hTwo1], by rw [hnef _ (by decide), hRB1], by rw [hnef _ (by decide), hMK1],
          by rw [hnef _ (by decide), hVB1], by rw [hnef _ (by decide), hHT3_1],
          fun j0 h0 => by rw [hnef _ (by dsimp [rParity, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hHO1], by rw [hnef _ (by decide), hPow1],
          by rw [hnef _ (by decide), hI1], hof⟩
    · subst hb; rcases hmid with ⟨hHO1, hPow1, hI1, hP1⟩
      refine scReaches_mono (scReaches_detSetConst hfb hExb s1 hpc1 (hk_lt _ (by decide)) (by omega))
        le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hnef _ (by decide), hTwo1], by rw [hnef _ (by decide), hRB1], by rw [hnef _ (by decide), hMK1],
          by rw [hnef _ (by decide), hVB1], by rw [hnef _ (by decide), hHT3_1],
          fun j0 h0 => by rw [hnef _ (by dsimp [rLoopJ, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hHO1], by rw [hnef _ (by decide), hPow1],
          by rw [hnef _ (by decide), hI1], by rw [hnef _ (by decide), hP1], hof⟩
    · subst hb; rcases hmid with ⟨hHO1, hPow1, hI1, hP1, hJ1⟩
      refine scReaches_mono (scToeplitzInner_spec S hRegs x hfb hExb s1 hpc1 h2rB hi hRB1 hI1 hJ1 hP1 hMK1 hVB1)
        le_rfl fun sf ⟨hpf, hPf, hothf, hkf, hsf⟩ =>
        ⟨hpf, by rw [hothf _ (by decide) (by decide) (by decide) (by decide), hTwo1],
          by rw [hothf _ (by decide) (by decide) (by decide) (by decide), hRB1],
          by rw [hothf _ (by decide) (by decide) (by decide) (by decide), hMK1],
          by rw [hothf _ (by decide) (by decide) (by decide) (by decide), hVB1],
          by rw [hothf _ (by decide) (by decide) (by decide) (by decide), hHT3_1],
          fun j0 h0 => by rw [hothf _ (by dsimp [rLoopJ, rHashOut, rHTmp3] at h0 ⊢; omega)
            (by dsimp [rParity, rHashOut, rHTmp3] at h0 ⊢; omega) (by dsimp [rHTmp1, rHashOut, rHTmp3] at h0 ⊢; omega)
            (by dsimp [rHTmp2, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hothf _ (by decide) (by decide) (by decide) (by decide), hHO1],
          by rw [hothf _ (by decide) (by decide) (by decide) (by decide), hPow1],
          by rw [hothf _ (by decide) (by decide) (by decide) (by decide), hI1], hPf⟩
    · subst hb; rcases hmid with ⟨hHO1, hPow1, hI1, hP1⟩
      have hqB : xorSumPrefix rBits g rBits / 2 < B :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (xorSumPrefix_le rBits g rBits) (by omega))
      have hrB' : xorSumPrefix rBits g rBits % 2 < B := lt_trans (Nat.mod_lt _ (by decide)) h2B
      refine scReaches_mono (scReaches_detDivMod hfb hExb s1 hpc1 (hk_lt _ (by decide)) (hk_lt _ (by decide))
        (by decide) (by rw [hTwo1]; decide) (by rw [hP1, hTwo1]; exact hqB) (by rw [hP1, hTwo1]; exact hrB'))
        le_rfl fun sf ⟨hpf, _, hrf, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hnef _ (by decide) (by decide), hTwo1], by rw [hnef _ (by decide) (by decide), hRB1],
          by rw [hnef _ (by decide) (by decide), hMK1], by rw [hnef _ (by decide) (by decide), hVB1],
          by rw [hnef _ (by decide) (by decide), hHT3_1],
          fun j0 h0 => by rw [hnef _ (by dsimp [rHTmp1, rHashOut, rHTmp3] at h0 ⊢; omega)
            (by dsimp [rParity, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide) (by decide), hHO1],
          by rw [hnef _ (by decide) (by decide), hPow1], by rw [hnef _ (by decide) (by decide), hI1],
          by rw [hrf, hP1, hTwo1, xorSumPrefix_eq_xorSum]⟩
    · subst hb; rcases hmid with ⟨hHO1, hPow1, hI1, hP1⟩
      refine scReaches_mono (scReaches_bitTestAtom hfb hExb s1 hpc1) le_rfl fun sf hsf => ?_
      rw [hsf]; dsimp only
      exact ⟨rfl, by rw [updateReg_ne (by decide), hTwo1], by rw [updateReg_ne (by decide), hRB1],
        by rw [updateReg_ne (by decide), hMK1], by rw [updateReg_ne (by decide), hVB1],
        by rw [updateReg_ne (by decide), hHT3_1],
        fun j0 h0 => by rw [updateReg_ne (by dsimp [rHTmp1, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 h0],
        hk1, hst1, by rw [updateReg_ne (by decide), hHO1], by rw [updateReg_ne (by decide), hPow1],
        by rw [updateReg_ne (by decide), hI1], by rw [updateReg_ne (by decide), hP1],
        by rw [updateReg_same (hk_lt _ (by decide)), hHT3_1, hI1, Nat.mod_eq_of_lt (by split_ifs <;> omega)]; rfl⟩
    · subst hb; rcases hmid with ⟨hHO1, hPow1, hI1, hP1, hT1⟩
      have hlen4 : (SCBlock.ifEq rParity rHTmp1 (scDet (.setConst rParity 0))
          (scDet (.setConst rParity 1))).len = 4 := rfl
      have hfP := scFits_if_parts (.ifEq rParity rHTmp1)
        (fun nT nE => .det (.branchEq rParity rHTmp1 nT nE)) _ _ rfl rfl hfb
      refine scReaches_mono (scReaches_ifEq hfb (by rw [hlen4] at hExb ⊢; exact hExb) hpc1 (budget := 1)
        (fun heq => by
          have hx_false : hBits ⟨i, hi⟩ = false := by
            have h12 : xorSum rBits g = bBits ⟨i, hi⟩ := by
              rw [hP1, hT1] at heq; cases hx1 : xorSum rBits g <;> cases hx2 : bBits ⟨i, hi⟩ <;>
                simp [hx1, hx2] at heq <;> rfl
            change xor (xorSum rBits g) (bBits ⟨i, hi⟩) = false; rw [h12, Bool.xor_self]
          refine scReaches_mono (scReaches_detSetConst hfP.2.1 (by rw [hlen4] at hExb; omega)
            { s1 with pc := o + 1 } rfl (hk_lt _ (by decide)) (by omega)) le_rfl
            fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
            ⟨hpf, by rw [hnef _ (by decide), hTwo1], by rw [hnef _ (by decide), hRB1],
              by rw [hnef _ (by decide), hMK1], by rw [hnef _ (by decide), hVB1], by rw [hnef _ (by decide), hHT3_1],
              fun j0 h0 => by rw [hnef _ (by dsimp [rParity, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 h0],
              hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hHO1], by rw [hnef _ (by decide), hPow1],
              by rw [hnef _ (by decide), hI1], by simp only [hof, hx_false]; rfl⟩)
        (fun hne => by
          have hx_true : hBits ⟨i, hi⟩ = true := by
            change xor (xorSum rBits g) (bBits ⟨i, hi⟩) = true; cases hx1 : xorSum rBits g <;> cases hx2 : bBits ⟨i, hi⟩
            · exact absurd (by simp [hP1, hT1, hx1, hx2]) hne
            · rfl
            · rfl
            · exact absurd (by simp [hP1, hT1, hx1, hx2]) hne
          have hc1 : (scDet (.setConst rParity 0)).len = 1 := rfl
          have hc2 : (scDet (.setConst rParity 1)).len = 1 := rfl
          refine scReaches_mono (scReaches_detSetConst (off := o + 1 + 1 + 1) (d := rParity) (v := 1)
            (hf := (by rw [hc1] at hfP; exact hfP.2.2.2)) (by rw [hlen4] at hExb; omega)
            { s1 with pc := o + 1 + 1 + 1 } rfl (hk_lt _ (by decide)) (by omega)) le_rfl
            fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
            ⟨by rw [hc1, hc2]; change sf.pc = o + 1 + 1 + 1 + 1 at hpf; exact hpf,
              by rw [hnef _ (by decide), hTwo1], by rw [hnef _ (by decide), hRB1], by rw [hnef _ (by decide), hMK1],
              by rw [hnef _ (by decide), hVB1], by rw [hnef _ (by decide), hHT3_1],
              fun j0 h0 => by rw [hnef _ (by dsimp [rParity, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 h0],
              hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hHO1], by rw [hnef _ (by decide), hPow1],
              by rw [hnef _ (by decide), hI1], by simp only [hof, hx_true]; rfl⟩))
        (by simp [List.getD]) fun sf ⟨hpc', hex⟩ => ⟨by rw [hlen4]; exact hpc', hex⟩
    · subst hb; rcases hmid with ⟨hHO1, hPow1, hI1, hP1⟩
      have hmulB : (if hBits ⟨i, hi⟩ then 1 else 0) * 2 ^ i < B := by
        cases hBits ⟨i, hi⟩
        · simpa using lt_trans Nat.zero_lt_one h1B
        · simpa using lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : i ≤ rBits)) hD_ltB
      refine scReaches_mono (scReaches_detMul hfb hExb s1 hpc1 (hk_lt _ (by decide))
        (by rw [hP1, hPow1]; exact hmulB)) le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hnef _ (by decide), hTwo1], by rw [hnef _ (by decide), hRB1], by rw [hnef _ (by decide), hMK1],
          by rw [hnef _ (by decide), hVB1], by rw [hnef _ (by decide), hHT3_1],
          fun j0 h0 => by rw [hnef _ (by dsimp [rHTmp1, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hHO1], by rw [hnef _ (by decide), hPow1],
          by rw [hnef _ (by decide), hI1], by rw [hof, hP1, hPow1]; cases hBits ⟨i, hi⟩ <;> simp⟩
    · subst hb; rcases hmid with ⟨hHO1, hPow1, hI1, hT1⟩
      have hsum_eq : bitsPrefix rBits hBits i + (if hBits ⟨i, hi⟩ then 2 ^ i else 0) =
          bitsPrefix rBits hBits (i + 1) := by dsimp only [bitsPrefix]; simp only [hi, ↓reduceDIte]
      have hsumB : bitsPrefix rBits hBits i + (if hBits ⟨i, hi⟩ then 2 ^ i else 0) < B := by
        rw [hsum_eq]; exact lt_trans (bitsPrefix_lt_pow2 rBits hBits (i + 1) (by omega)) hPow1_B
      refine scReaches_mono (scReaches_detAdd hfb hExb s1 hpc1 (hk_lt _ (by decide))
        (by rw [hHO1, hT1]; exact hsumB)) le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hnef _ (by decide), hTwo1], by rw [hnef _ (by decide), hRB1], by rw [hnef _ (by decide), hMK1],
          by rw [hnef _ (by decide), hVB1], by rw [hnef _ (by decide), hHT3_1],
          fun j0 h0 => by rw [hnef _ (by dsimp [rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hof, hHO1, hT1, hsum_eq],
          by rw [hnef _ (by decide), hPow1], by rw [hnef _ (by decide), hI1]⟩
    · subst hb; rcases hmid with ⟨hHO1, hPow1, hI1⟩
      refine scReaches_mono (scReaches_detMul hfb hExb s1 hpc1 (hk_lt _ (by decide))
        (by rw [hPow1, hTwo1, ← Nat.pow_succ]; exact hPow1_B)) le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hnef _ (by decide), hTwo1], by rw [hnef _ (by decide), hRB1], by rw [hnef _ (by decide), hMK1],
          by rw [hnef _ (by decide), hVB1], by rw [hnef _ (by decide), hHT3_1],
          fun j0 h0 => by rw [hnef _ (by dsimp [rPow2i, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hHO1],
          by rw [hof, hPow1, hTwo1, Nat.pow_succ], by rw [hnef _ (by decide), hI1]⟩
    · subst hb; rcases hmid with ⟨hHO1, hPow1, hI1⟩
      refine scReaches_mono (scReaches_detInc hfb hExb s1 hpc1 (hk_lt _ (by decide)) (by rw [hI1]; omega))
        le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hnef _ (by decide), hTwo1], by rw [hnef _ (by decide), hRB1], by rw [hnef _ (by decide), hMK1],
          by rw [hnef _ (by decide), hVB1], by rw [hnef _ (by decide), hHT3_1],
          fun j0 h0 => by rw [hnef _ (by dsimp [rLoopI, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hHO1],
          by rw [hnef _ (by decide), hPow1], by rw [hof, hI1]⟩
    · simp [toeplitzOuterList] at hstp; omega
  have hseq := scReaches_seqList toeplitzOuterList off P [1, 1, 15 * rBits + 1, 1, 1, 3, 1, 1, 1, 1] rfl
    hStep s hFits hExit ⟨hTwo, hRB, hMK, hVB, hHT3, fun _ _ => rfl, rfl, rfl, hHO, hPow, hI⟩ hpc
  exact scReaches_mono hseq (by simp [List.sum_cons]; omega)
    fun sf ⟨hpf, _, _, hMKf, hVBf, hHT3f, hothf, hkf, hsf, hHOf, hPowf, hIf⟩ =>
      ⟨hpf, hHOf, hPowf, hIf, hMKf, hVBf, hHT3f, hothf, hkf, hsf⟩

/-- Correctness and step bound for `scToeplitzHash`. -/
theorem scToeplitzHash_spec (S : SCMachine) (hRegs : 48 ≤ S.numRegs) (x : Word)
    {off rBits key xSeed : Nat} (hFits : SCFits S.prog off scToeplitzHash)
    (hExit : off + scToeplitzHash.len < S.prog.length) (s : SCState) (hpc : s.pc = off) (hrBits_pos : 1 ≤ rBits)
    (h2rB : 2 * rBits < lsRegBound S.spaceExp x.length) (hKey_lt : key < (2 ^ rBits) ^ 3) (hx_lt : xSeed < 2 ^ rBits)
    (hD3_ltB : (2 ^ rBits) ^ 3 < lsRegBound S.spaceExp x.length)
    (hTwo : s.regs rTwo = 2) (hRB : s.regs rRB = rBits) (hD : s.regs rD = 2 ^ rBits)
    (hKey : s.regs rEvalKey = key) (hVec : s.regs rVecB = xSeed) :
    SCReachesBounded S x s (fun s' => s'.pc = off + scToeplitzHash.len ∧
      s'.regs rHashOut = toeplitzHashNat rBits key xSeed ∧
      (∀ j0 < 48, j0 < rHashOut ∨ rHTmp3 < j0 → s'.regs j0 = s.regs j0) ∧
      s'.keys = s.keys ∧ s'.stk = s.stk) (15 * rBits ^ 2 + 28 * rBits + 14) := by
  let B := lsRegBound S.spaceExp x.length; let D := 2 ^ rBits; let kBits := natToBits (2 * rBits) (key / D)
  let bBits := natToBits rBits (key % D)
  let hBits : Fin rBits → Bool := toeplitzEval rBits (kBits, bBits) (natToBits rBits xSeed)
  have hD_pos : 0 < D := Nat.pow_pos (by decide)
  have hD_ltD3 : D ≤ D ^ 3 := (Nat.pow_one D).symm.trans_le (Nat.pow_le_pow_right hD_pos (by decide))
  have hD_ltB : D < B := lt_of_le_of_lt hD_ltD3 hD3_ltB
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h hRegs
  have hMod_lt : key % D < D := Nat.mod_lt _ hD_pos
  have hDiv_lt : key / D < D ^ 2 := Nat.div_lt_of_lt_mul (by
    rw [← show (2 ^ rBits) ^ 3 = D * D ^ 2 by dsimp [D]; ring]; exact hKey_lt)
  have hD2_ltD3 : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right hD_pos (by decide : 2 ≤ 3)
  have hDiv_B : key / D < B := lt_of_lt_of_le (lt_of_lt_of_le hDiv_lt hD2_ltD3) (Nat.le_of_lt hD3_ltB)
  have hMod_B : key % D < B := lt_trans hMod_lt hD_ltB
  have h1B : 1 < B := lt_of_le_of_lt (Nat.succ_le_of_lt hD_pos) hD_ltB
  let W : SCBlock := .whileLt rLoopI rRB scToeplitzOuterBody
  let P : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun stp regs keys stk =>
    regs rTwo = 2 ∧ regs rRB = rBits ∧ regs rD = D ∧ regs rEvalKey = key ∧ regs rVecB = xSeed ∧
    (∀ j0 < 48, j0 < rHashOut ∨ rHTmp3 < j0 → regs j0 = s.regs j0) ∧ keys = s.keys ∧ stk = s.stk ∧
    match stp with
    | 0 => True
    | 1 => regs rMatKey = key / D ∧ regs rHTmp3 = key % D
    | 2 => regs rMatKey = key / D ∧ regs rHTmp3 = key % D ∧ regs rHashOut = 0
    | 3 => regs rMatKey = key / D ∧ regs rHTmp3 = key % D ∧ regs rHashOut = 0 ∧ regs rPow2i = 1
    | 4 => regs rMatKey = key / D ∧ regs rHTmp3 = key % D ∧ regs rHashOut = 0 ∧ regs rPow2i = 1 ∧
        regs rLoopI = 0
    | _ => regs rHashOut = bitsPrefix rBits hBits rBits
  have hStep : ∀ stp (hstp : stp < toeplitzHashList.length) (b : SCBlock),
      toeplitzHashList[stp] = b →
      ∀ o, SCFits S.prog o b → o + b.len < S.prog.length → ∀ s1, P stp s1.regs s1.keys s1.stk →
      s1.pc = o → SCReachesBounded S x s1 (fun sf => sf.pc = o + b.len ∧ P (stp + 1) sf.regs sf.keys sf.stk)
        ([1, 1, 1, 1, rBits * (15 * rBits + 27) + 1].getD stp 0) := by
    intro stp hstp b hb o hfb hExb s1 ⟨hTwo1, hRB1, hD1, hKey1, hVB1, hoth1, hk1, hst1, hmid⟩ hpc1
    rcases stp with _ | _ | _ | _ | _ | _ <;>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb
    · subst hb
      refine scReaches_mono (scReaches_detDivMod hfb hExb s1 hpc1 (hk_lt _ (by decide)) (hk_lt _ (by decide))
        (by decide) (by rw [hD1]; exact hD_pos) (by rw [hKey1, hD1]; exact hDiv_B)
        (by rw [hKey1, hD1]; exact hMod_B)) le_rfl fun sf ⟨hpf, hMKf, hHT3f, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hnef _ (by decide) (by decide), hTwo1], by rw [hnef _ (by decide) (by decide), hRB1],
          by rw [hnef _ (by decide) (by decide), hD1], by rw [hnef _ (by decide) (by decide), hKey1],
          by rw [hnef _ (by decide) (by decide), hVB1],
          fun j0 hj0 h0 => by rw [hnef _ (by dsimp [rMatKey, rHashOut, rHTmp3] at h0 ⊢; omega)
            (by dsimp [rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 hj0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hMKf, hKey1, hD1], by rw [hHT3f, hKey1, hD1]⟩
    · subst hb; rcases hmid with ⟨hMK1, hHT3_1⟩
      refine scReaches_mono (scReaches_detSetConst hfb hExb s1 hpc1 (hk_lt _ (by decide)) (by omega))
        le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hnef _ (by decide), hTwo1], by rw [hnef _ (by decide), hRB1],
          by rw [hnef _ (by decide), hD1], by rw [hnef _ (by decide), hKey1], by rw [hnef _ (by decide), hVB1],
          fun j0 hj0 h0 => by rw [hnef _ (by dsimp [rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 hj0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hMK1], by rw [hnef _ (by decide), hHT3_1], hof⟩
    · subst hb; rcases hmid with ⟨hMK1, hHT3_1, hHO1⟩
      refine scReaches_mono (scReaches_detSetConst hfb hExb s1 hpc1 (hk_lt _ (by decide)) h1B)
        le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hnef _ (by decide), hTwo1], by rw [hnef _ (by decide), hRB1],
          by rw [hnef _ (by decide), hD1], by rw [hnef _ (by decide), hKey1], by rw [hnef _ (by decide), hVB1],
          fun j0 hj0 h0 => by rw [hnef _ (by dsimp [rPow2i, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 hj0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hMK1], by rw [hnef _ (by decide), hHT3_1],
          by rw [hnef _ (by decide), hHO1], hof⟩
    · subst hb; rcases hmid with ⟨hMK1, hHT3_1, hHO1, hPow1⟩
      refine scReaches_mono (scReaches_detSetConst hfb hExb s1 hpc1 (hk_lt _ (by decide)) (by omega))
        le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hnef _ (by decide), hTwo1], by rw [hnef _ (by decide), hRB1],
          by rw [hnef _ (by decide), hD1], by rw [hnef _ (by decide), hKey1], by rw [hnef _ (by decide), hVB1],
          fun j0 hj0 h0 => by rw [hnef _ (by dsimp [rLoopI, rHashOut, rHTmp3] at h0 ⊢; omega), hoth1 j0 hj0 h0],
          hkf.trans hk1, hsf.trans hst1, by rw [hnef _ (by decide), hMK1], by rw [hnef _ (by decide), hHT3_1],
          by rw [hnef _ (by decide), hHO1], by rw [hnef _ (by decide), hPow1], hof⟩
    · subst hb; rcases hmid with ⟨hMK1, hHT3_1, hHO1, hPow1, hI1⟩
      let Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
        ∃ i ≤ rBits, regs rTwo = 2 ∧ regs rRB = rBits ∧ regs rD = D ∧ regs rEvalKey = key ∧
        regs rMatKey = key / D ∧ regs rHTmp3 = key % D ∧ regs rVecB = xSeed ∧
        regs rLoopI = i ∧ regs rPow2i = 2 ^ i ∧ regs rHashOut = bitsPrefix rBits hBits i ∧
        (∀ j0 < 48, j0 < rHashOut ∨ rHTmp3 < j0 → regs j0 = s1.regs j0) ∧ keys = s1.keys ∧ stk = s1.stk
      have hw := scReaches_whileLt (M := S) (x := x) (off := o) (iReg := rLoopI) (bndReg := rRB)
        (body := scToeplitzOuterBody) hfb hExb Inv
        (fun sf => sf.regs rTwo = 2 ∧ sf.regs rRB = rBits ∧ sf.regs rD = D ∧ sf.regs rEvalKey = key ∧
          sf.regs rVecB = xSeed ∧ (∀ j0 < 48, j0 < rHashOut ∨ rHTmp3 < j0 → sf.regs j0 = s.regs j0) ∧
          sf.keys = s.keys ∧ sf.stk = s.stk ∧ sf.regs rHashOut = bitsPrefix rBits hBits rBits)
        (15 * rBits + 25)
        (fun s2 hp2 ⟨i, hile, hTwo2, hRB2, hD2, hKey2, hMK2, hHT3_2, hVB2, hI2, hPow2, hHO2,
            hoth2, hk2, hst2⟩ hlt => by
          have hilt : i < rBits := by rw [hI2, hRB2] at hlt; exact hlt
          have hfBody := (scFits_while_parts (.whileLt rLoopI rRB)
            (fun nB nE => .det (.branchLt rLoopI rRB nB nE)) scToeplitzOuterBody rfl rfl hfb).2.1
          have hlenW : W.len = 1 + scToeplitzOuterBody.len + 1 := rfl
          have hExBody : o + 1 + scToeplitzOuterBody.len < S.prog.length := by rw [hlenW] at hExb; omega
          refine scReaches_mono (scToeplitzOuterBody_spec S hRegs x hfBody hExBody s2 hp2 hilt h2rB hD_ltB
            hTwo2 hRB2 hMK2 hHT3_2 hVB2 hI2 hPow2 hHO2) le_rfl
            fun sf ⟨hpf, hHOf, hPowf, hIf, hMKf, hVBf, hHT3f, hothf, hkf, hsf⟩ =>
              ⟨hpf, ⟨i + 1, by omega, by rw [hothf _ (Or.inl (by decide)), hTwo2],
                by rw [hothf _ (Or.inl (by decide)), hRB2], by rw [hothf _ (Or.inl (by decide)), hD2],
                by rw [hothf _ (Or.inl (by decide)), hKey2], hMKf, hHT3f, hVBf, hIf, hPowf, hHOf,
                fun j0 hj0 h0 => by rw [hothf j0 h0, hoth2 j0 hj0 h0], hkf.trans hk2, hsf.trans hst2⟩,
                by rw [hothf _ (Or.inl (by decide)), hRB2, hIf, hI2]; omega⟩)
        (fun sf _ ⟨i, hile, hTwo2, hRB2, hD2, hKey2, _, _, hVB2, hI2, _, hHO2, hoth2, hk2, hst2⟩ hn => by
          have hieq : i = rBits := (by rw [hI2, hRB2] at hn; omega); subst hieq
          exact ⟨hTwo2, hRB2, hD2, hKey2, hVB2, fun j0 hj0 h0 => by rw [hoth2 j0 hj0 h0, hoth1 j0 hj0 h0],
            hk2.trans hk1, hst2.trans hst1, hHO2⟩)
        rBits s1 hpc1 ⟨0, Nat.zero_le _, hTwo1, hRB1, hD1, hKey1, hMK1, hHT3_1, hVB1, hI1, hPow1, hHO1,
          fun _ _ _ => rfl, rfl, rfl⟩ (by rw [hRB1, hI1]; omega)
      exact scReaches_mono hw (by simp [List.getD]) fun sf ⟨hpf, hex⟩ => ⟨hpf, hex⟩
    · simp [toeplitzHashList] at hstp; omega
  have hseq := scReaches_seqList toeplitzHashList off P [1, 1, 1, 1, rBits * (15 * rBits + 27) + 1] rfl
    hStep s hFits hExit ⟨hTwo, hRB, hD, hKey, hVec, fun _ _ _ => rfl, rfl, rfl, trivial⟩ hpc
  exact scReaches_mono hseq (by simp [List.sum_cons]; nlinarith)
    fun sf ⟨hpf, _, _, _, _, _, hothf, hkf, hsf, hHOf⟩ =>
      ⟨hpf, by rw [hHOf, bitsPrefix_eq_bitsToNat]; rfl, hothf, hkf, hsf⟩

/-- Word-register capacity bounds derived from `NisanInitOut`. -/
theorem nisan_init_bounds_B (M : RLMachine) (hM : M.WellFormed) (S : SCMachine)
    (hExp : S.spaceExp = nisanSpaceExp M) {n k rBits : Nat} {regs : Nat → Nat}
    (hInit : NisanInitOut M S n k rBits regs) :
    0 < 2 ^ rBits ∧ 2 ^ k < 2 ^ rBits ∧ k < 2 ^ rBits ∧
    2 * rBits < lsRegBound S.spaceExp n ∧
    (2 ^ rBits) ^ 3 < lsRegBound S.spaceExp n ∧
    (M.configCount n) ^ 2 * 2 ^ rBits < lsRegBound S.spaceExp n := by
  have hm := nisan_word_bounds M hM n
  have hm_e0 : (n + 2) ^ nisanE0 M < lsRegBound S.spaceExp n := by rw [hExp]; exact hm.2.2.2.2.2.1
  have hm_3e0 : (n + 2) ^ (3 * nisanE0 M) < lsRegBound S.spaceExp n := (by rw [hExp]; exact hm.2.2.2.2.2.2.2.1)
  have hD_pos : 0 < 2 ^ rBits := Nat.pow_pos (by decide); have hN_pos : 1 ≤ M.configCount n := M.configCount_pos hM n
  have hN4 : 1 ≤ (M.configCount n) ^ 4 := Nat.pow_pos hN_pos; have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
  have h2k_lt_D : 2 ^ k < 2 ^ rBits := by
    have h6 : 6 * 2 ^ k ≤ (6 * 2 ^ k) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    have hmul : 2 * (M.configCount n) ^ 4 * (6 * 2 ^ k) ≤ 2 * (M.configCount n) ^ 4 * (6 * 2 ^ k) ^ 2 :=
      Nat.mul_le_mul_left _ h6
    have hk6 : 2 ^ k < 2 * (M.configCount n) ^ 4 * (6 * 2 ^ k) := by nlinarith
    exact lt_of_lt_of_le hk6 (le_trans hmul hInit.d_ge)
  have hk_lt_D : k < 2 ^ rBits := lt_trans (Nat.lt_pow_self (n := k) (by decide : 1 < 2)) h2k_lt_D
  have hr2_lt_D3 : 2 * rBits < (2 ^ rBits) ^ 3 := by
    have hrb : rBits < 2 ^ rBits := Nat.lt_pow_self (n := rBits) (by decide : 1 < 2); have h72 : 72 ≤ 2 ^ rBits := by
      calc 72 ≤ 2 * 1 * (6 * 1) ^ 2 := by decide
        _ ≤ 2 * (M.configCount n) ^ 4 * (6 * 2 ^ k) ^ 2 := by nlinarith [Nat.mul_pos h2k_pos h2k_pos]
        _ ≤ 2 ^ rBits := hInit.d_ge
    calc 2 * rBits < 2 * 2 ^ rBits := by omega
      _ ≤ 2 ^ rBits * (2 ^ rBits * 2 ^ rBits) := by nlinarith
      _ = (2 ^ rBits) ^ 3 := by ring
  have hD3_le : (2 ^ rBits) ^ 3 < (n + 2) ^ (3 * nisanE0 M) := by
    rw [Nat.mul_comm 3 (nisanE0 M), Nat.pow_mul]; exact Nat.pow_lt_pow_left hInit.d_lt_e0 (by decide)
  have hN2_le : (M.configCount n) ^ 2 ≤ (n + 2) ^ (2 * nisanE0 M) := by
    have hexp : M.prog.length + M.spaceExp * M.numRegs ≤ nisanE0 M := by
      have := hM.2.1; dsimp [nisanE0]; nlinarith
    have hN1 : M.configCount n ≤ (n + 2) ^ nisanE0 M := le_trans hm.2.2.1 (Nat.pow_le_pow_right (by omega) hexp)
    calc (M.configCount n) ^ 2 ≤ ((n + 2) ^ nisanE0 M) ^ 2 := Nat.pow_le_pow_left hN1 2
      _ = (n + 2) ^ (2 * nisanE0 M) := by rw [← Nat.pow_mul, Nat.mul_comm _ 2]
  have hN2D : (M.configCount n) ^ 2 * 2 ^ rBits < (n + 2) ^ (3 * nisanE0 M) := by
    have hmul : (M.configCount n) ^ 2 * 2 ^ rBits < (n + 2) ^ (2 * nisanE0 M) * (n + 2) ^ nisanE0 M :=
      Nat.mul_lt_mul_of_le_of_lt' hN2_le hInit.d_lt_e0 (Nat.pow_pos (by omega))
    rwa [← Nat.pow_add, show 2 * nisanE0 M + nisanE0 M = 3 * nisanE0 M by omega] at hmul
  exact ⟨hD_pos, h2k_lt_D, hk_lt_D, lt_trans (lt_trans hr2_lt_D3 hD3_le) hm_3e0,
    lt_trans hD3_le hm_3e0, lt_trans hN2D hm_3e0⟩

end PNP.NisanRLInSC
