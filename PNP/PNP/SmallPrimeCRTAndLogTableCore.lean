/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BonetPitassiRazCRTRecon
import PNP.AllenderKouckyTC0CompositionCore

/-!
# Small-Prime Primorials, Discrete-Log Tables, `IADD`, and CRT Reconstruction in `TC⁰`

This module formalizes the small-modulus arithmetic and Chinese Remainder Theorem (CRT) engine
underlying constant-depth threshold circuits (`TC⁰`) for iterated multiplication (`IMUL`) and
exact binary integer division (`DIV`), supporting Beame, Cook, & Hoover (*SICOMP* 15(4):994–1003,
1986), Hesse, Allender, & Barrington (*JCSS* 65(4):695–716, 2002), and Jeřábek
(*Arch. Math. Logic* (2022), `doi:10.1007/s00153-021-00810-6`):

1. **Binary Encodings, Primorials, & Choice-Free Discrete-Log Reduction (`Section 1`):**
   - Little-endian binary encoding/decoding (`bitsToNat`, `natToBits`, `bitWidth`) and exact
     slice concatenation lemmas.
   - Primorial products `primorial B = prodList (smallPrimes B)` (`2^B ≤ primorial B`,
     `p ≤ 2*(B+1)*(B+5)`, `(smallPrimes B).length ≤ B`) built on `BonetPitassiRazSmallPrimes`.
   - Multiplicative discrete-log reduction `iterModProd_eq_powMod_dlogSum` over `(ℤ / pℤ)ˣ`,
     reducing `n`-fold modular products mod `p` to iterated integer addition of discrete logs.
   - Quotient-rank Lagrange CRT theorem (`crtReconNat_spec`): writing
     `T = ∑_i α_i * (M / p_i)` with `α_i < p_i` gives `crtQuotRank ps rs = T / M < ps.length`
     and unique recovery `crtReconNat ps rs = T - crtQuotRank * M < M`.
2. **Composable Constant-Depth `TC⁰` Layer Builders, Comparators, & Arithmetic (`Section 2`):**
   - Uniform parallel `.ltf`-layer combinators (`inputTC0Layer`, `appendLTFLayer`,
     `appendNegLayer`) with verified depth, validity, weight, and evaluation invariants.
   - Constant-depth unit-weight `TC⁰` circuits for general comparison (`cmpGeTC0`, `depth ≤ 3`,
     `|w| ≤ 1`), constant threshold comparison (`cmpGeConstGates`, `|w| ≤ 1`), and
     carry-lookahead binary addition/subtraction (`addTwoTC0` in `depth ≤ 5`, `subTC0` in
     `depth ≤ 6`, both with `|w| ≤ 1`).
3. **Iterated Integer Addition (`IADD`) and Small-Prime Mod-Product Circuits (`Section 3`):**
   - Explicit `TC⁰` unary-table builder (`appendUnaryTables`, `depth + 3`, `|w| ≤ 1`) and
     multi-output circuit `iaddTC0 m w outW` (`depth ≤ 8`, `|w| ≤ 1`) using one-stage `K`-bit
     block sums (`m < 2^K ≤ 2*(m+1)`) reduced via even/odd blocks and summed by `addTwoTC0`.
   - Explicit `TC⁰` circuit `iterModMulPrimeTC0 p m n outW` (`depth ≤ 8`, `|w| ≤ 1`) reducing `m`
     `n`-bit inputs modulo prime `p` via `2^j % p` weights, extracting `dlog p` and zero flags,
     and computing `powMod (primRoot p) (dlogSumMod % (p - 1)) p` masked by `!hasZeroMod`
     (composed with constructive CRT reconstruction in `PNP.BeameCookHooverTC0Division`).
-/

namespace PNP.SmallPrimeCRTAndLogTableCore

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.ThresholdAndNaturalProofsFrontier
  (TC0GateOp TC0Circuit ltfWireSum tc0EvalGates tc0Depths tc0GateDepth InTC0
   intSum intSum_nil intSum_cons intSum_append intSum_map intSum_congr intSum_add intSum_sub
   intSum_mul_left intSum_mul_right intSum_const intSum_le_intSum intSum_nonneg
   natSum natSum_append natSum_congr natSum_map natSum_mul_left natSum_add natSum_const natSum_le_natSum)
open PNP.AllenderKouckyTC0Amplification
  (WireSrc evalWireSrcWord TC0MultiCircuit appendTC0Subcircuit appendTC0Subcircuit_eval
   appendTC0Subcircuit_valid appendTC0Subcircuit_depths appendTC0Subcircuit_bounds
   foldl_max_le_of_mem)
open PNP.BonetPitassiRazSmallPrimes
  (IsPrime isPrimeBool isPrimeBool_eq_true_iff prodList prodList_pos prodList_append
   dvd_prodList_of_mem smallPrimesBound smallPrimesBound_le_quad smallPrimes smallPrimes_spec
   powMod powMod_eq_pow_mod powMod_lt primRoot primRoot_spec dlog dlog_spec
   dlog_powMod_primRoot dlog_one dlog_mul isPrime_dvd_mul isPrime_coprime_prodList)
open PNP.BonetPitassiRazCRTRecon
  (invMod invMod_spec prodList_eraseIdx_mul prodList_div_eq prodList_div_coprime
   dvd_prodList_div_of_ne crtCoeff crtCoeff_spec)

/-! ## Section 1: Binary Encodings, Primorials, Discrete-Log Reduction, & CRT -/

/-- Minimum bit width strictly exceeding `n`: `n < 2 ^ bitWidth n` for all `n : Nat`. -/
def bitWidth (n : Nat) : Nat :=
  Nat.log 2 n + 1

/-- Every `n : Nat` satisfies `n < 2 ^ bitWidth n`. -/
theorem lt_pow_bitWidth (n : Nat) : n < 2 ^ bitWidth n := by
  dsimp only [bitWidth]
  exact Nat.lt_pow_succ_log_self Nat.one_lt_two n

/-- Bound on `2 ^ bitWidth n`: always `2 ^ bitWidth n ≤ 2 * (n + 1)`. -/
theorem two_pow_bitWidth_le (n : Nat) : 2 ^ bitWidth n ≤ 2 * (n + 1) := by
  dsimp only [bitWidth]
  rw [Nat.pow_succ, Nat.mul_comm]
  cases n with
  | zero => simp
  | succ k =>
      have h : 2 ^ Nat.log 2 (k + 1) ≤ k + 1 := Nat.pow_log_le_self 2 (by omega)
      omega

/-- At least `1` bit is always allocated by `bitWidth`. -/
theorem one_le_bitWidth (n : Nat) : 1 ≤ bitWidth n := by
  dsimp only [bitWidth]; omega

/-- Decodes a little-endian Boolean word `bs` into a natural number `∑_i bs[i].toNat * 2^i`. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsToNat bs

/-- Encodes `x : Nat` into a little-endian `Word` of length `w`. -/
def natToBits (w x : Nat) : Word :=
  List.ofFn fun j : Fin w => x.testBit j.1

/-- `natToBits w x` always has length `w`. -/
@[simp]
theorem natToBits_length (w x : Nat) : (natToBits w x).length = w := by
  dsimp only [natToBits]
  simp

/-- `lookup (natToBits w x) j` agrees with `x.testBit j` for `j < w` and `false` otherwise. -/
theorem lookup_natToBits (w x j : Nat) :
    lookup (natToBits w x) j = if j < w then x.testBit j else false := by
  dsimp only [natToBits, lookup]
  by_cases hj : j < w
  · simp [hj]
  · simp [hj]

/-- `bitsToNat` strictly respects word length: `bitsToNat bs < 2 ^ bs.length`. -/
theorem bitsToNat_lt : ∀ bs : Word, bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
      have ih := bitsToNat_lt bs
      dsimp only [bitsToNat, List.length_cons]
      rw [Nat.pow_succ, Nat.mul_comm]
      cases b <;> simp <;> omega

/-- Concatenation law for `bitsToNat`. -/
theorem bitsToNat_append : ∀ a b : Word,
    bitsToNat (a ++ b) = bitsToNat a + 2 ^ a.length * bitsToNat b
  | [], b => by simp [bitsToNat]
  | x :: xs, b => by
      rw [List.cons_append, bitsToNat, bitsToNat_append xs b, bitsToNat, List.length_cons,
        Nat.pow_succ, Nat.mul_comm (2 ^ xs.length) 2, Nat.mul_assoc]
      omega

/-- Splitting a word at `k` decomposes `bitsToNat w` into `lo + 2^k * hi` when `k ≤ w.length`. -/
theorem bitsToNat_take_drop {w : Word} {k : Nat} (hk : k ≤ w.length) :
    bitsToNat w = bitsToNat (w.take k) + 2 ^ k * bitsToNat (w.drop k) := by
  have h1 := bitsToNat_append (w.take k) (w.drop k)
  rw [List.take_append_drop, List.length_take_of_le hk] at h1
  exact h1

/-- `bitsToNat (w.take k)` equals `bitsToNat w % 2 ^ k`. -/
theorem bitsToNat_take (w : Word) (k : Nat) :
    bitsToNat (w.take k) = bitsToNat w % 2 ^ k := by
  by_cases hk : k ≤ w.length
  · have hsplit := bitsToNat_take_drop hk
    have hlt : bitsToNat (w.take k) < 2 ^ k := by
      have := bitsToNat_lt (w.take k)
      rwa [List.length_take_of_le hk] at this
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · have hge : w.length ≤ k := by omega
    rw [List.take_of_length_le hge]
    have hpow : 2 ^ w.length ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bitsToNat_lt w) hpow)).symm

/-- `bitsToNat (w.drop k)` equals `bitsToNat w / 2 ^ k`. -/
theorem bitsToNat_drop (w : Word) (k : Nat) :
    bitsToNat (w.drop k) = bitsToNat w / 2 ^ k := by
  by_cases hk : k ≤ w.length
  · have hsplit := bitsToNat_take_drop hk
    have hlt : bitsToNat (w.take k) < 2 ^ k := by
      have := bitsToNat_lt (w.take k)
      rwa [List.length_take_of_le hk] at this
    conv_rhs => rw [hsplit]
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlt, Nat.zero_add]
  · have hge : w.length ≤ k := by omega
    rw [List.drop_of_length_le hge, bitsToNat]
    have hpow : 2 ^ w.length ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
    exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (bitsToNat_lt w) hpow)).symm

private theorem natToBits_succ (w x : Nat) :
    natToBits (w + 1) x = decide (x % 2 = 1) :: natToBits w (x / 2) := by
  dsimp only [natToBits]
  rw [List.ofFn_succ]
  congr 1
  · simp [Nat.testBit_zero]
  · exact congrArg List.ofFn (funext fun j => Nat.testBit_succ x j.1)

/-- Decoding `natToBits w x` recovers `x % 2 ^ w`. -/
theorem bitsToNat_natToBits : ∀ w x : Nat, bitsToNat (natToBits w x) = x % 2 ^ w
  | 0, x => by simp [natToBits, bitsToNat, Nat.mod_one]
  | w + 1, x => by
      rw [natToBits_succ, bitsToNat, bitsToNat_natToBits w (x / 2)]
      have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv_mod : (x / 2) % 2 ^ w = (x % (2 * 2 ^ w)) / 2 := by
        rw [Nat.mul_comm 2 (2 ^ w), Nat.mod_mul_left_div_self]
      have hmod2 : (x % (2 * 2 ^ w)) % 2 = x % 2 :=
        Nat.mod_mod_of_dvd x ⟨2 ^ w, rfl⟩
      have hdecomp : x % (2 * 2 ^ w) = (x % (2 * 2 ^ w)) % 2 + 2 * ((x % (2 * 2 ^ w)) / 2) := by omega
      rw [hpow, hdecomp, hmod2, ← hdiv_mod]
      by_cases hodd : x % 2 = 1
      · simp [hodd]
      · have h0 : x % 2 = 0 := by omega
        simp [h0]

/-- Bit `j` of `bitsToNat bs` matches `lookup bs j`. -/
theorem testBit_bitsToNat : ∀ (bs : Word) (j : Nat), (bitsToNat bs).testBit j = lookup bs j
  | [], j => by simp [bitsToNat, lookup]
  | b :: bs, 0 => by
      dsimp only [bitsToNat, lookup]
      simp only [List.getElem?_cons_zero, Option.getD_some, Nat.testBit_zero]
      cases b <;> simp
  | b :: bs, j + 1 => by
      dsimp only [bitsToNat, lookup]
      simp only [List.getElem?_cons_succ]
      rw [Nat.testBit_succ]
      have hdiv : (b.toNat + 2 * bitsToNat bs) / 2 = bitsToNat bs := by
        cases b with
        | false => simp
        | true => simp; omega
      rw [hdiv]
      exact testBit_bitsToNat bs j

/-- Round-trip: `natToBits bs.length (bitsToNat bs) = bs`. -/
theorem natToBits_bitsToNat (bs : Word) : natToBits bs.length (bitsToNat bs) = bs := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [natToBits, List.getElem_ofFn]
    rw [testBit_bitsToNat bs i]
    dsimp only [lookup]
    rw [List.getElem?_eq_getElem hi2, Option.getD_some]

/-- `bitsToNat` maps all-`false` words of any length to `0`. -/
theorem bitsToNat_replicate_false : ∀ k : Nat, bitsToNat (List.replicate k false) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, bitsToNat, bitsToNat_replicate_false k]

/-- `bitsToNat (List.replicate k true) = 2 ^ k - 1`. -/
theorem bitsToNat_replicate_true : ∀ k : Nat, bitsToNat (List.replicate k true) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ, bitsToNat, bitsToNat_replicate_true k, Bool.toNat_true, Nat.pow_succ]
      have hp : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
      omega

private theorem localNatSum_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    natSum (a :: l) f = f a + natSum l f := by
  dsimp only [natSum]
  rw [List.foldl_cons, Nat.zero_add]
  suffices h : ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 from h l (f a)
  intro xs; induction xs with
  | nil => intro init; exact (Nat.add_zero init).symm
  | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f x), ih (f x), Nat.add_assoc]

private theorem natSum_range_succ_shift (n : Nat) (f : Nat → Nat) :
    natSum (0 :: (List.range n).map Nat.succ) f = f 0 + natSum (List.range n) (fun j => f (j + 1)) := by
  rw [localNatSum_cons, natSum_map]

/-- Exact `natSum` formula for `bitsToNat`: `∑_{j < bs.length} (lookup bs j).toNat * 2^j`. -/
theorem bitsToNat_eq_natSum (bs : Word) :
    bitsToNat bs = natSum (List.range bs.length) (fun j => (lookup bs j).toNat * 2 ^ j) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rw [bitsToNat, List.length_cons, List.range_succ_eq_map, natSum_range_succ_shift]
      rw [show (lookup (b :: bs) 0).toNat * 2 ^ 0 = b.toNat by simp [lookup]]
      congr 1
      have hcong : natSum (List.range bs.length) (fun j => (lookup (b :: bs) (j + 1)).toNat * 2 ^ (j + 1)) =
          natSum (List.range bs.length) (fun j => 2 * ((lookup bs j).toNat * 2 ^ j)) := by
        apply natSum_congr
        intro j _
        simp only [lookup, List.getElem?_cons_succ, Nat.pow_succ]
        rw [Nat.mul_comm (2 ^ j) 2, Nat.mul_left_comm]
      rw [hcong, ← natSum_mul_left, ih]

/-- Modular reduction of `bitsToNat bs` modulo any `p`:
`(bitsToNat bs) % p = (∑_{j < bs.length} (lookup bs j).toNat * (2^j % p)) % p`. -/
theorem bitsToNat_mod_eq_natSum (bs : Word) (p : Nat) :
    bitsToNat bs % p =
      natSum (List.range bs.length) (fun j => (lookup bs j).toNat * (2 ^ j % p)) % p := by
  rw [bitsToNat_eq_natSum]
  induction (List.range bs.length) with
  | nil => rfl
  | cons j js ih =>
      rw [localNatSum_cons, localNatSum_cons, Nat.add_mod, ih, ← Nat.add_mod]
      conv_lhs => rw [Nat.add_mod, Nat.mul_mod ((lookup bs j).toNat) (2 ^ j) p]
      conv_rhs => rw [Nat.add_mod, Nat.mul_mod ((lookup bs j).toNat) (2 ^ j % p) p, Nat.mod_mod]

/-- Choice-free small-prime primorial product exceeding `2^B`. -/
def primorial (B : Nat) : Nat :=
  prodList (smallPrimes B)

/-- Maximum prime in `smallPrimes B` (`2` if empty). -/
def smallPrimesMax (B : Nat) : Nat :=
  (smallPrimes B).foldl max 2

/-- Every prime in `smallPrimes B` is at most `smallPrimesMax B`, and `smallPrimesMax B ≤ smallPrimesBound B`. -/
theorem smallPrimesMax_spec (B : Nat) :
    (∀ p ∈ smallPrimes B, p ≤ smallPrimesMax B) ∧
    2 ≤ smallPrimesMax B ∧
    smallPrimesMax B ≤ smallPrimesBound B := by
  have hspec := smallPrimes_spec B
  have hfold_ge : ∀ (l : List Nat) (init : Nat), init ≤ l.foldl max init := by
    intro l; induction l with
    | nil => intro _; exact Nat.le_refl _
    | cons a l ih => intro init; exact Nat.le_trans (Nat.le_max_left init a) (ih (max init a))
  have hfold_mem : ∀ (l : List Nat) (init : Nat), ∀ p ∈ l, p ≤ l.foldl max init := by
    intro l; induction l with
    | nil => intro _ _ hp; cases hp
    | cons a l ih =>
        intro init p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Nat.le_trans (Nat.le_max_right init p) (hfold_ge l (max init p))
        · exact ih (max init a) p hp'
  have hfold_le : ∀ (l : List Nat) (init M : Nat), init ≤ M → (∀ p ∈ l, p ≤ M) → l.foldl max init ≤ M := by
    intro l; induction l with
    | nil => intro _ _ hi _; exact hi
    | cons a l ih =>
        intro init M hi hall
        apply ih (max init a) M (Nat.max_le.mpr ⟨hi, hall a List.mem_cons_self⟩)
        intro p hp; exact hall p (List.mem_cons_of_mem a hp)
  have h2_le_bd : 2 ≤ smallPrimesBound B := by
    dsimp only [smallPrimesBound]
    have hprod : 1 ≤ (B + 1) * (B + 5) := Nat.mul_pos (by omega) (by omega)
    rw [Nat.mul_assoc]; omega
  exact ⟨hfold_mem _ 2, hfold_ge _ 2, hfold_le _ 2 _ h2_le_bd hspec.2.2.1⟩

/-- Full specification of `smallPrimes B` and `primorial B`. -/
theorem primorial_spec (B : Nat) :
    (∀ p ∈ smallPrimes B, IsPrime p) ∧
    (smallPrimes B).Nodup ∧
    (smallPrimes B).Pairwise (· < ·) ∧
    (∀ p ∈ smallPrimes B, p ≤ smallPrimesBound B) ∧
    2 ^ B ≤ primorial B ∧
    primorial B < 2 ^ B * (smallPrimesBound B + 1) ∧
    (smallPrimes B).length ≤ B := by
  have h := smallPrimes_spec B
  have hnd : (smallPrimes B).Nodup :=
    List.Pairwise.imp (fun hlt => Nat.ne_of_lt hlt) h.2.1
  exact ⟨h.1, hnd, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Iterated product of a list of natural numbers. -/
def iterProd (xs : List Nat) : Nat :=
  xs.foldl (· * ·) 1

/-- Iterated product modulo `p`. -/
def iterModProd (p : Nat) (xs : List Nat) : Nat :=
  iterProd xs % p

/-- Checks whether any factor in `xs` vanishes modulo `p`. -/
def hasZeroMod (p : Nat) (xs : List Nat) : Bool :=
  xs.any (fun x => decide (x % p = 0))

/-- Sum of discrete logarithms `dlog p x` over a list `xs` of factors. -/
def dlogSumMod (p : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun x => dlog p x)).foldl (· + ·) 0

private theorem iterProd_eq_prodList (xs : List Nat) : iterProd xs = prodList xs := by
  dsimp only [iterProd]
  suffices h : ∀ (l : List Nat) (acc : Nat), l.foldl (· * ·) acc = acc * prodList l by
    simpa using h xs 1
  intro l; induction l with
  | nil => intro acc; simp [prodList]
  | cons a as ih =>
      intro acc
      simp only [List.foldl_cons, prodList, ih]
      exact Nat.mul_assoc acc a (prodList as)

private theorem dlogSumMod_cons (p x : Nat) (xs : List Nat) :
    dlogSumMod p (x :: xs) = dlog p x + dlogSumMod p xs := by
  dsimp only [dlogSumMod]
  suffices h : ∀ (l : List Nat) (acc : Nat), l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 by
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
    exact h (xs.map (dlog p)) (dlog p x)
  intro l; induction l with
  | nil => intro acc; simp
  | cons a l ih =>
      intro acc
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + a), ih a, Nat.add_assoc]

/-- Upper bound on `dlogSumMod p xs`: at most `xs.length * (p - 1)` when `IsPrime p` and no factor is zero mod `p`. -/
theorem dlogSumMod_le {p : Nat} (hp : IsPrime p) :
    ∀ xs : List Nat, hasZeroMod p xs = false → dlogSumMod p xs ≤ xs.length * (p - 1)
  | [], _ => by simp [dlogSumMod]
  | x :: xs, hz => by
      simp only [hasZeroMod, List.any_cons, Bool.or_eq_false_eq_eq_false_and_eq_false, decide_eq_false_iff_not] at hz
      have hspec := dlog_spec hp hz.1
      have ih := dlogSumMod_le hp xs hz.2
      rw [dlogSumMod_cons, List.length_cons, Nat.succ_mul]
      omega

/-- Helper: `dlog p (a % p) = dlog p a` since `dlog` reduces its argument modulo `p`. -/
private theorem dlog_mod_self (p a : Nat) : dlog p (a % p) = dlog p a := by
  dsimp only [dlog]
  simp

/-- **Choice-Free Discrete-Log Homomorphism for Iterated Modular Products:**
For any prime `p`, `(∏ xs) % p = 0` iff `hasZeroMod p xs = true`, and otherwise
`(∏ xs) % p = powMod (primRoot p) (dlogSumMod p xs % (p - 1)) p`. -/
theorem iterModProd_eq_powMod_dlogSum {p : Nat} (hp : IsPrime p) :
    ∀ xs : List Nat,
      (hasZeroMod p xs = true → iterModProd p xs = 0) ∧
      (hasZeroMod p xs = false →
        iterModProd p xs = powMod (primRoot p) (dlogSumMod p xs % (p - 1)) p ∧
        iterModProd p xs ≠ 0)
  | [] => by
      refine ⟨fun h => by simp [hasZeroMod] at h, fun _ => ?_⟩
      have hpr : 1 < p := hp.1
      have h1 : iterModProd p [] = 1 := by simp [iterModProd, iterProd, Nat.mod_eq_of_lt hpr]
      have hds0 : dlogSumMod p [] = 0 := rfl
      constructor
      · rw [h1, hds0, Nat.zero_mod, powMod, Nat.mod_eq_of_lt hpr]
      · omega
  | x :: xs => by
      have ih := iterModProd_eq_powMod_dlogSum hp xs
      have hmul : iterProd (x :: xs) = x * iterProd xs := by
        rw [iterProd_eq_prodList, iterProd_eq_prodList, prodList]
      constructor
      · intro hz
        dsimp only [iterModProd]; rw [hmul]
        simp only [hasZeroMod, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hz
        rcases hz with hx | hxs
        · rw [Nat.mul_mod, hx, Nat.zero_mul, Nat.zero_mod]
        · rw [Nat.mul_mod, show iterProd xs % p = iterModProd p xs from rfl, ih.1 hxs, Nat.mul_zero, Nat.zero_mod]
      · intro hnz
        simp only [hasZeroMod, List.any_cons, Bool.or_eq_false_eq_eq_false_and_eq_false, decide_eq_false_iff_not] at hnz
        obtain ⟨ih_eq, ih_nz⟩ := ih.2 hnz.2
        have hx_nz : x % p ≠ 0 := hnz.1
        have hxs_nz : iterProd xs % p ≠ 0 := ih_nz
        have hprod_nz : (x * iterProd xs) % p ≠ 0 := fun h0 => by
          have hdvd : p ∣ x * iterProd xs := Nat.dvd_of_mod_eq_zero h0
          rcases isPrime_dvd_mul hp hdvd with hx0 | hxs0
          · exact hx_nz (Nat.mod_eq_zero_of_dvd hx0)
          · exact hxs_nz (Nat.mod_eq_zero_of_dvd hxs0)
        have hsum_eq := dlog_spec hp (show (x * iterProd xs) % p ≠ 0 from hprod_nz)
        have hdlog_prod : dlog p (x * iterProd xs) = (dlogSumMod p (x :: xs)) % (p - 1) := by
          rw [← dlog_mod_self p (x * iterProd xs), dlog_mul hp hx_nz hxs_nz]
          have hxs_dlog : dlog p (iterProd xs) = dlogSumMod p xs % (p - 1) := by
            have heq := ih_eq
            dsimp only [iterModProd] at heq
            rw [← dlog_mod_self p (iterProd xs), heq, dlog_powMod_primRoot hp]
            rw [Nat.mod_mod]
          rw [hxs_dlog, dlogSumMod_cons, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        refine ⟨?_, ?_⟩
        · dsimp only [iterModProd]; rw [hmul, ← hsum_eq.2, hdlog_prod]
        · dsimp only [iterModProd]; rw [hmul]; exact hprod_nz

/-- Choice-free Lagrange CRT term multiplier `α_i = (r_i * invMod (M/p_i) p_i) % p_i`. -/
def crtAlpha (ps rs : List Nat) (i : Nat) : Nat :=
  let p := ps.getD i 1
  let m := prodList ps / p
  (rs.getD i 0 * invMod m p) % p

/-- Unreduced Lagrange CRT sum `∑_{i < ps.length} α_i * (M / p_i)`. -/
def crtRawSum (ps rs : List Nat) : Nat :=
  natSum (List.range ps.length) fun i => crtAlpha ps rs i * (prodList ps / ps.getD i 1)

/-- CRT quotient rank `⌊crtRawSum ps rs / prodList ps⌋`. -/
def crtQuotRank (ps rs : List Nat) : Nat :=
  crtRawSum ps rs / prodList ps

/-- Choice-free natural-number CRT reconstruction `crtRawSum ps rs % prodList ps`. -/
def crtReconNat (ps rs : List Nat) : Nat :=
  crtRawSum ps rs % prodList ps

/-- Bound `crtAlpha ps rs i < ps[i]` when `ps[i]` is prime. -/
theorem crtAlpha_lt {ps : List Nat} (hpr : ∀ p ∈ ps, IsPrime p) (rs : List Nat) {i : Nat} (hi : i < ps.length) :
    crtAlpha ps rs i < ps[i] := by
  have hpi : IsPrime ps[i] := hpr _ (List.getElem_mem hi)
  have hget : ps.getD i 1 = ps[i] := by simp [List.getD, hi]
  dsimp only [crtAlpha]; rw [hget]
  exact Nat.mod_lt _ (by have := hpi.1; omega)

/-- Strict upper bound `crtRawSum ps rs < ps.length * prodList ps` for any nonempty prime list `ps`. -/
theorem crtRawSum_lt {ps : List Nat} (hne : ps ≠ []) (hpr : ∀ p ∈ ps, IsPrime p) (rs : List Nat) :
    crtRawSum ps rs < ps.length * prodList ps := by
  dsimp only [crtRawSum]
  have hterm : ∀ i ∈ List.range ps.length,
      crtAlpha ps rs i * (prodList ps / ps.getD i 1) < prodList ps := by
    intro i hi_mem
    have hi : i < ps.length := List.mem_range.mp hi_mem
    have hpi : IsPrime ps[i] := hpr _ (List.getElem_mem hi)
    have hget : ps.getD i 1 = ps[i] := by simp [List.getD, hi]
    have hα : crtAlpha ps rs i < ps[i] := crtAlpha_lt hpr rs hi
    have hpos : 0 < prodList ps / ps[i] := by
      rw [prodList_div_eq hi (by have := hpi.1; omega)]
      exact prodList_pos _ (fun q hq => by have := (hpr q (List.mem_of_mem_eraseIdx hq)).1; omega)
    rw [hget]
    calc crtAlpha ps rs i * (prodList ps / ps[i])
        < ps[i] * (prodList ps / ps[i]) := Nat.mul_lt_mul_of_pos_right hα hpos
      _ = prodList ps := by rw [prodList_div_eq hi (by have := hpi.1; omega), prodList_eraseIdx_mul ps i hi]
  have hlen : 0 < ps.length := List.length_pos_of_ne_nil hne
  have hbound : ∀ l : List Nat, l ≠ [] → (∀ i ∈ l, crtAlpha ps rs i * (prodList ps / ps.getD i 1) < prodList ps) →
      natSum l (fun i => crtAlpha ps rs i * (prodList ps / ps.getD i 1)) < l.length * prodList ps := by
    intro l; induction l with | nil => intro h; exact False.elim (h rfl) | cons a as ih =>
      intro _ hall; rw [localNatSum_cons, List.length_cons, Nat.succ_mul]
      have ha := hall a List.mem_cons_self
      cases as with
      | nil =>
          rw [show natSum ([] : List Nat) (fun i => crtAlpha ps rs i * (prodList ps / ps.getD i 1)) = 0 from rfl]
          omega
      | cons b bs => have ihb := ih (by simp) (fun i hi => hall i (List.mem_cons_of_mem a hi)); omega
  have hrne : List.range ps.length ≠ [] := fun h => by
    have h0 := congrArg List.length h; rw [List.length_range, List.length_nil] at h0; omega
  simpa [List.length_range] using hbound (List.range ps.length) hrne hterm

private theorem dvd_crtRawTerm_of_ne {ps : List Nat} (hpr : ∀ p ∈ ps, IsPrime p) (rs : List Nat)
    {i j : Nat} (hi : i < ps.length) (hj : j < ps.length) (hne : j ≠ i) :
    ps[j] ∣ crtAlpha ps rs i * (prodList ps / ps.getD i 1) := by
  have hpi : IsPrime ps[i] := hpr _ (List.getElem_mem hi)
  rw [show ps.getD i 1 = ps[i] by simp [List.getD, hi]]
  exact Nat.dvd_mul_left_of_dvd (dvd_prodList_div_of_ne hj hi hne (by have := hpi.1; omega)) _

private theorem natSum_range_mod_single (L m j : Nat) (f : Nat → Nat) (hj : j < L)
    (hother : ∀ i < L, i ≠ j → m ∣ f i) : natSum (List.range L) f % m = f j % m := by
  induction L with | zero => omega | succ L ih =>
    rw [List.range_succ, natSum_append, localNatSum_cons, show natSum ([] : List Nat) f = 0 from rfl, Nat.add_zero]
    by_cases hjm : j = L
    · subst hjm
      have hzero : natSum (List.range j) f % m = 0 := by
        clear * - hother
        induction j with | zero => simp [natSum] | succ k ihk =>
          rw [List.range_succ, natSum_append, localNatSum_cons, show natSum ([] : List Nat) f = 0 from rfl,
            Nat.add_zero, Nat.add_mod, ihk (fun i hi hne => hother i (by omega) (by omega)),
            Nat.mod_eq_zero_of_dvd (hother k (by omega) (by omega))]; simp
      rw [Nat.add_mod, hzero, Nat.zero_add, Nat.mod_mod]
    · have hjL : j < L := by omega
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hother L (Nat.lt_succ_self L) (Ne.symm hjm)), Nat.add_zero, Nat.mod_mod]
      exact ih hjL (fun i hi hne => hother i (Nat.lt_succ_of_lt hi) hne)

/-- **Quotient-Rank Lagrange CRT Specification:**
For distinct primes `ps`, `crtReconNat ps rs` satisfies `< prodList ps`, matches `rs[j] % ps[j]`
for every `j < ps.length`, equals `crtRawSum ps rs - crtQuotRank ps rs * prodList ps`, and
satisfies `crtQuotRank ps rs < ps.length` (for `ps ≠ []`). -/
theorem crtReconNat_spec {ps : List Nat} (hpr : ∀ p ∈ ps, IsPrime p) (hnd : ps.Nodup) (rs : List Nat) :
    crtReconNat ps rs < prodList ps ∧
    crtReconNat ps rs = crtRawSum ps rs - crtQuotRank ps rs * prodList ps ∧
    (ps ≠ [] → crtQuotRank ps rs < ps.length) ∧
    ∀ j (hj : j < ps.length), crtReconNat ps rs % ps[j] = rs.getD j 0 % ps[j] := by
  have hM_pos : 0 < prodList ps := prodList_pos ps (fun q hq => by have := (hpr q hq).1; omega)
  have hdivmod : crtQuotRank ps rs * prodList ps + crtReconNat ps rs = crtRawSum ps rs := by
    dsimp only [crtQuotRank, crtReconNat]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hq : ps ≠ [] → crtQuotRank ps rs < ps.length := fun hne => by
    dsimp only [crtQuotRank]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact crtRawSum_lt hne hpr rs)
  refine ⟨Nat.mod_lt _ hM_pos, by omega, hq, fun j hj => ?_⟩
  have hpj : IsPrime ps[j] := hpr _ (List.getElem_mem hj)
  have hraw_mod : crtReconNat ps rs % ps[j] = crtRawSum ps rs % ps[j] :=
    Nat.mod_mod_of_dvd _ (dvd_prodList_of_mem (List.getElem_mem hj))
  rw [hraw_mod]; dsimp only [crtRawSum]
  rw [natSum_range_mod_single ps.length ps[j] j _ hj
    (fun i hi hne => dvd_crtRawTerm_of_ne hpr rs hi hj (Ne.symm hne))]
  have hMj_pos : 0 < prodList ps / ps[j] := by
    rw [prodList_div_eq hj (by have := hpj.1; omega)]
    exact prodList_pos _ (fun q hq => by have := (hpr q (List.mem_of_mem_eraseIdx hq)).1; omega)
  have hinv := invMod_spec (by omega : 1 ≤ prodList ps / ps[j]) hpj.1 (prodList_div_coprime hpr hnd hj)
  dsimp only [crtAlpha]; rw [show ps.getD j 1 = ps[j] by simp [List.getD, hj]]
  calc ((rs.getD j 0 * invMod (prodList ps / ps[j]) ps[j]) % ps[j] * (prodList ps / ps[j])) % ps[j]
      = ((rs.getD j 0 * invMod (prodList ps / ps[j]) ps[j]) * (prodList ps / ps[j])) % ps[j] := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((rs.getD j 0 % ps[j]) * (((prodList ps / ps[j]) * invMod (prodList ps / ps[j]) ps[j]) % ps[j])) % ps[j] := by
          rw [Nat.mul_assoc, Nat.mul_comm (invMod (prodList ps / ps[j]) ps[j]) (prodList ps / ps[j]), Nat.mul_mod]
    _ = rs.getD j 0 % ps[j] := by rw [hinv.2, Nat.mul_one, Nat.mod_mod]

private theorem dvd_sub_of_mod_eq {A B q : Nat} (hle : B ≤ A) (hmod : A % q = B % q) :
    q ∣ (A - B) := by
  have hA := Nat.div_add_mod A q
  have hB := Nat.div_add_mod B q
  have hdiv : B / q ≤ A / q := Nat.div_le_div_right hle
  refine ⟨A / q - B / q, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

/-- **CRT Uniqueness:** If `X < prodList ps` and `X % ps[j] = rs.getD j 0 % ps[j]` for every
`j < ps.length`, then `crtReconNat ps rs = X`. -/
theorem crtReconNat_unique {ps : List Nat} (hpr : ∀ p ∈ ps, IsPrime p) (hnd : ps.Nodup)
    (rs : List Nat) {X : Nat} (hX : X < prodList ps)
    (hmod : ∀ j (hj : j < ps.length), X % ps[j] = rs.getD j 0 % ps[j]) :
    crtReconNat ps rs = X := by
  have hspec := crtReconNat_spec hpr hnd rs
  have hdvd : ∀ (qs : List Nat), (∀ q ∈ qs, IsPrime q) → qs.Nodup →
      ∀ (A B : Nat), (∀ q ∈ qs, A % q = B % q) → prodList qs ∣ (if B ≤ A then A - B else B - A) := by
    intro qs; induction qs with
    | nil => intro _ _ A B _; simp [prodList]
    | cons q qs ih =>
        intro hqpr hqnd A B hcong
        rcases List.nodup_cons.mp hqnd with ⟨hqnm, hqnd'⟩
        have hq : IsPrime q := hqpr q List.mem_cons_self
        have hqpr' : ∀ r ∈ qs, IsPrime r := fun r hr => hqpr r (List.mem_cons_of_mem q hr)
        have hqs_dvd := ih hqpr' hqnd' A B (fun r hr => hcong r (List.mem_cons_of_mem q hr))
        have hq_mod : A % q = B % q := hcong q List.mem_cons_self
        have hq_dvd : q ∣ (if B ≤ A then A - B else B - A) := by
          split_ifs with hle
          · exact dvd_sub_of_mod_eq hle hq_mod
          · exact dvd_sub_of_mod_eq (by omega) hq_mod.symm
        have hcop : Nat.gcd q (prodList qs) = 1 :=
          isPrime_coprime_prodList hq hqpr' (fun r hr heq => hqnm (heq ▸ hr))
        have hmul_dvd : q * prodList qs ∣ (if B ≤ A then A - B else B - A) :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hq_dvd hqs_dvd
        simpa [prodList] using hmul_dvd
  have hcong : ∀ q ∈ ps, crtReconNat ps rs % q = X % q := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hspec.2.2.2 j hj, hmod j hj]
  have hdvd_M := hdvd ps hpr hnd (crtReconNat ps rs) X hcong
  split_ifs at hdvd_M with hle
  · have hlt_diff : crtReconNat ps rs - X < prodList ps := by omega
    have h0 : crtReconNat ps rs - X = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_M hlt_diff
    omega
  · have hlt_diff : X - crtReconNat ps rs < prodList ps := by omega
    have h0 : X - crtReconNat ps rs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_M hlt_diff
    omega

/-! ## Section 2: Composable `TC⁰` Layer Builders, Comparators, & Arithmetic -/

private theorem ltfWireSum_eq_sum (prev : List Bool) :
    ∀ (srcs : List Nat) (ws : List Int),
      ltfWireSum prev srcs ws =
        intSum (List.range (min srcs.length ws.length))
          (fun k => if lookup prev (srcs.getD k 0) then ws.getD k 0 else 0)
  | [], _ => by simp [ltfWireSum, intSum]
  | _, [] => by simp [ltfWireSum, intSum]
  | s :: srcs, w :: ws => by
      dsimp only [ltfWireSum]
      rw [List.zip_cons_cons, intSum_cons, List.length_cons, List.length_cons,
        Nat.add_min_add_right, List.range_succ_eq_map]
      have hshift : intSum (0 :: (List.range (min srcs.length ws.length)).map Nat.succ)
          (fun k => if lookup prev ((s :: srcs).getD k 0) then (w :: ws).getD k 0 else 0) =
          (if lookup prev ((s :: srcs).getD 0 0) then (w :: ws).getD 0 0 else 0) +
            intSum (List.range (min srcs.length ws.length))
              (fun k => if lookup prev ((s :: srcs).getD (k + 1) 0) then (w :: ws).getD (k + 1) 0 else 0) := by
        rw [intSum_cons, intSum_map]
      rw [hshift]
      have ih := ltfWireSum_eq_sum prev srcs ws
      dsimp only [ltfWireSum] at ih
      rw [ih]
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
      congr 1

/-- Invariant: `ltfWireSum` is invariant under extending `prev` past all referenced wires. -/
theorem ltfWireSum_append_of_lt (pre ext : List Bool) :
    ∀ (srcs : List Nat) (ws : List Int),
      (∀ s ∈ srcs, s < pre.length) →
      ltfWireSum (pre ++ ext) srcs ws = ltfWireSum pre srcs ws
  | [], _, _ => rfl
  | _ :: _, [], _ => by simp [ltfWireSum, intSum]
  | s :: srcs, w :: ws, hs => by
      dsimp only [ltfWireSum]
      rw [List.zip_cons_cons, intSum_cons, intSum_cons]
      have hs0 : s < pre.length := hs s List.mem_cons_self
      have hlook : lookup (pre ++ ext) s = lookup pre s := by
        dsimp only [lookup]
        rw [List.getElem?_append_left hs0]
      rw [hlook]
      have ih := ltfWireSum_append_of_lt pre ext srcs ws (fun u hu => hs u (List.mem_cons_of_mem s hu))
      dsimp only [ltfWireSum] at ih
      rw [ih]

/-- Gate max absolute weight helper matching `TC0MultiCircuit.maxAbsWeight`. -/
def gateMaxAbsWeight : TC0GateOp → Nat
  | .ltf _ ws _ => ws.foldl (fun m w => max m w.natAbs) 0
  | _ => 0

private theorem multiMaxAbsWeight_eq (n : Nat) (gs : List TC0GateOp) (outs : List Nat) :
    (TC0MultiCircuit.mk n gs outs).maxAbsWeight = gs.foldl (fun acc g => max acc (gateMaxAbsWeight g)) 0 := by
  dsimp only [TC0MultiCircuit.maxAbsWeight]
  congr 1
  funext acc g
  cases g <;> simp [gateMaxAbsWeight]

private theorem foldl_max_le_of_all (gs : List TC0GateOp) (B : Nat) :
    ∀ init : Nat, init ≤ B → (∀ g ∈ gs, gateMaxAbsWeight g ≤ B) →
      gs.foldl (fun acc g => max acc (gateMaxAbsWeight g)) init ≤ B := by
  induction gs with
  | nil => intro _ hi _; exact hi
  | cons g gs ih =>
      intro init hi hall
      exact ih (max init (gateMaxAbsWeight g))
        (Nat.max_le.mpr ⟨hi, hall g List.mem_cons_self⟩)
        (fun g' hg' => hall g' (List.mem_cons_of_mem g hg'))

private theorem tc0EvalGates_ltf_layer_gen (x : Word) (pre newGates : List TC0GateOp)
    (hspec : ∀ g ∈ newGates, ∃ srcs ws th, g = .ltf srcs ws th ∧
      srcs.length = ws.length ∧ ∀ s ∈ srcs, s < (tc0EvalGates x pre []).length) :
    tc0EvalGates x (pre ++ newGates) [] =
      tc0EvalGates x pre [] ++ newGates.map (fun g => g.eval x (tc0EvalGates x pre [])) := by
  let pv := tc0EvalGates x pre []
  suffices h : ∀ (gs : List TC0GateOp),
      (∀ g ∈ gs, ∃ srcs ws th, g = .ltf srcs ws th ∧ srcs.length = ws.length ∧ ∀ s ∈ srcs, s < pv.length) →
      gs.foldl (fun acc g => acc ++ [g.eval x acc]) pv = pv ++ gs.map (fun g => g.eval x pv) by
    dsimp only [tc0EvalGates] at h ⊢
    rw [List.foldl_append]
    exact h newGates hspec
  intro gs; induction gs using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton gs g ih =>
      intro hgs
      have ih' := ih (fun u hu => hgs u (List.mem_append_left _ hu))
      obtain ⟨srcs, ws, th, rfl, _, hsrcs⟩ := hgs g (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      rw [List.foldl_append, ih', List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc]
      congr 1; congr 1
      dsimp only [TC0GateOp.eval]
      rw [ltfWireSum_append_of_lt pv _ srcs ws hsrcs]

private theorem tc0EvalGates_length_eq (x : Word) (gs : List TC0GateOp) :
    ∀ prev : List Bool, (tc0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs with
  | nil => intro prev; simp [tc0EvalGates]
  | cons g gs ih =>
      intro prev
      dsimp only [tc0EvalGates] at ih ⊢
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Converts a list-membership depth bound `∀ d ∈ tc0Depths gs, d ≤ D` into `.getD s 0 ≤ D`. -/
theorem tc0Depths_getD_le_of_mem_le (gs : List TC0GateOp) (D : Nat)
    (h : ∀ d ∈ tc0Depths gs, d ≤ D) (s : Nat) : (tc0Depths gs).getD s 0 ≤ D := by
  rw [List.getD_eq_getElem?_getD]
  let ds := tc0Depths gs
  cases hget : ds[s]? with
  | none => exact Nat.zero_le D
  | some d => exact h d (List.mem_of_getElem? hget)

/-- Converts a `tc0Depths` membership bound to `TC0MultiCircuit.depth ≤ D`. -/
theorem depth_le_of_mem_le (gs : List TC0GateOp) (D : Nat)
    (h : ∀ d ∈ tc0Depths gs, d ≤ D) : (tc0Depths gs).foldl max 0 ≤ D :=
  foldl_max_le_of_mem (tc0Depths gs) id 0 D (Nat.zero_le D) h

/-- Primary input gate layer `0 .. n - 1` of depth `0` and max weight `0`. -/
def inputTC0Layer (n : Nat) : List TC0GateOp :=
  (List.range n).map TC0GateOp.input

/-- Specification of `inputTC0Layer n`: length, validity, depth `0`, max weight `0`, and evaluation. -/
theorem inputTC0Layer_spec (n : Nat) :
    (inputTC0Layer n).length = n ∧
    (∀ i : Fin (inputTC0Layer n).length,
      let gs := inputTC0Layer n
      gs[i.val].valid n i.val = true) ∧
    (∀ d ∈ tc0Depths (inputTC0Layer n), d ≤ 0) ∧
    (tc0Depths (inputTC0Layer n)).length = n ∧
    (TC0MultiCircuit.mk n (inputTC0Layer n) []).maxAbsWeight = 0 ∧
    ∀ x : Word, tc0EvalGates x (inputTC0Layer n) [] = (List.range n).map (lookup x) := by
  have hlen : (inputTC0Layer n).length = n := by simp [inputTC0Layer]
  have hval : ∀ i : Fin (inputTC0Layer n).length,
      let gs := inputTC0Layer n
      gs[i.val].valid n i.val = true := by
    intro i
    rcases i with ⟨i, hi⟩
    have hin : i < n := by rw [hlen] at hi; exact hi
    simp [inputTC0Layer, TC0GateOp.valid, hin]
  have hdep_eq : tc0Depths (inputTC0Layer n) = List.replicate n 0 := by
    clear hlen hval
    dsimp only [inputTC0Layer]
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        dsimp only [tc0Depths] at ih ⊢
        rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
        change List.replicate k 0 ++ [0] = List.replicate (k + 1) 0
        exact (List.replicate_succ').symm
  have hdep_mem : ∀ d ∈ tc0Depths (inputTC0Layer n), d ≤ 0 := by
    rw [hdep_eq]; intro d hd
    have h := List.eq_of_mem_replicate hd
    omega
  have hdep_len : (tc0Depths (inputTC0Layer n)).length = n := by rw [hdep_eq, List.length_replicate]
  have hwt : (TC0MultiCircuit.mk n (inputTC0Layer n) []).maxAbsWeight = 0 := by
    rw [multiMaxAbsWeight_eq]
    exact Nat.eq_zero_of_le_zero <| foldl_max_le_of_all (inputTC0Layer n) 0 0 (Nat.le_refl 0) fun g hg => by
      dsimp only [inputTC0Layer] at hg
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
      rfl
  have hev : ∀ x : Word, tc0EvalGates x (inputTC0Layer n) [] = (List.range n).map (lookup x) := by
    intro x
    clear hlen hval hdep_eq hdep_mem hdep_len hwt
    dsimp only [inputTC0Layer]
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        dsimp only [tc0EvalGates] at ih ⊢
        rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil]
        rfl
  exact ⟨hlen, hval, hdep_mem, hdep_len, hwt, hev⟩

/-- Appends a parallel layer of `.ltf` gates onto `pre` and returns the extended gate list and new wire indices. -/
def appendLTFLayer (pre newGates : List TC0GateOp) : List TC0GateOp × List Nat :=
  (pre ++ newGates, (List.range newGates.length).map (pre.length + ·))

private theorem tc0Depths_append_eq (gs₁ gs₂ : List TC0GateOp) :
    tc0Depths (gs₁ ++ gs₂) = gs₂.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths gs₁) :=
  List.foldl_append

/-- Specification of `appendLTFLayer` preserving old wires and evaluating each new `.ltf` gate on `pre`. -/
private theorem tc0Depths_length_eq (pre : List TC0GateOp) : (tc0Depths pre).length = pre.length := by
  dsimp only [tc0Depths]
  suffices h : ∀ (gs : List TC0GateOp) (init : List Nat),
      (gs.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init).length = init.length + gs.length from by
    simpa using h pre []
  intro gs; induction gs with
  | nil => intro _; simp
  | cons g gs ih =>
      intro init; rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- Structural validity, depth, max weight, and evaluation invariants for `appendLTFLayer`. -/
theorem appendLTFLayer_spec (totalVars D_in D_layer W_pre W_new : Nat)
    (pre newGates : List TC0GateOp)
    (hpre_val : ∀ i : Fin pre.length, (pre[i.val]).valid totalVars i.val = true)
    (hpre_maxD : ∀ d ∈ tc0Depths pre, d ≤ D_layer)
    (hpre_wt : (TC0MultiCircuit.mk totalVars pre []).maxAbsWeight ≤ W_pre)
    (hnew : ∀ g ∈ newGates, ∃ srcs ws th, g = .ltf srcs ws th ∧
      srcs.length = ws.length ∧ (∀ s ∈ srcs, s < pre.length) ∧
      (∀ s ∈ srcs, (tc0Depths pre).getD s 0 ≤ D_in) ∧ (∀ w ∈ ws, w.natAbs ≤ W_new)) :
    let res := appendLTFLayer pre newGates
    res.1.length = pre.length + newGates.length ∧
    res.2.length = newGates.length ∧
    (∀ i : Fin res.1.length, (res.1[i.val]).valid totalVars i.val = true) ∧
    (∀ d ∈ tc0Depths res.1, d ≤ max D_layer (D_in + 1)) ∧
    (∀ w < pre.length, (tc0Depths res.1).getD w 0 = (tc0Depths pre).getD w 0) ∧
    (∀ o ∈ res.2, o < res.1.length ∧ (tc0Depths res.1).getD o 0 ≤ D_in + 1) ∧
    (TC0MultiCircuit.mk totalVars res.1 res.2).maxAbsWeight ≤ max W_pre W_new ∧
    ∀ x : Word,
      let preVals := tc0EvalGates x pre []
      let newVals := tc0EvalGates x res.1 []
      (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
      ∀ j (hj : j < newGates.length), lookup newVals (res.2.getD j 0) = (newGates[j]).eval x preVals := by
  intro res
  have hlen1 : res.1.length = pre.length + newGates.length := List.length_append
  have hlen2 : res.2.length = newGates.length := by simp [res, appendLTFLayer]
  have hval : ∀ i : Fin res.1.length, (res.1[i.val]).valid totalVars i.val = true := by
    intro ⟨i, hi⟩; by_cases hlt : i < pre.length
    · rw [show res.1[i] = pre[i] from List.getElem_append_left hlt]; exact hpre_val ⟨i, hlt⟩
    · have hge : pre.length ≤ i := by omega
      have hidx : i - pre.length < newGates.length := by rw [hlen1] at hi; omega
      rw [show res.1[i] = newGates[i - pre.length] from List.getElem_append_right hge]
      obtain ⟨srcs, ws, th, heq, hlen_sw, hsrcs, _, _⟩ := hnew _ (List.getElem_mem hidx)
      rw [heq]; dsimp only [TC0GateOp.valid]; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨hlen_sw, fun s hs => Nat.lt_of_lt_of_le (hsrcs s hs) hge⟩
  have hpre_dlen : (tc0Depths pre).length = pre.length := tc0Depths_length_eq pre
  have hd_step : ∀ gs : List TC0GateOp,
      (∀ g ∈ gs, ∃ srcs ws th, g = .ltf srcs ws th ∧ srcs.length = ws.length ∧
        (∀ s ∈ srcs, s < (tc0Depths pre).length) ∧ (∀ s ∈ srcs, (tc0Depths pre).getD s 0 ≤ D_in) ∧
        (∀ w ∈ ws, w.natAbs ≤ W_new)) →
      let ds := gs.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths pre)
      ds.length = (tc0Depths pre).length + gs.length ∧
      (∀ w < (tc0Depths pre).length, ds.getD w 0 = (tc0Depths pre).getD w 0) ∧
      (∀ k, k < gs.length → ds.getD ((tc0Depths pre).length + k) 0 ≤ D_in + 1) ∧
      (∀ d ∈ ds, d ≤ max D_layer (D_in + 1)) := by
    intro gs; induction gs using List.reverseRecOn with
    | nil => intro _; exact ⟨rfl, fun _ _ => rfl, fun k hk => (by cases hk),
        fun d hd => Nat.le_trans (hpre_maxD d hd) (Nat.le_max_left _ _)⟩
    | append_singleton gs g ih =>
        intro hgs; obtain ⟨ih_len, ih_pre, ih_k, ih_mem⟩ := ih fun u hu => hgs u (List.mem_append_left _ hu)
        obtain ⟨srcs, ws, th, rfl, _, hsrcs_lt, hsrcs_d, _⟩ :=
          hgs g (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        set ds := gs.foldl (fun ds u => ds ++ [tc0GateDepth ds u]) (tc0Depths pre)
        have hfold_src : srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 ≤ D_in :=
          foldl_max_le_of_mem _ _ 0 _ (Nat.zero_le D_in) fun s hs => by
            rw [ih_pre s (hsrcs_lt s hs)]; exact hsrcs_d s hs
        have hnew_d : tc0GateDepth ds (.ltf srcs ws th) ≤ D_in + 1 := by dsimp only [tc0GateDepth]; omega
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨by rw [List.length_append, List.length_singleton, ih_len, List.length_append,
            List.length_singleton]; omega, fun w hw => ?_, fun k hk => ?_, fun d hd => ?_⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ih_len]; omega),
            ← List.getD_eq_getElem?_getD]; exact ih_pre w hw
        · rw [List.length_append, List.length_singleton] at hk; by_cases hlt : k < gs.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ih_len]; omega),
              ← List.getD_eq_getElem?_getD]; exact ih_k k hlt
          · have hkeq : k = gs.length := by omega
            subst hkeq; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq ih_len), ih_len,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]; exact hnew_d
        · rcases List.mem_append.mp hd with hd_ds | hd_last
          · exact ih_mem d hd_ds
          · rw [List.mem_singleton.mp hd_last]; exact Nat.le_trans hnew_d (Nat.le_max_right _ _)
  have hd_spec := hd_step newGates fun g hg => by
    obtain ⟨srcs, ws, th, heq, hlen_sw, h1, h2, h3⟩ := hnew g hg
    exact ⟨srcs, ws, th, heq, hlen_sw, fun s hs => by rw [hpre_dlen]; exact h1 s hs, h2, h3⟩
  have hres_ds : tc0Depths res.1 = newGates.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths pre) :=
    tc0Depths_append_eq pre newGates
  have hwt_res : (TC0MultiCircuit.mk totalVars res.1 res.2).maxAbsWeight ≤ max W_pre W_new := by
    rw [multiMaxAbsWeight_eq, show res.1 = pre ++ newGates from rfl, List.foldl_append]
    have hpre_wt' : pre.foldl (fun acc g => max acc (gateMaxAbsWeight g)) 0 ≤ max W_pre W_new := by
      rw [← multiMaxAbsWeight_eq totalVars pre []]; exact Nat.le_trans hpre_wt (Nat.le_max_left _ _)
    refine foldl_max_le_of_all _ _ _ hpre_wt' fun g hg => ?_
    obtain ⟨srcs, ws, th, rfl, _, _, _, hws⟩ := hnew g hg; dsimp only [gateMaxAbsWeight]
    have hws_fold : ∀ (l : List Int) (init : Nat),
        init ≤ W_new → (∀ w ∈ l, w.natAbs ≤ W_new) → l.foldl (fun m w => max m w.natAbs) init ≤ W_new := by
      intro l; induction l with | nil => intro _ hi _; exact hi | cons w l ihl =>
        intro init hi hwl; exact ihl _ (Nat.max_le.mpr ⟨hi, hwl w List.mem_cons_self⟩)
          (fun u hu => hwl u (List.mem_cons_of_mem w hu))
    exact Nat.le_trans (hws_fold ws 0 (Nat.zero_le W_new) hws) (Nat.le_max_right _ _)
  refine ⟨hlen1, hlen2, hval, ?_, ?_, ?_, hwt_res, fun x => ?_⟩
  · rw [hres_ds]; exact hd_spec.2.2.2
  · intro w hw; rw [hres_ds]; exact hd_spec.2.1 w (by omega)
  · intro o ho; simp only [res, appendLTFLayer, List.mem_map, List.mem_range] at ho
    obtain ⟨k, hk, rfl⟩ := ho; exact ⟨by omega, by rw [hres_ds, ← hpre_dlen]; exact hd_spec.2.2.1 k hk⟩
  · have hpre_len_ev : (tc0EvalGates x pre []).length = pre.length := by
      rw [tc0EvalGates_length_eq, List.length_nil, Nat.zero_add]
    have hlayer := tc0EvalGates_ltf_layer_gen x pre newGates fun g hg => by
      obtain ⟨srcs, ws, th, heq, hlen_sw, hsrcs, _, _⟩ := hnew g hg
      exact ⟨srcs, ws, th, heq, hlen_sw, fun s hs => by rw [hpre_len_ev]; exact hsrcs s hs⟩
    refine ⟨fun w hw => ?_, fun j hj => ?_⟩
    · dsimp only [lookup]; rw [show res.1 = pre ++ newGates from rfl, hlayer, List.getElem?_append_left (by omega)]
    · have hget : res.2.getD j 0 = pre.length + j := by simp [res, appendLTFLayer, List.getD, hj]
      rw [hget, show res.1 = pre ++ newGates from rfl, hlayer]; dsimp only [lookup]
      rw [List.getElem?_append_right (by omega), hpre_len_ev, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

/-- Appends bitwise `.neg` gates onto `pre` for each wire in `wires`, preserving depths and max weights. -/
def appendNegLayer (pre : List TC0GateOp) (wires : List Nat) : List TC0GateOp × List Nat :=
  (pre ++ wires.map TC0GateOp.neg, (List.range wires.length).map (pre.length + ·))

/-- Specification of `appendNegLayer`. -/
theorem appendNegLayer_spec (totalVars D_in D_layer W_pre : Nat)
    (pre : List TC0GateOp) (wires : List Nat)
    (hpre_val : ∀ i : Fin pre.length, (pre[i.val]).valid totalVars i.val = true)
    (hpre_maxD : ∀ d ∈ tc0Depths pre, d ≤ D_layer)
    (hpre_wt : (TC0MultiCircuit.mk totalVars pre []).maxAbsWeight ≤ W_pre)
    (hwires : ∀ w ∈ wires, w < pre.length ∧ (tc0Depths pre).getD w 0 ≤ D_in) :
    let res := appendNegLayer pre wires
    res.1.length = pre.length + wires.length ∧
    res.2.length = wires.length ∧
    (∀ i : Fin res.1.length, (res.1[i.val]).valid totalVars i.val = true) ∧
    (∀ d ∈ tc0Depths res.1, d ≤ max D_layer D_in) ∧
    (∀ w < pre.length, (tc0Depths res.1).getD w 0 = (tc0Depths pre).getD w 0) ∧
    (∀ o ∈ res.2, o < res.1.length ∧ (tc0Depths res.1).getD o 0 ≤ D_in) ∧
    (TC0MultiCircuit.mk totalVars res.1 res.2).maxAbsWeight ≤ W_pre ∧
    ∀ x : Word,
      let preVals := tc0EvalGates x pre []
      let newVals := tc0EvalGates x res.1 []
      (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
      ∀ j (hj : j < wires.length), lookup newVals (res.2.getD j 0) = !(lookup preVals (wires[j])) := by
  intro res
  have hlen1 : res.1.length = pre.length + wires.length := by simp [res, appendNegLayer]
  have hlen2 : res.2.length = wires.length := by simp [res, appendNegLayer]
  have hval : ∀ i : Fin res.1.length, (res.1[i.val]).valid totalVars i.val = true := by
    intro ⟨i, hi⟩; by_cases hlt : i < pre.length
    · rw [show res.1[i] = pre[i] from List.getElem_append_left hlt]; exact hpre_val ⟨i, hlt⟩
    · have hge : pre.length ≤ i := by omega
      have hidx : i - pre.length < wires.length := by rw [hlen1] at hi; omega
      let negs := wires.map TC0GateOp.neg; have hidx_map : i - pre.length < negs.length := by simp [negs]; exact hidx
      rw [show res.1[i]'hi = negs[i - pre.length]'hidx_map from List.getElem_append_right hge]
      simp only [negs, List.getElem_map, TC0GateOp.valid, decide_eq_true_eq]
      exact Nat.lt_of_lt_of_le (hwires _ (List.getElem_mem hidx)).1 hge
  have hpre_dlen : (tc0Depths pre).length = pre.length := tc0Depths_length_eq pre
  have hd_step : ∀ ws : List Nat, (∀ w ∈ ws, w < (tc0Depths pre).length ∧ (tc0Depths pre).getD w 0 ≤ D_in) →
      let ds := (ws.map TC0GateOp.neg).foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths pre)
      ds.length = (tc0Depths pre).length + ws.length ∧
      (∀ w < (tc0Depths pre).length, ds.getD w 0 = (tc0Depths pre).getD w 0) ∧
      (∀ k, k < ws.length → ds.getD ((tc0Depths pre).length + k) 0 ≤ D_in) ∧
      (∀ d ∈ ds, d ≤ max D_layer D_in) := by
    intro ws; induction ws using List.reverseRecOn with
    | nil => intro _; exact ⟨rfl, fun _ _ => rfl, fun k hk => (by cases hk),
        fun d hd => Nat.le_trans (hpre_maxD d hd) (Nat.le_max_left _ _)⟩
    | append_singleton ws w ih =>
        intro hws; obtain ⟨ih_len, ih_pre, ih_k, ih_mem⟩ := ih fun u hu => hws u (List.mem_append_left _ hu)
        have hw_spec := hws w (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        set ds := (ws.map TC0GateOp.neg).foldl (fun ds u => ds ++ [tc0GateDepth ds u]) (tc0Depths pre)
        have hnew_d : tc0GateDepth ds (.neg w) ≤ D_in := by
          dsimp only [tc0GateDepth]; rw [ih_pre w hw_spec.1]; exact hw_spec.2
        rw [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨by rw [List.length_append, List.length_singleton, ih_len, List.length_append,
            List.length_singleton]; omega, fun u hu => ?_, fun k hk => ?_, fun d hd => ?_⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ih_len]; omega),
            ← List.getD_eq_getElem?_getD]; exact ih_pre u hu
        · rw [List.length_append, List.length_singleton] at hk; by_cases hlt : k < ws.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ih_len]; omega),
              ← List.getD_eq_getElem?_getD]; exact ih_k k hlt
          · have hkeq : k = ws.length := by omega
            subst hkeq; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq ih_len), ih_len,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]; exact hnew_d
        · rcases List.mem_append.mp hd with hd_ds | hd_last
          · exact ih_mem d hd_ds
          · rw [List.mem_singleton.mp hd_last]; exact Nat.le_trans hnew_d (Nat.le_max_right _ _)
  have hd_spec := hd_step wires fun w hw => ⟨by rw [hpre_dlen]; exact (hwires w hw).1, (hwires w hw).2⟩
  have hres_ds : tc0Depths res.1 =
      (wires.map TC0GateOp.neg).foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths pre) :=
    tc0Depths_append_eq pre (wires.map TC0GateOp.neg)
  have hwt_res : (TC0MultiCircuit.mk totalVars res.1 res.2).maxAbsWeight ≤ W_pre := by
    rw [multiMaxAbsWeight_eq, show res.1 = pre ++ wires.map TC0GateOp.neg from rfl, List.foldl_append]
    have hpre_wt' : pre.foldl (fun acc g => max acc (gateMaxAbsWeight g)) 0 ≤ W_pre := by
      rw [← multiMaxAbsWeight_eq totalVars pre []]; exact hpre_wt
    refine foldl_max_le_of_all _ _ _ hpre_wt' fun g hg => ?_
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg; exact Nat.zero_le W_pre
  refine ⟨hlen1, hlen2, hval, ?_, ?_, ?_, hwt_res, fun x => ?_⟩
  · rw [hres_ds]; exact hd_spec.2.2.2
  · intro w hw; rw [hres_ds]; exact hd_spec.2.1 w (by omega)
  · intro o ho; simp only [res, appendNegLayer, List.mem_map, List.mem_range] at ho
    obtain ⟨k, hk, rfl⟩ := ho; exact ⟨by omega, by rw [hres_ds, ← hpre_dlen]; exact hd_spec.2.2.1 k hk⟩
  · have hstep : ∀ gs₁ g, tc0EvalGates x (gs₁ ++ [g]) [] =
        tc0EvalGates x gs₁ [] ++ [g.eval x (tc0EvalGates x gs₁ [])] := fun gs₁ g => by
      simp [tc0EvalGates, List.foldl_append]
    have hev : ∀ ws : List Nat, (∀ w ∈ ws, w < (tc0EvalGates x pre []).length) →
        tc0EvalGates x (pre ++ ws.map TC0GateOp.neg) [] =
          tc0EvalGates x pre [] ++ ws.map (fun w => !(lookup (tc0EvalGates x pre []) w)) := by
      intro ws; induction ws using List.reverseRecOn with
      | nil => intro _; simp
      | append_singleton ws w ih =>
          intro hws; have ih' := ih fun u hu => hws u (List.mem_append_left _ hu)
          have hw_lt := hws w (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          rw [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, hstep, ih',
            List.map_append, List.map_cons, List.map_nil, List.append_assoc]
          congr 1; congr 1; simp only [TC0GateOp.eval, lookup]; rw [List.getElem?_append_left hw_lt]
    have hpre_len_ev : (tc0EvalGates x pre []).length = pre.length := by
      rw [tc0EvalGates_length_eq, List.length_nil, Nat.zero_add]
    have hev' := hev wires fun w hw => by rw [hpre_len_ev]; exact (hwires w hw).1
    refine ⟨fun w hw => ?_, fun j hj => ?_⟩
    · dsimp only [lookup]; rw [show res.1 = pre ++ wires.map TC0GateOp.neg from rfl, hev',
        List.getElem?_append_left (by omega)]
    · have hget : res.2.getD j 0 = pre.length + j := by simp [res, appendNegLayer, List.getD, hj]
      rw [hget, show res.1 = pre ++ wires.map TC0GateOp.neg from rfl, hev']; dsimp only [lookup]
      rw [List.getElem?_append_right (by omega), hpre_len_ev, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

/-- Constant-`false` `TC0MultiCircuit` of `totalVars` inputs and `outLen` outputs (`depth = 0`). -/
def constFalseMulti (totalVars outLen : Nat) : TC0MultiCircuit :=
  { varCount := totalVars
    gates := List.replicate outLen (.const false)
    outputs := List.range outLen }

/-- Specification of `constFalseMulti`: well-formed, depth `0`, weight `0`, evaluates to
`List.replicate outLen false`. -/
theorem constFalseMulti_spec (totalVars outLen : Nat) :
    (constFalseMulti totalVars outLen).WellFormed ∧
    (constFalseMulti totalVars outLen).varCount = totalVars ∧
    (constFalseMulti totalVars outLen).outputs.length = outLen ∧
    (constFalseMulti totalVars outLen).depth = 0 ∧
    (constFalseMulti totalVars outLen).gates.length = outLen ∧
    (constFalseMulti totalVars outLen).maxAbsWeight = 0 ∧
    ∀ x : Word, (constFalseMulti totalVars outLen).eval x = List.replicate outLen false := by
  have hlen : (constFalseMulti totalVars outLen).gates.length = outLen := by simp [constFalseMulti]
  have hwf : (constFalseMulti totalVars outLen).WellFormed := by
    refine ⟨fun o ho => ?_, fun ⟨i, hi⟩ => ?_⟩
    · simp only [constFalseMulti, List.mem_range] at ho; rw [hlen]; exact ho
    · let rep := List.replicate outLen (TC0GateOp.const false)
      have hi' : i < rep.length := by simpa [rep, constFalseMulti] using hi
      have hgate : rep[i]'hi' = TC0GateOp.const false := List.eq_of_mem_replicate (List.getElem_mem hi')
      change TC0GateOp.valid totalVars i (rep[i]'hi') = true
      rw [hgate]
      rfl
  have hdep_eq : tc0Depths (constFalseMulti totalVars outLen).gates = List.replicate outLen 0 := by
    dsimp only [constFalseMulti]
    clear hlen hwf
    induction outLen with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_succ']
        dsimp only [tc0Depths] at ih ⊢
        rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
        change List.replicate k 0 ++ [0] = List.replicate (k + 1) 0
        exact (List.replicate_succ').symm
  have hdep : (constFalseMulti totalVars outLen).depth = 0 := by
    dsimp only [TC0MultiCircuit.depth]
    rw [hdep_eq]
    clear * -
    induction outLen with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.foldl_cons, Nat.max_self, ih]
  have hwt : (constFalseMulti totalVars outLen).maxAbsWeight = 0 := by
    rw [multiMaxAbsWeight_eq]
    refine Nat.eq_zero_of_le_zero <|
      foldl_max_le_of_all (constFalseMulti totalVars outLen).gates 0 0 (Nat.le_refl 0) fun g hg => ?_
    dsimp only [constFalseMulti] at hg
    rw [List.eq_of_mem_replicate hg]; rfl
  have hev : ∀ x : Word, (constFalseMulti totalVars outLen).eval x = List.replicate outLen false := by
    intro x; dsimp only [TC0MultiCircuit.eval, constFalseMulti]
    have hvals : tc0EvalGates x (List.replicate outLen (.const false)) [] = List.replicate outLen false := by
      clear * -
      induction outLen with
      | zero => rfl
      | succ k ih =>
          rw [List.replicate_succ', tc0EvalGates, List.foldl_append]
          change (tc0EvalGates x (List.replicate k (.const false)) []) ++ [false] = _
          rw [ih]
          exact (List.replicate_succ').symm
    rw [hvals]
    clear * -
    induction outLen with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.replicate_succ']
        congr 1
        · have hsub : List.map (lookup (List.replicate k false ++ [false])) (List.range k) =
              List.map (lookup (List.replicate k false)) (List.range k) := by
            apply List.map_congr_left
            intro j hj
            rw [List.mem_range] at hj
            dsimp only [lookup]
            rw [List.getElem?_append_left (by simp; exact hj)]
          rw [hsub, ih]
        · simp [lookup]
  exact ⟨hwf, rfl, by simp [constFalseMulti], hdep, hlen, hwt, hev⟩

/-- Depth-2 unit-weight gate list whose disjunction tests `bitsToNat T ≥ C` for constant `C < 2^w`. -/
def cmpGeConstGates (w C : Nat) (tws : Nat → Nat) : List TC0GateOp :=
  let srcs := (List.range w).map tws
  let eqWs := (List.range w).map fun i => if C.testBit i then (1 : Int) else -1
  let eqTh : Int := ((List.range w).filter fun i => C.testBit i).length
  let gEq := TC0GateOp.ltf srcs eqWs eqTh
  let gtGates :=
    ((List.range w).filter fun j => !C.testBit j).map fun j =>
      let hi := List.range (w - (j + 1))
      let sList := tws j :: hi.map fun k => tws (j + 1 + k)
      let wList := (1 : Int) :: hi.map fun k => if C.testBit (j + 1 + k) then (1 : Int) else -1
      let th : Int := 1 + (hi.filter fun k => C.testBit (j + 1 + k)).length
      TC0GateOp.ltf sList wList th
  gEq :: gtGates

private theorem nat_ge_iff_eq_or_gt_bit :
    ∀ (w A C : Nat), A < 2 ^ w → C < 2 ^ w →
      (C ≤ A ↔ (∀ i < w, A.testBit i = C.testBit i) ∨
        ∃ j < w, C.testBit j = false ∧ A.testBit j = true ∧
          ∀ i, j < i → i < w → A.testBit i = C.testBit i)
  | 0, A, C, hA, hC => by
      have hA0 : A = 0 := by simp at hA; exact hA
      have hC0 : C = 0 := by simp at hC; exact hC
      subst hA0; subst hC0; exact ⟨fun _ => Or.inl (fun _ hi => (by cases hi)), fun _ => Nat.le_refl 0⟩
  | w + 1, A, C, hA, hC => by
      have hA_lt : A / 2 < 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm] at hA; omega
      have hC_lt : C / 2 < 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm] at hC; omega
      have ih := nat_ge_iff_eq_or_gt_bit w (A / 2) (C / 2) hA_lt hC_lt
      have htb : ∀ X i, (X / 2).testBit i = X.testBit (i + 1) := fun X i => (Nat.testBit_succ X i).symm
      constructor
      · intro hle
        by_cases hdiv : A / 2 = C / 2
        · by_cases hmeq : A % 2 = C % 2
          · left; intro i _
            cases i with | zero => simp [Nat.testBit_zero, hmeq] | succ i => rw [← htb A i, ← htb C i, hdiv]
          · right; refine ⟨0, by omega, by simp [Nat.testBit_zero]; omega,
              by simp [Nat.testBit_zero]; omega, fun i _ _ => ?_⟩
            cases i with | zero => omega | succ k => rw [← htb A k, ← htb C k, hdiv]
        · rcases ih.mp (Nat.le_of_lt (by omega)) with heq | ⟨j, hj, hcj, haj, hall⟩
          · exfalso; apply hdiv; apply Nat.eq_of_testBit_eq; intro i
            by_cases hi : i < w
            · exact heq i hi
            · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hA_lt
                    (Nat.pow_le_pow_right (by omega) (by omega : w ≤ i))),
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hC_lt
                    (Nat.pow_le_pow_right (by omega) (by omega : w ≤ i)))]
          · right; refine ⟨j + 1, by omega, by rwa [← htb C j], by rwa [← htb A j], fun i _ _ => ?_⟩
            cases i with | zero => omega | succ k => rw [← htb A k, ← htb C k]; exact hall k (by omega) (by omega)
      · intro hor; rcases hor with heq | ⟨j, hj, hcj, haj, hall⟩
        · have hAB : A = C := by
            apply Nat.eq_of_testBit_eq; intro i
            by_cases hi : i < w + 1
            · exact heq i hi
            · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hA
                    (Nat.pow_le_pow_right (by omega) (by omega : w + 1 ≤ i))),
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hC
                    (Nat.pow_le_pow_right (by omega) (by omega : w + 1 ≤ i)))]
          omega
        · cases j with
          | zero =>
              have hdiv : A / 2 = C / 2 := by
                apply Nat.eq_of_testBit_eq; intro i; by_cases hi : i < w
                · rw [htb A i, htb C i]; exact hall (i + 1) (by omega) (by omega)
                · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hA_lt
                        (Nat.pow_le_pow_right (by omega) (by omega : w ≤ i))),
                      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hC_lt
                        (Nat.pow_le_pow_right (by omega) (by omega : w ≤ i)))]
              have ha0 : A % 2 = 1 := by simp [Nat.testBit_zero] at haj; exact haj
              have hc0 : C % 2 = 0 := by simp [Nat.testBit_zero] at hcj; exact hcj
              omega
          | succ j =>
              have hdiv_ge : C / 2 ≤ A / 2 := ih.mpr (Or.inr ⟨j, by omega, by rwa [htb C j], by rwa [htb A j],
                fun i _ _ => by rw [htb A i, htb C i]; exact hall (i + 1) (by omega) (by omega)⟩)
              have hdiv_ne : A / 2 ≠ C / 2 := by
                intro heq'; have := congrArg (fun z => z.testBit j) heq'
                rw [htb A j, htb C j, haj, hcj] at this
                cases this
              omega

private theorem intSum_bool_match_eq (vals : Word) (ws : Nat → Nat) (P : Nat → Bool) :
    ∀ (l : List Nat),
      (intSum l (fun k => if lookup vals (ws k) then (if P k then (1 : Int) else -1) else 0) ≥
        ((l.filter P).length : Int)) ↔
      (∀ k ∈ l, lookup vals (ws k) = P k)
  | [] => by simp [intSum]
  | k :: ks => by
      have ih := intSum_bool_match_eq vals ws P ks
      have hterm_le : (if lookup vals (ws k) then (if P k then (1 : Int) else -1) else 0) ≤
          (if P k then (1 : Int) else 0) := by
        cases lookup vals (ws k) <;> cases P k <;> decide
      have hrest_le : ∀ (ls : List Nat),
          intSum ls (fun m => if lookup vals (ws m) then (if P m then (1 : Int) else -1) else 0) ≤
            ((ls.filter P).length : Int) := by
        intro ls; induction ls with
        | nil => simp [intSum]
        | cons m ms ihms =>
            rw [intSum_cons, List.filter_cons]
            have hm : (if lookup vals (ws m) then (if P m then (1 : Int) else -1) else 0) ≤
                (if P m then (1 : Int) else 0) := by
              cases lookup vals (ws m) <;> cases P m <;> decide
            cases hpm : P m <;> simp only [hpm, Bool.false_eq_true, ↓reduceIte, List.length_cons,
              Nat.cast_succ] at hm ihms ⊢ <;> omega
      rw [intSum_cons, List.filter_cons]
      have hks := hrest_le ks
      constructor
      · intro hsum
        have hlt_split : (if lookup vals (ws k) then (if P k then (1 : Int) else -1) else 0) =
            (if P k then (1 : Int) else 0) ∧
            intSum ks (fun m => if lookup vals (ws m) then (if P m then (1 : Int) else -1) else 0) ≥
              ((ks.filter P).length : Int) := by
          cases hpm : P k <;> simp only [hpm, Bool.false_eq_true, ↓reduceIte, List.length_cons,
            Nat.cast_succ] at hterm_le hsum ⊢ <;> omega
        have hk_eq : lookup vals (ws k) = P k := by
          cases hvk : lookup vals (ws k) <;> cases hpk : P k <;> simp [hvk, hpk] at hlt_split <;> rfl
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hk_eq
        · exact ih.mp hlt_split.2 m hm'
      · intro hall
        have hk_eq : lookup vals (ws k) = P k := hall k List.mem_cons_self
        have hks_ge := ih.mpr (fun m hm => hall m (List.mem_cons_of_mem k hm))
        cases hpk : P k <;> simp only [hk_eq, hpk, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          Nat.cast_succ] at hks_ge ⊢ <;> omega

private theorem ltfWireSum_map_const_match (vals : Word) (ws : Nat → Nat) (P : Nat → Bool) :
    ∀ (l : List Nat),
      ltfWireSum vals (l.map ws) (l.map fun k => if P k then (1 : Int) else -1) =
        intSum l (fun k => if lookup vals (ws k) then (if P k then (1 : Int) else -1) else 0)
  | [] => by simp [ltfWireSum, intSum]
  | k :: ks => by
      dsimp only [ltfWireSum]
      rw [List.map_cons, List.map_cons, List.zip_cons_cons, intSum_cons, intSum_cons]
      have ih := ltfWireSum_map_const_match vals ws P ks
      dsimp only [ltfWireSum] at ih
      rw [ih]

/-- Correctness of `cmpGeConstGates`: disjunction of its `.ltf` gates equals `decide (C ≤ T)`. -/
theorem cmpGeConstGates_eval (w C : Nat) (hC : C < 2 ^ w) (tws : Nat → Nat) (vals : Word)
    (T : Nat) (hT : T < 2 ^ w) (hbits : ∀ i < w, lookup vals (tws i) = T.testBit i) :
    ((cmpGeConstGates w C tws).any (fun g => g.eval [] vals)) = decide (C ≤ T) := by
  dsimp only [cmpGeConstGates]; rw [List.any_cons]
  have heq_iff : (TC0GateOp.ltf ((List.range w).map tws)
      ((List.range w).map fun i => if C.testBit i then (1 : Int) else -1)
      ((List.range w).filter fun i => C.testBit i).length).eval [] vals = true ↔
      (∀ i < w, T.testBit i = C.testBit i) := by
    dsimp only [TC0GateOp.eval]; rw [decide_eq_true_eq, ltfWireSum_map_const_match]
    change (intSum (List.range w) (fun k =>
      if lookup vals (tws k) then (if C.testBit k then (1 : Int) else -1) else 0) ≥
      (((List.range w).filter fun i => C.testBit i).length : Int)) ↔ _
    rw [intSum_bool_match_eq]; constructor
    · intro h i hi; rw [← hbits i hi]; exact h i (List.mem_range.mpr hi)
    · intro h i hi; rw [List.mem_range] at hi; rw [hbits i hi]; exact h i hi
  have hgt_iff : (((List.range w).filter fun j => !C.testBit j).map fun j =>
      let hi := List.range (w - (j + 1))
      TC0GateOp.ltf (tws j :: hi.map fun k => tws (j + 1 + k))
        ((1 : Int) :: hi.map fun k => if C.testBit (j + 1 + k) then (1 : Int) else -1)
        (1 + (hi.filter fun k => C.testBit (j + 1 + k)).length)).any (fun g => g.eval [] vals) = true ↔
      (∃ j < w, C.testBit j = false ∧ T.testBit j = true ∧
        ∀ i, j < i → i < w → T.testBit i = C.testBit i) := by
    rw [List.any_map]; simp only [List.any_eq_true, List.mem_filter, List.mem_range, Bool.not_eq_true',
      Function.comp_def, TC0GateOp.eval, decide_eq_true_eq]
    constructor
    · rintro ⟨j, ⟨hj, hcj⟩, hsum⟩
      dsimp only [ltfWireSum] at hsum; rw [List.zip_cons_cons, intSum_cons] at hsum
      have hsub := ltfWireSum_map_const_match vals (fun k => tws (j + 1 + k)) (fun k => C.testBit (j + 1 + k))
        (List.range (w - (j + 1)))
      dsimp only [ltfWireSum] at hsub; rw [hsub] at hsum
      have hrest_le : intSum (List.range (w - (j + 1))) (fun k =>
          if lookup vals (tws (j + 1 + k)) then (if C.testBit (j + 1 + k) then (1 : Int) else -1) else 0) ≤
          (((List.range (w - (j + 1))).filter fun k => C.testBit (j + 1 + k)).length : Int) := by
        clear * -; induction (List.range (w - (j + 1))) with | nil => simp [intSum] | cons k ks ih =>
          rw [intSum_cons, List.filter_cons]
          have hk : (if lookup vals (tws (j + 1 + k)) then (if C.testBit (j + 1 + k) then (1 : Int) else -1) else 0) ≤
              (if C.testBit (j + 1 + k) then (1 : Int) else 0) := by
            cases lookup vals (tws (j + 1 + k)) <;> cases C.testBit (j + 1 + k) <;> decide
          cases hc : C.testBit (j + 1 + k) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, Nat.cast_succ] at hk ih ⊢ <;> omega
      have hj_true : lookup vals (tws j) = true := by
        cases hv : lookup vals (tws j) <;> [ (simp [hv] at hsum; omega); rfl ]
      have hrest_ge : intSum (List.range (w - (j + 1))) (fun k =>
          if lookup vals (tws (j + 1 + k)) then (if C.testBit (j + 1 + k) then (1 : Int) else -1) else 0) ≥
          (((List.range (w - (j + 1))).filter fun k => C.testBit (j + 1 + k)).length : Int) := by
        simp [hj_true] at hsum; omega
      have hmatch := (intSum_bool_match_eq vals (fun k => tws (j + 1 + k))
        (fun k => C.testBit (j + 1 + k)) (List.range (w - (j + 1)))).mp hrest_ge
      refine ⟨j, hj, hcj, by rwa [← hbits j hj], fun i hij hiw => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, i = j + 1 + k := ⟨i - (j + 1), by omega⟩
      rw [← hbits (j + 1 + k) hiw]; exact hmatch k (List.mem_range.mpr (by omega))
    · rintro ⟨j, hj, hcj, htj, hall⟩; refine ⟨j, ⟨hj, hcj⟩, ?_⟩
      dsimp only [ltfWireSum]; rw [List.zip_cons_cons, intSum_cons, hbits j hj, htj]; simp only [↓reduceIte]
      have hsub := ltfWireSum_map_const_match vals (fun k => tws (j + 1 + k)) (fun k => C.testBit (j + 1 + k))
        (List.range (w - (j + 1)))
      dsimp only [ltfWireSum] at hsub; rw [hsub]
      have hge := (intSum_bool_match_eq vals (fun k => tws (j + 1 + k))
        (fun k => C.testBit (j + 1 + k)) (List.range (w - (j + 1)))).mpr (fun k hk => by
          rw [List.mem_range] at hk; rw [hbits (j + 1 + k) (by omega)]; exact hall (j + 1 + k) (by omega) (by omega))
      omega
  apply Bool.eq_iff_iff.mpr; rw [Bool.or_eq_true, decide_eq_true_eq, heq_iff, hgt_iff]
  exact (nat_ge_iff_eq_or_gt_bit w T C hT hC).symm

/-- Well-formedness and weight-`1` certificate for `cmpGeConstGates`. -/
theorem cmpGeConstGates_wellFormed (w C : Nat) (tws : Nat → Nat) (bound D_in : Nat)
    (ds : List Nat) (htws : ∀ i < w, tws i < bound ∧ ds.getD (tws i) 0 ≤ D_in) :
    ∀ g ∈ cmpGeConstGates w C tws,
      ∃ srcs ws th, g = .ltf srcs ws th ∧ srcs.length = ws.length ∧
        (∀ s ∈ srcs, s < bound) ∧ (∀ s ∈ srcs, ds.getD s 0 ≤ D_in) ∧ (∀ wt ∈ ws, wt.natAbs ≤ 1) := by
  intro g hg
  dsimp only [cmpGeConstGates] at hg
  rcases List.mem_cons.mp hg with rfl | hg_gt
  · refine ⟨_, _, _, rfl, by simp, ?_, ?_, ?_⟩
    · intro s hs; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs; exact (htws i (List.mem_range.mp hi)).1
    · intro s hs; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs; exact (htws i (List.mem_range.mp hi)).2
    · intro wt hwt; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hwt; split_ifs <;> simp
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg_gt
    have hjw : j < w := (List.mem_filter.mp hj).1 |> List.mem_range.mp
    refine ⟨_, _, _, rfl, by simp, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact (htws j hjw).1
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs'
        rw [List.mem_range] at hk
        exact (htws (j + 1 + k) (by omega)).1
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact (htws j hjw).2
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs'
        rw [List.mem_range] at hk
        exact (htws (j + 1 + k) (by omega)).2
    · intro wt hwt
      rcases List.mem_cons.mp hwt with rfl | hwt'
      · simp
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hwt'; split_ifs <;> simp

/-- Depth-3 unit-weight (`|w| ≤ 1`) `TC⁰` circuit comparing two `w`-bit unsigned integers:
outputs `[decide (bitsToNat B ≤ bitsToNat A)]`. -/
def cmpGeTC0 (w : Nat) : TC0MultiCircuit :=
  if w = 0 then
    { varCount := 0, gates := [.const true], outputs := [0] }
  else
    let g0 := inputTC0Layer (2 * w)
    let lay1 := (List.range w).flatMap fun i =>
      [ TC0GateOp.ltf [i, w + i] [1, 1] 2,
        TC0GateOp.ltf [i, w + i] [-1, -1] 0 ]
    let st1 := appendLTFLayer g0 lay1
    let eqPair := fun i => [2 * w + 2 * i, 2 * w + 2 * i + 1]
    let gEqAll := TC0GateOp.ltf ((List.range w).flatMap eqPair) (List.replicate (2 * w) 1) (w : Int)
    let gtGates := (List.range w).map fun j =>
      let hi := List.range (w - (j + 1))
      let sList := [j, w + j] ++ hi.flatMap (fun k => eqPair (j + 1 + k))
      let wList := [1, -1] ++ List.replicate (2 * (w - (j + 1))) 1
      TC0GateOp.ltf sList wList ((w - j : Nat) : Int)
    let st2 := appendLTFLayer st1.1 (gEqAll :: gtGates)
    let gOut := TC0GateOp.ltf st2.2 (List.replicate st2.2.length 1) 1
    let st3 := appendLTFLayer st2.1 [gOut]
    { varCount := 2 * w, gates := st3.1, outputs := st3.2 }

private theorem intSum_range_eq_pair_sum (vals : Word) (offA offB : Nat) :
    ∀ (l : List Nat),
      intSum l (fun i =>
        (if lookup vals (offA + i) && lookup vals (offB + i) then (1 : Int) else 0) +
        (if !(lookup vals (offA + i)) && !(lookup vals (offB + i)) then 1 else 0)) ≤ (l.length : Int) ∧
      (intSum l (fun i =>
        (if lookup vals (offA + i) && lookup vals (offB + i) then (1 : Int) else 0) +
        (if !(lookup vals (offA + i)) && !(lookup vals (offB + i)) then 1 else 0)) ≥ (l.length : Int) ↔
        ∀ i ∈ l, lookup vals (offA + i) = lookup vals (offB + i))
  | [] => by simp [intSum]
  | i :: is => by
      have ih := intSum_range_eq_pair_sum vals offA offB is
      have hi_le : (if lookup vals (offA + i) && lookup vals (offB + i) then (1 : Int) else 0) +
          (if !(lookup vals (offA + i)) && !(lookup vals (offB + i)) then 1 else 0) ≤ 1 := by
        cases lookup vals (offA + i) <;> cases lookup vals (offB + i) <;> decide
      have hi_eq : (if lookup vals (offA + i) && lookup vals (offB + i) then (1 : Int) else 0) +
          (if !(lookup vals (offA + i)) && !(lookup vals (offB + i)) then 1 else 0) = 1 ↔
          lookup vals (offA + i) = lookup vals (offB + i) := by
        cases lookup vals (offA + i) <;> cases lookup vals (offB + i) <;> decide
      rw [intSum_cons, List.length_cons, Nat.cast_succ]
      constructor
      · have := ih.1; omega
      · constructor
        · intro hsum k hk
          have h1 : (if lookup vals (offA + i) && lookup vals (offB + i) then (1 : Int) else 0) +
              (if !(lookup vals (offA + i)) && !(lookup vals (offB + i)) then 1 else 0) = 1 ∧
              intSum is (fun i =>
                (if lookup vals (offA + i) && lookup vals (offB + i) then (1 : Int) else 0) +
                (if !(lookup vals (offA + i)) && !(lookup vals (offB + i)) then 1 else 0)) ≥ (is.length : Int) := by
            have := ih.1; omega
          rcases List.mem_cons.mp hk with rfl | hk'
          · exact hi_eq.mp h1.1
          · exact ih.2.mp h1.2 k hk'
        · intro hall
          have h0 := hi_eq.mpr (hall i List.mem_cons_self)
          have h1 := ih.2.mpr (fun k hk => hall k (List.mem_cons_of_mem i hk))
          omega

private theorem ltfWireSum_flatMap_eqPair (vals : Word) (w : Nat) (eqPair : Nat → List Nat)
    (heqPair : ∀ i < w, eqPair i = [2 * w + 2 * i, 2 * w + 2 * i + 1])
    (hval_and : ∀ i < w, lookup vals (2 * w + 2 * i) = (lookup vals i && lookup vals (w + i)))
    (hval_nor : ∀ i < w, lookup vals (2 * w + 2 * i + 1) = (!(lookup vals i) && !(lookup vals (w + i)))) :
    ∀ (l : List Nat), (∀ i ∈ l, i < w) →
      ltfWireSum vals (l.flatMap eqPair) (List.replicate (2 * l.length) (1 : Int)) =
        intSum l (fun i =>
          (if lookup vals i && lookup vals (w + i) then (1 : Int) else 0) +
          (if !(lookup vals i) && !(lookup vals (w + i)) then 1 else 0))
  | [], _ => by simp [ltfWireSum, intSum]
  | i :: is, hl => by
      have hi : i < w := hl i List.mem_cons_self
      have ih := ltfWireSum_flatMap_eqPair vals w eqPair heqPair hval_and hval_nor is
        (fun k hk => hl k (List.mem_cons_of_mem i hk))
      rw [List.flatMap_cons, heqPair i hi, List.length_cons, Nat.mul_succ, Nat.add_comm (2 * is.length) 2,
        List.replicate_add]
      dsimp only [ltfWireSum] at ih ⊢
      rw [List.cons_append, List.cons_append, List.nil_append, List.replicate_succ, List.replicate_succ,
        List.replicate_zero, List.cons_append, List.cons_append, List.nil_append,
        List.zip_cons_cons, List.zip_cons_cons, intSum_cons, intSum_cons, ih, intSum_cons,
        hval_and i hi, hval_nor i hi]
      rw [Int.add_assoc]

private theorem flatMap_eqPair_length (eqPair : Nat → List Nat) (heq : ∀ i, (eqPair i).length = 2) :
    ∀ l : List Nat, (l.flatMap eqPair).length = 2 * l.length
  | [] => by simp
  | i :: is => by
      rw [List.flatMap_cons, List.length_append, heq i, flatMap_eqPair_length eqPair heq is, List.length_cons]
      omega

private theorem lookup_take_eq_testBit (x : Word) (w : Nat) {i : Nat} (hi : i < w) :
    lookup x i = (bitsToNat (x.take w)).testBit i := by
  rw [testBit_bitsToNat]
  dsimp only [lookup]
  rw [List.getElem?_take_of_lt hi]

private theorem lookup_drop_eq_testBit (x : Word) (w : Nat) {i : Nat} :
    lookup x (w + i) = (bitsToNat (x.drop w)).testBit i := by
  rw [testBit_bitsToNat]
  dsimp only [lookup]
  rw [List.getElem?_drop]

/-- Full specification of `cmpGeTC0`: well-formed, depth `≤ 3`, size `≤ 5*w + 2`, max weight `≤ 1`,
and `(cmpGeTC0 w).eval x = [decide (bitsToNat (x.drop w) ≤ bitsToNat (x.take w))]`. -/
private theorem flatMap_pair_spec {α : Type} (f : Nat → List α) (hf : ∀ k, (f k).length = 2) :
    ∀ n, let fl := (List.range n).flatMap f
      fl.length = 2 * n ∧
      ∀ i < n, let fi := f i; fl[2 * i]? = fi[0]? ∧ fl[2 * i + 1]? = fi[1]?
  | 0 => by simp
  | n + 1 => by
      have ⟨hlen, hget⟩ := flatMap_pair_spec f hf n
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine ⟨by rw [List.length_append, hlen, hf n]; omega, fun i hi => ?_⟩
      by_cases hin : i < n
      · rw [List.getElem?_append_left (by rw [hlen]; omega), List.getElem?_append_left (by rw [hlen]; omega)]
        exact hget i hin
      · have heq : i = n := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_of_eq hlen),
          List.getElem?_append_right (by rw [hlen]; omega), hlen]
        simp [show 2 * i + 1 - 2 * i = 1 by omega]

/-- Depth (`≤ 3`), size (`≤ 5*w+2`), unit-weight, and semantic specification of `cmpGeTC0 w`. -/
theorem cmpGeTC0_spec (w : Nat) :
    (cmpGeTC0 w).WellFormed ∧
    (cmpGeTC0 w).varCount = 2 * w ∧
    (cmpGeTC0 w).outputs.length = 1 ∧
    (cmpGeTC0 w).depth ≤ 3 ∧
    (cmpGeTC0 w).gates.length ≤ 5 * w + 2 ∧
    (cmpGeTC0 w).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = 2 * w →
      (cmpGeTC0 w).eval x = [decide (bitsToNat (x.drop w) ≤ bitsToNat (x.take w))] := by
  by_cases hw0 : w = 0
  · subst hw0
    refine ⟨⟨fun o ho => by simp [cmpGeTC0] at ho; subst ho; simp [cmpGeTC0], fun i => ?_⟩,
      rfl, by simp [cmpGeTC0], by dsimp only [cmpGeTC0, TC0MultiCircuit.depth, tc0Depths]; decide,
      by simp [cmpGeTC0], by dsimp only [cmpGeTC0, TC0MultiCircuit.maxAbsWeight]; decide, fun x hx => ?_⟩
    · rcases i with ⟨i, hi⟩
      simp [cmpGeTC0] at hi
      have hieq : i = 0 := by omega
      subst hieq
      rfl
    · have : x = [] := List.eq_nil_of_length_eq_zero hx; subst this; rfl
  · have hpos : 1 ≤ w := by omega
    dsimp only [cmpGeTC0]; rw [ite_eq_right_iff.mpr fun h => absurd h hw0]
    set g0 := inputTC0Layer (2 * w)
    let lay1Blk := fun i => [TC0GateOp.ltf [i, w + i] [1, 1] 2, TC0GateOp.ltf [i, w + i] [-1, -1] 0]
    set lay1 := (List.range w).flatMap lay1Blk
    set st1 := appendLTFLayer g0 lay1
    let eqPair := fun i => [2 * w + 2 * i, 2 * w + 2 * i + 1]
    let gEqAll := TC0GateOp.ltf ((List.range w).flatMap eqPair) (List.replicate (2 * w) 1) (w : Int)
    let gtGates := (List.range w).map fun j =>
      TC0GateOp.ltf ([j, w + j] ++ (List.range (w - (j + 1))).flatMap fun k => eqPair (j + 1 + k))
        ([1, -1] ++ List.replicate (2 * (w - (j + 1))) 1) ((w - j : Nat) : Int)
    set st2 := appendLTFLayer st1.1 (gEqAll :: gtGates)
    let gOut := TC0GateOp.ltf st2.2 (List.replicate st2.2.length 1) 1
    set st3 := appendLTFLayer st2.1 [gOut]
    obtain ⟨h0_len, h0_val, h0_d, _, h0_wt, h0_ev⟩ := inputTC0Layer_spec (2 * w)
    obtain ⟨hlay1_len, hlay1_get⟩ := flatMap_pair_spec lay1Blk (fun _ => rfl) w
    obtain ⟨hs1_len1, _, hs1_val, hs1_d, _, _, hs1_wt, hs1_ev⟩ := appendLTFLayer_spec (2 * w) 0 0 0 1 g0 lay1
      h0_val h0_d (Nat.le_of_eq h0_wt) fun g hg => by
        obtain ⟨i, hi, hgi⟩ := List.mem_flatMap.mp hg; rw [List.mem_range] at hi
        rcases List.mem_cons.mp hgi with rfl | hgi'
        · refine ⟨[i, w + i], [1, 1], 2, rfl, rfl, fun s hs => ?_,
              fun s _ => tc0Depths_getD_le_of_mem_le g0 0 h0_d s, fun wt hwt => ?_⟩ <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at *
          · rcases hs with rfl | rfl <;> rw [h0_len] <;> omega
          · rcases hwt with rfl | rfl <;> decide
        · rw [List.mem_singleton.mp hgi']
          refine ⟨[i, w + i], [-1, -1], 0, rfl, rfl, fun s hs => ?_,
              fun s _ => tc0Depths_getD_le_of_mem_le g0 0 h0_d s, fun wt hwt => ?_⟩ <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at *
          · rcases hs with rfl | rfl <;> rw [h0_len] <;> omega
          · rcases hwt with rfl | rfl <;> decide
    have hst1_len : st1.1.length = 4 * w := by rw [hs1_len1, h0_len, hlay1_len]; omega
    have hst1_d : ∀ d ∈ tc0Depths st1.1, d ≤ 1 := fun d hd => by simpa using hs1_d d hd
    obtain ⟨hs2_len1, hs2_len2, hs2_val, hs2_d, _, hs2_dout, hs2_wt, hs2_ev⟩ :=
      appendLTFLayer_spec (2 * w) 1 1 1 1 st1.1 (gEqAll :: gtGates) hs1_val hst1_d hs1_wt fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hgt
        · refine ⟨(List.range w).flatMap eqPair, List.replicate (2 * w) 1, (w : Int), rfl,
              by rw [flatMap_eqPair_length eqPair (fun _ => rfl), List.length_range, List.length_replicate],
              fun s hs => ?_, fun s _ => tc0Depths_getD_le_of_mem_le st1.1 1 hst1_d s,
              fun wt hwt => by rw [List.eq_of_mem_replicate hwt]; decide⟩
          obtain ⟨i, hi, hsi⟩ := List.mem_flatMap.mp hs; rw [List.mem_range] at hi
          simp only [eqPair, List.mem_cons, List.not_mem_nil, or_false] at hsi
          rcases hsi with rfl | rfl <;> rw [hst1_len] <;> omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hgt; rw [List.mem_range] at hj
          refine ⟨_, _, _, rfl, by rw [List.length_append, List.length_append,
              flatMap_eqPair_length _ (fun _ => rfl), List.length_range, List.length_replicate]; rfl,
              fun s hs => ?_, fun s _ => tc0Depths_getD_le_of_mem_le st1.1 1 hst1_d s, fun wt hwt => ?_⟩
          · rcases List.mem_append.mp hs with hs0 | hs1'
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
              rcases hs0 with rfl | rfl <;> rw [hst1_len] <;> omega
            · obtain ⟨k, hk, hsk⟩ := List.mem_flatMap.mp hs1'; rw [List.mem_range] at hk
              simp only [eqPair, List.mem_cons, List.not_mem_nil, or_false] at hsk
              rcases hsk with rfl | rfl <;> rw [hst1_len] <;> omega
          · rcases List.mem_append.mp hwt with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | h1' <;> [decide; (rw [List.mem_singleton.mp h1']; decide)]
            · rw [List.eq_of_mem_replicate h2]; decide
    have hst2_len : st2.1.length = 5 * w + 1 := by
      have : (gEqAll :: gtGates).length = w + 1 := by simp [gtGates]
      rw [hs2_len1, hst1_len, this]; omega
    have hst2_d : ∀ d ∈ tc0Depths st2.1, d ≤ 2 := fun d hd => by simpa using hs2_d d hd
    obtain ⟨hs3_len1, hs3_len2, hs3_val, hs3_d, _, hs3_dout, hs3_wt, hs3_ev⟩ :=
      appendLTFLayer_spec (2 * w) 2 2 1 1 st2.1 [gOut] hs2_val hst2_d hs2_wt fun g hg => by
        rw [List.mem_singleton.mp hg]
        exact ⟨st2.2, List.replicate st2.2.length 1, 1, rfl, by simp, fun s hs => (hs2_dout s hs).1,
          fun s _ => tc0Depths_getD_le_of_mem_le st2.1 2 hst2_d s,
          fun wt hwt => by rw [List.eq_of_mem_replicate hwt]; decide⟩
    refine ⟨⟨fun o ho => (hs3_dout o ho).1, hs3_val⟩, rfl, hs3_len2,
      depth_le_of_mem_le st3.1 3 (fun d hd => by simpa using hs3_d d hd),
      by rw [hs3_len1, hst2_len]; simp, hs3_wt, fun x hx => ?_⟩
    let A := bitsToNat (x.take w); let B := bitsToNat (x.drop w)
    have hA_lt : A < 2 ^ w := by have h := bitsToNat_lt (x.take w); rwa [List.length_take_of_le (by omega)] at h
    have hB_lt : B < 2 ^ w := by
      have h := bitsToNat_lt (x.drop w); rwa [List.length_drop, hx, show 2 * w - w = w by omega] at h
    let v0 := tc0EvalGates x g0 []; let v1 := tc0EvalGates x st1.1 []
    let v2 := tc0EvalGates x st2.1 []; let v3 := tc0EvalGates x st3.1 []
    have hv0_bit : ∀ i < 2 * w, lookup v0 i = lookup x i := fun i hi => by
      dsimp only [v0]; rw [h0_ev x]; dsimp only [lookup]; rw [List.getElem?_map, List.getElem?_range hi]; rfl
    have hv1_in : ∀ i < 2 * w, lookup v1 i = lookup x i := fun i hi => by
      rw [(hs1_ev x).1 i (by rw [h0_len]; exact hi), hv0_bit i hi]
    have hv1_and : ∀ i < w, lookup v1 (2 * w + 2 * i) = (lookup v1 i && lookup v1 (w + i)) := fun i hi => by
      have hlt_l : 2 * i < lay1.length := by rw [hlay1_len]; omega
      have hev_g := (hs1_ev x).2 (2 * i) hlt_l
      have hget_out : st1.2.getD (2 * i) 0 = 2 * w + 2 * i := by
        simp [st1, appendLTFLayer, List.getD, hlt_l, g0, inputTC0Layer]
      have hg_eq : lay1[2 * i] = TC0GateOp.ltf [i, w + i] [1, 1] 2 := by
        have h := (hlay1_get i hi).1
        simp only [lay1Blk, List.getElem?_cons_zero] at h
        rw [List.getElem?_eq_getElem hlt_l, Option.some.injEq] at h; exact h
      rw [hget_out, hg_eq] at hev_g; rw [hev_g, hv1_in i (by omega), hv1_in (w + i) (by omega)]
      simp only [TC0GateOp.eval, ltfWireSum, List.zip_cons_cons, List.zip_nil_left, intSum_cons, intSum_nil]
      change decide (2 ≤ (if lookup v0 i then (1 : Int) else 0) + ((if lookup v0 (w + i) then 1 else 0) + 0)) = _
      rw [hv0_bit i (by omega), hv0_bit (w + i) (by omega)]
      cases lookup x i <;> cases lookup x (w + i) <;> decide
    have hv1_nor : ∀ i < w, lookup v1 (2 * w + 2 * i + 1) = (!(lookup v1 i) && !(lookup v1 (w + i))) := fun i hi => by
      have hlt_l : 2 * i + 1 < lay1.length := by rw [hlay1_len]; omega
      have hev_g := (hs1_ev x).2 (2 * i + 1) hlt_l
      have hget_out : st1.2.getD (2 * i + 1) 0 = 2 * w + 2 * i + 1 := by
        simp [st1, appendLTFLayer, List.getD, hlt_l, g0, inputTC0Layer]; omega
      have hg_eq : lay1[2 * i + 1] = TC0GateOp.ltf [i, w + i] [-1, -1] 0 := by
        have h := (hlay1_get i hi).2
        simp only [lay1Blk, List.getElem?_cons_succ, List.getElem?_cons_zero] at h
        rw [List.getElem?_eq_getElem hlt_l, Option.some.injEq] at h; exact h
      rw [hget_out, hg_eq] at hev_g; rw [hev_g, hv1_in i (by omega), hv1_in (w + i) (by omega)]
      simp only [TC0GateOp.eval, ltfWireSum, List.zip_cons_cons, List.zip_nil_left, intSum_cons, intSum_nil]
      change decide (0 ≤ (if lookup v0 i then (-1 : Int) else 0) + ((if lookup v0 (w + i) then -1 else 0) + 0)) = _
      rw [hv0_bit i (by omega), hv0_bit (w + i) (by omega)]
      cases lookup x i <;> cases lookup x (w + i) <;> decide
    have hv2_eqAll : lookup v2 (st2.2.getD 0 0) = true ↔ (∀ i < w, A.testBit i = B.testBit i) := by
      rw [(hs2_ev x).2 0 (by simp)]
      change (gEqAll.eval x v1 = true ↔ _); dsimp only [gEqAll, TC0GateOp.eval]; rw [decide_eq_true_eq]
      have hsum_eqAll := ltfWireSum_flatMap_eqPair v1 w eqPair (fun _ _ => rfl) hv1_and hv1_nor
        (List.range w) (fun i hi => List.mem_range.mp hi)
      rw [List.length_range] at hsum_eqAll
      rw [hsum_eqAll, ← natSum_range_eq_pair_sum_helper_list v1 w (List.range w)]
      have hiff := (intSum_range_eq_pair_sum v1 0 w (List.range w)).2; rw [List.length_range] at hiff
      change (intSum (List.range w) (fun i =>
        (if lookup v1 (0 + i) && lookup v1 (w + i) then (1 : Int) else 0) +
        (if !(lookup v1 (0 + i)) && !(lookup v1 (w + i)) then 1 else 0)) ≥ (w : Int)) ↔ _
      rw [hiff]
      constructor
      · intro h i hi; have h1 := h i (List.mem_range.mpr hi); simp only [Nat.zero_add] at h1
        rwa [hv1_in i (by omega), hv1_in (w + i) (by omega),
          lookup_take_eq_testBit x w hi, lookup_drop_eq_testBit x w] at h1
      · intro h i hi; rw [List.mem_range] at hi; simp only [Nat.zero_add]
        rw [hv1_in i (by omega), hv1_in (w + i) (by omega),
          lookup_take_eq_testBit x w hi, lookup_drop_eq_testBit x w]; exact h i hi
    have hv2_gt : ∀ j < w, (lookup v2 (st2.2.getD (j + 1) 0) = true ↔
        (B.testBit j = false ∧ A.testBit j = true ∧ ∀ i, j < i → i < w → A.testBit i = B.testBit i)) := fun j hj => by
      have hj_lt : j + 1 < (gEqAll :: gtGates).length := by simp [gtGates]; omega
      rw [(hs2_ev x).2 (j + 1) hj_lt]
      let gs := gEqAll :: gtGates; have hj_gt : j < gtGates.length := by simp [gtGates]; exact hj
      change (gs[j + 1]'hj_lt).eval x v1 = true ↔ _
      have hgt_j : (gs[j + 1]'hj_lt) =
          TC0GateOp.ltf ([j, w + j] ++ (List.range (w - (j + 1))).flatMap fun k => eqPair (j + 1 + k))
            ([1, -1] ++ List.replicate (2 * (w - (j + 1))) 1) ((w - j : Nat) : Int) := by
        change gtGates[j]'hj_gt = _; simp [gtGates, List.getElem_map]
      rw [hgt_j]; dsimp only [TC0GateOp.eval]; rw [decide_eq_true_eq]; dsimp only [ltfWireSum]
      rw [List.cons_append, List.cons_append, List.nil_append, List.cons_append, List.cons_append, List.nil_append,
        List.zip_cons_cons, List.zip_cons_cons, intSum_cons, intSum_cons]
      have hhi_map : (List.range (w - (j + 1))).flatMap (fun k => eqPair (j + 1 + k)) =
          ((List.range (w - (j + 1))).map fun k => j + 1 + k).flatMap eqPair := by
        clear * -; induction (List.range (w - (j + 1))) with
        | nil => simp
        | cons a l ih => rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, ih]
      rw [hhi_map]
      have hsum_tail := ltfWireSum_flatMap_eqPair v1 w eqPair (fun _ _ => rfl) hv1_and hv1_nor
        ((List.range (w - (j + 1))).map fun k => j + 1 + k)
        fun i hi => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi; rw [List.mem_range] at hk; omega
      rw [List.length_map, List.length_range] at hsum_tail; dsimp only [ltfWireSum] at hsum_tail; rw [hsum_tail]
      have htail_bd := intSum_range_eq_pair_sum v1 0 w ((List.range (w - (j + 1))).map fun k => j + 1 + k)
      rw [List.length_map, List.length_range] at htail_bd
      rw [show ((w - j : Nat) : Int) = 1 + ((w - (j + 1) : Nat) : Int) from by omega]
      have hdiff_le : (if lookup v1 j then (1 : Int) else 0) + (if lookup v1 (w + j) then -1 else 0) ≤ 1 := by
        cases lookup v1 j <;> cases lookup v1 (w + j) <;> decide
      have hdiff_eq : (if lookup v1 j then (1 : Int) else 0) + (if lookup v1 (w + j) then -1 else 0) = 1 ↔
          (lookup v1 (w + j) = false ∧ lookup v1 j = true) := by
        cases lookup v1 j <;> cases lookup v1 (w + j) <;> decide
      have hA_j : lookup v1 j = A.testBit j := by rw [hv1_in j (by omega), lookup_take_eq_testBit x w hj]
      have hB_j : lookup v1 (w + j) = B.testBit j := by rw [hv1_in (w + j) (by omega), lookup_drop_eq_testBit x w]
      have h0c := natSum_range_eq_pair_sum_helper_list v1 w ((List.range (w - (j + 1))).map fun k => j + 1 + k)
      change ((if lookup v1 j then (1 : Int) else 0) + ((if lookup v1 (w + j) then -1 else 0) + _)) ≥ _ ↔ _
      constructor
      · intro hsum
        have h1 : (if lookup v1 j then (1 : Int) else 0) + (if lookup v1 (w + j) then -1 else 0) = 1 ∧
            intSum ((List.range (w - (j + 1))).map fun k => j + 1 + k)
              (fun i => (if lookup v1 (0 + i) && lookup v1 (w + i) then (1 : Int) else 0) +
                (if !lookup v1 (0 + i) && !lookup v1 (w + i) then 1 else 0)) ≥ ((w - (j + 1) : Nat) : Int) := by
          have htb1 := htail_bd.1; rw [h0c] at htb1; rw [h0c]; omega
        have hbit_j := hdiff_eq.mp h1.1; have htail_m := htail_bd.2.mp h1.2
        refine ⟨hB_j ▸ hbit_j.1, hA_j ▸ hbit_j.2, fun i hij hiw => ?_⟩
        obtain ⟨k, rfl⟩ : ∃ k, i = j + 1 + k := ⟨i - (j + 1), by omega⟩
        have hm := htail_m (j + 1 + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
        simp only [Nat.zero_add] at hm
        rwa [hv1_in (j + 1 + k) (by omega), hv1_in (w + (j + 1 + k)) (by omega),
          lookup_take_eq_testBit x w hiw, lookup_drop_eq_testBit x w] at hm
      · rintro ⟨hbj, haj, hall⟩
        have h1 := hdiff_eq.mpr ⟨hB_j.symm ▸ hbj, hA_j.symm ▸ haj⟩
        have h2 := htail_bd.2.mpr fun i hi => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi; rw [List.mem_range] at hk; simp only [Nat.zero_add]
          rw [hv1_in (j + 1 + k) (by omega), hv1_in (w + (j + 1 + k)) (by omega),
            lookup_take_eq_testBit x w (by omega), lookup_drop_eq_testBit x w]
          exact hall (j + 1 + k) (by omega) (by omega)
        rw [h0c] at h2; omega
    dsimp only [TC0MultiCircuit.eval]
    have hst3_out : st3.2 = [st3.2.getD 0 0] := by
      have hlen1 : st3.2.length = 1 := hs3_len2
      match h : st3.2 with | [] => simp [h] at hlen1 | [a] => rfl | _ :: _ :: _ => simp [h] at hlen1
    rw [hst3_out, List.map_singleton]; congr 1; rw [(hs3_ev x).2 0 (by simp)]
    change gOut.eval x v2 = decide (B ≤ A); dsimp only [gOut, TC0GateOp.eval]
    have hst2_out_len : st2.2.length = w + 1 := by rw [hs2_len2]; simp [gtGates]
    have hor_sum : 1 ≤ ltfWireSum v2 st2.2 (List.replicate st2.2.length 1) ↔
        (lookup v2 (st2.2.getD 0 0) = true ∨ ∃ j < w, lookup v2 (st2.2.getD (j + 1) 0) = true) := by
      rw [ltfWireSum_eq_sum, List.length_replicate, Nat.min_self, hst2_out_len]
      have hpos_ge : ∀ (l : List Nat) (f : Nat → Bool),
          (1 ≤ intSum l fun k => if f k then (1 : Int) else 0) ↔ (∃ k ∈ l, f k = true) := by
        intro l f; induction l with
        | nil => simp [intSum]
        | cons a as iha =>
            have has0 : 0 ≤ intSum as fun k => if f k then (1 : Int) else 0 :=
              intSum_nonneg fun k _ => by cases f k <;> decide
            rw [intSum_cons]; constructor
            · intro hsum; cases hfa : f a
              · simp [hfa] at hsum; obtain ⟨k, hk, hfk⟩ := iha.mp hsum; exact ⟨k, List.mem_cons_of_mem a hk, hfk⟩
              · exact ⟨a, List.mem_cons_self, hfa⟩
            · rintro ⟨k, hk, hfk⟩; rcases List.mem_cons.mp hk with rfl | hk'
              · simp [hfk]; exact has0
              · have := iha.mpr ⟨k, hk', hfk⟩
                have ha0 : 0 ≤ if f a then (1 : Int) else 0 := by cases f a <;> decide
                omega
      have hrep_congr : intSum (List.range (w + 1)) (fun k =>
          if lookup v2 (st2.2.getD k 0) = true then (List.replicate (w + 1) (1 : Int)).getD k 0 else 0) =
          intSum (List.range (w + 1)) fun k => if lookup v2 (st2.2.getD k 0) = true then 1 else 0 := by
        apply intSum_congr; intro k hk; rw [List.mem_range] at hk; simp [List.getD, hk]; rfl
      rw [hrep_congr, hpos_ge (List.range (w + 1)) fun k => lookup v2 (st2.2.getD k 0)]
      simp only [List.mem_range]; constructor
      · rintro ⟨k, hk, hfk⟩; cases k with | zero => exact Or.inl hfk | succ j => exact Or.inr ⟨j, by omega, hfk⟩
      · rintro (h0' | ⟨j, hj, hfj⟩) <;> [exact ⟨0, by omega, h0'⟩; exact ⟨j + 1, by omega, hfj⟩]
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, decide_eq_true_eq, hor_sum, hv2_eqAll]
    simp only [exists_congr fun j => and_congr_right fun hj => hv2_gt j hj]
    exact (nat_ge_iff_eq_or_gt_bit w A B hA_lt hB_lt).symm
where
  natSum_range_eq_pair_sum_helper_list (v1 : Word) (w : Nat) (l : List Nat) :
      intSum l (fun i =>
        (if lookup v1 (0 + i) && lookup v1 (w + i) then (1 : Int) else 0) +
        (if !(lookup v1 (0 + i)) && !(lookup v1 (w + i)) then 1 else 0)) =
      intSum l (fun i =>
        (if lookup v1 i && lookup v1 (w + i) then (1 : Int) else 0) +
        (if !(lookup v1 i) && !(lookup v1 (w + i)) then 1 else 0)) := by
    apply intSum_congr; intro i _; simp


-- ═══════════════════════════════════════════════════════════════════════════
-- § 2b. CARRY-LOOKAHEAD ADDITION AND SUBTRACTION IN DEPTH-O(1) TC^0
-- ═══════════════════════════════════════════════════════════════════════════

private theorem list_flatMap_range_getElem? {α : Type} (stride : Nat) (f : Nat → List α) :
    ∀ m : Nat, (∀ i < m, (f i).length = stride) →
      ((List.range m).flatMap f).length = m * stride ∧
      ∀ i < m, ∀ j < stride,
        let xs := (List.range m).flatMap f
        let fi := f i
        xs[i * stride + j]? = fi[j]?
  | 0, _ => ⟨by simp, fun _ hi => by cases hi⟩
  | m + 1, hlen => by
      have ih := list_flatMap_range_getElem? stride f m (fun i hi => hlen i (Nat.lt_succ_of_lt hi))
      have hm_len : (f m).length = stride := hlen m (Nat.lt_succ_self m)
      have hfl : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
        rw [List.range_succ, List.flatMap_append]; simp
      refine ⟨by rw [hfl, List.length_append, ih.1, hm_len, Nat.succ_mul], fun i hi j hj => ?_⟩
      dsimp only
      rw [hfl]
      by_cases him : i < m
      · have hlt : i * stride + j < ((List.range m).flatMap f).length := by
          rw [ih.1]
          calc i * stride + j < i * stride + stride := Nat.add_lt_add_left hj _
            _ = (i + 1) * stride := by rw [Nat.succ_mul]
            _ ≤ m * stride := Nat.mul_le_mul_right stride him
        rw [List.getElem?_append_left hlt]
        exact ih.2 i him j hj
      · have hieq : i = m := by omega
        subst hieq
        have hge : ((List.range i).flatMap f).length ≤ i * stride + j := by rw [ih.1]; omega
        rw [List.getElem?_append_right hge, ih.1, Nat.add_sub_cancel_left]

private theorem ltfWireSum_replicate_one (vals : Word) (ws : List Nat) :
    ltfWireSum vals ws (List.replicate ws.length (1 : Int)) = intSum ws (fun w => if lookup vals w then 1 else 0) := by
  induction ws with | nil => simp [ltfWireSum, intSum] | cons a l ih =>
    dsimp only [ltfWireSum] at ih ⊢
    rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, intSum_cons, intSum_cons, ih]

private theorem intSum_ltf_any_ge_one (vals : Word) (ws : List Nat) :
    (1 ≤ intSum ws (fun w => if lookup vals w then (1 : Int) else 0)) ↔ (∃ w ∈ ws, lookup vals w = true) := by
  induction ws with | nil => simp [intSum] | cons a l ih =>
    have hl0 : 0 ≤ intSum l (fun w => if lookup vals w then (1 : Int) else 0) :=
      intSum_nonneg fun w _ => by cases lookup vals w <;> decide
    rw [intSum_cons]; constructor
    · intro hsum; cases ha : lookup vals a
      · simp [ha] at hsum; obtain ⟨w, hw, htw⟩ := ih.mp hsum; exact ⟨w, List.mem_cons_of_mem a hw, htw⟩
      · exact ⟨a, List.mem_cons_self, ha⟩
    · rintro ⟨w, hw, htw⟩; rcases List.mem_cons.mp hw with rfl | hw'
      · simp [htw]; omega
      · have hsub := ih.mpr ⟨w, hw', htw⟩; cases ha : lookup vals a <;> simp <;> omega

private theorem intSum_ltf_all_eq_len (vals : Word) (ws : List Nat) :
    ((ws.length : Int) ≤ intSum ws (fun w => if lookup vals w then (1 : Int) else 0)) ↔
      (∀ w ∈ ws, lookup vals w = true) := by
  induction ws with | nil => simp [intSum] | cons a l ih =>
    have hl_le : intSum l (fun w => if lookup vals w then (1 : Int) else 0) ≤ (l.length : Int) := by
      calc intSum l (fun w => if lookup vals w then (1 : Int) else 0) ≤ intSum l (fun _ => (1 : Int)) :=
            intSum_le_intSum fun w _ => by cases lookup vals w <;> decide
        _ = (l.length : Int) := by rw [intSum_const, Int.mul_one]
    rw [List.length_cons, Nat.cast_succ, intSum_cons]; constructor
    · intro hsum w hw
      have ha : lookup vals a = true := by cases hva : lookup vals a <;> [ (simp [hva] at hsum; omega); exact rfl ]
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ha
      · simp [ha] at hsum; exact ih.mp (by omega) w hw'
    · intro hall; have ha := hall a List.mem_cons_self
      have hsub := ih.mpr fun w hw => hall w (List.mem_cons_of_mem a hw); simp [ha]; omega

private theorem eval_ltf2 (x vals : Word) (a b : Nat) (wa wb th : Int) :
    (TC0GateOp.ltf [a, b] [wa, wb] th).eval x vals =
      decide (th ≤ (if lookup vals a then wa else 0) + (if lookup vals b then wb else 0)) := by
  simp [TC0GateOp.eval, ltfWireSum, intSum_cons, intSum_nil]

private theorem bool_eq_of_toNat_eq {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem lookup_eq_getElem {l : Word} {i : Nat} (hi : i < l.length) :
    lookup l i = l[i] := List.getD_eq_getElem l false hi

private theorem getElem_natToBits (w x j : Nat) (hj : j < (natToBits w x).length) :
    let nt := natToBits w x
    nt[j] = x.testBit j := by
  intro nt; have hw : j < w := by rw [natToBits_length] at hj; exact hj
  rw [← lookup_eq_getElem hj, lookup_natToBits]; simp only [hw, ↓reduceIte]

private theorem eq_natToBits_of_lookup (ws : Word) (w x : Nat) (hlen : ws.length = w)
    (hbit : ∀ j < w, lookup ws j = x.testBit j) : ws = natToBits w x := by
  apply List.ext_getElem
  · rw [hlen, natToBits_length]
  · intro j hj1 hj2; rw [← lookup_eq_getElem hj1, getElem_natToBits w x j hj2, hbit j (by rw [← hlen]; exact hj1)]

private theorem getD_range_map_add (base len j : Nat) (hj : j < len) :
    ((List.range len).map (base + ·)).getD j 0 = base + j := by
  have hj' : j < ((List.range len).map (base + ·)).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hj', List.getElem_map, List.getElem_range]

private theorem appendLTFLayer_step (totalVars D W_pre W_new : Nat) (pre newGates : List TC0GateOp)
    (hpre_val : ∀ i : Fin pre.length, (pre[i.val]).valid totalVars i.val = true)
    (hpre_D : ∀ d ∈ tc0Depths pre, d ≤ D)
    (hpre_wt : (TC0MultiCircuit.mk totalVars pre []).maxAbsWeight ≤ W_pre)
    (hnew : ∀ g ∈ newGates, ∃ srcs ws th, g = .ltf srcs ws th ∧
      srcs.length = ws.length ∧ (∀ s ∈ srcs, s < pre.length) ∧
      ∀ wt ∈ ws, wt.natAbs ≤ W_new) :
    let res := appendLTFLayer pre newGates
    res.1.length = pre.length + newGates.length ∧
    res.2.length = newGates.length ∧
    (∀ o ∈ res.2, o < res.1.length) ∧
    (∀ i : Fin res.1.length, (res.1[i.val]).valid totalVars i.val = true) ∧
    (∀ d ∈ tc0Depths res.1, d ≤ D + 1) ∧
    (TC0MultiCircuit.mk totalVars res.1 []).maxAbsWeight ≤ max W_pre W_new ∧
    ∀ x : Word,
      (∀ s < pre.length, lookup (tc0EvalGates x res.1 []) s = lookup (tc0EvalGates x pre []) s) ∧
      ∀ (j : Nat) (hj : j < newGates.length),
        lookup (tc0EvalGates x res.1 []) (pre.length + j) =
          newGates[j].eval x (tc0EvalGates x pre []) := by
  have hs := appendLTFLayer_spec totalVars D D W_pre W_new pre newGates hpre_val hpre_D hpre_wt (by
    intro g hg
    obtain ⟨srcs, ws, th, rfl, hlen, hs, hwt⟩ := hnew g hg
    exact ⟨srcs, ws, th, rfl, hlen, hs, fun s _ => tc0Depths_getD_le_of_mem_le pre D hpre_D s, hwt⟩)
  obtain ⟨hl1, hl2, hval, hD, _, ho_bd, hwt, hev⟩ := hs
  refine ⟨hl1, hl2, fun o ho => (ho_bd o ho).1, hval,
    fun d hd => Nat.le_trans (hD d hd) (by simp), ?_, ?_⟩
  · simpa [TC0MultiCircuit.maxAbsWeight] using hwt
  · intro x
    obtain ⟨hp, hn⟩ := hev x
    refine ⟨hp, fun j hj => ?_⟩
    have hidx : (appendLTFLayer pre newGates).2.getD j 0 = pre.length + j :=
      getD_range_map_add pre.length newGates.length j hj
    rw [← hidx]
    exact hn j hj

private theorem mod_pow_succ (X j : Nat) :
    X % 2 ^ (j + 1) = X % 2 ^ j + 2 ^ j * (X.testBit j).toNat := by
  have hcat : natToBits (j + 1) X = natToBits j X ++ [X.testBit j] := by
    apply List.ext_getElem
    · simp [natToBits_length]
    · intro k hk1 _
      have hk_lt : k < j + 1 := by rw [natToBits_length] at hk1; exact hk1
      rw [getElem_natToBits (j + 1) X k hk1]
      by_cases hkj : k < j
      · have hkj' : k < (natToBits j X).length := by rw [natToBits_length]; exact hkj
        rw [List.getElem_append_left hkj', getElem_natToBits j X k hkj']
      · have hkeq : k = j := by omega
        subst hkeq
        have hk_ge : (natToBits k X).length ≤ k := by rw [natToBits_length]
        have hk_sub : k - (natToBits k X).length = 0 := by rw [natToBits_length]; omega
        rw [List.getElem_append_right hk_ge]
        simp only [hk_sub, List.getElem_singleton]
  have h1 := congrArg bitsToNat hcat
  rw [bitsToNat_natToBits, bitsToNat_append, natToBits_length, bitsToNat_natToBits] at h1
  have htail : bitsToNat [X.testBit j] = (X.testBit j).toNat := by
    dsimp only [bitsToNat]; simp
  rw [htail] at h1; exact h1

/-- Carry-in bit entering position `j` when adding `A`, `B`, and initial carry `cin`. -/
def addCarryBit (cin : Bool) (A B : Nat) : Nat → Bool
  | 0 => cin
  | j + 1 =>
      let c := addCarryBit cin A B j
      (A.testBit j && B.testBit j) || ((A.testBit j || B.testBit j) && c)

/-- Carry-lookahead characterization of `addCarryBit`: true iff either some lower bit generates a
carry that propagates to `j`, or `cin` propagates through all bits `< j`. -/
theorem addCarryBit_iff (cin : Bool) (A B : Nat) :
    ∀ j : Nat,
      addCarryBit cin A B j = true ↔
        (∃ k < j, A.testBit k = true ∧ B.testBit k = true ∧
          ∀ i, k < i → i < j → (A.testBit i || B.testBit i) = true) ∨
        (cin = true ∧ ∀ i < j, (A.testBit i || B.testBit i) = true)
  | 0 => by simp [addCarryBit]
  | j + 1 => by
      have ih := addCarryBit_iff cin A B j; dsimp only [addCarryBit]
      conv_lhs => rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      rw [ih]; constructor
      · rintro (hgen | ⟨hprop, (⟨k, hkj, hak, hbk, hpi⟩ | ⟨hcin, hpi⟩)⟩)
        · exact Or.inl ⟨j, Nat.lt_succ_self j, hgen.1, hgen.2, fun i h1 h2 => by omega⟩
        · refine Or.inl ⟨k, Nat.lt_succ_of_lt hkj, hak, hbk, fun i hik hij => ?_⟩
          by_cases hij' : i < j
          · exact hpi i hik hij'
          · have hieq : i = j := by omega
            subst hieq; exact hprop
        · refine Or.inr ⟨hcin, fun i hij => ?_⟩
          by_cases hij' : i < j
          · exact hpi i hij'
          · have hieq : i = j := by omega
            subst hieq; exact hprop
      · rintro (⟨k, hk, hak, hbk, hpi⟩ | ⟨hcin, hpi⟩)
        · by_cases hkj : k < j
          · exact Or.inr ⟨hpi j hkj (Nat.lt_succ_self j),
              Or.inl ⟨k, hkj, hak, hbk, fun i hik hij => hpi i hik (Nat.lt_succ_of_lt hij)⟩⟩
          · have hkeq : k = j := by omega
            subst hkeq; exact Or.inl ⟨hak, hbk⟩
        · exact Or.inr ⟨hpi j (Nat.lt_succ_self j), Or.inr ⟨hcin, fun i hij => hpi i (Nat.lt_succ_of_lt hij)⟩⟩

private theorem addCarry_step_eq (cin : Bool) (A B : Nat) (j : Nat)
    (hinv : A % 2 ^ j + B % 2 ^ j + cin.toNat =
      (A + B + cin.toNat) % 2 ^ j + 2 ^ j * (addCarryBit cin A B j).toNat) :
    (A + B + cin.toNat) % 2 ^ (j + 1) = (A + B + cin.toNat) % 2 ^ j +
      2 ^ j * (xor (xor (A.testBit j) (B.testBit j)) (addCarryBit cin A B j)).toNat ∧
    A % 2 ^ (j + 1) + B % 2 ^ (j + 1) + cin.toNat =
      (A + B + cin.toNat) % 2 ^ (j + 1) + 2 ^ (j + 1) * (addCarryBit cin A B (j + 1)).toNat := by
  set r := xor (xor (A.testBit j) (B.testBit j)) (addCarryBit cin A B j)
  set c' := addCarryBit cin A B (j + 1); set Rj := (A + B + cin.toNat) % 2 ^ j
  have ha := mod_pow_succ A j; have hb := mod_pow_succ B j
  have hbit : (A.testBit j).toNat + (B.testBit j).toNat + (addCarryBit cin A B j).toNat =
      r.toNat + 2 * c'.toNat := by
    dsimp only [r, c', addCarryBit]
    cases A.testBit j <;> cases B.testBit j <;> cases addCarryBit cin A B j <;> rfl
  have hmul := congrArg (2 ^ j * ·) hbit; simp only [Nat.mul_add] at hmul
  have hlhs_eq : A % 2 ^ (j + 1) + B % 2 ^ (j + 1) + cin.toNat = (Rj + 2 ^ j * r.toNat) + 2 ^ (j + 1) * c'.toNat := by
    have h1 : A % 2 ^ (j + 1) + B % 2 ^ (j + 1) + cin.toNat =
        Rj + 2 ^ j * (A.testBit j).toNat + 2 ^ j * (B.testBit j).toNat + 2 ^ j * (addCarryBit cin A B j).toNat := by
      rw [ha, hb]; omega
    rw [h1, Nat.add_assoc Rj, Nat.add_assoc Rj, hmul, ← Nat.add_assoc Rj,
      ← Nat.mul_assoc (2 ^ j) 2 c'.toNat, ← Nat.pow_succ]
  have hRj_lt : Rj < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have hsmall : Rj + 2 ^ j * r.toNat < 2 ^ (j + 1) := by
    have hrl : r.toNat ≤ 1 := by cases r <;> simp
    have : 2 ^ j * r.toNat ≤ 2 ^ j := Nat.le_trans (Nat.mul_le_mul_left _ hrl) (Nat.le_of_eq (Nat.mul_one _))
    rw [Nat.pow_succ]; omega
  have htot : A + B + cin.toNat =
      (Rj + 2 ^ j * r.toNat) + 2 ^ (j + 1) * (A / 2 ^ (j + 1) + B / 2 ^ (j + 1) + c'.toNat) := by
    have hsum : A + B + cin.toNat = (A % 2 ^ (j + 1) + B % 2 ^ (j + 1) + cin.toNat) +
        2 ^ (j + 1) * (A / 2 ^ (j + 1) + B / 2 ^ (j + 1)) := by
      conv_lhs => rw [(Nat.div_add_mod A (2 ^ (j + 1))).symm, (Nat.div_add_mod B (2 ^ (j + 1))).symm]
      rw [Nat.mul_add]; omega
    rw [hsum, hlhs_eq, Nat.add_assoc, ← Nat.mul_add, Nat.add_assoc, Nat.add_comm c'.toNat, ← Nat.add_assoc]
  have hmod : (A + B + cin.toNat) % 2 ^ (j + 1) = Rj + 2 ^ j * r.toNat := by
    rw [htot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
  exact ⟨hmod, by rw [hlhs_eq, ← hmod]⟩

private theorem addCarry_invariant (cin : Bool) (A B : Nat) :
    ∀ j : Nat,
      A % 2 ^ j + B % 2 ^ j + cin.toNat =
        (A + B + cin.toNat) % 2 ^ j + 2 ^ j * (addCarryBit cin A B j).toNat
  | 0 => by simp [addCarryBit, Nat.mod_one]
  | j + 1 => (addCarry_step_eq cin A B j (addCarry_invariant cin A B j)).2

/-- Bit `j` of `A + B + cin.toNat` equals `A.testBit j ⊕ B.testBit j ⊕ addCarryBit cin A B j`. -/
theorem testBit_addWithCarry_low (cin : Bool) (A B j : Nat) :
    (A + B + cin.toNat).testBit j =
      xor (xor (A.testBit j) (B.testBit j)) (addCarryBit cin A B j) := by
  have hstep := (addCarry_step_eq cin A B j (addCarry_invariant cin A B j)).1
  rw [mod_pow_succ] at hstep
  have hmul : 2 ^ j * ((A + B + cin.toNat).testBit j).toNat =
      2 ^ j * (xor (xor (A.testBit j) (B.testBit j)) (addCarryBit cin A B j)).toNat := by omega
  exact bool_eq_of_toNat_eq (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) hmul)

/-- When `A < 2 ^ w` and `B < 2 ^ w`, bit `w` of `A + B + cin.toNat` is `addCarryBit cin A B w`. -/
theorem testBit_addWithCarry_top (cin : Bool) {w A B : Nat} (hA : A < 2 ^ w) (hB : B < 2 ^ w) :
    (A + B + cin.toNat).testBit w = addCarryBit cin A B w := by
  have hinv := addCarry_invariant cin A B w
  rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hinv
  have hlt : A + B + cin.toNat < 2 ^ (w + 1) := by
    have hcin : cin.toNat ≤ 1 := by cases cin <;> simp
    rw [Nat.pow_succ]; omega
  have hpow := mod_pow_succ (A + B + cin.toNat) w
  rw [Nat.mod_eq_of_lt hlt] at hpow
  have hmul : 2 ^ w * ((A + B + cin.toNat).testBit w).toNat =
      2 ^ w * (addCarryBit cin A B w).toNat := by omega
  exact bool_eq_of_toNat_eq (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w) hmul)

private def addWithCarryInTC0Body (cin : Bool) (w : Nat) : TC0MultiCircuit :=
  let st0 := inputTC0Layer (2 * w)
  let gGates := (List.range w).map fun j => TC0GateOp.ltf [j, w + j] [1, 1] 2
  let pGates := (List.range w).map fun j => TC0GateOp.ltf [j, w + j] [1, 1] 1
  let st1 := appendLTFLayer st0 (gGates ++ pGates)
  let xGates := (List.range w).map fun j => TC0GateOp.ltf [3 * w + j, 2 * w + j] [1, -1] 1
  let termGate (j k : Nat) : TC0GateOp :=
    if k < j then
      TC0GateOp.ltf ((2 * w + k) :: (List.range (j - 1 - k)).map (fun t => 3 * w + k + 1 + t))
        (List.replicate (j - k) 1) (j - k : Nat)
    else TC0GateOp.ltf [] [] 1
  let termGates := (List.range (w + 1)).flatMap fun j => (List.range w).map (termGate j)
  let cinGates := (List.range (w + 1)).map fun j =>
    if cin then TC0GateOp.ltf ((List.range j).map (3 * w + ·)) (List.replicate j 1) (j : Nat)
    else TC0GateOp.ltf [] [] 1
  let st2 := appendLTFLayer st1.1 (xGates ++ termGates ++ cinGates)
  let t0 := 5 * w
  let cin0 := t0 + (w + 1) * w
  let cGates := (List.range (w + 1)).map fun j =>
    TC0GateOp.ltf ((List.range w).map (fun k => t0 + j * w + k) ++ [cin0 + j])
      (List.replicate (w + 1) 1) 1
  let st3 := appendLTFLayer st2.1 cGates
  let x0 := 4 * w
  let c0 := st2.1.length
  let d4_0 := st3.1.length
  let xncGates := (List.range w).map fun j => TC0GateOp.ltf [x0 + j, c0 + j] [1, -1] 1
  let cnxGates := (List.range w).map fun j => TC0GateOp.ltf [c0 + j, x0 + j] [1, -1] 1
  let st4 := appendLTFLayer st3.1 (xncGates ++ cnxGates)
  let sumGates := (List.range w).map fun j => TC0GateOp.ltf [d4_0 + j, d4_0 + w + j] [1, 1] 1
  let st5 := appendLTFLayer st4.1 sumGates
  { varCount := 2 * w, gates := st5.1, outputs := st5.2 ++ [c0 + w] }

/-- Constant-depth `TC^0` carry-lookahead adder computing `w + 1` bits of `A + B + cin.toNat`
from `w`-bit inputs `A` and `B` (`depth ≤ 5`, size `≤ (w + 5)^2`, max weight `≤ 1`). -/
def addWithCarryInTC0 (cin : Bool) (w : Nat) : TC0MultiCircuit :=
  if w = 0 then { varCount := 0, gates := [.const cin], outputs := [0] }
  else addWithCarryInTC0Body cin w

private theorem addWithCarryIn_size_eq (w : Nat) :
    (5 * w + (w + 1) * w + (w + 1)) + (w + 1) + 2 * w + w = w * w + 11 * w + 2 := by
  have h : (w + 1) * w = w * w + w := by rw [Nat.add_mul, Nat.one_mul]
  rw [h]
  calc 5 * w + (w * w + w) + (w + 1) + (w + 1) + 2 * w + w
      = w * w + (5 * w + w + w + w + 2 * w + w) + (1 + 1) := by ac_rfl
    _ = w * w + 11 * w + 2 := by
        have hsum : 5 * w + w + w + w + 2 * w + w = 11 * w := by omega
        rw [hsum]

private theorem take_drop_len_two_mul (x : Word) (w : Nat) (hx : x.length = 2 * w) :
    (x.take w).length = w ∧ (x.drop w).length = w := by
  rw [List.length_take, List.length_drop, hx]; exact ⟨Nat.min_eq_left (by omega), by omega⟩

/-- Full semantic, structural, depth (`≤ 5`), size (`≤ (w + 6)^2`), and weight (`≤ 1`) specification
of `addWithCarryInTC0 cin w`. -/
theorem addWithCarryInTC0_spec (cin : Bool) (w : Nat) :
    (addWithCarryInTC0 cin w).WellFormed ∧
    (addWithCarryInTC0 cin w).varCount = 2 * w ∧
    (addWithCarryInTC0 cin w).outputs.length = w + 1 ∧
    (addWithCarryInTC0 cin w).depth ≤ 5 ∧
    (addWithCarryInTC0 cin w).gates.length ≤ (w + 6) ^ 2 ∧
    (addWithCarryInTC0 cin w).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = 2 * w →
      (addWithCarryInTC0 cin w).eval x =
        natToBits (w + 1) (bitsToNat (x.take w) + bitsToNat (x.drop w) + cin.toNat) := by
  by_cases hw : w = 0
  · subst hw
    have heq : addWithCarryInTC0 cin 0 =
        ({ varCount := 0, gates := [.const cin], outputs := [0] } : TC0MultiCircuit) := rfl
    rw [heq]; refine ⟨⟨fun o ho => by simp only [List.mem_singleton] at ho; rw [ho]; simp,
        fun i => by fin_cases i; simp [TC0GateOp.valid]⟩, rfl, rfl,
      by simp [TC0MultiCircuit.depth, tc0Depths, tc0GateDepth], by simp,
      by simp [TC0MultiCircuit.maxAbsWeight], fun x hx => ?_⟩
    have hx0 : x = [] := List.length_eq_zero_iff.mp hx; subst hx0; cases cin <;> decide
  · have heq : addWithCarryInTC0 cin w = addWithCarryInTC0Body cin w := by simp only [addWithCarryInTC0, hw, ↓reduceIte]
    rw [heq]; dsimp only [addWithCarryInTC0Body]
    set st0 := inputTC0Layer (2 * w)
    set gGates := (List.range w).map fun j => TC0GateOp.ltf [j, w + j] [1, 1] 2
    set pGates := (List.range w).map fun j => TC0GateOp.ltf [j, w + j] [1, 1] 1
    set st1 := appendLTFLayer st0 (gGates ++ pGates)
    set xGates := (List.range w).map fun j => TC0GateOp.ltf [3 * w + j, 2 * w + j] [1, -1] 1
    let termGate (j k : Nat) : TC0GateOp := if k < j then TC0GateOp.ltf ((2 * w + k) ::
      (List.range (j - 1 - k)).map fun t => 3 * w + k + 1 + t) (List.replicate (j - k) 1) (j - k : Nat)
      else TC0GateOp.ltf [] [] 1
    set termGates := (List.range (w + 1)).flatMap fun j => (List.range w).map (termGate j)
    set cinGates := (List.range (w + 1)).map fun j =>
      if cin then TC0GateOp.ltf ((List.range j).map (3 * w + ·)) (List.replicate j 1) (j : Nat)
      else TC0GateOp.ltf [] [] 1
    set l2Gates := xGates ++ termGates ++ cinGates
    set st2 := appendLTFLayer st1.1 l2Gates; set t0 := 5 * w; set cin0 := t0 + (w + 1) * w
    set cGates := (List.range (w + 1)).map fun j =>
      TC0GateOp.ltf ((List.range w).map (fun k => t0 + j * w + k) ++ [cin0 + j]) (List.replicate (w + 1) 1) 1
    set st3 := appendLTFLayer st2.1 cGates; set x0 := 4 * w; set c0 := st2.1.length; set d4_0 := st3.1.length
    set xncGates := (List.range w).map fun j => TC0GateOp.ltf [x0 + j, c0 + j] [1, -1] 1
    set cnxGates := (List.range w).map fun j => TC0GateOp.ltf [c0 + j, x0 + j] [1, -1] 1
    set st4 := appendLTFLayer st3.1 (xncGates ++ cnxGates)
    set sumGates := (List.range w).map fun j => TC0GateOp.ltf [d4_0 + j, d4_0 + w + j] [1, 1] 1
    set st5 := appendLTFLayer st4.1 sumGates
    have ⟨hgLen, hpLen, hxLen⟩ : gGates.length = w ∧ pGates.length = w ∧ xGates.length = w :=
      ⟨by simp [gGates], by simp [pGates], by simp [xGates]⟩
    have hterm_flat := list_flatMap_range_getElem? w (fun j => (List.range w).map (termGate j)) (w + 1)
      (fun _ _ => by simp)
    have htLen : termGates.length = (w + 1) * w := hterm_flat.1
    have hcinLen : cinGates.length = w + 1 := by simp [cinGates]
    have hl2Len : l2Gates.length = w + (w + 1) * w + (w + 1) := by simp [l2Gates, hxLen, htLen, hcinLen]; omega
    have ⟨hcLen, hxncLen, hcnxLen, hsumLen⟩ :
        cGates.length = w + 1 ∧ xncGates.length = w ∧ cnxGates.length = w ∧ sumGates.length = w :=
      ⟨by simp [cGates], by simp [xncGates], by simp [cnxGates], by simp [sumGates]⟩
    have h0 := inputTC0Layer_spec (2 * w)
    have h0_wt : ({ varCount := 2 * w, gates := st0, outputs := [] } : TC0MultiCircuit).maxAbsWeight ≤ 1 := by
      rw [h0.2.2.2.2.1]; exact Nat.zero_le 1
    obtain ⟨h1_len, _, _, h1_val, h1_D, h1_wt, h1_ev⟩ := appendLTFLayer_step (2 * w) 0 1 1 st0
      (gGates ++ pGates) h0.2.1 h0.2.2.1 h0_wt fun g hg => by
        rcases List.mem_append.mp hg with hgm | hpm <;> rcases List.mem_map.mp ‹_› with ⟨j, hj, rfl⟩ <;>
        · rw [List.mem_range] at hj; refine ⟨[j, w + j], [1, 1], _, rfl, rfl, fun s hs => ?_, fun wt hwt => ?_⟩ <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at *
          · rw [h0.1]; rcases hs with rfl | rfl <;> omega
          · rcases hwt with rfl | rfl <;> decide
    have h1_len' : st1.1.length = 4 * w := by rw [h1_len, h0.1, List.length_append, hgLen, hpLen]; omega
    obtain ⟨h2_len, _, _, h2_val, h2_D, h2_wt, h2_ev⟩ := appendLTFLayer_step (2 * w) 1 1 1 st1.1
      l2Gates h1_val h1_D (le_trans h1_wt (by decide)) fun g hg => by
        rcases List.mem_append.mp hg with h12 | hcm
        · rcases List.mem_append.mp h12 with hxm | htm
          · rcases List.mem_map.mp hxm with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            refine ⟨_, _, _, rfl, rfl, fun s hs => ?_, fun wt hwt => ?_⟩ <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at *
            · rw [h1_len']; rcases hs with rfl | rfl <;> omega
            · rcases hwt with rfl | rfl <;> decide
          · rcases List.mem_flatMap.mp htm with ⟨j, hj, hjm⟩; rcases List.mem_map.mp hjm with ⟨k, hk, rfl⟩
            rw [List.mem_range] at hj hk; dsimp only [termGate]; split_ifs with hkj
            · refine ⟨_, _, _, rfl, by simp; omega, fun s hs => ?_,
                  fun wt hwt => by rcases List.mem_replicate.mp hwt with ⟨_, rfl⟩; decide⟩
              rw [h1_len']; rcases List.mem_cons.mp hs with rfl | hs'
              · omega
              · rcases List.mem_map.mp hs' with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht; omega
            · refine ⟨[], [], 1, rfl, rfl, ?_, ?_⟩ <;> intro _ h <;> cases h
        · rcases List.mem_map.mp hcm with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; by_cases hcin : cin = true
          · subst hcin; refine ⟨_, _, _, rfl, by simp, fun s hs => ?_,
                fun wt hwt => by rcases List.mem_replicate.mp hwt with ⟨_, rfl⟩; decide⟩
            rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; rw [h1_len']; omega
          · have hcinF : cin = false := Bool.eq_false_iff.mpr hcin
            subst hcinF; refine ⟨[], [], 1, rfl, rfl, ?_, ?_⟩ <;> intro _ h <;> cases h
    have hc0_eq : c0 = t0 + (w + 1) * w + (w + 1) := by
      dsimp only [c0]; rw [h2_len, h1_len', hl2Len, show t0 = 5 * w from rfl]; omega
    have htm_lt2 : ∀ j < w + 1, ∀ k < w, t0 + j * w + k < st2.1.length := fun j hj k hk => by
      change t0 + j * w + k < c0; rw [hc0_eq]
      have hjk : j * w + k < (w + 1) * w :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (j * w)) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hj)
      omega
    have hcin_lt2 : ∀ j < w + 1, cin0 + j < st2.1.length := fun j hj => by
      change cin0 + j < c0; rw [hc0_eq, show cin0 = t0 + (w + 1) * w from rfl]; omega
    obtain ⟨h3_len, _, _, h3_val, h3_D, h3_wt, h3_ev⟩ := appendLTFLayer_step (2 * w) 2 1 1 st2.1 cGates
      h2_val h2_D (le_trans h2_wt (by decide)) fun g hg => by
        rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
        refine ⟨_, _, _, rfl, by simp, fun s hs => ?_,
          fun wt hwt => by rcases List.mem_replicate.mp hwt with ⟨_, rfl⟩; decide⟩
        rcases List.mem_append.mp hs with htm | hcm
        · rcases List.mem_map.mp htm with ⟨k, hk, rfl⟩; exact htm_lt2 j hj k (List.mem_range.mp hk)
        · rw [List.mem_singleton] at hcm; subst hcm; exact hcin_lt2 j hj
    have hst3_len : st3.1.length = c0 + (w + 1) := by rw [h3_len, hcLen]
    have hx0_lt3 : ∀ j < w, x0 + j < st3.1.length := fun j hj => by
      rw [hst3_len, show x0 = 4 * w from rfl, hc0_eq, show t0 = 5 * w from rfl]; omega
    have hc0_lt3 : ∀ j < w, c0 + j < st3.1.length := fun j hj => by rw [hst3_len]; omega
    obtain ⟨h4_len, _, _, h4_val, h4_D, h4_wt, h4_ev⟩ := appendLTFLayer_step (2 * w) 3 1 1 st3.1
      (xncGates ++ cnxGates) h3_val h3_D (le_trans h3_wt (by decide)) fun g hg => by
        rcases List.mem_append.mp hg with hm | hm <;> rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩ <;>
        · rw [List.mem_range] at hj; refine ⟨_, _, _, rfl, rfl, fun s hs => ?_, fun wt hwt => ?_⟩ <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at *
          · rcases hs with rfl | rfl <;> first | exact hx0_lt3 j hj | exact hc0_lt3 j hj
          · rcases hwt with rfl | rfl <;> decide
    have h4_len' : st4.1.length = d4_0 + 2 * w := by
      rw [h4_len, List.length_append, hxncLen, hcnxLen]; exact (by dsimp only [d4_0]; omega)
    have hd4_lt4 : ∀ j < w, d4_0 + j < st4.1.length := fun j hj => by rw [h4_len']; omega
    have hd4w_lt4 : ∀ j < w, d4_0 + w + j < st4.1.length := fun j hj => by rw [h4_len']; omega
    obtain ⟨h5_len, h5_olen, h5_o_lt, h5_val, h5_D, h5_wt, h5_ev⟩ := appendLTFLayer_step (2 * w) 4 1 1 st4.1
      sumGates h4_val h4_D (le_trans h4_wt (by decide)) fun g hg => by
        rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
        refine ⟨_, _, _, rfl, rfl, fun s hs => ?_, fun wt hwt => ?_⟩ <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at *
        · rcases hs with rfl | rfl <;> [exact hd4_lt4 j hj; exact hd4w_lt4 j hj]
        · rcases hwt with rfl | rfl <;> decide
    have hc_top_lt : c0 + w < st5.1.length := by
      rw [h5_len, hsumLen, h4_len', show d4_0 = st3.1.length from rfl, hst3_len]; omega
    have hwf_out : ∀ o ∈ st5.2 ++ [c0 + w], o < st5.1.length := fun o ho => by
      rcases List.mem_append.mp ho with hos | hoc
      · exact h5_o_lt o hos
      · rw [List.mem_singleton] at hoc; subst hoc; exact hc_top_lt
    have houtLen : (st5.2 ++ [c0 + w]).length = w + 1 := by rw [List.length_append, h5_olen, hsumLen]; simp
    have hsize : st5.1.length ≤ (w + 6) ^ 2 := by
      have htot : st5.1.length = w * w + 11 * w + 2 := by
        rw [h5_len, h4_len', hsumLen, show d4_0 = st3.1.length from rfl, hst3_len, hc0_eq, show t0 = 5 * w from rfl]
        exact addWithCarryIn_size_eq w
      have hsq : (w + 6) ^ 2 = w * w + 12 * w + 36 := by rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [htot, hsq]; exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right w (by decide)) _) (by decide)
    refine ⟨⟨hwf_out, h5_val⟩, rfl, houtLen, depth_le_of_mem_le st5.1 5 h5_D, hsize,
      by simpa [TC0MultiCircuit.maxAbsWeight] using le_trans h5_wt (by decide), fun x hx => ?_⟩
    set A := bitsToNat (x.take w); set B := bitsToNat (x.drop w)
    obtain ⟨hA_len, hB_len⟩ := take_drop_len_two_mul x w hx
    have hA_lt : A < 2 ^ w := by rw [← hA_len]; exact bitsToNat_lt _
    have hB_lt : B < 2 ^ w := by rw [← hB_len]; exact bitsToNat_lt _
    set v0 := tc0EvalGates x st0 []; set v1 := tc0EvalGates x st1.1 []; set v2 := tc0EvalGates x st2.1 []
    set v3 := tc0EvalGates x st3.1 []; set v4 := tc0EvalGates x st4.1 []; set v5 := tc0EvalGates x st5.1 []
    have hv0_bits : ∀ j < w, lookup v0 j = A.testBit j ∧ lookup v0 (w + j) = B.testBit j := fun j hj => by
      have hlk : ∀ i < 2 * w, lookup v0 i = lookup x i := fun i hi => by
        dsimp only [v0]; rw [h0.2.2.2.2.2 x, lookup_eq_getElem (by simp [hi])]; simp
      have hj2w : j < 2 * w := by rw [Nat.two_mul]; exact Nat.lt_add_right w hj
      have hwj2w : w + j < 2 * w := by rw [Nat.two_mul]; exact Nat.add_lt_add_left hj w
      rw [hlk j hj2w, hlk (w + j) hwj2w]; exact ⟨lookup_take_eq_testBit x w hj, lookup_drop_eq_testBit x w⟩
    obtain ⟨hv1_pre, hv1_new⟩ := h1_ev x
    have hv1_gp : ∀ j < w, lookup v1 (2 * w + j) = (A.testBit j && B.testBit j) ∧
        lookup v1 (3 * w + j) = (A.testBit j || B.testBit j) := fun j hj => by
      let gp := gGates ++ pGates
      have hgp_len : gp.length = 2 * w := by dsimp only [gp]; rw [List.length_append, hgLen, hpLen, ← Nat.two_mul]
      have hj_gp : j < gp.length := by rw [hgp_len, Nat.two_mul]; exact Nat.lt_add_right w hj
      have hwj_gp : w + j < gp.length := by rw [hgp_len, Nat.two_mul]; exact Nat.add_lt_add_left hj w
      have hge := hv1_new j hj_gp; have hpe := hv1_new (w + j) hwj_gp; rw [h0.1] at hge hpe
      have he1 : gp[j]'hj_gp = TC0GateOp.ltf [j, w + j] [1, 1] 2 := by
        dsimp only [gp]; rw [List.getElem_append_left (by rw [hgLen]; exact hj)]; simp [gGates]
      have he2 : gp[w + j]'hwj_gp = TC0GateOp.ltf [j, w + j] [1, 1] 1 := by
        dsimp only [gp]; rw [List.getElem_append_right (by rw [hgLen]; exact Nat.le_add_right w j)]
        simp [hgLen, pGates]
      rw [he1, eval_ltf2] at hge; rw [he2, eval_ltf2] at hpe
      rw [show 2 * w + (w + j) = 3 * w + j from by omega] at hpe
      change lookup v1 (2 * w + j) = decide (2 ≤ (if lookup v0 j = true then 1 else 0) +
          (if lookup v0 (w + j) = true then 1 else 0)) at hge
      change lookup v1 (3 * w + j) = decide (1 ≤ (if lookup v0 j = true then 1 else 0) +
          (if lookup v0 (w + j) = true then 1 else 0)) at hpe
      rw [(hv0_bits j hj).1, (hv0_bits j hj).2] at hge hpe
      exact ⟨by rw [hge]; cases A.testBit j <;> cases B.testBit j <;> rfl,
             by rw [hpe]; cases A.testBit j <;> cases B.testBit j <;> rfl⟩
    obtain ⟨hv2_pre, hv2_new⟩ := h2_ev x
    have hv2_x : ∀ j < w, lookup v2 (x0 + j) = xor (A.testBit j) (B.testBit j) := fun j hj => by
      have hj_l2 : j < l2Gates.length := by
        rw [hl2Len, Nat.add_assoc]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
      have hxe := hv2_new j hj_l2; rw [h1_len'] at hxe
      have he : l2Gates[j]'hj_l2 = TC0GateOp.ltf [3 * w + j, 2 * w + j] [1, -1] 1 := by
        dsimp only [l2Gates]
        rw [List.getElem_append_left
              (by rw [List.length_append, hxLen]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)),
            List.getElem_append_left (by rw [hxLen]; exact hj)]; simp [xGates]
      rw [he, eval_ltf2, (hv1_gp j hj).1, (hv1_gp j hj).2] at hxe
      change lookup v2 (x0 + j) = _ at hxe; rw [hxe]; cases A.testBit j <;> cases B.testBit j <;> rfl
    have hv2_term : ∀ j < w + 1, ∀ k < w,
        lookup v2 (t0 + j * w + k) = true ↔ k < j ∧ A.testBit k = true ∧ B.testBit k = true ∧
          ∀ i, k < i → i < j → (A.testBit i || B.testBit i) = true := fun j hj k hk => by
      have hjk_lt : j * w + k < (w + 1) * w :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hj)
      have hidx12 : w + (j * w + k) < (xGates ++ termGates).length := by
        rw [List.length_append, hxLen, htLen]; exact Nat.add_lt_add_left hjk_lt w
      have hidx_l2 : w + (j * w + k) < l2Gates.length := by
        rw [hl2Len]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjk_lt w) (Nat.le_add_right _ _)
      have hte := hv2_new (w + (j * w + k)) hidx_l2; rw [h1_len'] at hte
      rw [show 4 * w + (w + (j * w + k)) = t0 + j * w + k from by rw [show t0 = 5 * w from rfl]; omega] at hte
      have he : l2Gates[w + (j * w + k)]'hidx_l2 = termGate j k := by
        dsimp only [l2Gates]
        rw [List.getElem_append_left hidx12, List.getElem_append_right (by rw [hxLen]; exact Nat.le_add_right w _)]
        simp only [hxLen, Nat.add_sub_cancel_left]
        have hget := hterm_flat.2 j hj k hk; dsimp only at hget
        rw [List.getElem?_eq_getElem (by rw [htLen]; exact hjk_lt), List.getElem?_eq_getElem (by simp [hk]),
          Option.some.injEq] at hget
        rw [hget, List.getElem_map, List.getElem_range]
      rw [he] at hte; dsimp only [termGate] at hte; split_ifs at hte with hkj
      · rw [hte]; dsimp only [TC0GateOp.eval]; rw [decide_eq_true_eq]
        have hlen_src : ((2 * w + k) :: (List.range (j - 1 - k)).map fun t => 3 * w + k + 1 + t).length =
            j - k := by simp only [List.length_cons, List.length_map, List.length_range]; omega
        conv_lhs => rw [← hlen_src, ltfWireSum_replicate_one, intSum_ltf_all_eq_len]
        constructor
        · intro hall; refine ⟨hkj, ?_, ?_, fun i hik hij => ?_⟩
          · have hk1 := hall (2 * w + k) List.mem_cons_self; rw [(hv1_gp k hk).1, Bool.and_eq_true] at hk1; exact hk1.1
          · have hk1 := hall (2 * w + k) List.mem_cons_self; rw [(hv1_gp k hk).1, Bool.and_eq_true] at hk1; exact hk1.2
          · have hi1 := hall (3 * w + i) (List.mem_cons_of_mem _ (List.mem_map.mpr
                ⟨i - (k + 1), List.mem_range.mpr (by omega), by omega⟩))
            rw [(hv1_gp i (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj))).2] at hi1; exact hi1
        · rintro ⟨_, hak, hbk, hpi⟩ s hs; rcases List.mem_cons.mp hs with rfl | hs'
          · rw [(hv1_gp k hk).1, Bool.and_eq_true]; exact ⟨hak, hbk⟩
          · rcases List.mem_map.mp hs' with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
            have hlt_j : k + 1 + t < j := by omega
            rw [show 3 * w + k + 1 + t = 3 * w + (k + 1 + t) from by omega,
              (hv1_gp (k + 1 + t) (Nat.lt_of_lt_of_le hlt_j (Nat.le_of_lt_succ hj))).2]
            exact hpi (k + 1 + t) (by omega) hlt_j
      · rw [hte]; simp [TC0GateOp.eval, ltfWireSum, intSum]; exact fun h => absurd h hkj
    have hv2_cin : ∀ j < w + 1, lookup v2 (cin0 + j) = true ↔
        cin = true ∧ ∀ i < j, (A.testBit i || B.testBit i) = true := fun j hj => by
      have hidx_l2 : w + (w + 1) * w + j < l2Gates.length := by rw [hl2Len]; exact Nat.add_lt_add_left hj _
      have hce := hv2_new (w + (w + 1) * w + j) hidx_l2; rw [h1_len'] at hce
      rw [show 4 * w + (w + (w + 1) * w + j) = cin0 + j from by
        rw [show cin0 = t0 + (w + 1) * w from rfl, show t0 = 5 * w from rfl]; omega] at hce
      have he : l2Gates[w + (w + 1) * w + j]'hidx_l2 =
          if cin then TC0GateOp.ltf ((List.range j).map (3 * w + ·)) (List.replicate j 1) (j : Nat)
          else TC0GateOp.ltf [] [] 1 := by
        dsimp only [l2Gates]
        rw [List.getElem_append_right (by rw [List.length_append, hxLen, htLen]; exact Nat.le_add_right _ j)]
        simp only [List.length_append, hxLen, htLen, Nat.add_sub_cancel_left, cinGates,
          List.getElem_map, List.getElem_range]
      rw [he] at hce; by_cases hcin : cin = true
      · subst hcin; simp only [↓reduceIte, TC0GateOp.eval] at hce; rw [hce, decide_eq_true_eq]
        have hlen_src : ((List.range j).map (3 * w + ·)).length = j := by simp
        conv_lhs => arg 1; arg 1; rw [← hlen_src]
        conv_lhs => arg 2; arg 3; rw [← hlen_src]
        rw [ltfWireSum_replicate_one, intSum_ltf_all_eq_len]
        constructor
        · intro hall; refine ⟨rfl, fun i hi => ?_⟩
          rw [← (hv1_gp i (Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ hj))).2]
          exact hall _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
        · rintro ⟨_, hall⟩ s hs; rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
          rw [(hv1_gp i (Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ hj))).2]; exact hall i hi
      · have hcinF : cin = false := Bool.eq_false_iff.mpr hcin
        subst hcinF; simp [TC0GateOp.eval, ltfWireSum, intSum] at hce
        simp only [Bool.false_eq_true, false_and, iff_false, Bool.not_eq_true]; exact hce
    obtain ⟨hv3_pre, hv3_new⟩ := h3_ev x
    have hv3_x : ∀ j < w, lookup v3 (x0 + j) = xor (A.testBit j) (B.testBit j) := fun j hj => by
      have hx_lt2 : x0 + j < st2.1.length := by
        change x0 + j < c0; rw [show x0 = 4 * w from rfl, hc0_eq, show t0 = 5 * w from rfl]
        have h4w : 4 * w + j < 5 * w := by
          rw [show 5 * w = 4 * w + w from Nat.succ_mul 4 w]; exact Nat.add_lt_add_left hj _
        exact Nat.lt_of_lt_of_le h4w (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      rw [hv3_pre (x0 + j) hx_lt2]; exact hv2_x j hj
    have hv3_c : ∀ j < w + 1, lookup v3 (c0 + j) = addCarryBit cin A B j := fun j hj => by
      have hce := hv3_new j (by rw [hcLen]; exact hj)
      have he : cGates[j]'(by rw [hcLen]; exact hj) = TC0GateOp.ltf
          ((List.range w).map (fun k => t0 + j * w + k) ++ [cin0 + j]) (List.replicate (w + 1) 1) 1 := by
        simp [cGates]
      rw [he] at hce; apply Bool.eq_iff_iff.mpr; rw [hce]; dsimp only [TC0GateOp.eval]; rw [decide_eq_true_eq]
      have hlen_src : ((List.range w).map (fun k => t0 + j * w + k) ++ [cin0 + j]).length = w + 1 := by simp
      rw [← hlen_src, ltfWireSum_replicate_one, intSum_ltf_any_ge_one, addCarryBit_iff]
      constructor
      · rintro ⟨s, hs, hsv⟩; rcases List.mem_append.mp hs with htm | hcm
        · rcases List.mem_map.mp htm with ⟨k, hk, rfl⟩; rw [List.mem_range] at hk
          obtain ⟨hkj, hak, hbk, hpi⟩ := (hv2_term j hj k hk).mp hsv; exact Or.inl ⟨k, hkj, hak, hbk, hpi⟩
        · rw [List.mem_singleton] at hcm; subst hcm; exact Or.inr ((hv2_cin j hj).mp hsv)
      · rintro (⟨k, hkj, hak, hbk, hpi⟩ | ⟨hcin, hpi⟩)
        · have hk : k < w := Nat.lt_of_lt_of_le hkj (Nat.le_of_lt_succ hj)
          exact ⟨t0 + j * w + k, List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩),
            (hv2_term j hj k hk).mpr ⟨hkj, hak, hbk, hpi⟩⟩
        · exact ⟨cin0 + j, List.mem_append_right _ (List.mem_singleton.mpr rfl), (hv2_cin j hj).mpr ⟨hcin, hpi⟩⟩
    obtain ⟨hv4_pre, hv4_new⟩ := h4_ev x; obtain ⟨hv5_pre, hv5_new⟩ := h5_ev x
    have hv5_cw : lookup v5 (c0 + w) = addCarryBit cin A B w := by
      have hc_lt3 : c0 + w < st3.1.length := by rw [hst3_len]; exact Nat.add_lt_add_left (Nat.lt_succ_self w) c0
      have hc_lt4 : c0 + w < st4.1.length := by rw [h4_len']; exact Nat.lt_of_lt_of_le hc_lt3 (Nat.le_add_right _ _)
      rw [hv5_pre (c0 + w) hc_lt4, hv4_pre (c0 + w) hc_lt3, hv3_c w (Nat.lt_succ_self w)]
    have hv5_sum : ∀ j < w, lookup v5 (st5.2.getD j 0) = (A + B + cin.toNat).testBit j := fun j hj => by
      have hidx : st5.2.getD j 0 = st4.1.length + j :=
        getD_range_map_add st4.1.length sumGates.length j (by rw [hsumLen]; exact hj)
      have hse := hv5_new j (by rw [hsumLen]; exact hj); let xc := xncGates ++ cnxGates
      have hxc_len : xc.length = 2 * w := by dsimp only [xc]; rw [List.length_append, hxncLen, hcnxLen, ← Nat.two_mul]
      have hj_xc : j < xc.length := by rw [hxc_len, Nat.two_mul]; exact Nat.lt_add_right w hj
      have hwj_xc : w + j < xc.length := by rw [hxc_len, Nat.two_mul]; exact Nat.add_lt_add_left hj w
      have hxe := hv4_new j hj_xc; have hce := hv4_new (w + j) hwj_xc
      have hex : xc[j]'hj_xc = TC0GateOp.ltf [x0 + j, c0 + j] [1, -1] 1 := by
        dsimp only [xc]; rw [List.getElem_append_left (by rw [hxncLen]; exact hj)]; simp [xncGates]
      have hec : xc[w + j]'hwj_xc = TC0GateOp.ltf [c0 + j, x0 + j] [1, -1] 1 := by
        dsimp only [xc]; rw [List.getElem_append_right (by rw [hxncLen]; exact Nat.le_add_right w j)]
        simp [hxncLen, cnxGates]
      have hes : sumGates[j]'(by rw [hsumLen]; exact hj) =
          TC0GateOp.ltf [d4_0 + j, d4_0 + w + j] [1, 1] 1 := by simp [sumGates]
      rw [hex, eval_ltf2, hv3_x j hj, hv3_c j (Nat.lt_succ_of_lt hj)] at hxe
      rw [hec, eval_ltf2, hv3_x j hj, hv3_c j (Nat.lt_succ_of_lt hj)] at hce
      change lookup v4 (d4_0 + j) = _ at hxe
      rw [show st3.1.length + (w + j) = d4_0 + w + j from by rw [show d4_0 = st3.1.length from rfl, Nat.add_assoc]]
        at hce
      rw [hidx, hse, hes, eval_ltf2, hxe, hce, testBit_addWithCarry_low]
      cases xor (A.testBit j) (B.testBit j) <;> cases addCarryBit cin A B j <;> rfl
    apply eq_natToBits_of_lookup
    · dsimp only [TC0MultiCircuit.eval]; rw [List.length_map, houtLen]
    · intro j hj; have h5_len' : st5.2.length = w := by rw [h5_olen, hsumLen]
      dsimp only [TC0MultiCircuit.eval]
      rw [lookup_eq_getElem (by rw [List.length_map, houtLen]; exact hj), List.getElem_map]
      by_cases hjw : j < w
      · rw [List.getElem_append_left (by rw [h5_len']; exact hjw),
          ← List.getD_eq_getElem st5.2 0 (by rw [h5_len']; exact hjw)]; exact hv5_sum j hjw
      · have hjeq : j = w := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hjw)
        subst hjeq; rw [List.getElem_append_right (by rw [h5_len'])]
        simp only [show j - st5.2.length = 0 from by rw [h5_len']; exact Nat.sub_self j, List.getElem_singleton]
        change lookup v5 (c0 + j) = (A + B + cin.toNat).testBit j
        rw [hv5_cw, ← testBit_addWithCarry_top cin hA_lt hB_lt]

/-- Constant-depth `TC^0` unsigned binary adder (`addTwoTC0 w = addWithCarryInTC0 false w`). -/
def addTwoTC0 (w : Nat) : TC0MultiCircuit := addWithCarryInTC0 false w

/-- Full specification of `addTwoTC0 w`: depth `≤ 5`, size `≤ (w + 6)^2`, max weight `≤ 1`, and
evaluation equal to `natToBits (w + 1) (bitsToNat (x.take w) + bitsToNat (x.drop w))`. -/
theorem addTwoTC0_spec (w : Nat) :
    (addTwoTC0 w).WellFormed ∧ (addTwoTC0 w).varCount = 2 * w ∧ (addTwoTC0 w).outputs.length = w + 1 ∧
    (addTwoTC0 w).depth ≤ 5 ∧ (addTwoTC0 w).gates.length ≤ (w + 6) ^ 2 ∧ (addTwoTC0 w).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = 2 * w →
      (addTwoTC0 w).eval x = natToBits (w + 1) (bitsToNat (x.take w) + bitsToNat (x.drop w)) := by
  simpa [addTwoTC0] using addWithCarryInTC0_spec false w

/-- Bitwise complement shifts `bitsToNat` to `2 ^ bs.length - 1 - bitsToNat bs`. -/
theorem bitsToNat_map_not : ∀ bs : Word, bitsToNat (bs.map (!·)) = 2 ^ bs.length - 1 - bitsToNat bs
  | [] => by simp [bitsToNat]
  | b :: bs => by
      have ih := bitsToNat_map_not bs; have hlt : bitsToNat bs < 2 ^ bs.length := bitsToNat_lt bs
      simp only [List.map_cons, List.length_cons, bitsToNat, ih, Nat.pow_succ]; cases b <;> simp <;> omega

private theorem testBit_add_pow_two_low {w r j : Nat} (hj : j < w) : (2 ^ w + r).testBit j = r.testBit j := by
  have hw_eq : 2 ^ w = 2 ^ (j + 1) * 2 ^ (w - (j + 1)) := by rw [← Nat.pow_add]; congr 1; omega
  have hw_j : 2 ^ w = 2 ^ j * 2 ^ (w - j) := by rw [← Nat.pow_add]; congr 1; omega
  have hmod : (2 ^ w + r) % 2 ^ (j + 1) = r % 2 ^ (j + 1) := by rw [hw_eq, Nat.add_comm, Nat.add_mul_mod_self_left]
  have hr_eq : (2 ^ w + r) % 2 ^ j = r % 2 ^ j := by rw [hw_j, Nat.add_comm, Nat.add_mul_mod_self_left]
  have hm1 := mod_pow_succ (2 ^ w + r) j; have hm2 := mod_pow_succ r j; rw [hmod, hr_eq] at hm1
  exact bool_eq_of_toNat_eq (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) (by omega))

private theorem add_comp_testBit_top {w A B : Nat} (hA : A < 2 ^ w) (hB : B < 2 ^ w) :
    (A + (2 ^ w - 1 - B) + 1).testBit w = decide (B ≤ A) := by
  have hpow : 1 ≤ 2 ^ w := Nat.two_pow_pos w; set S := A + (2 ^ w - 1 - B) + 1
  by_cases hba : B ≤ A
  · have hS_eq : S = 2 ^ w + (A - B) := by dsimp only [S]; omega
    have hrem_lt : A - B < 2 ^ w := by omega
    have hS_lt : S < 2 ^ (w + 1) := by rw [hS_eq, Nat.pow_succ]; omega
    have hmod_low : S % 2 ^ w = A - B := by
      rw [hS_eq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hrem_lt]
    have hm := mod_pow_succ S w; rw [Nat.mod_eq_of_lt hS_lt, hmod_low] at hm
    conv_lhs at hm => rw [hS_eq, Nat.add_comm (2 ^ w) (A - B)]
    have hm' : (A - B) + 2 ^ w * (S.testBit w).toNat = (A - B) + 2 ^ w * 1 := by rw [Nat.mul_one]; exact hm.symm
    have htb : S.testBit w = true :=
      bool_eq_of_toNat_eq (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w) (Nat.add_left_cancel hm'))
    rw [htb, decide_eq_true hba]
  · have hS_lt : S < 2 ^ w := by dsimp only [S]; omega
    have hS_lt1 : S < 2 ^ (w + 1) := lt_of_lt_of_le hS_lt (by rw [Nat.pow_succ]; omega)
    have hm := mod_pow_succ S w; rw [Nat.mod_eq_of_lt hS_lt1, Nat.mod_eq_of_lt hS_lt] at hm
    have hmul : 2 ^ w * (S.testBit w).toNat = 2 ^ w * 0 := by omega
    have htb : S.testBit w = false := bool_eq_of_toNat_eq (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w) hmul)
    rw [htb]; symm; exact decide_eq_false hba

private def subTC0Body (w : Nat) : TC0MultiCircuit :=
  let st0 := inputTC0Layer (2 * w)
  let negB := appendNegLayer st0 ((List.range w).map (w + ·))
  let addRes := appendTC0Subcircuit negB.1 (addWithCarryInTC0 true w)
    (fun j => if j < w then .wire j else .wire (2 * w + (j - w)))
  let cOut := addRes.2.getD w 0
  let outGates := (List.range w).map fun j =>
    TC0GateOp.ltf [cOut, addRes.2.getD j 0] [1, 1] 2
  let stOut := appendLTFLayer addRes.1 outGates
  { varCount := 2 * w, gates := stOut.1, outputs := stOut.2 }

/-- Constant-depth `TC^0` saturating unsigned binary subtractor computing `w` bits of
`bitsToNat (x.take w) - bitsToNat (x.drop w)` (`depth ≤ 6`, size `≤ (w + 9)^2`, weight `≤ 1`). -/
def subTC0 (w : Nat) : TC0MultiCircuit :=
  if w = 0 then { varCount := 0, gates := [], outputs := [] } else subTC0Body w

/-- Full specification of `subTC0 w`: depth `≤ 6`, size `≤ (w + 9)^2`, max weight `≤ 1`, and
evaluation equal to `natToBits w (bitsToNat (x.take w) - bitsToNat (x.drop w))`. -/
theorem subTC0_spec (w : Nat) :
    (subTC0 w).WellFormed ∧
    (subTC0 w).varCount = 2 * w ∧
    (subTC0 w).outputs.length = w ∧
    (subTC0 w).depth ≤ 6 ∧
    (subTC0 w).gates.length ≤ (w + 9) ^ 2 ∧
    (subTC0 w).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = 2 * w →
      (subTC0 w).eval x = natToBits w (bitsToNat (x.take w) - bitsToNat (x.drop w)) := by
  by_cases hw : w = 0
  · subst hw; simp [subTC0, TC0MultiCircuit.WellFormed, TC0MultiCircuit.depth, tc0Depths,
      TC0MultiCircuit.maxAbsWeight, TC0MultiCircuit.eval, natToBits]
  · rw [show subTC0 w = subTC0Body w by simp only [subTC0, hw, ↓reduceIte]]; dsimp only [subTC0Body]
    set st0 := inputTC0Layer (2 * w); set wiresB := (List.range w).map (w + ·)
    set negB := appendNegLayer st0 wiresB
    set inp : Nat → WireSrc := fun j => if j < w then .wire j else .wire (2 * w + (j - w))
    set addC := addWithCarryInTC0 true w; set addRes := appendTC0Subcircuit negB.1 addC inp
    set cOut := addRes.2.getD w 0
    set outGates := (List.range w).map fun j => TC0GateOp.ltf [cOut, addRes.2.getD j 0] [1, 1] 2
    set stOut := appendLTFLayer addRes.1 outGates
    have h0 := inputTC0Layer_spec (2 * w)
    have h0_wt : ({ varCount := 2 * w, gates := st0, outputs := [] } : TC0MultiCircuit).maxAbsWeight ≤ 1 := by
      rw [h0.2.2.2.2.1]; exact Nat.zero_le 1
    have hneg := appendNegLayer_spec (2 * w) 0 0 1 st0 wiresB h0.2.1 h0.2.2.1 h0_wt fun u hu => by
      rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
      exact ⟨by rw [h0.1]; omega, tc0Depths_getD_le_of_mem_le st0 0 h0.2.2.1 (w + j)⟩
    have hneg_len : negB.1.length = 3 * w := by rw [hneg.1, h0.1, List.length_map, List.length_range]; omega
    have hneg_wt : ({ varCount := 2 * w, gates := negB.1, outputs := [] } : TC0MultiCircuit).maxAbsWeight ≤ 1 := by
      simpa [TC0MultiCircuit.maxAbsWeight] using hneg.2.2.2.2.2.2.1
    have hadd_spec := addWithCarryInTC0_spec true w
    have hinp_val : ∀ j < addC.varCount, WireSrc.valid (2 * w) negB.1.length (inp j) := fun j hj => by
      rw [hadd_spec.2.1] at hj; dsimp only [inp]; split_ifs <;> dsimp only [WireSrc.valid] <;> rw [hneg_len] <;> omega
    have hinp_wire : ∀ j < addC.varCount, match inp j with | .wire u => u < negB.1.length | _ => True := fun j hj => by
      rw [hadd_spec.2.1] at hj; dsimp only [inp]; split_ifs <;> dsimp only <;> rw [hneg_len] <;> omega
    have hadd_val := appendTC0Subcircuit_valid (2 * w) negB.1 addC inp hneg.2.2.1 hadd_spec.1 hinp_val
    have hadd_ev := appendTC0Subcircuit_eval negB.1 addC inp hadd_spec.1 hinp_wire
    have hadd_dp := appendTC0Subcircuit_depths negB.1.length 0 5 negB.1 addC inp (Nat.le_refl _)
      (fun u _ => tc0Depths_getD_le_of_mem_le negB.1 0 (by simpa using hneg.2.2.2.1) u)
      (fun d hd => Nat.le_trans (by simpa using hneg.2.2.2.1 d hd) (Nat.zero_le 5))
      (by simpa using hadd_spec.2.2.2.1) hinp_wire
    have hadd_bd := appendTC0Subcircuit_bounds negB.1 addC inp
    have hadd_wt : ({ varCount := 2 * w, gates := addRes.1, outputs := [] } : TC0MultiCircuit).maxAbsWeight ≤ 1 := by
      have hm := hadd_bd.1; simp only [TC0MultiCircuit.maxAbsWeight] at hm hneg_wt ⊢
      rw [hm]; exact max_le hneg_wt hadd_spec.2.2.2.2.2.1
    have hadd_outLen : addRes.2.length = w + 1 := by rw [hadd_val.2.2.2, hadd_spec.2.2.1]
    have hadd_mem_lt : ∀ k < w + 1, addRes.2.getD k 0 < addRes.1.length := fun k hk => by
      rw [List.getD_eq_getElem _ _ (by rw [hadd_outLen]; exact hk)]; exact hadd_val.1 _ (List.getElem_mem _)
    obtain ⟨hout_len, hout_olen, hout_o_lt, hout_val, hout_D, hout_wt, hout_ev⟩ := appendLTFLayer_step
      (2 * w) 5 1 1 addRes.1 outGates hadd_val.2.1 hadd_dp.2 hadd_wt fun g hg => by
        rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
        refine ⟨_, _, _, rfl, rfl, fun s hs => ?_, fun wt hwt => ?_⟩ <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at *
        · rcases hs with rfl | rfl <;> [exact hadd_mem_lt w (Nat.lt_succ_self w); exact hadd_mem_lt j (by omega)]
        · rcases hwt with rfl | rfl <;> decide
    have hsize : stOut.1.length ≤ (w + 9) ^ 2 := by
      have hl : stOut.1.length = 6 * w + addC.gates.length := by
        rw [hout_len, List.length_map, List.length_range, hadd_val.2.2.1, hneg_len, hadd_spec.2.1]; omega
      have hsq1 : (w + 6) ^ 2 = w * w + 12 * w + 36 := by rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hsq2 : (w + 9) ^ 2 = w * w + 18 * w + 81 := by rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hadd_le_sq : addC.gates.length ≤ w * w + 12 * w + 36 := by rw [← hsq1]; exact hadd_spec.2.2.2.2.1
      omega
    refine ⟨⟨hout_o_lt, hout_val⟩, rfl, by rw [hout_olen, List.length_map, List.length_range],
      depth_le_of_mem_le stOut.1 6 hout_D, hsize,
      by simpa [TC0MultiCircuit.maxAbsWeight] using le_trans hout_wt (by decide), fun x hx => ?_⟩
    set A := bitsToNat (x.take w); set B := bitsToNat (x.drop w)
    obtain ⟨hA_len, hB_len⟩ := take_drop_len_two_mul x w hx
    have hA_lt : A < 2 ^ w := by rw [← hA_len]; exact bitsToNat_lt _
    have hB_lt : B < 2 ^ w := by rw [← hB_len]; exact bitsToNat_lt _
    set v0 := tc0EvalGates x st0 []; set vNeg := tc0EvalGates x negB.1 []; set vAdd := tc0EvalGates x addRes.1 []
    have hv0_at : ∀ i < 2 * w, lookup v0 i = lookup x i := fun i hi => by
      dsimp only [v0]; rw [h0.2.2.2.2.2 x, lookup_eq_getElem (by simp [hi])]; simp
    have hneg_vals : ∀ j < w,
        lookup vNeg j = A.testBit j ∧ lookup vNeg (2 * w + j) = (2 ^ w - 1 - B).testBit j := fun j hj => by
      have hvneg := hneg.2.2.2.2.2.2.2 x
      have hneg_idx : negB.2.getD j 0 = 2 * w + j := by
        rw [show negB.2 = (List.range wiresB.length).map (st0.length + ·) from rfl, h0.1,
          getD_range_map_add _ _ _ (by simp [wiresB, hj])]
      have hneg_j := hvneg.2 j (by simp [wiresB, hj])
      rw [hneg_idx, show wiresB[j]'(by simp [wiresB, hj]) = w + j from by simp [wiresB]] at hneg_j
      have hcomp_b : (!B.testBit j) = (2 ^ w - 1 - B).testBit j := by
        rw [show B = bitsToNat (x.drop w) from rfl, show 2 ^ w - 1 - bitsToNat (x.drop w) =
            bitsToNat ((x.drop w).map (!·)) from by rw [bitsToNat_map_not, hB_len],
          testBit_bitsToNat, testBit_bitsToNat, lookup_eq_getElem (by rw [hB_len]; exact hj),
          lookup_eq_getElem (by rw [List.length_map, hB_len]; exact hj), List.getElem_map]
      rw [hvneg.1 j (by rw [h0.1]; omega), hv0_at j (by omega), lookup_take_eq_testBit x w hj, hneg_j,
        hv0_at (w + j) (by omega), lookup_drop_eq_testBit x w,
        show bitsToNat (x.take w) = A from rfl, show bitsToNat (x.drop w) = B from rfl, hcomp_b]; exact ⟨rfl, rfl⟩
    have hword_len : (evalWireSrcWord x vNeg addC.varCount inp).length = 2 * w := by
      rw [evalWireSrcWord, List.length_map, List.length_range]; exact hadd_spec.2.1
    have hadd_eval_eq : addC.eval (evalWireSrcWord x vNeg addC.varCount inp) =
        natToBits (w + 1) (A + (2 ^ w - 1 - B) + 1) := by
      rw [hadd_spec.2.2.2.2.2.2 _ hword_len]
      have hsrc_word : evalWireSrcWord x vNeg addC.varCount inp = natToBits w A ++ natToBits w (2 ^ w - 1 - B) := by
        apply List.ext_getElem
        · rw [hword_len, List.length_append, natToBits_length, natToBits_length]; omega
        · intro i hi1 _; rw [hword_len] at hi1; let ew := evalWireSrcWord x vNeg addC.varCount inp
          have hlk : lookup ew i = (inp i).eval x vNeg := by
            dsimp only [ew, evalWireSrcWord]
            rw [lookup_eq_getElem (by rw [List.length_map, List.length_range, hadd_spec.2.1]; exact hi1),
              List.getElem_map, List.getElem_range]
          rw [← lookup_eq_getElem (by rw [hword_len]; exact hi1), hlk]; dsimp only [inp]; by_cases hiw : i < w
          · simp only [hiw, ↓reduceIte, WireSrc.eval]
            rw [List.getElem_append_left (by rw [natToBits_length]; exact hiw), (hneg_vals i hiw).1]
            exact (getElem_natToBits w A i (by rw [natToBits_length]; exact hiw)).symm
          · simp only [show ¬ i < w from hiw, ↓reduceIte, WireSrc.eval]
            rw [List.getElem_append_right (by rw [natToBits_length]; omega)]
            simp only [natToBits_length]; rw [(hneg_vals (i - w) (by omega)).2]
            exact (getElem_natToBits w (2 ^ w - 1 - B) (i - w) (by rw [natToBits_length]; omega)).symm
      rw [hsrc_word, List.take_left' (natToBits_length w A), List.drop_left' (natToBits_length w A),
        bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_eq_of_lt hA_lt,
        Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; omega)]; rfl
    have hvadd_bit : ∀ k < w + 1, lookup vAdd (addRes.2.getD k 0) = (A + (2 ^ w - 1 - B) + 1).testBit k :=
        fun k hk => by
      let lhsL := addRes.2.map (lookup vAdd); let rhsL := natToBits (w + 1) (A + (2 ^ w - 1 - B) + 1)
      have hl : lhsL[k]'(by simp [lhsL, hadd_outLen, hk]) = rhsL[k]'(by simp [rhsL, natToBits_length, hk]) := by
        have hEq := (hadd_ev x).2; rw [hadd_eval_eq] at hEq; change lhsL = rhsL at hEq; congr 1
      rw [getElem_natToBits (w + 1) _ k (by simp [natToBits_length, hk])] at hl
      simp only [lhsL, List.getElem_map] at hl; rw [List.getD_eq_getElem _ _ (by rw [hadd_outLen]; exact hk)]; exact hl
    obtain ⟨_, hout_new⟩ := hout_ev x
    have houtLen : stOut.2.length = w := by rw [hout_olen, List.length_map, List.length_range]
    apply eq_natToBits_of_lookup
    · dsimp only [TC0MultiCircuit.eval]; rw [List.length_map, houtLen]
    · intro j hj; dsimp only [TC0MultiCircuit.eval]
      rw [lookup_eq_getElem (by rw [List.length_map, houtLen]; exact hj), List.getElem_map,
        ← List.getD_eq_getElem stOut.2 0 (by rw [houtLen]; exact hj),
        show stOut.2.getD j 0 = addRes.1.length + j from
          getD_range_map_add addRes.1.length outGates.length j (by simp [outGates, hj])]
      have hj_ev := hout_new j (by simp [outGates, hj])
      have hj_elem : outGates[j]'(by simp [outGates, hj]) = TC0GateOp.ltf [cOut, addRes.2.getD j 0] [1, 1] 2 := by
        simp [outGates]
      rw [hj_elem, eval_ltf2, hvadd_bit w (Nat.lt_succ_self w), add_comp_testBit_top hA_lt hB_lt,
        hvadd_bit j (Nat.lt_succ_of_lt hj)] at hj_ev
      rw [hj_ev]; by_cases hba : B ≤ A
      · rw [decide_eq_true hba, show A + (2 ^ w - 1 - B) + 1 = 2 ^ w + (A - B) from by
          have := Nat.two_pow_pos w; omega, testBit_add_pow_two_low hj]; cases (A - B).testBit j <;> rfl
      · rw [decide_eq_false hba, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hba), Nat.zero_testBit]
        cases (A + (2 ^ w - 1 - B) + 1).testBit j <;> rfl

-- Section 3: Iterated Addition (`iaddTC0`), Small-Prime Mod-Prod, & CRT Recon

private theorem natSum_append_s3 {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    natSum (l₁ ++ l₂) f = natSum l₁ f + natSum l₂ f := by
  induction l₁ with
  | nil => simp [natSum]
  | cons _ _ ih => simp only [List.cons_append, localNatSum_cons, ih, Nat.add_assoc]

private theorem intSum_append_s3 {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    intSum (l₁ ++ l₂) f = intSum l₁ f + intSum l₂ f := by
  induction l₁ with | nil => simp [intSum] | cons _ _ ih => simp only [List.cons_append, intSum_cons, ih, Int.add_assoc]

private theorem natSum_flatMap_s3 {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    natSum (l.flatMap g) f = natSum l fun a => natSum (g a) f := by
  induction l with | nil => rfl | cons a l ih => rw [List.flatMap_cons, natSum_append_s3, ih, localNatSum_cons]

private theorem natSum_map_s3 {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    natSum (l.map g) f = natSum l fun a => f (g a) := by
  induction l with | nil => rfl | cons a l ih => rw [List.map_cons, localNatSum_cons, localNatSum_cons, ih]

private theorem natSum_filter_s3 {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    natSum (l.filter p) f = natSum l fun a => if p a then f a else 0 := by
  induction l with | nil => rfl | cons a l ih =>
    by_cases hp : p a = true <;>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, localNatSum_cons, ih, Nat.zero_add]

private theorem natSum_range_add_s3 (a b : Nat) (f : Nat → Nat) :
    natSum (List.range (a + b)) f = natSum (List.range a) f + natSum (List.range b) fun i => f (a + i) := by
  induction b with | zero => simp [natSum] | succ b ih =>
    rw [Nat.add_succ, List.range_succ]; conv_rhs => rw [List.range_succ]
    rw [natSum_append_s3, natSum_append_s3, ih]; simp [natSum, Nat.add_assoc]

private theorem natSum_range_blocks (R K : Nat) (f : Nat → Nat) :
    natSum (List.range (R * K)) f = natSum (List.range R) fun r => natSum (List.range K) fun u => f (r * K + u) := by
  induction R with | zero => simp [natSum] | succ R ih =>
    rw [Nat.succ_mul, natSum_range_add_s3, ih, List.range_succ, natSum_append_s3]; simp [natSum]

private theorem natSum_range_congr {m : Nat} {f g : Nat → Nat} (h : ∀ i < m, f i = g i) :
    natSum (List.range m) f = natSum (List.range m) g := by
  induction m with | zero => rfl | succ m ih =>
    rw [List.range_succ, natSum_append_s3, natSum_append_s3, ih fun i hi => h i (Nat.lt_succ_of_lt hi)]
    simp [natSum, h m (Nat.lt_succ_self m)]

private theorem natSum_range_zero_of {m : Nat} {f : Nat → Nat} (hz : ∀ i < m, f i = 0) :
    natSum (List.range m) f = 0 := by
  induction m with | zero => rfl | succ m ih =>
    rw [List.range_succ, natSum_append_s3, ih fun i hi => hz i (Nat.lt_succ_of_lt hi)]
    simp [natSum, hz m (Nat.lt_succ_self m)]

private theorem natSum_range_comm (m n : Nat) (f : Nat → Nat → Nat) :
    natSum (List.range m) (fun i => natSum (List.range n) fun j => f i j) =
      natSum (List.range n) fun j => natSum (List.range m) fun i => f i j := by
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
      conv_lhs => rw [List.range_succ, natSum_append_s3, ih, show natSum [m]
        (fun i => natSum (List.range n) fun j => f i j) = natSum (List.range n) (fun j => f m j) from Nat.zero_add _]
      clear ih; induction n with
      | zero => simp [natSum]
      | succ n ih =>
          have hinner : natSum (List.range (m + 1)) (fun i => f i n) =
              natSum (List.range m) (fun i => f i n) + f m n := by
            rw [List.range_succ, natSum_append_s3]; exact congrArg (_ + ·) (Nat.zero_add _)
          rw [List.range_succ, natSum_append_s3, natSum_append_s3, natSum_append_s3]
          simp only [show ∀ (g : Nat → Nat), natSum [n] g = g n from fun _ => Nat.zero_add _]
          rw [hinner, ← ih]; omega

private theorem natSum_range_le {m : Nat} {f g : Nat → Nat} (h : ∀ i < m, f i ≤ g i) :
    natSum (List.range m) f ≤ natSum (List.range m) g := by
  induction m with | zero => exact Nat.le_refl 0 | succ m ih =>
    rw [List.range_succ, natSum_append_s3, natSum_append_s3]
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi); have h2 := h m (Nat.lt_succ_self m)
    rw [show natSum [m] f = f m from Nat.zero_add _, show natSum [m] g = g m from Nat.zero_add _]; omega

private theorem natSum_range_const (m c : Nat) : natSum (List.range m) (fun _ => c) = m * c := by
  induction m with | zero => simp [natSum] | succ m ih =>
    rw [List.range_succ, natSum_append_s3, ih, Nat.succ_mul]; exact congrArg (_ + ·) (Nat.zero_add _)

private theorem natSum_range_two_pow (K : Nat) : natSum (List.range K) (fun u => 2 ^ u) = 2 ^ K - 1 := by
  induction K with | zero => rfl | succ K ih =>
    rw [List.range_succ, natSum_append_s3, ih]; have := Nat.two_pow_pos K
    rw [show natSum [K] (fun u => 2 ^ u) = 2 ^ K from Nat.zero_add _, Nat.pow_succ]; omega

private theorem natSum_range_mul_const (m c : Nat) (f : Nat → Nat) :
    natSum (List.range m) (fun i => f i * c) = natSum (List.range m) f * c := by
  induction m with | zero => simp [natSum] | succ m ih =>
    rw [List.range_succ, natSum_append_s3, natSum_append_s3, ih]
    simp only [show ∀ (g : Nat → Nat), natSum [m] g = g m from fun _ => Nat.zero_add _, Nat.add_mul]

private theorem natSum_range_even_odd (R : Nat) (f : Nat → Nat) :
    natSum (List.range R) f =
      natSum (List.range ((R + 1) / 2)) (fun q => f (2 * q)) +
      natSum (List.range (R / 2)) fun q => f (2 * q + 1) := by
  induction R with | zero => simp [natSum] | succ R ih =>
    rw [List.range_succ, natSum_append_s3, ih, show natSum [R] f = f R from Nat.zero_add _]
    rcases Nat.even_or_odd R with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk
    · rw [show (k + k + 1 + 1) / 2 = k + 1 from by omega, show (k + k + 1) / 2 = k from by omega,
        show (k + k) / 2 = k from by omega, show k + 1 = Nat.succ k from rfl, List.range_succ, natSum_append_s3]
      rw [show natSum [k] (fun q => f (2 * q)) = f (2 * k) from Nat.zero_add _, Nat.two_mul]; omega
    · rw [show (2 * k + 1 + 1 + 1) / 2 = k + 1 from by omega, show (2 * k + 1 + 1) / 2 = k + 1 from by omega,
        show (2 * k + 1) / 2 = k from by omega, show k + 1 = Nat.succ k from rfl, List.range_succ,
        natSum_append_s3, natSum_append_s3]
      rw [show natSum [k] (fun q => f (2 * q + 1)) = f (2 * k + 1) from Nat.zero_add _]; omega

private theorem testBit_add_pow_mul_low {a b M p : Nat} (_ha : a < 2 ^ M) (hp : p < M) :
    (a + b * 2 ^ M).testBit p = a.testBit p := by
  have hpow : 2 ^ M = 2 ^ p * 2 ^ (M - p) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hp)]
  obtain ⟨k, hk⟩ : 2 ∣ 2 ^ (M - p) := by
    rw [show M - p = (M - p - 1) + 1 from by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hd : (a + b * 2 ^ M) / 2 ^ p = a / 2 ^ p + b * 2 ^ (M - p) := by
    rw [hpow, show b * (2 ^ p * 2 ^ (M - p)) = (b * 2 ^ (M - p)) * 2 ^ p from by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos p)]
  rw [hd, Nat.add_mod, show b * 2 ^ (M - p) = 2 * (b * k) from by rw [hk]; ring, Nat.mul_mod_right,
    Nat.add_zero, Nat.mod_mod]

private theorem testBit_add_pow_mul_high {a b M p : Nat} (ha : a < 2 ^ M) (hp : M ≤ p) :
    (a + b * 2 ^ M).testBit p = b.testBit (p - M) := by
  have hpow : 2 ^ p = 2 ^ M * 2 ^ (p - M) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hp]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem natSum_blocks_lt {Q M : Nat} {f : Nat → Nat} (hf : ∀ q < Q, f q < 2 ^ M) :
    natSum (List.range Q) (fun q => f q * 2 ^ (q * M)) < 2 ^ (Q * M) := by
  induction Q with | zero => simp [natSum] | succ Q ih =>
    rw [List.range_succ, natSum_append_s3]; have h1 := ih fun q hq => hf q (Nat.lt_succ_of_lt hq)
    have h2 := hf Q (Nat.lt_succ_self Q)
    rw [show natSum [Q] (fun q => f q * 2 ^ (q * M)) = f Q * 2 ^ (Q * M) from Nat.zero_add _, Nat.succ_mul, Nat.pow_add]
    have hle : (f Q + 1) * 2 ^ (Q * M) ≤ 2 ^ M * 2 ^ (Q * M) := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ M)] at hle; omega

private theorem testBit_natSum_blocks {Q M : Nat} {f : Nat → Nat} (hM : 0 < M)
    (hf : ∀ q < Q, f q < 2 ^ M) (p : Nat) :
    (natSum (List.range Q) fun q => f q * 2 ^ (q * M)).testBit p =
      if p / M < Q then (f (p / M)).testBit (p % M) else false := by
  induction Q generalizing p with | zero => simp [natSum] | succ Q ih =>
    rw [List.range_succ, natSum_append_s3,
      show natSum [Q] (fun q => f q * 2 ^ (q * M)) = f Q * 2 ^ (Q * M) from Nat.zero_add _]
    have hltQ := natSum_blocks_lt fun q hq => hf q (Nat.lt_succ_of_lt hq)
    by_cases hpQM : p < Q * M
    · rw [testBit_add_pow_mul_low hltQ hpQM, ih fun q hq => hf q (Nat.lt_succ_of_lt hq)]
      have hdiv : p / M < Q := (Nat.div_lt_iff_lt_mul hM).mpr hpQM; simp [hdiv, Nat.lt_succ_of_lt hdiv]
    · have hpge : Q * M ≤ p := Nat.le_of_not_lt hpQM; rw [testBit_add_pow_mul_high hltQ hpge]
      by_cases hpnext : p < (Q + 1) * M
      · have hdivQ : p / M = Q := by
          have := (Nat.le_div_iff_mul_le hM).mpr hpge; have := (Nat.div_lt_iff_lt_mul hM).mpr hpnext; omega
        have hmod : p - Q * M = p % M := by have := Nat.div_add_mod p M; rw [hdivQ, Nat.mul_comm] at this; omega
        simp [hdivQ, hmod]
      · have hge1 : (Q + 1) * M ≤ p := Nat.le_of_not_lt hpnext
        have hltf : f Q < 2 ^ (p - Q * M) := Nat.lt_of_lt_of_le (hf Q (Nat.lt_succ_self Q))
          (Nat.pow_le_pow_right (by omega) (by rw [Nat.succ_mul] at hge1; omega))
        simp [Nat.not_lt.mpr ((Nat.le_div_iff_mul_le hM).mpr hge1), Nat.testBit_eq_false_of_lt hltf]

private theorem ltfWireSum_repTerms (vals : Word) (terms : List (Nat × Nat)) :
    ltfWireSum vals (terms.flatMap fun p => List.replicate p.2 p.1)
      (List.replicate (terms.flatMap fun p => List.replicate p.2 p.1).length (1 : Int)) =
      ((natSum terms fun p => (lookup vals p.1).toNat * p.2 : Nat) : Int) := by
  rw [ltfWireSum_replicate_one]; induction terms with | nil => simp [intSum, natSum] | cons p rest ih =>
    rw [List.flatMap_cons, intSum_append_s3, ih, localNatSum_cons, Int.natCast_add]; congr 1
    induction p.2 with | zero => simp [intSum] | succ k ihk =>
      rw [List.replicate_succ, intSum_cons, ihk]
      by_cases hv : lookup vals p.1 = true
      · simp [hv]; omega
      · simp [hv]

private theorem natToBits_take_prefix (k w x : Nat) (hk : k ≤ w) :
    (natToBits w x).take k = natToBits k x := by
  apply List.ext_getElem; simp [natToBits_length, hk]
  intro i hi1 hi2; rw [List.getElem_take, getElem_natToBits w x i (by simp [natToBits_length] at hi1 ⊢; omega),
    getElem_natToBits k x i (by simpa [natToBits_length] using hi2)]

private theorem flatMap_range_getElem {α : Type} (stride : Nat) (f : Nat → List α) (m i j : Nat)
    (hf : ∀ r < m, (f r).length = stride) (hi : i < m) (hj : j < stride)
    (hidx : i * stride + j < ((List.range m).flatMap f).length) :
    let flat := (List.range m).flatMap f; let fi := f i
    flat[i * stride + j]'hidx = fi[j]'(by rw [hf i hi]; exact hj) := by
  have h := (list_flatMap_range_getElem? stride f m hf).2 i hi j hj; dsimp only at h
  rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem (by rw [hf i hi]; exact hj)] at h
  exact Option.some.inj h

/-- Appends parallel 3-layer unary threshold lookup tables (`[sum ≥ t]`, `[sum = t]`,
disjunctive predicates `preds`) onto `pre` with `maxAbsWeight ≤ 1` and depth `+3`. -/
def appendUnaryTables (pre : List TC0GateOp) (maxSum : Nat) (preds : List (Nat → Bool))
    (termLists : List (List (Nat × Nat))) : List TC0GateOp × List Nat :=
  let nT := termLists.length
  let stride := maxSum + 1
  let geGates := (List.range nT).flatMap fun r =>
    let srcs := (termLists.getD r []).flatMap fun p => List.replicate p.2 p.1
    (List.range stride).map fun t => TC0GateOp.ltf srcs (List.replicate srcs.length 1) (Int.ofNat t)
  let st1 := appendLTFLayer pre geGates
  let ge0 := pre.length
  let eqGates := (List.range nT).flatMap fun r =>
    (List.range stride).map fun t =>
      if t < maxSum then TC0GateOp.ltf [ge0 + r * stride + t, ge0 + r * stride + (t + 1)] [1, -1] 1
      else TC0GateOp.ltf [ge0 + r * stride + maxSum] [1] 1
  let st2 := appendLTFLayer st1.1 eqGates
  let eq0 := st1.1.length
  let outGates := (List.range nT).flatMap fun r =>
    (List.range preds.length).map fun b =>
      let srcs := ((List.range stride).filter (preds.getD b fun _ => false)).map fun t =>
        eq0 + r * stride + t
      TC0GateOp.ltf srcs (List.replicate srcs.length 1) 1
  appendLTFLayer st2.1 outGates

/-- Structural, weight (`≤ max W_pre 1`), depth (`+3`), and semantic specification for `appendUnaryTables`. -/
theorem appendUnaryTables_spec (totalVars D W_pre : Nat) (pre : List TC0GateOp) (maxSum : Nat)
    (preds : List (Nat → Bool)) (termLists : List (List (Nat × Nat)))
    (hpre_val : ∀ i : Fin pre.length, (pre[i.val]).valid totalVars i.val = true)
    (hpre_D : ∀ d ∈ tc0Depths pre, d ≤ D)
    (hpre_wt : (TC0MultiCircuit.mk totalVars pre []).maxAbsWeight ≤ W_pre)
    (hterms : ∀ r < termLists.length, ∀ p ∈ termLists.getD r [], p.1 < pre.length) :
    let res := appendUnaryTables pre maxSum preds termLists
    res.1.length = pre.length + termLists.length * (2 * (maxSum + 1) + preds.length) ∧
    res.2.length = termLists.length * preds.length ∧
    (∀ o ∈ res.2, o < res.1.length) ∧
    (∀ i : Fin res.1.length, (res.1[i.val]).valid totalVars i.val = true) ∧
    (∀ d ∈ tc0Depths res.1, d ≤ D + 3) ∧
    (TC0MultiCircuit.mk totalVars res.1 []).maxAbsWeight ≤ max W_pre 1 ∧
    ∀ x : Word,
      let v0 := tc0EvalGates x pre []
      let v3 := tc0EvalGates x res.1 []
      (∀ s < pre.length, lookup v3 s = lookup v0 s) ∧
      ∀ r < termLists.length,
        natSum (termLists.getD r []) (fun p => (lookup v0 p.1).toNat * p.2) ≤ maxSum →
        ∀ b < preds.length,
          lookup v3 (res.2.getD (r * preds.length + b) 0) =
            (preds.getD b fun _ => false)
              (natSum (termLists.getD r []) fun p => (lookup v0 p.1).toNat * p.2) := by
  dsimp only [appendUnaryTables]
  set nT := termLists.length; set nP := preds.length; set stride := maxSum + 1
  let repW := fun r => (termLists.getD r []).flatMap fun p => List.replicate p.2 p.1
  let geBlock := fun r => (List.range stride).map fun t =>
    TC0GateOp.ltf (repW r) (List.replicate (repW r).length 1) (Int.ofNat t)
  let geGates := (List.range nT).flatMap geBlock
  let st1 := appendLTFLayer pre geGates; let ge0 := pre.length
  let eqBlock := fun r => (List.range stride).map fun t =>
    if t < maxSum then TC0GateOp.ltf [ge0 + r * stride + t, ge0 + r * stride + (t + 1)] [1, -1] 1
    else TC0GateOp.ltf [ge0 + r * stride + maxSum] [1] 1
  let eqGates := (List.range nT).flatMap eqBlock
  let st2 := appendLTFLayer st1.1 eqGates; let eq0 := st1.1.length
  let outBlock := fun r => (List.range nP).map fun b =>
    let srcs := ((List.range stride).filter (preds.getD b fun _ => false)).map fun t => eq0 + r * stride + t
    TC0GateOp.ltf srcs (List.replicate srcs.length 1) 1
  let outGates := (List.range nT).flatMap outBlock
  let st3 := appendLTFLayer st2.1 outGates
  have hge_flat := list_flatMap_range_getElem? stride geBlock nT fun _ _ => by simp [geBlock]
  have heq_flat := list_flatMap_range_getElem? stride eqBlock nT fun _ _ => by simp [eqBlock]
  have hout_flat := list_flatMap_range_getElem? nP outBlock nT fun _ _ => by simp [outBlock]
  obtain ⟨h1_len, _, _, h1_val, h1_D, h1_wt, h1_ev⟩ := appendLTFLayer_step totalVars D W_pre 1 pre geGates
    hpre_val hpre_D hpre_wt fun g hg => by
      obtain ⟨r, hr, hg'⟩ := List.mem_flatMap.mp hg; rw [List.mem_range] at hr
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg'
      refine ⟨_, _, _, rfl, by simp, fun s hs => ?_, fun wt hwt => ?_⟩
      · obtain ⟨p, hp, hs'⟩ := List.mem_flatMap.mp hs; rw [(List.mem_replicate.mp hs').2]; exact hterms r hr p hp
      · rw [(List.mem_replicate.mp hwt).2]; decide
  have h1_len' : st1.1.length = ge0 + nT * stride := by rw [h1_len, hge_flat.1]
  have hge_lt : ∀ r < nT, ∀ t < stride, ge0 + r * stride + t < st1.1.length := fun r hr t ht => by
    rw [h1_len', Nat.add_assoc]; refine Nat.add_lt_add_left ?_ ge0
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr)
  obtain ⟨h2_len, _, _, h2_val, h2_D, h2_wt, h2_ev⟩ := appendLTFLayer_step totalVars (D + 1) (max W_pre 1) 1
    st1.1 eqGates h1_val h1_D h1_wt fun g hg => by
      obtain ⟨r, hr, hg'⟩ := List.mem_flatMap.mp hg; rw [List.mem_range] at hr
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg'; rw [List.mem_range] at ht
      by_cases htm : t < maxSum
      · simp only [htm, ↓reduceIte]; refine ⟨_, _, _, rfl, rfl, fun s hs => ?_, fun wt hwt => ?_⟩ <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at *
        · rcases hs with rfl | rfl <;> [exact hge_lt r hr t ht; exact hge_lt r hr (t + 1) (by omega)]
        · rcases hwt with rfl | rfl <;> decide
      · simp only [htm, ↓reduceIte]; refine ⟨_, _, _, rfl, rfl, fun s hs => ?_, fun wt hwt => ?_⟩
        · rw [List.mem_singleton.mp hs]; exact hge_lt r hr maxSum (Nat.lt_succ_self maxSum)
        · rw [List.mem_singleton.mp hwt]; decide
  have h2_len' : st2.1.length = eq0 + nT * stride := by rw [h2_len, heq_flat.1]
  have heq_lt : ∀ r < nT, ∀ t < stride, eq0 + r * stride + t < st2.1.length := fun r hr t ht => by
    rw [h2_len', Nat.add_assoc]; refine Nat.add_lt_add_left ?_ eq0
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr)
  obtain ⟨h3_len, h3_olen, h3_olt, h3_val, h3_D, h3_wt, h3_ev⟩ :=
    appendLTFLayer_step totalVars (D + 2) (max (max W_pre 1) 1) 1 st2.1 outGates h2_val h2_D h2_wt fun g hg => by
      obtain ⟨r, hr, hg'⟩ := List.mem_flatMap.mp hg; rw [List.mem_range] at hr
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg'; refine ⟨_, _, _, rfl, by simp, fun s hs => ?_, fun wt hwt => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; exact heq_lt r hr t (List.mem_range.mp (List.mem_filter.mp ht).1)
      · rw [(List.mem_replicate.mp hwt).2]; decide
  have hlen3 : st3.1.length = pre.length + nT * (2 * stride + nP) := by
    rw [h3_len, h2_len', show eq0 = st1.1.length from rfl, h1_len', hout_flat.1]; ring
  have hwt3 : (TC0MultiCircuit.mk totalVars st3.1 []).maxAbsWeight ≤ max W_pre 1 :=
    le_trans h3_wt (by simp only [Nat.max_assoc, Nat.max_self, Nat.le_refl])
  refine ⟨hlen3, by rw [h3_olen, hout_flat.1], h3_olt, h3_val,
    fun d hd => by simpa [Nat.add_assoc] using h3_D d hd, hwt3, fun x => ?_⟩
  set v0 := tc0EvalGates x pre []; set v1 := tc0EvalGates x st1.1 []
  set v2 := tc0EvalGates x st2.1 []; set v3 := tc0EvalGates x st3.1 []
  obtain ⟨hv1_pre, hv1_new⟩ := h1_ev x; obtain ⟨hv2_pre, hv2_new⟩ := h2_ev x; obtain ⟨hv3_pre, hv3_new⟩ := h3_ev x
  refine ⟨fun s hs => ?_, fun r hr hsum b hb => ?_⟩
  · have hs1 : s < st1.1.length := by rw [h1_len']; exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
    have hs2 : s < st2.1.length := by
      rw [h2_len', show eq0 = st1.1.length from rfl]; exact Nat.lt_of_lt_of_le hs1 (Nat.le_add_right _ _)
    rw [hv3_pre s hs2, hv2_pre s hs1, hv1_pre s hs]
  · set S := natSum (termLists.getD r []) fun p => (lookup v0 p.1).toNat * p.2
    have hv1_ge : ∀ t < stride, lookup v1 (ge0 + r * stride + t) = decide (t ≤ S) := fun t ht => by
      have hidx : r * stride + t < geGates.length := by
        rw [hge_flat.1]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr)
      have helem : geGates[r * stride + t]'hidx =
          TC0GateOp.ltf (repW r) (List.replicate (repW r).length 1) (Int.ofNat t) := by
        dsimp only [geGates]; rw [flatMap_range_getElem stride geBlock nT r t (fun _ _ => by simp [geBlock]) hr ht]
        simp [geBlock]
      rw [Nat.add_assoc, show ge0 = pre.length from rfl]
      dsimp only [v1, st1] at hv1_new ⊢; rw [hv1_new (r * stride + t) hidx, helem]
      dsimp only [TC0GateOp.eval]; rw [ltfWireSum_repTerms]
      change decide (Int.ofNat t ≤ (S : Int)) = decide (t ≤ S); simp
    have hv2_eq : ∀ t < stride, lookup v2 (eq0 + r * stride + t) = decide (S = t) := fun t ht => by
      have hidx : r * stride + t < eqGates.length := by
        rw [heq_flat.1]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr)
      rw [Nat.add_assoc, show eq0 = st1.1.length from rfl]; dsimp only [v2]; rw [hv2_new (r * stride + t) hidx]
      dsimp only [v1] at hv1_ge
      by_cases htm : t < maxSum
      · have helem : eqGates[r * stride + t]'hidx =
            TC0GateOp.ltf [ge0 + r * stride + t, ge0 + r * stride + (t + 1)] [1, -1] 1 := by
          dsimp only [eqGates]; rw [flatMap_range_getElem stride eqBlock nT r t (fun _ _ => by simp [eqBlock]) hr ht]
          simp [eqBlock, htm]
        rw [helem, eval_ltf2, hv1_ge t ht, hv1_ge (t + 1) (by omega)]
        by_cases htS : t ≤ S <;> by_cases hts : t + 1 ≤ S <;> simp [htS, hts] <;> omega
      · have htm_eq : t = maxSum := by omega
        have helem : eqGates[r * stride + t]'hidx = TC0GateOp.ltf [ge0 + r * stride + maxSum] [1] 1 := by
          dsimp only [eqGates]; rw [flatMap_range_getElem stride eqBlock nT r t (fun _ _ => by simp [eqBlock]) hr ht]
          simp [eqBlock, htm]
        rw [helem]; dsimp only [TC0GateOp.eval, ltfWireSum]
        simp only [List.zip_cons_cons, List.zip_nil_right, intSum_cons, intSum_nil, Int.add_zero]
        rw [hv1_ge maxSum (Nat.lt_succ_self maxSum), htm_eq]; by_cases hmS : maxSum ≤ S
        · rw [Nat.le_antisymm hsum hmS]; simp
        · have hNe : S ≠ maxSum := fun h => hmS (Nat.le_of_eq h.symm)
          rw [decide_eq_false hmS, decide_eq_false hNe]; simp
    have hrb : r * nP + b < outGates.length := by
      rw [hout_flat.1]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr)
    have helem : outGates[r * nP + b]'hrb = TC0GateOp.ltf
        (((List.range stride).filter (preds.getD b fun _ => false)).map fun t => eq0 + r * stride + t)
        (List.replicate ((List.range stride).filter (preds.getD b fun _ => false)).length 1) 1 := by
      dsimp only [outGates]; rw [flatMap_range_getElem nP outBlock nT r b (fun _ _ => by simp [outBlock]) hr hb]
      simp [outBlock, hb]
    have h3_out : st3.2 = (List.range outGates.length).map (st2.1.length + ·) := rfl
    rw [h3_out, getD_range_map_add st2.1.length outGates.length (r * nP + b) hrb]
    dsimp only [v3, st3] at hv3_new ⊢; rw [hv3_new (r * nP + b) hrb, helem]
    apply Bool.eq_iff_iff.mpr; dsimp only [TC0GateOp.eval]; rw [decide_eq_true_eq]
    have hlen_m : (((List.range stride).filter (preds.getD b fun _ => false)).map fun t =>
        eq0 + r * stride + t).length = ((List.range stride).filter (preds.getD b fun _ => false)).length := by simp
    rw [← hlen_m, ltfWireSum_replicate_one, intSum_ltf_any_ge_one]; dsimp only [v2] at hv2_eq
    constructor
    · rintro ⟨s, hs, hsv⟩; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      have htf := List.mem_filter.mp ht; rw [hv2_eq t (List.mem_range.mp htf.1), decide_eq_true_eq] at hsv
      rw [hsv]; exact htf.2
    · intro hP; refine ⟨eq0 + r * stride + S, List.mem_map.mpr ⟨S, List.mem_filter.mpr
        ⟨List.mem_range.mpr (Nat.lt_succ_of_le hsum), hP⟩, rfl⟩, ?_⟩
      rw [hv2_eq S (Nat.lt_succ_of_le hsum), decide_eq_true_eq]

/-- Constant-depth `TC^0` iterated unsigned adder (`iaddTC0 m w outW`) computing `outW` bits of
`∑_{i < m} A_i` for `m` `w`-bit inputs in depth `≤ 8` and weight `≤ 1`. -/
private def iaddTC0Body (m w outW : Nat) : TC0MultiCircuit :=
  let K := bitWidth m; let R := (w + K - 1) / K; let Bmax := m * (2 ^ K - 1)
  let termLists := (List.range R).map fun r => (List.range m).flatMap fun i =>
    ((List.range K).filter fun u => r * K + u < w).map fun u => (i * w + (r * K + u), 2 ^ u)
  let preds := (List.range (2 * K)).map fun b (v : Nat) => v.testBit b
  let stU := appendUnaryTables (inputTC0Layer (m * w)) Bmax preds termLists
  let inp (j : Nat) : WireSrc :=
    if j < outW then
      let r := 2 * (j / (2 * K)); let b := j % (2 * K)
      if r < R then .wire (stU.2.getD (r * (2 * K) + b) 0) else .const false
    else
      let p := j - outW
      if K ≤ p then
        let r := 2 * ((p - K) / (2 * K)) + 1; let b := (p - K) % (2 * K)
        if r < R then .wire (stU.2.getD (r * (2 * K) + b) 0) else .const false
      else .const false
  let stAdd := appendTC0Subcircuit stU.1 (addTwoTC0 outW) inp
  { varCount := m * w, gates := stAdd.1, outputs := stAdd.2.take outW }

/-- Constant-depth `TC^0` iterated unsigned adder (`iaddTC0 m w outW`) computing `outW` bits of
`∑_{i < m} A_i` for `m` `w`-bit inputs in depth `≤ 8` and weight `≤ 1`. -/
def iaddTC0 (m w outW : Nat) : TC0MultiCircuit :=
  if m = 0 ∨ w = 0 ∨ outW = 0 then constFalseMulti (m * w) outW else iaddTC0Body m w outW

private theorem iadd_size_bound {m w outW K R addG : Nat} (hR : R ≤ w)
    (h2K : 2 ^ K ≤ 2 * (m + 1)) (hadd : addG ≤ (outW + 6) ^ 2) :
    m * w + R * (2 * (m * (2 ^ K - 1) + 1) + 2 * K) + 2 * outW + addG ≤ (2 * m + w + outW + 8) ^ 4 := by
  have hK : K ≤ 2 * m + 1 := by have := Nat.lt_two_pow_self (n := K); omega
  have hB : m * (2 ^ K - 1) ≤ 2 * m * m + m := by
    have : m * (2 ^ K - 1) ≤ m * (2 * m + 1) := Nat.mul_le_mul_left m (by omega); nlinarith
  have hfac : 2 * (m * (2 ^ K - 1) + 1) + 2 * K ≤ (2 * m + 2) * (2 * m + 2) := by nlinarith
  have hblk : R * (2 * (m * (2 ^ K - 1) + 1) + 2 * K) ≤ w * ((2 * m + 2) * (2 * m + 2)) := Nat.mul_le_mul hR hfac
  let N := 2 * m + w + outW + 8
  have h1 : m * w ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have h2 : w * ((2 * m + 2) * (2 * m + 2)) ≤ N ^ 3 := by
    rw [show N ^ 3 = N * (N * N) from by ring]; exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have h3 : 2 * outW + addG ≤ N ^ 2 := by
    have : 2 * outW + (outW + 6) ^ 2 ≤ (outW + 8) ^ 2 := by nlinarith
    have h4 : (outW + 8) ^ 2 ≤ N ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have h4 : N ^ 2 + N ^ 3 + N ^ 2 ≤ N ^ 4 := by
    have hp2 : N ^ 2 ≤ N ^ 3 := by
      rw [show N ^ 3 = N ^ 2 * N from by ring]; exact Nat.le_mul_of_pos_right _ (by dsimp [N]; omega)
    have hp3 : 3 * N ^ 3 ≤ N ^ 4 := by
      rw [show N ^ 4 = N * N ^ 3 from by ring]; exact Nat.mul_le_mul_right _ (by dsimp [N]; omega)
    omega
  dsimp only [N] at h1 h2 h3 h4; omega

/-- Full semantic, structural, depth (`≤ 8`), polynomial size, and unit-weight (`≤ 1`) specification
of `iaddTC0 m w outW`. -/
theorem iaddTC0_spec (m w outW : Nat) :
    (iaddTC0 m w outW).WellFormed ∧
    (iaddTC0 m w outW).varCount = m * w ∧
    (iaddTC0 m w outW).outputs.length = outW ∧
    (iaddTC0 m w outW).depth ≤ 8 ∧
    (iaddTC0 m w outW).gates.length ≤ (2 * m + w + outW + 8) ^ 4 ∧
    (iaddTC0 m w outW).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = m * w →
      (iaddTC0 m w outW).eval x =
        natToBits outW (natSum (List.range m) fun i => bitsToNat ((x.drop (i * w)).take w)) := by
  by_cases hzero : m = 0 ∨ w = 0 ∨ outW = 0
  · rw [show iaddTC0 m w outW = constFalseMulti (m * w) outW by simp only [iaddTC0, hzero, ↓reduceIte]]
    obtain ⟨hwf, hvc, hol, _, hgl, _, hev⟩ := constFalseMulti_spec (m * w) outW
    refine ⟨hwf, hvc, hol, by omega, by rw [hgl]; exact le_trans (by omega) (Nat.le_self_pow (by decide) _),
      by omega, fun x _ => ?_⟩
    rw [hev x]; rcases hzero with rfl | rfl | rfl
    · simp [natSum, natToBits]
    · rw [natSum_range_zero_of fun i _ => by simp [bitsToNat]]; simp [natToBits]
    · simp [natToBits]
  · have ⟨hm, hw, _⟩ : 0 < m ∧ 0 < w ∧ 0 < outW := by omega
    rw [show iaddTC0 m w outW = iaddTC0Body m w outW by simp only [iaddTC0, hzero, ↓reduceIte]]
    dsimp only [iaddTC0Body]
    set K := bitWidth m; set R := (w + K - 1) / K; set Bmax := m * (2 ^ K - 1)
    have hK1 : 1 ≤ K := one_le_bitWidth m; have hm_lt : m < 2 ^ K := lt_pow_bitWidth m
    have h2K_le : 2 ^ K ≤ 2 * (m + 1) := two_pow_bitWidth_le m
    have hRK_ge : w ≤ R * K := by
      dsimp only [R]; have := Nat.div_add_mod (w + K - 1) K
      have hmod := Nat.mod_lt (w + K - 1) hK1; rw [Nat.mul_comm] at this; omega
    have hR_le : R ≤ w := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hK1).mpr (by
      have h1 : w ≤ w * K := Nat.le_mul_of_pos_right w hK1
      have h2 : w * K + K = w.succ * K := (Nat.succ_mul w K).symm
      omega))
    let termLists := (List.range R).map fun r => (List.range m).flatMap fun i =>
      ((List.range K).filter fun u => r * K + u < w).map fun u => (i * w + (r * K + u), 2 ^ u)
    let preds := (List.range (2 * K)).map fun b (v : Nat) => v.testBit b
    let st0 := inputTC0Layer (m * w); let stU := appendUnaryTables st0 Bmax preds termLists
    let inp (j : Nat) : WireSrc :=
      if j < outW then
        let r := 2 * (j / (2 * K)); let b := j % (2 * K)
        if r < R then .wire (stU.2.getD (r * (2 * K) + b) 0) else .const false
      else
        let p := j - outW
        if K ≤ p then
          let r := 2 * ((p - K) / (2 * K)) + 1; let b := (p - K) % (2 * K)
          if r < R then .wire (stU.2.getD (r * (2 * K) + b) 0) else .const false
        else .const false
    let addC := addTwoTC0 outW; let stAdd := appendTC0Subcircuit stU.1 addC inp
    have h0 := inputTC0Layer_spec (m * w)
    have h0_wt : (TC0MultiCircuit.mk (m * w) st0 []).maxAbsWeight ≤ 1 := by rw [h0.2.2.2.2.1]; decide
    have htl_len : termLists.length = R := by simp [termLists]
    have hpl_len : preds.length = 2 * K := by simp [preds]
    obtain ⟨hu_len, hu_olen, hu_olt, hu_val, hu_D, hu_wt, hu_ev⟩ :=
      appendUnaryTables_spec (m * w) 0 1 st0 Bmax preds termLists h0.2.1 h0.2.2.1 h0_wt fun r hr p hp => by
        rw [htl_len] at hr
        rw [show termLists.getD r [] = (List.range m).flatMap fun i =>
          ((List.range K).filter fun u => r * K + u < w).map fun u => (i * w + (r * K + u), 2 ^ u) from by
          simp [termLists, hr]] at hp
        obtain ⟨i, hi, hp'⟩ := List.mem_flatMap.mp hp; rw [List.mem_range] at hi
        obtain ⟨u, hu, hp''⟩ := List.mem_map.mp hp'
        have huw := of_decide_eq_true (List.mem_filter.mp hu).2; cases hp''; rw [h0.1]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left huw _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hi)
    obtain ⟨hadd_wf, hadd_vc, hadd_ol, hadd_dp, hadd_gl, hadd_wt, hadd_ev⟩ := addTwoTC0_spec outW
    have hwire_lt : ∀ r b, r < R → b < 2 * K → stU.2.getD (r * (2 * K) + b) 0 < stU.1.length := fun r b hr hb => by
      have hidx : r * (2 * K) + b < stU.2.length := by
        rw [hu_olen, htl_len, hpl_len]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr)
      rw [List.getD_eq_getElem _ _ hidx]; exact hu_olt _ (List.getElem_mem hidx)
    have hinp_ok : ∀ j,
        (match inp j with | .wire u => u < stU.1.length | _ => True) ∧ (inp j).valid (m * w) stU.1.length := fun j => by
      dsimp only [inp]; by_cases hj : j < outW
      · simp only [hj, ↓reduceIte]; by_cases hr : 2 * (j / (2 * K)) < R
        · simp only [hr, ↓reduceIte, WireSrc.valid]
          exact ⟨hwire_lt _ _ hr (Nat.mod_lt _ (by omega)), hwire_lt _ _ hr (Nat.mod_lt _ (by omega))⟩
        · simp [hr, WireSrc.valid]
      · simp only [hj, ↓reduceIte]; by_cases hkp : K ≤ j - outW
        · simp only [hkp, ↓reduceIte]; by_cases hr : 2 * ((j - outW - K) / (2 * K)) + 1 < R
          · simp only [hr, ↓reduceIte, WireSrc.valid]
            exact ⟨hwire_lt _ _ hr (Nat.mod_lt _ (by omega)), hwire_lt _ _ hr (Nat.mod_lt _ (by omega))⟩
          · simp [hr, WireSrc.valid]
        · simp [hkp, WireSrc.valid]
    have hinp_wire : ∀ j < addC.varCount, match inp j with | .wire u => u < stU.1.length | _ => True :=
      fun j _ => (hinp_ok j).1
    have hst_val := appendTC0Subcircuit_valid (m * w) stU.1 addC inp hu_val hadd_wf fun j _ => (hinp_ok j).2
    have hst_ev := appendTC0Subcircuit_eval stU.1 addC inp hadd_wf hinp_wire
    have hst_dp := appendTC0Subcircuit_depths stU.1.length 3 8 stU.1 addC inp le_rfl
      (fun u _ => tc0Depths_getD_le_of_mem_le stU.1 3 hu_D u)
      (fun d hd => le_trans (hu_D d hd) (by omega)) (by dsimp only [addC]; omega) hinp_wire
    have hst_bd := appendTC0Subcircuit_bounds stU.1 addC inp
    have hwt : (TC0MultiCircuit.mk (m * w) stAdd.1 (stAdd.2.take outW)).maxAbsWeight ≤ 1 := by
      have hm1 : (TC0MultiCircuit.mk (m * w) stAdd.1 (stAdd.2.take outW)).maxAbsWeight =
          (TC0MultiCircuit.mk 0 stAdd.1 stAdd.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
      rw [hm1, hst_bd.1]
      exact max_le (by simpa [TC0MultiCircuit.maxAbsWeight] using le_trans hu_wt (by decide)) hadd_wt
    have hsize : stAdd.1.length ≤ (2 * m + w + outW + 8) ^ 4 := by
      rw [hst_val.2.2.1, hu_len, h0.1, htl_len, hpl_len, hadd_vc]; exact iadd_size_bound hR_le h2K_le hadd_gl
    refine ⟨⟨fun o ho => hst_val.1 o (List.mem_of_mem_take ho), hst_val.2.1⟩, rfl,
      by rw [List.length_take, hst_val.2.2.2, hadd_ol]; omega,
      depth_le_of_mem_le _ 8 hst_dp.2, hsize, hwt, fun x hx => ?_⟩
    set v0 := tc0EvalGates x st0 []; set vU := tc0EvalGates x stU.1 []
    have hv0_at : ∀ s < m * w, lookup v0 s = lookup x s := fun s hs => by
      dsimp only [v0]; rw [h0.2.2.2.2.2 x, lookup_eq_getElem (by simp [hs])]; simp
    obtain ⟨_, hu_eval⟩ := hu_ev x
    have hS_def : ∀ r < R,
        natSum (termLists.getD r []) (fun p => (lookup v0 p.1).toNat * p.2) =
          natSum (List.range m) fun i => natSum (List.range K) fun u =>
            if r * K + u < w then (lookup x (i * w + (r * K + u))).toNat * 2 ^ u else 0 := fun r hr => by
      rw [show termLists.getD r [] = (List.range m).flatMap fun i =>
        ((List.range K).filter fun u => r * K + u < w).map fun u => (i * w + (r * K + u), 2 ^ u) from by
        simp [termLists, hr], natSum_flatMap_s3]
      refine natSum_range_congr fun i hi => ?_
      rw [natSum_map_s3, natSum_filter_s3]; refine natSum_range_congr fun u _ => ?_
      by_cases huw : r * K + u < w
      · simp only [huw, ↓reduceIte, decide_true]
        rw [hv0_at _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left huw _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hi))]
      · simp [huw]
    let S := fun r => natSum (termLists.getD r []) fun p => (lookup v0 p.1).toNat * p.2
    have hS_le : ∀ r < R, S r ≤ Bmax := fun r hr => by
      dsimp only [S]; rw [hS_def r hr]
      calc natSum (List.range m) _ ≤ natSum (List.range m) (fun _ => natSum (List.range K) fun u => 2 ^ u) :=
            (natSum_range_le fun i _ => natSum_range_le fun u _ => by
              by_cases huw : r * K + u < w
              · simp only [huw, ↓reduceIte]; exact Nat.le_trans (Nat.mul_le_mul_right _ (Bool.toNat_le _)) (by omega)
              · simp [huw])
        _ = m * (2 ^ K - 1) := by rw [natSum_range_two_pow, natSum_range_const]
    have hS_lt : ∀ r < R, S r < 2 ^ (2 * K) := fun r hr => by
      have := hS_le r hr; rw [Nat.two_mul, Nat.pow_add]
      have h1 : m * (2 ^ K - 1) < m * 2 ^ K := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.two_pow_pos K) one_pos) hm
      have h2 : m * 2 ^ K < 2 ^ K * 2 ^ K := Nat.mul_lt_mul_of_pos_right hm_lt (Nat.two_pow_pos K); omega
    let S' := fun r => if r < R then S r else 0
    have hS'_lt : ∀ r, S' r < 2 ^ (2 * K) := fun r => by
      by_cases hr : r < R
      · simp only [S', hr, ↓reduceIte]; exact hS_lt r hr
      · simp only [S', hr, ↓reduceIte]; exact Nat.two_pow_pos _
    let E := natSum (List.range ((R + 1) / 2)) fun q => S' (2 * q) * 2 ^ (q * (2 * K))
    let O_base := natSum (List.range (R / 2)) fun q => S' (2 * q + 1) * 2 ^ (q * (2 * K))
    let O := O_base * 2 ^ K
    have hEO_eq : E + O = natSum (List.range m) fun i => bitsToNat ((x.drop (i * w)).take w) := by
      have hblocks : natSum (List.range m) (fun i => bitsToNat ((x.drop (i * w)).take w)) =
          natSum (List.range R) fun r => S' r * 2 ^ (r * K) := by
        have hstep1 : natSum (List.range m) (fun i => bitsToNat ((x.drop (i * w)).take w)) =
            natSum (List.range m) fun i => natSum (List.range (R * K)) fun j =>
              if j < w then (lookup x (i * w + j)).toNat * 2 ^ j else 0 := by
          refine natSum_range_congr fun i hi => ?_
          have hlen_sub : ((x.drop (i * w)).take w).length = w := by
            rw [List.length_take, List.length_drop, hx]
            have : (i + 1) * w ≤ m * w := Nat.mul_le_mul_right w hi; rw [Nat.succ_mul] at this; omega
          have htail : natSum (List.range (R * K - w))
              (fun k => if w + k < w then (lookup x (i * w + (w + k))).toNat * 2 ^ (w + k) else 0) = 0 :=
            natSum_range_zero_of fun k _ => by simp [Nat.not_lt.mpr (Nat.le_add_right w k)]
          rw [bitsToNat_eq_natSum, hlen_sub, ← Nat.add_sub_of_le hRK_ge, natSum_range_add_s3, htail, Nat.add_zero]
          refine natSum_range_congr fun j hj => ?_
          have hmul : (i + 1) * w ≤ m * w := Nat.mul_le_mul_right w hi; rw [Nat.succ_mul] at hmul
          simp only [hj, ↓reduceIte, lookup_eq_getElem (by rw [hlen_sub]; exact hj), List.getElem_take,
            List.getElem_drop, lookup_eq_getElem (by omega : i * w + j < x.length)]
        rw [hstep1, natSum_range_comm, natSum_range_blocks]
        refine natSum_range_congr fun r hr => ?_
        simp only [S', hr, ↓reduceIte, S, hS_def r hr, ← natSum_range_mul_const]
        rw [natSum_range_comm]; refine natSum_range_congr fun u _ => natSum_range_congr fun i _ => ?_
        by_cases huw : r * K + i < w
        · simp only [huw, ↓reduceIte, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm i (r * K)]
        · simp [huw]
      rw [hblocks, natSum_range_even_odd R fun r => S' r * 2 ^ (r * K)]
      dsimp only [E, O, O_base]; rw [← natSum_range_mul_const]; congr 1
      · exact natSum_range_congr fun q _ => by rw [show 2 * q * K = q * (2 * K) from by ring]
      · exact natSum_range_congr fun q _ => by
          rw [Nat.mul_assoc, ← Nat.pow_add, show q * (2 * K) + K = (2 * q + 1) * K from by ring]
    have hinp_bits : evalWireSrcWord x vU addC.varCount inp = natToBits outW E ++ natToBits outW O := by
      apply List.ext_getElem
      · rw [evalWireSrcWord, List.length_map, List.length_range, hadd_vc, List.length_append,
          natToBits_length, natToBits_length, Nat.two_mul]
      · intro j hj1 _; rw [evalWireSrcWord, List.length_map, List.length_range, hadd_vc] at hj1
        simp only [evalWireSrcWord, List.getElem_map, List.getElem_range]; dsimp only [inp]
        by_cases hj : j < outW
        · simp only [hj, ↓reduceIte, WireSrc.eval]
          rw [List.getElem_append_left (by rw [natToBits_length]; exact hj),
            getElem_natToBits outW E j (by rw [natToBits_length]; exact hj)]
          dsimp only [E]; rw [testBit_natSum_blocks (by omega) (fun q _ => hS'_lt (2 * q)) j]
          have hqdiv : j / (2 * K) < (R + 1) / 2 ↔ 2 * (j / (2 * K)) < R := by omega
          by_cases h2q : 2 * (j / (2 * K)) < R
          · simp only [h2q, ↓reduceIte, hqdiv.mpr h2q]; have hb : j % (2 * K) < 2 * K := Nat.mod_lt _ (by omega)
            have hm := hu_eval (2 * (j / (2 * K))) (by rw [htl_len]; exact h2q)
              (hS_le _ h2q) (j % (2 * K)) (by rw [hpl_len]; exact hb)
            rw [hpl_len, show preds.getD (j % (2 * K)) (fun _ => false) = fun v : Nat => v.testBit (j % (2 * K))
              from by rw [List.getD_eq_getElem _ _ (by rw [hpl_len]; exact hb)]; simp [preds]] at hm
            dsimp only [vU]; rw [hm]; simp only [S', h2q, ↓reduceIte, S]; rfl
          · simp [h2q, show ¬ j / (2 * K) < (R + 1) / 2 from fun h => h2q (hqdiv.mp h)]
        · simp only [hj, ↓reduceIte, WireSrc.eval]; have hj_sub : j - outW < outW := by omega
          rw [List.getElem_append_right (by rw [natToBits_length]; omega)]; simp only [natToBits_length]
          rw [getElem_natToBits outW O (j - outW) (by rw [natToBits_length]; exact hj_sub)]
          set p := j - outW; by_cases hkp : K ≤ p
          · simp only [hkp, ↓reduceIte]
            rw [show O = 0 + O_base * 2 ^ K from (Nat.zero_add _).symm,
              testBit_add_pow_mul_high (Nat.two_pow_pos K) hkp]
            dsimp only [O_base]; rw [testBit_natSum_blocks (by omega) (fun q _ => hS'_lt (2 * q + 1)) (p - K)]
            have hqdiv : (p - K) / (2 * K) < R / 2 ↔ 2 * ((p - K) / (2 * K)) + 1 < R := by omega
            by_cases h2q : 2 * ((p - K) / (2 * K)) + 1 < R
            · simp only [h2q, ↓reduceIte, hqdiv.mpr h2q]
              have hb : (p - K) % (2 * K) < 2 * K := Nat.mod_lt _ (by omega)
              have hm := hu_eval (2 * ((p - K) / (2 * K)) + 1) (by rw [htl_len]; exact h2q)
                (hS_le _ h2q) ((p - K) % (2 * K)) (by rw [hpl_len]; exact hb)
              rw [hpl_len, show preds.getD ((p - K) % (2 * K)) (fun _ => false) =
                  fun v : Nat => v.testBit ((p - K) % (2 * K))
                from by rw [List.getD_eq_getElem _ _ (by rw [hpl_len]; exact hb)]; simp [preds]] at hm
              dsimp only [vU]; rw [hm]; simp only [S', h2q, ↓reduceIte, S]; rfl
            · simp [h2q, show ¬ (p - K) / (2 * K) < R / 2 from fun h => h2q (hqdiv.mp h)]
          · simp only [hkp, ↓reduceIte, show O = 0 + O_base * 2 ^ K from (Nat.zero_add _).symm,
              testBit_add_pow_mul_low (a := 0) (Nat.two_pow_pos K) (Nat.lt_of_not_ge hkp), Nat.zero_testBit]
    have hev_full := (hst_ev x).2
    rw [hinp_bits, hadd_ev _ (by rw [List.length_append, natToBits_length, natToBits_length, ← Nat.two_mul]),
      List.take_left' (natToBits_length outW E), List.drop_left' (natToBits_length outW E),
      bitsToNat_natToBits, bitsToNat_natToBits] at hev_full
    dsimp only [TC0MultiCircuit.eval]
    rw [List.map_take, hev_full, natToBits_take_prefix outW (outW + 1) _ (Nat.le_succ outW)]
    apply List.ext_getElem
    · simp [natToBits_length]
    · intro b hb1 _; rw [natToBits_length] at hb1
      rw [getElem_natToBits outW _ b (by rw [natToBits_length]; exact hb1),
        getElem_natToBits outW _ b (by rw [natToBits_length]; exact hb1),
        ← hEO_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ outW = 2 ^ b * 2 ^ (outW - b) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hb1)]
      have hmod_div : ∀ Z : Nat, (Z % 2 ^ outW) / 2 ^ b % 2 = (Z / 2 ^ b) % 2 := fun Z => by
        have hdm := Nat.div_add_mod Z (2 ^ outW); rw [hpow] at hdm
        have h1 : Z / 2 ^ b = Z % 2 ^ outW / 2 ^ b + (Z / 2 ^ outW * 2 ^ (outW - b)) := by
          conv_lhs => rw [← hdm, Nat.add_comm]
          rw [show 2 ^ b * 2 ^ (outW - b) * (Z / (2 ^ b * 2 ^ (outW - b))) =
              (Z / 2 ^ outW * 2 ^ (outW - b)) * 2 ^ b from by rw [hpow]; ring,
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos b), ← hpow]
        obtain ⟨k, hk⟩ : 2 ∣ 2 ^ (outW - b) := by
          rw [show outW - b = (outW - b - 1) + 1 from by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        rw [h1, Nat.add_mod, show Z / 2 ^ outW * 2 ^ (outW - b) = 2 * (Z / 2 ^ outW * k) from by rw [hk]; ring,
          Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
      have hsum_mod : (E % 2 ^ outW + O % 2 ^ outW) % 2 ^ outW = (E + O) % 2 ^ outW := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← hmod_div (E % 2 ^ outW + O % 2 ^ outW), hsum_mod, hmod_div (E + O)]

-- § 3b. Small-Prime Iterated Modular Product (`iterModMulPrimeTC0`)

private theorem natSum_testBit_two_pow (K y : Nat) (hy : y < 2 ^ K) :
    natSum (List.range K) (fun b => (y.testBit b).toNat * 2 ^ b) = y := by
  have hlen : (natToBits K y).length = K := natToBits_length K y
  have heq := bitsToNat_natToBits K y; rw [Nat.mod_eq_of_lt hy, bitsToNat_eq_natSum, hlen] at heq
  calc natSum (List.range K) (fun b => (y.testBit b).toNat * 2 ^ b)
      = natSum (List.range K) (fun b => (lookup (natToBits K y) b).toNat * 2 ^ b) :=
        natSum_range_congr fun b hb => by
          rw [lookup_eq_getElem (by rw [hlen]; exact hb), getElem_natToBits K y b (by rw [hlen]; exact hb)]
    _ = y := heq

private theorem dlogSumMod_eq_natSum (p : Nat) : ∀ xs : List Nat, dlogSumMod p xs = natSum xs (dlog p)
  | [] => rfl
  | x :: xs => by rw [dlogSumMod_cons, localNatSum_cons, dlogSumMod_eq_natSum p xs]

private def iterModMulPrimeTC0Body (p m n outW : Nat) : TC0MultiCircuit :=
  let st0 := inputTC0Layer (m * n); let K := bitWidth p
  let termLists1 := (List.range m).map fun i => (List.range n).map fun j => (i * n + j, 2 ^ j % p)
  let preds1 := (List.range K).map (fun b v => (dlog p v).testBit b) ++ [fun v => decide (v % p = 0)]
  let st1 := appendUnaryTables st0 (n * (p - 1)) preds1 termLists1
  let termLists2 := [(List.range m).flatMap fun i =>
    (List.range K).map fun b => (st1.2.getD (i * (K + 1) + b) 0, 2 ^ b)]
  let preds2 := (List.range outW).map fun b s => (powMod (primRoot p) (s % (p - 1)) p).testBit b
  let st2 := appendUnaryTables st1.1 (m * (2 ^ K - 1)) preds2 termLists2
  let st3 := appendLTFLayer st2.1
    [TC0GateOp.ltf ((List.range m).map fun i => st1.2.getD (i * (K + 1) + K) 0) (List.replicate m 1) 1]
  let anyZ := st3.2.getD 0 0
  let st4 := appendLTFLayer st3.1 ((List.range outW).map fun b => TC0GateOp.ltf [st2.2.getD b 0, anyZ] [1, -1] 1)
  { varCount := m * n, gates := st4.1, outputs := st4.2 }

/-- Constant-depth `TC^0` circuit computing the `outW`-bit product modulo small prime `p`
of `m` `n`-bit inputs via `2^j % p` reduction, `dlog p`, `IADD`, and `powMod (primRoot p)`. -/
def iterModMulPrimeTC0 (p m n outW : Nat) : TC0MultiCircuit :=
  if m = 0 ∨ p ≤ 1 ∨ outW = 0 then constFalseMulti (m * n) outW else iterModMulPrimeTC0Body p m n outW

private theorem iterModMul_size_bound {m n p outW K : Nat} (h2K : 2 ^ K ≤ 2 * (p + 1)) :
    m * n + m * (2 * (n * (p - 1) + 1) + (K + 1)) + 1 * (2 * (m * (2 ^ K - 1) + 1) + outW) + 1 + outW ≤
      (m + n + p + outW + 6) ^ 4 := by
  let N := m + n + p + outW + 6
  have hN6 : 6 ≤ N := by dsimp [N]; omega
  have hK : K ≤ 2 * p + 1 := by have := Nat.lt_two_pow_self (n := K); omega
  have hmn : m * n ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by dsimp [N]; omega) (by dsimp [N]; omega)
  have hnp : n * (p - 1) ≤ n * p := Nat.mul_le_mul_left n (Nat.sub_le p 1)
  have h2 : 2 * (n * (p - 1) + 1) + (K + 1) ≤ (n + 2) * (2 * p + 4) := by nlinarith
  have h1 : m * (2 * (n * (p - 1) + 1) + (K + 1)) ≤ 2 * N ^ 3 := by
    refine le_trans (Nat.mul_le_mul_left m h2) ?_
    rw [show 2 * N ^ 3 = N * (N * (2 * N)) from by ring]
    exact Nat.mul_le_mul (by dsimp [N]; omega) (Nat.mul_le_mul (by dsimp [N]; omega) (by dsimp [N]; omega))
  have h3 : 1 * (2 * (m * (2 ^ K - 1) + 1) + outW) + 1 + outW ≤ 5 * N ^ 2 := by
    have hm2 : m * (2 ^ K - 1) ≤ m * (2 * p + 1) := Nat.mul_le_mul_left m (by omega)
    have hmp : m * (2 * p + 1) ≤ 2 * N ^ 2 := by
      rw [show 2 * N ^ 2 = N * (2 * N) from by ring]
      exact Nat.mul_le_mul (by dsimp [N]; omega) (by dsimp [N]; omega)
    have hN2 : 2 * outW + 3 ≤ N ^ 2 := by nlinarith [show outW ≤ N from by dsimp [N]; omega, hN6]
    nlinarith
  have hp2 : 6 * N ^ 2 ≤ N ^ 3 := by
    rw [show N ^ 3 = N * N ^ 2 from by ring]; exact Nat.mul_le_mul_right _ hN6
  have hp3 : 3 * N ^ 3 ≤ N ^ 4 := by
    rw [show N ^ 4 = N * N ^ 3 from by ring]; exact Nat.mul_le_mul_right _ (by omega)
  dsimp only [N] at hmn h1 h3 hp2 hp3; omega

/-- Full semantic, structural, depth (`≤ 8`), polynomial size, and unit-weight specification of
`iterModMulPrimeTC0 p m n outW` whenever `IsPrime p`, `0 < m`, and `p ≤ 2^outW`. -/
theorem iterModMulPrimeTC0_spec (p m n outW : Nat) (hp : IsPrime p) (hm : 0 < m) (hout : p ≤ 2 ^ outW) :
    (iterModMulPrimeTC0 p m n outW).WellFormed ∧
    (iterModMulPrimeTC0 p m n outW).varCount = m * n ∧
    (iterModMulPrimeTC0 p m n outW).outputs.length = outW ∧
    (iterModMulPrimeTC0 p m n outW).depth ≤ 8 ∧
    (iterModMulPrimeTC0 p m n outW).gates.length ≤ (m + n + p + outW + 6) ^ 4 ∧
    (iterModMulPrimeTC0 p m n outW).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = m * n →
      (iterModMulPrimeTC0 p m n outW).eval x =
        natToBits outW (iterModProd p ((List.range m).map fun i => bitsToNat ((x.drop (i * n)).take n))) := by
  have hp1 : 1 < p := hp.1
  have houtW_pos : 0 < outW := by
    by_contra h0; have : outW = 0 := by omega
    subst this; simp at hout; omega
  have hne : ¬(m = 0 ∨ p ≤ 1 ∨ outW = 0) := by omega
  rw [show iterModMulPrimeTC0 p m n outW = iterModMulPrimeTC0Body p m n outW by
    simp only [iterModMulPrimeTC0, hne, ↓reduceIte]]
  dsimp only [iterModMulPrimeTC0Body]; set K := bitWidth p
  have hK1 : 1 ≤ K := one_le_bitWidth p; have hp_ltK : p < 2 ^ K := lt_pow_bitWidth p
  have h2K_le : 2 ^ K ≤ 2 * (p + 1) := two_pow_bitWidth_le p
  let st0 := inputTC0Layer (m * n)
  let termLists1 := (List.range m).map fun i => (List.range n).map fun j => (i * n + j, 2 ^ j % p)
  let preds1 := (List.range K).map (fun b v => (dlog p v).testBit b) ++ [fun v => decide (v % p = 0)]
  let st1 := appendUnaryTables st0 (n * (p - 1)) preds1 termLists1
  let termLists2 := [(List.range m).flatMap fun i =>
    (List.range K).map fun b => (st1.2.getD (i * (K + 1) + b) 0, 2 ^ b)]
  let preds2 := (List.range outW).map fun b s => (powMod (primRoot p) (s % (p - 1)) p).testBit b
  let st2 := appendUnaryTables st1.1 (m * (2 ^ K - 1)) preds2 termLists2
  let azGates := [TC0GateOp.ltf ((List.range m).map fun i => st1.2.getD (i * (K + 1) + K) 0) (List.replicate m 1) 1]
  let st3 := appendLTFLayer st2.1 azGates; let anyZ := st3.2.getD 0 0
  let outGates := (List.range outW).map fun b => TC0GateOp.ltf [st2.2.getD b 0, anyZ] [1, -1] 1
  let st4 := appendLTFLayer st3.1 outGates
  have h0 := inputTC0Layer_spec (m * n)
  have h0_wt : (TC0MultiCircuit.mk (m * n) st0 []).maxAbsWeight ≤ 1 := by rw [h0.2.2.2.2.1]; decide
  have htl1 : termLists1.length = m := by simp [termLists1]
  have hpl1 : preds1.length = K + 1 := by simp [preds1]
  obtain ⟨h1_len, h1_olen, h1_olt, h1_val, h1_D, h1_wt, h1_ev⟩ := appendUnaryTables_spec (m * n) 0 1 st0
    (n * (p - 1)) preds1 termLists1 h0.2.1 h0.2.2.1 h0_wt fun r hr q hq => by
      rw [htl1] at hr; simp [termLists1, hr] at hq; obtain ⟨j, hj, rfl⟩ := hq
      rw [h0.1]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hr)
  have h1_wt' : (TC0MultiCircuit.mk (m * n) st1.1 []).maxAbsWeight ≤ 1 :=
    by simpa [TC0MultiCircuit.maxAbsWeight] using le_trans h1_wt (by decide)
  have htl2 : termLists2.length = 1 := rfl
  have hpl2 : preds2.length = outW := by simp [preds2]
  have hst1_w_lt : ∀ i < m, ∀ b < K + 1, st1.2.getD (i * (K + 1) + b) 0 < st1.1.length := fun i hi b hb => by
    have hidx : i * (K + 1) + b < st1.2.length := by
      rw [h1_olen, htl1, hpl1]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)
    rw [List.getD_eq_getElem _ _ hidx]; exact h1_olt _ (List.getElem_mem hidx)
  obtain ⟨h2_len, h2_olen, h2_olt, h2_val, h2_D, h2_wt, h2_ev⟩ := appendUnaryTables_spec (m * n) 3 1 st1.1
    (m * (2 ^ K - 1)) preds2 termLists2 h1_val h1_D h1_wt' fun r hr q hq => by
      rw [htl2] at hr; have hr0 : r = 0 := by omega
      subst hr0; simp [termLists2] at hq; obtain ⟨i, hi, b, hb, rfl⟩ := hq
      exact hst1_w_lt i hi b (Nat.lt_succ_of_lt hb)
  have h2_wt' : (TC0MultiCircuit.mk (m * n) st2.1 []).maxAbsWeight ≤ 1 :=
    by simpa [TC0MultiCircuit.maxAbsWeight] using le_trans h2_wt (by decide)
  have hst1_lt2 : ∀ u, u < st1.1.length → u < st2.1.length := fun u hu => by
    rw [h2_len]; exact Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _)
  obtain ⟨h3_len, h3_olen, h3_olt, h3_val, h3_D, h3_wt, h3_ev⟩ := appendLTFLayer_step (m * n) 6 1 1 st2.1 azGates
    h2_val h2_D h2_wt' fun g hg => by
      rw [List.mem_singleton] at hg; subst hg; refine ⟨_, _, _, rfl, by simp, fun s hs => ?_, fun wt hwt => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
        exact hst1_lt2 _ (hst1_w_lt i (List.mem_range.mp hi) K (Nat.lt_succ_self K))
      · rw [(List.mem_replicate.mp hwt).2]; decide
  have hst2_w_lt : ∀ b < outW, st2.2.getD b 0 < st3.1.length := fun b hb => by
    have hb2 : b < st2.2.length := by rw [h2_olen, htl2, hpl2, Nat.one_mul]; exact hb
    rw [h3_len]; exact Nat.lt_of_lt_of_le (by rw [List.getD_eq_getElem _ _ hb2]; exact h2_olt _ (List.getElem_mem hb2))
      (Nat.le_add_right _ _)
  have hanyZ_lt : anyZ < st3.1.length := by
    dsimp only [anyZ]; rw [List.getD_eq_getElem _ _ (by rw [h3_olen]; simp [azGates])]
    exact h3_olt _ (List.getElem_mem _)
  obtain ⟨h4_len, h4_olen, h4_olt, h4_val, h4_D, h4_wt, h4_ev⟩ := appendLTFLayer_step (m * n) 7 1 1 st3.1 outGates
    h3_val h3_D (le_trans h3_wt (by decide)) fun g hg => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hb
      refine ⟨_, _, _, rfl, rfl, fun s hs => ?_, fun wt hwt => ?_⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at *
      · rcases hs with rfl | rfl <;> [exact hst2_w_lt b hb; exact hanyZ_lt]
      · rcases hwt with rfl | rfl <;> decide
  have hsize : st4.1.length ≤ (m + n + p + outW + 6) ^ 4 := by
    rw [h4_len, List.length_map, List.length_range, h3_len, List.length_singleton, h2_len, htl2, hpl2,
      h1_len, h0.1, htl1, hpl1]
    exact iterModMul_size_bound h2K_le
  have hwt_out : (TC0MultiCircuit.mk (m * n) st4.1 st4.2).maxAbsWeight ≤ 1 := by
    have hEq : (TC0MultiCircuit.mk (m * n) st4.1 st4.2).maxAbsWeight =
        (TC0MultiCircuit.mk (m * n) st4.1 []).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
    rw [hEq]; exact le_trans h4_wt (by decide)
  refine ⟨⟨h4_olt, h4_val⟩, rfl, by rw [h4_olen]; simp [outGates],
    depth_le_of_mem_le _ 8 h4_D, hsize, hwt_out, fun x hx => ?_⟩
  set As := (List.range m).map fun i => bitsToNat ((x.drop (i * n)).take n)
  have hAs_len : As.length = m := by simp [As]
  set v0 := tc0EvalGates x st0 []; set v1 := tc0EvalGates x st1.1 []
  set v2 := tc0EvalGates x st2.1 []; set v3 := tc0EvalGates x st3.1 []; set v4 := tc0EvalGates x st4.1 []
  have hv0_at : ∀ s < m * n, lookup v0 s = lookup x s := fun s hs => by
    dsimp only [v0]; rw [h0.2.2.2.2.2 x, lookup_eq_getElem (by simp [hs])]; simp
  obtain ⟨hv1_pre, hv1_eval⟩ := h1_ev x; obtain ⟨hv2_pre, hv2_eval⟩ := h2_ev x
  obtain ⟨hv3_pre, hv3_eval⟩ := h3_ev x; obtain ⟨_, hv4_eval⟩ := h4_ev x
  have hS1_eq : ∀ i < m, natSum (termLists1.getD i []) (fun q => (lookup v0 q.1).toNat * q.2) =
      natSum (List.range n) (fun j => (lookup x (i * n + j)).toNat * (2 ^ j % p)) := fun i hi => by
    rw [show termLists1.getD i [] = (List.range n).map fun j => (i * n + j, 2 ^ j % p) from by simp [termLists1, hi],
      natSum_map_s3]
    refine natSum_range_congr fun j hj => ?_
    rw [hv0_at _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hi))]
  have hS1_le : ∀ i < m, natSum (termLists1.getD i []) (fun q => (lookup v0 q.1).toNat * q.2) ≤ n * (p - 1) :=
      fun i hi => by
    rw [hS1_eq i hi]
    calc natSum (List.range n) _ ≤ natSum (List.range n) (fun _ => p - 1) := natSum_range_le fun j _ =>
          Nat.le_trans (Nat.mul_le_mul_right _ (Bool.toNat_le _))
            (by rw [Nat.one_mul]; have := Nat.mod_lt (2 ^ j) (by omega : 0 < p); omega)
      _ = n * (p - 1) := natSum_range_const n (p - 1)
  have hS1_mod : ∀ i < m,
      natSum (termLists1.getD i []) (fun q => (lookup v0 q.1).toNat * q.2) % p = As.getD i 0 % p :=
      fun i hi => by
    have hAs_i : As.getD i 0 = bitsToNat ((x.drop (i * n)).take n) := by simp [As, hi]
    have hsub_len : ((x.drop (i * n)).take n).length = n := by
      rw [List.length_take, List.length_drop, hx]
      have : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi; rw [Nat.succ_mul] at this; omega
    rw [hS1_eq i hi, hAs_i, bitsToNat_mod_eq_natSum, hsub_len]; congr 1
    refine natSum_range_congr fun j hj => ?_
    have hmul : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi; rw [Nat.succ_mul] at hmul
    rw [lookup_eq_getElem (l := (x.drop (i * n)).take n) (by rw [hsub_len]; exact hj),
      lookup_eq_getElem (l := x) (by omega : i * n + j < x.length), List.getElem_take, List.getElem_drop]
  have hv1_bits : ∀ i < m, ∀ b < K,
      lookup v1 (st1.2.getD (i * (K + 1) + b) 0) = (dlog p (As.getD i 0)).testBit b := fun i hi b hb => by
    have hm := hv1_eval i (by rw [htl1]; exact hi) (hS1_le i hi) b (by rw [hpl1]; exact Nat.lt_succ_of_lt hb)
    have hpred : preds1.getD b (fun _ => false) = fun v => (dlog p v).testBit b := by
      rw [List.getD_eq_getElem _ _ (by rw [hpl1]; exact Nat.lt_succ_of_lt hb)]
      rw [show preds1[b]'(by rw [hpl1]; exact Nat.lt_succ_of_lt hb) = _ from
        List.getElem_append_left (by simp [hb])]; simp
    rw [hpl1, hpred] at hm; dsimp only [v0, v1] at hm ⊢
    rw [hm, ← dlog_mod_self p, hS1_mod i hi, dlog_mod_self p]
  have hv1_zero : ∀ i < m, lookup v1 (st1.2.getD (i * (K + 1) + K) 0) = decide (As.getD i 0 % p = 0) :=
      fun i hi => by
    have hm := hv1_eval i (by rw [htl1]; exact hi) (hS1_le i hi) K (by rw [hpl1]; exact Nat.lt_succ_self K)
    have hpred : preds1.getD K (fun _ => false) = fun v => decide (v % p = 0) := by
      rw [List.getD_eq_getElem _ _ (by rw [hpl1]; exact Nat.lt_succ_self K)]
      rw [show preds1[K]'(by rw [hpl1]; exact Nat.lt_succ_self K) = _ from
        List.getElem_append_right (by simp)]; simp
    rw [hpl1, hpred] at hm; dsimp only [v0, v1] at hm ⊢; rw [hm, hS1_mod i hi]
  let S2 := natSum (termLists2.getD 0 []) fun q => (lookup v1 q.1).toNat * q.2
  have hS2_eq : S2 = natSum (List.range m) fun i =>
      natSum (List.range K) fun b => (lookup v1 (st1.2.getD (i * (K + 1) + b) 0)).toNat * 2 ^ b := by
    dsimp only [S2]; rw [show termLists2.getD 0 [] = (List.range m).flatMap fun i =>
      (List.range K).map fun b => (st1.2.getD (i * (K + 1) + b) 0, 2 ^ b) from rfl, natSum_flatMap_s3]
    refine natSum_range_congr fun i _ => ?_; rw [natSum_map_s3]
  have hS2_le : S2 ≤ m * (2 ^ K - 1) := by
    rw [hS2_eq]
    calc natSum (List.range m) _ ≤ natSum (List.range m) (fun _ => natSum (List.range K) fun b => 2 ^ b) :=
          natSum_range_le fun i _ => natSum_range_le fun b _ =>
            Nat.le_trans (Nat.mul_le_mul_right _ (Bool.toNat_le _)) (by omega)
      _ = m * (2 ^ K - 1) := by rw [natSum_range_two_pow, natSum_range_const]
  have hv2_pow : ∀ b < outW, lookup v2 (st2.2.getD b 0) = (powMod (primRoot p) (S2 % (p - 1)) p).testBit b :=
      fun b hb => by
    have hm := hv2_eval 0 (by rw [htl2]; omega) hS2_le b (by rw [hpl2]; exact hb)
    have hpred : preds2.getD b (fun _ => false) = fun s => (powMod (primRoot p) (s % (p - 1)) p).testBit b := by
      rw [List.getD_eq_getElem _ _ (by rw [hpl2]; exact hb)]; simp [preds2]
    rw [Nat.zero_mul, Nat.zero_add, hpred] at hm; exact hm
  have hv3_az : lookup v3 anyZ = hasZeroMod p As := by
    have hidx : anyZ = st2.1.length := getD_range_map_add st2.1.length azGates.length 0 (by simp [azGates])
    have he := hv3_eval 0 (by simp [azGates])
    rw [show azGates[0]'(by simp [azGates]) = TC0GateOp.ltf
      ((List.range m).map fun i => st1.2.getD (i * (K + 1) + K) 0) (List.replicate m 1) 1 from rfl,
      Nat.add_zero] at he
    rw [hidx]; apply Bool.eq_iff_iff.mpr; dsimp only [v3]; rw [he]; dsimp only [TC0GateOp.eval]; rw [decide_eq_true_eq]
    have hrep_m : List.replicate m (1 : Int) =
        List.replicate ((List.range m).map fun i => st1.2.getD (i * (K + 1) + K) 0).length 1 := by simp
    rw [hrep_m, ltfWireSum_replicate_one, intSum_ltf_any_ge_one]; simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨w, ⟨i, hi, rfl⟩, hw1⟩
      rw [hv2_pre _ (hst1_w_lt i hi K (Nat.lt_succ_self K)), hv1_zero i hi, decide_eq_true_eq] at hw1
      simp only [hasZeroMod, List.any_eq_true, decide_eq_true_eq]
      exact ⟨As.getD i 0, by rw [List.getD_eq_getElem _ _ (by rw [hAs_len]; exact hi)]; exact List.getElem_mem _, hw1⟩
    · intro hz; simp only [hasZeroMod, List.any_eq_true, decide_eq_true_eq] at hz
      obtain ⟨a, ha_mem, hap⟩ := hz
      have ha_m : a ∈ (List.range m).map fun i => bitsToNat ((x.drop (i * n)).take n) := ha_mem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha_m
      rw [List.mem_range] at hi; refine ⟨st1.2.getD (i * (K + 1) + K) 0, ⟨i, hi, rfl⟩, ?_⟩
      rw [hv2_pre _ (hst1_w_lt i hi K (Nat.lt_succ_self K)), hv1_zero i hi, decide_eq_true_eq]
      simpa [As, hi] using hap
  apply eq_natToBits_of_lookup
  · dsimp only [TC0MultiCircuit.eval]; rw [List.length_map, h4_olen]; simp [outGates]
  · intro b hb; have h4_out : st4.2.length = outW := by rw [h4_olen]; simp [outGates]
    dsimp only [TC0MultiCircuit.eval]
    rw [lookup_eq_getElem (by rw [List.length_map, h4_out]; exact hb), List.getElem_map,
      ← List.getD_eq_getElem st4.2 0 (by rw [h4_out]; exact hb),
      show st4.2.getD b 0 = st3.1.length + b from
        getD_range_map_add st3.1.length outGates.length b (by simp [outGates, hb])]
    have he4 := hv4_eval b (by simp [outGates, hb])
    have helem : outGates[b]'(by simp [outGates, hb]) = TC0GateOp.ltf [st2.2.getD b 0, anyZ] [1, -1] 1 := by
      simp [outGates]
    rw [helem, eval_ltf2] at he4
    have hpre3 : lookup v3 (st2.2.getD b 0) = lookup v2 (st2.2.getD b 0) :=
      hv3_pre _ (by
        rw [List.getD_eq_getElem _ _ (by rw [h2_olen, htl2, hpl2, Nat.one_mul]; exact hb)]
        exact h2_olt _ (List.getElem_mem _))
    rw [hpre3, hv2_pow b hb, hv3_az] at he4
    change lookup v4 (st3.1.length + b) = _ at he4; rw [he4]
    by_cases hz : hasZeroMod p As = true
    · rw [hz, (iterModProd_eq_powMod_dlogSum hp As).1 hz, Nat.zero_testBit]
      cases (powMod (primRoot p) (S2 % (p - 1)) p).testBit b <;> rfl
    · have hnz : hasZeroMod p As = false := Bool.eq_false_iff.mpr hz
      have hS2_dlog : S2 = dlogSumMod p As := by
        rw [hS2_eq, dlogSumMod_eq_natSum,
          show As = (List.range m).map fun i => bitsToNat ((x.drop (i * n)).take n) from rfl, natSum_map_s3]
        refine natSum_range_congr fun i hi => ?_
        have hnz_i : (As.getD i 0) % p ≠ 0 := fun h0 => by
          apply hz; simp only [hasZeroMod, List.any_eq_true, decide_eq_true_eq]
          exact ⟨As.getD i 0,
            by rw [List.getD_eq_getElem _ _ (by rw [hAs_len]; exact hi)]; exact List.getElem_mem _, h0⟩
        have hlt_K : dlog p (As.getD i 0) < 2 ^ K := Nat.lt_of_lt_of_le (dlog_spec hp hnz_i).1 (by omega)
        calc natSum (List.range K) (fun b => (lookup v1 (st1.2.getD (i * (K + 1) + b) 0)).toNat * 2 ^ b)
            = natSum (List.range K) (fun b => ((dlog p (As.getD i 0)).testBit b).toNat * 2 ^ b) :=
              natSum_range_congr fun b hb => by rw [hv1_bits i hi b hb]
          _ = dlog p (As.getD i 0) := natSum_testBit_two_pow K _ hlt_K
          _ = dlog p (bitsToNat ((x.drop (i * n)).take n)) := by simp [As, hi]
      rw [hnz, hS2_dlog, ((iterModProd_eq_powMod_dlogSum hp As).2 hnz).1]
      cases (powMod (primRoot p) (dlogSumMod p As % (p - 1)) p).testBit b <;> rfl

end PNP.SmallPrimeCRTAndLogTableCore
