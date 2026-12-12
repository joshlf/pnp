/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CommunicationComplexityClassesCore
import PNP.PS17BeyondLogDisjTheorem

/-!
# Beyond-`log n` `MOD_3 ∘ XOR`, Eisenstein `ℤ[ω]` Box-Norms, & Two-Party Separations

This module formalizes Section 5 and Appendix A of Vladimir V. Podolskii and Alexander A. Sherstov,
*"Inner Product and Set Disjointness: Beyond Logarithmically Many Parties"* (ECCC Report No. 184,
2017; *ACM Transactions on Computation Theory* 12(4):24, 2020, `doi:10.1145/3428671`), together
with explicit `k = 2` randomized NOF / two-party `BPP^{cc}` separations:

1. **Eisenstein Ring Homomorphism `ℤ[ω] → ℂ` & Complex Box-Norm (`Lemma 5.1`, Appendix A):**
   - Defines `mod3RowXor`, `mod3XorSum`, and `mod3Xor` (`F_{n,k}` in Eq. `(5.1)`).
   - Builds the Eisenstein integer ring `ℤ[ω]` (`EisensteinInt`), exact homomorphism
     `eisensteinMod3 : ZMod 3 → ℂ` via `ω = -1/2 + i √3 / 2`, and proves the strict cylinder
     correlation bound `‖E_X[e(F_{n,k}(X)/3) χ(X)]‖ < exp(-n / 4^k)` (`Lemma 5.1`).

2. **`ℓ`-Cylinder Correlation & Communication Lower Bound (`Lemma 5.2`, `Theorem 5.3`):**
   - Reduces active-speaker `ℓ`-cylinder intersections to `l` coordinates via column XOR folding,
     proving `< exp(-n / 4^l)` (`Lemma 5.2`).
   - Constructs the factor-2 reweighted distribution `mod3HardDist` (`ν`), establishes
     `disc_ℓ(F_{n,k}, ν) < 2 exp(-n / 4^l)` (`Eq. (5.4)`), derives
     `(1 / 3) log_2 n - 1 / 3 ≤ R.cost` for all `n ≥ 1, k ≥ 1` (`Theorem 5.3`, Eq. `(5.5)`),
     and deduces the `k = 2` linear bound `n ≤ 16 * R.cost + 32`.

3. **Simultaneous `O(log n + 1)` Upper Bound (`Theorem 5.4`, `[PS17-E2]`):**
   - Constructs `mod3SumProto` of cost `2k` and error `≤ m / 2^k` from the degree-`(k - 1)` `ZMod 3`
     polynomial `p_u` (`Eq. (5.6)–(5.7)`).
   - Proves `ps17_mod3_simultaneous_ub` for all `n ≥ 1`, `k ≥ 2`, `k ≥ log_2 n` via column folding
     (`4n ≤ 2^k`), deterministic small-`n` communication (`n < 20`), and `5`-block amplification
     (`n ≥ 20`), alongside the explicit `k = 1` impossibility witness (`mod3Xor_one_party_impossible`).

4. **Two-Party `∉ InBPPcc` Separations (`GIP_{n,2}`, `DISJ_{n,2}`, `MOD_3 ∘ XOR_{n,2}`):**
   - Bridges `PubRandProtocol` to `RandNOFProtocol 2` and proves `¬ InBPPcc` for `gip2CommFamily`,
     `disj2CommFamily`, and `mod3Xor2CommFamily`.
-/

set_option autoImplicit false

namespace PNP.PS17Mod3EisensteinTheorem

open scoped BigOperators
open Finset
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.SherstovDirectionalDerivNOFDisjCore (RandNOFProtocol)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.CommunicationComplexityClassesCore
open PNP.PS17CylinderAndGIPCore
open PNP.PS17BeyondLogDisjCore
open PNP.PS17BeyondLogDisjTheorem

private theorem dite_t {α : Type*} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by simp [h]

private theorem dite_f {α : Type*} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α}
    (h : ¬ p) : (if hp : p then a hp else b hp) = b h := by simp [h]

/-! ## Section 1: `MOD_3 ∘ XOR`, Eisenstein Integers `ℤ[ω]`, & Appendix A (`Lemma 5.1`) -/

/-- Row parity in `ZMod 3`: `0` when the row XOR is `false`, `1` when `true`. -/
def mod3RowXor {k : Nat} (u : Fin k → Bool) : ZMod 3 :=
  if xorFinset Finset.univ u then 1 else 0

/-- Modulo-`3` sum of the row parities of an `n × k` Boolean matrix `X` (`Eq. (5.1)`). -/
def mod3XorSum (k n : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : ZMod 3 :=
  ∑ i : Fin n, mod3RowXor (fun j => X j i)

/-- The `k`-party function `F_{n,k} = MOD_3 ∘ XOR` (`true` iff `mod3XorSum k n X = 0`, Eq. `(5.1)`). -/
def mod3Xor (k n : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : Bool :=
  decide (mod3XorSum k n X = 0)

/-- Exact Eisenstein integer `a + b · ω` (`ω² + ω + 1 = 0`). -/
@[ext]
structure EisensteinInt where
  -- Integer coefficient of `1`.
  a : Int
  -- Integer coefficient of `ω`.
  b : Int
  deriving DecidableEq

/-- The primitive cube root `ω = 0 + 1 · ω` in `ℤ[ω]`. -/
def EisensteinInt.omega : EisensteinInt :=
  ⟨0, 1⟩

/-- Addition in `ℤ[ω]`. -/
def EisensteinInt.add (x y : EisensteinInt) : EisensteinInt :=
  ⟨x.a + y.a, x.b + y.b⟩

/-- Multiplication in `ℤ[ω]` reducing `ω² = -1 - ω`. -/
def EisensteinInt.mul (x y : EisensteinInt) : EisensteinInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Complex conjugation in `ℤ[ω]` (`ω̄ = ω² = -1 - ω`). -/
def EisensteinInt.conj (x : EisensteinInt) : EisensteinInt :=
  ⟨x.a - x.b, -x.b⟩

/-- Complex primitive cube root of unity `ω = -1 / 2 + i √3 / 2`. -/
noncomputable def comega : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- Ring embedding `ℤ[ω] → ℂ` sending `⟨a, b⟩ ↦ a + b · ω`. -/
noncomputable def EisensteinInt.toComplex (x : EisensteinInt) : ℂ :=
  (x.a : ℂ) + (x.b : ℂ) * comega

/-- Closed form `ω² = -1 - ω` in `ℂ`. -/
theorem comega_sq : comega * comega = -1 - comega := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> dsimp only [comega] <;> simp only [Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  · nlinarith [hsq]
  · ring

/-- Closed form `ω³ = 1` in `ℂ`. -/
theorem comega_cube : comega * (comega * comega) = 1 := by
  rw [comega_sq]
  calc comega * (-1 - comega) = -comega - comega * comega := by ring
    _ = -comega - (-1 - comega) := by rw [comega_sq]
    _ = 1 := by ring

/-- Complex conjugate of `ω` equals `ω² = -1 - ω`. -/
theorem star_comega : starRingEnd ℂ comega = -1 - comega := by
  apply Complex.ext <;> dsimp only [comega] <;>
    simp only [Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im] <;> ring

/-- `EisensteinInt.toComplex` respects multiplication. -/
theorem EisensteinInt.toComplex_mul (x y : EisensteinInt) :
    (x.mul y).toComplex = x.toComplex * y.toComplex := by
  dsimp only [EisensteinInt.mul, EisensteinInt.toComplex]
  push_cast
  calc ((x.a : ℂ) * (y.a : ℂ) - (x.b : ℂ) * (y.b : ℂ)) +
        ((x.a : ℂ) * (y.b : ℂ) + (x.b : ℂ) * (y.a : ℂ) - (x.b : ℂ) * (y.b : ℂ)) * comega
      = (x.a : ℂ) * (y.a : ℂ) + ((x.a : ℂ) * (y.b : ℂ) + (x.b : ℂ) * (y.a : ℂ)) * comega +
          (x.b : ℂ) * (y.b : ℂ) * (-1 - comega) := by ring
    _ = (x.a : ℂ) * (y.a : ℂ) + ((x.a : ℂ) * (y.b : ℂ) + (x.b : ℂ) * (y.a : ℂ)) * comega +
          (x.b : ℂ) * (y.b : ℂ) * (comega * comega) := by rw [comega_sq]
    _ = ((x.a : ℂ) + (x.b : ℂ) * comega) * ((y.a : ℂ) + (y.b : ℂ) * comega) := by ring

/-- `EisensteinInt.toComplex` respects conjugation. -/
theorem EisensteinInt.toComplex_conj (x : EisensteinInt) :
    x.conj.toComplex = starRingEnd ℂ x.toComplex := by
  dsimp only [EisensteinInt.conj, EisensteinInt.toComplex]
  push_cast
  rw [map_add, map_mul, map_intCast, map_intCast, star_comega]
  ring

/-- Additive character `z ↦ e(z / 3) = ω ^ z` on `ZMod 3` valued in `ℤ[ω]`. -/
def eisensteinCharZMod3 (z : ZMod 3) : EisensteinInt :=
  if z = 0 then ⟨1, 0⟩ else if z = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩

/-- Complex additive character `e(z / 3)` on `ZMod 3` realized via `ℤ[ω] → ℂ`. -/
noncomputable def eisensteinMod3 (z : ZMod 3) : ℂ :=
  (eisensteinCharZMod3 z).toComplex

/-- `eisensteinMod3 0 = 1`. -/
@[simp] theorem eisensteinMod3_zero : eisensteinMod3 0 = 1 := by
  simp [eisensteinMod3, eisensteinCharZMod3, EisensteinInt.toComplex]

/-- Multiplicativity of `eisensteinMod3`: `e((a + b) / 3) = e(a / 3) · e(b / 3)`. -/
theorem eisensteinMod3_add (a b : ZMod 3) :
    eisensteinMod3 (a + b) = eisensteinMod3 a * eisensteinMod3 b := by
  rw [eisensteinMod3, eisensteinMod3, eisensteinMod3, ← EisensteinInt.toComplex_mul]
  congr 1
  fin_cases a <;> fin_cases b <;> decide

/-- Conjugation identity `e(-a / 3) = conj (e(a / 3))`. -/
theorem eisensteinMod3_neg (a : ZMod 3) :
    eisensteinMod3 (-a) = starRingEnd ℂ (eisensteinMod3 a) := by
  rw [eisensteinMod3, eisensteinMod3, ← EisensteinInt.toComplex_conj]
  congr 1
  fin_cases a <;> decide

/-- `∏ i, e(f i / 3) = e((∑ i, f i) / 3)`. -/
theorem prod_eisensteinMod3 {ι : Type*} (s : Finset ι) (f : ι → ZMod 3) :
    (∏ i ∈ s, eisensteinMod3 (f i)) = eisensteinMod3 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, eisensteinMod3_add]

/-- Conjugate-pair sum `e(a / 3) + e(-a / 3)` equals `2` for `a = 0` and `-1` for `a ≠ 0`. -/
theorem eisensteinMod3_add_neg (a : ZMod 3) :
    eisensteinMod3 a + eisensteinMod3 (-a) = if a = 0 then (2 : ℂ) else -1 := by
  have h0 : eisensteinMod3 0 = 1 := by
    dsimp only [eisensteinMod3, eisensteinCharZMod3, EisensteinInt.toComplex]
    rw [ite_t rfl]; simp
  have h1 : eisensteinMod3 1 = comega := by
    dsimp only [eisensteinMod3, eisensteinCharZMod3, EisensteinInt.toComplex]
    rw [ite_f (by decide : (1 : ZMod 3) ≠ 0), ite_t rfl]; simp
  have h2 : eisensteinMod3 2 = -1 - comega := by
    dsimp only [eisensteinMod3, eisensteinCharZMod3, EisensteinInt.toComplex]
    rw [ite_f (by decide : (2 : ZMod 3) ≠ 0), ite_f (by decide : (2 : ZMod 3) ≠ 1)]
    simp; ring
  have hcase : a = 0 ∨ a = 1 ∨ a = 2 := by
    fin_cases a
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  rcases hcase with rfl | rfl | rfl
  · rw [show (-0 : ZMod 3) = 0 from rfl, h0, ite_t rfl]; norm_num
  · rw [show (-1 : ZMod 3) = 2 by decide, h1, h2, ite_f (by decide : (1 : ZMod 3) ≠ 0)]; ring
  · rw [show (-2 : ZMod 3) = 1 by decide, h1, h2, ite_f (by decide : (2 : ZMod 3) ≠ 0)]; ring

private theorem conjIfOdd_eisensteinMod3 (b : Bool) (a : ZMod 3) :
    conjIfOdd b (eisensteinMod3 a) = eisensteinMod3 (if b then a else -a) := by
  cases b
  · simp [conjIfOdd, eisensteinMod3_neg]
  · simp [conjIfOdd]

private theorem mod3RowXor_eq_sgn_sub_one {k : Nat} (u : Fin k → Bool) :
    mod3RowXor u = (BPSNOFDiscrepancyAndGIPBounds.sgn (xorFinset Finset.univ u) : ZMod 3) - 1 := by
  dsimp only [mod3RowXor]
  cases hx : xorFinset Finset.univ u
  · simp [BPSNOFDiscrepancyAndGIPBounds.sgn]
  · simp [BPSNOFDiscrepancyAndGIPBounds.sgn]; decide

private theorem sgn_zmod3_prod {k : Nat} (u : Fin k → Bool) :
    ((BPSNOFDiscrepancyAndGIPBounds.sgn (xorFinset Finset.univ u) : Int) : ZMod 3) =
      ∏ j : Fin k, (BPSNOFDiscrepancyAndGIPBounds.sgn (u j) : ZMod 3) := by
  rw [sgn_xorFinset]
  push_cast
  rfl

private theorem boxHammingEven_sgn_zmod3 (m : Nat) (z : Fin (m + 1) → Bool) :
    (if boxHammingEven (m + 1) z then (1 : ZMod 3) else -1) =
      ∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3) := by
  have h1 : (if boxHammingEven (m + 1) z then (1 : Int) else -1) =
      ∏ j : Fin (m + 1), BPSNOFDiscrepancyAndGIPBounds.sgn (z j) := by
    let S := Finset.univ.filter fun j : Fin (m + 1) => z j = true
    have hprod : (∏ j : Fin (m + 1), BPSNOFDiscrepancyAndGIPBounds.sgn (z j)) =
        (-1 : Int) ^ S.card := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin (m + 1))))
        (fun j => z j = true)]
      have hT : (∏ j ∈ S, BPSNOFDiscrepancyAndGIPBounds.sgn (z j)) = (-1 : Int) ^ S.card := by
        calc (∏ j ∈ S, BPSNOFDiscrepancyAndGIPBounds.sgn (z j))
            = ∏ _j ∈ S, (-1 : Int) := Finset.prod_congr rfl fun j hj => by
                rw [(Finset.mem_filter.mp hj).2]; rfl
          _ = (-1 : Int) ^ S.card := Finset.prod_const (-1 : Int)
      have hF : (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ z j = true),
          BPSNOFDiscrepancyAndGIPBounds.sgn (z j)) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hjf : z j = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2
        rw [hjf]; rfl
      rw [hT, hF, mul_one]
    rw [hprod]
    dsimp only [boxHammingEven]
    change (if decide (S.card % 2 = 0) then (1 : Int) else -1) = (-1 : Int) ^ S.card
    rcases Nat.even_or_odd' S.card with ⟨t, ht | ht⟩
    · rw [ht, decide_eq_true (by omega), ite_t rfl, pow_mul, neg_one_sq, one_pow]
    · rw [ht, decide_eq_false (by omega), ite_f Bool.false_ne_true, pow_add, pow_mul, neg_one_sq,
        one_pow, one_mul, pow_one]
  have hcast := congrArg (Int.cast : Int → ZMod 3) h1
  push_cast at hcast
  split_ifs at hcast with hc <;> simpa [hc] using hcast

/-- **Appendix A (`Lemma 5.1`, `mod3_cyl_complex_corr_lt_exp`):**
For every `n ≥ 1`, `k ≥ 1`, and cylinder intersection `C : CylPred k (fun _ => Fin n → Bool)`,
the normalized complex `MOD_3 ∘ XOR` correlation is strictly less than `exp(-n / 4^k)`. -/
theorem mod3_cyl_complex_corr_lt_exp {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (C : CylPred k (fun _ => Fin n → Bool)) :
    ‖∑ X : NOFDomain k (fun _ => Fin n → Bool),
        eisensteinMod3 (mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0)‖ /
        (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ) <
      Real.exp (-(n : ℝ) / 4 ^ k) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  let U : Fin (m + 1) → Type := fun _ => Fin n → Bool
  let φ : NOFDomain (m + 1) U → ℂ := fun X => eisensteinMod3 (mod3XorSum (m + 1) n X)
  have hUpos : ∀ j, 0 < Fintype.card (U j) := fun _ => Fintype.card_pos
  have hexp := fact_A1_complex_expect hUpos φ C
  let rowKernel (v₀ v₁ : Fin (m + 1) → Bool) : ℂ :=
    ∏ z : Fin (m + 1) → Bool,
      conjIfOdd (boxHammingEven (m + 1) z) (eisensteinMod3 (mod3RowXor fun j => if z j then v₁ j else v₀ j))
  have hconjIfOdd_prod : ∀ (b : Bool) (s : Finset (Fin n)) (f : Fin n → ℂ),
      conjIfOdd b (∏ i ∈ s, f i) = ∏ i ∈ s, conjIfOdd b (f i) := by
    intro b s f
    cases b <;> simp [conjIfOdd, map_prod]
  have hprod_split (u₀ u₁ : NOFDomain (m + 1) U) :
      (∏ z : Fin (m + 1) → Bool, conjIfOdd (boxHammingEven (m + 1) z) (φ (boxCorner u₀ u₁ z))) =
        ∏ i : Fin n, rowKernel (fun j => u₀ j i) (fun j => u₁ j i) := by
    have hpt (z : Fin (m + 1) → Bool) :
        conjIfOdd (boxHammingEven (m + 1) z) (φ (boxCorner u₀ u₁ z)) =
          ∏ i : Fin n, conjIfOdd (boxHammingEven (m + 1) z)
            (eisensteinMod3 (mod3RowXor fun j => if z j then u₁ j i else u₀ j i)) := by
      dsimp only [φ, mod3XorSum, boxCorner]
      rw [← prod_eisensteinMod3, hconjIfOdd_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 3
      funext j
      split_ifs <;> rfl
    simp_rw [hpt]
    exact Finset.prod_comm (s := (Finset.univ : Finset (Fin (m + 1) → Bool)))
      (t := (Finset.univ : Finset (Fin n)))
  have hbox_eq : complexBoxSum φ = (∑ v₀ : Fin (m + 1) → Bool, ∑ v₁ : Fin (m + 1) → Bool, rowKernel v₀ v₁) ^ n := by
    let eR : NOFDomain (m + 1) U ≃ (Fin n → Fin (m + 1) → Bool) :=
      { toFun := fun X i j => X j i, invFun := fun Y j i => Y i j
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    dsimp only [complexBoxSum]
    simp_rw [hprod_split]
    rw [Fintype.sum_equiv eR
      (fun u₀ => ∑ u₁ : NOFDomain (m + 1) U, ∏ i : Fin n, rowKernel (fun j => u₀ j i) (fun j => u₁ j i))
      (fun X₀ => ∑ u₁ : NOFDomain (m + 1) U, ∏ i : Fin n, rowKernel (X₀ i) (fun j => u₁ j i))
      fun _ => rfl]
    have hinner_eq (X₀ : Fin n → Fin (m + 1) → Bool) :
        (∑ u₁ : NOFDomain (m + 1) U, ∏ i : Fin n, rowKernel (X₀ i) (fun j => u₁ j i)) =
          ∏ i : Fin n, ∑ v₁ : Fin (m + 1) → Bool, rowKernel (X₀ i) v₁ := by
      rw [Fintype.sum_equiv eR
        (fun u₁ => ∏ i : Fin n, rowKernel (X₀ i) (fun j => u₁ j i))
        (fun Y₁ => ∏ i : Fin n, rowKernel (X₀ i) (Y₁ i)) (fun _ => rfl),
        ← Fintype.prod_sum (fun i v₁ => rowKernel (X₀ i) v₁)]
    simp_rw [hinner_eq]
    rw [← Fintype.prod_sum (fun (_ : Fin n) v₀ => ∑ v₁ : Fin (m + 1) → Bool, rowKernel v₀ v₁),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrow_agree (v₀ v₁ : Fin (m + 1) → Bool) (hnot : ¬ ∀ j, v₀ j ≠ v₁ j) : rowKernel v₀ v₁ = 1 := by
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    let flipZ : (Fin (m + 1) → Bool) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun z j => if j = j₀ then !z j else z j
        invFun := fun z j => if j = j₀ then !z j else z j
        left_inv := fun z => funext fun j => by by_cases h : j = j₀ <;> simp [h]
        right_inv := fun z => funext fun j => by by_cases h : j = j₀ <;> simp [h] }
    have hsame (z : Fin (m + 1) → Bool) :
        (fun j => if flipZ z j then v₁ j else v₀ j) = (fun j => if z j then v₁ j else v₀ j) := by
      funext j
      by_cases hj : j = j₀
      · subst hj; simp [flipZ, hj₀]
      · simp [flipZ, hj]
    have hpar (z : Fin (m + 1) → Bool) :
        boxHammingEven (m + 1) (flipZ z) = !(boxHammingEven (m + 1) z) := by
      have hflip_p : (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (flipZ z j) : ZMod 3)) =
          -(∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) := by
        rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin (m + 1))) _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase (Finset.univ : Finset (Fin (m + 1))) _ (Finset.mem_univ j₀)]
        have hrest : (∏ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase j₀,
            (BPSNOFDiscrepancyAndGIPBounds.sgn (flipZ z j) : ZMod 3)) =
            ∏ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase j₀,
              (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3) :=
          Finset.prod_congr rfl fun j hj => by simp [flipZ, (Finset.mem_erase.mp hj).1]
        rw [hrest, show flipZ z j₀ = !z j₀ by simp [flipZ]]
        cases z j₀ <;> simp [BPSNOFDiscrepancyAndGIPBounds.sgn]
      have hb1 := boxHammingEven_sgn_zmod3 m (flipZ z)
      have hb0 := boxHammingEven_sgn_zmod3 m z
      rw [hflip_p, ← hb0] at hb1
      cases hc1 : boxHammingEven (m + 1) (flipZ z) <;> cases hc0 : boxHammingEven (m + 1) z
      · rw [hc1, hc0] at hb1; exfalso; revert hb1; decide
      · rfl
      · rfl
      · rw [hc1, hc0] at hb1; exfalso; revert hb1; decide
    dsimp only [rowKernel]
    simp_rw [conjIfOdd_eisensteinMod3, prod_eisensteinMod3]
    have hzero : (∑ z : Fin (m + 1) → Bool,
        if boxHammingEven (m + 1) z then mod3RowXor (fun j => if z j then v₁ j else v₀ j)
        else -mod3RowXor (fun j => if z j then v₁ j else v₀ j)) = 0 := by
      let term (z : Fin (m + 1) → Bool) : ZMod 3 :=
        if boxHammingEven (m + 1) z then mod3RowXor (fun j => if z j then v₁ j else v₀ j)
        else -mod3RowXor (fun j => if z j then v₁ j else v₀ j)
      have hneg (z : Fin (m + 1) → Bool) : term (flipZ z) = -term z := by
        dsimp only [term]
        rw [hpar, hsame]
        cases boxHammingEven (m + 1) z <;> simp
      have h2sum : (2 : ZMod 3) * (∑ z : Fin (m + 1) → Bool, term z) = 0 := by
        have hswap : (∑ z : Fin (m + 1) → Bool, term z) + (∑ z : Fin (m + 1) → Bool, term (flipZ z)) =
            ∑ z : Fin (m + 1) → Bool, (term z + term (flipZ z)) := Finset.sum_add_distrib.symm
        rw [Fintype.sum_equiv flipZ _ term (fun _ => rfl)] at hswap
        have hz0 : (∑ z : Fin (m + 1) → Bool, (term z + term (flipZ z))) = 0 :=
          Finset.sum_eq_zero fun z _ => by rw [hneg z, add_neg_cancel]
        rw [hz0] at hswap
        calc (2 : ZMod 3) * ∑ z, term z = (∑ z, term z) + (∑ z, term z) := by ring
          _ = 0 := hswap
      have hinv : (2 : ZMod 3) * (2 : ZMod 3) = 1 := by decide
      calc (∑ z : Fin (m + 1) → Bool, term z)
          = (2 : ZMod 3) * ((2 : ZMod 3) * ∑ z, term z) := by rw [← mul_assoc, hinv, one_mul]
        _ = 0 := by rw [h2sum, mul_zero]
    rw [hzero, eisensteinMod3_zero]
  have hrow_disagree (v₀ : Fin (m + 1) → Bool) :
      rowKernel v₀ (fun j => !v₀ j) =
        eisensteinMod3 (((2 ^ (m + 1) : Nat) : ZMod 3) *
          ∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3)) := by
    dsimp only [rowKernel]
    simp_rw [conjIfOdd_eisensteinMod3, prod_eisensteinMod3]
    congr 1
    have hpt (z : Fin (m + 1) → Bool) :
        (if boxHammingEven (m + 1) z then mod3RowXor (fun j => if z j then !v₀ j else v₀ j)
         else -mod3RowXor (fun j => if z j then !v₀ j else v₀ j)) =
        (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3)) -
          (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) := by
      have hbx : (fun j : Fin (m + 1) => if z j then !v₀ j else v₀ j) = fun j => xor (v₀ j) (z j) := by
        funext j; cases v₀ j <;> cases z j <;> rfl
      rw [hbx, mod3RowXor_eq_sgn_sub_one, sgn_zmod3_prod]
      have hmul : (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (xor (v₀ j) (z j)) : ZMod 3)) =
          (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3)) *
            (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) := by
        simp_rw [sgn_xor, Int.cast_mul, Finset.prod_mul_distrib]
      have hsq : (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) *
          (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun j _ => ?_
        cases z j <;> simp [BPSNOFDiscrepancyAndGIPBounds.sgn]
      have hpar := boxHammingEven_sgn_zmod3 m z
      have hif : (if boxHammingEven (m + 1) z then
            (∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (xor (v₀ j) (z j)) : ZMod 3)) - 1
          else -((∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (xor (v₀ j) (z j)) : ZMod 3)) - 1)) =
          (if boxHammingEven (m + 1) z then (1 : ZMod 3) else -1) *
            ((∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (xor (v₀ j) (z j)) : ZMod 3)) - 1) := by
        cases boxHammingEven (m + 1) z <;> simp
      rw [hif, hpar, hmul]
      calc (∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) *
            ((∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3)) *
              (∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) - 1)
          = (∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3)) *
              ((∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) *
                (∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3))) -
              ∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3) := by ring
        _ = (∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3)) -
              ∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3) := by rw [hsq, mul_one]
    have halt : (∑ z : Fin (m + 1) → Bool,
        ∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) = 0 := by
      let fl0 : (Fin (m + 1) → Bool) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun z j => if j = 0 then !z j else z j
          invFun := fun z j => if j = 0 then !z j else z j
          left_inv := fun z => funext fun j => by by_cases h : j = 0 <;> simp [h]
          right_inv := fun z => funext fun j => by by_cases h : j = 0 <;> simp [h] }
      have hfneg (z : Fin (m + 1) → Bool) :
          (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (fl0 z j) : ZMod 3)) =
            -(∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) := by
        rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin (m + 1))) _ (Finset.mem_univ 0),
          ← Finset.mul_prod_erase (Finset.univ : Finset (Fin (m + 1))) _ (Finset.mem_univ 0)]
        have hrest : (∏ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0,
            (BPSNOFDiscrepancyAndGIPBounds.sgn (fl0 z j) : ZMod 3)) =
            ∏ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0,
              (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3) :=
          Finset.prod_congr rfl fun j hj => by simp [fl0, (Finset.mem_erase.mp hj).1]
        rw [hrest, show fl0 z 0 = !z 0 by simp [fl0]]
        cases z 0 <;> simp [BPSNOFDiscrepancyAndGIPBounds.sgn]
      have hsum2 : (2 : ZMod 3) * (∑ z : Fin (m + 1) → Bool,
          ∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) = 0 := by
        have hfl_sum : (∑ z : Fin (m + 1) → Bool,
            ∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (fl0 z j) : ZMod 3)) =
            ∑ z : Fin (m + 1) → Bool,
              ∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3) :=
          Fintype.sum_equiv fl0 (fun z => ∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (fl0 z j) : ZMod 3))
            (fun z => ∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) (fun _ => rfl)
        calc (2 : ZMod 3) * ∑ z, _
            = (∑ z, _) + ∑ z, ∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (fl0 z j) : ZMod 3) := by
                rw [hfl_sum]; ring
          _ = ∑ z, ((∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3)) +
                ∏ j, (BPSNOFDiscrepancyAndGIPBounds.sgn (fl0 z j) : ZMod 3)) :=
                Finset.sum_add_distrib.symm
          _ = 0 := Finset.sum_eq_zero fun z _ => by rw [hfneg z, add_neg_cancel]
      have hinv : (2 : ZMod 3) * (2 : ZMod 3) = 1 := by decide
      calc (∑ z : Fin (m + 1) → Bool,
            ∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (z j) : ZMod 3))
          = (2 : ZMod 3) * ((2 : ZMod 3) * ∑ z, _) := by rw [← mul_assoc, hinv, one_mul]
        _ = 0 := by rw [hsum2, mul_zero]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, halt, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have hrow_sum :
      (∑ v₀ : Fin (m + 1) → Bool, ∑ v₁ : Fin (m + 1) → Bool, rowKernel v₀ v₁) =
        ((4 ^ (m + 1) - 3 * 2 ^ m : Nat) : ℂ) := by
    have hinner (v₀ : Fin (m + 1) → Bool) :
        (∑ v₁ : Fin (m + 1) → Bool, rowKernel v₀ v₁) =
          ((2 ^ (m + 1) - 1 : Nat) : ℂ) + rowKernel v₀ (fun j => !v₀ j) := by
      have hmem : (fun j => !v₀ j) ∈ (Finset.univ : Finset (Fin (m + 1) → Bool)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1) → Bool)) _ hmem]
      have hother : (∑ v₁ ∈ (Finset.univ : Finset (Fin (m + 1) → Bool)).erase (fun j => !v₀ j),
          rowKernel v₀ v₁) = ((2 ^ (m + 1) - 1 : Nat) : ℂ) := by
        have hpt (v₁ : Fin (m + 1) → Bool)
            (hv₁ : v₁ ∈ (Finset.univ : Finset (Fin (m + 1) → Bool)).erase (fun j => !v₀ j)) :
            rowKernel v₀ v₁ = 1 := by
          refine hrow_agree v₀ v₁ fun hall => (Finset.mem_erase.mp hv₁).1 ?_
          funext j; have := hall j; cases h0 : v₀ j <;> cases h1 : v₁ j <;> simp_all
        rw [Finset.sum_congr rfl hpt, Finset.sum_const,
          Finset.card_erase_of_mem hmem, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hother, add_comm]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hconst_sum : (∑ _v₀ : Fin (m + 1) → Bool, ((2 ^ (m + 1) - 1 : Nat) : ℂ)) =
        ((2 ^ (m + 1) * (2 ^ (m + 1) - 1) : Nat) : ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; ring
    have hdis_sum : (∑ v₀ : Fin (m + 1) → Bool, rowKernel v₀ (fun j => !v₀ j)) =
        -((2 ^ m : Nat) : ℂ) := by
      let fl0 : (Fin (m + 1) → Bool) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun v j => if j = 0 then !v j else v j
          invFun := fun v j => if j = 0 then !v j else v j
          left_inv := fun v => funext fun j => by by_cases h : j = 0 <;> simp [h]
          right_inv := fun v => funext fun j => by by_cases h : j = 0 <;> simp [h] }
      have hpair (v₀ : Fin (m + 1) → Bool) :
          rowKernel v₀ (fun j => !v₀ j) + rowKernel (fl0 v₀) (fun j => !fl0 v₀ j) = -1 := by
        rw [hrow_disagree v₀, hrow_disagree (fl0 v₀)]
        have hfl : (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (fl0 v₀ j) : ZMod 3)) =
            -(∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3)) := by
          rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin (m + 1))) _ (Finset.mem_univ 0),
            ← Finset.mul_prod_erase (Finset.univ : Finset (Fin (m + 1))) _ (Finset.mem_univ 0)]
          have hrest : (∏ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0,
              (BPSNOFDiscrepancyAndGIPBounds.sgn (fl0 v₀ j) : ZMod 3)) =
              ∏ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0,
                (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3) :=
            Finset.prod_congr rfl fun j hj => by simp [fl0, (Finset.mem_erase.mp hj).1]
          rw [hrest, show fl0 v₀ 0 = !v₀ 0 by simp [fl0]]
          cases v₀ 0 <;> simp [BPSNOFDiscrepancyAndGIPBounds.sgn]
        rw [hfl, mul_neg, eisensteinMod3_add_neg]
        have hnz : ((2 ^ (m + 1) : Nat) : ZMod 3) *
            ∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3) ≠ 0 := by
          have h2nz : ((2 ^ (m + 1) : Nat) : ZMod 3) ≠ 0 := by
            intro h
            have hdvd : 3 ∣ 2 ^ (m + 1) := (ZMod.natCast_eq_zero_iff (2 ^ (m + 1)) 3).mp h
            exact absurd (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) hdvd) (by decide)
          have hpnz : (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3)) ≠ 0 := by
            intro h
            rcases prod_sgn_eq_one_or_neg_one Finset.univ v₀ with hp | hp
            · have : (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3)) = 1 := by
                have := congrArg (Int.cast : Int → ZMod 3) hp
                push_cast at this; exact this
              rw [this] at h; revert h; decide
            · have : (∏ j : Fin (m + 1), (BPSNOFDiscrepancyAndGIPBounds.sgn (v₀ j) : ZMod 3)) = -1 := by
                have := congrArg (Int.cast : Int → ZMod 3) hp
                push_cast at this; exact this
              rw [this] at h; revert h; decide
          exact mul_ne_zero h2nz hpnz
        exact ite_f hnz
      have h2eq : 2 * (∑ v₀ : Fin (m + 1) → Bool, rowKernel v₀ (fun j => !v₀ j)) =
          -((2 ^ (m + 1) : Nat) : ℂ) := by
        have hfl_sum : (∑ v₀ : Fin (m + 1) → Bool, rowKernel (fl0 v₀) (fun j => !fl0 v₀ j)) =
            ∑ v₀ : Fin (m + 1) → Bool, rowKernel v₀ (fun j => !v₀ j) :=
          Fintype.sum_equiv fl0 (fun v₀ => rowKernel (fl0 v₀) (fun j => !fl0 v₀ j))
            (fun v₀ => rowKernel v₀ (fun j => !v₀ j)) (fun _ => rfl)
        calc 2 * (∑ v₀, rowKernel v₀ (fun j => !v₀ j))
            = (∑ v₀, rowKernel v₀ (fun j => !v₀ j)) +
                ∑ v₀, rowKernel (fl0 v₀) (fun j => !fl0 v₀ j) := by rw [hfl_sum]; ring
          _ = ∑ v₀, (rowKernel v₀ (fun j => !v₀ j) + rowKernel (fl0 v₀) (fun j => !fl0 v₀ j)) :=
                Finset.sum_add_distrib.symm
          _ = ∑ _v₀ : Fin (m + 1) → Bool, (-1 : ℂ) := Finset.sum_congr rfl fun v₀ _ => hpair v₀
          _ = -((2 ^ (m + 1) : Nat) : ℂ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin, nsmul_eq_mul]
                push_cast; ring
      have hpow2 : ((2 ^ (m + 1) : Nat) : ℂ) = 2 * ((2 ^ m : Nat) : ℂ) := by
        rw [pow_succ']; push_cast; ring
      rw [hpow2] at h2eq
      linear_combination h2eq / 2
    rw [hconst_sum, hdis_sum]
    have h4le : 3 * 2 ^ m ≤ 4 ^ (m + 1) := by
      rw [show (4 : Nat) ^ (m + 1) = 4 * (2 ^ m) * (2 ^ m) by
        rw [show (4 : Nat) = 2 * 2 by decide, mul_pow, ← pow_add]; ring]
      nlinarith [Nat.one_le_pow m 2 (by decide)]
    have h2le : 2 ^ (m + 1) ≤ 2 ^ (m + 1) * (2 ^ (m + 1) - 1) :=
      Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))
    have h2m_le : 2 ^ m ≤ 2 ^ (m + 1) * (2 ^ (m + 1) - 1) :=
      le_trans (by rw [pow_succ']; omega) h2le
    have hnat : 2 ^ (m + 1) * (2 ^ (m + 1) - 1) - 2 ^ m = 4 ^ (m + 1) - 3 * 2 ^ m := by
      zify [h4le, h2m_le, Nat.one_le_pow (m + 1) 2 (by decide)]
      have h2m : (2 : Int) ^ (m + 1) = 2 * (2 : Int) ^ m := pow_succ' 2 m
      have h4i : (4 : Int) ^ (m + 1) = (2 * (2 : Int) ^ m) ^ 2 := by
        calc (4 : Int) ^ (m + 1) = ((2 : Int) ^ 2) ^ (m + 1) := by norm_num
          _ = (2 : Int) ^ (2 * (m + 1)) := by rw [← pow_mul]
          _ = ((2 : Int) ^ (m + 1)) ^ 2 := by rw [mul_comm, pow_mul]
          _ = (2 * (2 : Int) ^ m) ^ 2 := by rw [h2m]
      rw [h4i, h2m]
      ring
    rw [← hnat, Nat.cast_sub h2m_le]
    ring
  have hre_div : (complexBoxSum φ).re / (Fintype.card (NOFDomain (m + 1) U) : ℝ) ^ 2 =
      (1 - 3 / (2 : ℝ) ^ (m + 2)) ^ n := by
    rw [hbox_eq, hrow_sum]
    have hre : ((((4 ^ (m + 1) - 3 * 2 ^ m : Nat) : ℂ) ^ n)).re =
        ((4 ^ (m + 1) - 3 * 2 ^ m : Nat) : ℝ) ^ n := by
      have : (((4 ^ (m + 1) - 3 * 2 ^ m : Nat) : ℂ) ^ n) =
          ((((4 ^ (m + 1) - 3 * 2 ^ m : Nat) : ℝ) ^ n : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hcard_sq : (Fintype.card (NOFDomain (m + 1) U) : ℝ) ^ 2 = ((4 : ℝ) ^ (m + 1)) ^ n := by
      have hcard_u : Fintype.card (NOFDomain (m + 1) U) = 2 ^ ((m + 1) * n) := by
        simp [U, Fintype.card_pi, Finset.prod_const, Fintype.card_bool]
        rw [← pow_mul, Nat.mul_comm]
      rw [hcard_u]; push_cast
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1; ring
    have h4le : 3 * 2 ^ m ≤ 4 ^ (m + 1) := by
      have h1 : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
      rw [pow_succ']; omega
    rw [hre, hcard_sq, ← div_pow, Nat.cast_sub h4le]
    congr 1
    push_cast
    have h4ne : (4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have h2pow : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ m := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1; omega
    field_simp [h4ne, show (2 : ℝ) ^ (m + 2) ≠ 0 by positivity]
    rw [h2pow]
    ring
  have hbase_pos : 0 < 1 - 3 / (2 : ℝ) ^ (m + 2) := by
    have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
      exact_mod_cast (by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have : 3 / (2 : ℝ) ^ (m + 2) ≤ 3 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4le
    linarith
  have hbase_lt : 1 - 3 / (2 : ℝ) ^ (m + 2) < Real.exp (-1 / (2 : ℝ) ^ (m + 1)) := by
    have h2eq : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := pow_succ' 2 (m + 1)
    have hstep1 : 1 - 3 / (2 : ℝ) ^ (m + 2) < 1 - 1 / (2 : ℝ) ^ (m + 1) := by
      have h1 : (1 : ℝ) / (2 : ℝ) ^ (m + 1) = 2 / (2 : ℝ) ^ (m + 2) := by
        rw [h2eq]; field_simp [show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity]
      rw [h1, div_eq_mul_inv, div_eq_mul_inv]
      have hpos_inv : (0 : ℝ) < ((2 : ℝ) ^ (m + 2))⁻¹ := by positivity
      linarith
    have hstep2 : 1 - 1 / (2 : ℝ) ^ (m + 1) ≤ Real.exp (-1 / (2 : ℝ) ^ (m + 1)) := by
      have hlexp := Real.add_one_le_exp (-1 / (2 : ℝ) ^ (m + 1))
      rw [show (1 : ℝ) - 1 / (2 : ℝ) ^ (m + 1) = -1 / (2 : ℝ) ^ (m + 1) + 1 by ring]
      exact hlexp
    exact lt_of_lt_of_le hstep1 hstep2
  have hexp_pow : (1 - 3 / (2 : ℝ) ^ (m + 2)) ^ n < (Real.exp (-(n : ℝ) / 4 ^ (m + 1))) ^ (2 ^ (m + 1)) := by
    have hlt_n := pow_lt_pow_left₀ hbase_lt hbase_pos.le (Nat.ne_of_gt hn)
    refine hlt_n.trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    have h4pow : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    rw [h4pow]
    push_cast
    field_simp [show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity]
  have hnorm_pow := hexp.trans_eq hre_div
  have hfin_lt :
      (‖∑ u : NOFDomain (m + 1) U, φ u * (if cylInterEval C u = true then (1 : ℂ) else 0)‖ /
          (Fintype.card (NOFDomain (m + 1) U) : ℝ)) ^ (2 ^ (m + 1)) <
        (Real.exp (-(n : ℝ) / 4 ^ (m + 1))) ^ (2 ^ (m + 1)) := hnorm_pow.trans_lt hexp_pow
  exact (pow_lt_pow_iff_left₀ (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    (le_of_lt (Real.exp_pos _)) (pow_ne_zero (m + 1) (by decide))).mp hfin_lt

/-! ## Section 2: `ℓ`-Cylinder Complex Lift & `MOD_3 ∘ XOR` Lower Bounds (`Lemma 5.2`, `Thm 5.3`) -/

private theorem finset_superset_card_eq {k l : Nat} (hlk : l ≤ k)
    {S : Finset (Fin k)} (hSc : S.card ≤ l) :
    ∃ T : Finset (Fin k), S ⊆ T ∧ T.card = l := by
  suffices h : ∀ (d : Nat) (A : Finset (Fin k)), A.card + d = l → ∃ T : Finset (Fin k), A ⊆ T ∧ T.card = l from
    h (l - S.card) S (Nat.add_sub_of_le hSc)
  intro d
  induction d with
  | zero => intro A hA; exact ⟨A, Subset.rfl, by omega⟩
  | succ d ih =>
      intro A hA
      have hlt : A.card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      have hne : ((Finset.univ : Finset (Fin k)) \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin k)) ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨x, hx⟩ := hne
      have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
      obtain ⟨T, hAT, hTc⟩ := ih (insert x A) (by rw [Finset.card_insert_of_notMem hxA]; omega)
      exact ⟨T, Subset.trans (Finset.subset_insert x A) hAT, hTc⟩

/-- **Lemma 5.2 (`mod3_l_cyl_complex_corr_lt_exp`):**
For every `n ≥ 1`, `1 ≤ ℓ ≤ k`, and `ℓ`-cylinder intersection `C`, the normalized complex
`MOD_3 ∘ XOR` correlation is strictly less than `exp(-n / 4^ℓ)`. -/
theorem mod3_l_cyl_complex_corr_lt_exp {n k l : Nat} (hn : 1 ≤ n) (hl : 1 ≤ l) (hlk : l ≤ k)
    (C : CylPred k (fun _ => Fin n → Bool)) (hC : IsLCylPred l C) :
    ‖∑ X : NOFDomain k (fun _ => Fin n → Bool),
        eisensteinMod3 (mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0)‖ /
        (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ) <
      Real.exp (-(n : ℝ) / 4 ^ l) := by
  classical
  obtain ⟨S, hSc, hS⟩ := hC
  obtain ⟨T, hST, hTc⟩ := finset_superset_card_eq hlk hSc
  have hTsupp : cylHasSupport C T := cylHasSupport_mono hST hS
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let t₀ : Fin k := T.min' hTne
  have ht₀ : t₀ ∈ T := Finset.min'_mem T hTne
  have hTcc : Tᶜ.card = k - l := by rw [Finset.card_compl, Fintype.card_fin, hTc]
  have hTeq : Fintype.card T = l := (Fintype.card_coe T).trans hTc
  have hTceq : Fintype.card (Tᶜ : Finset (Fin k)) = k - l := (Fintype.card_coe Tᶜ).trans hTcc
  let eT : Fin l ≃ T := (Fintype.equivFinOfCardEq hTeq).symm
  let eTc : Fin (k - l) ≃ (Tᶜ : Finset (Fin k)) := (Fintype.equivFinOfCardEq hTceq).symm
  let YDom := NOFDomain l (fun _ => Fin n → Bool)
  let ZDom := Fin (k - l) → Fin n → Bool
  let mergeYZ : YDom × ZDom → NOFDomain k (fun _ => Fin n → Bool) := fun ⟨Y, Z⟩ j i =>
    if hj : j ∈ T then
      if j = t₀ then xor (Y (eT.symm ⟨j, hj⟩) i) (xorFinset Finset.univ fun q => Z q i)
      else Y (eT.symm ⟨j, hj⟩) i
    else Z (eTc.symm ⟨j, Finset.mem_compl.mpr hj⟩) i
  let splitX : NOFDomain k (fun _ => Fin n → Bool) → YDom × ZDom := fun X =>
    (fun u i =>
      if (eT u).1 = t₀ then xor (X t₀ i) (xorFinset Finset.univ fun q => X (eTc q).1 i)
      else X (eT u).1 i,
     fun q i => X (eTc q).1 i)
  have hxor_inv (a b : Bool) : xor (xor a b) b = a := by cases a <;> cases b <;> rfl
  let eYZ : YDom × ZDom ≃ NOFDomain k (fun _ => Fin n → Bool) :=
    { toFun := mergeYZ
      invFun := splitX
      left_inv := fun ⟨Y, Z⟩ => Prod.ext
        (funext fun u => funext fun i => by
          dsimp only [splitX, mergeYZ]
          have hmem : (eT u).1 ∈ T := (eT u).2
          have hsym : eT.symm ⟨(eT u).1, hmem⟩ = u := by simp
          by_cases h0 : (eT u).1 = t₀
          · have he : (⟨t₀, ht₀⟩ : T) = eT u := Subtype.ext h0.symm
            rw [ite_t h0, dite_t ht₀, ite_t rfl]
            simp_rw [he, eT.symm_apply_apply]
            have hZ : (fun q : Fin (k - l) =>
                if hq : (eTc q).1 ∈ T then
                  if (eTc q).1 = t₀ then xor (Y (eT.symm ⟨(eTc q).1, hq⟩) i)
                    (xorFinset Finset.univ fun q' => Z q' i)
                  else Y (eT.symm ⟨(eTc q).1, hq⟩) i
                else Z (eTc.symm ⟨(eTc q).1, Finset.mem_compl.mpr hq⟩) i) = fun q => Z q i := by
              funext q
              have hnot : (eTc q).1 ∉ T := Finset.mem_compl.mp (eTc q).2
              rw [dite_f hnot]
              congr 1; simp
            rw [hZ, hxor_inv]
          · rw [ite_f h0, dite_t hmem, ite_f h0, hsym])
        (funext fun q => funext fun i => by
          dsimp only [splitX, mergeYZ]
          have hnot : (eTc q).1 ∉ T := Finset.mem_compl.mp (eTc q).2
          rw [dite_f hnot]
          congr 1; simp)
      right_inv := fun X => funext fun j => funext fun i => by
        dsimp only [splitX, mergeYZ]
        by_cases hj : j ∈ T
        · rw [dite_t hj]
          have heq : (eT (eT.symm ⟨j, hj⟩)).1 = j := by simp
          by_cases h0 : j = t₀
          · subst h0
            rw [ite_t rfl, ite_t heq]
            have hZ : (fun q : Fin (k - l) => X (eTc q).1 i) =
                fun q => X (eTc q).1 i := rfl
            rw [hZ, hxor_inv]
          · rw [ite_f h0, ite_f (by rw [heq]; exact h0), heq]
        · rw [dite_f hj]; simp }
  have hsum_eq (Y : YDom) (Z : ZDom) : mod3XorSum k n (mergeYZ (Y, Z)) = mod3XorSum l n Y := by
    dsimp only [mod3XorSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxor_eq : xorFinset Finset.univ (fun j => mergeYZ (Y, Z) j i) =
        xorFinset Finset.univ (fun u => Y u i) := by
      apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
          BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
      rw [sgn_xorFinset, sgn_xorFinset,
        ← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin k))) (fun j => j ∈ T)]
      have hfT : Finset.univ.filter (fun j : Fin k => j ∈ T) = T := by ext; simp
      have hfTc : Finset.univ.filter (fun j : Fin k => j ∉ T) = Tᶜ := by ext; simp [Finset.mem_compl]
      rw [hfT, hfTc, ← Finset.prod_coe_sort T, ← Finset.prod_coe_sort Tᶜ,
        ← Fintype.prod_equiv eT (fun u => BPSNOFDiscrepancyAndGIPBounds.sgn (mergeYZ (Y, Z) (eT u).1 i))
          (fun x => BPSNOFDiscrepancyAndGIPBounds.sgn (mergeYZ (Y, Z) x.1 i)) (fun _ => rfl),
        ← Fintype.prod_equiv eTc (fun q => BPSNOFDiscrepancyAndGIPBounds.sgn (mergeYZ (Y, Z) (eTc q).1 i))
          (fun x => BPSNOFDiscrepancyAndGIPBounds.sgn (mergeYZ (Y, Z) x.1 i)) (fun _ => rfl)]
      let u₀ : Fin l := eT.symm ⟨t₀, ht₀⟩
      have hu₀ : (eT u₀).1 = t₀ := by simp [u₀]
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin l)) _ (Finset.mem_univ u₀)]
      have hT_rest : (∏ u ∈ (Finset.univ : Finset (Fin l)).erase u₀,
          BPSNOFDiscrepancyAndGIPBounds.sgn (mergeYZ (Y, Z) (eT u).1 i)) =
          ∏ u ∈ (Finset.univ : Finset (Fin l)).erase u₀, BPSNOFDiscrepancyAndGIPBounds.sgn (Y u i) := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have hne0 : (eT u).1 ≠ t₀ := fun h => (Finset.mem_erase.mp hu).1
          ((eT.symm_apply_apply u).symm.trans (congrArg eT.symm (Subtype.ext h)))
        have hmem : (eT u).1 ∈ T := (eT u).2
        dsimp only [mergeYZ]
        rw [dite_t hmem, ite_f hne0]
        simp
      have hu₀_term : BPSNOFDiscrepancyAndGIPBounds.sgn (mergeYZ (Y, Z) (eT u₀).1 i) =
          BPSNOFDiscrepancyAndGIPBounds.sgn (Y u₀ i) *
            BPSNOFDiscrepancyAndGIPBounds.sgn (xorFinset Finset.univ fun q => Z q i) := by
        dsimp only [mergeYZ]
        rw [hu₀, dite_t ht₀, ite_t rfl, sgn_xor]
      have hTc_term : (∏ q : Fin (k - l), BPSNOFDiscrepancyAndGIPBounds.sgn (mergeYZ (Y, Z) (eTc q).1 i)) =
          BPSNOFDiscrepancyAndGIPBounds.sgn (xorFinset Finset.univ fun q => Z q i) := by
        rw [sgn_xorFinset]
        refine Finset.prod_congr rfl fun q _ => ?_
        have hnot : (eTc q).1 ∉ T := Finset.mem_compl.mp (eTc q).2
        dsimp only [mergeYZ]
        rw [dite_f hnot]
        simp
      rw [hT_rest, hu₀_term, hTc_term,
        show BPSNOFDiscrepancyAndGIPBounds.sgn (Y u₀ i) *
            BPSNOFDiscrepancyAndGIPBounds.sgn (xorFinset Finset.univ fun q => Z q i) *
          (∏ u ∈ (Finset.univ : Finset (Fin l)).erase u₀, BPSNOFDiscrepancyAndGIPBounds.sgn (Y u i)) *
          BPSNOFDiscrepancyAndGIPBounds.sgn (xorFinset Finset.univ fun q => Z q i) =
          (BPSNOFDiscrepancyAndGIPBounds.sgn (Y u₀ i) *
            ∏ u ∈ (Finset.univ : Finset (Fin l)).erase u₀, BPSNOFDiscrepancyAndGIPBounds.sgn (Y u i)) *
            (BPSNOFDiscrepancyAndGIPBounds.sgn (xorFinset Finset.univ fun q => Z q i) *
              BPSNOFDiscrepancyAndGIPBounds.sgn (xorFinset Finset.univ fun q => Z q i)) by ring,
        sgn_mul_self, mul_one,
        Finset.mul_prod_erase (Finset.univ : Finset (Fin l))
          (fun u => BPSNOFDiscrepancyAndGIPBounds.sgn (Y u i)) (Finset.mem_univ u₀)]
    dsimp only [mod3RowXor]
    rw [hxor_eq]
  let CZ (Z : ZDom) : CylPred l (fun _ => Fin n → Bool) := fun u w =>
    C (eT u).1 fun j' hj' i =>
      if hj'T : j' ∈ T then
        let u' := eT.symm ⟨j', hj'T⟩
        have hu' : u' ≠ u := fun h => hj' (by
          have := congrArg (fun v => (eT v).1) h
          simpa [u'] using this)
        if j' = t₀ then xor (w u' hu' i) (xorFinset Finset.univ fun q => Z q i)
        else w u' hu' i
      else Z (eTc.symm ⟨j', Finset.mem_compl.mpr hj'T⟩) i
  have hcyl_eq (Y : YDom) (Z : ZDom) : cylInterEval (CZ Z) Y = cylInterEval C (mergeYZ (Y, Z)) := by
    apply Bool.eq_iff_iff.mpr
    rw [cylInterEval_eq_true_iff, cylInterEval_eq_true_iff_of_hasSupport hTsupp]
    have hview (u : Fin l) :
        (fun j' (hj' : j' ≠ (eT u).1) (i : Fin n) =>
          if hj'T : j' ∈ T then
            let u' := eT.symm ⟨j', hj'T⟩
            have hu' : u' ≠ u := fun h => hj' (by
              have := congrArg (fun v => (eT v).1) h
              simpa [u'] using this)
            if j' = t₀ then xor (nofViewOf u Y u' hu' i) (xorFinset Finset.univ fun q => Z q i)
            else nofViewOf u Y u' hu' i
          else Z (eTc.symm ⟨j', Finset.mem_compl.mpr hj'T⟩) i) =
        nofViewOf (eT u).1 (mergeYZ (Y, Z)) := by
      funext j' hj' i
      rfl
    constructor
    · intro h j hj
      let u : Fin l := eT.symm ⟨j, hj⟩
      have hu := h u
      dsimp only [CZ] at hu
      rw [hview u] at hu
      have he : eT u = ⟨j, hj⟩ := eT.apply_symm_apply ⟨j, hj⟩
      rw [he] at hu
      exact hu
    · intro h u
      dsimp only [CZ]
      rw [hview]
      exact h (eT u).1 (eT u).2
  have hsum_rew :
      (∑ X : NOFDomain k (fun _ => Fin n → Bool),
          eisensteinMod3 (mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0)) =
        ∑ Z : ZDom, ∑ Y : YDom,
          eisensteinMod3 (mod3XorSum l n Y) * (if cylInterEval (CZ Z) Y = true then (1 : ℂ) else 0) := by
    rw [← (Fintype.sum_equiv eYZ
      (fun p => eisensteinMod3 (mod3XorSum k n (eYZ p)) *
        (if cylInterEval C (eYZ p) = true then (1 : ℂ) else 0))
      (fun X => eisensteinMod3 (mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0))
      (fun _ => rfl)), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Y _ => ?_
    change eisensteinMod3 (mod3XorSum k n (mergeYZ (Y, Z))) *
        (if cylInterEval C (mergeYZ (Y, Z)) = true then (1 : ℂ) else 0) = _
    rw [hsum_eq Y Z, hcyl_eq Y Z]
  have htri :
      ‖∑ X : NOFDomain k (fun _ => Fin n → Bool),
          eisensteinMod3 (mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0)‖ ≤
        ∑ Z : ZDom, ‖∑ Y : YDom,
          eisensteinMod3 (mod3XorSum l n Y) * (if cylInterEval (CZ Z) Y = true then (1 : ℂ) else 0)‖ := by
    rw [hsum_rew]
    exact norm_sum_le Finset.univ _
  have hZ_lt (Z : ZDom) :
      ‖∑ Y : YDom, eisensteinMod3 (mod3XorSum l n Y) *
          (if cylInterEval (CZ Z) Y = true then (1 : ℂ) else 0)‖ <
        (Fintype.card YDom : ℝ) * Real.exp (-(n : ℝ) / 4 ^ l) := by
    have h51 := mod3_cyl_complex_corr_lt_exp hn hl (CZ Z)
    have hY_pos : (0 : ℝ) < (Fintype.card YDom : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card YDom)
    exact ((div_lt_iff₀ hY_pos).mp h51).trans_eq (mul_comm _ _)
  have hZ_ne : (Finset.univ : Finset ZDom).Nonempty := ⟨fun _ _ => false, Finset.mem_univ _⟩
  have hsum_lt : (∑ Z : ZDom, ‖∑ Y : YDom, eisensteinMod3 (mod3XorSum l n Y) *
        (if cylInterEval (CZ Z) Y = true then (1 : ℂ) else 0)‖) <
      (Fintype.card ZDom : ℝ) * ((Fintype.card YDom : ℝ) * Real.exp (-(n : ℝ) / 4 ^ l)) := by
    have hs := Finset.sum_lt_sum_of_nonempty hZ_ne fun Z _ => hZ_lt Z
    simpa [Finset.sum_const, nsmul_eq_mul] using hs
  have hcard_eq : (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ) =
      (Fintype.card ZDom : ℝ) * (Fintype.card YDom : ℝ) := by
    have hc : Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) = Fintype.card ZDom * Fintype.card YDom := by
      rw [← Fintype.card_congr eYZ, Fintype.card_prod, Nat.mul_comm]
    exact_mod_cast hc
  have hcard_pos : (0 : ℝ) < (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (NOFDomain k (fun _ => Fin n → Bool)))
  rw [div_lt_iff₀ hcard_pos, hcard_eq]
  refine (htri.trans_lt hsum_lt).trans_eq ?_
  ring

private def mod3HardWt (k n : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
  if mod3Xor k n X then 2 else 1

private theorem mod3HardWt_sum_ge (k n : Nat) :
    (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ) ≤
      ∑ X : NOFDomain k (fun _ => Fin n → Bool), mod3HardWt k n X := by
  have h1 : ∀ X : NOFDomain k (fun _ => Fin n → Bool), (1 : ℝ) ≤ mod3HardWt k n X := fun X => by
    dsimp only [mod3HardWt]; split_ifs <;> norm_num
  calc (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ)
      = ∑ _X : NOFDomain k (fun _ => Fin n → Bool), (1 : ℝ) := by simp
    _ ≤ ∑ X : NOFDomain k (fun _ => Fin n → Bool), mod3HardWt k n X := Finset.sum_le_sum fun X _ => h1 X

/-- Podolskii–Sherstov's reweighted hard distribution `ν` on `{0, 1}^{n × k}` (`Theorem 5.3`),
assigning twice as much probability mass to each point of `F_{n,k}^{-1}(1)` as to `F_{n,k}^{-1}(0)`. -/
noncomputable def mod3HardDist (k n : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
  mod3HardWt k n X / ∑ Y : NOFDomain k (fun _ => Fin n → Bool), mod3HardWt k n Y

/-- `mod3HardDist k n` is a probability distribution on `NOFDomain k (fun _ => Fin n → Bool)`. -/
theorem isProbDist_mod3HardDist (k n : Nat) :
    IsProbDistOn (fun _ => True) (mod3HardDist k n) := by
  have hpos : (0 : ℝ) < ∑ Y : NOFDomain k (fun _ => Fin n → Bool), mod3HardWt k n Y := by
    have hc : (0 : ℝ) < (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (NOFDomain k (fun _ => Fin n → Bool)))
    exact lt_of_lt_of_le hc (mod3HardWt_sum_ge k n)
  refine ⟨fun X => div_nonneg (by dsimp only [mod3HardWt]; split_ifs <;> norm_num) hpos.le,
    ?_, fun _ h => absurd trivial h⟩
  dsimp only [mod3HardDist]
  rw [← Finset.sum_div, div_self (ne_of_gt hpos)]

/-- Pointwise factor-`2` weight ratio between `mod3Xor k n X = true` and `false` under
`mod3HardDist k n`. -/
theorem mod3HardDist_double_weight (k n : Nat)
    {X₁ X₀ : NOFDomain k (fun _ => Fin n → Bool)}
    (h1 : mod3Xor k n X₁ = true) (h0 : mod3Xor k n X₀ = false) :
    mod3HardDist k n X₁ = 2 * mod3HardDist k n X₀ := by
  dsimp only [mod3HardDist, mod3HardWt]
  rw [h1, h0]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- **Theorem 5.3 (`Eq. (5.4)`, `ps17_mod3_l_discrepancy_ub`):**
For every `n ≥ 1`, `1 ≤ ℓ ≤ k`, and `ℓ`-cylinder intersection `C`, the discrepancy of
`F_{n,k} = MOD_3 ∘ XOR` under `mod3HardDist k n` is strictly less than `2 * exp(-n / 4^ℓ)`. -/
theorem ps17_mod3_l_discrepancy_ub {n k l : Nat} (hn : 1 ≤ n) (hl : 1 ≤ l) (hlk : l ≤ k) :
    HasLDiscrepancyBound (fun X => some (mod3Xor k n X)) (mod3HardDist k n) l
      (2 * Real.exp (-(n : ℝ) / 4 ^ l)) := by
  intro C hC
  let Z : ℝ := ∑ Y : NOFDomain k (fun _ => Fin n → Bool), mod3HardWt k n Y
  have hcard_pos : (0 : ℝ) < (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (NOFDomain k (fun _ => Fin n → Bool)))
  have hZ_ge : (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ) ≤ Z := mod3HardWt_sum_ge k n
  have hZ_pos : 0 < Z := lt_of_lt_of_le hcard_pos hZ_ge
  let S : ℂ := ∑ X : NOFDomain k (fun _ => Fin n → Bool),
    eisensteinMod3 (mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0)
  have hpt (X : NOFDomain k (fun _ => Fin n → Bool)) :
      (if cylInterEval C X = true then mod3HardDist k n X * ps17SgnOpt (some (mod3Xor k n X)) else 0) =
        -(1 / Z) * (eisensteinMod3 (mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0) +
          eisensteinMod3 (-mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0)).re := by
    have hre : (eisensteinMod3 (mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0) +
          eisensteinMod3 (-mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0)).re =
        if cylInterEval C X = true then
          if mod3XorSum k n X = 0 then (2 : ℝ) else -1
        else 0 := by
      rw [← add_mul, eisensteinMod3_add_neg]
      by_cases hc : cylInterEval C X = true <;> by_cases hz : mod3XorSum k n X = 0 <;> simp [hc, hz]
    rw [hre]
    dsimp only [mod3HardDist, mod3HardWt, mod3Xor, ps17SgnOpt, ps17Sgn, Z]
    (by_cases hc : cylInterEval C X = true <;> by_cases hz : mod3XorSum k n X = 0 <;>
      simp [hc, hz]); ring
  have hre_sum_fun : ∀ (s : Finset (NOFDomain k (fun _ => Fin n → Bool)))
      (g : NOFDomain k (fun _ => Fin n → Bool) → ℂ),
      (∑ x ∈ s, (g x).re) = (∑ x ∈ s, g x).re := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Complex.add_re]
  have hsum_re : cylCorrReal (fun X => some (mod3Xor k n X)) (mod3HardDist k n) C =
      -(2 / Z) * S.re := by
    dsimp only [cylCorrReal]
    simp_rw [hpt, ← Finset.mul_sum]
    have hre_sum : (∑ X : NOFDomain k (fun _ => Fin n → Bool),
        (eisensteinMod3 (mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0) +
          eisensteinMod3 (-mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0)).re) =
        2 * S.re := by
      have hconj : ∀ X : NOFDomain k (fun _ => Fin n → Bool),
          (eisensteinMod3 (-mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0)).re =
            (eisensteinMod3 (mod3XorSum k n X) * (if cylInterEval C X = true then (1 : ℂ) else 0)).re := by
        intro X
        rw [eisensteinMod3_neg]
        by_cases hc : cylInterEval C X = true <;> simp [hc]
      simp_rw [Complex.add_re, hconj, Finset.sum_add_distrib, ← two_mul, hre_sum_fun]; rfl
    rw [hre_sum]; ring
  rw [hsum_re, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hZ_pos)]
  have h52 := mod3_l_cyl_complex_corr_lt_exp hn hl hlk C hC
  have hnorm_S : |S.re| ≤ ‖S‖ := Complex.abs_re_le_norm S
  have hS_lt : ‖S‖ < (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ) *
      Real.exp (-(n : ℝ) / 4 ^ l) := ((div_lt_iff₀ hcard_pos).mp h52).trans_eq (mul_comm _ _)
  calc (2 / Z) * |S.re|
      ≤ (2 / Z) * ‖S‖ := mul_le_mul_of_nonneg_left hnorm_S (by positivity)
    _ ≤ (2 / (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ)) * ‖S‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hcard_pos hZ_ge) (norm_nonneg S)
    _ ≤ (2 / (Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ)) *
          ((Fintype.card (NOFDomain k (fun _ => Fin n → Bool)) : ℝ) * Real.exp (-(n : ℝ) / 4 ^ l)) :=
        mul_le_mul_of_nonneg_left hS_lt.le (by positivity)
    _ = 2 * Real.exp (-(n : ℝ) / 4 ^ l) := by
        field_simp [ne_of_gt hcard_pos]

/-- **Theorem 5.3 (Exponential Lower Bound Form, `ps17_mod3_rand_nof_exp_lb`):**
For all `n ≥ 1` and `k ≥ 1`, any public-coin randomized NOF protocol computing `MOD_3 ∘ XOR` with
error at most `1 / 3` satisfies `1 ≤ R.cost` and `n ≤ 4 ^ (min R.cost k) * (R.cost + 2)`. -/
theorem ps17_mod3_rand_nof_exp_lb {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (R : RandNOFProtocol k (fun _ => Fin n → Bool) Bool)
    (herr : ∀ X : NOFDomain k (fun _ => Fin n → Bool), R.errProb (mod3Xor k n) X ≤ 1 / 3) :
    1 ≤ R.cost ∧ (n : ℝ) ≤ (4 : ℝ) ^ (min R.cost k) * ((R.cost : ℝ) + 2) := by
  let X0 : NOFDomain k (fun _ => Fin n → Bool) := fun _ _ => false
  let X1 : NOFDomain k (fun _ => Fin n → Bool) := fun j i => decide (j.val = 0 && i.val = 0)
  have hx0 : mod3Xor k n X0 = true := by
    have hsum : mod3XorSum k n X0 = 0 := Finset.sum_eq_zero fun i _ => by
      have hx : xorFinset Finset.univ (fun j : Fin k => X0 j i) = false := by
        apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
            BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
        rw [sgn_xorFinset]
        exact Finset.prod_eq_one fun j _ => rfl
      simp [mod3RowXor, hx]
    simp [mod3Xor, hsum]
  have hx1 : mod3Xor k n X1 = false := by
    have hrow0 : mod3RowXor (fun j : Fin k => X1 j ⟨0, hn⟩) = 1 := by
      have hx : xorFinset Finset.univ (fun j : Fin k => X1 j ⟨0, hn⟩) = true := by
        apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
            BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
        rw [sgn_xorFinset, ← Finset.mul_prod_erase (Finset.univ : Finset (Fin k)) _
          (Finset.mem_univ (⟨0, hk⟩ : Fin k))]
        have hrest : (∏ j ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, hk⟩,
            BPSNOFDiscrepancyAndGIPBounds.sgn (X1 j ⟨0, hn⟩)) = 1 :=
          Finset.prod_eq_one fun j hj => by
            have hne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            simp [X1, hne, BPSNOFDiscrepancyAndGIPBounds.sgn]
        rw [hrest, mul_one]
        rfl
      simp [mod3RowXor, hx]
    have hother : ∀ i : Fin n, i.val ≠ 0 → mod3RowXor (fun j : Fin k => X1 j i) = 0 := fun i hi => by
      have hx : xorFinset Finset.univ (fun j : Fin k => X1 j i) = false := by
        apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
            BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
        rw [sgn_xorFinset]
        exact Finset.prod_eq_one fun j _ => by simp [X1, hi, BPSNOFDiscrepancyAndGIPBounds.sgn]
      simp [mod3RowXor, hx]
    have hsum : mod3XorSum k n X1 = 1 := by
      dsimp only [mod3XorSum]
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
        hrow0, Finset.sum_eq_zero fun i hi => hother i (fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)),
        add_zero]
    simp [mod3Xor, hsum]
  have hR_pos : 1 ≤ R.cost := randNOF_pos_cost_of_two_values (fun X => some (mod3Xor k n X))
    (congrArg some hx1) (congrArg some hx0) (by norm_num : 2 * (1 / 3 : ℝ) < 1) R fun X _ _ => by
      rw [randErrProbPartial_some]; exact herr X
  let l : Nat := min R.cost k
  have hl_pos : 1 ≤ l := le_min hR_pos hk
  have hlk : l ≤ k := Nat.min_le_right R.cost k
  have hμ : IsProbDistOn (fun X => (some (mod3Xor k n X)).isSome = true) (mod3HardDist k n) :=
    ⟨(isProbDist_mod3HardDist k n).1, (isProbDist_mod3HardDist k n).2.1,
      fun _ hbad => absurd rfl hbad⟩
  have hlb := nof_rand_l_discrepancy_lb (fun X => some (mod3Xor k n X)) (mod3HardDist k n)
    hμ R (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-(n : ℝ) / 4 ^ l))
    (ps17_mod3_l_discrepancy_ub hn hl_pos hlk) fun X _ _ => by
      rw [randErrProbPartial_some]; exact herr X
  have h6 : Real.exp ((n : ℝ) / 4 ^ l) ≤ 6 * (2 : ℝ) ^ R.cost := by
    have h13 : (1 / 3 : ℝ) ≤ (2 : ℝ) ^ R.cost * (2 * Real.exp (-(n : ℝ) / 4 ^ l)) := by
      have : (1 / 3 : ℝ) = 1 - 2 * (1 / 3 : ℝ) := by norm_num
      linarith
    rw [show -(n : ℝ) / 4 ^ l = -((n : ℝ) / 4 ^ l) by ring, Real.exp_neg] at h13
    have hexp_pos : 0 < Real.exp ((n : ℝ) / 4 ^ l) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h13 hexp_pos.le
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (ne_of_gt hexp_pos), mul_one] at hmul
    linarith
  have hlog : (n : ℝ) / 4 ^ l ≤ Real.log 6 + (R.cost : ℝ) * Real.log 2 := by
    have hl := Real.log_le_log (Real.exp_pos _) h6
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    exact hl
  have hlog6 : Real.log 6 < 2 := by
    have hlt : (6 : ℝ) < Real.exp 2 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ he1 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at hsq
      linarith
    simpa using Real.log_lt_log (by norm_num) hlt
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hbound : (n : ℝ) / 4 ^ l ≤ (R.cost : ℝ) + 2 := by
    have hR : (R.cost : ℝ) * Real.log 2 ≤ (R.cost : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (le_of_lt hlog2) (Nat.cast_nonneg _)
    linarith
  exact ⟨hR_pos, (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ l)).mp hbound |>.trans_eq (mul_comm _ _)⟩

/-- **Theorem 5.3 (`Eq. (5.5)`, `ps17_mod3_rand_nof_lb`):**
For every `n ≥ 1` and `k ≥ 1`, any public-coin randomized `k`-party NOF protocol computing
`MOD_3 ∘ XOR` with error at most `1 / 3` has cost at least `(1 / 3) * log_2 n - 1 / 3`. -/
theorem ps17_mod3_rand_nof_lb {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (R : RandNOFProtocol k (fun _ => Fin n → Bool) Bool)
    (herr : ∀ X : NOFDomain k (fun _ => Fin n → Bool), R.errProb (mod3Xor k n) X ≤ 1 / 3) :
    1 ≤ R.cost ∧ (1 / 3 : ℝ) * Real.logb 2 (n : ℝ) - 1 / 3 ≤ (R.cost : ℝ) := by
  obtain ⟨hR_pos, hexp⟩ := ps17_mod3_rand_nof_exp_lb hn hk R herr
  refine ⟨hR_pos, ?_⟩
  have hl_le : min R.cost k ≤ R.cost := Nat.min_le_left _ _
  have h4le : (4 : ℝ) ^ min R.cost k ≤ (2 : ℝ) ^ (2 * R.cost) := by
    calc (4 : ℝ) ^ min R.cost k ≤ (4 : ℝ) ^ R.cost := pow_le_pow_right₀ (by norm_num) hl_le
      _ = (2 : ℝ) ^ (2 * R.cost) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hR2 : R.cost + 2 ≤ 2 ^ (R.cost + 1) := by
    induction R.cost with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  have hR2r : (R.cost : ℝ) + 2 ≤ (2 : ℝ) ^ (R.cost + 1) := by exact_mod_cast hR2
  have hn_le_2 : (n : ℝ) ≤ (2 : ℝ) ^ (3 * R.cost + 1) := by
    calc (n : ℝ) ≤ (4 : ℝ) ^ min R.cost k * ((R.cost : ℝ) + 2) := hexp
      _ ≤ (2 : ℝ) ^ (2 * R.cost) * (2 : ℝ) ^ (R.cost + 1) :=
          mul_le_mul h4le hR2r (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (3 * R.cost + 1) := by
          rw [← pow_add]; congr 1; omega
  have hlog : Real.logb 2 (n : ℝ) ≤ (3 * (R.cost : ℝ) + 1) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hn_le_2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
    push_cast at h1; linarith
  linarith

/-- Linear `Ω(n)` specialization of Theorem 5.3 for `k = 2`: `n ≤ 16 * R.cost + 32`. -/
theorem ps17_mod3_k2_rand_nof_linear_lb {n : Nat} (hn : 1 ≤ n)
    (R : RandNOFProtocol 2 (fun _ => Fin n → Bool) Bool)
    (herr : ∀ X : NOFDomain 2 (fun _ => Fin n → Bool), R.errProb (mod3Xor 2 n) X ≤ 1 / 3) :
    n ≤ 16 * R.cost + 32 := by
  have hexp := (ps17_mod3_rand_nof_exp_lb hn (by decide : 1 ≤ 2) R herr).2
  have hl_le : min R.cost 2 ≤ 2 := Nat.min_le_right _ _
  have h4le : (4 : ℝ) ^ min R.cost 2 ≤ 16 := by
    calc (4 : ℝ) ^ min R.cost 2 ≤ (4 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hl_le
      _ = 16 := by norm_num
  have hn_r : (n : ℝ) ≤ 16 * ((R.cost : ℝ) + 2) :=
    hexp.trans (mul_le_mul_of_nonneg_right h4le (by positivity))
  have hcast : (n : ℝ) ≤ ((16 * R.cost + 32 : Nat) : ℝ) := by push_cast; linarith
  exact_mod_cast hcast

/-! ## Section 3: Degree-`(k - 1)` `ZMod 3` Simultaneous Upper Bound (`Theorem 5.4`, `[PS17-E2]`) -/

private def bitZ3 (b : Bool) : ZMod 3 :=
  if b then 1 else 0

private def encZ3 (a : ZMod 3) (i : Fin 2) : Bool :=
  if i.val = 0 then decide (a.val ≥ 2) else decide (a.val % 2 = 1)

private def decZ3 (v : Fin 2 → Bool) : ZMod 3 :=
  if v 0 then 2 else if v 1 then 1 else 0

private theorem decZ3_encZ3 (a : ZMod 3) : decZ3 (encZ3 a) = a := by
  fin_cases a <;> rfl

private def mod3PolyU {k : Nat} (u x : Fin k → Bool) : ZMod 3 :=
  (∏ j : Fin k, (bitZ3 (x j) + 1)) - (∏ j : Fin k, (bitZ3 (x j) + bitZ3 (u j) - 1)) - 1

private theorem mod3PolyU_eq_mod3RowXor {k : Nat} (u x : Fin k → Bool) (hne : x ≠ u) :
    mod3PolyU u x = mod3RowXor x := by
  have hdiff : ∃ j₀ : Fin k, x j₀ ≠ u j₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j₀, hj₀⟩ := hdiff
  have hz : (bitZ3 (x j₀) + bitZ3 (u j₀) - 1) = 0 := by
    cases h1 : x j₀ <;> cases h2 : u j₀ <;> simp_all [bitZ3]
  have hprod0 : (∏ j : Fin k, (bitZ3 (x j) + bitZ3 (u j) - 1)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) hz
  have h1eq : (∏ j : Fin k, (bitZ3 (x j) + 1)) - 1 = mod3RowXor x := by
    rw [mod3RowXor_eq_sgn_sub_one, sgn_zmod3_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    (cases x j <;> simp [bitZ3, BPSNOFDiscrepancyAndGIPBounds.sgn]); decide
  dsimp only [mod3PolyU]
  rw [hprod0, sub_zero, h1eq]

private def properSubOwner {k : Nat} (hk : 0 < k) (S : Finset (Fin k)) : Fin k :=
  if h : Sᶜ.Nonempty then Sᶜ.min' h else ⟨0, hk⟩

private theorem properSubOwner_notMem {k : Nat} (hk : 0 < k) {S : Finset (Fin k)}
    (hS : S ≠ Finset.univ) : properSubOwner hk S ∉ S := by
  have hne : Sᶜ.Nonempty := by
    rw [Finset.nonempty_def]
    by_contra hno
    push Not at hno
    apply hS
    ext x
    exact ⟨fun _ => Finset.mem_univ _, fun _ => by_contra fun hx => hno x (Finset.mem_compl.mpr hx)⟩
  dsimp only [properSubOwner]
  rw [dite_t hne]
  exact Finset.mem_compl.mp (Finset.min'_mem Sᶜ hne)

private noncomputable def mod3ShareMsg {k m : Nat} (hk : 1 ≤ k) (u : Fin k → Bool)
    (j : Fin k) (w : NOFView k (fun _ => Fin m → Bool) j) : ZMod 3 :=
  (∑ i : Fin m, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) =>
      S ≠ Finset.univ ∧ properSubOwner hk S = j),
    (∏ r ∈ S, if h : r = j then 0 else bitZ3 (w r h i)) *
      ((∏ _r ∈ Sᶜ, (1 : ZMod 3)) - ∏ r ∈ Sᶜ, (bitZ3 (u r) - 1))) -
  (if j.val = 0 then (m : ZMod 3) else 0)

/-- Simultaneous `2k`-bit public-coin NOF protocol estimating `mod3XorSum k m X` over `ZMod 3`
with error at most `m / 2^k` via degree-`(k - 1)` `p_u` monomial ownership. -/
noncomputable def mod3SumProto (k m : Nat) (hk : 1 ≤ k) :
    SimRandNOFProtocol k (fun _ => Fin m → Bool) (ZMod 3) where
  numSeeds := Fintype.card (Fin k → Bool)
  numSeeds_pos := Fintype.card_pos
  weight _ := ((2 ^ k : Nat) : ℝ)⁻¹
  weight_nonneg _ := by positivity
  weight_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  proto idx :=
    let u := (Fintype.equivFin (Fin k → Bool)).symm idx
    { msgLen _ := 2
      msg j w := encZ3 (mod3ShareMsg hk u j w)
      combine b := ∑ j : Fin k, decZ3 (b j) }
  cost := 2 * k
  cost_le _ := by simp [SimNOFProtocol.simCost]; omega

private theorem mod3SumProto_eval_row_sum {k m : Nat} (hk : 1 ≤ k) (u : Fin k → Bool)
    (X : NOFDomain k (fun _ => Fin m → Bool)) :
    (∑ j : Fin k, decZ3 (encZ3 (mod3ShareMsg hk u j (nofViewOf j X)))) =
      ∑ i : Fin m, mod3PolyU u (fun j => X j i) := by
  simp_rw [decZ3_encZ3]
  dsimp only [mod3ShareMsg]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have hm_sum : (∑ j : Fin k, if j.val = 0 then (m : ZMod 3) else 0) = (m : ZMod 3) := by
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun j : Fin k => j.val = 0) = {⟨0, hk⟩} := by
      ext j; simp [Fin.ext_iff]
    rw [hf, Finset.sum_singleton]
  rw [hm_sum]
  have hrow (i : Fin m) :
      (∑ j : Fin k, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) =>
          S ≠ Finset.univ ∧ properSubOwner hk S = j),
        (∏ r ∈ S, if h : r = j then 0 else bitZ3 (nofViewOf j X r h i)) *
          ((∏ _r ∈ Sᶜ, (1 : ZMod 3)) - ∏ r ∈ Sᶜ, (bitZ3 (u r) - 1))) =
        mod3PolyU u (fun j => X j i) + 1 := by
    have hpt_clean : ∀ j : Fin k,
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) =>
            S ≠ Finset.univ ∧ properSubOwner hk S = j),
          (∏ r ∈ S, if h : r = j then 0 else bitZ3 (nofViewOf j X r h i)) *
            ((∏ _r ∈ Sᶜ, (1 : ZMod 3)) - ∏ r ∈ Sᶜ, (bitZ3 (u r) - 1))) =
        ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin k) => S ≠ Finset.univ)).filter
            (fun S => properSubOwner hk S = j),
          (∏ r ∈ S, bitZ3 (X r i)) *
            ((∏ _r ∈ Sᶜ, (1 : ZMod 3)) - ∏ r ∈ Sᶜ, (bitZ3 (u r) - 1)) := by
      intro j
      have hf_eq : Finset.univ.filter (fun S : Finset (Fin k) => S ≠ Finset.univ ∧ properSubOwner hk S = j) =
          (Finset.univ.filter (fun S : Finset (Fin k) => S ≠ Finset.univ)).filter
            (fun S => properSubOwner hk S = j) := by
        ext S; simp [Finset.mem_filter]
      rw [hf_eq]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS1 := Finset.mem_filter.mp hS
      have hSne : S ≠ Finset.univ := (Finset.mem_filter.mp hS1.1).2
      have hown : properSubOwner hk S = j := hS1.2
      have hj_not : j ∉ S := hown ▸ properSubOwner_notMem hk hSne
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ j := fun h => hj_not (h ▸ hr)
      rw [dite_f hne]
      rfl
    simp_rw [hpt_clean]
    rw [Finset.sum_fiberwise (Finset.univ.filter (fun S : Finset (Fin k) => S ≠ Finset.univ))
      (properSubOwner hk)]
    let fS (S : Finset (Fin k)) : ZMod 3 :=
      (∏ r ∈ S, bitZ3 (X r i)) * ((∏ _r ∈ Sᶜ, (1 : ZMod 3)) - ∏ r ∈ Sᶜ, (bitZ3 (u r) - 1))
    have hadd_univ : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S ≠ Finset.univ), fS S) =
        ∑ S : Finset (Fin k), fS S := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin k))) fS (Finset.mem_univ Finset.univ)]
      have hf_eq : Finset.univ.filter (fun S : Finset (Fin k) => S ≠ Finset.univ) =
          (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ := by
        ext S; simp
      have huniv0 : fS Finset.univ = 0 := by
        dsimp only [fS]
        simp
      rw [hf_eq, huniv0, zero_add]
    rw [hadd_univ]
    have hsplit : (∑ S : Finset (Fin k), fS S) =
        (∑ S : Finset (Fin k), (∏ r ∈ S, bitZ3 (X r i)) * ∏ _r ∈ Sᶜ, (1 : ZMod 3)) -
        (∑ S : Finset (Fin k), (∏ r ∈ S, bitZ3 (X r i)) * ∏ r ∈ Sᶜ, (bitZ3 (u r) - 1)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ => by dsimp only [fS]; ring
    have huniv_prod_add (f g : Fin k → ZMod 3) :
        (∑ S : Finset (Fin k), (∏ r ∈ S, f r) * ∏ r ∈ Sᶜ, g r) = ∏ r : Fin k, (f r + g r) := by
      rw [Finset.prod_add]
      have hpow : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by ext; simp
      rw [hpow]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hsc : Finset.univ \ S = Sᶜ := by ext; simp
      rw [hsc]
    rw [hsplit, huniv_prod_add, huniv_prod_add]
    have heq2 : (∏ r : Fin k, (bitZ3 (X r i) + (bitZ3 (u r) - 1))) =
        ∏ r : Fin k, (bitZ3 (X r i) + bitZ3 (u r) - 1) :=
      Finset.prod_congr rfl fun r _ => by ring
    rw [heq2]
    dsimp only [mod3PolyU]
    ring
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

private theorem mod3SumProto_err {k m : Nat} (hk : 1 ≤ k)
    (X : NOFDomain k (fun _ => Fin m → Bool)) :
    (mod3SumProto k m hk).toRandNOFProtocol.errProb (mod3XorSum k m) X ≤ (m : ℝ) / (2 : ℝ) ^ k := by
  classical
  rw [SimRandNOFProtocol.errProb_eq]
  let badRows : Finset (Fin k → Bool) := Finset.univ.image fun i : Fin m => fun j => X j i
  have hbad_card : badRows.card ≤ m :=
    (Finset.card_image_le).trans (by simp)
  have hok (idx : Fin (mod3SumProto k m hk).numSeeds)
      (hnot : (Fintype.equivFin (Fin k → Bool)).symm idx ∉ badRows) :
      ((mod3SumProto k m hk).proto idx).eval X = mod3XorSum k m X := by
    let u := (Fintype.equivFin (Fin k → Bool)).symm idx
    change (∑ j : Fin k, decZ3 (encZ3 (mod3ShareMsg hk u j (nofViewOf j X)))) = mod3XorSum k m X
    rw [mod3SumProto_eval_row_sum]
    dsimp only [mod3XorSum]
    refine Finset.sum_congr rfl fun i _ => mod3PolyU_eq_mod3RowXor u _ fun heq => hnot ?_
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩
  let pBad (idx : Fin (mod3SumProto k m hk).numSeeds) : Prop :=
    (Fintype.equivFin (Fin k → Bool)).symm idx ∈ badRows
  let filt := Finset.univ.filter pBad
  have hle : (∑ idx : Fin (mod3SumProto k m hk).numSeeds,
      if ((mod3SumProto k m hk).proto idx).eval X = mod3XorSum k m X then (0 : ℝ)
      else (mod3SumProto k m hk).weight idx) ≤
      ∑ _idx ∈ filt, ((2 ^ k : Nat) : ℝ)⁻¹ := by
    calc (∑ idx : Fin (mod3SumProto k m hk).numSeeds,
          if ((mod3SumProto k m hk).proto idx).eval X = mod3XorSum k m X then (0 : ℝ)
          else (mod3SumProto k m hk).weight idx)
        ≤ ∑ idx : Fin (mod3SumProto k m hk).numSeeds,
            if pBad idx then ((2 ^ k : Nat) : ℝ)⁻¹ else 0 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          by_cases hmem : pBad idx
          · rw [ite_t hmem]
            by_cases hev : ((mod3SumProto k m hk).proto idx).eval X = mod3XorSum k m X
            · rw [ite_t hev]; positivity
            · rw [ite_f hev]; dsimp only [mod3SumProto]; exact le_rfl
          · rw [ite_f hmem, ite_t (hok idx hmem)]
      _ = ∑ _idx ∈ filt, ((2 ^ k : Nat) : ℝ)⁻¹ := by
            convert (Finset.sum_filter pBad (fun _ => ((2 ^ k : Nat) : ℝ)⁻¹)).symm
  refine hle.trans ?_
  have hfc : filt.card ≤ badRows.card :=
    Finset.card_le_card_of_injOn (fun idx => (Fintype.equivFin (Fin k → Bool)).symm idx)
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ h => (Fintype.equivFin (Fin k → Bool)).symm.injective h)
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : (filt.card : ℝ) * ((2 ^ k : Nat) : ℝ)⁻¹ ≤ (m : ℝ) * ((2 ^ k : Nat) : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans hfc hbad_card) (by positivity)
  have h2cast : ((2 ^ k : Nat) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  exact h1.trans_eq (by rw [h2cast, div_eq_mul_inv])

/-- Generalized `3`-fold majority combiner on arbitrary finite/decidable output types. -/
def maj3Any {β : Type} [DecidableEq β] (a b c : β) : β :=
  if a = b then a else c

private noncomputable def fin3Equiv' (s : Nat) : Fin (s ^ 3) ≃ Fin s × Fin s × Fin s :=
  (Fin.castOrderIso (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)).toEquiv.trans
    (Fintype.equivFin (Fin s × Fin s × Fin s)).symm

/-- Simultaneous `3`-fold repetition with `maj3Any` on any `[DecidableEq β]` target type. -/
noncomputable def simRand_maj3Any {k : Nat} {X : Fin k → Type} {β : Type} [DecidableEq β]
    (S : SimRandNOFProtocol k X β) : SimRandNOFProtocol k X β where
  numSeeds := S.numSeeds ^ 3
  numSeeds_pos := pow_pos S.numSeeds_pos 3
  weight idx :=
    let p := fin3Equiv' S.numSeeds idx
    S.weight p.1 * S.weight p.2.1 * S.weight p.2.2
  weight_nonneg _ :=
    mul_nonneg (mul_nonneg (S.weight_nonneg _) (S.weight_nonneg _)) (S.weight_nonneg _)
  weight_sum := by
    rw [Fintype.sum_equiv (fin3Equiv' S.numSeeds) _
      (fun p => S.weight p.1 * S.weight p.2.1 * S.weight p.2.2) (fun _ => rfl),
      Fintype.sum_prod_type]
    have h2 (a : Fin S.numSeeds) : (∑ b : Fin S.numSeeds, S.weight a * S.weight b) = S.weight a := by
      rw [← Finset.mul_sum, S.weight_sum, mul_one]
    have h1 (a b : Fin S.numSeeds) :
        (∑ c : Fin S.numSeeds, S.weight a * S.weight b * S.weight c) = S.weight a * S.weight b := by
      rw [← Finset.mul_sum, S.weight_sum, mul_one]
    simp_rw [Fintype.sum_prod_type, h1, h2, S.weight_sum]
  proto idx :=
    let p := fin3Equiv' S.numSeeds idx
    simPair (S.proto p.1) (simPair (S.proto p.2.1) (S.proto p.2.2) Prod.mk)
      (fun b₀ p2 => maj3Any b₀ p2.1 p2.2)
  cost := 3 * S.cost
  cost_le idx := by
    dsimp only
    rw [simPair_cost, simPair_cost]
    have h0 := S.cost_le (fin3Equiv' S.numSeeds idx).1
    have h1 := S.cost_le (fin3Equiv' S.numSeeds idx).2.1
    have h2 := S.cost_le (fin3Equiv' S.numSeeds idx).2.2
    omega

private theorem simRand_maj3Any_errProb_le {k : Nat} {X : Fin k → Type} {β : Type} [DecidableEq β]
    (S : SimRandNOFProtocol k X β) (f : NOFDomain k X → β) (x : NOFDomain k X) :
    (simRand_maj3Any S).toRandNOFProtocol.errProb f x ≤ 3 * (S.toRandNOFProtocol.errProb f x) ^ 2 := by
  let ind (r : Fin S.numSeeds) : ℝ := if (S.proto r).eval x = f x then 0 else 1
  let p_err := S.toRandNOFProtocol.errProb f x
  rw [SimRandNOFProtocol.errProb_eq]
  change (∑ idx : Fin (S.numSeeds ^ 3),
      if (simPair (S.proto (fin3Equiv' S.numSeeds idx).1)
            (simPair (S.proto (fin3Equiv' S.numSeeds idx).2.1)
              (S.proto (fin3Equiv' S.numSeeds idx).2.2) Prod.mk)
          (fun b₀ p2 => maj3Any b₀ p2.1 p2.2)).eval x = f x
      then (0 : ℝ)
      else S.weight (fin3Equiv' S.numSeeds idx).1 * S.weight (fin3Equiv' S.numSeeds idx).2.1 *
          S.weight (fin3Equiv' S.numSeeds idx).2.2) ≤ _
  rw [Fintype.sum_equiv (fin3Equiv' S.numSeeds) _
    (fun p => if (simPair (S.proto p.1) (simPair (S.proto p.2.1) (S.proto p.2.2) Prod.mk)
        (fun b₀ p2 => maj3Any b₀ p2.1 p2.2)).eval x = f x
      then (0 : ℝ) else S.weight p.1 * S.weight p.2.1 * S.weight p.2.2) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hpt_ind : ∀ a b c t : β,
      (if maj3Any a b c = t then (0 : ℝ) else 1) ≤
        (if a = t then (0 : ℝ) else 1) * (if b = t then (0 : ℝ) else 1) +
        (if a = t then (0 : ℝ) else 1) * (if c = t then (0 : ℝ) else 1) +
        (if b = t then (0 : ℝ) else 1) * (if c = t then (0 : ℝ) else 1) := by
    intro a b c t
    by_cases ha : a = t <;> by_cases hb : b = t <;> by_cases hc : c = t <;>
      by_cases hab : a = b <;> simp_all [maj3Any]
  have hpt (r₁ r₂ r₃ : Fin S.numSeeds) :
      (if (simPair (S.proto r₁) (simPair (S.proto r₂) (S.proto r₃) Prod.mk)
          (fun b₀ p2 => maj3Any b₀ p2.1 p2.2)).eval x = f x
       then (0 : ℝ) else S.weight r₁ * S.weight r₂ * S.weight r₃) ≤
      S.weight r₁ * S.weight r₂ * S.weight r₃ *
        (ind r₁ * ind r₂ + ind r₁ * ind r₃ + ind r₂ * ind r₃) := by
    rw [simPair_eval, simPair_eval]
    have hw : 0 ≤ S.weight r₁ * S.weight r₂ * S.weight r₃ :=
      mul_nonneg (mul_nonneg (S.weight_nonneg _) (S.weight_nonneg _)) (S.weight_nonneg _)
    have hi := mul_le_mul_of_nonneg_left
      (hpt_ind ((S.proto r₁).eval x) ((S.proto r₂).eval x) ((S.proto r₃).eval x) (f x)) hw
    refine le_trans (le_of_eq ?_) (hi.trans_eq ?_)
    · dsimp only [maj3Any]; split_ifs <;> ring
    · rfl
  refine (Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ =>
    Finset.sum_le_sum fun r₃ _ => hpt r₁ r₂ r₃).trans_eq ?_
  have hp_eq : (∑ r : Fin S.numSeeds, S.weight r * ind r) = p_err := by
    rw [show p_err = S.toRandNOFProtocol.errProb f x from rfl, SimRandNOFProtocol.errProb_eq]
    exact Finset.sum_congr rfl fun r _ => by dsimp only [ind]; split_ifs <;> ring
  have hrow1 (r₁ r₂ : Fin S.numSeeds) :
      (∑ r₃ : Fin S.numSeeds, S.weight r₁ * S.weight r₂ * S.weight r₃ *
        (ind r₁ * ind r₂ + ind r₁ * ind r₃ + ind r₂ * ind r₃)) =
      S.weight r₁ * S.weight r₂ * (ind r₁ * ind r₂ + (ind r₁ + ind r₂) * p_err) := by
    have hrw (r₃ : Fin S.numSeeds) :
        S.weight r₁ * S.weight r₂ * S.weight r₃ * (ind r₁ * ind r₂ + ind r₁ * ind r₃ + ind r₂ * ind r₃) =
        (S.weight r₁ * S.weight r₂ * ind r₁ * ind r₂) * S.weight r₃ +
          (S.weight r₁ * S.weight r₂ * (ind r₁ + ind r₂)) * (S.weight r₃ * ind r₃) := by ring
    simp_rw [hrw, Finset.sum_add_distrib, ← Finset.mul_sum, S.weight_sum, hp_eq, mul_one]; ring
  have hrow2 (r₁ : Fin S.numSeeds) :
      (∑ r₂ : Fin S.numSeeds, S.weight r₁ * S.weight r₂ * (ind r₁ * ind r₂ + (ind r₁ + ind r₂) * p_err)) =
      S.weight r₁ * (2 * ind r₁ * p_err + p_err ^ 2) := by
    have hrw (r₂ : Fin S.numSeeds) :
        S.weight r₁ * S.weight r₂ * (ind r₁ * ind r₂ + (ind r₁ + ind r₂) * p_err) =
        (S.weight r₁ * ind r₁ * p_err) * S.weight r₂ +
          (S.weight r₁ * (ind r₁ + p_err)) * (S.weight r₂ * ind r₂) := by ring
    simp_rw [hrw, Finset.sum_add_distrib, ← Finset.mul_sum, S.weight_sum, hp_eq, mul_one]; ring
  simp_rw [hrow1, hrow2]
  have hrw1 (r₁ : Fin S.numSeeds) :
      S.weight r₁ * (2 * ind r₁ * p_err + p_err ^ 2) =
      p_err ^ 2 * S.weight r₁ + (2 * p_err) * (S.weight r₁ * ind r₁) := by ring
  simp_rw [hrw1, Finset.sum_add_distrib, ← Finset.mul_sum, S.weight_sum, hp_eq, mul_one]
  ring

private noncomputable def simRandMapOut {k : Nat} {X : Fin k → Type} {β γ : Type}
    (S : SimRandNOFProtocol k X β) (g : β → γ) : SimRandNOFProtocol k X γ where
  numSeeds := S.numSeeds
  numSeeds_pos := S.numSeeds_pos
  weight := S.weight
  weight_nonneg := S.weight_nonneg
  weight_sum := S.weight_sum
  proto idx :=
    { msgLen := (S.proto idx).msgLen
      msg := (S.proto idx).msg
      combine v := g ((S.proto idx).combine v) }
  cost := S.cost
  cost_le := S.cost_le

private theorem simRandMapOut_errProb_le {k : Nat} {X : Fin k → Type} {β γ : Type}
    [DecidableEq β] [DecidableEq γ]
    (S : SimRandNOFProtocol k X β) (g : β → γ) (f : NOFDomain k X → β) (x : NOFDomain k X) :
    (simRandMapOut S g).toRandNOFProtocol.errProb (fun y => g (f y)) x ≤
      S.toRandNOFProtocol.errProb f x := by
  rw [SimRandNOFProtocol.errProb_eq, SimRandNOFProtocol.errProb_eq]
  refine Finset.sum_le_sum fun idx _ => ?_
  change (if g ((S.proto idx).eval x) = g (f x) then (0 : ℝ) else S.weight idx) ≤ _
  by_cases h : (S.proto idx).eval x = f x
  · simp [h]
  · split_ifs
    · exact S.weight_nonneg idx
    · exact le_rfl

private def mod3SmallDet {k n : Nat} (hk2 : 2 ≤ k) :
    SimNOFProtocol k (fun _ => Fin n → Bool) Bool where
  msgLen j := if j.val < 2 then n else 0
  msg j w i :=
    if h0 : j.val = 0 then
      xorFinset (Finset.univ.filter fun t : Fin k => t.val ≠ 0)
        fun t => if ht : t = j then false else w t ht ⟨i.val, by have hi := i.isLt; simp [h0] at hi; exact hi⟩
    else if h1 : j.val = 1 then
      w ⟨0, by omega⟩ (fun heq => by have hv := congrArg Fin.val heq; simp at hv; omega)
        ⟨i.val, by have hi := i.isLt; simp [h1] at hi; exact hi⟩
    else false
  combine b :=
    decide ((∑ i : Fin n, mod3RowXor fun idx : Fin 2 =>
      if idx.val = 0 then b ⟨1, by omega⟩ ⟨i.val, by simp [show (1 : Nat) < 2 by decide]⟩
      else b ⟨0, by omega⟩ ⟨i.val, by simp [show (0 : Nat) < 2 by decide]⟩) = 0)

private theorem mod3SmallDet_eval {k n : Nat} (hk2 : 2 ≤ k)
    (X : NOFDomain k (fun _ => Fin n → Bool)) :
    (mod3SmallDet hk2).eval X = mod3Xor k n X := by
  dsimp only [mod3SmallDet, SimNOFProtocol.eval, mod3Xor, mod3XorSum, nofViewOf]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxor_eq : xorFinset Finset.univ (fun idx : Fin 2 =>
      if idx.val = 0 then X ⟨0, by omega⟩ i
      else xorFinset (Finset.univ.filter fun t : Fin k => t.val ≠ 0)
        (fun t => if ht : t = ⟨0, by omega⟩ then false else X t i)) =
      xorFinset Finset.univ (fun t : Fin k => X t i) := by
    apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
        BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
    rw [sgn_xorFinset, sgn_xorFinset, Fin.prod_univ_two]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, show ¬ (1 : Nat) = 0 by decide]
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k)) _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
    have hf_eq : Finset.univ.filter (fun t : Fin k => t.val ≠ 0) =
        (Finset.univ : Finset (Fin k)).erase ⟨0, by omega⟩ := by
      ext t; simp [Fin.ext_iff]
    have h1 : BPSNOFDiscrepancyAndGIPBounds.sgn (xorFinset (Finset.univ.filter fun t : Fin k => t.val ≠ 0)
        fun t => if ht : t = ⟨0, by omega⟩ then false else X t i) =
        ∏ t ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, by omega⟩,
          BPSNOFDiscrepancyAndGIPBounds.sgn (X t i) := by
      rw [sgn_xorFinset, hf_eq]
      refine Finset.prod_congr rfl fun t ht => ?_
      have hne : t ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp ht).1
      rw [dite_f hne]
    rw [h1]
  dsimp only [mod3RowXor]
  simp only [show ¬ (1 : Nat) = 0 by decide, ↓reduceDIte]
  exact congrArg (fun b : Bool => if b then (1 : ZMod 3) else 0) hxor_eq

private theorem mod3SmallDet_cost {k n : Nat} (hk2 : 2 ≤ k) :
    (mod3SmallDet hk2 (n := n)).simCost = 2 * n := by
  dsimp only [mod3SmallDet, SimNOFProtocol.simCost]
  have hf : Finset.univ.filter (fun j : Fin k => j.val < 2) = {⟨0, by omega⟩, ⟨1, hk2⟩} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hf, Finset.sum_pair (by
    intro h; have := congrArg Fin.val h; simp at this)]
  ring

private noncomputable def foldK (k₀ k m : Nat) (_hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k)
    (X : NOFDomain k (fun _ => Fin m → Bool)) : NOFDomain k₀ (fun _ => Fin m → Bool) :=
  fun j i =>
    if hj : j.val + 1 < k₀ then X ⟨j.val, by omega⟩ i
    else xorFinset (Finset.univ.filter fun t : Fin k => k₀ - 1 ≤ t.val) fun t => X t i

private theorem mod3XorSum_foldK {k₀ k m : Nat} (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k)
    (X : NOFDomain k (fun _ => Fin m → Bool)) :
    mod3XorSum k₀ m (foldK k₀ k m hk₀ hk X) = mod3XorSum k m X := by
  dsimp only [mod3XorSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxor_eq : xorFinset Finset.univ (fun j : Fin k₀ => foldK k₀ k m hk₀ hk X j i) =
      xorFinset Finset.univ (fun t : Fin k => X t i) := by
    apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
        BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
    rw [sgn_xorFinset, sgn_xorFinset,
      ← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin k)))
        (fun t => t.val < k₀ - 1),
      ← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin k₀)))
        (fun j => j.val + 1 < k₀)]
    have hpre : (∏ j ∈ Finset.univ.filter (fun j : Fin k₀ => j.val + 1 < k₀),
        BPSNOFDiscrepancyAndGIPBounds.sgn (foldK k₀ k m hk₀ hk X j i)) =
        ∏ t ∈ Finset.univ.filter (fun t : Fin k => t.val < k₀ - 1),
          BPSNOFDiscrepancyAndGIPBounds.sgn (X t i) := by
      refine Finset.prod_bij (fun j _ => ⟨j.val, by have := j.isLt; omega⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hj).2; change j.val < k₀ - 1; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun t ht => ⟨⟨t.val, by have := (Finset.mem_filter.mp ht).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp ht).2; change t.val + 1 < k₀; omega⟩, rfl⟩)
        (fun j hj => by
          have hjlt := (Finset.mem_filter.mp hj).2
          dsimp only [foldK]
          rw [dite_t hjlt])
    have hlast_set : Finset.univ.filter (fun j : Fin k₀ => ¬ j.val + 1 < k₀) = {⟨k₀ - 1, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    have htail_set : Finset.univ.filter (fun t : Fin k => ¬ t.val < k₀ - 1) =
        Finset.univ.filter (fun t : Fin k => k₀ - 1 ≤ t.val) := by
      ext t; simp [not_lt]
    have hlast_prod : (∏ j ∈ Finset.univ.filter (fun j : Fin k₀ => ¬ j.val + 1 < k₀),
        BPSNOFDiscrepancyAndGIPBounds.sgn (foldK k₀ k m hk₀ hk X j i)) =
        ∏ t ∈ Finset.univ.filter (fun t : Fin k => ¬ t.val < k₀ - 1),
          BPSNOFDiscrepancyAndGIPBounds.sgn (X t i) := by
      rw [hlast_set, Finset.prod_singleton, htail_set]
      dsimp only [foldK]
      rw [dite_f (by omega : ¬ (k₀ - 1 + 1 < k₀)), sgn_xorFinset]
    rw [hpre, hlast_prod]
  dsimp only [mod3RowXor]
  rw [hxor_eq]

private def pullFoldSimProto {k₀ k m : Nat} {β : Type} (_hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k)
    (s : SimNOFProtocol k₀ (fun _ => Fin m → Bool) β) :
    SimNOFProtocol k (fun _ => Fin m → Bool) β where
  msgLen p := if hp : p.val < k₀ then s.msgLen ⟨p.val, hp⟩ else 0
  msg p w idx :=
    if hp : p.val < k₀ then
      let w0 : NOFView k₀ (fun _ => Fin m → Bool) ⟨p.val, hp⟩ := fun q hq =>
        if hq1 : q.val + 1 < k₀ then
          w ⟨q.val, by omega⟩ (fun heq => hq (Fin.ext (by simpa using congrArg Fin.val heq)))
        else fun i =>
          xorFinset (Finset.univ.filter fun t : Fin k => k₀ - 1 ≤ t.val) fun t =>
            if ht : t = p then false else w t ht i
      s.msg ⟨p.val, hp⟩ w0 (idx.cast (dite_t hp))
    else false
  combine b := s.combine fun q idx => b ⟨q.val, by omega⟩ (idx.cast (dite_t q.isLt).symm)

private theorem pullFoldSimProto_eval {k₀ k m : Nat} {β : Type} (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k)
    (s : SimNOFProtocol k₀ (fun _ => Fin m → Bool) β)
    (X : NOFDomain k (fun _ => Fin m → Bool)) :
    (pullFoldSimProto hk₀ hk s).eval X = s.eval (foldK k₀ k m hk₀ hk X) := by
  dsimp only [pullFoldSimProto, SimNOFProtocol.eval]
  congr 1
  funext q idx
  simp only [q.isLt, ↓reduceDIte]
  congr 1
  funext q' hq' i
  dsimp only [nofViewOf, foldK]
  by_cases hq1 : q'.val + 1 < k₀
  · rw [dite_t hq1, dite_t hq1]
  · rw [dite_f hq1, dite_f hq1]
    apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
        BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
    rw [sgn_xorFinset, sgn_xorFinset]
    refine Finset.prod_congr rfl fun t ht => ?_
    have hq_lt : q.val < k₀ := q.isLt
    have hq'val : q'.val = k₀ - 1 := by omega
    have hp_ne : q.val ≠ k₀ - 1 := fun h => hq' (Fin.ext (hq'val.trans h.symm))
    have htge : k₀ - 1 ≤ t.val := (Finset.mem_filter.mp ht).2
    have hne : t ≠ ⟨q.val, by omega⟩ := fun heq => by
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    rw [dite_f hne]

private theorem pullFoldSimProto_cost {k₀ k m : Nat} {β : Type} (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k)
    (s : SimNOFProtocol k₀ (fun _ => Fin m → Bool) β) :
    (pullFoldSimProto hk₀ hk s).simCost = s.simCost := by
  dsimp only [pullFoldSimProto, SimNOFProtocol.simCost]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun p : Fin k => p.val < k₀)]
  have hzero : (∑ p ∈ Finset.univ.filter (fun p : Fin k => ¬ p.val < k₀),
      if hp : p.val < k₀ then s.msgLen ⟨p.val, hp⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun p hp => ⟨p.val, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun q _ => ⟨⟨q.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.isLt⟩, rfl⟩)
    (fun p hp => by simp [(Finset.mem_filter.mp hp).2])

private noncomputable def mod3Maj3Proto (k sb : Nat) (hk : 1 ≤ k) :
    SimRandNOFProtocol k (fun _ => Fin sb → Bool) (ZMod 3) :=
  simRand_maj3Any (simRand_maj3Any (simRand_maj3Any (mod3SumProto k sb hk)))

private theorem mod3Maj3Proto_cost (k sb : Nat) (hk : 1 ≤ k) :
    (mod3Maj3Proto k sb hk).cost = 54 * k := by
  dsimp only [mod3Maj3Proto, simRand_maj3Any, mod3SumProto]
  ring

private theorem mod3Maj3Proto_err (k sb : Nat) (hk : 1 ≤ k) (h4sb : 4 * sb ≤ 2 ^ k)
    (X : NOFDomain k (fun _ => Fin sb → Bool)) :
    (mod3Maj3Proto k sb hk).toRandNOFProtocol.errProb (mod3XorSum k sb) X ≤ 1 / 15 := by
  let m0 := mod3SumProto k sb hk
  let m1 := simRand_maj3Any m0
  let m2 := simRand_maj3Any m1
  have h0 : m0.toRandNOFProtocol.errProb (mod3XorSum k sb) X ≤ 1 / 4 := by
    refine (mod3SumProto_err hk X).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by linarith : sb * 4 ≤ 1 * 2 ^ k)
  have h1 := (simRand_maj3Any_errProb_le m0 _ X).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
      rw [SimRandNOFProtocol.errProb_eq]
      exact Finset.sum_nonneg fun _ _ => by split_ifs; exacts [le_rfl, m0.weight_nonneg _])
      h0 2) (by norm_num))
  have h2 := (simRand_maj3Any_errProb_le m1 _ X).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
      rw [SimRandNOFProtocol.errProb_eq]
      exact Finset.sum_nonneg fun _ _ => by split_ifs; exacts [le_rfl, m1.weight_nonneg _])
      h1 2) (by norm_num))
  have h3 := (simRand_maj3Any_errProb_le m2 _ X).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
      rw [SimRandNOFProtocol.errProb_eq]
      exact Finset.sum_nonneg fun _ _ => by split_ifs; exacts [le_rfl, m2.weight_nonneg _])
      h2 2) (by norm_num))
  exact h3.trans (by norm_num)

private noncomputable def mod3BlockProto (k n sb off : Nat) (hk : 1 ≤ k)
    (hoff_ub : ∀ i' : Fin sb, off + i'.val < n) :
    SimRandNOFProtocol k (fun _ => Fin n → Bool) (ZMod 3) :=
  let base := mod3Maj3Proto k sb hk
  { numSeeds := base.numSeeds, numSeeds_pos := base.numSeeds_pos, weight := base.weight,
    weight_nonneg := base.weight_nonneg, weight_sum := base.weight_sum,
    proto idx :=
      { msgLen := (base.proto idx).msgLen
        msg j w := (base.proto idx).msg j fun r hr i' => w r hr ⟨off + i'.val, hoff_ub i'⟩
        combine := (base.proto idx).combine }
    cost := base.cost, cost_le idx := base.cost_le idx }

private theorem mod3BlockProto_cost (k n sb off : Nat) (hk : 1 ≤ k)
    (hoff_ub : ∀ i' : Fin sb, off + i'.val < n) :
    (mod3BlockProto k n sb off hk hoff_ub).cost = 54 * k :=
  mod3Maj3Proto_cost k sb hk

private theorem mod3BlockProto_err (k n sb off : Nat) (hk : 1 ≤ k)
    (hoff_ub : ∀ i' : Fin sb, off + i'.val < n) (h4sb : 4 * sb ≤ 2 ^ k)
    (X : NOFDomain k (fun _ => Fin n → Bool)) :
    (mod3BlockProto k n sb off hk hoff_ub).toRandNOFProtocol.errProb
      (fun Y => mod3XorSum k sb (fun j i' => Y j ⟨off + i'.val, hoff_ub i'⟩)) X ≤ 1 / 15 := by
  let Xs : NOFDomain k (fun _ => Fin sb → Bool) := fun j i' => X j ⟨off + i'.val, hoff_ub i'⟩
  have heq : (mod3BlockProto k n sb off hk hoff_ub).toRandNOFProtocol.errProb
      (fun Y => mod3XorSum k sb (fun j i' => Y j ⟨off + i'.val, hoff_ub i'⟩)) X =
      (mod3Maj3Proto k sb hk).toRandNOFProtocol.errProb (mod3XorSum k sb) Xs := by
    rw [SimRandNOFProtocol.errProb_eq, SimRandNOFProtocol.errProb_eq]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rfl
  rw [heq]
  exact mod3Maj3Proto_err k sb hk h4sb Xs

private theorem mod3XorSum_block_split {k n : Nat} (B : Nat) (s : Fin B → Nat) (off : Fin B → Nat)
    (hoff_ub : ∀ b (i' : Fin (s b)), off b + i'.val < n)
    (eIdx : (b : Fin B) × Fin (s b) ≃ Fin n)
    (heIdx : ∀ p, eIdx p = ⟨off p.1 + p.2.val, hoff_ub p.1 p.2⟩)
    (X : NOFDomain k (fun _ => Fin n → Bool)) :
    mod3XorSum k n X = ∑ b : Fin B,
      mod3XorSum k (s b) (fun j i' => X j ⟨off b + i'.val, hoff_ub b i'⟩) := by
  dsimp only [mod3XorSum]
  rw [← Fintype.sum_equiv eIdx (fun p => mod3RowXor fun j => X j (eIdx p))
    (fun i => mod3RowXor fun j => X j i) (fun _ => rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [heIdx ⟨b, i'⟩]

/-- **Theorem 5.4 (`ps17_mod3_simultaneous_ub`, `[PS17-E2]`):**
For every target error `ε > 0`, there is a constant `C > 0` such that for all `n ≥ 1`, `k ≥ 2`,
and `k ≥ log_2 n`, there is a public-coin simultaneous randomized `k`-party NOF protocol computing
`MOD_3 ∘ XOR` (`mod3Xor k n`) with pointwise error at most `ε` and cost at most
`C * (log_2 n + 1)`. -/
theorem ps17_mod3_simultaneous_ub {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : Nat}, 1 ≤ n → 2 ≤ k → Real.logb 2 (n : ℝ) ≤ (k : ℝ) →
      ∃ S : SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool,
        (∀ X : NOFDomain k (fun _ => Fin n → Bool), S.toRandNOFProtocol.errProb (mod3Xor k n) X ≤ ε) ∧
        (S.cost : ℝ) ≤ C * (Real.logb 2 (n : ℝ) + 1) := by
  let t : Nat := Nat.ceil (max 0 (Real.logb (9 / 7) (1 / ε)))
  refine ⟨((3 ^ t * 540 : Nat) : ℝ), by positivity, fun {n k} hn hk2 hk => ?_⟩
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn)
  have hbase_exists : ∃ S0 : SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool,
      (∀ X : NOFDomain k (fun _ => Fin n → Bool),
        S0.toRandNOFProtocol.errProb (mod3Xor k n) X ≤ 1 / 3) ∧
      (S0.cost : ℝ) ≤ 540 * (Real.logb 2 (n : ℝ) + 1) := by
    by_cases h4n : 4 * n ≤ 2 ^ k
    · let L := Nat.log 2 (4 * n)
      let k₀ := if 4 * n ≤ 2 ^ L then L else L + 1
      have h4n_le_k0 : 4 * n ≤ 2 ^ k₀ := by
        dsimp only [k₀]
        split_ifs with hL
        · exact hL
        · exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4 * n))
      have hk0_ge2 : 2 ≤ k₀ := by
        by_contra hlt2
        have hpow : 2 ^ k₀ ≤ 2 := by
          have : k₀ ≤ 1 := by omega
          calc 2 ^ k₀ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 2) this
            _ = 2 := by decide
        omega
      have hk0_ge1 : 1 ≤ k₀ := by omega
      have hk0_le_k : k₀ ≤ k := by
        dsimp only [k₀]
        split_ifs with hL
        · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
            ((Nat.pow_log_le_self 2 (by omega : 4 * n ≠ 0)).trans h4n)
        · have h2L_lt : 2 ^ L < 2 ^ k := lt_of_lt_of_le (lt_of_not_ge hL) h4n
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2L_lt
      have hk0_le_log : (k₀ : ℝ) ≤ Real.logb 2 (n : ℝ) + 3 := by
        have hlt_pow : 4 * n < 2 ^ (Nat.log 2 n + 3) := by
          have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
          rw [show Nat.log 2 n + 3 = (Nat.log 2 n + 1) + 2 by omega, Nat.pow_add]
          omega
        have hL_le : L ≤ Nat.log 2 n + 2 := by
          by_contra hge
          have h1 : 2 ^ (Nat.log 2 n + 3) ≤ 2 ^ L :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have h2 : 2 ^ L ≤ 4 * n := Nat.pow_log_le_self 2 (by omega : 4 * n ≠ 0)
          omega
        have hk0_nat : k₀ ≤ Nat.log 2 n + 3 := by dsimp only [k₀]; split_ifs <;> omega
        have hlog_nat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
          have hp : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
            rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
            (by exact_mod_cast hn)).mpr hp
        have hk0_r : (k₀ : ℝ) ≤ (Nat.log 2 n : ℝ) + 3 := by exact_mod_cast hk0_nat
        linarith
      let baseSum := mod3SumProto k₀ n hk0_ge1
      let baseBool := simRandMapOut baseSum (fun s : ZMod 3 => decide (s = 0))
      let S0 : SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool :=
        { numSeeds := baseBool.numSeeds
          numSeeds_pos := baseBool.numSeeds_pos
          weight := baseBool.weight
          weight_nonneg := baseBool.weight_nonneg
          weight_sum := baseBool.weight_sum
          proto idx := pullFoldSimProto hk0_ge1 hk0_le_k (baseBool.proto idx)
          cost := baseBool.cost
          cost_le idx := by rw [pullFoldSimProto_cost]; exact baseBool.cost_le idx }
      refine ⟨S0, fun X => ?_, ?_⟩
      · have herr_eq : S0.toRandNOFProtocol.errProb (mod3Xor k n) X =
            baseBool.toRandNOFProtocol.errProb (fun Y => decide (mod3XorSum k₀ n Y = 0))
              (foldK k₀ k n hk0_ge1 hk0_le_k X) := by
          rw [SimRandNOFProtocol.errProb_eq, SimRandNOFProtocol.errProb_eq]
          refine Finset.sum_congr rfl fun idx _ => ?_
          dsimp only [S0]
          rw [pullFoldSimProto_eval]
          have hf_eq : mod3Xor k n X = decide (mod3XorSum k₀ n (foldK k₀ k n hk0_ge1 hk0_le_k X) = 0) := by
            dsimp only [mod3Xor]
            rw [mod3XorSum_foldK]
          rw [hf_eq]
        rw [herr_eq]
        have hmap := simRandMapOut_errProb_le baseSum (fun s : ZMod 3 => decide (s = 0))
          (mod3XorSum k₀ n) (foldK k₀ k n hk0_ge1 hk0_le_k X)
        have hsum := mod3SumProto_err hk0_ge1 (foldK k₀ k n hk0_ge1 hk0_le_k X)
        have hq : (n : ℝ) / (2 : ℝ) ^ k₀ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          exact_mod_cast (by linarith : n * 4 ≤ 1 * 2 ^ k₀)
        linarith
      · have hcost_eq : S0.cost = 2 * k₀ := rfl
        rw [hcost_eq]; push_cast; linarith
    · have hlt4n : 2 ^ k < 4 * n := lt_of_not_ge h4n
      by_cases hn20 : n < 20
      · let Sdet := mod3SmallDet (n := n) hk2
        let S0 : SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool :=
          { numSeeds := 1, numSeeds_pos := by decide, weight _ := 1, weight_nonneg _ := by norm_num,
            weight_sum := by simp, proto _ := Sdet, cost := Sdet.simCost, cost_le _ := le_rfl }
        refine ⟨S0, fun X => ?_, ?_⟩
        · rw [SimRandNOFProtocol.errProb_eq]; simp [S0, Sdet, mod3SmallDet_eval]
        · have hc : S0.cost = 2 * n := mod3SmallDet_cost hk2
          rw [hc]
          have h2n : ((2 * n : Nat) : ℝ) ≤ 40 := by exact_mod_cast (by omega : 2 * n ≤ 40)
          linarith
      · have hn_ge20 : 20 ≤ n := le_of_not_gt hn20
        have hn_le_2k : n ≤ 2 ^ k := by
          have h : (n : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) :=
            (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn)).mp hk
          rw [Real.rpow_natCast] at h; exact_mod_cast h
        let q : Nat := n / 5; let r : Nat := n % 5
        let s : Fin 5 → Nat := fun b => q + if b.val < r then 1 else 0
        have hq_ge4 : 4 ≤ q := by omega
        have hs_sum : ∑ b : Fin 5, s b = n := by
          rw [Fin.sum_univ_five]; dsimp only [s, q, r]
          have hdiv : 5 * (n / 5) + n % 5 = n := Nat.div_add_mod n 5
          rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with
            h0 | h1 | h2 | h3 | h4
          · simp [h0]; omega
          · simp [h1]; omega
          · simp [h2]; omega
          · simp [h3]; omega
          · simp [h4]; omega
        have h4s_le : ∀ b : Fin 5, 4 * s b ≤ 2 ^ k := fun b => by
          by_cases hr0 : r = 0
          · have : s b = q := by simp [s, hr0]
            omega
          · have : s b ≤ q + 1 := by dsimp only [s]; split_ifs <;> omega
            omega
        let off : Fin 5 → Nat := fun b => ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => j < b), s j
        have hoff_ub (b : Fin 5) (i' : Fin (s b)) : off b + i'.val < n := by
          have hpart : ∑ j : Fin 5, s j = (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => j < b), s j) +
              (s b + ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => b < j), s j) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 5 => j < b)]; congr 1
            have hb_mem : b ∈ Finset.univ.filter (fun j : Fin 5 => ¬ j < b) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl b⟩
            rw [← Finset.add_sum_erase _ _ hb_mem]; congr 2; ext j
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hne, hge⟩ => lt_of_le_of_ne (not_lt.mp hge) hne.symm,
              fun hbj => ⟨ne_of_gt hbj, not_lt.mpr (le_of_lt hbj)⟩⟩
          have hlt := i'.isLt; dsimp only [off]; omega
        let fIdx : (b : Fin 5) × Fin (s b) → Fin n := fun p => ⟨off p.1 + p.2.val, hoff_ub p.1 p.2⟩
        have hf_inj : Function.Injective fIdx := by
          rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
          have hv : off b₁ + i₁.val = off b₂ + i₂.val := congrArg Fin.val heq
          have hle_lt (a b : Fin 5) (hab : a < b) : off a + s a ≤ off b := by
            dsimp only [off]
            have hsub : insert a (Finset.univ.filter fun j : Fin 5 => j < a) ⊆
                Finset.univ.filter fun j : Fin 5 => j < b := fun j hj => by
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hj').2 hab⟩
            have hnot : a ∉ Finset.univ.filter (fun j : Fin 5 => j < a) := by simp
            calc (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => j < a), s j) + s a
                = ∑ j ∈ insert a (Finset.univ.filter fun j : Fin 5 => j < a), s j := by
                    rw [Finset.sum_insert hnot, Nat.add_comm]
              _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => j < b), s j := Finset.sum_le_sum_of_subset hsub
          rcases lt_trichotomy b₁ b₂ with h12 | rfl | h21
          · have := hle_lt b₁ b₂ h12; have := i₁.isLt; omega
          · congr 1; exact Fin.ext (by omega)
          · have := hle_lt b₂ b₁ h21; have := i₂.isLt; omega
        have hcard : Fintype.card ((b : Fin 5) × Fin (s b)) = Fintype.card (Fin n) := by
          simp [Fintype.card_sigma, hs_sum]
        let eIdx : (b : Fin 5) × Fin (s b) ≃ Fin n :=
          Equiv.ofBijective fIdx ((Fintype.bijective_iff_injective_and_card fIdx).mpr ⟨hf_inj, hcard⟩)
        let sliceX (b : Fin 5) (X : NOFDomain k (fun _ => Fin n → Bool)) :
            NOFDomain k (fun _ => Fin (s b) → Bool) := fun j i' => X j ⟨off b + i'.val, hoff_ub b i'⟩
        let blockRand (b : Fin 5) : SimRandNOFProtocol k (fun _ => Fin n → Bool) (ZMod 3) :=
          mod3BlockProto k n (s b) (off b) (by omega) (hoff_ub b)
        have hblock_err (b : Fin 5) (X : NOFDomain k (fun _ => Fin n → Bool)) :
            (blockRand b).toRandNOFProtocol.errProb (fun Y => mod3XorSum k (s b) (sliceX b Y)) X ≤
              1 / 15 :=
          mod3BlockProto_err k n (s b) (off b) (by omega) (hoff_ub b) (h4s_le b) X
        let S01 := simRand_pair (blockRand 0) (blockRand 1) (fun a b => a + b)
        let S23 := simRand_pair (blockRand 2) (blockRand 3) (fun a b => a + b)
        let S0123 := simRand_pair S01 S23 (fun a b => a + b)
        let Ssum := simRand_pair S0123 (blockRand 4) (fun a b => a + b)
        let S0 := simRandMapOut Ssum (fun s : ZMod 3 => decide (s = 0))
        refine ⟨S0, fun X => ?_, ?_⟩
        · have hfn : (fun Y => decide ((((mod3XorSum k (s 0) (sliceX 0 Y) +
              mod3XorSum k (s 1) (sliceX 1 Y)) +
              (mod3XorSum k (s 2) (sliceX 2 Y) + mod3XorSum k (s 3) (sliceX 3 Y))) +
              mod3XorSum k (s 4) (sliceX 4 Y)) = 0)) = mod3Xor k n := by
            funext Y
            dsimp only [mod3Xor]
            congr 1; congr 1
            rw [mod3XorSum_block_split 5 s off hoff_ub eIdx (fun _ => rfl) Y, Fin.sum_univ_five]
            ring
          rw [← hfn]
          refine (simRandMapOut_errProb_le Ssum (fun z : ZMod 3 => decide (z = 0)) _ X).trans ?_
          have ht4 := simRand_pair_errProb_le S0123 (blockRand 4) (· + ·)
            (fun Y => (mod3XorSum k (s 0) (sliceX 0 Y) + mod3XorSum k (s 1) (sliceX 1 Y)) +
              (mod3XorSum k (s 2) (sliceX 2 Y) + mod3XorSum k (s 3) (sliceX 3 Y)))
            (fun Y => mod3XorSum k (s 4) (sliceX 4 Y)) X
          have ht0123 := simRand_pair_errProb_le S01 S23 (· + ·)
            (fun Y => mod3XorSum k (s 0) (sliceX 0 Y) + mod3XorSum k (s 1) (sliceX 1 Y))
            (fun Y => mod3XorSum k (s 2) (sliceX 2 Y) + mod3XorSum k (s 3) (sliceX 3 Y)) X
          have ht01 := simRand_pair_errProb_le (blockRand 0) (blockRand 1) (· + ·)
            (fun Y => mod3XorSum k (s 0) (sliceX 0 Y))
            (fun Y => mod3XorSum k (s 1) (sliceX 1 Y)) X
          have ht23 := simRand_pair_errProb_le (blockRand 2) (blockRand 3) (· + ·)
            (fun Y => mod3XorSum k (s 2) (sliceX 2 Y))
            (fun Y => mod3XorSum k (s 3) (sliceX 3 Y)) X
          linarith [hblock_err 0 X, hblock_err 1 X, hblock_err 2 X, hblock_err 3 X, hblock_err 4 X]
        · have hbc (b : Fin 5) : (blockRand b).cost = 54 * k :=
            mod3BlockProto_cost k n (s b) (off b) (by omega) (hoff_ub b)
          have hScost : S0.cost = 270 * k := by
            dsimp only [S0, Ssum, S0123, S01, S23, simRandMapOut, simRand_pair]
            rw [hbc 0, hbc 1, hbc 2, hbc 3, hbc 4]; ring
          have hk_lt : (k : ℝ) < Real.logb 2 (4 * (n : ℝ)) := by
            rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 0 < 4 * n)),
              Real.rpow_natCast]
            exact_mod_cast hlt4n
          have h4n_mul : Real.logb 2 (4 * (n : ℝ)) = 2 + Real.logb 2 (n : ℝ) := by
            rw [Real.logb_mul (by norm_num) (by exact_mod_cast (by omega : n ≠ 0)),
              show (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
            norm_num
          rw [hScost]; push_cast
          linarith
  obtain ⟨S0, hS0_err, hS0_cost⟩ := hbase_exists
  let S := simRand_amp S0 t
  refine ⟨S, fun X => ?_, ?_⟩
  · refine (simRand_amp_errProb_le S0 (mod3Xor k n) X (hS0_err X) t).trans ?_
    have ht_ge : Real.logb (9 / 7) (1 / ε) ≤ (t : ℝ) :=
      (le_max_right 0 _).trans (Nat.le_ceil _)
    have hpow_ge : 1 / ε ≤ (9 / 7 : ℝ) ^ t := by
      have h1 := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 9 / 7) (by positivity)).mp ht_ge
      simpa [Real.rpow_natCast] using h1
    have h79_le : (7 / 9 : ℝ) ^ t ≤ ε := by
      have hinv : (7 / 9 : ℝ) ^ t = ((9 / 7 : ℝ) ^ t)⁻¹ := by
        rw [← inv_pow]; congr 1; norm_num
      rw [hinv]
      have h1 : ((9 / 7 : ℝ) ^ t)⁻¹ ≤ (1 / ε)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow_ge
      simpa using h1
    linarith
  · rw [show S.cost = 3 ^ t * S0.cost from simRand_amp_cost S0 t]
    have hmul := mul_le_mul_of_nonneg_left hS0_cost (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ t)
    push_cast at hmul ⊢
    linarith

/-- **Explicit `k = 1` Impossibility Witness (`[PS17-E2]` / `[PS17-E4]`):**
For `k = 1` and `n ≥ 1`, `k ≥ log_2 n` holds for `n ∈ {1, 2}`, yet NO randomized `1`-party NOF
protocol can achieve pointwise error `< 1 / 2` on `mod3Xor 1 n`, confirming that `k ≥ 2` is necessary
in Theorem 5.4. -/
theorem mod3Xor_one_party_impossible {n : Nat} (hn : 1 ≤ n)
    (R : RandNOFProtocol 1 (fun _ => Fin n → Bool) Bool) :
    ∃ X : NOFDomain 1 (fun _ => Fin n → Bool), (1 / 2 : ℝ) ≤ R.errProb (mod3Xor 1 n) X := by
  by_contra hlt
  push Not at hlt
  let X0 : NOFDomain 1 (fun _ => Fin n → Bool) := fun _ _ => false
  let X1 : NOFDomain 1 (fun _ => Fin n → Bool) := fun _ i => decide (i.val = 0)
  have hx0 : mod3Xor 1 n X0 = true := by
    have hsum : mod3XorSum 1 n X0 = 0 := Finset.sum_eq_zero fun i _ => by
      have hx : xorFinset Finset.univ (fun j : Fin 1 => X0 j i) = false := by
        apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
            BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
        rw [sgn_xorFinset]; rfl
      dsimp only [mod3RowXor]; rw [hx]; rfl
    simp [mod3Xor, hsum]
  have hx1 : mod3Xor 1 n X1 = false := by
    have hrow0 : mod3RowXor (fun j : Fin 1 => X1 j ⟨0, hn⟩) = 1 := by
      have hx : xorFinset Finset.univ (fun j : Fin 1 => X1 j ⟨0, hn⟩) = true := by
        apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
            BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
        rw [sgn_xorFinset, Fin.prod_univ_one]; rfl
      dsimp only [mod3RowXor]; rw [hx]; rfl
    have hother : ∀ i : Fin n, i.val ≠ 0 → mod3RowXor (fun j : Fin 1 => X1 j i) = 0 := fun i hi => by
      have hx : xorFinset Finset.univ (fun j : Fin 1 => X1 j i) = false := by
        apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
            BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
        rw [sgn_xorFinset, Fin.prod_univ_one]; simp [X1, hi, BPSNOFDiscrepancyAndGIPBounds.sgn]
      dsimp only [mod3RowXor]; rw [hx]; rfl
    have hsum : mod3XorSum 1 n X1 = 1 := by
      dsimp only [mod3XorSum]
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
        hrow0, Finset.sum_eq_zero fun i hi => hother i (fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)),
        add_zero]
    simp [mod3Xor, hsum]
  have hview_eq : ∀ r : Fin R.numSeeds, (R.proto r).eval X0 = (R.proto r).eval X1 := by
    intro r
    suffices h : ∀ π : NOFProtocol 1 (fun _ => Fin n → Bool) Bool, π.eval X0 = π.eval X1 from h (R.proto r)
    intro π
    induction π with
    | leaf _ => rfl
    | speak j f l r_p ihl ihr =>
        have hw : nofViewOf j X0 = nofViewOf j X1 := by
          funext i hi
          exact False.elim (hi (Fin.ext (by omega : i.val = j.val)))
        change (if f (nofViewOf j X0) then r_p.eval X0 else l.eval X0) =
          (if f (nofViewOf j X1) then r_p.eval X1 else l.eval X1)
        rw [hw]
        cases f (nofViewOf j X1) <;> [exact ihl; exact ihr]
  have hsum : R.errProb (mod3Xor 1 n) X0 + R.errProb (mod3Xor 1 n) X1 = 1 := by
    dsimp only [RandNOFProtocol.errProb]
    rw [hx0, hx1, ← Finset.sum_add_distrib]
    have hpt (r : Fin R.numSeeds) :
        (if (R.proto r).eval X0 = true then (0 : ℝ) else R.weight r) +
          (if (R.proto r).eval X1 = false then (0 : ℝ) else R.weight r) = R.weight r := by
      rw [← hview_eq r]; cases (R.proto r).eval X0 <;> simp
    simp_rw [hpt, R.weight_sum]
  linarith [hlt X0, hlt X1]

/-! ## Section 4: Two-Party (`k = 2`) `∉ InBPPcc` Separations (`GIP`, `DISJ`, `MOD_3 ∘ XOR`) -/

/-- Two-party Inner Product family `GIP_{n,2}` packaged as a `CommFamily`. -/
def gip2CommFamily : CommFamily where
  X n := Fin n → Bool
  Y n := Fin n → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n
  cardX_le n := by simp
  cardY_le n := by simp
  fn n x y := gip 2 n ![x, y]

/-- Two-party Set Disjointness family `DISJ_{n,2}` packaged as a `CommFamily`. -/
def disj2CommFamily : CommFamily where
  X n := Fin n → Bool
  Y n := Fin n → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n
  cardX_le n := by simp
  cardY_le n := by simp
  fn n x y := disjPS17 2 n ![x, y]

/-- Two-party `MOD_3 ∘ XOR` family `F_{n,2}` packaged as a `CommFamily`. -/
def mod3Xor2CommFamily : CommFamily where
  X n := Fin n → Bool
  Y n := Fin n → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n
  cardX_le n := by simp
  cardY_le n := by simp
  fn n x y := mod3Xor 2 n ![x, y]

private def detCommToNOF2Uniform {X α : Type} :
    DetCommProtocol X X α → NOFProtocol 2 (fun _ => X) α
  | .leaf a => .leaf a
  | .alice f l r =>
      .speak 1 (fun w => f (w 0 (by decide))) (detCommToNOF2Uniform l) (detCommToNOF2Uniform r)
  | .bob g l r =>
      .speak 0 (fun w => g (w 1 (by decide))) (detCommToNOF2Uniform l) (detCommToNOF2Uniform r)

private theorem detCommToNOF2Uniform_eval {X α : Type} (π : DetCommProtocol X X α)
    (Z : NOFDomain 2 (fun _ => X)) :
    (detCommToNOF2Uniform π).eval Z = π.eval (Z 0) (Z 1) := by
  induction π with
  | leaf a => rfl
  | alice f l r ihl ihr =>
      dsimp only [detCommToNOF2Uniform, NOFProtocol.eval, DetCommProtocol.eval]
      by_cases hc : f (Z 0) = true <;> simp [hc, ihl, ihr]
  | bob g l r ihl ihr =>
      dsimp only [detCommToNOF2Uniform, NOFProtocol.eval, DetCommProtocol.eval]
      by_cases hc : g (Z 1) = true <;> simp [hc, ihl, ihr]

private theorem detCommToNOF2Uniform_cost {X α : Type} (π : DetCommProtocol X X α) :
    (detCommToNOF2Uniform π).cost = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detCommToNOF2Uniform, NOFProtocol.cost, DetCommProtocol.ccCost, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [detCommToNOF2Uniform, NOFProtocol.cost, DetCommProtocol.ccCost, ihl, ihr]

/-- Convert a two-party bounded-error public-coin protocol `HasBPPCost` into a `2`-party
`RandNOFProtocol` with the same cost and error at most `1 / 3`. -/
noncomputable def twoPartyBPP_to_randNOF {X : Type} {f : X → X → Bool} {c : Nat}
    (π : PubRandProtocol X X Bool) (hcost : π.cost ≤ c)
    (herr : ∀ x y, 3 * countFin (fun r => (π.prot r).eval x y != f x y) ≤ π.R) :
    { R : RandNOFProtocol 2 (fun _ => X) Bool //
      R.cost ≤ c ∧ ∀ Z : NOFDomain 2 (fun _ => X),
        R.errProb (fun W => f (W 0) (W 1)) Z ≤ 1 / 3 } := by
  let R : RandNOFProtocol 2 (fun _ => X) Bool :=
    { numSeeds := π.R
      numSeeds_pos := π.hR
      weight _ := (π.R : ℝ)⁻¹
      weight_nonneg _ := by positivity
      weight_sum := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt π.hR))
      proto r := detCommToNOF2Uniform (π.prot r)
      cost := π.cost
      cost_le r := by rw [detCommToNOF2Uniform_cost]; exact π.cost_le r }
  refine ⟨R, hcost, fun Z => ?_⟩
  dsimp only [RandNOFProtocol.errProb, R]
  have hsum : (∑ r : Fin π.R,
      if (detCommToNOF2Uniform (π.prot r)).eval Z = f (Z 0) (Z 1) then (0 : ℝ) else (π.R : ℝ)⁻¹) =
      ((countFin (fun r => (π.prot r).eval (Z 0) (Z 1) != f (Z 0) (Z 1)) : Nat) : ℝ) * (π.R : ℝ)⁻¹ := by
    have hpt (r : Fin π.R) :
        (if (detCommToNOF2Uniform (π.prot r)).eval Z = f (Z 0) (Z 1) then (0 : ℝ) else (π.R : ℝ)⁻¹) =
        if ((π.prot r).eval (Z 0) (Z 1) != f (Z 0) (Z 1)) = true then (π.R : ℝ)⁻¹ else 0 := by
      rw [detCommToNOF2Uniform_eval]
      cases (π.prot r).eval (Z 0) (Z 1) <;> cases f (Z 0) (Z 1) <;> simp
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hR_pos : (0 : ℝ) < (π.R : ℝ) := by exact_mod_cast π.hR
  rw [hsum, ← div_eq_mul_inv, div_le_iff₀ hR_pos]
  have herrZ : (3 : ℝ) * ((countFin (fun r => (π.prot r).eval (Z 0) (Z 1) != f (Z 0) (Z 1)) : Nat) : ℝ) ≤
      (π.R : ℝ) := by exact_mod_cast herr (Z 0) (Z 1)
  linarith

/-- **Lindsey's Lemma / `GIP_{n,2}` Randomized NOF Linear Lower Bound (`gip2_rand_nof_linear_lb`):**
Every `2`-party public-coin randomized NOF protocol computing `gip 2 n` with error `≤ 1 / 3`
satisfies `n ≤ 2 * R.cost + 4`. -/
theorem gip2_rand_nof_linear_lb {n : Nat}
    (R : RandNOFProtocol 2 (fun _ => Fin n → Bool) Bool)
    (herr : ∀ X : NOFDomain 2 (fun _ => Fin n → Bool), R.errProb (gip 2 n) X ≤ 1 / 3) :
    n ≤ 2 * R.cost + 4 := by
  let unif (X : NOFDomain 2 (fun _ => Fin n → Bool)) : ℝ := ((2 ^ (2 * n) : Nat) : ℝ)⁻¹
  have hcard : Fintype.card (NOFDomain 2 (fun _ => Fin n → Bool)) = 2 ^ (2 * n) := by
    simp [NOFDomain, Fintype.card_pi, Finset.prod_const, ← pow_mul, Nat.mul_comm]
  have hunif_dist : IsProbDistOn (fun _ => True) unif := by
    refine ⟨fun _ => by positivity, ?_, fun _ h => absurd trivial h⟩
    simp only [unif, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hdisc : HasLDiscrepancyBound (fun X => some (gip 2 n X)) unif (min R.cost 2)
      ((Real.sqrt ((2 ^ n : Nat) : ℝ))⁻¹) := by
    intro C _
    have hb := gip_bns_discrepancy_bound 1 n C
    simp only [pow_one, show (1 + 1 : Nat) = 2 by decide] at hb
    have hcorr_eq : cylCorrReal (fun X => some (gip 2 n X)) unif C =
        ((cylCorr (gip 2 n) C : Int) : ℝ) * ((2 ^ (2 * n) : Nat) : ℝ)⁻¹ := by
      dsimp only [cylCorrReal, cylCorr, unif]
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ => ?_
      split_ifs
      · rw [ps17SgnOpt, int_sgn_cast_eq_ps17Sgn]; ring
      · simp
    rw [hcorr_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 ^ (2 * n) : Nat) : ℝ)⁻¹),
      show |(cylCorr (gip 2 n) C : ℝ)| = ((cylCorr (gip 2 n) C).natAbs : ℝ) by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
    have hsq_le : (((cylCorr (gip 2 n) C).natAbs : ℝ) * ((2 ^ (2 * n) : Nat) : ℝ)⁻¹) ^ 2 ≤
        ((Real.sqrt ((2 ^ n : Nat) : ℝ))⁻¹) ^ 2 := by
      have hbr : ((cylCorr (gip 2 n) C).natAbs : ℝ) ^ 2 * ((2 ^ n : Nat) : ℝ) ≤
          ((2 ^ (2 * n) : Nat) : ℝ) ^ 2 := by
        simp only [show 2 - 1 = 1 by decide, one_pow, mul_one] at hb
        exact_mod_cast hb
      rw [inv_pow, Real.sq_sqrt (by positivity), mul_pow, inv_pow,
        ← one_div ((2 ^ n : Nat) : ℝ), le_div_iff₀ (by positivity)]
      calc (((cylCorr (gip 2 n) C).natAbs : ℝ) ^ 2 * (((2 ^ (2 * n) : Nat) : ℝ) ^ 2)⁻¹) *
            ((2 ^ n : Nat) : ℝ)
          = (((cylCorr (gip 2 n) C).natAbs : ℝ) ^ 2 * ((2 ^ n : Nat) : ℝ)) *
              (((2 ^ (2 * n) : Nat) : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ ((2 ^ (2 * n) : Nat) : ℝ) ^ 2 * (((2 ^ (2 * n) : Nat) : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hbr (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have ha : 0 ≤ ((cylCorr (gip 2 n) C).natAbs : ℝ) * ((2 ^ (2 * n) : Nat) : ℝ)⁻¹ := by positivity
    have hbp : 0 ≤ (Real.sqrt ((2 ^ n : Nat) : ℝ))⁻¹ := by positivity
    nlinarith
  have hμ : IsProbDistOn (fun X => (some (gip 2 n X)).isSome = true) unif :=
    ⟨hunif_dist.1, hunif_dist.2.1, fun _ hbad => absurd rfl hbad⟩
  have hlb := nof_rand_l_discrepancy_lb (fun X => some (gip 2 n X)) unif hμ R
    (by positivity) hdisc fun X _ _ => by rw [randErrProbPartial_some]; exact herr X
  have hsq : ((2 ^ n : Nat) : ℝ) ≤ (2 ^ (2 * R.cost + 4) : Nat) := by
    have h13 : (1 : ℝ) ≤ 3 * (2 : ℝ) ^ R.cost * (Real.sqrt ((2 ^ n : Nat) : ℝ))⁻¹ := by linarith
    have hrt : Real.sqrt ((2 ^ n : Nat) : ℝ) ≤ 3 * (2 : ℝ) ^ R.cost := by
      have hmul := mul_le_mul_of_nonneg_right h13 (Real.sqrt_nonneg ((2 ^ n : Nat) : ℝ))
      rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))), mul_one] at hmul
      linarith
    have h2n : ((2 ^ n : Nat) : ℝ) ≤ 9 * (2 : ℝ) ^ (2 * R.cost) := by
      have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
      rw [Real.sq_sqrt (by positivity)] at hs
      calc ((2 ^ n : Nat) : ℝ) ≤ (3 * (2 : ℝ) ^ R.cost) ^ 2 := hs
        _ = 9 * ((2 : ℝ) ^ R.cost) ^ 2 := by ring
        _ = 9 * (2 : ℝ) ^ (2 * R.cost) := by rw [← pow_mul, Nat.mul_comm R.cost 2]
    have h16 : (9 : ℝ) ≤ 16 := by norm_num
    calc ((2 ^ n : Nat) : ℝ) ≤ 16 * (2 : ℝ) ^ (2 * R.cost) := by
          have hp2 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * R.cost) := by positivity
          nlinarith [h2n, hp2]
      _ = (2 ^ (2 * R.cost + 4) : Nat) := by
          rw [Nat.pow_add, show (2 ^ 4 : Nat) = 16 by decide]; push_cast; ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by exact_mod_cast hsq)

/-- **`DISJ_{n,2}` Quartic Randomized Lower Bound (`disj2_rand_nof_quartic_lb`):**
For `n ≥ 2`, every `2`-party public-coin randomized NOF protocol computing `disjPS17 2 n` with
error `≤ 1 / 3` satisfies `n ≤ 2 ^ 38 * R.cost ^ 4`. -/
theorem disj2_rand_nof_quartic_lb {n : Nat} (hn : 2 ≤ n)
    (R : RandNOFProtocol 2 (fun _ => Fin n → Bool) Bool)
    (herr : ∀ X : NOFDomain 2 (fun _ => Fin n → Bool), R.errProb (disjPS17 2 n) X ≤ 1 / 3) :
    n ≤ 2 ^ 38 * R.cost ^ 4 := by
  have hpoly := (ps17_udisj_rand_nof_lb_poly hn (by decide : 1 ≤ 2) R fun X b hX => by
    dsimp only [udisjPS17] at hX
    split_ifs at hX with hc
    · dsimp only [randErrProbPartial, udisjPS17]
      rw [ite_t hc]
      exact herr X).2
  have hbin : binomLe 2 (min R.cost 2) ≤ 4 := by
    calc binomLe 2 (min R.cost 2) ≤ 2 ^ 2 := binomLe_le_two_pow 2 (min R.cost 2)
      _ = 4 := by decide
  have hbin_r : (binomLe 2 (min R.cost 2) : ℝ) ^ 2 ≤ 16 := by
    have : (binomLe 2 (min R.cost 2) : ℝ) ≤ 4 := by exact_mod_cast hbin
    nlinarith [Nat.cast_nonneg (α := ℝ) (binomLe 2 (min R.cost 2))]
  have hn_r : (n : ℝ) ≤ ((2 ^ 38 * R.cost ^ 4 : Nat) : ℝ) := by
    calc (n : ℝ) ≤ (2 : ℝ) ^ 34 * (R.cost : ℝ) ^ 4 * (binomLe 2 (min R.cost 2) : ℝ) ^ 2 := hpoly
      _ ≤ (2 : ℝ) ^ 34 * (R.cost : ℝ) ^ 4 * 16 :=
          mul_le_mul_of_nonneg_left hbin_r (by positivity)
      _ = ((2 ^ 38 * R.cost ^ 4 : Nat) : ℝ) := by push_cast; ring
  exact_mod_cast hn_r

private theorem sq_le_two_pow_of_four_le : ∀ k : Nat, 4 ≤ k → k * k ≤ 2 ^ k
  | 0, hk => absurd hk (by omega)
  | 1, hk => absurd hk (by omega)
  | 2, hk => absurd hk (by omega)
  | 3, hk => absurd hk (by omega)
  | 4, _ => by decide
  | k + 5, _ => by
      have ih := sq_le_two_pow_of_four_le (k + 4) (by omega)
      have hk2 : (k + 5) * (k + 5) ≤ 2 * ((k + 4) * (k + 4)) := by nlinarith
      calc (k + 5) * (k + 5) ≤ 2 * ((k + 4) * (k + 4)) := hk2
        _ ≤ 2 * 2 ^ (k + 4) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 5) := by symm; exact Nat.pow_succ'

/-- Elementary separation: no `f : Nat → Nat` satisfying a polynomial lower bound
`n ≤ D * (f n + K) ^ E` (`1 ≤ D, 1 ≤ E`) can be `PolylogCost (fun n => n)`. -/
theorem not_polylog_of_poly_lb {D E K : Nat} (_hD : 1 ≤ D) (f : Nat → Nat)
    (hlb : ∀ n, 2 ≤ n → n ≤ D * (f n + K) ^ E) :
    ¬ PolylogCost (fun n => n) f := by
  rintro ⟨C, k, hk⟩
  let P : Nat := k * E
  let M : Nat := D * (C + K) ^ E + 1
  let z : Nat := M + P + 10
  let u : Nat := (P + 1) * z
  have hu2 : 2 ≤ 2 ^ u := by
    have hu1 : 1 ≤ u := Nat.mul_pos (Nat.succ_pos P) (by omega)
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide : 0 < 2) hu1
  have hlog_ub : Nat.log 2 (2 ^ u + 2) + 1 ≤ u + 2 := by
    have hlt : 2 ^ u + 2 < 2 ^ (u + 2) := by
      have h1 : 2 ^ u + 2 ≤ 2 ^ u + 2 ^ u := Nat.add_le_add_left hu2 _
      have h2 : 2 ^ u + 2 ^ u = 2 ^ (u + 1) := by rw [Nat.pow_succ']; ring
      have h3 : 2 ^ (u + 1) < 2 ^ (u + 2) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      omega
    by_contra hgt
    have hge : u + 2 ≤ Nat.log 2 (2 ^ u + 2) := by omega
    have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge)
      (Nat.pow_log_le_self 2 (by omega : 2 ^ u + 2 ≠ 0))
    omega
  have hcost : f (2 ^ u) + K ≤ (C + K) * (u + 2) ^ k := by
    have h1 := hk (2 ^ u)
    have hp : (Nat.log 2 (2 ^ u + 2) + 1) ^ k ≤ (u + 2) ^ k :=
      Nat.pow_le_pow_left hlog_ub k
    have hK : K ≤ K * (u + 2) ^ k :=
      Nat.le_mul_of_pos_right K (Nat.pow_pos (by omega : 0 < u + 2))
    calc f (2 ^ u) + K ≤ C * (Nat.log 2 (2 ^ u + 2) + 1) ^ k + K := Nat.add_le_add_right h1 K
      _ ≤ C * (u + 2) ^ k + K * (u + 2) ^ k := Nat.add_le_add (Nat.mul_le_mul_left C hp) hK
      _ = (C + K) * (u + 2) ^ k := by ring
  have hlb_u : 2 ^ u ≤ D * (C + K) ^ E * (u + 2) ^ P := by
    calc 2 ^ u ≤ D * (f (2 ^ u) + K) ^ E := hlb (2 ^ u) hu2
      _ ≤ D * ((C + K) * (u + 2) ^ k) ^ E := Nat.mul_le_mul_left D (Nat.pow_le_pow_left hcost E)
      _ = D * (C + K) ^ E * (u + 2) ^ P := by
          rw [Nat.mul_pow, ← Nat.pow_mul]; dsimp only [P]; ring
  have hM_lt : D * (C + K) ^ E < 2 ^ z := lt_of_lt_of_le (by omega : D * (C + K) ^ E < z)
    (Nat.lt_two_pow_self).le
  have hu2_le : u + 2 ≤ 2 ^ z := by
    have hsq1 : u + 2 ≤ z * z := by dsimp only [u, z]; nlinarith
    exact hsq1.trans (sq_le_two_pow_of_four_le z (by omega))
  have hpow_le : (u + 2) ^ P ≤ (2 ^ z) ^ P := Nat.pow_le_pow_left hu2_le P
  have hcontra : 2 ^ u < 2 ^ u := by
    calc 2 ^ u ≤ D * (C + K) ^ E * (u + 2) ^ P := hlb_u
      _ < 2 ^ z * (2 ^ z) ^ P := by
          have hpos : 0 < (2 ^ z) ^ P := Nat.pow_pos (Nat.pow_pos (by decide))
          calc D * (C + K) ^ E * (u + 2) ^ P ≤ D * (C + K) ^ E * (2 ^ z) ^ P :=
                Nat.mul_le_mul_left _ hpow_le
            _ < 2 ^ z * (2 ^ z) ^ P := Nat.mul_lt_mul_of_pos_right hM_lt hpos
      _ = 2 ^ u := by rw [← Nat.pow_mul, ← Nat.pow_add, show z + z * P = (P + 1) * z by ring]
  exact lt_irrefl _ hcontra

private theorem two_party_fin_vec_eq (n : Nat) (Z : NOFDomain 2 (fun _ => Fin n → Bool)) :
    ![Z 0, Z 1] = Z := by
  funext j
  fin_cases j <;> rfl

/-- **Unconditional Two-Party Separation (`gip2CommFamily_not_in_bppcc`):**
Two-party Inner Product (`GIP_{n,2}`) does not belong to `BPP^{cc}`. -/
theorem gip2CommFamily_not_in_bppcc : ¬ InBPPcc gip2CommFamily := by
  rintro ⟨cost, hpoly, hbpp⟩
  refine not_polylog_of_poly_lb (D := 4) (E := 1) (K := 1) (by decide) cost (fun n _ => ?_) hpoly
  obtain ⟨π, hcost, herr⟩ := hbpp n
  let π' : PubRandProtocol (Fin n → Bool) (Fin n → Bool) Bool := π
  obtain ⟨R, hRc, hRerr⟩ := twoPartyBPP_to_randNOF (f := fun x y => gip 2 n ![x, y]) π' hcost herr
  have herr_gip : ∀ X : NOFDomain 2 (fun _ => Fin n → Bool), R.errProb (gip 2 n) X ≤ 1 / 3 := by
    intro X
    have heq : (fun W : NOFDomain 2 (fun _ => Fin n → Bool) => gip 2 n ![W 0, W 1]) = gip 2 n := by
      funext W; rw [two_party_fin_vec_eq]
    have h1 := hRerr X
    rw [heq] at h1
    exact h1
  have hlin := gip2_rand_nof_linear_lb R herr_gip
  have : n ≤ 2 * cost n + 4 := le_trans hlin (by omega)
  simp [pow_one]; omega

/-- **Unconditional Two-Party Separation (`disj2CommFamily_not_in_bppcc`):**
Two-party Set Disjointness (`DISJ_{n,2}`) does not belong to `BPP^{cc}`. -/
theorem disj2CommFamily_not_in_bppcc : ¬ InBPPcc disj2CommFamily := by
  rintro ⟨cost, hpoly, hbpp⟩
  refine not_polylog_of_poly_lb (D := 2 ^ 38) (E := 4) (K := 0) (by decide) cost
    (fun n hn => ?_) hpoly
  obtain ⟨π, hcost, herr⟩ := hbpp n
  let π' : PubRandProtocol (Fin n → Bool) (Fin n → Bool) Bool := π
  obtain ⟨R, hRc, hRerr⟩ := twoPartyBPP_to_randNOF (f := fun x y => disjPS17 2 n ![x, y]) π' hcost herr
  have herr_disj : ∀ X : NOFDomain 2 (fun _ => Fin n → Bool),
      R.errProb (disjPS17 2 n) X ≤ 1 / 3 := by
    intro X
    have heq : (fun W : NOFDomain 2 (fun _ => Fin n → Bool) => disjPS17 2 n ![W 0, W 1]) =
        disjPS17 2 n := by
      funext W; rw [two_party_fin_vec_eq]
    have h1 := hRerr X
    rw [heq] at h1
    exact h1
  have hq := disj2_rand_nof_quartic_lb hn R herr_disj
  have hp : R.cost ^ 4 ≤ cost n ^ 4 := Nat.pow_le_pow_left hRc 4
  simpa using le_trans hq (Nat.mul_le_mul_left (2 ^ 38) hp)

/-- **Unconditional Two-Party Separation (`mod3Xor2CommFamily_not_in_bppcc`):**
Two-party `MOD_3 ∘ XOR` (`F_{n,2}`) does not belong to `BPP^{cc}`. -/
theorem mod3Xor2CommFamily_not_in_bppcc : ¬ InBPPcc mod3Xor2CommFamily := by
  rintro ⟨cost, hpoly, hbpp⟩
  refine not_polylog_of_poly_lb (D := 16) (E := 1) (K := 2) (by decide) cost
    (fun n hn => ?_) hpoly
  obtain ⟨π, hcost, herr⟩ := hbpp n
  let π' : PubRandProtocol (Fin n → Bool) (Fin n → Bool) Bool := π
  obtain ⟨R, hRc, hRerr⟩ := twoPartyBPP_to_randNOF (f := fun x y => mod3Xor 2 n ![x, y]) π' hcost herr
  have herr_mod3 : ∀ X : NOFDomain 2 (fun _ => Fin n → Bool),
      R.errProb (mod3Xor 2 n) X ≤ 1 / 3 := by
    intro X
    have heq : (fun W : NOFDomain 2 (fun _ => Fin n → Bool) => mod3Xor 2 n ![W 0, W 1]) =
        mod3Xor 2 n := by
      funext W; rw [two_party_fin_vec_eq]
    have h1 := hRerr X
    rw [heq] at h1
    exact h1
  have hlin := ps17_mod3_k2_rand_nof_linear_lb (by omega : 1 ≤ n) R herr_mod3
  simp [pow_one]; omega

end PNP.PS17Mod3EisensteinTheorem

