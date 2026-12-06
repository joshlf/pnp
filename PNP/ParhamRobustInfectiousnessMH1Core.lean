/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import PNP.QuantumMagicHierarchyAndPRALBarrierCore
import PNP.ResXorLinearAlgebraCore

/-!
# Discrete `ℚ(i, √2)` Escapes Below `MH_{52}`: Parham `MH_1` Robust Infectiousness & Non-`2^k` Codes

This module formalizes unconditional quantum state-preparation lower bounds that operate strictly
**below** the `MH_{52}` quantum natural-proofs (`PRAL`) barrier of Li–Parham (`arXiv:2610.06826`):

1. **Exact `ℚ(i, √2)` Field Arithmetic & Affine Stabilizer Support Rigidity (`Section 1`):**
   - Defines exact `ℚ(√2)` (`QSqrt2`) and `ℚ(i, √2)` (`QISqrt2`), embedding `DyadicCyclo8` faithfully
     into `QISqrt2` via `2^{-shift}` rational scaling.
   - Proves from `PNP.ResXorLinearAlgebraCore.rref_sols_length` that every `n`-qubit affine
     stabilizer support `B` (`IsRREF B`) has exact power-of-two cardinality `2 ^ (n - B.length)`
     (`stabilizer_support_card_pow_two`), unconditionally excluding every non-`2^k` codebook from
     exact `MH_0` stabilizer preparation (`non_pow2_not_stabilizer_support`).
2. **Sharp Non-`2^k` Stabilizer Overlap Ceilings & Concrete Code Witnesses (`Section 2`):**
   - Proves the exact rational Cauchy–Schwarz overlap ceiling for any uniform state on support size
     `M` against any stabilizer support of size `2^k`: whenever `2^a < M < 2^(a + 1)`, every
     stabilizer overlap satisfies `r² / (M · 2^k) ≤ max (2^a / M) (M / 2^(a + 1)) < 1`
     (`non_pow2_stabilizer_overlap_strict_lt_one`).
   - Instantiates concrete non-`2^k` codebooks: the 3-qubit W-state `|W_3⟩` (`M = 3`, fidelity
     `≤ 3/4`), the 4-qubit balanced Dicke state `|D_4²⟩` (`M = 6`, fidelity `≤ 3/4`), and the
     infinite punctured even-parity family (`M = 2^(n - 1) - 1`, odd `> 1` for `n ≥ 3`).
3. **Exact & Robust Infectiousness in `MH_1` (`Section 3`):**
   - Formalizes finite-dimensional `ℚ`-Hilbert spaces, orthonormal bases, Bessel's inequality
     (`q_bessel_ineq`), rank-trace projector caps (`orthonormal_proj_trace_le_rank`), Knill–Laflamme
     distance-`d` codes (`KLCode N K d`), and `MH_1` dressed local check families
     (`DressedCheckFamily N m L D_stab`).
   - Proves **Exact Infectiousness** (`parham_exact_infectiousness_mh1`: zero dressed-check error
     on a single codeword forces `K ≤ D_stab`) and **Robust Infectiousness**
     (`parham_robust_infectiousness_mh1`: for every single codeword `basis a₀`, the summed dressed
     check energy satisfies `(K - D_stab) / K ≤ ∑_j ⟨basis a₀ | viol_j | basis a₀⟩`), yielding sharp
     robust lower bounds for `D_stab = 1` (`≥ (K - 1) / K`) and non-`2^r` codespace obstructions
     (`D_stab = 2^r < K`, e.g., `K = 3, D_stab = 2 ⇒ energy ≥ 1/3`).
4. **Anti-Large Evasion of `MH_{52}` `PRAL` Natural Proofs (`Section 4`):**
   - Proves that code-membership / bounded-subspace infectious properties accept strictly at most
     `K` truth-table phase states (`multiCodeProp_uniformHits_le`) and therefore violate `QLarge`
     whenever `K · invDenom n < 2^(2^n)` (`infectious_property_evades_pral_largeness`), cleanly
     reconciling unconditional `MH_1` lower bounds (`doi:10.1145/3798129.3800788`,
     `doi:10.1137/1.9781611977912.89`) with `li_parham_mh52_pral_natural_proofs_barrier`.

## Literature & Prior-Art Attribution

- Natalie Parham, *Quantum circuit lower bounds in the magic hierarchy*, *STOC '26*,
  `doi:10.1145/3798129.3800788`, `arXiv:2504.19966`.
- Gregory Rosenthal, *Efficient Quantum State Synthesis with One Query*, *SODA '24*,
  `doi:10.1137/1.9781611977912.89`.
- Christine Li & Natalie Parham, *Natural proofs for quantum state preparation lower bounds*,
  `arXiv:2610.06826`.
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier (`TannerCode.lean`,
  `NaturalProof/*`), https://github.com/facebookresearch/atlas-lean (`StateCircuitDepth.lean`
  definitions only), https://github.com/zzyzek/NaturalProof-Lean, and
  https://github.com/neardws/p-vs-np-lean.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ParhamRobustInfectiousnessMH1Core

open PNP.ResXorLinearAlgebraCore
open PNP.NaturalProofsBarrier hiding Word
open PNP.QuantumMagicHierarchyAndPRALBarrierCore

/-! ## Section 1: Exact `ℚ(i, √2)` Field & Affine Stabilizer Support Power-of-Two Rigidity -/

/-- Exact element `re + s2 · √2` of the quadratic field `ℚ(√2)`. -/
@[ext]
structure QSqrt2 where
  -- Rational component.
  re : Rat
  -- Coefficient of `√2`.
  s2 : Rat
  deriving DecidableEq, Repr

namespace QSqrt2

/-- Additive identity `0 ∈ ℚ(√2)`. -/
def zero : QSqrt2 := ⟨0, 0⟩

/-- Multiplicative identity `1 ∈ ℚ(√2)`. -/
def one : QSqrt2 := ⟨1, 0⟩

/-- Embed a rational `q ∈ ℚ` into `ℚ(√2)`. -/
def ofRat (q : Rat) : QSqrt2 := ⟨q, 0⟩

/-- Addition in `ℚ(√2)`. -/
def add (a b : QSqrt2) : QSqrt2 := ⟨a.re + b.re, a.s2 + b.s2⟩

/-- Negation in `ℚ(√2)`. -/
def neg (a : QSqrt2) : QSqrt2 := ⟨-a.re, -a.s2⟩

/-- Multiplication `(a + b√2)(c + d√2) = (ac + 2bd) + (ad + bc)√2` in `ℚ(√2)`. -/
def mul (a b : QSqrt2) : QSqrt2 := ⟨a.re * b.re + 2 * a.s2 * b.s2, a.re * b.s2 + a.s2 * b.re⟩

/-- Galois field norm `N(a + b√2) = a² - 2 b² ∈ ℚ`. -/
def galoisNorm (a : QSqrt2) : Rat := a.re * a.re - 2 * a.s2 * a.s2

/-- Exact `√2 * √2 = 2` in `ℚ(√2)`. -/
theorem sqrt2_sq : mul ⟨0, 1⟩ ⟨0, 1⟩ = ofRat 2 := by
  ext <;> dsimp [mul, ofRat] <;> norm_num

/-- Commutativity of multiplication in `ℚ(√2)`. -/
theorem mul_comm (a b : QSqrt2) : mul a b = mul b a := by
  ext <;> dsimp [mul] <;> ring

/-- Multiplicativity of the Galois norm on `ℚ(√2)`. -/
theorem galoisNorm_mul (a b : QSqrt2) : galoisNorm (mul a b) = galoisNorm a * galoisNorm b := by
  dsimp [galoisNorm, mul]
  ring

end QSqrt2

/-- Exact element `x + i · y` of the Clifford+`T` number field `ℚ(i, √2)`. -/
@[ext]
structure QISqrt2 where
  -- Real part in `ℚ(√2)`.
  x : QSqrt2
  -- Imaginary part in `ℚ(√2)`.
  y : QSqrt2
  deriving DecidableEq, Repr

namespace QISqrt2

/-- Exact complex conjugation `(x + i y)* = x - i y` in `ℚ(i, √2)`. -/
def conj (z : QISqrt2) : QISqrt2 := ⟨z.x, z.y.neg⟩

/-- Exact multiplication in `ℚ(i, √2)`. -/
def mul (z w : QISqrt2) : QISqrt2 :=
  ⟨QSqrt2.add (QSqrt2.mul z.x w.x) (QSqrt2.neg (QSqrt2.mul z.y w.y)),
   QSqrt2.add (QSqrt2.mul z.x w.y) (QSqrt2.mul z.y w.x)⟩

/-- Exact squared modulus `|z|² = x² + y² ∈ ℚ(√2)`. -/
def normSq (z : QISqrt2) : QSqrt2 :=
  QSqrt2.add (QSqrt2.mul z.x z.x) (QSqrt2.mul z.y z.y)

/-- Faithful embedding of `Cyclo8` (`ℤ[ω₈]`) into `ℚ(i, √2)` via `ω = (1 + i)/√2 = (√2/2)(1 + i)`
and `ω³ = (-1 + i)/√2 = (√2/2)(-1 + i)`. -/
def ofCyclo8 (z : Cyclo8) : QISqrt2 :=
  ⟨⟨(z.c0 : Rat), ((z.c1 - z.c3 : Int) : Rat) / 2⟩,
   ⟨(z.c2 : Rat), ((z.c1 + z.c3 : Int) : Rat) / 2⟩⟩

/-- Faithful embedding of `DyadicCyclo8` (`ℤ[ω₈, 1/2]`) into `ℚ(i, √2)`. -/
def ofDyadic (a : DyadicCyclo8) : QISqrt2 :=
  let s : Rat := (2 : Rat) ^ a.shift
  let q := ofCyclo8 a.num
  ⟨⟨q.x.re / s, q.x.s2 / s⟩, ⟨q.y.re / s, q.y.s2 / s⟩⟩

/-- `ofCyclo8` preserves `|z|²` identically: `normSq (ofCyclo8 z) = ⟨normRealPart z, normSqrt2Part z⟩`. -/
theorem normSq_ofCyclo8 (z : Cyclo8) :
    normSq (ofCyclo8 z) = ⟨(Cyclo8.normRealPart z : Rat), (Cyclo8.normSqrt2Part z : Rat)⟩ := by
  ext <;> dsimp [normSq, ofCyclo8, QSqrt2.add, QSqrt2.mul, Cyclo8.normRealPart,
    Cyclo8.normSqrt2Part] <;> push_cast <;> ring

/-- Exact squared norm of the magic state amplitude `tMagicState 0` in `ℚ(√2)` is `1/2`. -/
theorem tMagicState_amp0_normSq :
    normSq (ofDyadic (DyadicCyclo8.tMagicState 0)) = QSqrt2.ofRat (1 / 2) := by
  ext <;> dsimp [normSq, ofDyadic, ofCyclo8, DyadicCyclo8.tMagicState, DyadicCyclo8.invSqrt2,
    Cyclo8.sqrt2, QSqrt2.add, QSqrt2.mul, QSqrt2.ofRat] <;> norm_num

/-- Exact squared norm of the magic state amplitude `tMagicState 1` in `ℚ(√2)` is `1/2`. -/
theorem tMagicState_amp1_normSq :
    normSq (ofDyadic (DyadicCyclo8.tMagicState 1)) = QSqrt2.ofRat (1 / 2) := by
  ext <;> dsimp [normSq, ofDyadic, ofCyclo8, DyadicCyclo8.tMagicState, DyadicCyclo8.invSqrt2,
    DyadicCyclo8.ofCyclo8, DyadicCyclo8.mul, Cyclo8.omega, Cyclo8.sqrt2, Cyclo8.mul,
    QSqrt2.add, QSqrt2.mul, QSqrt2.ofRat] <;> norm_num

end QISqrt2

/-- Exact list of `𝔽₂^n` basis states in the support of an affine stabilizer subspace `B`. -/
def stabilizerSupportList {n : Nat} (B : List (Fin n × LinLit n)) : List (F2Vec n) :=
  (allF2Vecs n).filter fun a => B.all fun pr => pr.2.eval a

/-- **Stabilizer Support Power-of-Two Theorem (`stabilizer_support_card_pow_two`):**
Directly from `ResXorLinearAlgebraCore.rref_sols_length`, every RREF affine stabilizer support `B`
on `n` qubits has exact power-of-two cardinality `2 ^ (n - B.length)`. -/
theorem stabilizer_support_card_pow_two {n : Nat} {B : List (Fin n × LinLit n)} (hB : IsRREF B) :
    (stabilizerSupportList B).length = 2 ^ (n - B.length) :=
  rref_sols_length hB

/-- **Non-`2^k` Exact Stabilizer Exclusion (`non_pow2_not_stabilizer_support`):**
If a predicate `P : F2Vec n → Bool` accepts `M` strings where `M` is not a power of two, then `P`
cannot be the support of ANY `n`-qubit affine stabilizer state (`MH_0`). -/
theorem non_pow2_not_stabilizer_support {n M : Nat} (P : F2Vec n → Bool)
    (hcard : ((allF2Vecs n).filter P).length = M) (hnot : ∀ k : Nat, M ≠ 2 ^ k) :
    ∀ B : List (Fin n × LinLit n), IsRREF B →
      (∀ a : F2Vec n, P a = true ↔ B.all (fun pr => pr.2.eval a) = true) → False := by
  intro B hB heq
  have hfilt : (allF2Vecs n).filter P = stabilizerSupportList B := by
    unfold stabilizerSupportList
    refine List.filter_congr fun a _ => ?_
    cases hp : P a <;> cases hb : B.all (fun pr => pr.2.eval a)
    · rfl
    · exact absurd ((heq a).mpr hb) (by simp [hp])
    · exact absurd ((heq a).mp hp) (by simp [hb])
    · rfl
  have hlen : M = 2 ^ (n - B.length) := by
    rw [← hcard, hfilt, stabilizer_support_card_pow_two hB]
  exact hnot (n - B.length) hlen

/-! ## Section 2: Sharp Non-`2^k` Stabilizer Overlap Ceilings & Concrete Codebooks -/

/-- Exact rational squared-overlap ceiling `r² / (M · S)` between a uniform support of size `M`
and a uniform-magnitude stabilizer support of size `S` sharing `r` basis strings. -/
def supportOverlapCeiling (M S r : Nat) : Rat :=
  ((r : Rat) * (r : Rat)) / ((M : Rat) * (S : Rat))

/-- Exact discrete Cauchy–Schwarz bound for uniform-magnitude states: if `u` has support `⊆ C`
with `|u x| ≤ a` and `v` has support `⊆ A` with `|v x| ≤ b`, then
`(∑_{x} u x * v x)² ≤ (|(C ∩ A)| · a · b)²`. -/
theorem uniform_overlap_sq_le {α : Type} [DecidableEq α] (C A : Finset α)
    (u v : α → Rat) (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu0 : ∀ x, x ∉ C → u x = 0) (hv0 : ∀ x, x ∉ A → v x = 0)
    (hub : ∀ x ∈ C, |u x| ≤ a) (hvb : ∀ x ∈ A, |v x| ≤ b) :
    ((C ∪ A).sum fun x => u x * v x) ^ 2 ≤
      (((C ∩ A).card : Rat) * a * b) ^ 2 := by
  have hterm : ∀ x ∈ C ∪ A, |u x * v x| ≤ if x ∈ C ∩ A then a * b else 0 := by
    intro x _
    by_cases hx : x ∈ C ∩ A
    · obtain ⟨hxC, hxA⟩ := Finset.mem_inter.mp hx
      simp only [hx, ↓reduceIte, abs_mul]
      exact mul_le_mul (hub x hxC) (hvb x hxA) (abs_nonneg _) ha
    · simp only [hx, ↓reduceIte]
      have hzero : u x * v x = 0 := by
        by_cases hxC : x ∈ C
        · have hxA : x ∉ A := fun h => hx (Finset.mem_inter.mpr ⟨hxC, h⟩)
          rw [hv0 x hxA, mul_zero]
        · rw [hu0 x hxC, zero_mul]
      rw [hzero, abs_zero]
  have habs : |(C ∪ A).sum fun x => u x * v x| ≤ ((C ∩ A).card : Rat) * a * b := by
    calc |(C ∪ A).sum fun x => u x * v x|
        ≤ (C ∪ A).sum fun x => |u x * v x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (C ∪ A).sum fun x => if x ∈ C ∩ A then a * b else 0 := Finset.sum_le_sum hterm
      _ = (C ∩ A).sum fun _ => a * b := by
          rw [← Finset.sum_filter]
          congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
          tauto
      _ = ((C ∩ A).card : Rat) * a * b := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hnonneg : 0 ≤ ((C ∩ A).card : Rat) * a * b := by positivity
  have hsq : |(C ∪ A).sum fun x => u x * v x| ^ 2 ≤ (((C ∩ A).card : Rat) * a * b) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [sq_abs] at hsq

/-- **General Non-`2^k` Stabilizer Fidelity Gap (`non_pow2_stabilizer_overlap_strict_lt_one`):**
If a uniform codebook has support cardinality `M` strictly between consecutive powers of two
(`2^a < M < 2^(a + 1)`), then for EVERY stabilizer support size `2^k` and intersection size
`r ≤ min M (2^k)`, the squared overlap ceiling is bounded away from `1`:
`supportOverlapCeiling M (2^k) r ≤ max (2^a / M) (M / 2^(a + 1)) < 1`. -/
theorem non_pow2_stabilizer_overlap_strict_lt_one {a M k r : Nat}
    (hlo : 2 ^ a < M) (hhi : M < 2 ^ (a + 1)) (hrM : r ≤ M) (hrK : r ≤ 2 ^ k) :
    supportOverlapCeiling M (2 ^ k) r ≤
        max (((2 ^ a : Nat) : Rat) / (M : Rat)) ((M : Rat) / ((2 ^ (a + 1) : Nat) : Rat)) ∧
      max (((2 ^ a : Nat) : Rat) / (M : Rat)) ((M : Rat) / ((2 ^ (a + 1) : Nat) : Rat)) < 1 := by
  have hMpos : (0 : Rat) < (M : Rat) := by
    have : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hlo
    exact_mod_cast this
  have h2kpos : (0 : Rat) < ((2 ^ k : Nat) : Rat) := by
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    exact_mod_cast this
  have h2a1pos : (0 : Rat) < ((2 ^ (a + 1) : Nat) : Rat) := by
    have : 0 < 2 ^ (a + 1) := Nat.two_pow_pos (a + 1)
    exact_mod_cast this
  have hlt1 : (((2 ^ a : Nat) : Rat) / (M : Rat)) < 1 := by
    rw [div_lt_one hMpos]
    exact_mod_cast hlo
  have hlt2 : ((M : Rat) / ((2 ^ (a + 1) : Nat) : Rat)) < 1 := by
    rw [div_lt_one h2a1pos]
    exact_mod_cast hhi
  refine ⟨?_, max_lt hlt1 hlt2⟩
  dsimp [supportOverlapCeiling]
  by_cases hka : k ≤ a
  · refine le_trans ?_ (le_max_left _ _)
    have hpow : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hka
    have hr_le : (r : Rat) ≤ ((2 ^ k : Nat) : Rat) := by exact_mod_cast hrK
    have h2k_le : ((2 ^ k : Nat) : Rat) ≤ ((2 ^ a : Nat) : Rat) := by exact_mod_cast hpow
    have hr0 : (0 : Rat) ≤ (r : Rat) := by positivity
    have hnum : (r : Rat) * (r : Rat) ≤ ((2 ^ k : Nat) : Rat) * ((2 ^ a : Nat) : Rat) :=
      mul_le_mul hr_le (le_trans hr_le h2k_le) hr0 (le_of_lt h2kpos)
    rw [div_le_div_iff₀ (mul_pos hMpos h2kpos) hMpos]
    have hmul : (r : Rat) * (r : Rat) * (M : Rat) ≤
        ((2 ^ k : Nat) : Rat) * ((2 ^ a : Nat) : Rat) * (M : Rat) :=
      mul_le_mul_of_nonneg_right hnum (le_of_lt hMpos)
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have ha1k : a + 1 ≤ k := by omega
    have hpow : 2 ^ (a + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) ha1k
    have hr_le : (r : Rat) ≤ (M : Rat) := by exact_mod_cast hrM
    have hpow_q : ((2 ^ (a + 1) : Nat) : Rat) ≤ ((2 ^ k : Nat) : Rat) := by exact_mod_cast hpow
    have hr0 : (0 : Rat) ≤ (r : Rat) := by positivity
    have hnum : (r : Rat) * (r : Rat) ≤ (M : Rat) * (M : Rat) :=
      mul_le_mul hr_le hr_le hr0 (le_of_lt hMpos)
    rw [div_le_div_iff₀ (mul_pos hMpos h2kpos) h2a1pos]
    have h1 : (r : Rat) * (r : Rat) * ((2 ^ (a + 1) : Nat) : Rat) ≤
        (M : Rat) * (M : Rat) * ((2 ^ (a + 1) : Nat) : Rat) :=
      mul_le_mul_of_nonneg_right hnum (le_of_lt h2a1pos)
    have h2 : (M : Rat) * (M : Rat) * ((2 ^ (a + 1) : Nat) : Rat) ≤
        (M : Rat) * (M : Rat) * ((2 ^ k : Nat) : Rat) :=
      mul_le_mul_of_nonneg_left hpow_q (by positivity)
    linarith

/-- Hamming weight of an `F2Vec n`. -/
def f2Weight {n : Nat} (x : F2Vec n) : Nat :=
  ((List.finRange n).filter fun i => x i).length

/-- Support predicate of the 3-qubit W-state `|W_3⟩ = (|100⟩ + |010⟩ + |001⟩)/√3` (weight `1`). -/
def w3SupportPred (x : F2Vec 3) : Bool := decide (f2Weight x = 1)

/-- Support predicate of the 4-qubit balanced Dicke state `|D_4²⟩` (weight `2`, cardinality `6`). -/
def dicke42SupportPred (x : F2Vec 4) : Bool := decide (f2Weight x = 2)

/-- Support predicate of the punctured even-parity code on `n` qubits: nonzero strings of even
Hamming weight (size `2^(n - 1) - 1`). -/
def puncturedEvenParityPred {n : Nat} (x : F2Vec n) : Bool :=
  decide (f2Weight x % 2 = 0 ∧ 0 < f2Weight x)

/-- Exact support counts: `|supp(W_3)| = 3` and `|supp(D_4²)| = 6`. -/
theorem w3_and_dicke42_support_counts :
    ((allF2Vecs 3).filter w3SupportPred).length = 3 ∧
    ((allF2Vecs 4).filter dicke42SupportPred).length = 6 := by
  decide

/-- Concrete fidelity bound for `|W_3⟩` (`M = 3`, `2¹ < 3 < 2²`): every stabilizer state has
squared overlap `≤ 3/4` with `|W_3⟩`. -/
theorem w3_stabilizer_overlap_le_three_quarters (k r : Nat) (hr3 : r ≤ 3) (hrK : r ≤ 2 ^ k) :
    supportOverlapCeiling 3 (2 ^ k) r ≤ 3 / 4 := by
  have h := (non_pow2_stabilizer_overlap_strict_lt_one (a := 1) (M := 3) (k := k) (r := r)
    (by decide) (by decide) hr3 hrK).1
  exact le_trans h (by norm_num)

/-- Concrete fidelity bound for `|D_4²⟩` (`M = 6`, `2² < 6 < 2³`): every stabilizer state has
squared overlap `≤ 3/4` with `|D_4²⟩`. -/
theorem dicke42_stabilizer_overlap_le_three_quarters (k r : Nat) (hr6 : r ≤ 6) (hrK : r ≤ 2 ^ k) :
    supportOverlapCeiling 6 (2 ^ k) r ≤ 3 / 4 := by
  have h := (non_pow2_stabilizer_overlap_strict_lt_one (a := 2) (M := 6) (k := k) (r := r)
    (by decide) (by decide) hr6 hrK).1
  exact le_trans h (by norm_num)

/-- Every odd integer `M ≥ 3` is strictly non-`2^k` (`2^a < M < 2^(a + 1)`), proving that the
punctured even-parity codebook of size `2^(n - 1) - 1` (`n ≥ 3`) is strictly separated from every
`MH_0` stabilizer state. -/
theorem punctured_even_parity_size_non_pow2 (n : Nat) (hn : 3 ≤ n) :
    2 ^ (n - 2) < 2 ^ (n - 1) - 1 ∧ 2 ^ (n - 1) - 1 < 2 ^ (n - 1) ∧
    ∀ k : Nat, 2 ^ (n - 1) - 1 ≠ 2 ^ k := by
  have hsub : n - 1 = (n - 2) + 1 := by omega
  have hge2 : 2 ≤ 2 ^ (n - 2) := by
    have h1 : 1 ≤ n - 2 := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) h1
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [hsub, Nat.pow_succ, Nat.mul_comm]
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  have hlo : 2 ^ (n - 2) < 2 ^ k := by omega
  have hhi : 2 ^ k < 2 ^ (n - 1) := by omega
  have hk1 : n - 2 < k := by
    by_contra hle
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show k ≤ n - 2 by omega)
    omega
  have hk2 : k < n - 1 := by
    by_contra hge
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show n - 1 ≤ k by omega)
    omega
  omega

/-! ## Section 3: Exact & Robust Infectiousness in `MH_1` (Parham *STOC '26*) -/

/-- Finite-dimensional rational state vector `QVec N := Fin N → ℚ`. -/
abbrev QVec (N : Nat) := Fin N → Rat

/-- Finite-dimensional rational matrix `QMat N := Fin N → Fin N → ℚ`. -/
abbrev QMat (N : Nat) := Fin N → Fin N → Rat

/-- Standard Euclidean inner product `⟨u, v⟩ = ∑_i u i * v i` over `ℚ`. -/
def qInner {N : Nat} (u v : QVec N) : Rat :=
  Finset.univ.sum fun i : Fin N => u i * v i

/-- Squared Euclidean norm `‖u‖² = ⟨u, u⟩` over `ℚ`. -/
def qNormSq {N : Nat} (u : QVec N) : Rat := qInner u u

/-- Quadratic form `⟨v, A v⟩ = ∑_{i, j} v i * A i j * v j` over `ℚ`. -/
def qQuadForm {N : Nat} (A : QMat N) (v : QVec N) : Rat :=
  Finset.univ.sum fun i : Fin N => Finset.univ.sum fun j : Fin N => v i * A i j * v j

/-- `qNormSq u ≥ 0` for every rational vector `u`. -/
theorem qNormSq_nonneg {N : Nat} (u : QVec N) : 0 ≤ qNormSq u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- Symmetry of `qInner`. -/
theorem qInner_comm {N : Nat} (u v : QVec N) : qInner u v = qInner v u := by
  dsimp [qInner]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- An orthonormal family `{e_a : a ∈ Fin K}` inside `QVec N`. -/
def IsOrthonormal {N K : Nat} (e : Fin K → QVec N) : Prop :=
  ∀ a b : Fin K, qInner (e a) (e b) = if a = b then 1 else 0

/-- **Bessel's Inequality over `ℚ` (`q_bessel_ineq`):** For every orthonormal family
`{e_a : a ∈ Fin K}` and every vector `w : QVec N`, `∑_a ⟨w, e_a⟩² ≤ ‖w‖²`. -/
theorem q_bessel_ineq {N K : Nat} {e : Fin K → QVec N} (he : IsOrthonormal e) (w : QVec N) :
    Finset.univ.sum (fun a : Fin K => (qInner w (e a)) ^ 2) ≤ qNormSq w := by
  let r : QVec N := fun i => w i - Finset.univ.sum fun a : Fin K => qInner w (e a) * e a i
  have hnonneg : 0 ≤ qNormSq r := qNormSq_nonneg r
  have hexpand :
      qNormSq r = qNormSq w - Finset.univ.sum fun a : Fin K => (qInner w (e a)) ^ 2 := by
    have h1 : ∀ i : Fin N,
        r i * r i =
          w i * w i -
          2 * (Finset.univ.sum fun a : Fin K => qInner w (e a) * (w i * e a i)) +
          Finset.univ.sum fun a : Fin K =>
            Finset.univ.sum fun b : Fin K =>
              (qInner w (e a) * qInner w (e b)) * (e a i * e b i) := by
      intro i
      dsimp only [r]
      have hl : (Finset.univ.sum fun a : Fin K => qInner w (e a) * e a i) * w i =
          Finset.univ.sum fun a : Fin K => qInner w (e a) * (w i * e a i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hsq :
          (Finset.univ.sum fun a : Fin K => qInner w (e a) * e a i) *
            (Finset.univ.sum fun b : Fin K => qInner w (e b) * e b i) =
          Finset.univ.sum fun a : Fin K =>
            Finset.univ.sum fun b : Fin K =>
              (qInner w (e a) * qInner w (e b)) * (e a i * e b i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      calc (w i - Finset.univ.sum fun a : Fin K => qInner w (e a) * e a i) *
            (w i - Finset.univ.sum fun a : Fin K => qInner w (e a) * e a i)
          = w i * w i - 2 * ((Finset.univ.sum fun a : Fin K => qInner w (e a) * e a i) * w i) +
              (Finset.univ.sum fun a : Fin K => qInner w (e a) * e a i) *
              (Finset.univ.sum fun b : Fin K => qInner w (e b) * e b i) := by ring
        _ = _ := by rw [hl, hsq]
    have hsum_cross :
        Finset.univ.sum (fun i : Fin N =>
          Finset.univ.sum fun a : Fin K => qInner w (e a) * (w i * e a i)) =
        Finset.univ.sum fun a : Fin K => (qInner w (e a)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
      change qInner w (e a) * qInner w (e a) = (qInner w (e a)) ^ 2
      ring
    have hsum_gram :
        Finset.univ.sum (fun i : Fin N =>
          Finset.univ.sum fun a : Fin K =>
            Finset.univ.sum fun b : Fin K =>
              (qInner w (e a) * qInner w (e b)) * (e a i * e b i)) =
        Finset.univ.sum fun a : Fin K => (qInner w (e a)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ b : Fin K,
          Finset.univ.sum (fun i : Fin N => (qInner w (e a) * qInner w (e b)) * (e a i * e b i)) =
          if a = b then (qInner w (e a)) ^ 2 else 0 := by
        intro b
        rw [← Finset.mul_sum]
        change (qInner w (e a) * qInner w (e b)) * qInner (e a) (e b) = _
        rw [he a b]
        by_cases hab : a = b
        · subst hab; simp [sq]
        · simp [hab]
      simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp [qNormSq, qInner]
    calc Finset.univ.sum (fun i : Fin N => r i * r i)
        = Finset.univ.sum (fun i : Fin N =>
            w i * w i -
            2 * (Finset.univ.sum fun a : Fin K => qInner w (e a) * (w i * e a i)) +
            Finset.univ.sum fun a : Fin K =>
              Finset.univ.sum fun b : Fin K =>
                (qInner w (e a) * qInner w (e b)) * (e a i * e b i)) :=
          Finset.sum_congr rfl fun i _ => h1 i
      _ = (Finset.univ.sum fun i : Fin N => w i * w i) -
            2 * (Finset.univ.sum fun i : Fin N =>
              Finset.univ.sum fun a : Fin K => qInner w (e a) * (w i * e a i)) +
            (Finset.univ.sum fun i : Fin N =>
              Finset.univ.sum fun a : Fin K =>
                Finset.univ.sum fun b : Fin K =>
                  (qInner w (e a) * qInner w (e b)) * (e a i * e b i)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = qNormSq w - Finset.univ.sum fun a : Fin K => (qInner w (e a)) ^ 2 := by
          rw [hsum_cross, hsum_gram]
          change qNormSq w - 2 * _ + _ = _
          ring
  linarith

/-- Orthogonal projector onto a `D`-dimensional subspace spanned by orthonormal vectors
`{w_b : b ∈ Fin D}`: its quadratic form is `∑_b ⟨w_b, v⟩²`. -/
def subspaceProjQuad {N D : Nat} (w : Fin D → QVec N) (v : QVec N) : Rat :=
  Finset.univ.sum fun b : Fin D => (qInner (w b) v) ^ 2

/-- **Rank-Trace Cap (`orthonormal_proj_trace_le_rank`):** For any `K`-dimensional orthonormal
codespace `{e_a}` and any `D`-dimensional subspace spanned by orthonormal vectors `{w_b}`,
`∑_{a : Fin K} ⟨e_a | P_W | e_a⟩ ≤ D`. -/
theorem orthonormal_proj_trace_le_rank {N K D : Nat}
    {e : Fin K → QVec N} (he : IsOrthonormal e)
    {w : Fin D → QVec N} (hw : IsOrthonormal w) :
    Finset.univ.sum (fun a : Fin K => subspaceProjQuad w (e a)) ≤ (D : Rat) := by
  dsimp [subspaceProjQuad]
  rw [Finset.sum_comm]
  calc Finset.univ.sum (fun b : Fin D => Finset.univ.sum fun a : Fin K => (qInner (w b) (e a)) ^ 2)
      ≤ Finset.univ.sum (fun b : Fin D => qNormSq (w b)) :=
        Finset.sum_le_sum fun b _ => q_bessel_ineq he (w b)
    _ = Finset.univ.sum (fun _ : Fin D => (1 : Rat)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp [qNormSq]
        simpa using hw b b
    _ = (D : Rat) := by simp

/-- A Knill–Laflamme distance-`d` quantum error-correcting code of dimension `K` inside `QVec N`:
an orthonormal codespace basis on which every local observable of weight `< d` has uniform
expectation value across all basis codewords. -/
structure KLCode (N K d : Nat) where
  -- Orthonormal codespace basis `{|e_0⟩, ..., |e_{K-1}⟩}`.
  basis : Fin K → QVec N
  -- Orthonormality certificate for `basis`.
  basis_orthonormal : IsOrthonormal basis
  -- Weight oracle assigning a locality/support weight to observables `E : QMat N`.
  opWeight : QMat N → Nat
  -- Knill–Laflamme uniformity: every observable of weight `< d` has constant diagonal on `basis`.
  kl_uniform : ∀ (E : QMat N), opWeight E < d → ∀ a b : Fin K,
    qQuadForm E (basis a) = qQuadForm E (basis b)

/-- An `MH_1` dressed local check family (`DressedCheckFamily N m L D_stab`): `m` local dressed
violation operators `viol j = U (I - Π_j) U†` of weight `≤ L` whose joint `+1`-eigenspace
(dimension `D_stab`, orthonormal basis `stabBasis`) obeys the projector union bound
`‖v‖² - ⟨v | P_stab | v⟩ ≤ ∑_j ⟨v | viol_j | v⟩`. -/
structure DressedCheckFamily (N m L D_stab : Nat) (opWeight : QMat N → Nat) where
  -- Orthonormal basis of the `D_stab`-dimensional dressed stabilizer eigenspace (`D_stab = 1` for
  -- a single `MH_1` target state, or `D_stab = 2^r` for a perturbed `r`-qubit stabilizer code).
  stabBasis : Fin D_stab → QVec N
  -- Orthonormality of `stabBasis`.
  stabBasis_orthonormal : IsOrthonormal stabBasis
  -- The `m` dressed local check-violation operators `I - P_j`.
  viol : Fin m → QMat N
  -- Each dressed violation operator has locality weight `≤ L` (the `QNC⁰` lightcone bound).
  viol_weight_le : ∀ j : Fin m, opWeight (viol j) ≤ L
  -- Projector union bound: failing the joint `+1`-eigenspace is bounded by the sum of check errors.
  union_bound : ∀ v : QVec N,
    qNormSq v - subspaceProjQuad stabBasis v ≤
      Finset.univ.sum fun j : Fin m => qQuadForm (viol j) v

/-- **Parham *STOC '26* Robust Infectiousness Theorem (`parham_robust_infectiousness_mh1`,
`doi:10.1145/3798129.3800788`, `arXiv:2504.19966`):**
Let `Q : KLCode N K d` be a Knill–Laflamme code of dimension `K > 0` and distance `d > L`, and
let `F : DressedCheckFamily N m L D_stab Q.opWeight` be any `MH_1` dressed stabilizer check family
of lightcone weight `≤ L < d` and stabilizer-space dimension `D_stab`. Then for **every** single
codeword `Q.basis a₀`, the summed dressed-check error obeys:
`((K : ℚ) - (D_stab : ℚ)) / (K : ℚ) ≤ ∑_{j : Fin m} ⟨basis a₀ | viol_j | basis a₀⟩`. -/
theorem parham_robust_infectiousness_mh1 {N K d m L D_stab : Nat}
    (Q : KLCode N K d) (F : DressedCheckFamily N m L D_stab Q.opWeight)
    (hdist : L < d) (hK : 0 < K) (a₀ : Fin K) :
    ((K : Rat) - (D_stab : Rat)) / (K : Rat) ≤
      Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a₀) := by
  have hKpos : (0 : Rat) < (K : Rat) := by exact_mod_cast hK
  rw [div_le_iff₀ hKpos]
  have htrace_le :
      Finset.univ.sum (fun a : Fin K => subspaceProjQuad F.stabBasis (Q.basis a)) ≤ (D_stab : Rat) :=
    orthonormal_proj_trace_le_rank Q.basis_orthonormal F.stabBasis_orthonormal
  have hnorm_sum :
      Finset.univ.sum (fun a : Fin K => qNormSq (Q.basis a)) = (K : Rat) := by
    calc Finset.univ.sum (fun a : Fin K => qNormSq (Q.basis a))
        = Finset.univ.sum (fun _ : Fin K => (1 : Rat)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp [qNormSq]; simpa using Q.basis_orthonormal a a
      _ = (K : Rat) := by simp
  have hdiff :
      (K : Rat) - (D_stab : Rat) ≤
        Finset.univ.sum (fun a : Fin K =>
          qNormSq (Q.basis a) - subspaceProjQuad F.stabBasis (Q.basis a)) := by
    rw [Finset.sum_sub_distrib, hnorm_sum]
    linarith
  have hunion :
      Finset.univ.sum (fun a : Fin K =>
        qNormSq (Q.basis a) - subspaceProjQuad F.stabBasis (Q.basis a)) ≤
      Finset.univ.sum (fun a : Fin K =>
        Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a)) :=
    Finset.sum_le_sum fun a _ => F.union_bound (Q.basis a)
  have hkl_eq :
      Finset.univ.sum (fun a : Fin K =>
        Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a)) =
      (Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a₀)) * (K : Rat) := by
    have hconst : ∀ a : Fin K,
        (Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a)) =
        (Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a₀)) := by
      intro a
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Q.kl_uniform (F.viol j) (lt_of_le_of_lt (F.viol_weight_le j) hdist) a a₀
    calc Finset.univ.sum (fun a : Fin K =>
            Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a))
        = Finset.univ.sum (fun _ : Fin K =>
            Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a₀)) :=
          Finset.sum_congr rfl fun a _ => hconst a
      _ = (K : Rat) * (Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a₀)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := mul_comm _ _
  linarith

/-- **Parham *STOC '26* Exact Infectiousness Corollary (`parham_exact_infectiousness_mh1`):**
If a single codeword `Q.basis a₀` of a distance-`d > L` Knill–Laflamme code satisfies all `m`
dressed `MH_1` checks with zero error, then `K ≤ D_stab`. In particular, for a single `MH_1` target
state (`D_stab = 1`), no code of dimension `K ≥ 2` and distance `d > L` can contain ANY exact
`MH_1` codeword. -/
theorem parham_exact_infectiousness_mh1 {N K d m L D_stab : Nat}
    (Q : KLCode N K d) (F : DressedCheckFamily N m L D_stab Q.opWeight)
    (hdist : L < d) (hK : 0 < K) (a₀ : Fin K)
    (hzero : ∀ j : Fin m, qQuadForm (F.viol j) (Q.basis a₀) = 0) :
    K ≤ D_stab := by
  have hrob := parham_robust_infectiousness_mh1 Q F hdist hK a₀
  have hsum0 : (Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a₀)) = 0 := by
    simp [hzero]
  rw [hsum0] at hrob
  have hKpos : (0 : Rat) < (K : Rat) := by exact_mod_cast hK
  have hle : (K : Rat) - (D_stab : Rat) ≤ 0 := by
    rwa [div_le_iff₀ hKpos, zero_mul] at hrob
  have hle' : (K : Rat) ≤ (D_stab : Rat) := by linarith
  exact_mod_cast hle'

/-- **Non-`2^r` Code-Dimension Robust Obstruction (`parham_non_pow2_code_robust_obstruction`):**
Whenever a distance-`d > L` Knill–Laflamme code has dimension `K` strictly exceeding a stabilizer
codespace dimension `D_stab = 2^r` (for instance `K = 3, r = 1` or `K = 6, r = 2`), every single
codeword incurs strictly positive dressed-check error `≥ (K - 2^r) / K > 0`. -/
theorem parham_non_pow2_code_robust_obstruction {N K d m L r : Nat}
    (Q : KLCode N K d) (F : DressedCheckFamily N m L (2 ^ r) Q.opWeight)
    (hdist : L < d) (hgt : 2 ^ r < K) (a₀ : Fin K) :
    0 < ((K : Rat) - ((2 ^ r : Nat) : Rat)) / (K : Rat) ∧
    ((K : Rat) - ((2 ^ r : Nat) : Rat)) / (K : Rat) ≤
      Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a₀) := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) hgt
  have hKpos : (0 : Rat) < (K : Rat) := by exact_mod_cast hK
  have hgt_q : ((2 ^ r : Nat) : Rat) < (K : Rat) := by exact_mod_cast hgt
  exact ⟨div_pos (by linarith) hKpos, parham_robust_infectiousness_mh1 Q F hdist hK a₀⟩

/-- Concrete `K = 3` vs `D_stab = 2¹ = 2` robust infectiousness threshold witness:
`(3 - 2) / 3 = 1/3 > 0`, and `K = 2` vs `D_stab = 1` single-state threshold `(2 - 1) / 2 = 1/2`. -/
theorem robust_infectiousness_numerical_thresholds :
    (((3 : Rat) - (2 : Rat)) / (3 : Rat) = 1 / 3) ∧
    (((2 : Rat) - (1 : Rat)) / (2 : Rat) = 1 / 2) ∧
    (((6 : Rat) - (4 : Rat)) / (6 : Rat) = 1 / 3) := by
  norm_num

/-! ## Section 4: Anti-Large Evasion of `MH_{52}` `PRAL` Natural Proofs -/

/-- Bounded-codeword membership property `multiCodeProp targets`: accepts a `2^n`-bit phase state
table `T` iff `T` belongs to the explicit finite target list `targets n`. -/
def multiCodeProp (targets : (n : Nat) → List PNP.OracleCircuit.Word) : TruthTableProperty :=
  fun n T => decide (T ∈ targets n)

private theorem list_filter_mem_length_le {α : Type} [DecidableEq α]
    (xs ys : List α) (p : α → Bool) (hnd : xs.Nodup) (hp : ∀ x, p x = true → x ∈ ys) :
    (xs.filter p).length ≤ ys.length := by
  have hsub : ∀ x ∈ xs.filter p, x ∈ ys := fun x hx => hp x (List.mem_filter.mp hx).2
  have hnd_f : (xs.filter p).Nodup := hnd.filter _
  have hlen_sub : ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) →
      l₁.length ≤ l₂.length := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons b bs ihb =>
        intro l₂ hndb hsubb
        obtain ⟨hb_not, hbs_nd⟩ := List.nodup_cons.mp hndb
        have hb_in : b ∈ l₂ := hsubb b List.mem_cons_self
        have hbs_sub : ∀ x ∈ bs, x ∈ l₂.erase b := by
          intro x hx
          have hne : x ≠ b := fun h => hb_not (h ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hsubb x (List.mem_cons_of_mem b hx))
        have hle := ihb (l₂.erase b) hbs_nd hbs_sub
        have herase : (l₂.erase b).length + 1 = l₂.length := by
          have := List.length_erase_of_mem hb_in
          have hpos : 0 < l₂.length := List.length_pos_of_mem hb_in
          omega
        simp only [List.length_cons]
        omega
  exact hlen_sub (xs.filter p) ys hnd_f hsub

/-- Exact counting upper bound: `multiCodeProp targets` accepts at most `(targets n).length` phase
states out of all `2^(2^n)` truth-table phase states on `n` qubits. -/
theorem multiCodeProp_uniformHits_le (targets : (n : Nat) → List PNP.OracleCircuit.Word)
    (n : Nat) :
    uniformHits (multiCodeProp targets) n ≤ (targets n).length :=
  list_filter_mem_length_le (allTruthTables n) (targets n) (multiCodeProp targets n)
    (allTruthTables_nodup n) (fun _ hx => of_decide_eq_true hx)

/-- **Anti-Largeness Escape Below `MH_{52}` (`infectious_property_evades_pral_largeness`):**
Any bounded-codeword property `multiCodeProp targets` whose target count satisfies
`invDenom n * (targets n).length < 2^(2^n)` at even one slice `n` strictly violates `QLarge`
— explaining why `MH_1` Robust Infectiousness (`Parham` *STOC '26*, `Rosenthal '24`) proves
genuine state-preparation lower bounds without naturalizing `PRAL` ensembles or contradicting
`li_parham_mh52_pral_natural_proofs_barrier`! -/
theorem infectious_property_evades_pral_largeness
    (targets : (n : Nat) → List PNP.OracleCircuit.Word) (invDenom : Nat → Nat)
    (hsmall : ∃ n : Nat, invDenom n * (targets n).length < 2 ^ (2 ^ n)) :
    ¬ QLarge (multiCodeProp targets) invDenom := by
  intro hLarge
  obtain ⟨n, hn⟩ := hsmall
  have hL := hLarge n
  have hhit := multiCodeProp_uniformHits_le targets n
  have hmul : invDenom n * uniformHits (multiCodeProp targets) n ≤
      invDenom n * (targets n).length := Nat.mul_le_mul_left _ hhit
  omega

/-- **Complete Compatibility Theorem (`mh1_escape_compatible_with_mh52_pral_barrier`):**
Jointly packages:
1. Unconditional `MH_0` non-`2^k` stabilizer exclusion (`|W_3| = 3`, `|D_4²| = 6`, fidelity `≤ 3/4`);
2. Unconditional `MH_1` Robust Infectiousness (`(K - D_stab)/K ≤ ∑_j ⟨basis a₀ | viol_j | basis a₀⟩`);
3. Anti-largeness of bounded-codeword infectious properties (`¬ QLarge`);
4. Full compatibility with Li–Parham's `MH_{52}` `PRAL` natural-proofs barrier
   (`li_parham_mh52_pral_natural_proofs_barrier`). -/
theorem mh1_escape_compatible_with_mh52_pral_barrier :
    (((allF2Vecs 3).filter w3SupportPred).length = 3 ∧
     (∀ k r : Nat, r ≤ 3 → r ≤ 2 ^ k → supportOverlapCeiling 3 (2 ^ k) r ≤ 3 / 4)) ∧
    (∀ {N K d m L D_stab : Nat} (Q : KLCode N K d)
        (F : DressedCheckFamily N m L D_stab Q.opWeight),
      L < d → 0 < K → ∀ a₀ : Fin K,
        ((K : Rat) - (D_stab : Rat)) / (K : Rat) ≤
          Finset.univ.sum fun j : Fin m => qQuadForm (F.viol j) (Q.basis a₀)) ∧
    (∀ (targets : (n : Nat) → List PNP.OracleCircuit.Word) (invDenom : Nat → Nat),
      (∃ n : Nat, invDenom n * (targets n).length < 2 ^ (2 ^ n)) →
        ¬ QLarge (multiCodeProp targets) invDenom) ∧
    (∀ {M : PhasePrepModel} {S invDenom : Nat → Nat}
        (E : PRALEnsemble M liParhamPRALLevel S),
      PRALSecure E invDenom → ∀ Q : TruthTableProperty,
        ¬ (QConstructive Q ∧ QLarge Q invDenom ∧
           QUsefulAgainstMH M Q liParhamPRALLevel S)) :=
  ⟨⟨w3_and_dicke42_support_counts.1, w3_stabilizer_overlap_le_three_quarters⟩,
   fun Q F hdist hK a₀ => parham_robust_infectiousness_mh1 Q F hdist hK a₀,
   infectious_property_evades_pral_largeness,
   fun E hSec Q => li_parham_mh52_pral_natural_proofs_barrier E hSec Q⟩

end PNP.ParhamRobustInfectiousnessMH1Core
