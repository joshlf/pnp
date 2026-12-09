/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Khaniki22V10NonstandardNWCore
import PNP.ProofComplexityGenerators
import PNP.SecondOrderBoundedArithHierarchy
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Exponential `AC⁰_d`-Frege Lower Bounds for Nisan–Wigderson Tautologies via `V¹₀` Bijection Folding

Completes the formalization of Erfan Khaniki (*37th Computational Complexity Conference (CCC 2022)*,
LIPIcs vol. 234, pp. 17:1–17:15, `doi:10.4230/LIPIcs.CCC.2022.17`, "Nisan–Wigderson Generators in
Proof Complexity: New Lower Bounds") building on `PNP.Khaniki22V10NonstandardNWCore`, proving
unconditional exponential constant-depth `AC⁰_d`-Frege lower bounds for Nisan–Wigderson tautologies
`τ_b(NW_{f,A})` defined from symmetric `Σ¹₁ ∩ Π¹₁` Boolean functions `f` with exponential depth-2
`AC⁰` (`DNF`/`CNF`) complexity.

## Main Results

1. **Nonstandard `V¹₀` Model Theory & Piecewise Bijection Folding (`Section 4`):**
   - Formalizes two-sorted `V¹₀` structures (`TwoSortedV10Model`), bounded polynomial cuts `M_n`
     (`BoundedCut`), and Krajíček's `V¹₀` ↔ `F_d` correspondence with the `PHP(k + 1, k)`
     bijection extension (Theorems 4 and 5, Lemma 11, `KrajicekV10FregeBridge`).
   - Constructs Khaniki's piecewise folding bijections `G₀, G₁, H₀, H₁, F` (`foldBlockMap`,
     `foldBlockInv`, `piecewiseFoldF`, `piecewiseFoldF_preserves_onesPrefix`, Lemma 12), proving
     that any bijection `σ : Fin (k + 1) ↔ Fin k` induces an explicit bijection `F : Fin L ↔ Fin L`
     mapping `[0, T)` onto `[0, γ)` and `[T, L)` onto `[γ, L)` whenever
     `(k + 1) * |T - γ| ≤ min (max T γ) (max (L - T) (L - γ))`, falsifying `τ_b(NW_{f,A})` via
     Lemma 3 (`khaniki_v10_model_falsifies_tauNW`).
2. **Unconditional Propositional `AC⁰`-Frege Bijection Folding & Pullback (`Section 5`):**
   - Encodes the relational graph `H_i(x, y)` of `ω_i ∘ F(i, a, ·)` as depth-`0` formulas over
     `fOntoPhpCNF k` (`khanikiFoldRel`), proving all four bijection axioms (totality, surjectivity,
     functionality, injectivity) in depth-`≤ 1` `AC⁰`-Frege from `fOntoPhpCNF k`.
   - Internalizes Lemma 3 inside constant-depth `AC⁰`-Frege by structural induction on
     `RelFormula sig fv` (`ac0Frege_relFormula_bijection_invariance`), pulling any depth-`d`
     `AC⁰`-Frege proof of `τ_b(NW_{f,A})` back to a depth-`max (d + 2) d_row` `AC⁰`-Frege
     refutation of `fOntoPhpCNF k` with polynomial overhead (`ac0Frege_tauNW_pullback_to_fOntoPhp`).
3. **Unconditional Theorem 6 (Parts 1 & 2), Parity/Majority, Corollary 13, & Problem 19.6.1 (`Section 6`):**
   - Proves Khaniki Theorem 6 Part 1 (`2 ^ ⌊n ^ (1 / E')⌋` lower bound for `n^c × n`
     `⌊n ^ (p / q)⌋`-sparse `A`) and Part 2 (`2 ^ (c * n)` lower bound for `2^n × n^s`
     `n^t`-sparse `A`) unconditionally on `AC0FregeDerivation [] d ⟨[], [tauNWFormula ...]⟩`.
   - Instantiates both parts unconditionally for `Parity` (`paritySigma11Pi11Def`) and `Majority`
     (`majoritySigma11Pi11Def`).
   - Proves Corollary 13 (partial answer to Krajíček Problem 19.4.5: at least `2 ^ M - 2 ^ N` of
     all `2 ^ M` targets `b` yield hard tautologies `τ_b(NW_{f,A})`) and Krajíček Problem 19.6.1
     (`(NP ∩ coNP)/poly` advice-circuit unprovability via `τ_b(NW_{f,A})`).
4. **Cross-Module Bridges & Complexity-Barrier Synthesis (`Section 7`):**
   - Bridges unconditionally to `ProofComplexityGenerators`, `AC0FregePHPLowerBound`,
     `SecondOrderBoundedArithHierarchy`, and the four Peano-free complexity barriers, isolating
     `Entailment.Consistent Peano` to a single standalone capstone theorem.

## Modeling Boundaries

- The exponential lower bounds of Theorem 6 (Parts 1 and 2), their `Parity` and `Majority`
  corollaries, Corollary 13, and Problem 19.6.1 are proved unconditionally for the concrete
  XOR-free bounded-depth sequent calculus `AC0FregeDerivation` over `AC02Formula` without custom
  axioms or model-theoretic hypotheses.
- Nonstandard `V¹₀` compactness and the Krajíček `V¹₀` ↔ `F_d` forcing bridge (Theorems 4 and 5)
  are packaged explicitly as the `KrajicekV10FregeBridge` record in Section 4 so that Khaniki's
  original model-theoretic argument is formalized side by side with the unconditional propositional
  pullback.
- No superpolynomial lower bound for unrestricted Frege or Extended Frege, and no resolution of
  unrelativized `P` versus `NP` or `NP` versus `coNP`, is claimed.
-/

namespace PNP.Khaniki22V10NonstandardNWHardness

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregePHPLowerBound
open PNP.Khaniki22V10NonstandardNWCore
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_nodup wordsOfLen_length
  mem_wordsOfLen_iff wordAssignment)

/-! ## Section 4: Nonstandard `V¹₀` Model Theory & Piecewise Bijection Folding (Theorems 4–5, Lemmas 11–12) -/

/-- Absolute difference `|a - b|` on natural numbers. -/
def natDist (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Symmetry of `natDist`. -/
theorem natDist_symm (a b : Nat) : natDist a b = natDist b a := by
  dsimp only [natDist]; split_ifs <;> omega

/-- `max a b = min a b + natDist a b`. -/
theorem max_eq_min_add_natDist (a b : Nat) : max a b = min a b + natDist a b := by
  dsimp only [natDist]; split_ifs <;> omega

/-- `natDist (L - a) (L - b) = natDist a b` whenever `a ≤ L` and `b ≤ L`. -/
theorem natDist_sub_eq {L a b : Nat} (ha : a ≤ L) (hb : b ≤ L) :
    natDist (L - a) (L - b) = natDist a b := by
  dsimp only [natDist]; split_ifs <;> omega

/-- Explicit bijection between two types `A` and `B`. -/
structure FinBijection (A B : Type) where
  -- Forward map `A → B`.
  toFun : A → B
  -- Inverse map `B → A`.
  invFun : B → A
  -- Left-inverse law.
  left_inv : ∀ a : A, invFun (toFun a) = a
  -- Right-inverse law.
  right_inv : ∀ b : B, toFun (invFun b) = b

/-- Inverse of a `FinBijection`. -/
def FinBijection.symm {A B : Type} (e : FinBijection A B) : FinBijection B A where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of two `FinBijection`s. -/
def FinBijection.trans {A B C : Type} (e₁ : FinBijection A B) (e₂ : FinBijection B C) :
    FinBijection A C where
  toFun := fun a => e₂.toFun (e₁.toFun a)
  invFun := fun c => e₁.invFun (e₂.invFun c)
  left_inv := fun a => by rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun c => by rw [e₁.right_inv, e₂.right_inv]

/-- Two-sorted `V¹₀`-style structure `(M, χ)` consisting of an ordered semiring-like first-sort
number domain `M` with standard-exponent powers and a second-sort family `Pred` of bounded sets. -/
structure TwoSortedV10Model where
  -- First-sort number universe `M`.
  Num : Type
  -- Additive identity `0`.
  zero : Num
  -- Multiplicative identity `1`.
  one : Num
  -- Addition on `M`.
  add : Num → Num → Num
  -- Multiplication on `M`.
  mul : Num → Num → Num
  -- Total preorder `≤` on `M`.
  le : Num → Num → Prop
  -- Reflexivity of `≤`.
  le_refl : ∀ x, le x x
  -- Transitivity of `≤`.
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  -- `0 ≤ x` for all `x`.
  zero_le : ∀ x, le zero x
  -- Monotonicity of addition.
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  -- Monotonicity of multiplication.
  mul_le_mul : ∀ {a b c d}, le a b → le c d → le (mul a c) (mul b d)
  -- Additive identity law on the left.
  zero_add : ∀ x, add zero x = x
  -- Multiplicative identity law on the left.
  one_mul : ∀ x, mul one x = x
  -- Multiplicative identity law on the right.
  mul_one : ∀ x, mul x one = x
  -- Associativity of multiplication.
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  -- `x + x ≤ (1 + 1) * x`.
  add_self_le : ∀ x, le (add x x) (mul (add one one) x)
  -- Second-sort predicate universe `χ`.
  Pred : Type
  -- Membership predicate `x ∈ X`.
  mem : Num → Pred → Prop

/-- Standard natural-number exponentiation `x ^ k` inside a `TwoSortedV10Model`. -/
def TwoSortedV10Model.npow (M : TwoSortedV10Model) (x : M.Num) : Nat → M.Num
  | 0 => M.one
  | k + 1 => M.mul (M.npow x k) x

/-- Multiplicative law `x ^ (a + b) = x ^ a * x ^ b` in `TwoSortedV10Model`. -/
theorem TwoSortedV10Model.npow_add (M : TwoSortedV10Model) (x : M.Num) (a : Nat) :
    ∀ b : Nat, M.npow x (a + b) = M.mul (M.npow x a) (M.npow x b)
  | 0 => by rw [Nat.add_zero]; exact (M.mul_one _).symm
  | b + 1 => by
    change M.mul (M.npow x (a + b)) x = M.mul (M.npow x a) (M.mul (M.npow x b) x)
    rw [M.npow_add x a b, M.mul_assoc]

/-- Monotonicity of `npow` in the exponent whenever `1 ≤ x`. -/
theorem TwoSortedV10Model.npow_mono (M : TwoSortedV10Model) {x : M.Num} (h1x : M.le M.one x) :
    ∀ {a b : Nat}, a ≤ b → M.le (M.npow x a) (M.npow x b)
  | a, b, hab => by
    rw [show b = a + (b - a) from (Nat.add_sub_cancel' hab).symm, M.npow_add]
    have h1pow : ∀ k : Nat, M.le M.one (M.npow x k) := fun k => by
      induction k with
      | zero => exact M.le_refl M.one
      | succ k ih => exact M.le_trans (by rw [M.one_mul]; exact h1x) (M.mul_le_mul ih (M.le_refl x))
    have hstep := M.mul_le_mul (M.le_refl (M.npow x a)) (h1pow (b - a))
    rwa [M.mul_one] at hstep

/-- Khaniki's polynomial bounded cut `M_n = {a ∈ M | ∃ k ∈ ℕ, a ≤ n^k}` inside a two-sorted model. -/
def BoundedCut (M : TwoSortedV10Model) (n : M.Num) (x : M.Num) : Prop :=
  ∃ k : Nat, M.le x (M.npow n k)

/-- `M_n` is downward-closed under `≤`. -/
theorem boundedCut_downward (M : TwoSortedV10Model) {n x y : M.Num}
    (hxy : M.le x y) (hy : BoundedCut M n y) : BoundedCut M n x :=
  let ⟨k, hk⟩ := hy; ⟨k, M.le_trans hxy hk⟩

/-- Every standard power `n ^ k` lies in `M_n`. -/
theorem boundedCut_npow (M : TwoSortedV10Model) (n : M.Num) (k : Nat) :
    BoundedCut M n (M.npow n k) := ⟨k, M.le_refl _⟩

/-- `M_n` is closed under multiplication. -/
theorem boundedCut_mul (M : TwoSortedV10Model) {n x y : M.Num}
    (hx : BoundedCut M n x) (hy : BoundedCut M n y) : BoundedCut M n (M.mul x y) :=
  let ⟨a, ha⟩ := hx; let ⟨b, hb⟩ := hy; ⟨a + b, by rw [M.npow_add]; exact M.mul_le_mul ha hb⟩

/-- `M_n` is closed under addition whenever `1 + 1 ≤ n` (in particular for any nonstandard `n`). -/
theorem boundedCut_add (M : TwoSortedV10Model) {n x y : M.Num}
    (h1n : M.le M.one n) (h2n : M.le (M.add M.one M.one) n)
    (hx : BoundedCut M n x) (hy : BoundedCut M n y) : BoundedCut M n (M.add x y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; let k := max a b
  have h1 := M.add_le_add (M.le_trans ha (M.npow_mono h1n (Nat.le_max_left a b)))
    (M.le_trans hb (M.npow_mono h1n (Nat.le_max_right a b)))
  have hcomm_pow : M.mul n (M.npow n k) = M.npow n (k + 1) := by
    have h1eq : n = M.npow n 1 := (M.one_mul n).symm
    rw [Nat.add_comm k 1, M.npow_add n 1 k, ← h1eq]
  exact ⟨k + 1, hcomm_pow ▸ M.le_trans h1 (M.le_trans (M.add_self_le _) (M.mul_le_mul h2n (M.le_refl _)))⟩

/-- Krajíček's `V¹₀` ↔ `F_d` forcing bridge (Krajíček 1995; Khaniki CCC '22, Theorems 4 & 5 and
Lemma 11): records the model-theoretic soundness of `F_d` inside `(M, χ) |= V¹₀` (Theorem 4) and
the `PHP(k + 1, k)` bijection extension `(M_{n^t}, χ') |= V¹₀` (Theorem 5 / Lemma 11) for
formalizing Khaniki's nonstandard proof alongside the unconditional propositional proof in
Sections 5–6. -/
structure KrajicekV10FregeBridge (k : Nat) where
  -- Theorem 4 (`F_d` soundness in `V¹₀` extensions): if a formula `φ` admits a small `F_d` proof
  -- and is falsifiable by an internal assignment when `PHP(k + 1, k)` holds, a contradiction ensues.
  sound_of_php_bijection :
    ∀ {n : Nat} (φ : AC02Formula n) (d : Nat),
      Nonempty (AC0FregeDerivation ([] : CNF n) d ⟨[], [φ]⟩) →
      (FinBijection (Fin (k + 1)) (Fin k) → ∃ a : Assignment n, φ.eval a = false) →
      ¬ Nonempty (FinBijection (Fin (k + 1)) (Fin k))
  -- Lemma 11 (`PHP(k + 1, k)` nonstandard model extension): whenever `fOntoPhpCNF k` has no small
  -- depth-`d` `AC⁰`-Frege refutation, there exists a `V¹₀` cut extension carrying a bijection
  -- `Fin (k + 1) ↔ Fin k`.
  php_extension_exists :
    ∀ (d S : Nat),
      (∀ π : AC0FregeRefutation (fOntoPhpCNF k) d, S < π.symbolSize) →
      ∃ (M : TwoSortedV10Model) (n : M.Num),
        BoundedCut M n (M.npow n 1) ∧
        (∀ P : Prop, (∀ (_ : FinBijection (Fin (k + 1)) (Fin k)), P) → P)

/-- **Khaniki Lemma 12 — Core Block-Folding Forward Map `G₀ : Fin M → Fin m`:**
Given `1 ≤ k`, `m ≤ M`, `w := M - m`, `(k + 1) * w ≤ M`, and a bijection
`σ : Fin (k + 1) ↔ Fin k`, folds the first `w` blocks of length `k + 1` into `w` blocks of length
`k` via `σ`, and shifts `[ (k + 1) * w, M )` down by `w` onto `[ k * w, m )`. -/
def foldBlockMap (k M m : Nat) (_hk : 1 ≤ k) (hmM : m ≤ M) (hfit : (k + 1) * (M - m) ≤ M)
    (σ : FinBijection (Fin (k + 1)) (Fin k)) (x : Fin M) : Fin m :=
  if hx : x.val < (k + 1) * (M - m) then
    let r : Fin (k + 1) := ⟨x.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    ⟨k * (x.val / (k + 1)) + (σ.toFun r).val, by
      have hq : x.val / (k + 1) < M - m :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr (by rw [Nat.mul_comm]; exact hx)
      have h1 : k * (x.val / (k + 1)) + k ≤ k * (M - m) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hq
      have h2 : (k + 1) * (M - m) = k * (M - m) + (M - m) := by rw [Nat.add_mul, Nat.one_mul]
      have := (σ.toFun r).isLt; omega⟩
  else ⟨x.val - (M - m), by
    have : (k + 1) * (M - m) = k * (M - m) + (M - m) := by rw [Nat.add_mul, Nat.one_mul]
    have := x.isLt; omega⟩

/-- **Khaniki Lemma 12 — Core Block-Folding Inverse Map `G₁ : Fin m → Fin M`:**
Exact inverse of `foldBlockMap`. -/
def foldBlockInv (k M m : Nat) (hk : 1 ≤ k) (hmM : m ≤ M) (hfit : (k + 1) * (M - m) ≤ M)
    (σ : FinBijection (Fin (k + 1)) (Fin k)) (y : Fin m) : Fin M :=
  if hy : y.val < k * (M - m) then
    let r : Fin k := ⟨y.val % k, Nat.mod_lt _ hk⟩
    ⟨(k + 1) * (y.val / k) + (σ.invFun r).val, by
      have hq : y.val / k < M - m := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact hy)
      have h1 : (k + 1) * (y.val / k) + (k + 1) ≤ (k + 1) * (M - m) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left (k + 1) hq
      have := (σ.invFun r).isLt; omega⟩
  else ⟨y.val + (M - m), by have := y.isLt; omega⟩

/-- Left-inverse identity `G₁ (G₀ x) = x` for `foldBlockMap` / `foldBlockInv`. -/
theorem foldBlockInv_foldBlockMap (k M m : Nat) (hk : 1 ≤ k) (hmM : m ≤ M)
    (hfit : (k + 1) * (M - m) ≤ M) (σ : FinBijection (Fin (k + 1)) (Fin k)) (x : Fin M) :
    foldBlockInv k M m hk hmM hfit σ (foldBlockMap k M m hk hmM hfit σ x) = x := by
  dsimp only [foldBlockMap, foldBlockInv]
  by_cases hx : x.val < (k + 1) * (M - m)
  · simp only [hx, ↓reduceDIte]
    let r : Fin (k + 1) := ⟨x.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    have hq : x.val / (k + 1) < M - m :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr (by rw [Nat.mul_comm]; exact hx)
    have hsr := (σ.toFun r).isLt
    have hy : k * (x.val / (k + 1)) + (σ.toFun ⟨x.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩).val < k * (M - m) := by
      have : k * (x.val / (k + 1)) + k ≤ k * (M - m) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hq
      omega
    simp only [hy, ↓reduceDIte]; apply Fin.ext; dsimp only
    have hdiv : (k * (x.val / (k + 1)) + (σ.toFun r).val) / k = x.val / (k + 1) := by
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hsr, Nat.add_zero]
    have hmod : (k * (x.val / (k + 1)) + (σ.toFun r).val) % k = (σ.toFun r).val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsr]
    have hfin : (⟨(k * (x.val / (k + 1)) + (σ.toFun r).val) % k, Nat.mod_lt _ hk⟩ : Fin k) = σ.toFun r := Fin.ext hmod
    rw [hdiv, hfin, σ.left_inv]; exact Nat.div_add_mod x.val (k + 1)
  · simp only [hx, ↓reduceDIte]
    have hkw : ¬ (x.val - (M - m) < k * (M - m)) := by
      have : (k + 1) * (M - m) = k * (M - m) + (M - m) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    simp only [hkw, ↓reduceDIte]; apply Fin.ext; dsimp only
    have : (k + 1) * (M - m) = k * (M - m) + (M - m) := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Right-inverse identity `G₀ (G₁ y) = y` for `foldBlockMap` / `foldBlockInv`. -/
theorem foldBlockMap_foldBlockInv (k M m : Nat) (hk : 1 ≤ k) (hmM : m ≤ M)
    (hfit : (k + 1) * (M - m) ≤ M) (σ : FinBijection (Fin (k + 1)) (Fin k)) (y : Fin m) :
    foldBlockMap k M m hk hmM hfit σ (foldBlockInv k M m hk hmM hfit σ y) = y := by
  dsimp only [foldBlockMap, foldBlockInv]
  by_cases hy : y.val < k * (M - m)
  · simp only [hy, ↓reduceDIte]
    let r : Fin k := ⟨y.val % k, Nat.mod_lt _ hk⟩
    have hq : y.val / k < M - m := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact hy)
    have hsr := (σ.invFun r).isLt
    have hx : (k + 1) * (y.val / k) + (σ.invFun ⟨y.val % k, Nat.mod_lt _ hk⟩).val < (k + 1) * (M - m) := by
      have : (k + 1) * (y.val / k) + (k + 1) ≤ (k + 1) * (M - m) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left (k + 1) hq
      omega
    simp only [hx, ↓reduceDIte]; apply Fin.ext; dsimp only
    have hdiv : ((k + 1) * (y.val / k) + (σ.invFun r).val) / (k + 1) = y.val / k := by
      rw [Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt hsr, Nat.add_zero]
    have hmod : ((k + 1) * (y.val / k) + (σ.invFun r).val) % (k + 1) = (σ.invFun r).val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsr]
    have hfin : (⟨((k + 1) * (y.val / k) + (σ.invFun r).val) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :
        Fin (k + 1)) = σ.invFun r := Fin.ext hmod
    rw [hdiv, hfin, σ.right_inv]; exact Nat.div_add_mod y.val k
  · simp only [hy, ↓reduceDIte]
    have hxw : ¬ (y.val + (M - m) < (k + 1) * (M - m)) := by
      have : (k + 1) * (M - m) = k * (M - m) + (M - m) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    simp only [hxw, ↓reduceDIte]; apply Fin.ext; dsimp only; omega

/-- Core block-folding `FinBijection (Fin M) (Fin m)`. -/
def foldBlockBijection (k M m : Nat) (hk : 1 ≤ k) (hmM : m ≤ M) (hfit : (k + 1) * (M - m) ≤ M)
    (σ : FinBijection (Fin (k + 1)) (Fin k)) : FinBijection (Fin M) (Fin m) :=
  ⟨foldBlockMap k M m hk hmM hfit σ, foldBlockInv k M m hk hmM hfit σ,
   foldBlockInv_foldBlockMap k M m hk hmM hfit σ, foldBlockMap_foldBlockInv k M m hk hmM hfit σ⟩

/-- Symmetric block-folding bijection `Fin a ↔ Fin b` (selecting `G₀` when `b ≤ a` and `G₁` when
`a < b`) whenever `(k + 1) * |a - b| ≤ max a b`. -/
def foldSegBijection (k a b : Nat) (hk : 1 ≤ k) (hfit : (k + 1) * natDist a b ≤ max a b)
    (σ : FinBijection (Fin (k + 1)) (Fin k)) : FinBijection (Fin a) (Fin b) :=
  if hab : b ≤ a then
    foldBlockBijection k a b hk hab (by
      have hd : natDist a b = a - b := by dsimp only [natDist]; split_ifs <;> omega
      rwa [hd, Nat.max_eq_left hab] at hfit) σ
  else
    (foldBlockBijection k b a hk (by omega) (by
      have hd : natDist a b = b - a := by dsimp only [natDist]; split_ifs <;> omega
      rwa [hd, Nat.max_eq_right (by omega)] at hfit) σ).symm

/-- **Khaniki (CCC '22, Lemma 12 — Piecewise Bijection Folding `F`):**
Given `T, γ ≤ L`, `1 ≤ k`, `(k + 1) * |T - γ| ≤ max T γ`, `(k + 1) * |T - γ| ≤ max (L - T) (L - γ)`,
and any bijection `σ : Fin (k + 1) ↔ Fin k`, constructs a global bijection
`F : UnivBijection (Fin L)` mapping `[0, T)` onto `[0, γ)` and `[T, L)` onto `[γ, L)`. -/
def piecewiseFoldF (k L T γ : Nat) (hk : 1 ≤ k) (hT : T ≤ L) (hγ : γ ≤ L)
    (hlo : (k + 1) * natDist T γ ≤ max T γ) (hhi : (k + 1) * natDist T γ ≤ max (L - T) (L - γ))
    (σ : FinBijection (Fin (k + 1)) (Fin k)) : UnivBijection (Fin L) :=
  let eLo := foldSegBijection k T γ hk hlo σ
  let eHi := foldSegBijection k (L - T) (L - γ) hk (by rwa [natDist_sub_eq hT hγ]) σ
  { toFun := fun x =>
      if hx : x.val < T then ⟨(eLo.toFun ⟨x.val, hx⟩).val, Nat.lt_of_lt_of_le (eLo.toFun ⟨x.val, hx⟩).isLt hγ⟩
      else ⟨γ + (eHi.toFun ⟨x.val - T, by have := x.isLt; omega⟩).val,
        by have := (eHi.toFun ⟨x.val - T, by have := x.isLt; omega⟩).isLt; omega⟩
    invFun := fun y =>
      if hy : y.val < γ then ⟨(eLo.invFun ⟨y.val, hy⟩).val, Nat.lt_of_lt_of_le (eLo.invFun ⟨y.val, hy⟩).isLt hT⟩
      else ⟨T + (eHi.invFun ⟨y.val - γ, by have := y.isLt; omega⟩).val,
        by have := (eHi.invFun ⟨y.val - γ, by have := y.isLt; omega⟩).isLt; omega⟩
    left_inv := fun x => by
      by_cases hx : x.val < T
      · simp only [hx, (eLo.toFun ⟨x.val, hx⟩).isLt, ↓reduceDIte]
        apply Fin.ext; dsimp only; exact congrArg Fin.val (eLo.left_inv ⟨x.val, hx⟩)
      · have hy : ¬ (γ + (eHi.toFun ⟨x.val - T, by have := x.isLt; omega⟩).val < γ) := by omega
        simp only [hx, hy, ↓reduceDIte]; apply Fin.ext; dsimp only
        let x' : Fin (L - T) := ⟨x.val - T, by have := x.isLt; omega⟩
        have hfin : (⟨γ + (eHi.toFun x').val - γ, (Nat.add_sub_cancel_left γ _).symm ▸ (eHi.toFun x').isLt⟩ :
            Fin (L - γ)) = eHi.toFun x' := Fin.ext (Nat.add_sub_cancel_left γ _)
        have hinv := congrArg Fin.val
          (by rw [hfin]; exact eHi.left_inv x' : eHi.invFun ⟨γ + (eHi.toFun x').val - γ, _⟩ = x')
        dsimp only [x'] at hinv; change T + (eHi.invFun ⟨γ + (eHi.toFun x').val - γ, _⟩).val = x.val; rw [hinv]; omega
    right_inv := fun y => by
      by_cases hy : y.val < γ
      · simp only [hy, (eLo.invFun ⟨y.val, hy⟩).isLt, ↓reduceDIte]
        apply Fin.ext; dsimp only; exact congrArg Fin.val (eLo.right_inv ⟨y.val, hy⟩)
      · have hx : ¬ (T + (eHi.invFun ⟨y.val - γ, by have := y.isLt; omega⟩).val < T) := by omega
        simp only [hy, hx, ↓reduceDIte]; apply Fin.ext; dsimp only
        let y' : Fin (L - γ) := ⟨y.val - γ, by have := y.isLt; omega⟩
        have hfin : (⟨T + (eHi.invFun y').val - T, (Nat.add_sub_cancel_left T _).symm ▸ (eHi.invFun y').isLt⟩ :
            Fin (L - T)) = eHi.invFun y' := Fin.ext (Nat.add_sub_cancel_left T _)
        have hinv := congrArg Fin.val
          (by rw [hfin]; exact eHi.right_inv y' : eHi.toFun ⟨T + (eHi.invFun y').val - T, _⟩ = y')
        dsimp only [y'] at hinv; change γ + (eHi.toFun ⟨T + (eHi.invFun y').val - T, _⟩).val = y.val; rw [hinv]; omega }

/-- **Khaniki Lemma 12 Indicator Preservation:**
`piecewiseFoldF` maps `onesPrefix L T` identically to `onesPrefix L γ`. -/
theorem piecewiseFoldF_preserves_onesPrefix (k L T γ : Nat) (hk : 1 ≤ k) (hT : T ≤ L) (hγ : γ ≤ L)
    (hlo : (k + 1) * natDist T γ ≤ max T γ)
    (hhi : (k + 1) * natDist T γ ≤ max (L - T) (L - γ))
    (σ : FinBijection (Fin (k + 1)) (Fin k)) (x : Fin L) :
    onesPrefix L γ ((piecewiseFoldF k L T γ hk hT hγ hlo hhi σ).toFun x) = onesPrefix L T x := by
  dsimp only [piecewiseFoldF, onesPrefix]
  by_cases hx : x.val < T
  · simp only [hx, ↓reduceDIte]
    have hlt := ((foldSegBijection k T γ hk hlo σ).toFun ⟨x.val, hx⟩).isLt
    rw [decide_eq_true hlt]; rfl
  · simp only [hx, ↓reduceDIte]
    have hge : ¬ (γ + ((foldSegBijection k (L - T) (L - γ) hk
        (by rwa [natDist_sub_eq hT hγ]) σ).toFun ⟨x.val - T, by have := x.isLt; omega⟩).val < γ) := by
      omega
    rw [decide_eq_false hge]; rfl

/-- **Khaniki Nonstandard `V¹₀` Falsification of `τ_b(NW_{f,A})` (Model-Theoretic Core of Theorem 6):**
Given a `Σ¹₁ ∩ Π¹₁` definition `D` of `f`, an `M × N` `L`-sparse matrix `A`, target `b`, toggle
weights `(T₀, T₁)` with `f L (onesPrefix L T₀) = false` and `f L (onesPrefix L T₁) = true`, a
concentrated seed `α` with row weights `γ i := #₁(A.restrict α i)` and sorting permutations `ω i`
(Lemma 9) such that `(k + 1) * |T_{b_i} - γ i|` fits inside both `max (T_{b_i}) (γ i)` and
`max (L - T_{b_i}) (L - γ i)` for every row `i`, any bijection `σ : Fin (k + 1) ↔ Fin k` (Lemma 11)
induces an assignment falsifying `tauNWFormula A b D.negDef.body D.posDef.body` via Lemma 3. -/
theorem khaniki_v10_model_falsifies_tauNW {M N L k : Nat}
    {f : ∀ m : Nat, (Fin m → Bool) → Bool} (D : Sigma11Pi11Def f)
    (A : SparseMatrix M N L) (b : Fin M → Bool)
    (T₀ T₁ : Nat) (hT0 : T₀ ≤ L) (hT1 : T₁ ≤ L)
    (hf0 : f L (onesPrefix L T₀) = false) (hf1 : f L (onesPrefix L T₁) = true)
    (α : Fin N → Bool) (hk : 1 ≤ k)
    (hfit : ∀ i : Fin M,
      let Ti := if b i then T₁ else T₀
      let γi := hammingWeight (A.restrict α i)
      (k + 1) * natDist Ti γi ≤ max Ti γi ∧
      (k + 1) * natDist Ti γi ≤ max (L - Ti) (L - γi))
    (σ : FinBijection (Fin (k + 1)) (Fin k)) :
    ∃ a : Assignment (tauNWVars D.negDef.sig D.posDef.sig M N L),
      (tauNWFormula A b D.negDef.body D.posDef.body).eval a = false := by
  obtain ⟨w₀, hw0⟩ := (D.negDef.spec L (onesPrefix L T₀)).mp (by simp [hf0])
  obtain ⟨w₁, hw1⟩ := (D.posDef.spec L (onesPrefix L T₁)).mp hf1
  have hin : InNWRange f A b := by
    refine ⟨α, funext fun i => ?_⟩
    let γi := hammingWeight (A.restrict α i)
    have hγi_le : γi ≤ L := by
      dsimp only [γi, hammingWeight]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
    let ωi := sortBitsBijection (A.restrict α i)
    have pushSat : ∀ {sig : List Nat} (T : Nat) (hT : T ≤ L)
        (hlo : (k + 1) * natDist T γi ≤ max T γi) (hhi : (k + 1) * natDist T γi ≤ max (L - T) (L - γi))
        (w : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Bool) (body : RelFormula sig 0),
        (RelStructure.mk (onesPrefix L T) w).sat body Fin.elim0 →
        ∃ w', (RelStructure.mk (A.restrict α i) w').sat body Fin.elim0 := by
      intro sig T hT hlo hhi w body hsat
      let Fi := piecewiseFoldF k L T γi hk hT hγi_le hlo hhi σ
      let Hi : UnivBijection (Fin L) :=
        { toFun := fun x => ωi.toFun (Fi.toFun x), invFun := fun y => Fi.invFun (ωi.invFun y)
          left_inv := fun x => by rw [ωi.left_inv, Fi.left_inv]
          right_inv := fun y => by rw [Fi.right_inv, ωi.right_inv] }
      have hp := (relFormula_bijection_invariance Hi (RelStructure.mk (onesPrefix L T) w) body Fin.elim0).mp hsat
      have hin_eq : (fun y => onesPrefix L T (Hi.invFun y)) = A.restrict α i := funext fun y => by
        have h1 := piecewiseFoldF_preserves_onesPrefix k L T γi hk hT hγi_le hlo hhi σ (Fi.invFun (ωi.invFun y))
        rw [Fi.right_inv] at h1
        have h2 := sortBitsBijection_pullback (A.restrict α i) (ωi.invFun y)
        dsimp only [ωi, γi] at h1 h2 ⊢; rw [ωi.right_inv] at h2; exact h1.symm.trans h2.symm
      have hfn : (fun j => Hi.toFun (Fin.elim0 j)) = Fin.elim0 := funext fun j => Fin.elim0 j
      rw [hfn] at hp; exact ⟨_, by simpa only [RelStructure.push, hin_eq] using hp⟩
    cases hbi : b i with
    | true =>
      have hf_i := hfit i; simp only [hbi, ↓reduceIte] at hf_i
      exact (D.posDef.spec L (A.restrict α i)).mpr (pushSat T₁ hT1 hf_i.1 hf_i.2 w₁ D.posDef.body hw1)
    | false =>
      have hf_i := hfit i; simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hf_i
      exact (Bool.not_eq_true' _).mp
        ((D.negDef.spec L (A.restrict α i)).mpr (pushSat T₀ hT0 hf_i.1 hf_i.2 w₀ D.negDef.body hw0))
  by_contra hno
  have htaut : ∀ a : Assignment (tauNWVars D.negDef.sig D.posDef.sig M N L),
      (tauNWFormula A b D.negDef.body D.posDef.body).eval a = true := by
    intro a
    cases h : (tauNWFormula A b D.negDef.body D.posDef.body).eval a
    · exact False.elim (hno ⟨a, h⟩)
    · rfl
  exact ((tauNWFormula_tautology_iff_not_in_range D A b).mp htaut) hin

/-! ## Section 5: Unconditional Propositional `AC⁰`-Frege Bijection Folding & Pullback -/

/-- Upper-bounded derivation result bundle for `AC0FregeBuilder`, allowing branch-dependent step
counts bounded by `maxDelta`. -/
structure DerRes {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (S : AC0Sequent m) (maxDelta : Nat) where
  -- Updated builder.
  builder : AC0FregeBuilder cnf d maxSz
  -- Line index of the derived sequent `S`.
  idx : Nat
  -- Monotonicity preserving all earlier lines.
  mono : MonoExt b builder
  -- Derived sequent at `idx`.
  get_eq : ac0FregeGet (ac0FregeRun [] builder.steps) idx = some S
  -- Step-count upper bound.
  len_le : builder.steps.length ≤ b.steps.length + maxDelta

/-- Convert an exact-delta `StRes` into a `DerRes`. -/
def StRes.toDerRes {m : Nat} {cnf : CNF m} {d maxSz delta : Nat}
    {b : AC0FregeBuilder cnf d maxSz} {S : AC0Sequent m} (r : StRes b S delta) : DerRes b S delta :=
  ⟨r.builder, r.idx, r.mono, r.get_eq, Nat.le_of_eq r.len_eq⟩

/-- Relax the step-count ceiling of a `DerRes`. -/
def DerRes.weaken {m : Nat} {cnf : CNF m} {d maxSz d₁ d₂ : Nat}
    {b : AC0FregeBuilder cnf d maxSz} {S : AC0Sequent m} (h : d₁ ≤ d₂) (r : DerRes b S d₁) : DerRes b S d₂ :=
  ⟨r.builder, r.idx, r.mono, r.get_eq, Nat.le_trans r.len_le (Nat.add_le_add_left h _)⟩

/-- Append identity axiom `φ ⇒ φ`. -/
def pushAx {m : Nat} {cnf : CNF m} {d maxSz : Nat} (b : AC0FregeBuilder cnf d maxSz) (φ : AC02Formula m)
    (hnx : φ.hasNoXor = true) (hd : (⟨[φ], [φ]⟩ : AC0Sequent m).depth ≤ d)
    (hs : (⟨[φ], [φ]⟩ : AC0Sequent m).size ≤ maxSz) : StRes b ⟨[φ], [φ]⟩ 1 :=
  pushSt b (.ax φ) hnx hd hs

/-- Append CNF hypothesis `⇒ clauseToAC02 c`. -/
def pushHyp {m : Nat} {cnf : CNF m} {d maxSz : Nat} (b : AC0FregeBuilder cnf d maxSz)
    (c : PigeonholeTreeResolution.Clause m) (hc : c ∈ cnf)
    (hd : (⟨[], [clauseToAC02 c]⟩ : AC0Sequent m).depth ≤ d)
    (hs : (⟨[], [clauseToAC02 c]⟩ : AC0Sequent m).size ≤ maxSz) : StRes b ⟨[], [clauseToAC02 c]⟩ 1 :=
  pushSt b (.hyp c) (decide_eq_true hc) hd hs

/-- Append `⊥ ⇒` (`constFalseL`). -/
def pushConstFalseL {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (hs : 2 ≤ maxSz) : StRes b ⟨[.const false], []⟩ 1 :=
  pushSt b .constFalseL rfl (Nat.zero_le d)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)

/-- Append `⇒ ⊤` (`constTrueR`). -/
def pushConstTrueR {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (hs : 2 ≤ maxSz) : StRes b ⟨[], [.const true]⟩ 1 :=
  pushSt b .constTrueR rfl (Nat.zero_le d)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)

/-- Append left conjunction introduction `andL` at index `k` of `fs`. -/
def pushAndL {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (i k : Nat) (fs Γ Δ : List (AC02Formula m))
    (hk : k < fs.length) (hfs : fs.all AC02Formula.hasNoXor = true)
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨fs.getD k (.const false) :: Γ, Δ⟩)
    (hd : (⟨.andList fs :: Γ, Δ⟩ : AC0Sequent m).depth ≤ d)
    (hs : (⟨.andList fs :: Γ, Δ⟩ : AC0Sequent m).size ≤ maxSz) : StRes b ⟨.andList fs :: Γ, Δ⟩ 1 :=
  pushSt b (.andL i k fs Γ Δ)
    (by dsimp only [AC0FregeStep.isValid]; rw [decide_eq_true hk, hfs, ac0FregeGet_eq, hi]; simp) hd hs

/-- Append right conjunction introduction `andR` over premise lines `idxs`. -/
def pushAndR {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (idxs : List Nat) (fs Γ Δ : List (AC02Formula m))
    (hlen : idxs.length = fs.length)
    (hnxL : Γ.all AC02Formula.hasNoXor = true) (hnxR : Δ.all AC02Formula.hasNoXor = true)
    (hbr : ∀ q ∈ idxs.zip fs, ac0FregeGet (ac0FregeRun [] b.steps) q.1 = some ⟨Γ, q.2 :: Δ⟩)
    (hd : (⟨Γ, .andList fs :: Δ⟩ : AC0Sequent m).depth ≤ d)
    (hs : (⟨Γ, .andList fs :: Δ⟩ : AC0Sequent m).size ≤ maxSz) : StRes b ⟨Γ, .andList fs :: Δ⟩ 1 :=
  pushSt b (.andR idxs fs Γ Δ) (by
    dsimp only [AC0FregeStep.isValid]; rw [decide_eq_true hlen, hnxL, hnxR]
    have hall : ((idxs.zip fs).all fun p =>
        decide (ac0FregeGet (ac0FregeRun [] b.steps) p.1 = some ⟨Γ, p.2 :: Δ⟩)) = true :=
      List.all_eq_true.mpr fun q hq => decide_eq_true (hbr q hq)
    change (true && true && true && ((idxs.zip fs).all fun p =>
      decide (ac0FregeGet (ac0FregeRun [] b.steps) p.1 = some ⟨Γ, p.2 :: Δ⟩))) = true
    rw [hall]; rfl) hd hs

/-- Sequentially derive a list of sequents `[target x | x ∈ xs]` inside an `AC0FregeBuilder`,
recording line indices for every element in `≤ xs.length * perDelta` steps. -/
def emitList {α : Type} {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (target : α → AC0Sequent m) (perDelta : Nat) (xs : List α) (b : AC0FregeBuilder cnf d maxSz)
    (emit : ∀ x ∈ xs, ∀ (b' : AC0FregeBuilder cnf d maxSz), DerRes b' (target x) perDelta) :
    { p : AC0FregeBuilder cnf d maxSz × List Nat //
      MonoExt b p.1 ∧ p.2.length = xs.length ∧
      (∀ q ∈ p.2.zip (xs.map target), ac0FregeGet (ac0FregeRun [] p.1.steps) q.1 = some q.2) ∧
      p.1.steps.length ≤ b.steps.length + xs.length * perDelta } := by
  induction xs generalizing b with
  | nil => exact ⟨(b, []), fun _ _ h => h, rfl, (fun _ h => by cases h), Nat.le_add_right _ _⟩
  | cons x xs ih =>
    let r1 := emit x List.mem_cons_self b
    let rest := ih r1.builder (fun y hy => emit y (List.mem_cons_of_mem x hy))
    refine ⟨(rest.1.1, r1.idx :: rest.1.2), monoExt_trans r1.mono rest.2.1, by simp [rest.2.2.1], fun q hq => ?_, ?_⟩
    · simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hrest
      · exact rest.2.1 r1.idx (target x) r1.get_eq
      · exact rest.2.2.2.1 q hrest
    · dsimp only; have := r1.len_le; have := rest.2.2.2.2; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem sumSize_le_of_all_one {m : Nat} (fs : List (AC02Formula m))
    (h : ∀ f ∈ fs, f.size = 1) : AC02Formula.size.sumSize fs = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    dsimp only [AC02Formula.size.sumSize]
    rw [h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem f hg), List.length_cons]; omega

/-- From a binary negative clause `c ∈ cnf` whose `clauseToAC02 c = .orList [.neg A, .neg B]`
(with depth-`0`, size-`1`, XOR-free `A, B`), derive `A, B ⇒` in at most `10` steps at depth `≤ 1`
and sequent size `≤ 12`. -/
def emitNotBothFromClause {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (hd : 1 ≤ d) (hsz : 12 ≤ maxSz) (b : AC0FregeBuilder cnf d maxSz)
    (c : PigeonholeTreeResolution.Clause m) (hc : c ∈ cnf) (A B : AC02Formula m)
    (hc_eq : clauseToAC02 c = .orList [.neg A, .neg B])
    (hAnx : A.hasNoXor = true) (hBnx : B.hasNoXor = true)
    (hAd : A.depth = 0) (hBd : B.depth = 0) (hAs : A.size = 1) (hBs : B.size = 1) :
    DerRes b ⟨[A, B], []⟩ 10 := by
  let O : AC02Formula m := .orList [.neg A, .neg B]
  have hnO : O.hasNoXor = true := by simp [O, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hAnx, hBnx]
  have hdO : O.depth = 1 := by dsimp only [O, AC02Formula.depth, AC02Formula.depth.maxDepth]; rw [hAd, hBd]; rfl
  have hsO : O.size = 5 := by dsimp only [O, AC02Formula.size, AC02Formula.size.sumSize]; rw [hAs, hBs]
  have rHyp := pushHyp b c hc
    (by rw [hc_eq]; exact seqDepth_le_of_all [] [O] d (fun _ h => by cases h)
          (fun _ h => by simp at h; subst h; omega))
    (by rw [hc_eq]; dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
        change 0 + (O.size + 0) + 1 ≤ maxSz; omega)
  have hHyp_eq : ac0FregeGet (ac0FregeRun [] rHyp.builder.steps) rHyp.idx = some ⟨[], [O]⟩ := by
    simpa [hc_eq] using rHyp.get_eq
  let emitSide : ∀ (b' : AC0FregeBuilder cnf d maxSz) (X : AC02Formula m),
      X ∈ [A, B] → X.hasNoXor = true → X.depth = 0 → X.size = 1 → DerRes b' ⟨[.neg X, A, B], []⟩ 3 :=
    fun b' X hX hXnx hXd hXs => by
      have r1 := pushAx b' X hXnx (seqDepth_le_of_all [X] [X] d (fun _ h => by simp at h; subst h; omega)
        (fun _ h => by simp at h; subst h; omega)) (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have r2 := pushNegL r1.builder r1.idx X [X] [] r1.get_eq
        (seqDepth_le_of_all [.neg X, X] [] d
          (fun _ h => by simp at h; rcases h with rfl | rfl <;> ((try dsimp only [AC02Formula.depth]); omega))
          (fun _ h => by cases h))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      have r3 := pushStruct r2.builder r2.idx [.neg X, X] [] [.neg X, A, B] [] r2.get_eq
        (fun _ hx => by simp at hx hX ⊢; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr hX)
        (fun _ h => by cases h) (by simp [AC02Formula.hasNoXor, hXnx, hAnx, hBnx]) rfl
        (seqDepth_le_of_all [.neg X, A, B] [] d
          (fun _ h => by simp at h; rcases h with rfl | rfl | rfl <;> ((try dsimp only [AC02Formula.depth]); omega))
          (fun _ h => by cases h))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      exact ⟨r3.builder, r3.idx, monoExt_trans r1.mono (monoExt_trans r2.mono r3.mono),
        r3.get_eq, by rw [r3.len_eq, r2.len_eq, r1.len_eq]⟩
  have rWA := emitSide rHyp.builder A List.mem_cons_self hAnx hAd hAs
  have rWB := emitSide rWA.builder B (List.mem_cons_of_mem _ List.mem_cons_self) hBnx hBd hBs
  have rOrL := pushOrL rWB.builder [rWA.idx, rWB.idx] [.neg A, .neg B] [A, B] [] rfl (by simp [hAnx, hBnx]) rfl
    (fun q hq => by simp at hq; rcases hq with rfl | rfl; exact rWB.mono _ _ rWA.get_eq; exact rWB.get_eq)
    (seqDepth_le_of_all [O, A, B] [] d (fun _ h => by simp at h; rcases h with rfl | rfl | rfl <;> omega)
      (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
        change (O.size + (A.size + (B.size + 0))) + 0 + 1 ≤ maxSz; omega)
  have rWH := pushStruct rOrL.builder rHyp.idx [] [O] [A, B] [O]
    ((monoExt_trans rWA.mono (monoExt_trans rWB.mono rOrL.mono)) _ _ hHyp_eq)
    (fun _ h => by cases h) (fun _ hx => hx) (by simp [hAnx, hBnx]) (by simp [hnO])
    (seqDepth_le_of_all [A, B] [O] d (fun _ h => by simp at h; rcases h with rfl | rfl <;> omega)
      (fun _ h => by simp at h; subst h; omega)) (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have rCut := pushCut rWH.builder rWH.idx rOrL.idx O [A, B] [] rWH.get_eq (rWH.mono _ _ rOrL.get_eq)
    (seqDepth_le_of_all [A, B] [] d (fun _ h => by simp at h; rcases h with rfl | rfl <;> omega)
      (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  exact ⟨rCut.builder, rCut.idx,
    monoExt_trans rHyp.mono (monoExt_trans rWA.mono
      (monoExt_trans rWB.mono (monoExt_trans rOrL.mono (monoExt_trans rWH.mono rCut.mono)))),
    rCut.get_eq, by
      rw [rCut.len_eq, rWH.len_eq, rOrL.len_eq]; have := rWB.len_le; have := rWA.len_le
      rw [rHyp.len_eq] at *; omega⟩

private theorem sumSize_le_mul {m : Nat} (fs : List (AC02Formula m)) (B : Nat)
    (hall : ∀ f ∈ fs, f.size ≤ B) : AC02Formula.size.sumSize fs ≤ fs.length * B := by
  induction fs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons f fs ih =>
    dsimp only [AC02Formula.size.sumSize]; rw [List.length_cons, Nat.add_mul fs.length 1 B, Nat.one_mul]
    have h1 := hall f List.mem_cons_self; have h2 := ih fun g hg => hall g (List.mem_cons_of_mem f hg); omega

private theorem zip_map_mem {α β γ : Type} (f : α → β) (g : β → γ) :
    ∀ (is : List Nat) (xs : List α) (q : Nat × β),
      q ∈ is.zip (xs.map f) → (q.1, g q.2) ∈ is.zip (xs.map fun x => g (f x))
  | [], _, _, h | _ :: _, [], _, h => by cases h
  | _ :: is, _ :: xs, q, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with rfl | hr; exact Or.inl rfl; exact Or.inr (zip_map_mem f g is xs q hr)

private theorem finRange_map_getD {α : Type} {n : Nat} (f : Fin n → α) (d : α) (j : Fin n) :
    ((List.finRange n).map f).getD j.val d = f j := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_finRange]; exact j.isLt),
    Option.getD_some, List.getElem_map, List.getElem_finRange]; rfl

/-- From a positive clause `c ∈ cnf` with `clauseToAC02 c = .orList srcs` where every `s ∈ srcs`
appears at some index in `dsts` (all depth-`0`, size-`1`, XOR-free), derive `⇒ .orList dsts` in at
most `2 * srcs.length + 4` steps, depth `≤ 1`, and sequent size `≤ srcs.length + dsts.length + 6`. -/
noncomputable def emitOrImpliesOr {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (hd : 1 ≤ d) (b : AC0FregeBuilder cnf d maxSz)
    (c : PigeonholeTreeResolution.Clause m) (hc : c ∈ cnf)
    (srcs dsts : List (AC02Formula m)) (hc_eq : clauseToAC02 c = .orList srcs)
    (hsrc_nx : ∀ φ ∈ srcs, φ.hasNoXor = true) (hsrc_d : ∀ φ ∈ srcs, φ.depth = 0)
    (hsrc_s : ∀ φ ∈ srcs, φ.size = 1)
    (hdst_nx : ∀ φ ∈ dsts, φ.hasNoXor = true) (hdst_d : ∀ φ ∈ dsts, φ.depth = 0)
    (hdst_s : ∀ φ ∈ dsts, φ.size = 1)
    (hsub : ∀ φ ∈ srcs, ∃ idx : Nat, idx < dsts.length ∧ dsts.getD idx (.const false) = φ)
    (hsz : srcs.length + dsts.length + 6 ≤ maxSz) :
    DerRes b ⟨[], [.orList dsts]⟩ (2 * srcs.length + 4) := by
  let S : AC02Formula m := .orList srcs; let D : AC02Formula m := .orList dsts
  have hnS : S.hasNoXor = true := (allNoXor_eq_all srcs).trans (List.all_eq_true.mpr hsrc_nx)
  have hnD : D.hasNoXor = true := (allNoXor_eq_all dsts).trans (List.all_eq_true.mpr hdst_nx)
  have hdS : S.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth srcs ≤ 1
    have := maxDepth_le_of_all srcs 0 (fun φ hφ => Nat.le_of_eq (hsrc_d φ hφ)); omega
  have hdD : D.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth dsts ≤ 1
    have := maxDepth_le_of_all dsts 0 (fun φ hφ => Nat.le_of_eq (hdst_d φ hφ)); omega
  have hsS : S.size = 1 + srcs.length := by
    change 1 + AC02Formula.size.sumSize srcs = 1 + srcs.length; rw [sumSize_le_of_all_one srcs hsrc_s]
  have hsD : D.size = 1 + dsts.length := by
    change 1 + AC02Formula.size.sumSize dsts = 1 + dsts.length; rw [sumSize_le_of_all_one dsts hdst_s]
  have rHyp := pushHyp b c hc
    (by rw [hc_eq]; exact seqDepth_le_of_all [] [S] d (fun _ h => by cases h) (fun _ h => by simp at h; subst h; omega))
    (by rw [hc_eq]; dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; change 0 + (S.size + 0) + 1 ≤ maxSz; omega)
  have hHyp_eq : ac0FregeGet (ac0FregeRun [] rHyp.builder.steps) rHyp.idx = some ⟨[], [S]⟩ := by
    simpa [hc_eq] using rHyp.get_eq
  have rBranches := emitList (fun φ => (⟨[φ], [D]⟩ : AC0Sequent m)) 2 srcs rHyp.builder fun φ hφ b' => by
    have hφnx := hsrc_nx φ hφ; have hφd := hsrc_d φ hφ; have hφs := hsrc_s φ hφ
    let idx := Classical.choose (hsub φ hφ); have hidx := Classical.choose_spec (hsub φ hφ)
    have r1 := pushAx b' φ hφnx (seqDepth_le_of_all [φ] [φ] d (fun _ h => by simp at h; subst h; omega)
      (fun _ h => by simp at h; subst h; omega)) (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    have r2 := pushOrR r1.builder r1.idx idx dsts [φ] [] hidx.1 (List.all_eq_true.mpr hdst_nx)
      (by rw [hidx.2]; exact r1.get_eq)
      (seqDepth_le_of_all [φ] [D] d (fun _ h => by simp at h; subst h; omega) (fun _ h => by simp at h; subst h; omega))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; change (φ.size + 0) + (D.size + 0) + 1 ≤ maxSz; omega)
    exact ⟨r2.builder, r2.idx, monoExt_trans r1.mono r2.mono, r2.get_eq, by rw [r2.len_eq, r1.len_eq]⟩
  have hbr_zip : ∀ q ∈ rBranches.1.2.zip srcs,
      ac0FregeGet (ac0FregeRun [] rBranches.1.1.steps) q.1 = some ⟨[q.2], [D]⟩ := fun q hq =>
    rBranches.2.2.2.1 _ (zip_map_mem id (fun φ => (⟨[φ], [D]⟩ : AC0Sequent m)) rBranches.1.2 srcs q (by simpa using hq))
  have rOrL := pushOrL rBranches.1.1 rBranches.1.2 srcs [] [D] rBranches.2.2.1 rfl (by simp [hnD]) hbr_zip
    (seqDepth_le_of_all [S] [D] d (fun _ h => by simp at h; subst h; omega) (fun _ h => by simp at h; subst h; omega))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; change (S.size + 0) + (D.size + 0) + 1 ≤ maxSz; omega)
  have rWH := pushStruct rOrL.builder rHyp.idx [] [S] [] [S, D]
    ((monoExt_trans rBranches.2.1 rOrL.mono) _ _ hHyp_eq)
    (fun _ h => by cases h) (fun _ hx => by simp at hx ⊢; exact Or.inl hx) rfl (by simp [hnS, hnD])
    (seqDepth_le_of_all [] [S, D] d (fun _ h => by cases h)
      (fun _ h => by simp at h; rcases h with rfl | rfl <;> omega))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have rCut := pushCut rWH.builder rWH.idx rOrL.idx S [] [D] rWH.get_eq (rWH.mono _ _ rOrL.get_eq)
    (seqDepth_le_of_all [] [D] d (fun _ h => by cases h) (fun _ h => by simp at h; subst h; omega))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  exact ⟨rCut.builder, rCut.idx,
    monoExt_trans rHyp.mono (monoExt_trans rBranches.2.1 (monoExt_trans rOrL.mono (monoExt_trans rWH.mono rCut.mono))),
    rCut.get_eq, by
      have hbr := rBranches.2.2.2.2; have hrH := rHyp.len_eq; rw [rCut.len_eq, rWH.len_eq, rOrL.len_eq]
      have : srcs.length * 2 = 2 * srcs.length := Nat.mul_comm _ _; omega⟩

/-- Depth-`0` propositional relational graph of the core block-folding bijection `G₀ : Fin M ↔ Fin m`
over `fOntoPhpCNF k` variables (`(k + 1) * (M - m) ≤ M`). -/
def foldBlockRel (k M m : Nat) (hk : 1 ≤ k) (x : Fin M) (y : Fin m) : AC02Formula ((k + 1) * k) :=
  let w := M - m
  if x.val < (k + 1) * w then
    if y.val < k * w then
      if x.val / (k + 1) = y.val / k then
        .var (phpVar k ⟨x.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
          ⟨y.val % k, Nat.mod_lt _ hk⟩)
      else .const false
    else .const false
  else
    if k * w ≤ y.val ∧ x.val = y.val + w then .const true else .const false

/-- Depth-`0` propositional relational graph of Khaniki's piecewise bijection `F : Fin L ↔ Fin L`
mapping `[0, T)` onto `[0, γ)` and `[T, L)` onto `[γ, L)` over `fOntoPhpCNF k` variables. -/
def khanikiFoldCore (k L T γ : Nat) (hk : 1 ≤ k) (x y : Fin L) : AC02Formula ((k + 1) * k) :=
  if hx : x.val < T then
    if hy : y.val < γ then
      if γ ≤ T then foldBlockRel k T γ hk ⟨x.val, hx⟩ ⟨y.val, hy⟩
      else foldBlockRel k γ T hk ⟨y.val, hy⟩ ⟨x.val, hx⟩
    else .const false
  else
    if hy : y.val < γ then .const false
    else
      if T ≤ γ then
        foldBlockRel k (L - T) (L - γ) hk ⟨x.val - T, by have := x.isLt; omega⟩
          ⟨y.val - γ, by have := y.isLt; omega⟩
      else
        foldBlockRel k (L - γ) (L - T) hk ⟨y.val - γ, by have := y.isLt; omega⟩
          ⟨x.val - T, by have := x.isLt; omega⟩

/-- Depth-`0` propositional relational graph of the composed bijection `ω ∘ F : Fin L ↔ Fin L`
for row sorting permutation `ω : UnivBijection (Fin L)`. -/
def khanikiFoldRel (k L T γ : Nat) (hk : 1 ≤ k) (ω : UnivBijection (Fin L))
    (x y : Fin L) : AC02Formula ((k + 1) * k) :=
  khanikiFoldCore k L T γ hk x (ω.invFun y)

private theorem foldBlockRel_props (k M m : Nat) (hk : 1 ≤ k) (x : Fin M) (y : Fin m) :
    (foldBlockRel k M m hk x y).hasNoXor = true ∧
    (foldBlockRel k M m hk x y).depth = 0 ∧
    (foldBlockRel k M m hk x y).size = 1 := by
  dsimp only [foldBlockRel]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- Every atom of `khanikiFoldRel` is XOR-free, depth `0`, and size `1`. -/
theorem khanikiFoldRel_props (k L T γ : Nat) (hk : 1 ≤ k) (ω : UnivBijection (Fin L))
    (x y : Fin L) :
    (khanikiFoldRel k L T γ hk ω x y).hasNoXor = true ∧
    (khanikiFoldRel k L T γ hk ω x y).depth = 0 ∧
    (khanikiFoldRel k L T γ hk ω x y).size = 1 := by
  dsimp only [khanikiFoldRel, khanikiFoldCore]
  split_ifs <;> first | exact ⟨rfl, rfl, rfl⟩ | exact foldBlockRel_props ..

/-- Boundary preservation of `khanikiFoldRel`: whenever `onesPrefix L T x ≠ onesPrefix L γ (ω.invFun y)`,
the relational graph entry `khanikiFoldRel k L T γ hk ω x y` is literally `.const false`. -/
theorem khanikiFoldRel_eq_false_of_ne_prefix (k L T γ : Nat) (hk : 1 ≤ k)
    (ω : UnivBijection (Fin L)) (x y : Fin L)
    (hne : onesPrefix L T x ≠ onesPrefix L γ (ω.invFun y)) :
    khanikiFoldRel k L T γ hk ω x y = .const false := by
  dsimp only [khanikiFoldRel, khanikiFoldCore]
  dsimp only [onesPrefix] at hne
  by_cases hx : x.val < T
  · have hy : ¬ ((ω.invFun y).val < γ) := by
      intro hlt; exact hne (by rw [decide_eq_true hx, decide_eq_true hlt])
    simp only [hx, hy, ↓reduceDIte]
  · have hy : (ω.invFun y).val < γ := by
      by_contra hge; exact hne (by rw [decide_eq_false hx, decide_eq_false hge])
    simp only [hx, hy, ↓reduceDIte]

/-- Abstract propositional bijection-relation interface over `fOntoPhpCNF k` with constant-depth
`AC⁰`-Frege derivations of totality, surjectivity, functionality, and injectivity. -/
structure PropositionalBijectionRel (k L : Nat) where
  -- Depth-`0` relational graph `H(x, y)`.
  rel : Fin L → Fin L → AC02Formula ((k + 1) * k)
  -- Every entry is XOR-free, depth `0`, and size `1`.
  props : ∀ x y : Fin L, (rel x y).hasNoXor = true ∧ (rel x y).depth = 0 ∧ (rel x y).size = 1
  -- Totality derivation `⇒ ⋁_y H(x, y)` in `≤ 2 * (k + 1) + 4` steps.
  emitTot : ∀ {d maxSz : Nat}, 1 ≤ d → L + k + 12 ≤ maxSz →
    (b : AC0FregeBuilder (fOntoPhpCNF k) d maxSz) → (x : Fin L) →
    DerRes b ⟨[], [.orList ((List.finRange L).map fun y => rel x y)]⟩ (2 * (k + 1) + 4)
  -- Surjectivity derivation `⇒ ⋁_x H(x, y)` in `≤ 2 * (k + 1) + 4` steps.
  emitSurj : ∀ {d maxSz : Nat}, 1 ≤ d → L + k + 12 ≤ maxSz →
    (b : AC0FregeBuilder (fOntoPhpCNF k) d maxSz) → (y : Fin L) →
    DerRes b ⟨[], [.orList ((List.finRange L).map fun x => rel x y)]⟩ (2 * (k + 1) + 4)
  -- Functionality derivation `H(x, y₁), H(x, y₂) ⇒` (`y₁ ≠ y₂`) in `≤ 12` steps.
  emitFunc : ∀ {d maxSz : Nat}, 1 ≤ d → 12 ≤ maxSz →
    (b : AC0FregeBuilder (fOntoPhpCNF k) d maxSz) → (x y₁ y₂ : Fin L) → y₁ ≠ y₂ →
    DerRes b ⟨[rel x y₁, rel x y₂], []⟩ 12
  -- Injectivity derivation `H(x₁, y), H(x₂, y) ⇒` (`x₁ ≠ x₂`) in `≤ 12` steps.
  emitInj : ∀ {d maxSz : Nat}, 1 ≤ d → 12 ≤ maxSz →
    (b : AC0FregeBuilder (fOntoPhpCNF k) d maxSz) → (x₁ x₂ y : Fin L) → x₁ ≠ x₂ →
    DerRes b ⟨[rel x₁ y, rel x₂ y], []⟩ 12

private theorem phpTotalityClause_mem_fOnto (k : Nat) (p : Fin (k + 1)) :
    phpTotalityClause k p ∈ fOntoPhpCNF k :=
  List.mem_append_left _ (List.mem_append_left _ (phpTotalityClause_mem_phpCNF k p))

private theorem ontoHoleClause_mem_fOnto (k : Nat) (q : Fin k) :
    ontoHoleClause k q ∈ fOntoPhpCNF k :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩))

private theorem phpInjectivityClause_mem_fOnto (k : Nat) (p₁ p₂ : Fin (k + 1)) (q : Fin k)
    (hlt : p₁.val < p₂.val) : phpInjectivityClause k p₁ p₂ q ∈ fOntoPhpCNF k := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  exact List.mem_flatMap.mpr ⟨p₁, List.mem_finRange p₁,
    List.mem_flatMap.mpr ⟨p₂, List.mem_filter.mpr ⟨List.mem_finRange p₂, decide_eq_true hlt⟩,
      List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩⟩⟩

private theorem pigeonFuncClause_mem_fOnto (k : Nat) (p : Fin (k + 1)) (q₁ q₂ : Fin k)
    (hlt : q₁.val < q₂.val) : pigeonFuncClause k p q₁ q₂ ∈ fOntoPhpCNF k := by
  refine List.mem_append_right _ ?_
  exact List.mem_flatMap.mpr ⟨p, List.mem_finRange p,
    List.mem_flatMap.mpr ⟨q₁, List.mem_finRange q₁,
      List.mem_map.mpr ⟨q₂, List.mem_filter.mpr ⟨List.mem_finRange q₂, decide_eq_true hlt⟩, rfl⟩⟩⟩

private theorem clauseToAC02_phpTotality (k : Nat) (p : Fin (k + 1)) :
    clauseToAC02 (phpTotalityClause k p) =
      .orList ((List.finRange k).map fun q => .var (phpVar k p q)) := by
  dsimp only [clauseToAC02, phpTotalityClause]
  rw [List.map_map]; rfl

private theorem clauseToAC02_ontoHole (k : Nat) (q : Fin k) :
    clauseToAC02 (ontoHoleClause k q) =
      .orList ((List.finRange (k + 1)).map fun p => .var (phpVar k p q)) := by
  dsimp only [clauseToAC02, ontoHoleClause]
  rw [List.map_map]; rfl

private theorem clauseToAC02_phpInj (k : Nat) (p₁ p₂ : Fin (k + 1)) (q : Fin k) :
    clauseToAC02 (phpInjectivityClause k p₁ p₂ q) =
      .orList [.neg (.var (phpVar k p₁ q)), .neg (.var (phpVar k p₂ q))] := rfl

private theorem clauseToAC02_pigeonFunc (k : Nat) (p : Fin (k + 1)) (q₁ q₂ : Fin k) :
    clauseToAC02 (pigeonFuncClause k p q₁ q₂) =
      .orList [.neg (.var (phpVar k p q₁)), .neg (.var (phpVar k p q₂))] := rfl

private def emitFalseLeft {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (A B : AC02Formula m)
    (hAnx : A.hasNoXor = true) (hBnx : B.hasNoXor = true)
    (hAd : A.depth = 0) (hBd : B.depth = 0) (hAs : A.size = 1) (hBs : B.size = 1)
    (hsz : 4 ≤ maxSz) (hf : A = .const false ∨ B = .const false) : DerRes b ⟨[A, B], []⟩ 10 := by
  have r0 := pushConstFalseL b (by omega)
  have r1 := pushStruct r0.builder r0.idx [.const false] [] [A, B] [] r0.get_eq
    (fun _ hx => by simp at hx; subst hx; rcases hf with rfl | rfl <;> simp)
    (fun _ h => by cases h) (by simp [hAnx, hBnx]) rfl
    (seqDepth_le_of_all [A, B] [] d (fun _ h => by simp at h; rcases h with rfl | rfl <;> omega)
      (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  exact ⟨r1.builder, r1.idx, monoExt_trans r0.mono r1.mono, r1.get_eq, by rw [r1.len_eq, r0.len_eq]; omega⟩

private def emitConstTrueOrR {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (hd : 1 ≤ d) (b : AC0FregeBuilder cnf d maxSz) (dsts : List (AC02Formula m))
    (idx : Nat) (hidx : idx < dsts.length) (htrue : dsts.getD idx (.const false) = .const true)
    (hdst_nx : ∀ φ ∈ dsts, φ.hasNoXor = true) (hdst_d : ∀ φ ∈ dsts, φ.depth = 0)
    (hdst_s : ∀ φ ∈ dsts, φ.size = 1) (hsz : dsts.length + 4 ≤ maxSz) : DerRes b ⟨[], [.orList dsts]⟩ 2 := by
  let D : AC02Formula m := .orList dsts
  have hdD : D.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth dsts ≤ 1
    have := maxDepth_le_of_all dsts 0 (fun φ hφ => Nat.le_of_eq (hdst_d φ hφ)); omega
  have hsD : D.size = 1 + dsts.length := by
    change 1 + AC02Formula.size.sumSize dsts = 1 + dsts.length; rw [sumSize_le_of_all_one dsts hdst_s]
  have r0 := pushConstTrueR b (by omega)
  have r1 := pushOrR r0.builder r0.idx idx dsts [] [] hidx (List.all_eq_true.mpr hdst_nx)
    (by rw [htrue]; exact r0.get_eq)
    (seqDepth_le_of_all [] [D] d (fun _ h => by cases h) (fun _ h => by simp at h; subst h; omega))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; change 0 + (D.size + 0) + 1 ≤ maxSz; omega)
  exact ⟨r1.builder, r1.idx, monoExt_trans r0.mono r1.mono, r1.get_eq, by rw [r1.len_eq, r0.len_eq]⟩

private theorem foldBlockRel_tot_aux {k M m : Nat} (hk : 1 ≤ k) (hmM : m ≤ M)
    (hfit : (k + 1) * (M - m) ≤ M) (x : Fin M) :
    (∃ (p : Fin (k + 1)), ∀ q : Fin k, ∃ y : Fin m, foldBlockRel k M m hk x y = .var (phpVar k p q)) ∨
    (∃ y : Fin m, foldBlockRel k M m hk x y = .const true) := by
  have hmul : (k + 1) * (M - m) = k * (M - m) + (M - m) := by rw [Nat.add_mul, Nat.one_mul]
  by_cases hx : x.val < (k + 1) * (M - m)
  · left; refine ⟨⟨x.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩, fun q => ?_⟩
    have hq_lt : x.val / (k + 1) < M - m :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr (by rw [Nat.mul_comm]; exact hx)
    have hy_lt : k * (x.val / (k + 1)) + q.val < k * (M - m) := by
      have : k * (x.val / (k + 1)) + k ≤ k * (M - m) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hq_lt
      have := q.isLt; omega
    refine ⟨⟨k * (x.val / (k + 1)) + q.val, by omega⟩, ?_⟩
    have hdiv : (k * (x.val / (k + 1)) + q.val) / k = x.val / (k + 1) := by
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
    have hmod : (k * (x.val / (k + 1)) + q.val) % k = q.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
    dsimp only [foldBlockRel]; simp only [hx, hy_lt, hdiv, ↓reduceIte]
    exact congrArg AC02Formula.var (congrArg (phpVar k _) (Fin.ext hmod))
  · right; refine ⟨⟨x.val - (M - m), by have := x.isLt; omega⟩, ?_⟩
    have h1 : k * (M - m) ≤ x.val - (M - m) ∧ x.val = x.val - (M - m) + (M - m) := by
      have := Nat.le_mul_of_pos_left (M - m) (Nat.succ_pos k); omega
    dsimp only [foldBlockRel]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_left_of_eq_true _ _ (eq_true h1)]

private theorem foldBlockRel_surj_aux {k M m : Nat} (hk : 1 ≤ k) (hmM : m ≤ M)
    (hfit : (k + 1) * (M - m) ≤ M) (y : Fin m) :
    (∃ (q : Fin k), ∀ p : Fin (k + 1), ∃ x : Fin M, foldBlockRel k M m hk x y = .var (phpVar k p q)) ∨
    (∃ x : Fin M, foldBlockRel k M m hk x y = .const true) := by
  have hmul : (k + 1) * (M - m) = k * (M - m) + (M - m) := by rw [Nat.add_mul, Nat.one_mul]
  by_cases hy : y.val < k * (M - m)
  · left; refine ⟨⟨y.val % k, Nat.mod_lt _ hk⟩, fun p => ?_⟩
    have hq_lt : y.val / k < M - m := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact hy)
    have hx_lt : (k + 1) * (y.val / k) + p.val < (k + 1) * (M - m) := by
      have : (k + 1) * (y.val / k) + (k + 1) ≤ (k + 1) * (M - m) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left (k + 1) hq_lt
      have := p.isLt; omega
    refine ⟨⟨(k + 1) * (y.val / k) + p.val, by omega⟩, ?_⟩
    have hdiv : ((k + 1) * (y.val / k) + p.val) / (k + 1) = y.val / k := by
      rw [Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt p.isLt, Nat.add_zero]
    have hmod : ((k + 1) * (y.val / k) + p.val) % (k + 1) = p.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
    dsimp only [foldBlockRel]; simp only [hx_lt, hy, hdiv, ↓reduceIte]
    exact congrArg AC02Formula.var (congrArg (fun p' => phpVar k p' _) (Fin.ext hmod))
  · right; refine ⟨⟨y.val + (M - m), by have := y.isLt; omega⟩, ?_⟩
    have hx_ge : ¬ (y.val + (M - m) < (k + 1) * (M - m)) := by omega
    dsimp only [foldBlockRel]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx_ge), ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, rfl⟩)]

private theorem foldBlockRel_func_aux {k M m : Nat} (hk : 1 ≤ k) (x : Fin M) (y₁ y₂ : Fin m)
    (hne : y₁ ≠ y₂) :
    foldBlockRel k M m hk x y₁ = .const false ∨ foldBlockRel k M m hk x y₂ = .const false ∨
    ∃ (p : Fin (k + 1)) (q₁ q₂ : Fin k), q₁ ≠ q₂ ∧
      foldBlockRel k M m hk x y₁ = .var (phpVar k p q₁) ∧ foldBlockRel k M m hk x y₂ = .var (phpVar k p q₂) := by
  dsimp only [foldBlockRel]
  by_cases hx : x.val < (k + 1) * (M - m) <;> simp only [hx, ↓reduceIte]
  · by_cases hy1 : y₁.val < k * (M - m) <;> simp only [hy1, ↓reduceIte]
    · by_cases hd1 : x.val / (k + 1) = y₁.val / k <;> simp only [hd1, ↓reduceIte]
      · by_cases hy2 : y₂.val < k * (M - m) <;> simp only [hy2, ↓reduceIte]
        · by_cases hd2 : y₁.val / k = y₂.val / k <;> simp only [hd2, ↓reduceIte]
          · refine Or.inr (Or.inr ⟨⟨x.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩,
              ⟨y₁.val % k, Nat.mod_lt _ hk⟩, ⟨y₂.val % k, Nat.mod_lt _ hk⟩, fun heq => ?_, rfl, rfl⟩)
            have hm : y₁.val % k = y₂.val % k := congrArg Fin.val heq
            have e1 := Nat.div_add_mod y₁.val k; have e2 := Nat.div_add_mod y₂.val k
            rw [hd2] at e1; exact hne (Fin.ext (by omega))
          · exact Or.inr (Or.inl trivial)
        · exact Or.inr (Or.inl trivial)
      · exact Or.inl trivial
    · exact Or.inl trivial
  · by_cases h1 : k * (M - m) ≤ y₁.val ∧ x.val = y₁.val + (M - m)
    · by_cases h2 : k * (M - m) ≤ y₂.val ∧ x.val = y₂.val + (M - m)
      · exact False.elim (hne (Fin.ext (by omega)))
      · exact Or.inr (Or.inl (ite_eq_right_of_eq_false _ _ (eq_false h2)))
    · exact Or.inl (ite_eq_right_of_eq_false _ _ (eq_false h1))

private theorem foldBlockRel_inj_aux {k M m : Nat} (hk : 1 ≤ k) (x₁ x₂ : Fin M) (y : Fin m)
    (hne : x₁ ≠ x₂) :
    foldBlockRel k M m hk x₁ y = .const false ∨ foldBlockRel k M m hk x₂ y = .const false ∨
    ∃ (p₁ p₂ : Fin (k + 1)) (q : Fin k), p₁ ≠ p₂ ∧
      foldBlockRel k M m hk x₁ y = .var (phpVar k p₁ q) ∧ foldBlockRel k M m hk x₂ y = .var (phpVar k p₂ q) := by
  dsimp only [foldBlockRel]
  by_cases hx1 : x₁.val < (k + 1) * (M - m) <;> simp only [hx1, ↓reduceIte]
  · by_cases hy : y.val < k * (M - m) <;> simp only [hy, ↓reduceIte]
    · by_cases hd1 : x₁.val / (k + 1) = y.val / k <;> simp only [hd1, ↓reduceIte]
      · by_cases hx2 : x₂.val < (k + 1) * (M - m) <;> simp only [hx2, ↓reduceIte]
        · by_cases hd2 : x₂.val / (k + 1) = y.val / k <;> simp only [hd2, ↓reduceIte]
          · refine Or.inr (Or.inr ⟨⟨x₁.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩,
              ⟨x₂.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩,
              ⟨y.val % k, Nat.mod_lt _ hk⟩, fun heq => ?_, rfl, rfl⟩)
            have hm : x₁.val % (k + 1) = x₂.val % (k + 1) := congrArg Fin.val heq
            have hdiv := hd1.trans hd2.symm
            have e1 := Nat.div_add_mod x₁.val (k + 1); have e2 := Nat.div_add_mod x₂.val (k + 1)
            rw [hdiv] at e1; exact hne (Fin.ext (by omega))
          · exact Or.inr (Or.inl trivial)
        · have h2 : ¬ (k * (M - m) ≤ y.val ∧ x₂.val = y.val + (M - m)) := by omega
          exact Or.inr (Or.inl (ite_eq_right_of_eq_false _ _ (eq_false h2)))
      · exact Or.inl trivial
    · exact Or.inl trivial
  · by_cases h1 : k * (M - m) ≤ y.val ∧ x₁.val = y.val + (M - m)
    · by_cases hx2 : x₂.val < (k + 1) * (M - m) <;> simp only [hx2, ↓reduceIte]
      · exact Or.inr (Or.inl (ite_eq_right_of_eq_false _ _ (eq_false (by omega))))
      · have h2 : ¬ (k * (M - m) ≤ y.val ∧ x₂.val = y.val + (M - m)) := fun h => hne (Fin.ext (by omega))
        exact Or.inr (Or.inl (ite_eq_right_of_eq_false _ _ (eq_false h2)))
    · exact Or.inl (ite_eq_right_of_eq_false _ _ (eq_false h1))

private noncomputable def emitPairConflict {k d maxSz : Nat} (hd : 1 ≤ d) (hsz : 12 ≤ maxSz)
    (b : AC0FregeBuilder (fOntoPhpCNF k) d maxSz) (A B : AC02Formula ((k + 1) * k))
    (hA : A.hasNoXor = true ∧ A.depth = 0 ∧ A.size = 1)
    (hB : B.hasNoXor = true ∧ B.depth = 0 ∧ B.size = 1)
    (hconf : A = .const false ∨ B = .const false ∨
      (∃ (p : Fin (k + 1)) (q₁ q₂ : Fin k), q₁ ≠ q₂ ∧
        A = .var (phpVar k p q₁) ∧ B = .var (phpVar k p q₂)) ∨
      (∃ (p₁ p₂ : Fin (k + 1)) (q : Fin k), p₁ ≠ p₂ ∧
        A = .var (phpVar k p₁ q) ∧ B = .var (phpVar k p₂ q))) : DerRes b ⟨[A, B], []⟩ 12 := by
  let emitSwap : ∀ (c : PigeonholeTreeResolution.Clause ((k + 1) * k)), c ∈ fOntoPhpCNF k →
      clauseToAC02 c = .orList [.neg B, .neg A] → DerRes b ⟨[A, B], []⟩ 12 := fun c hc heq => by
    have r0 := emitNotBothFromClause hd hsz b c hc B A heq hB.1 hA.1 hB.2.1 hA.2.1 hB.2.2 hA.2.2
    have r1 := pushStruct r0.builder r0.idx [B, A] [] [A, B] [] r0.get_eq
      (fun _ hx => by simp at hx ⊢; tauto) (fun _ h => by cases h) (by simp [hA.1, hB.1]) rfl
      (seqDepth_le_of_all [A, B] [] d (fun _ h => by simp at h; rcases h with rfl | rfl <;> omega)
        (fun _ h => by cases h)) (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    exact ⟨r1.builder, r1.idx, monoExt_trans r0.mono r1.mono, r1.get_eq, by rw [r1.len_eq]; have := r0.len_le; omega⟩
  by_cases hf : A = .const false ∨ B = .const false
  · exact (emitFalseLeft b A B hA.1 hB.1 hA.2.1 hB.2.1 hA.2.2 hB.2.2 (by omega) hf).weaken (by decide)
  · by_cases hpf : ∃ (p : Fin (k + 1)) (q₁ q₂ : Fin k), q₁ ≠ q₂ ∧
        A = .var (phpVar k p q₁) ∧ B = .var (phpVar k p q₂)
    · let p := Classical.choose hpf; let q₁ := Classical.choose (Classical.choose_spec hpf)
      let q₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec hpf))
      have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hpf))
      by_cases hlt : q₁.val < q₂.val
      · exact (emitNotBothFromClause hd hsz b (pigeonFuncClause k p q₁ q₂) (pigeonFuncClause_mem_fOnto k p q₁ q₂ hlt)
          A B (by rw [clauseToAC02_pigeonFunc, ← hsp.2.1, ← hsp.2.2])
          hA.1 hB.1 hA.2.1 hB.2.1 hA.2.2 hB.2.2).weaken (by decide)
      · have hgt : q₂.val < q₁.val := by have : q₁.val ≠ q₂.val := fun h => hsp.1 (Fin.ext h); omega
        exact emitSwap (pigeonFuncClause k p q₂ q₁) (pigeonFuncClause_mem_fOnto k p q₂ q₁ hgt)
          (by rw [clauseToAC02_pigeonFunc, ← hsp.2.1, ← hsp.2.2])
    · have hinj : ∃ (p₁ p₂ : Fin (k + 1)) (q : Fin k), p₁ ≠ p₂ ∧
          A = .var (phpVar k p₁ q) ∧ B = .var (phpVar k p₂ q) := by
        rcases hconf with h | h | h | h
        · exact absurd (Or.inl h) hf
        · exact absurd (Or.inr h) hf
        · exact absurd h hpf
        · exact h
      let p₁ := Classical.choose hinj; let p₂ := Classical.choose (Classical.choose_spec hinj)
      let q := Classical.choose (Classical.choose_spec (Classical.choose_spec hinj))
      have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hinj))
      by_cases hlt : p₁.val < p₂.val
      · exact (emitNotBothFromClause hd hsz b (phpInjectivityClause k p₁ p₂ q)
          (phpInjectivityClause_mem_fOnto k p₁ p₂ q hlt) A B (by rw [clauseToAC02_phpInj, ← hsp.2.1, ← hsp.2.2])
          hA.1 hB.1 hA.2.1 hB.2.1 hA.2.2 hB.2.2).weaken (by decide)
      · have hgt : p₂.val < p₁.val := by have : p₁.val ≠ p₂.val := fun h => hsp.1 (Fin.ext h); omega
        exact emitSwap (phpInjectivityClause k p₂ p₁ q) (phpInjectivityClause_mem_fOnto k p₂ p₁ q hgt)
          (by rw [clauseToAC02_phpInj, ← hsp.2.1, ← hsp.2.2])

private noncomputable def emitCoverOr {k L d maxSz : Nat} (hd : 1 ≤ d) (hsz : L + k + 12 ≤ maxSz)
    (b : AC0FregeBuilder (fOntoPhpCNF k) d maxSz) (row : Fin L → AC02Formula ((k + 1) * k))
    (hrow : ∀ j : Fin L, (row j).hasNoXor = true ∧ (row j).depth = 0 ∧ (row j).size = 1)
    (hcov : (∃ p : Fin (k + 1), ∀ q : Fin k, ∃ j : Fin L, row j = .var (phpVar k p q)) ∨
      (∃ q : Fin k, ∀ p : Fin (k + 1), ∃ j : Fin L, row j = .var (phpVar k p q)) ∨
      (∃ j : Fin L, row j = .const true)) :
    DerRes b ⟨[], [.orList ((List.finRange L).map row)]⟩ (2 * (k + 1) + 4) := by
  let dsts := (List.finRange L).map row
  have hdst_nx : ∀ φ ∈ dsts, φ.hasNoXor = true := fun _ h => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h; exact (hrow j).1
  have hdst_d : ∀ φ ∈ dsts, φ.depth = 0 := fun _ h => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp h; exact (hrow j).2.1
  have hdst_s : ∀ φ ∈ dsts, φ.size = 1 := fun _ h => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp h; exact (hrow j).2.2
  let emitCl : ∀ {m : Nat} (_ : m ≤ k + 1) (c : PigeonholeTreeResolution.Clause ((k + 1) * k))
      (_ : c ∈ fOntoPhpCNF k) (srcVar : Fin m → Fin ((k + 1) * k)),
      clauseToAC02 c = .orList ((List.finRange m).map fun i => .var (srcVar i)) →
      (∀ i : Fin m, ∃ j : Fin L, row j = .var (srcVar i)) → DerRes b ⟨[], [.orList dsts]⟩ (2 * (k + 1) + 4) :=
    fun hm c hc srcVar hceq hmap =>
      (emitOrImpliesOr hd b c hc ((List.finRange _).map fun i => .var (srcVar i)) dsts hceq
        (fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl)
        (fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl)
        (fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl) hdst_nx hdst_d hdst_s
        (fun _ h => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; obtain ⟨j, hj⟩ := hmap i
          exact ⟨j.val, by rw [List.length_map, List.length_finRange]; exact j.isLt,
            (finRange_map_getD row (.const false) j).trans hj⟩)
        (by dsimp only [dsts]; rw [List.length_map, List.length_finRange, List.length_map, List.length_finRange]; omega)
      ).weaken (by rw [List.length_map, List.length_finRange]; omega)
  by_cases h1 : ∃ p : Fin (k + 1), ∀ q : Fin k, ∃ j : Fin L, row j = .var (phpVar k p q)
  · exact emitCl (Nat.le_succ k) (phpTotalityClause k (Classical.choose h1)) (phpTotalityClause_mem_fOnto k _)
      (phpVar k (Classical.choose h1)) (clauseToAC02_phpTotality k _) (Classical.choose_spec h1)
  · by_cases h2 : ∃ q : Fin k, ∀ p : Fin (k + 1), ∃ j : Fin L, row j = .var (phpVar k p q)
    · exact emitCl (Nat.le_refl _) (ontoHoleClause k (Classical.choose h2)) (ontoHoleClause_mem_fOnto k _)
        (fun p => phpVar k p (Classical.choose h2)) (clauseToAC02_ontoHole k _) (Classical.choose_spec h2)
    · have h3 : ∃ j : Fin L, row j = .const true := hcov.resolve_left h1 |>.resolve_left h2
      let j := Classical.choose h3
      exact (emitConstTrueOrR hd b dsts j.val
        (by dsimp only [dsts]; rw [List.length_map, List.length_finRange]; exact j.isLt)
        ((finRange_map_getD row (.const false) j).trans (Classical.choose_spec h3)) hdst_nx hdst_d hdst_s
        (by dsimp only [dsts]; rw [List.length_map, List.length_finRange]; omega)).weaken (by omega)

private theorem foldBlockRel_diag_symm {k n : Nat} (hk : 1 ≤ k) (u v : Fin n) :
    foldBlockRel k n n hk u v = foldBlockRel k n n hk v u := by
  dsimp only [foldBlockRel]; simp [eq_comm]

private theorem foldSegRel_cover {k a b L : Nat} (hk : 1 ≤ k) (hfit : (k + 1) * natDist a b ≤ max a b)
    (row : Fin L → AC02Formula ((k + 1) * k)) (emb : Fin b → Fin L) (x : Fin a)
    (hrow : ∀ y : Fin b, row (emb y) = if b ≤ a then foldBlockRel k a b hk x y else foldBlockRel k b a hk y x) :
    (∃ p : Fin (k + 1), ∀ q : Fin k, ∃ j : Fin L, row j = .var (phpVar k p q)) ∨
    (∃ q : Fin k, ∀ p : Fin (k + 1), ∃ j : Fin L, row j = .var (phpVar k p q)) ∨
    (∃ j : Fin L, row j = .const true) := by
  by_cases hba : b ≤ a
  · have hf : (k + 1) * (a - b) ≤ a := by
      have hd : natDist a b = a - b := by dsimp only [natDist]; split_ifs <;> omega
      rwa [hd, Nat.max_eq_left hba] at hfit
    rcases foldBlockRel_tot_aux hk hba hf x with ⟨p, hp⟩ | ⟨y, hy⟩
    · exact Or.inl ⟨p, fun q => let ⟨y, hy⟩ := hp q; ⟨emb y, by rw [hrow y]; simp only [hba, ↓reduceIte]; exact hy⟩⟩
    · exact Or.inr (Or.inr ⟨emb y, by rw [hrow y]; simp only [hba, ↓reduceIte]; exact hy⟩)
  · have hf : (k + 1) * (b - a) ≤ b := by
      have hd : natDist a b = b - a := by dsimp only [natDist]; split_ifs <;> omega
      rwa [hd, Nat.max_eq_right (by omega : a ≤ b)] at hfit
    rcases foldBlockRel_surj_aux hk (by omega : a ≤ b) hf x with ⟨q, hq⟩ | ⟨y, hy⟩
    · exact Or.inr (Or.inl ⟨q, fun p =>
        let ⟨y, hy⟩ := hq p; ⟨emb y, by rw [hrow y]; simp only [hba, ↓reduceIte]; exact hy⟩⟩)
    · exact Or.inr (Or.inr ⟨emb y, by rw [hrow y]; simp only [hba, ↓reduceIte]; exact hy⟩)

/-- **Instantiation of `PropositionalBijectionRel` for `khanikiFoldRel`:**
Whenever `1 ≤ k`, `T, γ ≤ L`, `(k + 1) * |T - γ| ≤ max T γ`, and
`(k + 1) * |T - γ| ≤ max (L - T) (L - γ)`, the depth-`0` relational graph
`khanikiFoldRel k L T γ hk ω` admits constant-depth `AC⁰`-Frege derivations of totality,
surjectivity, functionality, and injectivity from `fOntoPhpCNF k`. -/
noncomputable def khanikiFoldBijectionRel (k L T γ : Nat) (hk : 1 ≤ k) (hT : T ≤ L) (hγ : γ ≤ L)
    (hlo : (k + 1) * natDist T γ ≤ max T γ) (hhi : (k + 1) * natDist T γ ≤ max (L - T) (L - γ))
    (ω : UnivBijection (Fin L)) : PropositionalBijectionRel k L where
  rel := khanikiFoldRel k L T γ hk ω
  props := khanikiFoldRel_props k L T γ hk ω
  emitTot := fun hd hsz b x => by
    refine emitCoverOr hd hsz b (fun y => khanikiFoldRel k L T γ hk ω x y)
      (fun y => khanikiFoldRel_props k L T γ hk ω x y) ?_
    by_cases hx : x.val < T
    · exact foldSegRel_cover hk hlo _ (fun y₀ : Fin γ => ω.toFun ⟨y₀.val, Nat.lt_of_lt_of_le y₀.isLt hγ⟩)
        ⟨x.val, hx⟩ fun y₀ => by
          dsimp only [khanikiFoldRel, khanikiFoldCore]; rw [ω.left_inv]; simp only [hx, y₀.isLt, ↓reduceDIte]
    · exact foldSegRel_cover hk (by rwa [natDist_sub_eq hT hγ]) _
        (fun y₀ : Fin (L - γ) => ω.toFun ⟨γ + y₀.val, by have := y₀.isLt; omega⟩)
        ⟨x.val - T, by have := x.isLt; omega⟩ fun y₀ => by
          dsimp only [khanikiFoldRel, khanikiFoldCore]; rw [ω.left_inv]
          have hge : ¬ (γ + y₀.val < γ) := by omega
          simp only [hx, hge, ↓reduceDIte]
          have hfin : (⟨γ + y₀.val - γ, by have := y₀.isLt; omega⟩ : Fin (L - γ)) = y₀ :=
            Fin.ext (Nat.add_sub_cancel_left γ y₀.val)
          have hle : (L - γ ≤ L - T) ↔ (T ≤ γ) := by omega
          by_cases hTγ : T ≤ γ
          · have h1 := hle.mpr hTγ; simp only [hTγ, h1, ↓reduceIte, hfin]
          · have h1 : ¬ (L - γ ≤ L - T) := fun h => hTγ (hle.mp h); simp only [hTγ, h1, ↓reduceIte, hfin]
  emitSurj := fun hd hsz b y => by
    refine emitCoverOr hd hsz b (fun x => khanikiFoldRel k L T γ hk ω x y)
      (fun x => khanikiFoldRel_props k L T γ hk ω x y) ?_
    let y' := ω.invFun y
    by_cases hy : y'.val < γ
    · exact foldSegRel_cover hk (by rw [natDist_symm, Nat.max_comm]; exact hlo) _
        (fun x₀ : Fin T => ⟨x₀.val, Nat.lt_of_lt_of_le x₀.isLt hT⟩) ⟨y'.val, hy⟩ fun x₀ => by
          dsimp only [khanikiFoldRel, khanikiFoldCore]
          change (if hx : x₀.val < T then if hy' : y'.val < γ then _ else _ else _) = _
          simp only [x₀.isLt, hy, ↓reduceDIte]
          by_cases hγT : γ ≤ T
          · by_cases hTγ : T ≤ γ
            · have hEq : T = γ := by omega
              subst hEq; simp only [Nat.le_refl, ↓reduceIte]; exact foldBlockRel_diag_symm hk x₀ ⟨y'.val, hy⟩
            · simp only [hγT, hTγ, ↓reduceIte]; rfl
          · have hTγ : T ≤ γ := by omega
            simp only [hγT, hTγ, ↓reduceIte]; rfl
    · exact foldSegRel_cover hk (by rw [natDist_sub_eq hγ hT, natDist_symm, Nat.max_comm]; exact hhi) _
        (fun x₀ : Fin (L - T) => ⟨T + x₀.val, by have := x₀.isLt; omega⟩)
        ⟨y'.val - γ, by have := y'.isLt; omega⟩ fun x₀ => by
          dsimp only [khanikiFoldRel, khanikiFoldCore]
          have hge : ¬ (T + x₀.val < T) := by omega
          change (if hx : T + x₀.val < T then _ else if hy' : y'.val < γ then _ else _) = _
          simp only [hge, hy, ↓reduceDIte]
          have hfin : (⟨T + x₀.val - T, by have := x₀.isLt; omega⟩ : Fin (L - T)) = x₀ :=
            Fin.ext (Nat.add_sub_cancel_left T x₀.val)
          have hle : (L - T ≤ L - γ) ↔ (γ ≤ T) := by omega
          by_cases hTγ : T ≤ γ
          · by_cases hγT : γ ≤ T
            · have hEq : T = γ := by omega
              subst hEq; simp only [Nat.le_refl, ↓reduceIte, hfin]
              exact foldBlockRel_diag_symm hk x₀ ⟨y'.val - T, by have := y'.isLt; omega⟩
            · have h1 : ¬ (L - T ≤ L - γ) := fun h => hγT (hle.mp h); simp only [hTγ, h1, ↓reduceIte, hfin]; rfl
          · have h1 := hle.mpr (by omega); simp only [hTγ, h1, ↓reduceIte, hfin]; rfl
  emitFunc := fun hd hsz b x y₁ y₂ hne => by
    refine emitPairConflict hd hsz b _ _ (khanikiFoldRel_props k L T γ hk ω x y₁)
      (khanikiFoldRel_props k L T γ hk ω x y₂) ?_
    have hne' : ω.invFun y₁ ≠ ω.invFun y₂ := fun h => hne (by rw [← ω.right_inv y₁, ← ω.right_inv y₂, h])
    dsimp only [khanikiFoldRel, khanikiFoldCore]
    by_cases hx : x.val < T <;> simp only [hx, ↓reduceDIte]
    · by_cases hy1 : (ω.invFun y₁).val < γ <;> simp only [hy1, ↓reduceDIte]
      · by_cases hy2 : (ω.invFun y₂).val < γ <;> simp only [hy2, ↓reduceDIte]
        · have hf : (⟨(ω.invFun y₁).val, hy1⟩ : Fin γ) ≠ ⟨(ω.invFun y₂).val, hy2⟩ := fun h =>
            hne' (Fin.ext (congrArg (fun a : Fin γ => a.val) h))
          by_cases hγT : γ ≤ T <;> simp only [hγT, ↓reduceIte]
          · exact (foldBlockRel_func_aux hk ⟨x.val, hx⟩ _ _ hf).imp_right (Or.imp_right Or.inl)
          · exact (foldBlockRel_inj_aux hk _ _ ⟨x.val, hx⟩ hf).imp_right (Or.imp_right Or.inr)
        · exact Or.inr (Or.inl trivial)
      · exact Or.inl trivial
    · by_cases hy1 : (ω.invFun y₁).val < γ <;> simp only [hy1, ↓reduceDIte]
      · exact Or.inl trivial
      · by_cases hy2 : (ω.invFun y₂).val < γ <;> simp only [hy2, ↓reduceDIte]
        · exact Or.inr (Or.inl trivial)
        · have hs : (⟨(ω.invFun y₁).val - γ, by have := (ω.invFun y₁).isLt; omega⟩ : Fin (L - γ)) ≠
              ⟨(ω.invFun y₂).val - γ, by have := (ω.invFun y₂).isLt; omega⟩ := fun h =>
            hne' (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          by_cases hTγ : T ≤ γ <;> simp only [hTγ, ↓reduceIte]
          · exact (foldBlockRel_func_aux hk ⟨x.val - T, by have := x.isLt; omega⟩ _ _ hs).imp_right
              (Or.imp_right Or.inl)
          · exact (foldBlockRel_inj_aux hk _ _ ⟨x.val - T, by have := x.isLt; omega⟩ hs).imp_right
              (Or.imp_right Or.inr)
  emitInj := fun hd hsz b x₁ x₂ y hne => by
    refine emitPairConflict hd hsz b _ _ (khanikiFoldRel_props k L T γ hk ω x₁ y)
      (khanikiFoldRel_props k L T γ hk ω x₂ y) ?_
    dsimp only [khanikiFoldRel, khanikiFoldCore]
    by_cases hy : (ω.invFun y).val < γ
    · by_cases hx1 : x₁.val < T <;> simp only [hx1, hy, ↓reduceDIte]
      · by_cases hx2 : x₂.val < T <;> simp only [hx2, ↓reduceDIte]
        · have hf : (⟨x₁.val, hx1⟩ : Fin T) ≠ ⟨x₂.val, hx2⟩ := fun h =>
            hne (Fin.ext (congrArg (fun a : Fin T => a.val) h))
          by_cases hγT : γ ≤ T <;> simp only [hγT, ↓reduceIte]
          · exact (foldBlockRel_inj_aux hk _ _ ⟨(ω.invFun y).val, hy⟩ hf).imp_right (Or.imp_right Or.inr)
          · exact (foldBlockRel_func_aux hk ⟨(ω.invFun y).val, hy⟩ _ _ hf).imp_right (Or.imp_right Or.inl)
        · exact Or.inr (Or.inl trivial)
      · exact Or.inl trivial
    · by_cases hx1 : x₁.val < T <;> simp only [hx1, hy, ↓reduceDIte]
      · exact Or.inl trivial
      · by_cases hx2 : x₂.val < T <;> simp only [hx2, ↓reduceDIte]
        · exact Or.inr (Or.inl trivial)
        · have hs : (⟨x₁.val - T, by have := x₁.isLt; omega⟩ : Fin (L - T)) ≠
              ⟨x₂.val - T, by have := x₂.isLt; omega⟩ := fun h =>
            hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          by_cases hTγ : T ≤ γ <;> simp only [hTγ, ↓reduceIte]
          · exact (foldBlockRel_inj_aux hk _ _ ⟨(ω.invFun y).val - γ, by have := (ω.invFun y).isLt; omega⟩
              hs).imp_right (Or.imp_right Or.inr)
          · exact (foldBlockRel_func_aux hk ⟨(ω.invFun y).val - γ, by have := (ω.invFun y).isLt; omega⟩
              _ _ hs).imp_right (Or.imp_right Or.inl)

/-! ### Constant-Depth Witness Substitution & Frege-Internalized Lemma 3 -/

/-- Depth-`≤ 2` propositional witness-relation formula substituting `q_{i, r, ys}` by
`⋁_{idx : Fin (L ^ ar)} (if interp r (decodeTuple L idx) then ⋀_j H(xs_j, ys_j) else ⊥)`. -/
def relSubstFormula {sig : List Nat} {k L : Nat}
    (H : Fin L → Fin L → AC02Formula ((k + 1) * k))
    (interp : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Bool)
    (r : Fin sig.length) (ys : Fin sig[r] → Fin L) : AC02Formula ((k + 1) * k) :=
  .orList ((List.finRange (L ^ sig[r])).map fun idx =>
    let xs := decodeTuple L idx
    if interp r xs then
      .andList ((List.finRange sig[r]).map fun j => H (xs j) (ys j))
    else .const false)

/-- Uniform size ceiling `(sigMaxArity sig + 2) * (L + 1) ^ (sigMaxArity sig)` for
`relSubstFormula`. -/
def relSubstSizeBound (sig : List Nat) (L : Nat) : Nat :=
  (sigMaxArity sig + 2) * (L + 1) ^ (sigMaxArity sig)

private theorem relSubstFormula_props {sig : List Nat} {k L : Nat}
    (H : PropositionalBijectionRel k L) (interp : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Bool)
    (r : Fin sig.length) (ys : Fin sig[r] → Fin L) :
    (relSubstFormula H.rel interp r ys).hasNoXor = true ∧
    (relSubstFormula H.rel interp r ys).depth ≤ 2 ∧
    (relSubstFormula H.rel interp r ys).size ≤ relSubstSizeBound sig L := by
  let items : List (AC02Formula ((k + 1) * k)) := (List.finRange (L ^ sig[r])).map fun idx =>
    if interp r (decodeTuple L idx) then
      .andList ((List.finRange sig[r]).map fun j => H.rel (decodeTuple L idx j) (ys j))
    else .const false
  have hitem_nx : ∀ φ ∈ items, φ.hasNoXor = true := fun _ hφ => by
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hφ; split_ifs
    · exact (allNoXor_eq_all _).trans (List.all_eq_true.mpr fun _ hψ => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; exact (H.props _ _).1)
    · rfl
  have hitem_d : ∀ φ ∈ items, φ.depth ≤ 1 := fun _ hφ => by
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hφ; split_ifs
    · change 1 + AC02Formula.depth.maxDepth _ ≤ 1
      have := maxDepth_le_of_all ((List.finRange sig[r]).map fun j => H.rel (decodeTuple L idx j) (ys j)) 0
        (fun _ hψ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; exact Nat.le_of_eq (H.props _ _).2.1); omega
    · exact Nat.zero_le 1
  have hitem_s : ∀ φ ∈ items, φ.size ≤ sig[r] + 1 := fun _ hφ => by
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hφ; split_ifs
    · change 1 + AC02Formula.size.sumSize _ ≤ sig[r] + 1
      rw [sumSize_le_of_all_one _ (fun _ hψ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; exact (H.props _ _).2.2),
        List.length_map, List.length_finRange]; omega
    · change 1 ≤ sig[r] + 1; omega
  refine ⟨(allNoXor_eq_all items).trans (List.all_eq_true.mpr hitem_nx), ?_, ?_⟩
  · change 1 + AC02Formula.depth.maxDepth items ≤ 2; have := maxDepth_le_of_all items 1 hitem_d; omega
  · change 1 + AC02Formula.size.sumSize items ≤ relSubstSizeBound sig L
    have hsum := sumSize_le_mul items (sig[r] + 1) hitem_s
    have hlen : items.length = L ^ sig[r] := by dsimp only [items]; rw [List.length_map, List.length_finRange]
    have har := getElem_le_sigMaxArity sig r
    have hpow : L ^ sig[r] ≤ (L + 1) ^ sigMaxArity sig :=
      Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ L) _) (Nat.pow_le_pow_right (by omega) har)
    have hpos : 1 ≤ (L + 1) ^ sigMaxArity sig := Nat.pow_pos (by omega)
    dsimp only [relSubstSizeBound]
    have h1 : items.length * (sig[r] + 1) ≤ (L + 1) ^ sigMaxArity sig * (sigMaxArity sig + 1) := by
      rw [hlen]; exact Nat.mul_le_mul hpow (by omega)
    have h2 : (sigMaxArity sig + 2) * (L + 1) ^ sigMaxArity sig =
        (L + 1) ^ sigMaxArity sig * (sigMaxArity sig + 1) + (L + 1) ^ sigMaxArity sig := by
      rw [show sigMaxArity sig + 2 = (sigMaxArity sig + 1) + 1 by omega, Nat.add_mul, Nat.one_mul,
        Nat.mul_comm (sigMaxArity sig + 1)]
    omega

/-- Environment hypothesis list `[H(a_0, b_0), ..., H(a_{fv-1}, b_{fv-1})]`. -/
def envHyps {k L fv : Nat} (H : PropositionalBijectionRel k L)
    (a_env b_env : Fin fv → Fin L) : List (AC02Formula ((k + 1) * k)) :=
  (List.finRange fv).map fun j => H.rel (a_env j) (b_env j)

private theorem envHyps_props {k L fv : Nat} (H : PropositionalBijectionRel k L) (a_env b_env : Fin fv → Fin L) :
    (envHyps H a_env b_env).all AC02Formula.hasNoXor = true ∧
    (∀ φ ∈ envHyps H a_env b_env, φ.depth = 0) ∧
    AC02Formula.size.sumSize (envHyps H a_env b_env) = fv :=
  ⟨List.all_eq_true.mpr fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact (H.props _ _).1,
   fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact (H.props _ _).2.1,
   by rw [sumSize_le_of_all_one _ (fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact (H.props _ _).2.2),
        envHyps, List.length_map, List.length_finRange]⟩

private theorem mem_envHyps {k L fv : Nat} (H : PropositionalBijectionRel k L)
    (a_env b_env : Fin fv → Fin L) (j : Fin fv) : H.rel (a_env j) (b_env j) ∈ envHyps H a_env b_env :=
  List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

private theorem envHyps_extend_subset {k L fv : Nat} (H : PropositionalBijectionRel k L)
    (a_env b_env : Fin fv → Fin L) (x y : Fin L) :
    (∀ φ ∈ envHyps H (extendEnv a_env x) (extendEnv b_env y), φ ∈ H.rel x y :: envHyps H a_env b_env) ∧
    (∀ φ ∈ H.rel x y :: envHyps H a_env b_env, φ ∈ envHyps H (extendEnv a_env x) (extendEnv b_env y)) := by
  refine ⟨fun _ hφ => ?_, fun _ hφ => ?_⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ; dsimp only [extendEnv]
    by_cases hj : j.val < fv <;> simp only [hj, ↓reduceDIte]
    · exact List.mem_cons_of_mem _ (mem_envHyps H a_env b_env ⟨j.val, hj⟩)
    · exact List.mem_cons_self
  · rcases List.mem_cons.mp hφ with rfl | hrest
    · exact List.mem_map.mpr ⟨⟨fv, Nat.lt_succ_self fv⟩, List.mem_finRange _, by simp [extendEnv]⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrest
      exact List.mem_map.mpr ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, List.mem_finRange _, by simp [extendEnv, j.isLt]⟩

private theorem pwSizeBound_pos (L : Nat) {sig : List Nat} :
    ∀ {fv : Nat} (φ : RelFormula sig fv), 1 ≤ φ.pwSizeBound L
  | _, .eq _ _ | _, .input _ | _, .rel _ _ => Nat.le_refl 1
  | _, .neg _ | _, .conj _ _ | _, .disj _ _ | _, .all _ | _, .ex _ => by dsimp only [RelFormula.pwSizeBound]; omega

/-- Step-count ceiling for Frege-internalized Lemma 3 (`ac0Frege_relFormula_bijection_invariance`). -/
def relFormulaFregeSteps (L k : Nat) {sig : List Nat} : {fv : Nat} → RelFormula sig fv → Nat
  | _, .eq _ _ => 14
  | _, .input _ => 4
  | _, .rel r _ => 2 * sig[r] + 15 * L ^ sig[r] + 8
  | _, .neg φ => relFormulaFregeSteps L k φ + 2
  | _, .conj φ ψ | _, .disj φ ψ => relFormulaFregeSteps L k φ + relFormulaFregeSteps L k ψ + 6
  | _, .all φ | _, .ex φ => L * (2 * (k + 1) + 12 + L * (relFormulaFregeSteps L k φ + 4)) + 6

/-- Polynomial-in-`L` upper bound on `relFormulaFregeSteps L k φ` whenever `k ≤ L`. -/
theorem relFormulaFregeSteps_poly {sig : List Nat} :
    ∀ {fv : Nat} (φ : RelFormula sig fv),
      ∃ C e : Nat, 1 ≤ C ∧ ∀ L k : Nat, k ≤ L → relFormulaFregeSteps L k φ ≤ C * (L + 1) ^ e
  | _, .eq _ _ => ⟨14, 0, by decide, fun _ _ _ => by simp [relFormulaFregeSteps]⟩
  | _, .input _ => ⟨4, 0, by decide, fun _ _ _ => by simp [relFormulaFregeSteps]⟩
  | _, .rel r _ => by
    refine ⟨2 * sig[r] + 24, sig[r], by omega, fun L _ _ => ?_⟩; dsimp only [relFormulaFregeSteps]
    have h1 : 1 ≤ (L + 1) ^ sig[r] := Nat.pow_pos (by omega : 0 < L + 1)
    have h2 : (2 * sig[r] + 24) * (L + 1) ^ sig[r] =
        (2 * sig[r] + 9) * (L + 1) ^ sig[r] + 15 * (L + 1) ^ sig[r] := by rw [← Nat.add_mul]
    have := Nat.le_trans (show 2 * sig[r] + 8 ≤ 2 * sig[r] + 9 by omega) (Nat.le_mul_of_pos_right _ h1)
    have := Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left (show L ≤ L + 1 by omega) sig[r]); omega
  | _, .neg φ => by
    obtain ⟨C, e, _, h⟩ := relFormulaFregeSteps_poly φ
    refine ⟨C + 2, e, by omega, fun L k hk => ?_⟩
    dsimp only [relFormulaFregeSteps]; have := h L k hk; have := Nat.pow_pos (by omega : 0 < L + 1) (n := e)
    rw [Nat.add_mul]; omega
  | _, .conj φ ψ | _, .disj φ ψ => by
    obtain ⟨C₁, e₁, _, h1⟩ := relFormulaFregeSteps_poly φ; obtain ⟨C₂, e₂, _, h2⟩ := relFormulaFregeSteps_poly ψ
    refine ⟨C₁ + C₂ + 6, max e₁ e₂, by omega, fun L k hk => ?_⟩; dsimp only [relFormulaFregeSteps]
    have := Nat.le_trans (h1 L k hk) (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left e₁ e₂)))
    have := Nat.le_trans (h2 L k hk) (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right e₁ e₂)))
    have := Nat.pow_pos (by omega : 0 < L + 1) (n := max e₁ e₂); rw [Nat.add_mul, Nat.add_mul]; omega
  | _, .all φ | _, .ex φ => by
    obtain ⟨C, e, _, h⟩ := relFormulaFregeSteps_poly φ
    refine ⟨C + 24, e + 2, by omega, fun L k hk => ?_⟩; dsimp only [relFormulaFregeSteps]
    have h1 := h L k hk; have hpos : 1 ≤ (L + 1) ^ e := Nat.pow_pos (by omega : 0 < L + 1)
    have hinner : relFormulaFregeSteps L k φ + 4 ≤ (C + 4) * (L + 1) ^ e := by rw [Nat.add_mul]; omega
    have hLinner : L * (relFormulaFregeSteps L k φ + 4) ≤ (C + 4) * (L + 1) ^ (e + 1) := by
      calc _ ≤ (L + 1) * ((C + 4) * (L + 1) ^ e) := Nat.mul_le_mul (Nat.le_succ L) hinner
        _ = (C + 4) * (L + 1) ^ (e + 1) := by rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (L + 1)]
    have hhead : 2 * (k + 1) + 12 ≤ 14 * (L + 1) ^ (e + 1) := by
      have : L + 1 ≤ (L + 1) ^ (e + 1) :=
        Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right (by omega : 0 < L + 1) (by omega : 1 ≤ e + 1))
      omega
    have hsum : 2 * (k + 1) + 12 + L * (relFormulaFregeSteps L k φ + 4) ≤ (C + 18) * (L + 1) ^ (e + 1) := by
      rw [Nat.add_mul (C + 4) 14]; omega
    have houter : L * (2 * (k + 1) + 12 + L * (relFormulaFregeSteps L k φ + 4)) ≤ (C + 18) * (L + 1) ^ (e + 2) := by
      calc _ ≤ (L + 1) * ((C + 18) * (L + 1) ^ (e + 1)) := Nat.mul_le_mul (Nat.le_succ L) hsum
        _ = (C + 18) * (L + 1) ^ (e + 2) := by
            rw [Nat.pow_succ (L + 1) (e + 1), Nat.mul_left_comm, Nat.mul_comm (L + 1)]
    have := Nat.pow_pos (by omega : 0 < L + 1) (n := e + 2)
    rw [show C + 24 = (C + 18) + 6 by omega, Nat.add_mul]; omega

private theorem list_size_le_sumSize {m : Nat} :
    ∀ (fs : List (AC02Formula m)) (f : AC02Formula m), f ∈ fs → f.size ≤ AC02Formula.size.sumSize fs
  | [], _, h => by cases h
  | g :: gs, f, h => by
    dsimp only [AC02Formula.size.sumSize]
    rcases List.mem_cons.mp h with rfl | hr; omega; have := list_size_le_sumSize gs f hr; omega

private def emitCutOr {α : Type} {m : Nat} {cnf : CNF m} {d maxSz d0 : Nat}
    (perDelta : Nat) (hd : 1 ≤ d) (xs : List α) (atom : α → AC02Formula m)
    (hatom : ∀ x ∈ xs, (atom x).hasNoXor = true ∧ (atom x).depth = 0 ∧ (atom x).size = 1)
    (b : AC0FregeBuilder cnf d maxSz) (rOr : DerRes b ⟨[], [.orList (xs.map atom)]⟩ d0)
    (Γ Δ : List (AC02Formula m)) (hΓ_nx : Γ.all AC02Formula.hasNoXor = true) (hΔ_nx : Δ.all AC02Formula.hasNoXor = true)
    (hΓ_d : ∀ ψ ∈ Γ, ψ.depth ≤ d) (hΔ_d : ∀ ψ ∈ Δ, ψ.depth ≤ d)
    (hsz : 1 + xs.length + AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ maxSz)
    (branch : ∀ x ∈ xs, ∀ b' : AC0FregeBuilder cnf d maxSz, DerRes b' ⟨atom x :: Γ, Δ⟩ perDelta) :
    DerRes b ⟨Γ, Δ⟩ (d0 + xs.length * perDelta + 3) := by
  let fs := xs.map atom; let O : AC02Formula m := .orList fs
  have hO_nx : O.hasNoXor = true := (allNoXor_eq_all fs).trans
    (List.all_eq_true.mpr fun _ hψ => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hψ; exact (hatom x hx).1)
  have hO_d : O.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth fs ≤ 1
    have := maxDepth_le_of_all fs 0 fun _ h => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact Nat.le_of_eq (hatom x hx).2.1
    omega
  have hO_s : O.size = 1 + xs.length := by
    change 1 + AC02Formula.size.sumSize fs = 1 + xs.length
    rw [sumSize_le_of_all_one fs (fun _ h => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact (hatom x hx).2.2), List.length_map]
  have rB := emitList (fun x => (⟨atom x :: Γ, Δ⟩ : AC0Sequent m)) perDelta xs rOr.builder branch
  have rOrL := pushOrL rB.1.1 rB.1.2 fs Γ Δ (by rw [rB.2.2.1, List.length_map]) hΓ_nx hΔ_nx
    (fun q hq => rB.2.2.2.1 _ (zip_map_mem atom (fun φ => (⟨φ :: Γ, Δ⟩ : AC0Sequent m)) rB.1.2 xs q hq))
    (seqDepth_le_of_all _ _ d (fun ψ h => by
      rcases List.mem_cons.mp h with rfl | hr; change O.depth ≤ d; omega; exact hΓ_d ψ hr) hΔ_d)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
        change (O.size + AC02Formula.size.sumSize Γ) + AC02Formula.size.sumSize Δ + 1 ≤ maxSz; omega)
  have rW := pushStruct rOrL.builder rOr.idx [] [O] Γ (O :: Δ) ((monoExt_trans rB.2.1 rOrL.mono) _ _ rOr.get_eq)
    (fun _ h => by cases h) (fun _ h => by simp at h; subst h; exact List.mem_cons_self) hΓ_nx (by simp [hO_nx, hΔ_nx])
    (seqDepth_le_of_all _ _ d hΓ_d fun ψ hψ => by rcases List.mem_cons.mp hψ with rfl | hr; omega; exact hΔ_d ψ hr)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have rCut := pushCut rW.builder rW.idx rOrL.idx O Γ Δ rW.get_eq (rW.mono _ _ rOrL.get_eq)
    (seqDepth_le_of_all _ _ d hΓ_d hΔ_d) (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  exact ⟨rCut.builder, rCut.idx,
    monoExt_trans rOr.mono (monoExt_trans rB.2.1 (monoExt_trans rOrL.mono (monoExt_trans rW.mono rCut.mono))),
    rCut.get_eq, by have := rOr.len_le; have := rB.2.2.2.2; rw [rCut.len_eq, rW.len_eq, rOrL.len_eq]; omega⟩

private theorem substAC02_substList_eq_map {n m : Nat} (σ : Fin n → AC02Formula m) :
    ∀ fs : List (AC02Formula n), substAC02.substList σ fs = fs.map (substAC02 σ)
  | [] => rfl
  | f :: fs => by simp only [substAC02.substList, List.map_cons, substAC02_substList_eq_map σ fs]

private noncomputable def emitRelAtomCase {sig : List Nat} {k L totalVars d maxSz s₀ fv : Nat}
    (H : PropositionalBijectionRel k L) (A₀ : RelStructure sig (Fin L))
    (inV : Fin L → Fin totalVars)
    (relV : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Fin totalVars)
    (σ : Fin totalVars → AC02Formula ((k + 1) * k))
    (hσ_s : ∀ v, (σ v).size ≤ s₀)
    (hσ_rel : ∀ (r : Fin sig.length) (ys : Fin sig[r] → Fin L),
      σ (relV r ys) = relSubstFormula H.rel A₀.interp r ys)
    (r : Fin sig.length) (args : Fin sig[r] → Fin fv)
    (a_env b_env : Fin fv → Fin L) (b : AC0FregeBuilder (fOntoPhpCNF k) d maxSz)
    (hd : (RelFormula.rel r args).depth + 2 ≤ d)
    (hsz : 2 * s₀ * (RelFormula.rel r args).pwSizeBound L +
      2 * (fv + (RelFormula.rel r args).depth) + 2 * L + 2 * k + 32 ≤ maxSz) :
    DerRes b
      (if A₀.satBool (.rel r args) a_env then
        ⟨envHyps H a_env b_env, [substAC02 σ (pwRelTranslate inV relV (.rel r args) b_env)]⟩
      else ⟨substAC02 σ (pwRelTranslate inV relV (.rel r args) b_env) :: envHyps H a_env b_env, []⟩)
      (relFormulaFregeSteps L k (.rel r args)) := by
  have ⟨henv_nx, henv_d, henv_s⟩ := envHyps_props H a_env b_env
  let a_tup : Fin sig[r] → Fin L := fun j => a_env (args j)
  let b_tup : Fin sig[r] → Fin L := fun j => b_env (args j)
  let R := relSubstFormula H.rel A₀.interp r b_tup
  have hR_eq : substAC02 σ (pwRelTranslate inV relV (.rel r args) b_env) = R := hσ_rel r b_tup
  have hR_nx : R.hasNoXor = true := (relSubstFormula_props H A₀.interp r b_tup).1
  have hR_d : R.depth ≤ 2 := (relSubstFormula_props H A₀.interp r b_tup).2.1
  have hR_s : R.size ≤ s₀ := by have := hσ_s (relV r b_tup); rw [hσ_rel r b_tup] at this; exact this
  let disjOf : Fin (L ^ sig[r]) → AC02Formula ((k + 1) * k) := fun idx =>
    let xs := decodeTuple L idx
    if A₀.interp r xs then .andList ((List.finRange sig[r]).map fun j => H.rel (xs j) (b_tup j)) else .const false
  let disjs := (List.finRange (L ^ sig[r])).map disjOf
  have hdisj_nx : disjs.all AC02Formula.hasNoXor = true := by rw [← allNoXor_eq_all]; exact hR_nx
  have hconj_sz : ∀ xs : Fin sig[r] → Fin L,
      AC02Formula.size.sumSize ((List.finRange sig[r]).map fun j => H.rel (xs j) (b_tup j)) = sig[r] := fun xs => by
    rw [sumSize_le_of_all_one _ (fun _ hφ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ; exact (H.props _ _).2.2),
      List.length_map, List.length_finRange]
  have hconj_dep : ∀ xs : Fin sig[r] → Fin L,
      (AC02Formula.andList ((List.finRange sig[r]).map fun j => H.rel (xs j) (b_tup j))).depth ≤ d := fun xs => by
    change 1 + AC02Formula.depth.maxDepth _ ≤ d
    have := maxDepth_le_of_all ((List.finRange sig[r]).map fun j => H.rel (xs j) (b_tup j)) 0
      (fun _ hψ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; exact Nat.le_of_eq (H.props _ _).2.1)
    omega
  have hsig_of_true : ∀ (xs : Fin sig[r] → Fin L), A₀.interp r xs = true → sig[r] + 1 ≤ s₀ := fun xs hx => by
    let conjs := (List.finRange sig[r]).map fun j => H.rel (xs j) (b_tup j)
    have hm : AC02Formula.andList conjs ∈ disjs := List.mem_map.mpr
      ⟨encodeTuple L xs, List.mem_finRange _, by simp only [disjOf, decodeTuple_encodeTuple, hx, ↓reduceIte]; rfl⟩
    have h1 := list_size_le_sumSize disjs (.andList conjs) hm
    have h2 : (AC02Formula.andList conjs).size = 1 + sig[r] := by
      change 1 + AC02Formula.size.sumSize conjs = 1 + sig[r]; rw [hconj_sz]
    have h3 : R.size = 1 + AC02Formula.size.sumSize disjs := rfl; omega
  dsimp only [RelStructure.satBool, relFormulaFregeSteps]; rw [hR_eq]
  by_cases ha : A₀.interp r a_tup = true
  · have ha' : A₀.interp r (fun j => a_env (args j)) = true := ha; simp only [ha', ↓reduceIte]
    let conjs := (List.finRange sig[r]).map fun j => H.rel (a_tup j) (b_tup j)
    have hsig_le_s0 : sig[r] + 1 ≤ s₀ := hsig_of_true a_tup ha
    have rConjs := emitList (fun j : Fin sig[r] =>
        (⟨envHyps H a_env b_env, [H.rel (a_tup j) (b_tup j)]⟩ : AC0Sequent ((k + 1) * k)))
      2 (List.finRange sig[r]) b fun j _ b' => by
        have hp := H.props (a_tup j) (b_tup j)
        have r1 := pushAx b' (H.rel (a_tup j) (b_tup j)) hp.1
          (seqDepth_le_of_all _ _ d (fun _ h => by simp at h; subst h; omega) (fun _ h => by simp at h; subst h; omega))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
        have r2 := pushStruct r1.builder r1.idx [H.rel (a_tup j) (b_tup j)] [H.rel (a_tup j) (b_tup j)]
          (envHyps H a_env b_env) [H.rel (a_tup j) (b_tup j)] r1.get_eq
          (fun _ hψ => by simp at hψ; subst hψ; exact mem_envHyps H a_env b_env (args j)) (fun _ hψ => hψ)
          henv_nx (by simp [hp.1])
          (seqDepth_le_of_all _ _ d (fun φ hφ => by rw [henv_d φ hφ]; omega) (fun _ h => by simp at h; subst h; omega))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s]; omega)
        exact ⟨r2.builder, r2.idx, monoExt_trans r1.mono r2.mono, r2.get_eq, by rw [r2.len_eq, r1.len_eq]⟩
    have rAnd := pushAndR rConjs.1.1 rConjs.1.2 conjs (envHyps H a_env b_env) []
      (by rw [rConjs.2.2.1, List.length_map]) henv_nx rfl
      (fun q hq => rConjs.2.2.2.1 _ (zip_map_mem (fun j => H.rel (a_tup j) (b_tup j))
        (fun φ => (⟨envHyps H a_env b_env, [φ]⟩ : AC0Sequent ((k + 1) * k))) rConjs.1.2 (List.finRange sig[r]) q hq))
      (seqDepth_le_of_all _ _ d (fun φ hφ => by rw [henv_d φ hφ]; omega)
        (fun _ hφ => by simp at hφ; subst hφ; exact hconj_dep a_tup))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s]
          change fv + ((1 + AC02Formula.size.sumSize conjs) + 0) + 1 ≤ maxSz
          rw [hconj_sz]; dsimp only [RelFormula.pwSizeBound] at hsz; omega)
    let encIdx := encodeTuple L a_tup
    have hget_enc : disjs.getD encIdx.val (.const false) = .andList conjs := by
      rw [finRange_map_getD disjOf (.const false) encIdx]
      simp only [disjOf, encIdx, decodeTuple_encodeTuple, ha, ↓reduceIte]; rfl
    have rOr := pushOrR rAnd.builder rAnd.idx encIdx.val disjs (envHyps H a_env b_env) []
      (by dsimp only [disjs]; rw [List.length_map, List.length_finRange]; exact encIdx.isLt)
      hdisj_nx (by rw [hget_enc]; exact rAnd.get_eq)
      (seqDepth_le_of_all _ _ d (fun φ hφ => by rw [henv_d φ hφ]; omega)
        (fun _ hφ => by simp at hφ; subst hφ; change R.depth ≤ d; omega))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s]
          change fv + (R.size + 0) + 1 ≤ maxSz; dsimp only [RelFormula.pwSizeBound] at hsz; omega)
    exact ⟨rOr.builder, rOr.idx, monoExt_trans rConjs.2.1 (monoExt_trans rAnd.mono rOr.mono), rOr.get_eq,
      by have h1 : rConjs.1.1.steps.length ≤ b.steps.length + sig[r] * 2 := by
           simpa [List.length_finRange] using rConjs.2.2.2.2
         rw [rOr.len_eq, rAnd.len_eq]; omega⟩
  · have ha' : A₀.interp r (fun j => a_env (args j)) ≠ true := ha; simp only [ha']
    have haf : A₀.interp r a_tup = false := Bool.eq_false_iff.mpr ha
    have rBranches := emitList
      (fun idx : Fin (L ^ sig[r]) => (⟨disjOf idx :: envHyps H a_env b_env, []⟩ : AC0Sequent ((k + 1) * k)))
      15 (List.finRange (L ^ sig[r])) b fun idx _ b' => by
        let xs := decodeTuple L idx
        by_cases hix : A₀.interp r xs = true
        · have hex_j : ∃ j : Fin sig[r], xs j ≠ a_tup j := by
            by_contra hall; have heq : xs = a_tup := funext fun j => by by_contra hneq; exact hall ⟨j, hneq⟩
            rw [heq, haf] at hix; cases hix
          let j₀ := Classical.choose hex_j
          let conjs := (List.finRange sig[r]).map fun j => H.rel (xs j) (b_tup j)
          have hsig_le_s0 : sig[r] + 1 ≤ s₀ := hsig_of_true xs hix
          have rInj := H.emitInj (by omega) (by omega) b' (xs j₀) (a_tup j₀) (b_tup j₀) (Classical.choose_spec hex_j)
          have rW := pushStruct rInj.builder rInj.idx [H.rel (xs j₀) (b_tup j₀), H.rel (a_tup j₀) (b_tup j₀)] []
            (H.rel (xs j₀) (b_tup j₀) :: envHyps H a_env b_env) [] rInj.get_eq
            (fun _ hψ => by simp at hψ; rcases hψ with rfl | rfl; exact List.mem_cons_self
                            exact List.mem_cons_of_mem _ (mem_envHyps H a_env b_env (args j₀)))
            (fun _ h => by cases h) (by simp [(H.props _ _).1, henv_nx]) rfl
            (seqDepth_le_of_all _ _ d (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hr; rw [(H.props _ _).2.1]; omega; rw [henv_d φ hr]; omega)
              (fun _ h => by cases h))
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s, (H.props _ _).2.2]; omega)
          have rAndL := pushAndL rW.builder rW.idx j₀.val conjs (envHyps H a_env b_env) []
            (by dsimp only [conjs]; rw [List.length_map, List.length_finRange]; exact j₀.isLt)
            (List.all_eq_true.mpr fun _ hφ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ; exact (H.props _ _).1)
            (by rw [finRange_map_getD (fun j => H.rel (xs j) (b_tup j)) (.const false) j₀]; exact rW.get_eq)
            (seqDepth_le_of_all _ _ d (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hr; exact hconj_dep xs; rw [henv_d φ hr]; omega)
              (fun _ h => by cases h))
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s]
                change (1 + AC02Formula.size.sumSize conjs) + fv + 0 + 1 ≤ maxSz
                rw [hconj_sz]; dsimp only [RelFormula.pwSizeBound] at hsz; omega)
          have hdeq : disjOf idx = .andList conjs := by
            dsimp only [disjOf, xs, conjs]; exact ite_eq_left_of_eq_true _ _ (eq_true hix)
          exact ⟨rAndL.builder, rAndL.idx, monoExt_trans rInj.mono (monoExt_trans rW.mono rAndL.mono),
            by rw [hdeq]; exact rAndL.get_eq, by rw [rAndL.len_eq, rW.len_eq]; have := rInj.len_le; omega⟩
        · have hdeq : disjOf idx = .const false := by
            dsimp only [disjOf, xs]; exact ite_eq_right_of_eq_false _ _ (eq_false hix)
          have r0 := pushConstFalseL b' (by omega)
          have r1 := pushStruct r0.builder r0.idx [.const false] [] (.const false :: envHyps H a_env b_env) [] r0.get_eq
            (fun _ hψ => by simp at hψ; subst hψ; exact List.mem_cons_self) (fun _ h => by cases h)
            (by simp [AC02Formula.hasNoXor, henv_nx]) rfl
            (seqDepth_le_of_all _ _ d (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hr; exact Nat.zero_le d; rw [henv_d φ hr]; omega)
              (fun _ h => by cases h))
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
          exact ⟨r1.builder, r1.idx, monoExt_trans r0.mono r1.mono, by rw [hdeq]; exact r1.get_eq,
            by rw [r1.len_eq, r0.len_eq]; omega⟩
    have rOrL := pushOrL rBranches.1.1 rBranches.1.2 disjs (envHyps H a_env b_env) []
      (by rw [rBranches.2.2.1, List.length_map]) henv_nx rfl
      (fun q hq => rBranches.2.2.2.1 _ (zip_map_mem disjOf
        (fun φ => (⟨φ :: envHyps H a_env b_env, []⟩ : AC0Sequent ((k + 1) * k)))
        rBranches.1.2 (List.finRange (L ^ sig[r])) q hq))
      (seqDepth_le_of_all _ _ d (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr; change R.depth ≤ d; omega; rw [henv_d φ hr]; omega)
        (fun _ h => by cases h))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s]
          change R.size + fv + 0 + 1 ≤ maxSz; dsimp only [RelFormula.pwSizeBound] at hsz; omega)
    exact ⟨rOrL.builder, rOrL.idx, monoExt_trans rBranches.2.1 rOrL.mono, rOrL.get_eq,
      by have h1 : rBranches.1.1.steps.length ≤ b.steps.length + L ^ sig[r] * 15 := by
           simpa [List.length_finRange] using rBranches.2.2.2.2
         rw [rOrL.len_eq]; omega⟩

private theorem subst_pw_props {sig : List Nat} {k L totalVars s₀ fv : Nat}
    (inV : Fin L → Fin totalVars) (relV : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Fin totalVars)
    (σ : Fin totalVars → AC02Formula ((k + 1) * k))
    (hσ_nx : ∀ v, (σ v).hasNoXor = true) (hσ_d : ∀ v, (σ v).depth ≤ 2)
    (hs₀_pos : 1 ≤ s₀) (hσ_s : ∀ v, (σ v).size ≤ s₀)
    (φ : RelFormula sig fv) (env : Fin fv → Fin L) :
    (substAC02 σ (pwRelTranslate inV relV φ env)).hasNoXor = true ∧
    (substAC02 σ (pwRelTranslate inV relV φ env)).depth ≤ φ.depth + 2 ∧
    (substAC02 σ (pwRelTranslate inV relV φ env)).size ≤ s₀ * φ.pwSizeBound L := by
  refine ⟨substAC02_hasNoXor σ hσ_nx _ (pwRelTranslate_hasNoXor _ _ _ _),
    Nat.le_trans (substAC02_depth_le σ 2 hσ_d _) (Nat.add_le_add_right (pwRelTranslate_depth_le _ _ _ _) 2), ?_⟩
  rw [Nat.mul_comm s₀]
  exact Nat.le_trans (substAC02_size_le σ s₀ hs₀_pos hσ_s _)
    (Nat.mul_le_mul_right s₀ (pwRelTranslate_size_le _ _ _ _))

private noncomputable def emitAllCase {sig : List Nat} {k L totalVars d maxSz s₀ fv : Nat}
    (hL : 1 ≤ L) (H : PropositionalBijectionRel k L) (A₀ : RelStructure sig (Fin L))
    (inV : Fin L → Fin totalVars) (relV : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Fin totalVars)
    (σ : Fin totalVars → AC02Formula ((k + 1) * k))
    (hσ_nx : ∀ v, (σ v).hasNoXor = true) (hσ_d : ∀ v, (σ v).depth ≤ 2)
    (hs₀_pos : 1 ≤ s₀) (hσ_s : ∀ v, (σ v).size ≤ s₀)
    (φ : RelFormula sig (fv + 1)) (a_env b_env : Fin fv → Fin L)
    (b : AC0FregeBuilder (fOntoPhpCNF k) d maxSz) (hd : (RelFormula.all φ).depth + 2 ≤ d)
    (hsz : 2 * s₀ * (RelFormula.all φ).pwSizeBound L +
      2 * (fv + (RelFormula.all φ).depth) + 2 * L + 2 * k + 32 ≤ maxSz)
    (recCall : ∀ (a' b' : Fin (fv + 1) → Fin L) (b_in : AC0FregeBuilder (fOntoPhpCNF k) d maxSz),
      φ.depth + 2 ≤ d →
      2 * s₀ * φ.pwSizeBound L + 2 * ((fv + 1) + φ.depth) + 2 * L + 2 * k + 32 ≤ maxSz →
      DerRes b_in (if A₀.satBool φ a' then ⟨envHyps H a' b', [substAC02 σ (pwRelTranslate inV relV φ b')]⟩
        else ⟨substAC02 σ (pwRelTranslate inV relV φ b') :: envHyps H a' b', []⟩) (relFormulaFregeSteps L k φ)) :
    DerRes b (if A₀.satBool (.all φ) a_env then
        ⟨envHyps H a_env b_env, [substAC02 σ (pwRelTranslate inV relV (.all φ) b_env)]⟩
      else ⟨substAC02 σ (pwRelTranslate inV relV (.all φ) b_env) :: envHyps H a_env b_env, []⟩)
      (relFormulaFregeSteps L k (.all φ)) := by
  have ⟨henv_nx, henv_d, henv_s⟩ := envHyps_props H a_env b_env
  have hsub_d : φ.depth + 2 ≤ d := by dsimp only [RelFormula.depth] at hd; omega
  have hpw_le : φ.pwSizeBound L ≤ (RelFormula.all φ).pwSizeBound L := by
    dsimp only [RelFormula.pwSizeBound]; have := Nat.le_mul_of_pos_left (φ.pwSizeBound L) hL; omega
  have hsub_s : 2 * s₀ * φ.pwSizeBound L + 2 * ((fv + 1) + φ.depth) + 2 * L + 2 * k + 32 ≤ maxSz := by
    dsimp only [RelFormula.depth] at hsz; have := Nat.mul_le_mul_left (2 * s₀) hpw_le; omega
  let instOf : Fin L → AC02Formula ((k + 1) * k) := fun y => substAC02 σ (pwRelTranslate inV relV φ (extendEnv b_env y))
  let insts := (List.finRange L).map instOf
  have hsubst_eq : substAC02 σ (pwRelTranslate inV relV (.all φ) b_env) = .andList insts := by
    dsimp only [pwRelTranslate, substAC02, insts, instOf]; rw [substAC02_substList_eq_map, List.map_map]; rfl
  have hinst : ∀ y, (instOf y).hasNoXor = true ∧ (instOf y).depth ≤ φ.depth + 2 ∧
      (instOf y).size ≤ s₀ * φ.pwSizeBound L := fun y =>
    subst_pw_props inV relV σ hσ_nx hσ_d hs₀_pos hσ_s φ (extendEnv b_env y)
  have ⟨hall_nx, hall_d, hall_s⟩ := subst_pw_props inV relV σ hσ_nx hσ_d hs₀_pos hσ_s (.all φ) b_env
  rw [hsubst_eq] at hall_nx hall_d hall_s
  have h2s : 2 * (s₀ * (RelFormula.all φ).pwSizeBound L) = 2 * s₀ * (RelFormula.all φ).pwSizeBound L :=
    (Nat.mul_assoc 2 s₀ _).symm
  dsimp only [RelStructure.satBool, relFormulaFregeSteps]; rw [hsubst_eq]
  by_cases hsat : ((List.finRange L).all fun x => A₀.satBool φ (extendEnv a_env x)) = true
  · simp only [hsat, ↓reduceIte]; have hall_t := List.all_eq_true.mp hsat
    have rY := emitList (fun y : Fin L => (⟨envHyps H a_env b_env, [instOf y]⟩ : AC0Sequent ((k + 1) * k)))
      (2 * (k + 1) + 12 + L * (relFormulaFregeSteps L k φ + 4)) (List.finRange L) b fun y _ b' =>
        (emitCutOr (relFormulaFregeSteps L k φ + 4) (by omega) (List.finRange L) (fun x => H.rel x y)
          (fun x _ => H.props x y) b' (H.emitSurj (by omega) (by omega) b' y)
          (envHyps H a_env b_env) [instOf y] henv_nx (by simp [(hinst y).1])
          (fun ψ hψ => by rw [henv_d ψ hψ]; omega) (fun _ h => by simp at h; subst h; have := (hinst y).2.1; omega)
          (by rw [List.length_finRange, henv_s]; dsimp only [AC02Formula.size.sumSize]
              have := (hinst y).2.2; have := Nat.mul_le_mul_left s₀ hpw_le; omega)
          fun x _ b'' => by
            have rSub := recCall (extendEnv a_env x) (extendEnv b_env y) b'' hsub_d hsub_s
            simp only [hall_t x (List.mem_finRange x), ↓reduceIte] at rSub
            have rW := pushStruct rSub.builder rSub.idx
              (envHyps H (extendEnv a_env x) (extendEnv b_env y)) [instOf y]
              (H.rel x y :: envHyps H a_env b_env) [instOf y] rSub.get_eq
              (envHyps_extend_subset H a_env b_env x y).1 (fun _ h => h)
              (by simp [(H.props x y).1, henv_nx]) (by simp [(hinst y).1])
              (seqDepth_le_of_all _ _ d (fun ψ hψ => by
                rcases List.mem_cons.mp hψ with rfl | hr; rw [(H.props x y).2.1]; omega; rw [henv_d ψ hr]; omega)
                (fun _ h => by simp at h; subst h; have := (hinst y).2.1; omega))
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s, (H.props x y).2.2]
                  have := (hinst y).2.2; have := Nat.mul_le_mul_left s₀ hpw_le; omega)
            exact ⟨rW.builder, rW.idx, monoExt_trans rSub.mono rW.mono, rW.get_eq,
              by rw [rW.len_eq]; have := rSub.len_le; omega⟩).weaken (by rw [List.length_finRange]; omega)
    have rAnd := pushAndR rY.1.1 rY.1.2 insts (envHyps H a_env b_env) []
      (by rw [rY.2.2.1, List.length_map]) henv_nx rfl
      (fun q hq => rY.2.2.2.1 _ (zip_map_mem instOf
        (fun φ => (⟨envHyps H a_env b_env, [φ]⟩ : AC0Sequent ((k + 1) * k))) rY.1.2 (List.finRange L) q hq))
      (seqDepth_le_of_all _ _ d (fun ψ hψ => by rw [henv_d ψ hψ]; omega) (fun _ h => by simp at h; subst h; omega))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s]; omega)
    exact ⟨rAnd.builder, rAnd.idx, monoExt_trans rY.2.1 rAnd.mono, rAnd.get_eq,
      by have : rY.1.1.steps.length ≤
            b.steps.length + L * (2 * (k + 1) + 12 + L * (relFormulaFregeSteps L k φ + 4)) := by
           simpa [List.length_finRange] using rY.2.2.2.2
         rw [rAnd.len_eq]; omega⟩
  · simp only [hsat]
    have hex_f : ∃ x : Fin L, A₀.satBool φ (extendEnv a_env x) = false := by
      by_contra hall; exact hsat (List.all_eq_true.mpr fun x _ => by
        cases h : A₀.satBool φ (extendEnv a_env x) with | true => rfl | false => exact False.elim (hall ⟨x, h⟩))
    let x₀ := Classical.choose hex_f
    have hx0 : A₀.satBool φ (extendEnv a_env x₀) = false := Classical.choose_spec hex_f
    exact (emitCutOr (relFormulaFregeSteps L k φ + 4) (by omega) (List.finRange L) (fun y => H.rel x₀ y)
      (fun y _ => H.props x₀ y) b (H.emitTot (by omega) (by omega) b x₀)
      (.andList insts :: envHyps H a_env b_env) [] (by simp [hall_nx, henv_nx]) rfl
      (fun ψ hψ => by rcases List.mem_cons.mp hψ with rfl | hr; omega; rw [henv_d ψ hr]; omega)
      (fun _ h => by cases h) (by rw [List.length_finRange]; dsimp only [AC02Formula.size.sumSize]; rw [henv_s]; omega)
      fun y _ b' => by
        have rSub := recCall (extendEnv a_env x₀) (extendEnv b_env y) b' hsub_d hsub_s
        simp only [hx0, Bool.false_eq_true, ↓reduceIte] at rSub
        have rW1 := pushStruct rSub.builder rSub.idx
          (instOf y :: envHyps H (extendEnv a_env x₀) (extendEnv b_env y)) []
          (instOf y :: H.rel x₀ y :: envHyps H a_env b_env) [] rSub.get_eq
          (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hr; exact List.mem_cons_self
            exact List.mem_cons_of_mem _ ((envHyps_extend_subset H a_env b_env x₀ y).1 ψ hr))
          (fun _ h => by cases h) (by simp [(hinst y).1, (H.props x₀ y).1, henv_nx]) rfl
          (seqDepth_le_of_all _ _ d (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hr; have := (hinst y).2.1; omega
            rcases List.mem_cons.mp hr with rfl | hr2; rw [(H.props x₀ y).2.1]; omega; rw [henv_d ψ hr2]; omega)
            (fun _ h => by cases h))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s, (H.props x₀ y).2.2]
              have := (hinst y).2.2; have := Nat.mul_le_mul_left s₀ hpw_le; omega)
        have rAndL := pushAndL rW1.builder rW1.idx y.val insts (H.rel x₀ y :: envHyps H a_env b_env) []
          (by dsimp only [insts]; rw [List.length_map, List.length_finRange]; exact y.isLt)
          (List.all_eq_true.mpr fun _ h => by obtain ⟨y', _, rfl⟩ := List.mem_map.mp h; exact (hinst y').1)
          (by rw [finRange_map_getD instOf (.const false) y]; exact rW1.get_eq)
          (seqDepth_le_of_all _ _ d (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hr; omega
            rcases List.mem_cons.mp hr with rfl | hr2; rw [(H.props x₀ y).2.1]; omega; rw [henv_d ψ hr2]; omega)
            (fun _ h => by cases h))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s, (H.props x₀ y).2.2]; omega)
        have rW2 := pushStruct rAndL.builder rAndL.idx
          (.andList insts :: H.rel x₀ y :: envHyps H a_env b_env) []
          (H.rel x₀ y :: .andList insts :: envHyps H a_env b_env) [] rAndL.get_eq
          (fun _ h => by simp at h ⊢; tauto) (fun _ h => by cases h) (by simp [(H.props x₀ y).1, hall_nx, henv_nx]) rfl
          (seqDepth_le_of_all _ _ d (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hr; rw [(H.props x₀ y).2.1]; omega
            rcases List.mem_cons.mp hr with rfl | hr2; omega; rw [henv_d ψ hr2]; omega) (fun _ h => by cases h))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s, (H.props x₀ y).2.2]; omega)
        exact ⟨rW2.builder, rW2.idx,
          monoExt_trans rSub.mono (monoExt_trans rW1.mono (monoExt_trans rAndL.mono rW2.mono)),
          rW2.get_eq, by rw [rW2.len_eq, rAndL.len_eq, rW1.len_eq]; have := rSub.len_le; omega⟩).weaken (by
      rw [List.length_finRange]
      have := Nat.le_mul_of_pos_left (2 * (k + 1) + 12 + L * (relFormulaFregeSteps L k φ + 4)) hL; omega)

private noncomputable def emitExCase {sig : List Nat} {k L totalVars d maxSz s₀ fv : Nat}
    (hL : 1 ≤ L) (H : PropositionalBijectionRel k L) (A₀ : RelStructure sig (Fin L))
    (inV : Fin L → Fin totalVars) (relV : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Fin totalVars)
    (σ : Fin totalVars → AC02Formula ((k + 1) * k))
    (hσ_nx : ∀ v, (σ v).hasNoXor = true) (hσ_d : ∀ v, (σ v).depth ≤ 2)
    (hs₀_pos : 1 ≤ s₀) (hσ_s : ∀ v, (σ v).size ≤ s₀)
    (φ : RelFormula sig (fv + 1)) (a_env b_env : Fin fv → Fin L)
    (b : AC0FregeBuilder (fOntoPhpCNF k) d maxSz) (hd : (RelFormula.ex φ).depth + 2 ≤ d)
    (hsz : 2 * s₀ * (RelFormula.ex φ).pwSizeBound L +
      2 * (fv + (RelFormula.ex φ).depth) + 2 * L + 2 * k + 32 ≤ maxSz)
    (recCall : ∀ (a' b' : Fin (fv + 1) → Fin L) (b_in : AC0FregeBuilder (fOntoPhpCNF k) d maxSz),
      φ.depth + 2 ≤ d →
      2 * s₀ * φ.pwSizeBound L + 2 * ((fv + 1) + φ.depth) + 2 * L + 2 * k + 32 ≤ maxSz →
      DerRes b_in (if A₀.satBool φ a' then ⟨envHyps H a' b', [substAC02 σ (pwRelTranslate inV relV φ b')]⟩
        else ⟨substAC02 σ (pwRelTranslate inV relV φ b') :: envHyps H a' b', []⟩) (relFormulaFregeSteps L k φ)) :
    DerRes b (if A₀.satBool (.ex φ) a_env then
        ⟨envHyps H a_env b_env, [substAC02 σ (pwRelTranslate inV relV (.ex φ) b_env)]⟩
      else ⟨substAC02 σ (pwRelTranslate inV relV (.ex φ) b_env) :: envHyps H a_env b_env, []⟩)
      (relFormulaFregeSteps L k (.ex φ)) := by
  have ⟨henv_nx, henv_d, henv_s⟩ := envHyps_props H a_env b_env
  have hsub_d : φ.depth + 2 ≤ d := by dsimp only [RelFormula.depth] at hd; omega
  have hpw_le : φ.pwSizeBound L ≤ (RelFormula.ex φ).pwSizeBound L := by
    dsimp only [RelFormula.pwSizeBound]; have := Nat.le_mul_of_pos_left (φ.pwSizeBound L) hL; omega
  have hsub_s : 2 * s₀ * φ.pwSizeBound L + 2 * ((fv + 1) + φ.depth) + 2 * L + 2 * k + 32 ≤ maxSz := by
    dsimp only [RelFormula.depth] at hsz; have := Nat.mul_le_mul_left (2 * s₀) hpw_le; omega
  let instOf : Fin L → AC02Formula ((k + 1) * k) := fun y => substAC02 σ (pwRelTranslate inV relV φ (extendEnv b_env y))
  let insts := (List.finRange L).map instOf
  have hsubst_eq : substAC02 σ (pwRelTranslate inV relV (.ex φ) b_env) = .orList insts := by
    dsimp only [pwRelTranslate, substAC02, insts, instOf]; rw [substAC02_substList_eq_map, List.map_map]; rfl
  have hinst : ∀ y, (instOf y).hasNoXor = true ∧ (instOf y).depth ≤ φ.depth + 2 ∧
      (instOf y).size ≤ s₀ * φ.pwSizeBound L := fun y =>
    subst_pw_props inV relV σ hσ_nx hσ_d hs₀_pos hσ_s φ (extendEnv b_env y)
  have ⟨hex_nx, hex_d, hex_s⟩ := subst_pw_props inV relV σ hσ_nx hσ_d hs₀_pos hσ_s (.ex φ) b_env
  rw [hsubst_eq] at hex_nx hex_d hex_s
  have h2s : 2 * (s₀ * (RelFormula.ex φ).pwSizeBound L) = 2 * s₀ * (RelFormula.ex φ).pwSizeBound L :=
    (Nat.mul_assoc 2 s₀ _).symm
  dsimp only [RelStructure.satBool, relFormulaFregeSteps]; rw [hsubst_eq]
  by_cases hsat : ((List.finRange L).any fun x => A₀.satBool φ (extendEnv a_env x)) = true
  · simp only [hsat, ↓reduceIte]
    have hex_t : ∃ x : Fin L, A₀.satBool φ (extendEnv a_env x) = true := by
      obtain ⟨x, _, hx⟩ := List.any_eq_true.mp hsat; exact ⟨x, hx⟩
    let x₀ := Classical.choose hex_t
    have hx0 : A₀.satBool φ (extendEnv a_env x₀) = true := Classical.choose_spec hex_t
    exact (emitCutOr (relFormulaFregeSteps L k φ + 4) (by omega) (List.finRange L) (fun y => H.rel x₀ y)
      (fun y _ => H.props x₀ y) b (H.emitTot (by omega) (by omega) b x₀)
      (envHyps H a_env b_env) [.orList insts] henv_nx (by simp [hex_nx])
      (fun ψ hψ => by rw [henv_d ψ hψ]; omega) (fun _ h => by simp at h; subst h; omega)
      (by rw [List.length_finRange, henv_s]; dsimp only [AC02Formula.size.sumSize]; omega)
      fun y _ b' => by
        have rSub := recCall (extendEnv a_env x₀) (extendEnv b_env y) b' hsub_d hsub_s
        simp only [hx0, ↓reduceIte] at rSub
        have rW := pushStruct rSub.builder rSub.idx
          (envHyps H (extendEnv a_env x₀) (extendEnv b_env y)) [instOf y]
          (H.rel x₀ y :: envHyps H a_env b_env) [instOf y] rSub.get_eq
          (envHyps_extend_subset H a_env b_env x₀ y).1 (fun _ h => h)
          (by simp [(H.props x₀ y).1, henv_nx]) (by simp [(hinst y).1])
          (seqDepth_le_of_all _ _ d (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hr; rw [(H.props x₀ y).2.1]; omega; rw [henv_d ψ hr]; omega)
            (fun _ h => by simp at h; subst h; have := (hinst y).2.1; omega))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s, (H.props x₀ y).2.2]
              have := (hinst y).2.2; have := Nat.mul_le_mul_left s₀ hpw_le; omega)
        have rOrR := pushOrR rW.builder rW.idx y.val insts (H.rel x₀ y :: envHyps H a_env b_env) []
          (by dsimp only [insts]; rw [List.length_map, List.length_finRange]; exact y.isLt)
          (List.all_eq_true.mpr fun _ h => by obtain ⟨y', _, rfl⟩ := List.mem_map.mp h; exact (hinst y').1)
          (by rw [finRange_map_getD instOf (.const false) y]; exact rW.get_eq)
          (seqDepth_le_of_all _ _ d (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hr; rw [(H.props x₀ y).2.1]; omega; rw [henv_d ψ hr]; omega)
            (fun _ h => by simp at h; subst h; omega))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s, (H.props x₀ y).2.2]; omega)
        exact ⟨rOrR.builder, rOrR.idx, monoExt_trans rSub.mono (monoExt_trans rW.mono rOrR.mono), rOrR.get_eq,
          by rw [rOrR.len_eq, rW.len_eq]; have := rSub.len_le; omega⟩).weaken (by
      rw [List.length_finRange]
      have := Nat.le_mul_of_pos_left (2 * (k + 1) + 12 + L * (relFormulaFregeSteps L k φ + 4)) hL; omega)
  · simp only [hsat]
    have hall_f : ∀ x : Fin L, A₀.satBool φ (extendEnv a_env x) = false := fun x => by
      cases h : A₀.satBool φ (extendEnv a_env x) with
      | false => rfl | true => exact False.elim (hsat (List.any_eq_true.mpr ⟨x, List.mem_finRange x, h⟩))
    have rY := emitList (fun y : Fin L => (⟨instOf y :: envHyps H a_env b_env, []⟩ : AC0Sequent ((k + 1) * k)))
      (2 * (k + 1) + 12 + L * (relFormulaFregeSteps L k φ + 4)) (List.finRange L) b fun y _ b' =>
        (emitCutOr (relFormulaFregeSteps L k φ + 4) (by omega) (List.finRange L) (fun x => H.rel x y)
          (fun x _ => H.props x y) b' (H.emitSurj (by omega) (by omega) b' y)
          (instOf y :: envHyps H a_env b_env) [] (by simp [(hinst y).1, henv_nx]) rfl
          (fun ψ h => by rcases List.mem_cons.mp h with rfl | hr; have := (hinst y).2.1; omega; rw [henv_d ψ hr]; omega)
          (fun _ h => by cases h)
          (by rw [List.length_finRange]; dsimp only [AC02Formula.size.sumSize]; rw [henv_s]
              have := (hinst y).2.2; have := Nat.mul_le_mul_left s₀ hpw_le; omega)
          fun x _ b'' => by
            have rSub := recCall (extendEnv a_env x) (extendEnv b_env y) b'' hsub_d hsub_s
            simp only [hall_f x, Bool.false_eq_true, ↓reduceIte] at rSub
            have rW := pushStruct rSub.builder rSub.idx
              (instOf y :: envHyps H (extendEnv a_env x) (extendEnv b_env y)) []
              (H.rel x y :: instOf y :: envHyps H a_env b_env) [] rSub.get_eq
              (fun ψ hψ => by
                rcases List.mem_cons.mp hψ with rfl | hr; exact List.mem_cons_of_mem _ List.mem_cons_self
                rcases List.mem_cons.mp ((envHyps_extend_subset H a_env b_env x y).1 ψ hr) with rfl | hr2
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr2))
              (fun _ h => by cases h) (by simp [(H.props x y).1, (hinst y).1, henv_nx]) rfl
              (seqDepth_le_of_all _ _ d (fun ψ hψ => by
                rcases List.mem_cons.mp hψ with rfl | hr; rw [(H.props x y).2.1]; omega
                rcases List.mem_cons.mp hr with rfl | hr2; have := (hinst y).2.1; omega; rw [henv_d ψ hr2]; omega)
                (fun _ h => by cases h))
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s, (H.props x y).2.2]
                  have := (hinst y).2.2; have := Nat.mul_le_mul_left s₀ hpw_le; omega)
            exact ⟨rW.builder, rW.idx, monoExt_trans rSub.mono rW.mono, rW.get_eq,
              by rw [rW.len_eq]; have := rSub.len_le; omega⟩).weaken (by rw [List.length_finRange]; omega)
    have rOr := pushOrL rY.1.1 rY.1.2 insts (envHyps H a_env b_env) []
      (by rw [rY.2.2.1, List.length_map]) henv_nx rfl
      (fun q hq => rY.2.2.2.1 _ (zip_map_mem instOf
        (fun φ => (⟨φ :: envHyps H a_env b_env, []⟩ : AC0Sequent ((k + 1) * k))) rY.1.2 (List.finRange L) q hq))
      (seqDepth_le_of_all _ _ d (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hr; omega; rw [henv_d ψ hr]; omega) (fun _ h => by cases h))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [henv_s]; omega)
    exact ⟨rOr.builder, rOr.idx, monoExt_trans rY.2.1 rOr.mono, rOr.get_eq,
      by have : rY.1.1.steps.length ≤
            b.steps.length + L * (2 * (k + 1) + 12 + L * (relFormulaFregeSteps L k φ + 4)) := by
           simpa [List.length_finRange] using rY.2.2.2.2
         rw [rOr.len_eq]; omega⟩


private def emitConstRule {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (Γ Δ : List (AC02Formula m))
    (hΓ_nx : Γ.all AC02Formula.hasNoXor = true) (hΔ_nx : Δ.all AC02Formula.hasNoXor = true)
    (hΓ_d : ∀ φ ∈ Γ, φ.depth ≤ d) (hΔ_d : ∀ φ ∈ Δ, φ.depth ≤ d)
    (hsz : AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ maxSz) (h2 : 2 ≤ maxSz)
    (h : AC02Formula.const true ∈ Δ ∨ AC02Formula.const false ∈ Γ) : DerRes b ⟨Γ, Δ⟩ 2 := by
  by_cases ht : AC02Formula.const true ∈ Δ
  · have r0 := pushConstTrueR b h2
    have r1 := pushStruct r0.builder r0.idx [] [.const true] Γ Δ r0.get_eq (fun _ h => by cases h)
      (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact ht) hΓ_nx hΔ_nx
      (seqDepth_le_of_all Γ Δ d hΓ_d hΔ_d) (by dsimp only [AC0Sequent.size]; omega)
    exact ⟨r1.builder, r1.idx, monoExt_trans r0.mono r1.mono, r1.get_eq, by rw [r1.len_eq, r0.len_eq]⟩
  · have hf : AC02Formula.const false ∈ Γ := h.resolve_left ht
    have r0 := pushConstFalseL b h2
    have r1 := pushStruct r0.builder r0.idx [.const false] [] Γ Δ r0.get_eq
      (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact hf) (fun _ h => by cases h)
      hΓ_nx hΔ_nx (seqDepth_le_of_all Γ Δ d hΓ_d hΔ_d) (by dsimp only [AC0Sequent.size]; omega)
    exact ⟨r1.builder, r1.idx, monoExt_trans r0.mono r1.mono, r1.get_eq, by rw [r1.len_eq, r0.len_eq]⟩

private noncomputable def emitBinCase {sig : List Nat} {k L totalVars d maxSz s₀ fv : Nat}
    (isConj : Bool) (H : PropositionalBijectionRel k L) (A₀ : RelStructure sig (Fin L))
    (inV : Fin L → Fin totalVars) (relV : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Fin totalVars)
    (σ : Fin totalVars → AC02Formula ((k + 1) * k))
    (hσ_nx : ∀ v, (σ v).hasNoXor = true) (hσ_d : ∀ v, (σ v).depth ≤ 2)
    (hs₀_pos : 1 ≤ s₀) (hσ_s : ∀ v, (σ v).size ≤ s₀)
    (φ ψ : RelFormula sig fv) (a_env b_env : Fin fv → Fin L)
    (b : AC0FregeBuilder (fOntoPhpCNF k) d maxSz)
    (hd : (if isConj then RelFormula.conj φ ψ else RelFormula.disj φ ψ).depth + 2 ≤ d)
    (hsz : 2 * s₀ * (if isConj then RelFormula.conj φ ψ else RelFormula.disj φ ψ).pwSizeBound L +
      2 * (fv + (if isConj then RelFormula.conj φ ψ else RelFormula.disj φ ψ).depth) + 2 * L + 2 * k + 32 ≤ maxSz)
    (rec1 : ∀ b_in : AC0FregeBuilder (fOntoPhpCNF k) d maxSz,
      DerRes b_in (if A₀.satBool φ a_env then ⟨envHyps H a_env b_env, [substAC02 σ (pwRelTranslate inV relV φ b_env)]⟩
        else ⟨substAC02 σ (pwRelTranslate inV relV φ b_env) :: envHyps H a_env b_env, []⟩) (relFormulaFregeSteps L k φ))
    (rec2 : ∀ b_in : AC0FregeBuilder (fOntoPhpCNF k) d maxSz,
      DerRes b_in (if A₀.satBool ψ a_env then ⟨envHyps H a_env b_env, [substAC02 σ (pwRelTranslate inV relV ψ b_env)]⟩
        else ⟨substAC02 σ (pwRelTranslate inV relV ψ b_env) :: envHyps H a_env b_env, []⟩)
        (relFormulaFregeSteps L k ψ)) :
    DerRes b
      (if A₀.satBool (if isConj then .conj φ ψ else .disj φ ψ) a_env then
        ⟨envHyps H a_env b_env, [substAC02 σ (pwRelTranslate inV relV (if isConj then .conj φ ψ else .disj φ ψ) b_env)]⟩
      else ⟨substAC02 σ (pwRelTranslate inV relV (if isConj then .conj φ ψ else .disj φ ψ) b_env) ::
          envHyps H a_env b_env, []⟩)
      (relFormulaFregeSteps L k (if isConj then .conj φ ψ else .disj φ ψ)) := by
  have ⟨henv_nx, henv_d, henv_s⟩ := envHyps_props H a_env b_env
  let P := substAC02 σ (pwRelTranslate inV relV φ b_env); let Q := substAC02 σ (pwRelTranslate inV relV ψ b_env)
  have hP : P.hasNoXor = true ∧ P.depth ≤ φ.depth + 2 ∧ P.size ≤ s₀ * φ.pwSizeBound L :=
    subst_pw_props inV relV σ hσ_nx hσ_d hs₀_pos hσ_s φ b_env
  have hQ : Q.hasNoXor = true ∧ Q.depth ≤ ψ.depth + 2 ∧ Q.size ≤ s₀ * ψ.pwSizeBound L :=
    subst_pw_props inV relV σ hσ_nx hσ_d hs₀_pos hσ_s ψ b_env
  have ⟨hP_nx, hP_d, hP_s⟩ := hP; have ⟨hQ_nx, hQ_d, hQ_s⟩ := hQ
  have hPQ_s : 1 + P.size + Q.size ≤ s₀ * (1 + φ.pwSizeBound L + ψ.pwSizeBound L) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  have h2s : 2 * (s₀ * (1 + φ.pwSizeBound L + ψ.pwSizeBound L)) =
      2 * s₀ * (1 + φ.pwSizeBound L + ψ.pwSizeBound L) := (Nat.mul_assoc 2 s₀ _).symm
  cases isConj with
  | true =>
    simp only [↓reduceIte, RelFormula.depth, RelFormula.pwSizeBound] at hd hsz
    simp only [↓reduceIte, RelStructure.satBool, pwRelTranslate, substAC02, substAC02.substList, relFormulaFregeSteps]
    have hD : (AC02Formula.andList [P, Q]).depth ≤ d := by change 1 + max P.depth (max Q.depth 0) ≤ d; omega
    by_cases h1 : A₀.satBool φ a_env = true
    · by_cases h2 : A₀.satBool ψ a_env = true
      · simp only [h1, h2, Bool.and_self, ↓reduceIte]
        have r1 := rec1 b; simp only [h1, ↓reduceIte] at r1
        have r2 := rec2 r1.builder; simp only [h2, ↓reduceIte] at r2
        have rA := pushAndR r2.builder [r1.idx, r2.idx] [P, Q] (envHyps H a_env b_env) [] rfl henv_nx rfl
          (fun q hq => by simp at hq; rcases hq with rfl | rfl; exact r2.mono _ _ r1.get_eq; exact r2.get_eq)
          (seqDepth_le_of_all _ _ d (fun χ hχ => by rw [henv_d χ hχ]; omega)
            (fun _ h => by simp at h; subst h; exact hD))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
        exact ⟨rA.builder, rA.idx, monoExt_trans r1.mono (monoExt_trans r2.mono rA.mono), rA.get_eq,
          by rw [rA.len_eq]; have := r1.len_le; have := r2.len_le; omega⟩
      · have h2f : A₀.satBool ψ a_env = false := Bool.eq_false_iff.mpr h2
        simp only [h1, h2f, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        have r2 := rec2 b; simp only [h2f, Bool.false_eq_true, ↓reduceIte] at r2
        have rA := pushAndL r2.builder r2.idx 1 [P, Q] (envHyps H a_env b_env) [] (by simp) (by simp [hP_nx, hQ_nx])
          r2.get_eq (seqDepth_le_of_all _ _ d (fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hr; exact hD; rw [henv_d χ hr]; omega) (fun _ h => by cases h))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
        exact ⟨rA.builder, rA.idx, monoExt_trans r2.mono rA.mono, rA.get_eq,
          by rw [rA.len_eq]; have := r2.len_le; omega⟩
    · have h1f : A₀.satBool φ a_env = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have r1 := rec1 b; simp only [h1f, Bool.false_eq_true, ↓reduceIte] at r1
      have rA := pushAndL r1.builder r1.idx 0 [P, Q] (envHyps H a_env b_env) [] (by simp) (by simp [hP_nx, hQ_nx])
        r1.get_eq (seqDepth_le_of_all _ _ d (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hr; exact hD; rw [henv_d χ hr]; omega) (fun _ h => by cases h))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
      exact ⟨rA.builder, rA.idx, monoExt_trans r1.mono rA.mono, rA.get_eq, by rw [rA.len_eq]; have := r1.len_le; omega⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, RelFormula.depth, RelFormula.pwSizeBound] at hd hsz
    simp only [Bool.false_eq_true, ↓reduceIte, RelStructure.satBool, pwRelTranslate, substAC02,
      substAC02.substList, relFormulaFregeSteps]
    have hD : (AC02Formula.orList [P, Q]).depth ≤ d := by change 1 + max P.depth (max Q.depth 0) ≤ d; omega
    by_cases h1 : A₀.satBool φ a_env = true
    · simp only [h1, Bool.true_or, ↓reduceIte]
      have r1 := rec1 b; simp only [h1, ↓reduceIte] at r1
      have rO := pushOrR r1.builder r1.idx 0 [P, Q] (envHyps H a_env b_env) [] (by simp) (by simp [hP_nx, hQ_nx])
        r1.get_eq (seqDepth_le_of_all _ _ d (fun χ hχ => by rw [henv_d χ hχ]; omega)
          (fun _ h => by simp at h; subst h; exact hD))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
      exact ⟨rO.builder, rO.idx, monoExt_trans r1.mono rO.mono, rO.get_eq, by rw [rO.len_eq]; have := r1.len_le; omega⟩
    · have h1f : A₀.satBool φ a_env = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : A₀.satBool ψ a_env = true
      · simp only [h1f, h2, Bool.false_or, ↓reduceIte]
        have r2 := rec2 b; simp only [h2, ↓reduceIte] at r2
        have rO := pushOrR r2.builder r2.idx 1 [P, Q] (envHyps H a_env b_env) [] (by simp) (by simp [hP_nx, hQ_nx])
          r2.get_eq (seqDepth_le_of_all _ _ d (fun χ hχ => by rw [henv_d χ hχ]; omega)
            (fun _ h => by simp at h; subst h; exact hD))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
        exact ⟨rO.builder, rO.idx, monoExt_trans r2.mono rO.mono, rO.get_eq,
          by rw [rO.len_eq]; have := r2.len_le; omega⟩
      · have h2f : A₀.satBool ψ a_env = false := Bool.eq_false_iff.mpr h2
        simp only [h1f, h2f, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        have r1 := rec1 b; simp only [h1f, Bool.false_eq_true, ↓reduceIte] at r1
        have r2 := rec2 r1.builder; simp only [h2f, Bool.false_eq_true, ↓reduceIte] at r2
        have rO := pushOrL r2.builder [r1.idx, r2.idx] [P, Q] (envHyps H a_env b_env) [] rfl henv_nx rfl
          (fun q hq => by simp at hq; rcases hq with rfl | rfl; exact r2.mono _ _ r1.get_eq; exact r2.get_eq)
          (seqDepth_le_of_all _ _ d (fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hr; exact hD; rw [henv_d χ hr]; omega) (fun _ h => by cases h))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
        exact ⟨rO.builder, rO.idx, monoExt_trans r1.mono (monoExt_trans r2.mono rO.mono), rO.get_eq,
          by rw [rO.len_eq]; have := r1.len_le; have := r2.len_le; omega⟩

/-- **Frege-Internalized Lemma 3 (`ac0Frege_relFormula_bijection_invariance`):**
By structural induction on `φ : RelFormula sig fv`, derives inside `AC0FregeBuilder (fOntoPhpCNF k)`
that `H(a_0, b_0), ..., H(a_{fv-1}, b_{fv-1}) ⇒ substAC02 σ (pwRelTranslate inV relV φ b_env)` when
`A₀.satBool φ a_env = true`, and `substAC02 σ (pwRelTranslate ...), H(a_0, b_0), ... ⇒` when
`A₀.satBool φ a_env = false`, in constant depth `φ.depth + 2` and `≤ relFormulaFregeSteps L k φ` steps. -/
noncomputable def ac0Frege_relFormula_bijection_invariance {sig : List Nat} {k L totalVars d maxSz s₀ : Nat}
    (hL : 1 ≤ L) (H : PropositionalBijectionRel k L)
    (A₀ : RelStructure sig (Fin L)) (α_row : Fin L → Bool)
    (hbound : ∀ x y : Fin L, A₀.input x ≠ α_row y → H.rel x y = .const false)
    (inV : Fin L → Fin totalVars)
    (relV : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Fin totalVars)
    (σ : Fin totalVars → AC02Formula ((k + 1) * k))
    (hσ_nx : ∀ v, (σ v).hasNoXor = true) (hσ_d : ∀ v, (σ v).depth ≤ 2)
    (hs₀_pos : 1 ≤ s₀) (hσ_s : ∀ v, (σ v).size ≤ s₀)
    (hσ_in : ∀ y : Fin L, σ (inV y) = .const (α_row y))
    (hσ_rel : ∀ (r : Fin sig.length) (ys : Fin sig[r] → Fin L),
      σ (relV r ys) = relSubstFormula H.rel A₀.interp r ys) :
    ∀ {fv : Nat} (φ : RelFormula sig fv) (a_env b_env : Fin fv → Fin L)
      (b : AC0FregeBuilder (fOntoPhpCNF k) d maxSz),
      φ.depth + 2 ≤ d →
      2 * s₀ * φ.pwSizeBound L + 2 * (fv + φ.depth) + 2 * L + 2 * k + 32 ≤ maxSz →
      DerRes b
        (if A₀.satBool φ a_env then
          ⟨envHyps H a_env b_env, [substAC02 σ (pwRelTranslate inV relV φ b_env)]⟩
        else ⟨substAC02 σ (pwRelTranslate inV relV φ b_env) :: envHyps H a_env b_env, []⟩)
        (relFormulaFregeSteps L k φ)
  | fv, .eq u v, a_env, b_env, b, hd, hsz => by
    have ⟨henv_nx, henv_d, henv_s⟩ := envHyps_props H a_env b_env
    dsimp only [RelStructure.satBool, pwRelTranslate, substAC02, relFormulaFregeSteps]
    by_cases ha : a_env u = a_env v <;> by_cases hb : b_env u = b_env v
    · simp only [ha, hb, decide_true, ↓reduceIte]
      exact (emitConstRule b (envHyps H a_env b_env) [.const true] henv_nx rfl
        (fun φ hφ => by rw [henv_d φ hφ]; omega) (fun _ h => by simp at h; subst h; exact Nat.zero_le d)
        (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega) (by omega)
        (Or.inl List.mem_cons_self)).weaken (by omega)
    · simp only [ha, hb, decide_true, decide_false, ↓reduceIte]
      have r0 := H.emitFunc (by omega) (by omega) b (a_env u) (b_env u) (b_env v) hb
      have r1 := pushStruct r0.builder r0.idx [H.rel (a_env u) (b_env u), H.rel (a_env u) (b_env v)] []
        (envHyps H a_env b_env) [.const false] r0.get_eq
        (fun _ hψ => by simp at hψ; rcases hψ with rfl | rfl; exact mem_envHyps H a_env b_env u
                        rw [ha]; exact mem_envHyps H a_env b_env v) (fun _ h => by cases h) henv_nx rfl
        (seqDepth_le_of_all _ _ d (fun φ hφ => by rw [henv_d φ hφ]; omega)
          (fun _ h => by simp at h; subst h; exact Nat.zero_le d))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
      exact ⟨r1.builder, r1.idx, monoExt_trans r0.mono r1.mono, r1.get_eq, by rw [r1.len_eq]; have := r0.len_le; omega⟩
    · simp only [ha, hb, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      have r0 := H.emitInj (by omega) (by omega) b (a_env u) (a_env v) (b_env u) ha
      have r1 := pushStruct r0.builder r0.idx [H.rel (a_env u) (b_env u), H.rel (a_env v) (b_env u)] []
        (.const true :: envHyps H a_env b_env) [] r0.get_eq
        (fun _ hψ => by simp at hψ; rcases hψ with rfl | rfl; exact List.mem_cons_of_mem _ (mem_envHyps H a_env b_env u)
                        rw [hb]; exact List.mem_cons_of_mem _ (mem_envHyps H a_env b_env v))
        (fun _ h => by cases h) (by simp [AC02Formula.hasNoXor, henv_nx]) rfl
        (seqDepth_le_of_all _ _ d (fun φ h => by
          rcases List.mem_cons.mp h with rfl | hr; exact Nat.zero_le d; rw [henv_d φ hr]; omega)
          (fun _ h => by cases h))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
      exact ⟨r1.builder, r1.idx, monoExt_trans r0.mono r1.mono, r1.get_eq, by rw [r1.len_eq]; have := r0.len_le; omega⟩
    · simp only [ha, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (emitConstRule b (.const false :: envHyps H a_env b_env) [] (by simp [AC02Formula.hasNoXor, henv_nx]) rfl
        (fun φ hφ => by rcases List.mem_cons.mp hφ with rfl | hr; exact Nat.zero_le d; rw [henv_d φ hr]; omega)
        (fun _ h => by cases h) (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
        (by omega) (Or.inr List.mem_cons_self)).weaken (by omega)
  | fv, .input u, a_env, b_env, b, hd, hsz => by
    have ⟨henv_nx, henv_d, henv_s⟩ := envHyps_props H a_env b_env
    dsimp only [RelStructure.satBool, pwRelTranslate, substAC02, relFormulaFregeSteps]; rw [hσ_in (b_env u)]
    by_cases ha : A₀.input (a_env u) = true
    · simp only [ha, ↓reduceIte]
      refine (emitConstRule b (envHyps H a_env b_env) [.const (α_row (b_env u))]
        henv_nx (by simp [AC02Formula.hasNoXor]) (fun φ hφ => by rw [henv_d φ hφ]; omega)
        (fun _ h => by simp at h; subst h; exact Nat.zero_le d)
        (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
        (by omega) ?_).weaken (by omega)
      cases hα : α_row (b_env u) with
      | true => exact Or.inl List.mem_cons_self
      | false => exact Or.inr (hbound (a_env u) (b_env u) (by rw [ha, hα]; decide) ▸ mem_envHyps H a_env b_env u)
    · simp only [ha]; have haf : A₀.input (a_env u) = false := Bool.eq_false_iff.mpr ha
      refine (emitConstRule b (.const (α_row (b_env u)) :: envHyps H a_env b_env) []
        (by simp [AC02Formula.hasNoXor, henv_nx]) rfl
        (fun φ hφ => by rcases List.mem_cons.mp hφ with rfl | hr; exact Nat.zero_le d; rw [henv_d φ hr]; omega)
        (fun _ h => by cases h) (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
        (by omega) ?_).weaken (by omega)
      cases hα : α_row (b_env u) with
      | false => exact Or.inr List.mem_cons_self
      | true =>
        have hf := hbound (a_env u) (b_env u) (by rw [haf, hα]; decide)
        exact Or.inr (List.mem_cons_of_mem _ (hf ▸ mem_envHyps H a_env b_env u))
  | _, .rel r args, a_env, b_env, b, hd, hsz =>
      emitRelAtomCase H A₀ inV relV σ hσ_s hσ_rel r args a_env b_env b hd hsz
  | fv, .neg φ, a_env, b_env, b, hd, hsz => by
    have ⟨henv_nx, henv_d, henv_s⟩ := envHyps_props H a_env b_env
    have h2s : 2 * (s₀ * φ.pwSizeBound L) = 2 * s₀ * φ.pwSizeBound L := (Nat.mul_assoc 2 s₀ _).symm
    have hsub_s : 2 * s₀ * φ.pwSizeBound L + 2 * (fv + φ.depth) + 2 * L + 2 * k + 32 ≤ maxSz := by
      dsimp only [RelFormula.pwSizeBound, RelFormula.depth] at hsz
      have := Nat.mul_le_mul_left (2 * s₀) (show φ.pwSizeBound L ≤ 1 + φ.pwSizeBound L by omega); omega
    have rSub := ac0Frege_relFormula_bijection_invariance hL H A₀ α_row hbound inV relV σ
      hσ_nx hσ_d hs₀_pos hσ_s hσ_in hσ_rel φ a_env b_env b (by dsimp only [RelFormula.depth] at hd; omega) hsub_s
    let P := substAC02 σ (pwRelTranslate inV relV φ b_env)
    have hP : P.hasNoXor = true ∧ P.depth ≤ φ.depth + 2 ∧ P.size ≤ s₀ * φ.pwSizeBound L :=
      subst_pw_props inV relV σ hσ_nx hσ_d hs₀_pos hσ_s φ b_env
    have hP_d := hP.2.1; have hP_s := hP.2.2
    dsimp only [RelStructure.satBool, pwRelTranslate, substAC02, relFormulaFregeSteps]
    by_cases hs : A₀.satBool φ a_env = true
    · simp only [hs, ↓reduceIte] at rSub; simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have rN := pushNegL rSub.builder rSub.idx P (envHyps H a_env b_env) [] rSub.get_eq
        (seqDepth_le_of_all _ _ d (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hr
          · dsimp only [AC02Formula.depth]; dsimp only [RelFormula.depth] at hd; omega
          · rw [henv_d ψ hr]; omega) (fun _ h => by cases h))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
      exact ⟨rN.builder, rN.idx, monoExt_trans rSub.mono rN.mono, rN.get_eq,
        by rw [rN.len_eq]; have := rSub.len_le; omega⟩
    · have hsf : A₀.satBool φ a_env = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at rSub; simp only [hsf, Bool.not_false, ↓reduceIte]
      have rN := pushNegR rSub.builder rSub.idx P (envHyps H a_env b_env) [] rSub.get_eq
        (seqDepth_le_of_all _ _ d (fun ψ hψ => by rw [henv_d ψ hψ]; omega)
          (fun _ h => by simp at h; subst h; dsimp only [AC02Formula.depth, RelFormula.depth] at hd ⊢; omega))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; rw [henv_s]; omega)
      exact ⟨rN.builder, rN.idx, monoExt_trans rSub.mono rN.mono, rN.get_eq,
        by rw [rN.len_eq]; have := rSub.len_le; omega⟩
  | fv, .conj φ ψ, a_env, b_env, b, hd, hsz =>
      emitBinCase true H A₀ inV relV σ hσ_nx hσ_d hs₀_pos hσ_s φ ψ a_env b_env b hd hsz
        (fun b' => ac0Frege_relFormula_bijection_invariance hL H A₀ α_row hbound inV relV σ hσ_nx hσ_d hs₀_pos hσ_s
          hσ_in hσ_rel φ a_env b_env b' (by dsimp only [RelFormula.depth] at hd; omega)
          (by dsimp only [RelFormula.pwSizeBound, RelFormula.depth] at hsz
              have := Nat.mul_le_mul_left (2 * s₀)
                (show φ.pwSizeBound L ≤ 1 + φ.pwSizeBound L + ψ.pwSizeBound L by omega); omega))
        (fun b' => ac0Frege_relFormula_bijection_invariance hL H A₀ α_row hbound inV relV σ hσ_nx hσ_d hs₀_pos hσ_s
          hσ_in hσ_rel ψ a_env b_env b' (by dsimp only [RelFormula.depth] at hd; omega)
          (by dsimp only [RelFormula.pwSizeBound, RelFormula.depth] at hsz
              have := Nat.mul_le_mul_left (2 * s₀)
                (show ψ.pwSizeBound L ≤ 1 + φ.pwSizeBound L + ψ.pwSizeBound L by omega); omega))
  | fv, .disj φ ψ, a_env, b_env, b, hd, hsz =>
      emitBinCase false H A₀ inV relV σ hσ_nx hσ_d hs₀_pos hσ_s φ ψ a_env b_env b hd hsz
        (fun b' => ac0Frege_relFormula_bijection_invariance hL H A₀ α_row hbound inV relV σ hσ_nx hσ_d hs₀_pos hσ_s
          hσ_in hσ_rel φ a_env b_env b' (by dsimp only [RelFormula.depth] at hd; omega)
          (by dsimp only [RelFormula.pwSizeBound, RelFormula.depth] at hsz
              have := Nat.mul_le_mul_left (2 * s₀)
                (show φ.pwSizeBound L ≤ 1 + φ.pwSizeBound L + ψ.pwSizeBound L by omega); omega))
        (fun b' => ac0Frege_relFormula_bijection_invariance hL H A₀ α_row hbound inV relV σ hσ_nx hσ_d hs₀_pos hσ_s
          hσ_in hσ_rel ψ a_env b_env b' (by dsimp only [RelFormula.depth] at hd; omega)
          (by dsimp only [RelFormula.pwSizeBound, RelFormula.depth] at hsz
              have := Nat.mul_le_mul_left (2 * s₀)
                (show ψ.pwSizeBound L ≤ 1 + φ.pwSizeBound L + ψ.pwSizeBound L by omega); omega))
  | _, .all φ, a_env, b_env, b, hd, hsz =>
      emitAllCase hL H A₀ inV relV σ hσ_nx hσ_d hs₀_pos hσ_s φ a_env b_env b hd hsz
        (fun a' b' b_in hd' hsz' => ac0Frege_relFormula_bijection_invariance hL H A₀ α_row hbound
          inV relV σ hσ_nx hσ_d hs₀_pos hσ_s hσ_in hσ_rel φ a' b' b_in hd' hsz')
  | _, .ex φ, a_env, b_env, b, hd, hsz =>
      emitExCase hL H A₀ inV relV σ hσ_nx hσ_d hs₀_pos hσ_s φ a_env b_env b hd hsz
        (fun a' b' b_in hd' hsz' => ac0Frege_relFormula_bijection_invariance hL H A₀ α_row hbound
          inV relV σ hσ_nx hσ_d hs₀_pos hσ_s hσ_in hσ_rel φ a' b' b_in hd' hsz')

/-! ### Section 5c: Global Substitution & Unconditional Pullback `τ_b(NW_{f,A}) → fOntoPhpCNF k` -/

private def decodeWitOffset (L : Nat) : ∀ (sig : List Nat) (_off : Nat),
    Option (Σ r : Fin sig.length, Fin (L ^ sig[r]))
  | [], _ => none
  | a :: rest, off =>
    if h : off < L ^ a then some ⟨⟨0, Nat.succ_pos _⟩, ⟨off, h⟩⟩
    else (decodeWitOffset L rest (off - L ^ a)).map fun ⟨r, t⟩ =>
      ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, t⟩

private theorem foldl_add_shift (l : List Nat) (init : Nat) :
    l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + x), ih x, Nat.add_assoc]

private theorem decodeWitOffset_witVarOffset (L : Nat) :
    ∀ (sig : List Nat) (r : Fin sig.length) (t : Fin (L ^ sig[r])),
      decodeWitOffset L sig (witVarOffset sig L r + t.val) = some ⟨r, t⟩
  | [], r, _ => Fin.elim0 r
  | a :: rest, ⟨0, hr⟩, t => by
    have h0 : witVarOffset (a :: rest) L ⟨0, hr⟩ = 0 := rfl
    have ht : t.val < L ^ a := t.isLt
    rw [h0, Nat.zero_add]; dsimp only [decodeWitOffset]; simp only [ht, ↓reduceDIte]
  | a :: rest, ⟨r + 1, hr⟩, t => by
    have htake : witVarOffset (a :: rest) L ⟨r + 1, hr⟩ =
        L ^ a + witVarOffset rest L ⟨r, Nat.lt_of_succ_lt_succ hr⟩ := by
      dsimp only [witVarOffset, List.take, List.map, List.foldl]
      rw [Nat.zero_add, foldl_add_shift]
    rw [htake, Nat.add_assoc]; dsimp only [decodeWitOffset]
    have hge : ¬ (L ^ a + (witVarOffset rest L ⟨r, Nat.lt_of_succ_lt_succ hr⟩ + t.val) < L ^ a) := by omega
    simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [decodeWitOffset_witVarOffset L rest ⟨r, Nat.lt_of_succ_lt_succ hr⟩ t]; rfl

/-- Global depth-`≤ 2` substitution `σ` sending seed variables `p_j` to `.const (α j)` and each row
witness atom `q_{i, r, ys}` to `relSubstFormula (H i).rel w_{b_i} r ys` over `fOntoPhpCNF k`. -/
def khanikiGlobalSubst {sig₀ sig₁ : List Nat} {M N L k : Nat}
    (b : Fin M → Bool) (α : Fin N → Bool)
    (H : Fin M → PropositionalBijectionRel k L)
    (w₀ : (r : Fin sig₀.length) → (Fin sig₀[r] → Fin L) → Bool)
    (w₁ : (r : Fin sig₁.length) → (Fin sig₁[r] → Fin L) → Bool)
    (v : Fin (tauNWVars sig₀ sig₁ M N L)) : AC02Formula ((k + 1) * k) :=
  if hv : v.val < N then .const (α ⟨v.val, hv⟩)
  else
    let W := rowWitWidth sig₀ sig₁ L
    if W = 0 then .const false
    else
      let idx := (v.val - N) / W
      let off := (v.val - N) % W
      if hi : idx < M then
        if b ⟨idx, hi⟩ then
          match decodeWitOffset L sig₁ off with
          | some ⟨r, t⟩ => relSubstFormula (H ⟨idx, hi⟩).rel w₁ r (decodeTuple L t)
          | none => .const false
        else
          match decodeWitOffset L sig₀ off with
          | some ⟨r, t⟩ => relSubstFormula (H ⟨idx, hi⟩).rel w₀ r (decodeTuple L t)
          | none => .const false
      else .const false

private theorem khanikiGlobalSubst_seedVar {sig₀ sig₁ : List Nat} {M N L k : Nat}
    (b : Fin M → Bool) (α : Fin N → Bool) (H : Fin M → PropositionalBijectionRel k L)
    (w₀ : (r : Fin sig₀.length) → (Fin sig₀[r] → Fin L) → Bool)
    (w₁ : (r : Fin sig₁.length) → (Fin sig₁[r] → Fin L) → Bool) (j : Fin N) :
    khanikiGlobalSubst b α H w₀ w₁ (seedVar sig₀ sig₁ M N L j) = .const (α j) := by
  dsimp only [khanikiGlobalSubst, seedVar]; simp only [j.isLt, ↓reduceDIte]

private theorem khanikiGlobalSubst_rowWitVar_aux {sig₀ sig₁ : List Nat} {M N L k : Nat}
    (b : Fin M → Bool) (α : Fin N → Bool) (H : Fin M → PropositionalBijectionRel k L)
    (w₀ : (r : Fin sig₀.length) → (Fin sig₀[r] → Fin L) → Bool)
    (w₁ : (r : Fin sig₁.length) → (Fin sig₁[r] → Fin L) → Bool)
    (i : Fin M) (sig : List Nat) (hsig : witVarCount sig L ≤ rowWitWidth sig₀ sig₁ L)
    (r : Fin sig.length) (ys : Fin sig[r] → Fin L) :
    let off := witVarOffset sig L r + (encodeTuple L ys).val
    khanikiGlobalSubst b α H w₀ w₁ (rowWitVar sig₀ sig₁ i sig hsig r ys) =
      if b i then
        match decodeWitOffset L sig₁ off with
        | some ⟨r', t⟩ => relSubstFormula (H i).rel w₁ r' (decodeTuple L t)
        | none => .const false
      else
        match decodeWitOffset L sig₀ off with
        | some ⟨r', t⟩ => relSubstFormula (H i).rel w₀ r' (decodeTuple L t)
        | none => .const false := by
  let W := rowWitWidth sig₀ sig₁ L
  let off := witVarOffset sig L r + (encodeTuple L ys).val
  have hoff_lt : off < W := Nat.lt_of_lt_of_le (witVarOffset_add_lt sig L r (encodeTuple L ys)) hsig
  have hWpos : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) hoff_lt
  have hWne : W ≠ 0 := by omega
  have hgeN : ¬ (N + i.val * W + off < N) := by omega
  have hsub : N + i.val * W + off - N = i.val * W + off := by omega
  have hdiv : (i.val * W + off) / W = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hoff_lt, Nat.add_zero]
  have hmod : (i.val * W + off) % W = off := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_lt]
  dsimp only [khanikiGlobalSubst, rowWitVar]
  change (if hv : N + i.val * W + off < N then _ else _) = _
  simp only [hgeN, ↓reduceDIte]
  dsimp only [W, off] at hWne hsub hdiv hmod ⊢
  simp only [hWne, ↓reduceIte, hsub, hdiv, hmod, i.isLt, ↓reduceDIte]

private theorem khanikiGlobalSubst_rowWitVar_pos {sig₀ sig₁ : List Nat} {M N L k : Nat}
    (b : Fin M → Bool) (α : Fin N → Bool) (H : Fin M → PropositionalBijectionRel k L)
    (w₀ : (r : Fin sig₀.length) → (Fin sig₀[r] → Fin L) → Bool)
    (w₁ : (r : Fin sig₁.length) → (Fin sig₁[r] → Fin L) → Bool)
    (i : Fin M) (hbi : b i = true) (r : Fin sig₁.length) (ys : Fin sig₁[r] → Fin L) :
    khanikiGlobalSubst b α H w₀ w₁ (rowWitVar sig₀ sig₁ i sig₁ (Nat.le_max_right _ _) r ys) =
      relSubstFormula (H i).rel w₁ r ys := by
  rw [khanikiGlobalSubst_rowWitVar_aux b α H w₀ w₁ i sig₁ (Nat.le_max_right _ _) r ys, hbi]
  simp only [↓reduceIte, decodeWitOffset_witVarOffset, decodeTuple_encodeTuple]

private theorem khanikiGlobalSubst_rowWitVar_neg {sig₀ sig₁ : List Nat} {M N L k : Nat}
    (b : Fin M → Bool) (α : Fin N → Bool) (H : Fin M → PropositionalBijectionRel k L)
    (w₀ : (r : Fin sig₀.length) → (Fin sig₀[r] → Fin L) → Bool)
    (w₁ : (r : Fin sig₁.length) → (Fin sig₁[r] → Fin L) → Bool)
    (i : Fin M) (hbi : b i = false) (r : Fin sig₀.length) (ys : Fin sig₀[r] → Fin L) :
    khanikiGlobalSubst b α H w₀ w₁ (rowWitVar sig₀ sig₁ i sig₀ (Nat.le_max_left _ _) r ys) =
      relSubstFormula (H i).rel w₀ r ys := by
  rw [khanikiGlobalSubst_rowWitVar_aux b α H w₀ w₁ i sig₀ (Nat.le_max_left _ _) r ys, hbi]
  simp only [Bool.false_eq_true, ↓reduceIte, decodeWitOffset_witVarOffset, decodeTuple_encodeTuple]

private theorem relSubstSizeBound_pos (sig : List Nat) (L : Nat) : 1 ≤ relSubstSizeBound sig L :=
  Nat.mul_pos (by omega) (Nat.pow_pos (Nat.succ_pos L))

private theorem khanikiGlobalSubst_props {sig₀ sig₁ : List Nat} {M N L k : Nat}
    (b : Fin M → Bool) (α : Fin N → Bool) (H : Fin M → PropositionalBijectionRel k L)
    (w₀ : (r : Fin sig₀.length) → (Fin sig₀[r] → Fin L) → Bool)
    (w₁ : (r : Fin sig₁.length) → (Fin sig₁[r] → Fin L) → Bool)
    (v : Fin (tauNWVars sig₀ sig₁ M N L)) :
    let s₀ := max (relSubstSizeBound sig₀ L) (relSubstSizeBound sig₁ L)
    (khanikiGlobalSubst b α H w₀ w₁ v).hasNoXor = true ∧
    (khanikiGlobalSubst b α H w₀ w₁ v).depth ≤ 2 ∧ (khanikiGlobalSubst b α H w₀ w₁ v).size ≤ s₀ := by
  have hs0 : 1 ≤ max (relSubstSizeBound sig₀ L) (relSubstSizeBound sig₁ L) :=
    Nat.le_trans (relSubstSizeBound_pos sig₀ L) (Nat.le_max_left _ _)
  dsimp only [khanikiGlobalSubst]; split_ifs with hv hW hi hbi
  · exact ⟨rfl, Nat.zero_le 2, hs0⟩
  · exact ⟨rfl, Nat.zero_le 2, hs0⟩
  · cases decodeWitOffset L sig₁ ((v.val - N) % rowWitWidth sig₀ sig₁ L) with
    | none => exact ⟨rfl, Nat.zero_le 2, hs0⟩
    | some p =>
      have hp := relSubstFormula_props (H ⟨(v.val - N) / rowWitWidth sig₀ sig₁ L, hi⟩) w₁ p.1 (decodeTuple L p.2)
      exact ⟨hp.1, hp.2.1, Nat.le_trans hp.2.2 (Nat.le_max_right _ _)⟩
  · cases decodeWitOffset L sig₀ ((v.val - N) % rowWitWidth sig₀ sig₁ L) with
    | none => exact ⟨rfl, Nat.zero_le 2, hs0⟩
    | some p =>
      have hp := relSubstFormula_props (H ⟨(v.val - N) / rowWitWidth sig₀ sig₁ L, hi⟩) w₀ p.1 (decodeTuple L p.2)
      exact ⟨hp.1, hp.2.1, Nat.le_trans hp.2.2 (Nat.le_max_left _ _)⟩
  · exact ⟨rfl, Nat.zero_le 2, hs0⟩

private theorem ac0FregeStepsValid_weaken_nil {m : Nat} (cnf : CNF m) :
    ∀ (ss : List (AC0FregeStep m)) (prev : List (AC0Sequent m)),
      ac0FregeStepsValid ([] : CNF m) prev ss = true → ac0FregeStepsValid cnf prev ss = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
    simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv ⊢
    refine ⟨?_, ac0FregeStepsValid_weaken_nil cnf ss (prev ++ [s.sequent]) hv.2⟩
    cases s with
    | hyp _ => simp [AC0FregeStep.isValid] at hv
    | _ => exact hv.1

private theorem mapIdxStep_sequent {m : Nat} (f : Nat → Nat) (s : AC0FregeStep m) :
    (mapIdxAC0FregeStep f s).sequent = s.sequent := by cases s <;> rfl

private theorem zip_map_fst_all_local {α : Type} (f : Nat → Nat) :
    ∀ (xs : List Nat) (ys : List α) (p q : Nat → α → Bool),
      (∀ k y, p k y = true → q (f k) y = true) →
      (xs.zip ys).all (fun pr => p pr.1 pr.2) = true →
      ((xs.map f).zip ys).all (fun pr => q pr.1 pr.2) = true
  | [], _, _, _, _, _ | _ :: _, [], _, _, _, _ => rfl
  | x :: xs, y :: ys, p, q, hp, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨hp x y h.1, zip_map_fst_all_local f xs ys p q hp h.2⟩

private theorem mapIdxStep_isValid_shift {m : Nat} {cnf : CNF m} (off : Nat)
    (pre pref : List (AC0Sequent m)) (hpre : pre.length = off)
    {s : AC0FregeStep m} (hv : s.isValid cnf pref = true) :
    (mapIdxAC0FregeStep (· + off) s).isValid cnf (pre ++ pref) = true := by
  have hg : ∀ i S, pref[i]? = some S → ac0FregeGet (pre ++ pref) (i + off) = some S := fun i S hi => by
    dsimp only [ac0FregeGet]; rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel]; exact hi
  cases s with
  | ax _ | hyp _ | constFalseL | constTrueR => exact hv
  | struct i _ _ =>
    dsimp only [mapIdxAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    cases hi : pref[i]? with
    | none => rw [hi] at hv; cases hv
    | some S => rw [hi] at hv; have h := hg i S hi; dsimp only [ac0FregeGet] at h; rw [h]; exact hv
  | cut i j _ _ _ =>
    simp only [mapIdxAC0FregeStep, AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    exact ⟨hg i _ hv.1, hg j _ hv.2⟩
  | negL i _ _ _ | negR i _ _ _ =>
    simp only [mapIdxAC0FregeStep, AC0FregeStep.isValid, decide_eq_true_eq] at hv ⊢; exact hg i _ hv
  | andL i _ _ _ _ | orR i _ _ _ _ =>
    simp only [mapIdxAC0FregeStep, AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    exact ⟨hv.1, hg i _ hv.2⟩
  | andR idxs fs Γ Δ =>
    simp only [mapIdxAC0FregeStep, AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    exact ⟨⟨⟨by rw [List.length_map]; exact hv.1.1.1, hv.1.1.2⟩, hv.1.2⟩,
      zip_map_fst_all_local (· + off) idxs fs (fun k f => decide (pref[k]? = some ⟨Γ, f :: Δ⟩))
        (fun k f => decide (ac0FregeGet (pre ++ pref) k = some ⟨Γ, f :: Δ⟩))
        (fun k _ hk => decide_eq_true (hg k _ (of_decide_eq_true hk))) hv.2⟩
  | orL idxs fs Γ Δ =>
    simp only [mapIdxAC0FregeStep, AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    exact ⟨⟨⟨by rw [List.length_map]; exact hv.1.1.1, hv.1.1.2⟩, hv.1.2⟩,
      zip_map_fst_all_local (· + off) idxs fs (fun k f => decide (pref[k]? = some ⟨f :: Γ, Δ⟩))
        (fun k f => decide (ac0FregeGet (pre ++ pref) k = some ⟨f :: Γ, Δ⟩))
        (fun k _ hk => decide_eq_true (hg k _ (of_decide_eq_true hk))) hv.2⟩

private theorem ac0FregeStepsValid_shift_local {m : Nat} {cnf : CNF m} (off : Nat)
    (pre : List (AC0Sequent m)) (hpre : pre.length = off) :
    ∀ (ss : List (AC0FregeStep m)) (pref : List (AC0Sequent m)),
      ac0FregeStepsValid cnf pref ss = true →
      ac0FregeStepsValid cnf (pre ++ pref) (ss.map (mapIdxAC0FregeStep (· + off))) = true
  | [], _, _ => rfl
  | s :: ss, pref, hv => by
    simp only [List.map_cons, ac0FregeStepsValid, Bool.and_eq_true] at hv ⊢
    exact ⟨mapIdxStep_isValid_shift off pre pref hpre hv.1, by
      rw [mapIdxStep_sequent, List.append_assoc]
      exact ac0FregeStepsValid_shift_local off pre hpre ss (pref ++ [s.sequent]) hv.2⟩

private theorem ac0FregeRun_shift_local {m : Nat} (off : Nat) :
    ∀ (ss : List (AC0FregeStep m)) (p q : List (AC0Sequent m)),
      ac0FregeRun (p ++ q) (ss.map (mapIdxAC0FregeStep (· + off))) = p ++ ac0FregeRun q ss
  | [], _, _ => rfl
  | s :: ss, p, q => by
    simp only [List.map_cons, ac0FregeRun]; rw [mapIdxStep_sequent, List.append_assoc]
    exact ac0FregeRun_shift_local off ss p (q ++ [s.sequent])

private theorem foldl_sum_shift {m : Nat} (l : List (AC0Sequent m)) (a : Nat) :
    l.foldl (fun acc S => acc + S.size) a = a + l.foldl (fun acc S => acc + S.size) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons S ss ih => dsimp only [List.foldl_cons]; rw [ih (a + S.size), ih (0 + S.size), Nat.zero_add, Nat.add_assoc]

private theorem foldl_max_shift {m : Nat} (l : List (AC0Sequent m)) (a : Nat) :
    l.foldl (fun acc S => max acc S.depth) a = max a (l.foldl (fun acc S => max acc S.depth) 0) := by
  induction l generalizing a with
  | nil => simp
  | cons S ss ih => dsimp only [List.foldl_cons]; rw [ih (max a S.depth), ih (max 0 S.depth)]; omega

/-- **Pure-Proof + CNF-Refuter Cut Composition (`ac0Frege_cut_pure_with_refuter`):**
Cuts a hypothesis-free derivation `π₁ : AC0FregeDerivation [] d₁ ⟨[], [T]⟩` against a CNF
refuter `π₂ : AC0FregeDerivation cnf d₂ ⟨[T], []⟩` into an `AC0FregeRefutation cnf (max d₁ d₂)`
with additive symbol size `≤ π₁.symbolSize + π₂.symbolSize`. -/
def ac0Frege_cut_pure_with_refuter {m d₁ d₂ : Nat} {cnf : CNF m} {T : AC02Formula m}
    (p1 : AC0FregeDerivation ([] : CNF m) d₁ ⟨[], [T]⟩)
    (p2 : AC0FregeDerivation cnf d₂ ⟨[T], []⟩) :
    { π : AC0FregeRefutation cnf (max d₁ d₂) // π.symbolSize ≤ p1.symbolSize + p2.symbolSize } := by
  let off := p1.steps.length; let s2 := p2.steps.map (mapIdxAC0FregeStep (· + off))
  let cutStep : AC0FregeStep m := .cut (off - 1) (off + p2.steps.length - 1) T [] []
  let allSteps := (p1.steps ++ s2) ++ [cutStep]
  have h1pos : 0 < off := List.length_pos_of_ne_nil p1.nonempty
  have h2pos : 0 < p2.steps.length := List.length_pos_of_ne_nil p2.nonempty
  have hrun1_len : (ac0FregeRun [] p1.steps).length = off := by rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
  have hrun2_len : (ac0FregeRun [] p2.steps).length = p2.steps.length := by
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
  have hrun12 : ac0FregeRun [] (p1.steps ++ s2) = ac0FregeRun [] p1.steps ++ ac0FregeRun [] p2.steps := by
    rw [ac0FregeRun_append]
    simpa only [List.append_nil] using ac0FregeRun_shift_local off p2.steps (ac0FregeRun [] p1.steps) []
  have hlast : ∀ {c : CNF m} {d_c : Nat} {g : AC0Sequent m} (p : AC0FregeDerivation c d_c g),
      ac0FregeGet (ac0FregeRun [] p.steps) (p.steps.length - 1) = some g := fun p => by
    have hlt : p.steps.length - 1 < (ac0FregeRun [] p.steps).length := by
      have := List.length_pos_of_ne_nil p.nonempty; rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]; omega
    have h := p.last_eq; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h
    dsimp only [ac0FregeGet]; rw [List.getElem?_eq_getElem hlt, h]
  have hval : ac0FregeStepsValid cnf [] allSteps = true := by
    dsimp only [allSteps]
    rw [ac0FregeStepsValid_append, ac0FregeStepsValid_append, ac0FregeStepsValid_weaken_nil cnf p1.steps [] p1.valid,
      show ac0FregeStepsValid cnf (ac0FregeRun [] p1.steps) s2 = true from by
        simpa only [List.append_nil] using
          ac0FregeStepsValid_shift_local off (ac0FregeRun [] p1.steps) hrun1_len p2.steps [] p2.valid,
      hrun12]
    simp only [ac0FregeStepsValid, AC0FregeStep.isValid, cutStep, Bool.true_and, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [List.getElem?_append_left (by omega)]; exact hlast p1,
      by rw [List.getElem?_append_right (by omega), hrun1_len,
           show off + p2.steps.length - 1 - off = p2.steps.length - 1 by omega]; exact hlast p2⟩
  have hrun_all : ac0FregeRun [] allSteps = (ac0FregeRun [] p1.steps ++ ac0FregeRun [] p2.steps) ++ [⟨[], []⟩] := by
    dsimp only [allSteps]; rw [ac0FregeRun_append, hrun12]; rfl
  have hlen_all : allSteps.length = off + p2.steps.length + 1 := by
    dsimp only [allSteps, s2]; rw [List.length_append, List.length_append, List.length_map, List.length_singleton]
  refine ⟨⟨allSteps, hval,
    by intro h; have := congrArg List.length h; rw [hlen_all] at this; simp at this,
    by rw [hrun_all, hlen_all, List.getD_eq_getElem?_getD,
         List.getElem?_append_right (by rw [List.length_append, hrun1_len, hrun2_len]; omega),
         List.length_append, hrun1_len, hrun2_len,
         show off + p2.steps.length + 1 - 1 - (off + p2.steps.length) = 0 by omega]; rfl,
    by rw [hrun_all, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
         foldl_max_shift (ac0FregeRun [] p2.steps)]
       have := p1.depth_le; have := p2.depth_le; change max (max _ _) 0 ≤ max d₁ d₂; omega,
    by rw [hrun_all, List.all_append, List.all_append, p1.no_xor, p2.no_xor]; rfl⟩, ?_⟩
  dsimp only [AC0FregeDerivation.symbolSize]
  rw [hrun_all, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
    foldl_sum_shift (ac0FregeRun [] p2.steps)]
  change _ + _ + 1 + 1 ≤ (_ + 1) + (_ + 1); omega

/-- **Unconditional `AC⁰`-Frege Pullback of `τ_b(NW_{f,A})` to `fOntoPhpCNF k`:**
Given a `Σ¹₁ ∩ Π¹₁` definition `D` of `f`, an `M × N` `L`-sparse matrix `A` (`1 ≤ L`), target `b`,
toggle weights `(T₀, T₁)` with `f L (onesPrefix L T₀) = false` and `f L (onesPrefix L T₁) = true`,
and a concentrated seed `α` satisfying Khaniki's piecewise folding inequalities for `PHP(k + 1, k)`
(`1 ≤ k`), every depth-`d` pure `AC⁰`-Frege proof `π` of `τ_b(NW_{f,A})` pulls back unconditionally
to a depth-`max (d + 2) d_row` `AC⁰`-Frege refutation of `fOntoPhpCNF k` with explicit polynomial
overhead in `(M, L, k)`. -/
noncomputable def ac0Frege_tauNW_pullback_to_fOntoPhp {M N L k d : Nat}
    {f : ∀ m : Nat, (Fin m → Bool) → Bool} (D : Sigma11Pi11Def f)
    (A : SparseMatrix M N L) (b : Fin M → Bool) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (T₀ T₁ : Nat) (hT0 : T₀ ≤ L) (hT1 : T₁ ≤ L)
    (hf0 : f L (onesPrefix L T₀) = false) (hf1 : f L (onesPrefix L T₁) = true)
    (α : Fin N → Bool)
    (hfit : ∀ i : Fin M,
      let Ti := if b i then T₁ else T₀
      let γi := hammingWeight (A.restrict α i)
      (k + 1) * natDist Ti γi ≤ max Ti γi ∧
      (k + 1) * natDist Ti γi ≤ max (L - Ti) (L - γi))
    (π : AC0FregeDerivation ([] : CNF (tauNWVars D.negDef.sig D.posDef.sig M N L)) d
      ⟨[], [tauNWFormula A b D.negDef.body D.posDef.body]⟩) :
    let d_row := max D.negDef.body.depth D.posDef.body.depth + 3
    let s₀ := max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L)
    let pwMax := max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L)
    let maxSz := 2 * s₀ * (1 + M * (1 + pwMax)) + 2 * d_row + 2 * L + 2 * k + 64
    let stepsRow := max (relFormulaFregeSteps L k D.negDef.body)
      (relFormulaFregeSteps L k D.posDef.body) + 2
    { π_ref : AC0FregeRefutation (fOntoPhpCNF k) (max (d + 2) d_row) //
      π_ref.symbolSize ≤ π.symbolSize * s₀ + ((M * stepsRow + 1) * maxSz + 1) } := by
  intro d_row s₀ pwMax maxSz stepsRow
  have hs₀_pos : 1 ≤ s₀ := Nat.le_trans (relSubstSizeBound_pos D.negDef.sig L) (Nat.le_max_left _ _)
  have hw0_ex := (D.negDef.spec L (onesPrefix L T₀)).mp (by simp [hf0])
  have hw1_ex := (D.posDef.spec L (onesPrefix L T₁)).mp hf1
  let w₀ := Classical.choose hw0_ex
  let w₁ := Classical.choose hw1_ex
  have hw0_sat : (RelStructure.mk (onesPrefix L T₀) w₀).satBool D.negDef.body Fin.elim0 = true :=
    (RelStructure.satBool_eq_true_iff _ _ _).mpr (Classical.choose_spec hw0_ex)
  have hw1_sat : (RelStructure.mk (onesPrefix L T₁) w₁).satBool D.posDef.body Fin.elim0 = true :=
    (RelStructure.satBool_eq_true_iff _ _ _).mpr (Classical.choose_spec hw1_ex)
  have hγ_le : ∀ i : Fin M, hammingWeight (A.restrict α i) ≤ L := fun i => by
    dsimp only [hammingWeight]
    calc ((List.finRange L).filter fun j => A.restrict α i j).length ≤ (List.finRange L).length :=
          List.length_filter_le _ _
      _ = L := List.length_finRange
  let H : Fin M → PropositionalBijectionRel k L := fun i =>
    khanikiFoldBijectionRel k L (if b i then T₁ else T₀) (hammingWeight (A.restrict α i)) hk
      (by split_ifs <;> assumption) (hγ_le i) (hfit i).1 (hfit i).2 (sortBitsBijection (A.restrict α i))
  let σ := khanikiGlobalSubst b α H w₀ w₁
  have hσ_nx : ∀ v, (σ v).hasNoXor = true := fun v => (khanikiGlobalSubst_props b α H w₀ w₁ v).1
  have hσ_d : ∀ v, (σ v).depth ≤ 2 := fun v => (khanikiGlobalSubst_props b α H w₀ w₁ v).2.1
  have hσ_s : ∀ v, (σ v).size ≤ s₀ := fun v => (khanikiGlobalSubst_props b α H w₀ w₁ v).2.2
  have hπ1 := ac0Frege_subst_depth_size σ hσ_nx hσ_d hs₀_pos hσ_s π
  -- Build refuter `π₂ : [substAC02 σ (tauNWFormula ...)] ⇒ []` over `fOntoPhpCNF k`.
  let rowForm : Fin M → AC02Formula ((k + 1) * k) :=
    fun i => .neg (substAC02 σ (pwNWRow A b D.negDef.body D.posDef.body i))
  let rowForms := (List.finRange M).map rowForm
  have htau_eq : substAC02 σ (tauNWFormula A b D.negDef.body D.posDef.body) = .orList rowForms := by
    dsimp only [tauNWFormula, substAC02, rowForms, rowForm]
    rw [substAC02_substList_eq_map, List.map_map]; rfl
  have hrow_s : ∀ i : Fin M, (substAC02 σ (pwNWRow A b D.negDef.body D.posDef.body i)).size ≤ s₀ * pwMax := fun i => by
    dsimp only [pwNWRow]; split_ifs <;>
    · rw [Nat.mul_comm s₀]
      exact Nat.le_trans (substAC02_size_le σ s₀ hs₀_pos hσ_s _)
        (Nat.mul_le_mul_right s₀ (Nat.le_trans (pwRelTranslate_size_le _ _ _ _)
          (by first | exact Nat.le_max_right _ _ | exact Nat.le_max_left _ _)))
  have hrow_d : ∀ i : Fin M, (substAC02 σ (pwNWRow A b D.negDef.body D.posDef.body i)).depth ≤ d_row - 1 := fun i => by
    dsimp only [pwNWRow]; split_ifs <;>
      exact Nat.le_trans (substAC02_depth_le σ 2 hσ_d _)
        (Nat.le_trans (Nat.add_le_add_right (pwRelTranslate_depth_le _ _ _ _) 2) (by dsimp only [d_row]; omega))
  let b0 := AC0FregeBuilder.empty (fOntoPhpCNF k) d_row maxSz
  have rRows := emitList (fun i : Fin M => (⟨[rowForm i], []⟩ : AC0Sequent ((k + 1) * k)))
    stepsRow (List.finRange M) b0 fun i _ b' => by
      have hbound_i : ∀ x y : Fin L,
          onesPrefix L (if b i then T₁ else T₀) x ≠ A.restrict α i y → (H i).rel x y = .const false := by
        intro x y hne
        have hp := sortBitsBijection_pullback (A.restrict α i) ((sortBitsBijection (A.restrict α i)).invFun y)
        rw [(sortBitsBijection (A.restrict α i)).right_inv] at hp
        exact khanikiFoldRel_eq_false_of_ne_prefix _ _ _ _ _ _ x y (by rw [← hp]; exact hne)
      have hpw_le_M : pwMax ≤ 1 + M * (1 + pwMax) := by
        have hMpos : 1 ≤ M := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have := Nat.le_mul_of_pos_left (1 + pwMax) hMpos; omega
      have h2s : 2 * (s₀ * pwMax) = 2 * s₀ * pwMax := (Nat.mul_assoc 2 s₀ _).symm
      have emitRow : ∀ {sig : List Nat} (T : Nat) (w : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Bool)
          (body : RelFormula sig 0) (hsig : witVarCount sig L ≤ rowWitWidth D.negDef.sig D.posDef.sig L)
          (hsat : (RelStructure.mk (onesPrefix L T) w).satBool body Fin.elim0 = true)
          (hbnd : ∀ x y, onesPrefix L T x ≠ A.restrict α i y → (H i).rel x y = .const false)
          (hrel : ∀ r ys, σ (rowWitVar D.negDef.sig D.posDef.sig i sig hsig r ys) =
            relSubstFormula (H i).rel w r ys)
          (hd_body : body.depth + 2 ≤ d_row) (hpw_body : body.pwSizeBound L ≤ pwMax)
          (hstep_body : relFormulaFregeSteps L k body + 1 ≤ stepsRow)
          (hpw_eq : pwNWRow A b D.negDef.body D.posDef.body i =
            pwRelTranslate (fun x => seedVar D.negDef.sig D.posDef.sig M N L (A.row i x))
              (rowWitVar D.negDef.sig D.posDef.sig i sig hsig) body Fin.elim0),
          DerRes b' ⟨[rowForm i], []⟩ stepsRow := by
        intro sig T w body hsig hsat hbnd hrel hd_body hpw_body hstep_body hpw_eq
        have rRow := ac0Frege_relFormula_bijection_invariance hL (H i) (RelStructure.mk (onesPrefix L T) w)
          (A.restrict α i) hbnd (fun x => seedVar D.negDef.sig D.posDef.sig M N L (A.row i x))
          (rowWitVar D.negDef.sig D.posDef.sig i sig hsig) σ hσ_nx hσ_d hs₀_pos hσ_s
          (fun y => khanikiGlobalSubst_seedVar b α H w₀ w₁ (A.row i y)) hrel body Fin.elim0 Fin.elim0 b' hd_body
          (by dsimp only [maxSz, d_row]
              have h1 := Nat.mul_le_mul_left (2 * s₀) (Nat.le_trans hpw_body hpw_le_M); omega)
        simp only [hsat, ↓reduceIte, envHyps, List.finRange_zero, List.map_nil] at rRow
        have rN := pushNegL rRow.builder rRow.idx (substAC02 σ (pwNWRow A b D.negDef.body D.posDef.body i)) [] []
          (by rw [hpw_eq]; exact rRow.get_eq)
          (seqDepth_le_of_all _ _ d_row (fun ψ hψ => by
            rcases List.mem_singleton.mp hψ with rfl; dsimp only [AC02Formula.depth]; have := hrow_d i; omega)
            (fun _ h => by cases h))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz]
              have := hrow_s i; have := Nat.mul_le_mul_left (2 * s₀) hpw_le_M; omega)
        exact ⟨rN.builder, rN.idx, monoExt_trans rRow.mono rN.mono, rN.get_eq,
          by rw [rN.len_eq]; have := rRow.len_le; omega⟩
      cases hbi : b i with
      | true =>
        exact emitRow T₁ w₁ D.posDef.body (Nat.le_max_right _ _) hw1_sat
          (fun x y hne => by have hb := hbound_i x y; simp only [hbi, ↓reduceIte] at hb; exact hb hne)
          (fun r ys => khanikiGlobalSubst_rowWitVar_pos b α H w₀ w₁ i hbi r ys)
          (by dsimp only [d_row]; omega) (Nat.le_max_right _ _) (by dsimp only [stepsRow]; omega)
          (by dsimp only [pwNWRow]; simp only [hbi, ↓reduceIte])
      | false =>
        exact emitRow T₀ w₀ D.negDef.body (Nat.le_max_left _ _) hw0_sat
          (fun x y hne => by
            have hb := hbound_i x y; simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hb; exact hb hne)
          (fun r ys => khanikiGlobalSubst_rowWitVar_neg b α H w₀ w₁ i hbi r ys)
          (by dsimp only [d_row]; omega) (Nat.le_max_left _ _) (by dsimp only [stepsRow]; omega)
          (by dsimp only [pwNWRow]; simp only [hbi, Bool.false_eq_true, ↓reduceIte])
  have hbr_rows : ∀ q ∈ rRows.1.2.zip rowForms,
      ac0FregeGet (ac0FregeRun [] rRows.1.1.steps) q.1 = some ⟨[q.2], []⟩ :=
    fun q hq => rRows.2.2.2.1 _ (zip_map_mem rowForm
      (fun φ => (⟨[φ], []⟩ : AC0Sequent ((k + 1) * k))) rRows.1.2 (List.finRange M) q hq)
  have hor_d : (AC02Formula.orList rowForms).depth ≤ d_row := by
    change 1 + AC02Formula.depth.maxDepth rowForms ≤ d_row
    have := maxDepth_le_of_all rowForms (d_row - 1) fun ψ hψ => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ; exact hrow_d i
    dsimp only [d_row] at this ⊢; omega
  have hor_s : (AC02Formula.orList rowForms).size ≤ 1 + M * (1 + s₀ * pwMax) := by
    change 1 + AC02Formula.size.sumSize rowForms ≤ 1 + M * (1 + s₀ * pwMax)
    have hs := sumSize_le_mul rowForms (1 + s₀ * pwMax) fun ψ hψ => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ
      dsimp only [rowForm, AC02Formula.size]; have := hrow_s i; omega
    rw [List.length_map, List.length_finRange] at hs; omega
  have rOr := pushOrL rRows.1.1 rRows.1.2 rowForms [] []
    (by rw [rRows.2.2.1, List.length_map]) rfl rfl hbr_rows
    (seqDepth_le_of_all _ _ d_row (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hor_d)
      (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, maxSz]
        have hmul : 1 + M * (1 + s₀ * pwMax) ≤ s₀ * (1 + M * (1 + pwMax)) := by
          rw [Nat.mul_add s₀ 1 (M * (1 + pwMax)), Nat.mul_one, Nat.mul_left_comm s₀ M (1 + pwMax),
            Nat.mul_add s₀ 1 pwMax, Nat.mul_one]
          have hMle : M * (1 + s₀ * pwMax) ≤ M * (s₀ + s₀ * pwMax) :=
            Nat.mul_le_mul_left M (by omega)
          omega
        have h2s : 2 * (s₀ * (1 + M * (1 + pwMax))) = 2 * s₀ * (1 + M * (1 + pwMax)) :=
          (Nat.mul_assoc 2 s₀ _).symm
        omega)
  have hne2 : rOr.builder.steps ≠ [] := by
    intro h; have := congrArg List.length h; rw [rOr.len_eq] at this; simp at this
  have hlast2 : ac0FregeGet (ac0FregeRun [] rOr.builder.steps) (rOr.builder.steps.length - 1) =
      some ⟨[substAC02 σ (tauNWFormula A b D.negDef.body D.posDef.body)], []⟩ := by
    rw [htau_eq, rOr.len_eq, ← rOr.idx_eq]; exact rOr.get_eq
  let refDeriv := rOr.builder.toDerivation hne2 hlast2
  have hπ2_sz : refDeriv.symbolSize ≤ (M * stepsRow + 1) * maxSz + 1 := by
    have h1 := rOr.builder.toDerivation_symbolSize_le hne2 hlast2
    have hlen : rOr.builder.steps.length ≤ M * stepsRow + 1 := by
      have hr : rRows.1.1.steps.length ≤ b0.steps.length + M * stepsRow := by
        simpa [List.length_finRange] using rRows.2.2.2.2
      rw [rOr.len_eq]; dsimp only [b0, AC0FregeBuilder.empty] at hr; simp at hr; omega
    exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right maxSz hlen) 1)
  have hcut := ac0Frege_cut_pure_with_refuter hπ1.1 refDeriv
  exact ⟨hcut.1, Nat.le_trans hcut.2 (Nat.add_le_add hπ1.2.2 hπ2_sz)⟩

/-! ## Section 6: Unconditional Theorem 6 (Parts 1 & 2), Parity/Majority, Corollary 13 & Problem 19.6.1 -/

private theorem hammingWeight_not_add {L : Nat} (y : Fin L → Bool) :
    hammingWeight (fun j => !(y j)) + hammingWeight y = L := by
  have haux : ∀ l : List (Fin L),
      (l.filter fun j => !(y j)).length + (l.filter fun j => y j).length = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hya : y a <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  simpa only [hammingWeight, List.length_finRange] using haux (List.finRange L)

private theorem natRoot_mono_arg {e n m : Nat} (he : 1 ≤ e) (hnm : n ≤ m) :
    natRoot e n ≤ natRoot e m :=
  natRoot_ge_of_pow_le he (Nat.le_trans (natRoot_pow_le e n he) hnm)

private theorem natRoot_le_natRoot_natRoot (a b n : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    natRoot (a * b) n ≤ natRoot a (natRoot b n) := by
  refine natRoot_ge_of_pow_le ha (natRoot_ge_of_pow_le hb ?_)
  rw [← Nat.pow_mul]; exact natRoot_pow_le (a * b) n (Nat.mul_pos ha hb)

private theorem natRoot4_mul_natRoot3_sq_succ_le {v : Nat} (hv : 4096 ≤ v) :
    natRoot 4 v * (natRoot 3 (v ^ 2) + 1) ≤ v := by
  let a := natRoot 4 v; let Δ := natRoot 3 (v ^ 2)
  have ha4 : a ^ 4 ≤ v := natRoot_pow_le 4 v (by decide)
  have hΔ3 : Δ ^ 3 ≤ v ^ 2 := natRoot_pow_le 3 (v ^ 2) (by decide)
  have hΔ1 : 1 ≤ Δ := natRoot_ge_of_pow_le (by decide) (by have : 1 ≤ v ^ 2 := Nat.pow_pos (by omega); omega)
  have h12 : (a * (Δ + 1)) ^ 12 ≤ v ^ 12 := by
    calc (a * (Δ + 1)) ^ 12 ≤ (a * (2 * Δ)) ^ 12 := Nat.pow_le_pow_left (Nat.mul_le_mul_left a (by omega)) 12
      _ = 2 ^ 12 * (a ^ 4) ^ 3 * (Δ ^ 3) ^ 4 := by
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
          rw [Nat.mul_left_comm (a ^ 12), ← Nat.mul_assoc]
      _ ≤ 4096 * v ^ 3 * (v ^ 2) ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left ha4 3)) (Nat.pow_le_pow_left hΔ3 4)
      _ = 4096 * v ^ 11 := by rw [← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]
      _ ≤ v * v ^ 11 := Nat.mul_le_mul_right _ hv
      _ = v ^ 12 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  by_contra hgt
  have hlt := Nat.pow_lt_pow_left (show v < a * (Δ + 1) by dsimp only [a, Δ]; omega) (by decide : 12 ≠ 0)
  omega

private theorem exists_lin_lt_two_pow (B : Nat) : ∃ Q : Nat, ∀ q : Nat, Q ≤ q → B * (q + 1) < 2 ^ q := by
  refine ⟨3 * (B + 4), fun q hq => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, q = 3 * (B + 4) + t := ⟨q - 3 * (B + 4), by omega⟩
  induction t with
  | zero =>
    simp only [Nat.add_zero]
    have hlt : B + 5 ≤ 2 ^ (B + 4) := Nat.lt_two_pow_self
    have hpow : (B + 5) ^ 3 ≤ 2 ^ (3 * (B + 4)) := by
      rw [Nat.mul_comm 3, Nat.pow_mul]; exact Nat.pow_le_pow_left hlt 3
    have h2 : (B + 5) * (B + 5) ≥ 3 * B + 14 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h3 : (B + 5) ^ 3 = (B + 5) * ((B + 5) * (B + 5)) := by
      rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm _ (B + 5)]
    have h4 : B * (3 * (B + 4) + 1) < (B + 5) * (3 * B + 14) := by
      have harg : 3 * (B + 4) + 1 = 3 * B + 13 := by omega
      rw [harg, Nat.add_mul]
      have := Nat.mul_le_mul_left B (show 3 * B + 13 ≤ 3 * B + 14 by omega); omega
    have h5 : (B + 5) * (3 * B + 14) ≤ (B + 5) * ((B + 5) * (B + 5)) := Nat.mul_le_mul_left _ h2
    omega
  | succ t ih =>
    have h1 := ih (by omega)
    rw [← Nat.add_assoc, Nat.pow_succ]
    have h2 : B * (3 * (B + 4) + t + 1 + 1) ≤ 2 * (B * (3 * (B + 4) + t + 1)) := by
      rw [Nat.mul_comm 2, Nat.mul_assoc]; exact Nat.mul_le_mul_left B (by omega)
    omega

private theorem exists_mul_pow_lt_two_pow (C e : Nat) :
    ∃ K : Nat, ∀ m : Nat, K ≤ m → C * (m + 1) ^ e < 2 ^ m := by
  let d := e + 1
  obtain ⟨Q, hQ⟩ := exists_lin_lt_two_pow ((C + 1) * (d + 1))
  refine ⟨(d + 1) * Q, fun m hm => ?_⟩
  let q := m / (d + 1)
  have hq : Q ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hm)
  have hm1 : m + 1 ≤ (d + 1) * (q + 1) := by
    have hdm := Nat.div_add_mod m (d + 1); have hml := Nat.mod_lt m (by omega : 0 < d + 1)
    rw [Nat.mul_add, Nat.mul_one]; dsimp only [q]; omega
  have hlin : (C + 1) * (m + 1) < 2 ^ q :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (C + 1) hm1) (by rw [← Nat.mul_assoc]; exact hQ q hq)
  have hpow : ((C + 1) * (m + 1)) ^ d < (2 ^ q) ^ d := Nat.pow_lt_pow_left hlin (by omega)
  have hlhs : C * (m + 1) ^ e ≤ ((C + 1) * (m + 1)) ^ d := by
    rw [Nat.mul_pow, Nat.pow_succ (C + 1), Nat.pow_succ (m + 1)]
    have h1 : C ≤ (C + 1) ^ e * (C + 1) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    have h2 : (m + 1) ^ e ≤ (m + 1) ^ e * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.mul_le_mul h1 h2
  have hrhs : (2 ^ q) ^ d ≤ 2 ^ m := by
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.mul_le_mul_left q (by omega : d ≤ d + 1))
        (by rw [Nat.mul_comm]; exact Nat.mul_div_le m (d + 1)))
  omega

private theorem exists_poly_lt_two_pow_natRoot (C e E : Nat) (hE : 1 ≤ E) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → C * (n + 1) ^ e < 2 ^ (natRoot E n) := by
  obtain ⟨K, hK⟩ := exists_mul_pow_lt_two_pow C (E * e)
  refine ⟨K ^ E, fun n hn => ?_⟩
  have hm : K ≤ natRoot E n := natRoot_ge_of_pow_le hE hn
  have hn1 : n + 1 ≤ (natRoot E n + 1) ^ E := lt_succ_natRoot_pow E n hE
  calc C * (n + 1) ^ e ≤ C * ((natRoot E n + 1) ^ E) ^ e := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn1 e)
    _ = C * (natRoot E n + 1) ^ (E * e) := by rw [← Nat.pow_mul]
    _ < 2 ^ (natRoot E n) := hK (natRoot E n) hm

private theorem exists_poly_lt_two_pow_natRoot_div (C e E D : Nat) (hE : 1 ≤ E) (hD : 1 ≤ D) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → C * (n + 1) ^ e < 2 ^ (natRoot E n / D) := by
  obtain ⟨n₀, hn0⟩ := exists_poly_lt_two_pow_natRoot (2 ^ D * C ^ D) (e * D) E hE
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hn0 n hn
  have h2 : (C * (n + 1) ^ e) ^ D * 2 ^ D < (2 ^ (natRoot E n / D)) ^ D * 2 ^ D := by
    have hl : (C * (n + 1) ^ e) ^ D * 2 ^ D = 2 ^ D * C ^ D * (n + 1) ^ (e * D) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm _ (2 ^ D), Nat.mul_assoc]
    have hr : 2 ^ (natRoot E n) ≤ (2 ^ (natRoot E n / D)) ^ D * 2 ^ D := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      have hdiv := Nat.div_add_mod (natRoot E n) D; have hmod := Nat.mod_lt (natRoot E n) hD
      exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; omega)
    omega
  have h3 : (C * (n + 1) ^ e) ^ D < (2 ^ (natRoot E n / D)) ^ D :=
    Nat.lt_of_mul_lt_mul_right h2
  by_contra hge
  have := Nat.pow_le_pow_left (show 2 ^ (natRoot E n / D) ≤ C * (n + 1) ^ e by omega) D; omega

private theorem natRoot_le_self {e v : Nat} (he : 1 ≤ e) (hv : 1 ≤ v) : natRoot e v ≤ v := by
  by_contra hgt
  have h1 := Nat.pow_lt_pow_left (show v < natRoot e v by omega) (by omega : e ≠ 0)
  have h2 := natRoot_pow_le e v he; have h3 := Nat.pow_le_pow_right hv he; rw [Nat.pow_one] at h3; omega

/-- Shared polynomial-overhead bound for `ac0Frege_tauNW_pullback_to_fOntoPhp`: there exist constants
`C_p, e_p` depending only on `D` such that both `s₀ ≤ C_p * (L + 1) ^ e_p` and the refuter size
`(M * stepsRow + 1) * maxSz + 1 ≤ C_p * (M + 1) ^ 2 * (L + 1) ^ e_p` whenever `k ≤ L`. -/
private theorem khaniki_pullback_poly_overhead {f : ∀ m : Nat, (Fin m → Bool) → Bool}
    (D : Sigma11Pi11Def f) :
    ∃ C_p e_p : Nat, 1 ≤ C_p ∧ ∀ M L k : Nat, k ≤ L →
      let d_row := max D.negDef.body.depth D.posDef.body.depth + 3
      let s₀ := max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L)
      let pwMax := max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L)
      let maxSz := 2 * s₀ * (1 + M * (1 + pwMax)) + 2 * d_row + 2 * L + 2 * k + 64
      let stepsRow := max (relFormulaFregeSteps L k D.negDef.body)
        (relFormulaFregeSteps L k D.posDef.body) + 2
      s₀ ≤ C_p * (L + 1) ^ e_p ∧
      (M * stepsRow + 1) * maxSz + 1 ≤ C_p * (M + 1) ^ 2 * (L + 1) ^ e_p := by
  obtain ⟨C_pw0, e_pw0, _, hpw0⟩ := relFormula_pwSizeBound_poly D.negDef.body
  obtain ⟨C_pw1, e_pw1, _, hpw1⟩ := relFormula_pwSizeBound_poly D.posDef.body
  obtain ⟨C_st0, e_st0, _, hst0⟩ := relFormulaFregeSteps_poly D.negDef.body
  obtain ⟨C_st1, e_st1, _, hst1⟩ := relFormulaFregeSteps_poly D.posDef.body
  let d_row := max D.negDef.body.depth D.posDef.body.depth + 3
  let C_s := max (sigMaxArity D.negDef.sig + 2) (sigMaxArity D.posDef.sig + 2)
  let e_s := max (sigMaxArity D.negDef.sig) (sigMaxArity D.posDef.sig)
  let C_pw := max C_pw0 C_pw1 + 1; let e_pw := max e_pw0 e_pw1
  let C_st := max C_st0 C_st1 + 3; let e_st := max e_st0 e_st1
  let C_m := 4 * C_s * (C_pw + 1) + 2 * d_row + 70; let e_m := e_s + e_pw + 1
  refine ⟨C_st * C_m + C_s + 2, e_st + e_m, by omega, fun M L k hk => ?_⟩; dsimp only
  have h1p : ∀ a, 1 ≤ (L + 1) ^ a := fun a => Nat.pow_pos (Nat.succ_pos L)
  have hs₀_le : max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L) ≤ C_s * (L + 1) ^ e_s :=
    Nat.max_le.mpr ⟨Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)),
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega))⟩
  have hpw_le : max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L) ≤ C_pw * (L + 1) ^ e_pw :=
    Nat.max_le.mpr
      ⟨Nat.le_trans (hpw0 L) (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos L) (Nat.le_max_left _ _))),
       Nat.le_trans (hpw1 L) (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos L) (Nat.le_max_right _ _)))⟩
  have hst_le : max (relFormulaFregeSteps L k D.negDef.body) (relFormulaFregeSteps L k D.posDef.body) + 2 ≤
      C_st * (L + 1) ^ e_st := by
    have hm : max (relFormulaFregeSteps L k D.negDef.body) (relFormulaFregeSteps L k D.posDef.body) ≤
        max C_st0 C_st1 * (L + 1) ^ e_st := Nat.max_le.mpr
      ⟨Nat.le_trans (hst0 L k hk) (Nat.mul_le_mul (Nat.le_max_left _ _)
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))),
       Nat.le_trans (hst1 L k hk) (Nat.mul_le_mul (Nat.le_max_right _ _)
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))⟩
    have := h1p e_st; have : C_st * (L + 1) ^ e_st = max C_st0 C_st1 * (L + 1) ^ e_st + 3 * (L + 1) ^ e_st :=
      Nat.add_mul (max C_st0 C_st1) 3 _; omega
  have hmax_le : 2 * max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L) *
      (1 + M * (1 + max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L))) +
      2 * d_row + 2 * L + 2 * k + 64 ≤ C_m * (M + 1) * (L + 1) ^ e_m := by
    have h1 : 1 + M * (1 + max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L)) ≤
        (M + 1) * ((C_pw + 1) * (L + 1) ^ e_pw) := by
      have hp1 : 1 + max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L) ≤ (C_pw + 1) * (L + 1) ^ e_pw := by
        have := h1p e_pw; rw [Nat.add_mul, Nat.one_mul]; omega
      have hpos : 1 ≤ (C_pw + 1) * (L + 1) ^ e_pw := Nat.mul_pos (by omega) (h1p e_pw)
      rw [Nat.add_mul M 1, Nat.one_mul]; have := Nat.mul_le_mul_left M hp1; omega
    have h2 : 2 * max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L) *
        (1 + M * (1 + max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L))) ≤
        2 * C_s * (C_pw + 1) * (M + 1) * (L + 1) ^ e_m := by
      calc _ ≤ (2 * (C_s * (L + 1) ^ e_s)) * ((M + 1) * ((C_pw + 1) * (L + 1) ^ e_pw)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs₀_le) h1
        _ = 2 * C_s * (C_pw + 1) * (M + 1) * ((L + 1) ^ e_s * (L + 1) ^ e_pw) := by
            rw [← Nat.mul_assoc 2 C_s, Nat.mul_comm (M + 1) ((C_pw + 1) * (L + 1) ^ e_pw),
              Nat.mul_assoc (C_pw + 1), Nat.mul_comm ((L + 1) ^ e_pw) (M + 1), ← Nat.mul_assoc (C_pw + 1),
              Nat.mul_assoc (2 * C_s), Nat.mul_left_comm ((L + 1) ^ e_s),
              ← Nat.mul_assoc (2 * C_s), ← Nat.mul_assoc (2 * C_s)]
        _ ≤ 2 * C_s * (C_pw + 1) * (M + 1) * (L + 1) ^ e_m := by
            rw [← Nat.pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega))
    have htail : 2 * d_row + 2 * L + 2 * k + 64 ≤ (2 * d_row + 68) * (M + 1) * (L + 1) ^ e_m := by
      have hL1 : L + 1 ≤ (L + 1) ^ e_m :=
        Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega : 1 ≤ e_m))
      have hlin : 2 * d_row + 2 * L + 2 * k + 64 ≤ (2 * d_row + 68) * (L + 1) := by
        rw [Nat.mul_add (2 * d_row + 68) L 1, Nat.mul_one]
        have : 4 * L ≤ (2 * d_row + 68) * L := Nat.mul_le_mul_right L (by omega); omega
      rw [Nat.mul_assoc (2 * d_row + 68)]
      exact Nat.le_trans hlin (Nat.mul_le_mul_left _ (Nat.le_trans hL1 (Nat.le_mul_of_pos_left _ (by omega))))
    have hsplit : 2 * C_s * (C_pw + 1) * (M + 1) * (L + 1) ^ e_m +
        (2 * d_row + 68) * (M + 1) * (L + 1) ^ e_m ≤ C_m * (M + 1) * (L + 1) ^ e_m := by
      have hc : 2 * C_s * (C_pw + 1) + (2 * d_row + 68) ≤ C_m := by
        dsimp only [C_m]; have := Nat.mul_le_mul_right (C_pw + 1) (show 2 * C_s ≤ 4 * C_s by omega); omega
      have h1 := Nat.mul_le_mul_right ((M + 1) * (L + 1) ^ e_m) hc
      rw [Nat.add_mul] at h1; simpa only [Nat.mul_assoc] using h1
    omega
  refine ⟨Nat.le_trans hs₀_le (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega))), ?_⟩
  have hms : M * (max (relFormulaFregeSteps L k D.negDef.body) (relFormulaFregeSteps L k D.posDef.body) + 2) + 1 ≤
      (M + 1) * (C_st * (L + 1) ^ e_st) := by
    have := Nat.mul_pos (show 0 < C_st by omega) (h1p e_st)
    rw [Nat.add_mul M 1, Nat.one_mul]; have := Nat.mul_le_mul_left M hst_le; omega
  have hprod := Nat.mul_le_mul hms hmax_le
  have heq : (M + 1) * (C_st * (L + 1) ^ e_st) * (C_m * (M + 1) * (L + 1) ^ e_m) =
      C_st * C_m * (M + 1) ^ 2 * (L + 1) ^ (e_st + e_m) := by
    rw [Nat.pow_two, Nat.pow_add (L + 1) e_st e_m]
    have hA : (M + 1) * (C_st * (L + 1) ^ e_st) = C_st * (M + 1) * (L + 1) ^ e_st := by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    have hB : C_st * (M + 1) * (L + 1) ^ e_st * (C_m * (M + 1) * (L + 1) ^ e_m) =
        (C_st * (M + 1)) * (C_m * (M + 1)) * ((L + 1) ^ e_st * (L + 1) ^ e_m) := by
      rw [Nat.mul_assoc (C_st * (M + 1)), Nat.mul_left_comm ((L + 1) ^ e_st), ← Nat.mul_assoc]
    have hC : (C_st * (M + 1)) * (C_m * (M + 1)) = C_st * C_m * ((M + 1) * (M + 1)) := by
      rw [Nat.mul_assoc C_st, Nat.mul_left_comm (M + 1), ← Nat.mul_assoc]
    rw [hA, hB, hC]
  have hadd : (C_st * C_m + C_s + 2) * (M + 1) ^ 2 * (L + 1) ^ (e_st + e_m) =
      C_st * C_m * (M + 1) ^ 2 * (L + 1) ^ (e_st + e_m) + (C_s + 2) * ((M + 1) ^ 2 * (L + 1) ^ (e_st + e_m)) := by
    rw [Nat.mul_assoc (C_st * C_m + C_s + 2), Nat.add_assoc (C_st * C_m), Nat.add_mul, ← Nat.mul_assoc]
  have hge1 : 1 ≤ (C_s + 2) * ((M + 1) ^ 2 * (L + 1) ^ (e_st + e_m)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) (h1p _))
  rw [heq] at hprod; exact Nat.le_trans (Nat.add_le_add hprod hge1) (by rw [hadd])

-- Shared pullback helper combining Lemma 8 (`khaniki_lemma8_v_two_thirds`), the seed-complement
-- symmetry trick, the `(natRoot 4 v) * (natRoot 3 (v^2) + 1) ≤ v` folding fit inequality, and
-- `ac0Frege_tauNW_pullback_to_fOntoPhp`.
private noncomputable def khaniki_pullback_of_toggle {M N L d : Nat}
    {f : ∀ m : Nat, (Fin m → Bool) → Bool} (D : Sigma11Pi11Def f)
    (A : SparseMatrix M N L) (b : Fin M → Bool) (u : Nat)
    (hu : u + 1 ≤ L) (htog : f L (onesPrefix L u) ≠ f L (onesPrefix L (u + 1)))
    (hv4096 : 4096 ≤ min u (L - u - 1))
    (hM : 2 * M < 2 ^ (natRoot 3 (min u (L - u - 1)) / 48))
    (π : AC0FregeDerivation ([] : CNF (tauNWVars D.negDef.sig D.posDef.sig M N L)) d
      ⟨[], [tauNWFormula A b D.negDef.body D.posDef.body]⟩) :
    let v := min u (L - u - 1)
    let k := natRoot 4 v - 1
    let d_row := max D.negDef.body.depth D.posDef.body.depth + 3
    let s₀ := max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L)
    let pwMax := max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L)
    let maxSz := 2 * s₀ * (1 + M * (1 + pwMax)) + 2 * d_row + 2 * L + 2 * k + 64
    let stepsRow := max (relFormulaFregeSteps L k D.negDef.body)
      (relFormulaFregeSteps L k D.posDef.body) + 2
    { π_ref : AC0FregeRefutation (fOntoPhpCNF k) (max (d + 2) d_row) //
      π_ref.symbolSize ≤ π.symbolSize * s₀ + ((M * stepsRow + 1) * maxSz + 1) } := by
  intro v k d_row s₀ pwMax maxSz stepsRow
  have hv_le_u : v ≤ u := Nat.min_le_left _ _
  have hv_le_hi : v ≤ L - u - 1 := Nat.min_le_right _ _
  have h2v : 2 * v + 1 ≤ L := by omega
  have hL : 1 ≤ L := by omega
  have hk_ge7 : 7 ≤ k := by
    have : 8 ≤ natRoot 4 v := natRoot_ge_of_pow_le (by decide) (by omega : 8 ^ 4 ≤ v)
    dsimp only [k]; omega
  have hk1_eq : k + 1 = natRoot 4 v := by dsimp only [k]; omega
  let Δ := natRoot 3 (v ^ 2)
  have hfit_v : (k + 1) * (Δ + 1) ≤ v := by rw [hk1_eq]; exact natRoot4_mul_natRoot3_sq_succ_le hv4096
  have hΔv : Δ ≤ v := by have : 1 * (Δ + 1) ≤ (k + 1) * (Δ + 1) := Nat.mul_le_mul_right _ (by omega); omega
  have hseed := khaniki_lemma8_v_two_thirds A v (by omega) (by omega) hM
  let α₀ := Classical.choose hseed
  have hα₀ := Classical.choose_spec hseed
  let α : Fin N → Bool := if u ≤ L - u - 1 then α₀ else fun j => !(α₀ j)
  let u₀ : Nat := if u ≤ L - u - 1 then u else u + 1
  have hα_dist : ∀ i : Fin M, natDist u₀ (hammingWeight (A.restrict α i)) ≤ Δ := fun i => by
    have ⟨hlo, hhi⟩ := hα₀ i
    change v ≤ hammingWeight (A.restrict α₀ i) + Δ at hlo
    change hammingWeight (A.restrict α₀ i) ≤ v + Δ at hhi
    dsimp only [α, u₀]; split_ifs with hle
    · have huv : v = u := Nat.min_eq_left hle
      dsimp only [natDist]; split_ifs <;> omega
    · have hrest : A.restrict (fun j => !(α₀ j)) i = fun j => !(A.restrict α₀ i j) := rfl
      rw [hrest]
      have hcomp := hammingWeight_not_add (A.restrict α₀ i)
      have huv : v = L - u - 1 := Nat.min_eq_right (by omega)
      dsimp only [natDist]; split_ifs <;> omega
  let T₀ := if f L (onesPrefix L u) = false then u else u + 1
  let T₁ := if f L (onesPrefix L u) = false then u + 1 else u
  have hf0 : f L (onesPrefix L T₀) = false := by
    dsimp only [T₀]; cases hf : f L (onesPrefix L u) with
    | false => simp [hf]
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      cases hf' : f L (onesPrefix L (u + 1)) with
      | false => rfl | true => exact False.elim (htog (hf.trans hf'.symm))
  have hf1 : f L (onesPrefix L T₁) = true := by
    dsimp only [T₁]; cases hf : f L (onesPrefix L u) with
    | true => simp [hf]
    | false =>
      simp only [↓reduceIte]
      cases hf' : f L (onesPrefix L (u + 1)) with
      | true => rfl | false => exact False.elim (htog (hf.trans hf'.symm))
  refine ac0Frege_tauNW_pullback_to_fOntoPhp D A b hL (by omega) T₀ T₁
    (by dsimp only [T₀]; split_ifs <;> omega) (by dsimp only [T₁]; split_ifs <;> omega) hf0 hf1 α (fun i => ?_) π
  have hd_u := hα_dist i
  have hTi_u : natDist (if b i then T₁ else T₀) u₀ ≤ 1 := by
    dsimp only [T₀, T₁, u₀, natDist]; split_ifs <;> omega
  have hTi_bounds : v ≤ (if b i then T₁ else T₀) ∧ v ≤ L - (if b i then T₁ else T₀) := by
    dsimp only [T₀, T₁]; split_ifs <;> omega
  have hd_tot : natDist (if b i then T₁ else T₀) (hammingWeight (A.restrict α i)) ≤ Δ + 1 := by
    dsimp only [natDist] at hd_u hTi_u ⊢; split_ifs at hd_u hTi_u ⊢ <;> omega
  have hmul := Nat.le_trans (Nat.mul_le_mul_left (k + 1) hd_tot) hfit_v
  exact ⟨Nat.le_trans hmul (Nat.le_trans hTi_bounds.1 (Nat.le_max_left _ _)),
    Nat.le_trans hmul (Nat.le_trans hTi_bounds.2 (Nat.le_max_left _ _))⟩

/-- **Khaniki (CCC '22, Theorem 6 — Part 1: Polynomial Stretch `n^c × n`, `⌊n^{p/q}⌋`-Sparse `A`):**
For any symmetric Boolean function `f` in `Σ¹₁ ∩ Π¹₁` with exponential depth-2 `AC⁰` lower bound
`2 ^ ⌊m ^ (1 / e)⌋ ≤ C * S_{AC⁰₂}(f_m)`, any `AC⁰_d`-Frege depth `d`, and exponents `1 ≤ p < q`,
`1 ≤ c`, there exist `E' = 16 * e * q * 5 ^ (max (d + 2) d_row + 2)` and `n₀` such that for all
`n ≥ n₀`, every `n^c × n` `⌊n^{p/q}⌋`-sparse matrix `A`, and every `b ∉ Range(NW_{f,A})`, every
depth-`d` `AC⁰`-Frege proof of `τ_b(NW_{f,A})` has symbol size at least `2 ^ ⌊n ^ (1 / E')⌋`. -/
theorem khaniki22_thm6_part1_poly_stretch_ac0_frege_lb
    {f : ∀ m : Nat, (Fin m → Bool) → Bool} (D : Sigma11Pi11Def f)
    (e C m₀ : Nat) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hlb : ∀ m, m₀ ≤ m → AC0Depth2LowerBound (f m) ((2 ^ (natRoot e m) + C - 1) / C))
    (d p q c : Nat) (hp : 1 ≤ p) (hpq : p < q) (hc : 1 ≤ c) :
    let d_row := max D.negDef.body.depth D.posDef.body.depth + 3
    let E' := 16 * e * q * 5 ^ (max (d + 2) d_row + 2)
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      let M := n ^ c; let L := natRoot q (n ^ p)
      ∀ (A : SparseMatrix M n L) (b : Fin M → Bool), ¬ InNWRange f A b →
      ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars D.negDef.sig D.posDef.sig M n L)) d
          ⟨[], [tauNWFormula A b D.negDef.body D.posDef.body]⟩,
        2 ^ (natRoot E' n) ≤ π.symbolSize := by
  intro d_row E'
  let d' := max (d + 2) d_row; let E_php := 5 ^ (d' + 2)
  have hEphp : 1 ≤ E_php := Nat.pow_pos (by decide)
  have hq : 1 ≤ q := by omega
  have hE' : 1 ≤ E' := by dsimp only [E']; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) he) hq) hEphp
  obtain ⟨m₁, hm1⟩ := khaniki_lemma7_central_window_toggle (sigma11Def_symmetric D.posDef) e C m₀ he hC hlb
  obtain ⟨C_p, e_p, _, hpoly⟩ := khaniki_pullback_poly_overhead D
  have h6eq : 1 ≤ 6 * e * q := Nat.mul_pos (Nat.mul_pos (by decide) he) hq
  obtain ⟨n₁, hn1⟩ := exists_poly_lt_two_pow_natRoot_div 2 c (6 * e * q) 48 h6eq (by decide)
  obtain ⟨n₂, hn2⟩ := exists_poly_lt_two_pow_natRoot C_p (2 * c + e_p) E' hE'
  refine ⟨max (max (max ((m₁ + 1) ^ q) (4096 ^ (2 * e * q))) (4 ^ E')) (max n₁ (max n₂ 2)), ?_⟩
  intro n hn M L A b _ π
  have hn_pos : 1 ≤ n := by omega
  have hL_ge : natRoot q n ≤ L := natRoot_mono_arg hq (by
    calc n = n ^ 1 := (Nat.pow_one n).symm
      _ ≤ n ^ p := Nat.pow_le_pow_right hn_pos hp)
  have hL_le : L ≤ n := by
    have hpq_le : n ^ p ≤ n ^ q := Nat.pow_le_pow_right hn_pos (by omega)
    have hpow : L ^ q ≤ n ^ q := Nat.le_trans (natRoot_pow_le q (n ^ p) hq) hpq_le
    by_contra hgt; have := Nat.pow_lt_pow_left (show n < L by omega) (by omega : q ≠ 0); omega
  have hm1_L : m₁ ≤ L :=
    Nat.le_trans (by omega) (Nat.le_trans (natRoot_ge_of_pow_le hq (by omega : (m₁ + 1) ^ q ≤ n)) hL_ge)
  obtain ⟨u, hu_lo, hu_hi, htog⟩ := hm1 L hm1_L
  let v := min u (L - u - 1)
  have h2eq : 1 ≤ 2 * e * q := Nat.mul_pos (by omega) hq
  have h8eq : 1 ≤ 8 * e * q := Nat.mul_pos (by omega) hq
  have hr_ge : natRoot (2 * e * q) n ≤ natRoot (2 * e) L :=
    Nat.le_trans (natRoot_le_natRoot_natRoot (2 * e) q n (by omega) hq) (natRoot_mono_arg (by omega) hL_ge)
  have hv_ge : natRoot (2 * e * q) n ≤ v := Nat.le_trans hr_ge (by dsimp only [v]; omega)
  have hv4096 : 4096 ≤ v := Nat.le_trans (natRoot_ge_of_pow_le h2eq (by omega : 4096 ^ (2 * e * q) ≤ n)) hv_ge
  have hM_lt : 2 * M < 2 ^ (natRoot 3 v / 48) := by
    have h1 := hn1 n (by omega)
    have h2 : 2 * M ≤ 2 * (n + 1) ^ c := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_succ n) c)
    have h3 : natRoot (6 * e * q) n ≤ natRoot 3 v := by
      have hmul : 6 * e * q = 3 * (2 * e * q) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [hmul]; exact Nat.le_trans (natRoot_le_natRoot_natRoot 3 (2 * e * q) n (by decide) h2eq)
        (natRoot_mono_arg (by decide) hv_ge)
    exact Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right h3)))
  have hpull := khaniki_pullback_of_toggle D A b u (by omega) htog hv4096 hM_lt π
  let x := natRoot E' n; let k := natRoot 4 v - 1
  have hx4 : 4 ≤ x := natRoot_ge_of_pow_le hE' (by omega)
  have hmk : (2 * x) ^ E_php ≤ k := by
    have h8 : x ^ (2 * E_php) ≤ natRoot (8 * e * q) n := by
      refine natRoot_ge_of_pow_le h8eq ?_
      rw [← Nat.pow_mul, show 2 * E_php * (8 * e * q) = E' by
        calc 2 * E_php * (8 * e * q) = 2 * (8 * e * q) * E_php := by rw [Nat.mul_right_comm]
          _ = (2 * 8) * e * q * E_php := by rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
          _ = E' := rfl]
      exact natRoot_pow_le E' n hE'
    have hk1 : natRoot (8 * e * q) n ≤ k + 1 := by
      have h4 : 8 ≤ natRoot 4 v := natRoot_ge_of_pow_le (by decide) (by omega : 8 ^ 4 ≤ v)
      have heq : k + 1 = natRoot 4 v := by dsimp only [k]; omega
      have hmul : 8 * e * q = 4 * (2 * e * q) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [heq, hmul]
      exact Nat.le_trans (natRoot_le_natRoot_natRoot 4 (2 * e * q) n (by decide) h2eq)
        (natRoot_mono_arg (by decide) hv_ge)
    have h2e : 2 ^ E_php + 1 ≤ x ^ E_php := by
      have h4p : 4 ^ E_php ≤ x ^ E_php := Nat.pow_le_pow_left hx4 E_php
      have h42 : 2 ^ E_php * 2 ≤ 4 ^ E_php := by
        rw [show 4 = 2 * 2 by rfl, Nat.mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hEphp))
      have hpos : 1 ≤ 2 ^ E_php := Nat.pow_pos (by decide); omega
    have hsq : (2 * x) ^ E_php + 1 ≤ x ^ (2 * E_php) := by
      have hxpos : 1 ≤ x ^ E_php := Nat.pow_pos (by omega)
      calc (2 * x) ^ E_php + 1 = 2 ^ E_php * x ^ E_php + 1 := by rw [Nat.mul_pow]
        _ ≤ 2 ^ E_php * x ^ E_php + x ^ E_php := Nat.add_le_add_left hxpos _
        _ = (2 ^ E_php + 1) * x ^ E_php := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ x ^ E_php * x ^ E_php := Nat.mul_le_mul_right _ h2e
        _ = x ^ (2 * E_php) := by rw [← Nat.pow_add, show E_php + E_php = 2 * E_php by omega]
    omega
  have hphp := ac0Frege_fOntoPhp_exp_lower_bound_of_pow d' k (2 * x) (by omega) hmk hpull.1
  have hk_le_L : k ≤ L := by
    have := natRoot_le_self (by decide : 1 ≤ 4) (by omega : 1 ≤ v); have : v ≤ L := by dsimp only [v]; omega
    dsimp only [k]; omega
  obtain ⟨hs0_le, href_le⟩ := hpoly M L k hk_le_L
  let P := C_p * (n + 1) ^ (2 * c + e_p)
  have hP_lt : P < 2 ^ x := hn2 n (by omega)
  have hM1 : (M + 1) ^ 2 ≤ (n + 1) ^ (2 * c) := by
    have hm_le : M + 1 ≤ (n + 1) ^ c := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega : c ≠ 0)
    calc (M + 1) ^ 2 ≤ ((n + 1) ^ c) ^ 2 := Nat.pow_le_pow_left hm_le 2
      _ = (n + 1) ^ (2 * c) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hs0_P : max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L) ≤ P :=
    Nat.le_trans hs0_le (Nat.mul_le_mul_left C_p (Nat.le_trans (Nat.pow_le_pow_left (by omega) e_p)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))))
  have href_P : (M * (max (relFormulaFregeSteps L k D.negDef.body)
      (relFormulaFregeSteps L k D.posDef.body) + 2) + 1) *
      (2 * max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L) *
        (1 + M * (1 + max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L))) +
        2 * d_row + 2 * L + 2 * k + 64) + 1 ≤ P := by
    calc _ ≤ C_p * (M + 1) ^ 2 * (L + 1) ^ e_p := href_le
      _ ≤ C_p * (n + 1) ^ (2 * c) * (n + 1) ^ e_p :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C_p hM1) (Nat.pow_le_pow_left (by omega) e_p)
      _ = P := by rw [Nat.mul_assoc, ← Nat.pow_add]
  have hcomb : 2 ^ (2 * x) ≤ (π.symbolSize + 1) * P := by
    have h1 : 2 ^ (2 * x) ≤ π.symbolSize *
        max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L) +
        ((M * (max (relFormulaFregeSteps L k D.negDef.body)
          (relFormulaFregeSteps L k D.posDef.body) + 2) + 1) *
          (2 * max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L) *
            (1 + M * (1 + max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L))) +
            2 * d_row + 2 * L + 2 * k + 64) + 1) := Nat.le_trans hphp hpull.2
    have h2 : π.symbolSize * max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L) ≤
        π.symbolSize * P := Nat.mul_le_mul_left _ hs0_P
    rw [Nat.add_mul, Nat.one_mul]; omega
  by_contra hlt
  have hmul : (π.symbolSize + 1) * P < 2 ^ x * 2 ^ x :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P (show π.symbolSize + 1 ≤ 2 ^ x by dsimp only [x]; omega))
      (Nat.mul_lt_mul_of_pos_left hP_lt (Nat.pow_pos (by decide)))
  rw [← Nat.pow_add, show x + x = 2 * x by omega] at hmul; omega

/-- **Khaniki (CCC '22, Theorem 6 — Part 2: Exponential Stretch `2^n × n^s`, `n^t`-Sparse `A`):**
For any symmetric Boolean function `f` in `Σ¹₁ ∩ Π¹₁` with exponential depth-2 `AC⁰` lower bound
`2 ^ ⌊m ^ (1 / e)⌋ ≤ C * S_{AC⁰₂}(f_m)`, any depth `d`, and any ratio `r ≥ 1`, there exists `s₀`
(depending only on `d, r, e, D`) such that for all `c`, `s ≥ s₀`, `t` with `s ≤ r * t` and `t ≤ s`,
there exists `n₀` such that for all `n ≥ n₀`, every `2^n × n^s` `n^t`-sparse matrix `A`, and every
`b ∉ Range(NW_{f,A})`, every depth-`d` `AC⁰`-Frege proof of `τ_b(NW_{f,A})` has size `≥ 2 ^ (c * n)`. -/
theorem khaniki22_thm6_part2_exp_stretch_ac0_frege_lb
    {f : ∀ m : Nat, (Fin m → Bool) → Bool} (D : Sigma11Pi11Def f)
    (e C m₀ : Nat) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hlb : ∀ m, m₀ ≤ m → AC0Depth2LowerBound (f m) ((2 ^ (natRoot e m) + C - 1) / C))
    (d r : Nat) (hr : 1 ≤ r) :
    let d_row := max D.negDef.body.depth D.posDef.body.depth + 3
    let E_php := 5 ^ (max (d + 2) d_row + 2)
    let s₀ := r * (8 * e * E_php + 12 * e + 1)
    ∀ (c s t : Nat), s₀ ≤ s → s ≤ r * t → t ≤ s →
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      let M := 2 ^ n; let N := n ^ s; let L := n ^ t
      ∀ (A : SparseMatrix M N L) (b : Fin M → Bool), ¬ InNWRange f A b →
      ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars D.negDef.sig D.posDef.sig M N L)) d
          ⟨[], [tauNWFormula A b D.negDef.body D.posDef.body]⟩,
        2 ^ (c * n) ≤ π.symbolSize := by
  intro d_row E_php s₀ c s t hs hsrt _
  let d' := max (d + 2) d_row
  have hEphp : 25 ≤ E_php :=
    Nat.le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have ht_ge : 8 * e * E_php + 12 * e + 1 ≤ t := by
    by_contra hlt
    have : r * t ≤ r * (8 * e * E_php + 12 * e) := Nat.mul_le_mul_left r (by omega)
    dsimp only [s₀] at hs; rw [Nat.mul_add, Nat.mul_one] at hs; omega
  obtain ⟨m₁, hm1⟩ := khaniki_lemma7_central_window_toggle (sigma11Def_symmetric D.posDef) e C m₀ he hC hlb
  obtain ⟨C_p, e_p, _, hpoly⟩ := khaniki_pullback_poly_overhead D
  obtain ⟨K_p, hKp⟩ := exists_mul_pow_lt_two_pow (9 * C_p) (t * e_p)
  refine ⟨max (max (max (m₁ + 1) 96) ((c + 4) ^ E_php + 4)) K_p, ?_⟩
  intro n hn M N L A b _ π
  have hn_pos : 1 ≤ n := by omega
  have hm1_L : m₁ ≤ L := by
    calc m₁ ≤ n := by omega
      _ = n ^ 1 := (Nat.pow_one n).symm
      _ ≤ n ^ t := Nat.pow_le_pow_right hn_pos (by omega)
  obtain ⟨u, hu_lo, hu_hi, htog⟩ := hm1 L hm1_L
  let v := min u (L - u - 1)
  have hv_ge : n ^ (4 * E_php + 6) ≤ v := by
    have hrL : n ^ (4 * E_php + 6) ≤ natRoot (2 * e) L := by
      refine natRoot_ge_of_pow_le (by omega) ?_
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right hn_pos (by
        have hmul : (4 * E_php + 6) * (2 * e) = 8 * e * E_php + 12 * e := by
          rw [Nat.add_mul, Nat.mul_comm (4 * E_php) (2 * e), ← Nat.mul_assoc (2 * e) 4 E_php,
            Nat.mul_comm (2 * e) 4, ← Nat.mul_assoc 4 2 e, ← Nat.mul_assoc 6 2 e]
        omega)
    exact Nat.le_trans hrL (Nat.le_min.mpr ⟨hu_lo, by omega⟩)
  have hv4096 : 4096 ≤ v := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12)
    (Nat.le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ n) 12)
      (Nat.le_trans (Nat.pow_le_pow_right hn_pos (by omega : 12 ≤ 4 * E_php + 6)) hv_ge))
  have hM_lt : 2 * M < 2 ^ (natRoot 3 v / 48) := by
    have h3 : n ^ 2 ≤ natRoot 3 v := by
      refine natRoot_ge_of_pow_le (by decide) ?_
      rw [← Nat.pow_mul]; exact Nat.le_trans (Nat.pow_le_pow_right hn_pos (by omega : 2 * 3 ≤ 4 * E_php + 6)) hv_ge
    have hdiv : n + 1 < n ^ 2 / 48 := by
      refine (Nat.lt_div_iff_mul_lt (by decide : 0 < 48)).mpr ?_
      have : (n + 1) * 48 ≤ n * 96 := by omega
      have h96 : n * 96 ≤ n * n := Nat.mul_le_mul_left n (by omega)
      rw [Nat.pow_two]; omega
    have h2M : 2 * M = 2 ^ (n + 1) := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2M]; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_of_lt_of_le hdiv (Nat.div_le_div_right h3))
  have hpull := khaniki_pullback_of_toggle D A b u (by omega) htog hv4096 hM_lt π
  let m := (c + 3) * n; let k := natRoot 4 v - 1
  have hmk : m ^ E_php ≤ k := by
    have hk1 : n ^ (E_php + 1) ≤ k + 1 := by
      have h4 : 8 ≤ natRoot 4 v := natRoot_ge_of_pow_le (by decide) (by omega : 8 ^ 4 ≤ v)
      have heq : k + 1 = natRoot 4 v := by dsimp only [k]; omega
      rw [heq]; refine natRoot_ge_of_pow_le (by decide) ?_
      rw [← Nat.pow_mul]
      exact Nat.le_trans (Nat.pow_le_pow_right hn_pos (by omega : (E_php + 1) * 4 ≤ 4 * E_php + 6)) hv_ge
    have hstep : m ^ E_php + 1 ≤ n ^ (E_php + 1) := by
      have hlt : (c + 3) ^ E_php + 1 ≤ (c + 4) ^ E_php :=
        Nat.pow_lt_pow_left (by omega : c + 3 < c + 4) (by omega)
      have hn_pos_p : 1 ≤ n ^ E_php := Nat.pow_pos hn_pos
      calc m ^ E_php + 1 = (c + 3) ^ E_php * n ^ E_php + 1 := by dsimp only [m]; rw [Nat.mul_pow]
        _ ≤ (c + 3) ^ E_php * n ^ E_php + n ^ E_php := Nat.add_le_add_left hn_pos_p _
        _ = ((c + 3) ^ E_php + 1) * n ^ E_php := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (c + 4) ^ E_php * n ^ E_php := Nat.mul_le_mul_right _ hlt
        _ ≤ n * n ^ E_php := Nat.mul_le_mul_right _ (by omega)
        _ = n ^ (E_php + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
    omega
  have hm4 : 4 ≤ m := by
    dsimp only [m]; have : 3 * n ≤ (c + 3) * n := Nat.mul_le_mul_right n (by omega); omega
  have hphp := ac0Frege_fOntoPhp_exp_lower_bound_of_pow d' k m hm4 hmk hpull.1
  have hk_le_L : k ≤ L := by
    have := natRoot_le_self (by decide : 1 ≤ 4) (by omega : 1 ≤ v); have : v ≤ L := by dsimp only [v]; omega
    dsimp only [k]; omega
  obtain ⟨hs0_le, href_le⟩ := hpoly M L k hk_le_L
  let P_L := C_p * (L + 1) ^ e_p
  have h9PL : 9 * P_L < 2 ^ n := by
    have hL1 : L + 1 ≤ (n + 1) ^ t := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega : t ≠ 0)
    calc 9 * P_L ≤ 9 * (C_p * ((n + 1) ^ t) ^ e_p) :=
          Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left C_p (Nat.pow_le_pow_left hL1 e_p))
      _ = 9 * C_p * (n + 1) ^ (t * e_p) := by rw [← Nat.pow_mul, Nat.mul_assoc]
      _ < 2 ^ n := hKp n (by omega)
  by_contra hlt
  have hM1sq : (M + 1) ^ 2 ≤ 4 * 2 ^ (2 * n) := by
    have h1 : M + 1 ≤ 2 * 2 ^ n := by dsimp only [M]; have : 1 ≤ 2 ^ n := Nat.pow_pos (by decide); omega
    calc (M + 1) ^ 2 ≤ (2 * 2 ^ n) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * 2 ^ (2 * n) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n 2]
  have h1 : 2 ^ m ≤ π.symbolSize *
      max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L) +
      ((M * (max (relFormulaFregeSteps L k D.negDef.body)
        (relFormulaFregeSteps L k D.posDef.body) + 2) + 1) *
        (2 * max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L) *
          (1 + M * (1 + max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L))) +
          2 * d_row + 2 * L + 2 * k + 64) + 1) := Nat.le_trans hphp hpull.2
  have hbound : π.symbolSize * P_L + (M + 1) ^ 2 * P_L < 2 ^ m := by
    have hA : π.symbolSize * P_L ≤ 2 ^ (c * n) * 2 ^ (2 * n) * P_L :=
      Nat.mul_le_mul_right P_L (Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    have hB : (M + 1) ^ 2 * P_L ≤ 4 * (2 ^ (c * n) * 2 ^ (2 * n)) * P_L :=
      Nat.mul_le_mul_right P_L
        (Nat.le_trans hM1sq (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))))
    have hsum : π.symbolSize * P_L + (M + 1) ^ 2 * P_L ≤ 2 ^ (c * n + 2 * n) * (9 * P_L) := by
      rw [Nat.pow_add]
      have h5 : 5 * (2 ^ (c * n) * 2 ^ (2 * n)) * P_L ≤ 2 ^ (c * n) * 2 ^ (2 * n) * (9 * P_L) := by
        calc 5 * (2 ^ (c * n) * 2 ^ (2 * n)) * P_L = 2 ^ (c * n) * 2 ^ (2 * n) * (5 * P_L) := by
              rw [Nat.mul_comm 5, Nat.mul_assoc]
          _ ≤ 2 ^ (c * n) * 2 ^ (2 * n) * (9 * P_L) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right P_L (by decide))
      have h14 : 2 ^ (c * n) * 2 ^ (2 * n) * P_L + 4 * (2 ^ (c * n) * 2 ^ (2 * n)) * P_L =
          5 * (2 ^ (c * n) * 2 ^ (2 * n)) * P_L := by
        rw [← Nat.add_mul, show 2 ^ (c * n) * 2 ^ (2 * n) + 4 * (2 ^ (c * n) * 2 ^ (2 * n)) =
          5 * (2 ^ (c * n) * 2 ^ (2 * n)) by omega]
      omega
    have hlt2 := Nat.mul_lt_mul_of_pos_left h9PL (Nat.pow_pos (by decide : 0 < 2) (n := c * n + 2 * n))
    rw [← Nat.pow_add, show c * n + 2 * n + n = m by dsimp only [m]; rw [Nat.add_mul]; omega] at hlt2
    omega
  have h1' : π.symbolSize * max (relSubstSizeBound D.negDef.sig L) (relSubstSizeBound D.posDef.sig L) ≤
      π.symbolSize * P_L := Nat.mul_le_mul_left _ hs0_le
  have h2' : C_p * (M + 1) ^ 2 * (L + 1) ^ e_p = (M + 1) ^ 2 * P_L := by
    dsimp only [P_L]; rw [Nat.mul_comm C_p, Nat.mul_assoc]
  have htot : 2 ^ m ≤ π.symbolSize * P_L + (M + 1) ^ 2 * P_L :=
    Nat.le_trans h1 (Nat.add_le_add h1' (h2' ▸ href_le))
  omega

private theorem parity_lb_adapt (m : Nat) (hm : 1 ≤ m) :
    AC0Depth2LowerBound (parityFn m) ((2 ^ (natRoot 1 m) + 2 - 1) / 2) := by
  have h1 : natRoot 1 m = m := by
    have hle := natRoot_pow_le 1 m (by decide); have hlt := lt_succ_natRoot_pow 1 m (by decide)
    simp only [Nat.pow_one] at hle hlt; omega
  have h2 : (2 ^ natRoot 1 m + 2 - 1) / 2 = 2 ^ (m - 1) := by
    rw [h1, show 2 ^ m = 2 * 2 ^ (m - 1) by rw [Nat.mul_comm 2, ← Nat.pow_succ]; congr 1; omega]; omega
  rw [h2]; exact parityFn_depth2_exp_lb m hm

/-- **Unconditional Exponential `AC⁰_d`-Frege Lower Bound for `τ_b(NW_{Parity, A})` (Part 1):**
Instantiates Theorem 6 Part 1 with `paritySigma11Pi11Def` and `parityFn_depth2_exp_lb`. -/
theorem khaniki22_parity_part1_ac0_frege_lb (d p q c : Nat) (hp : 1 ≤ p) (hpq : p < q) (hc : 1 ≤ c) :
    let d_row := max paritySigma11Pi11Def.negDef.body.depth paritySigma11Pi11Def.posDef.body.depth + 3
    let E' := 16 * 1 * q * 5 ^ (max (d + 2) d_row + 2)
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      let M := n ^ c; let L := natRoot q (n ^ p)
      ∀ (A : SparseMatrix M n L) (b : Fin M → Bool), ¬ InNWRange parityFn A b →
      ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars [2] [2] M n L)) d
          ⟨[], [tauNWFormula A b parityNegBody parityPosBody]⟩,
        2 ^ (natRoot E' n) ≤ π.symbolSize :=
  khaniki22_thm6_part1_poly_stretch_ac0_frege_lb paritySigma11Pi11Def 1 2 1 (by decide) (by decide)
    parity_lb_adapt d p q c hp hpq hc

/-- **Unconditional Exponential `AC⁰_d`-Frege Lower Bound for `τ_b(NW_{Parity, A})` (Part 2):**
Instantiates Theorem 6 Part 2 with `paritySigma11Pi11Def` and `parityFn_depth2_exp_lb`. -/
theorem khaniki22_parity_part2_ac0_frege_lb (d r : Nat) (hr : 1 ≤ r) :
    let d_row := max paritySigma11Pi11Def.negDef.body.depth paritySigma11Pi11Def.posDef.body.depth + 3
    let s₀ := r * (8 * 1 * 5 ^ (max (d + 2) d_row + 2) + 12 * 1 + 1)
    ∀ (c s t : Nat), s₀ ≤ s → s ≤ r * t → t ≤ s →
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      let M := 2 ^ n; let N := n ^ s; let L := n ^ t
      ∀ (A : SparseMatrix M N L) (b : Fin M → Bool), ¬ InNWRange parityFn A b →
      ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars [2] [2] M N L)) d
          ⟨[], [tauNWFormula A b parityNegBody parityPosBody]⟩,
        2 ^ (c * n) ≤ π.symbolSize :=
  khaniki22_thm6_part2_exp_stretch_ac0_frege_lb paritySigma11Pi11Def 1 2 1 (by decide) (by decide)
    parity_lb_adapt d r hr

/-- **Unconditional Exponential `AC⁰_d`-Frege Lower Bound for `τ_b(NW_{Majority, A})` (Part 1):**
Instantiates Theorem 6 Part 1 with `majoritySigma11Pi11Def` and `majorityFn_depth2_exp_lb`. -/
theorem khaniki22_majority_part1_ac0_frege_lb (d p q c : Nat) (hp : 1 ≤ p) (hpq : p < q) (hc : 1 ≤ c) :
    let d_row := max majoritySigma11Pi11Def.negDef.body.depth majoritySigma11Pi11Def.posDef.body.depth + 3
    let E' := 16 * 2 * q * 5 ^ (max (d + 2) d_row + 2)
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      let M := n ^ c; let L := natRoot q (n ^ p)
      ∀ (A : SparseMatrix M n L) (b : Fin M → Bool), ¬ InNWRange majorityFn A b →
      ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars [2] [2] M n L)) d
          ⟨[], [tauNWFormula A b majorityNegBody majorityPosBody]⟩,
        2 ^ (natRoot E' n) ≤ π.symbolSize :=
  khaniki22_thm6_part1_poly_stretch_ac0_frege_lb majoritySigma11Pi11Def 2 1 16 (by decide) (by decide)
    (fun m hm => by simpa only [Nat.add_sub_cancel, Nat.div_one] using majorityFn_depth2_exp_lb m hm)
    d p q c hp hpq hc

/-- **Unconditional Exponential `AC⁰_d`-Frege Lower Bound for `τ_b(NW_{Majority, A})` (Part 2):**
Instantiates Theorem 6 Part 2 with `majoritySigma11Pi11Def` and `majorityFn_depth2_exp_lb`. -/
theorem khaniki22_majority_part2_ac0_frege_lb (d r : Nat) (hr : 1 ≤ r) :
    let d_row := max majoritySigma11Pi11Def.negDef.body.depth majoritySigma11Pi11Def.posDef.body.depth + 3
    let s₀ := r * (8 * 2 * 5 ^ (max (d + 2) d_row + 2) + 12 * 2 + 1)
    ∀ (c s t : Nat), s₀ ≤ s → s ≤ r * t → t ≤ s →
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      let M := 2 ^ n; let N := n ^ s; let L := n ^ t
      ∀ (A : SparseMatrix M N L) (b : Fin M → Bool), ¬ InNWRange majorityFn A b →
      ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars [2] [2] M N L)) d
          ⟨[], [tauNWFormula A b majorityNegBody majorityPosBody]⟩,
        2 ^ (c * n) ≤ π.symbolSize :=
  khaniki22_thm6_part2_exp_stretch_ac0_frege_lb majoritySigma11Pi11Def 2 1 16 (by decide) (by decide)
    (fun m hm => by simpa only [Nat.add_sub_cancel, Nat.div_one] using majorityFn_depth2_exp_lb m hm) d r hr

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    have hx_mem : x ∈ l₂ := hsub x List.mem_cons_self
    have hrec := nodup_subset_length_le xs (l₂.erase x) hxs_nd fun y hy =>
      (List.mem_erase_of_ne (fun heq => by subst heq; exact hx_not hy)).mpr
        (hsub y (List.mem_cons_of_mem x hy))
    have hlen := List.length_erase_of_mem hx_mem
    have hpos : 0 < l₂.length := List.length_pos_of_mem hx_mem
    simp only [List.length_cons]; omega

private theorem filter_not_add_filter {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !(p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hp : p a <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- **Khaniki (CCC '22, Corollary 13 — Krajíček Problem 19.4.5, Hard Random Tautologies):**
For `M = n ^ c`, `N = n`, `L = natRoot q (n ^ p)` (`1 ≤ p < q`, `1 ≤ c`), at least `2 ^ M - 2 ^ N`
of all `2 ^ M` target strings `w ∈ wordsOfLen M` lie outside `Range(NW_{f,A})`, and every such
target yields a tautology `τ_w(NW_{f,A})` requiring `AC⁰_d`-Frege proof size `≥ 2 ^ ⌊n ^ (1 / E')⌋`. -/
theorem khaniki22_cor13_random_tau_hard
    {f : ∀ m : Nat, (Fin m → Bool) → Bool} (D : Sigma11Pi11Def f)
    (e C m₀ : Nat) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hlb : ∀ m, m₀ ≤ m → AC0Depth2LowerBound (f m) ((2 ^ (natRoot e m) + C - 1) / C))
    (d p q c : Nat) (hp : 1 ≤ p) (hpq : p < q) (hc : 1 ≤ c) :
    let d_row := max D.negDef.body.depth D.posDef.body.depth + 3
    let E' := 16 * e * q * 5 ^ (max (d + 2) d_row + 2)
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      let M := n ^ c; let L := natRoot q (n ^ p)
      ∀ (A : SparseMatrix M n L),
        let outside := (wordsOfLen M).filter fun w =>
          !((wordsOfLen n).any fun s => decide (vecToWord (nwGenRel f A (wordAssignment s)) = w))
        2 ^ M ≤ outside.length + 2 ^ n ∧
        ∀ w ∈ outside,
          ¬ InNWRange f A (wordAssignment w) ∧
          ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars D.negDef.sig D.posDef.sig M n L)) d
              ⟨[], [tauNWFormula A (wordAssignment w) D.negDef.body D.posDef.body]⟩,
            2 ^ (natRoot E' n) ≤ π.symbolSize := by
  intro d_row E'
  obtain ⟨n₀, hn0⟩ := khaniki22_thm6_part1_poly_stretch_ac0_frege_lb D e C m₀ he hC hlb d p q c hp hpq hc
  refine ⟨n₀, ?_⟩; intro n hn M L A outside
  let ws := wordsOfLen M
  let P : List Bool → Bool := fun w =>
    !((wordsOfLen n).any fun s => decide (vecToWord (nwGenRel f A (wordAssignment s)) = w))
  let img := (wordsOfLen n).map fun s => vecToWord (nwGenRel f A (wordAssignment s))
  have hword_vec : ∀ {k : Nat} (α : Fin k → Bool), wordAssignment (vecToWord α) = α := fun α =>
    funext fun j => by
      dsimp only [wordAssignment, vecToWord, OracleCircuit.lookup]
      rw [List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]
  have hvec_word : ∀ {k : Nat} (w : List Bool), w.length = k → vecToWord (wordAssignment (m := k) w) = w :=
    fun w hw => List.ext_getElem (by rw [vecToWord_length, hw]) fun i h1 h2 => by
      simp only [vecToWord, wordAssignment, OracleCircuit.lookup, List.getElem_ofFn,
        List.getElem?_eq_getElem h2, Option.getD_some]
  refine ⟨?_, fun w hw => ?_⟩
  · have hsub : ∀ w ∈ ws.filter (fun x => !(P x)), w ∈ img := fun w hw => by
      have hany : (wordsOfLen n).any (fun s => decide (vecToWord (nwGenRel f A (wordAssignment s)) = w)) = true := by
        have hnp := (List.mem_filter.mp hw).2; dsimp only [P] at hnp; simpa using hnp
      obtain ⟨s, hs, heq⟩ := List.any_eq_true.mp hany; exact List.mem_map.mpr ⟨s, hs, of_decide_eq_true heq⟩
    have := nodup_subset_length_le (ws.filter fun x => !(P x)) img (List.Nodup.filter _ (wordsOfLen_nodup M)) hsub
    have := filter_not_add_filter P ws; have : ws.length = 2 ^ M := wordsOfLen_length M
    have : img.length = 2 ^ n := by dsimp only [img]; rw [List.length_map, wordsOfLen_length n]
    change 2 ^ M ≤ (ws.filter P).length + 2 ^ n; omega
  · have ⟨hmem, hPw⟩ := List.mem_filter.mp hw
    have hout : ¬ InNWRange f A (wordAssignment w) := fun ⟨α, hα⟩ => by
      have hany : (wordsOfLen n).any (fun s => decide (vecToWord (nwGenRel f A (wordAssignment s)) = w)) = true :=
        List.any_eq_true.mpr ⟨vecToWord α, (mem_wordsOfLen_iff n _).mpr (vecToWord_length α),
          decide_eq_true (by rw [hword_vec α, hα, hvec_word w ((mem_wordsOfLen_iff M w).mp hmem)])⟩
      rw [hany] at hPw; cases hPw
    exact ⟨hout, fun π => hn0 n hn A (wordAssignment w) hout π⟩

/-- Advice-class truth table computed by `NW_{f,A}` on seed `w : Fin N → Bool`. -/
def nwAdviceClass {M N L : Nat} (f : ∀ k : Nat, (Fin k → Bool) → Bool)
    (A : SparseMatrix M N L) (w : Fin N → Bool) : Fin M → Bool :=
  nwGenRel f A w

/-- Witness predicate certifying that every bit `i` of `nwAdviceClass f A w` has both a `Σ¹₁`
(`D.posDef`, when bit is `true`) and `Π¹₁` (`D.negDef`, when bit is `false`) bounded-depth `AC⁰`
certificate of size `≤ B` (modeling the `(NP ∩ coNP)/poly` advice-circuit class of Problem 19.6.1). -/
def HasSigma11Pi11RowWitnesses {M N L : Nat} {f : ∀ k : Nat, (Fin k → Bool) → Bool}
    (D : Sigma11Pi11Def f) (A : SparseMatrix M N L) (w : Fin N → Bool) (B : Nat) : Prop :=
  ∀ i : Fin M,
    ((nwAdviceClass f A w i = true → ∃ w₁, (RelStructure.mk (A.restrict w i) w₁).sat D.posDef.body Fin.elim0) ∧
     (nwAdviceClass f A w i = false → ∃ w₀, (RelStructure.mk (A.restrict w i) w₀).sat D.negDef.body Fin.elim0)) ∧
    max (D.negDef.body.pwSizeBound L) (D.posDef.body.pwSizeBound L) ≤ B

/-- **Khaniki (CCC '22 — Krajíček Problem 19.6.1, `(NP ∩ coNP)/poly` Advice Unprovability):**
Under the exponential-stretch hypotheses of Theorem 6 Part 2 (`M = 2^n`, `N = n^s`, `L = n^t`),
every `nwAdviceClass f A w` enjoys polynomial-in-`n` `Σ¹₁ ∩ Π¹₁` (`(NP ∩ coNP)/poly`) row
witnesses, `¬ InNWRange f A b ↔ ∀ w, nwAdviceClass f A w ≠ b`, and proving `τ_b(NW_{f,A})` in
depth-`d` `AC⁰`-Frege requires symbol size at least `2 ^ (c * n)`. -/
theorem khaniki22_np_inter_conp_poly_unprovability
    {f : ∀ m : Nat, (Fin m → Bool) → Bool} (D : Sigma11Pi11Def f)
    (e C m₀ : Nat) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hlb : ∀ m, m₀ ≤ m → AC0Depth2LowerBound (f m) ((2 ^ (natRoot e m) + C - 1) / C))
    (d r : Nat) (hr : 1 ≤ r) :
    let d_row := max D.negDef.body.depth D.posDef.body.depth + 3
    let s₀ := r * (8 * e * 5 ^ (max (d + 2) d_row + 2) + 12 * e + 1)
    ∀ (c s t : Nat), s₀ ≤ s → s ≤ r * t → t ≤ s →
    ∃ C_cert e_cert n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      let M := 2 ^ n; let N := n ^ s; let L := n ^ t
      ∀ (A : SparseMatrix M N L) (b : Fin M → Bool),
        (∀ w : Fin N → Bool, HasSigma11Pi11RowWitnesses D A w (C_cert * (n + 1) ^ e_cert)) ∧
        (¬ InNWRange f A b ↔ ∀ w : Fin N → Bool, nwAdviceClass f A w ≠ b) ∧
        (¬ InNWRange f A b →
          ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars D.negDef.sig D.posDef.sig M N L)) d
              ⟨[], [tauNWFormula A b D.negDef.body D.posDef.body]⟩,
            2 ^ (c * n) ≤ π.symbolSize) := by
  intro d_row s₀ c s t hs hsrt hts
  obtain ⟨n₀, hn0⟩ := khaniki22_thm6_part2_exp_stretch_ac0_frege_lb D e C m₀ he hC hlb d r hr c s t hs hsrt hts
  obtain ⟨C0, e0, _, hpw0⟩ := relFormula_pwSizeBound_poly D.negDef.body
  obtain ⟨C1, e1, _, hpw1⟩ := relFormula_pwSizeBound_poly D.posDef.body
  refine ⟨max C0 C1, t * max e0 e1, max n₀ 1, fun n hn A b => ⟨fun w i => ⟨⟨fun ht => ?_, fun hf => ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · exact (D.posDef.spec (n ^ t) (A.restrict w i)).mp ht
  · exact (D.negDef.spec (n ^ t) (A.restrict w i)).mp (by simp [nwAdviceClass, nwGenRel] at hf ⊢; exact hf)
  · have hL1 : n ^ t + 1 ≤ (n + 1) ^ t := by
      have ht_pos : 1 ≤ t := by
        by_contra h0; have : r * t = 0 := by rw [show t = 0 by omega, Nat.mul_zero]
        dsimp only [s₀] at hs
        have := Nat.mul_pos hr (show 0 < 8 * e * 5 ^ (max (d + 2) d_row + 2) + 12 * e + 1 by omega); omega
      exact Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)
    have hpow_pos : 0 < (n + 1) ^ t := Nat.pow_pos (by omega)
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (hpw0 _) (Nat.le_trans (Nat.mul_le_mul (Nat.le_max_left C0 C1)
        (Nat.le_trans (Nat.pow_le_pow_left hL1 e0)
          (Nat.pow_le_pow_right hpow_pos (Nat.le_max_left e0 e1)))) (by rw [← Nat.pow_mul])),
       Nat.le_trans (hpw1 _) (Nat.le_trans (Nat.mul_le_mul (Nat.le_max_right C0 C1)
        (Nat.le_trans (Nat.pow_le_pow_left hL1 e1)
          (Nat.pow_le_pow_right hpow_pos (Nat.le_max_right e0 e1)))) (by rw [← Nat.pow_mul]))⟩
  · exact ⟨fun hno w hw => hno ⟨w, hw⟩, fun hall ⟨w, hw⟩ => hall w hw⟩
  · exact fun hout π => hn0 n (by omega) A b hout π

/-! ## Section 7: Cross-Module Bridges, Complexity-Barrier Atlas & Isolated Peano Capstone -/

/-- **Peano-Free Bridges & Four-Barrier Atlas (`khaniki22_nw_ac0_frege_bridges_and_barriers_atlas`):**
Pairs Khaniki's unconditional `AC⁰_d`-Frege lower bounds for Nisan–Wigderson tautologies
(Theorem 6 Parts 1 & 2, unconditional `Parity` and `Majority` instantiations, Corollary 13, and
Problem 19.6.1) with the repository's Peano-free proof-complexity generator, bounded-arithmetic,
and complexity-barrier theorems:
1. `ProofComplexityGenerators`: hard generators preclude polynomially bounded proof systems.
2. `AC0FregePHPLowerBound`: Ajtai–Krajíček–Pudlák–Woods exponential `AC⁰`-Frege `PHP` lower
   bounds and `V⁰` independence of `PHP`.
3. `SecondOrderBoundedArithHierarchy`: Cook–Nguyen bounded reverse-mathematics separation
   `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`.
4. `AlgebrizationBarrier` & `NaturalProofsBarrier`: relativization, Razborov–Rudich natural proofs,
   and Aaronson–Wigderson algebrization barriers.
5. `PichVTC0AndVNC1Unprovability`: unconditional `V⁰` witnessed-LB impossibility and `VTC⁰`/`VNC¹`
   collapse and KPT unprovability barriers.
6. `GrandBarrierSynthesis`: choice-free constructive circuit lower bounds. -/
theorem khaniki22_nw_ac0_frege_bridges_and_barriers_atlas :
    -- (1) Khaniki Theorem 6 Part 1 & Part 2 instantiated unconditionally for Parity and Majority:
    (∀ d p q c : Nat, 1 ≤ p → p < q → 1 ≤ c →
      let d_row := max paritySigma11Pi11Def.negDef.body.depth paritySigma11Pi11Def.posDef.body.depth + 3
      let E' := 16 * 1 * q * 5 ^ (max (d + 2) d_row + 2)
      ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
        let M := n ^ c; let L := natRoot q (n ^ p)
        ∀ (A : SparseMatrix M n L) (b : Fin M → Bool), ¬ InNWRange parityFn A b →
        ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars [2] [2] M n L)) d
            ⟨[], [tauNWFormula A b parityNegBody parityPosBody]⟩,
          2 ^ (natRoot E' n) ≤ π.symbolSize) ∧
    (∀ d r : Nat, 1 ≤ r →
      let d_row := max majoritySigma11Pi11Def.negDef.body.depth majoritySigma11Pi11Def.posDef.body.depth + 3
      let s₀ := r * (8 * 2 * 5 ^ (max (d + 2) d_row + 2) + 12 * 2 + 1)
      ∀ (c s t : Nat), s₀ ≤ s → s ≤ r * t → t ≤ s →
      ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
        let M := 2 ^ n; let N := n ^ s; let L := n ^ t
        ∀ (A : SparseMatrix M N L) (b : Fin M → Bool), ¬ InNWRange majorityFn A b →
        ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars [2] [2] M N L)) d
            ⟨[], [tauNWFormula A b majorityNegBody majorityPosBody]⟩,
          2 ^ (c * n) ≤ π.symbolSize) ∧
    -- (2) Proof-complexity generators & non-polynomial boundedness:
    (∀ (P : PNP.BoundedDepthFregeAndInterpolation.CNFProofSystem)
        (g : PNP.ProofComplexityGenerators.PCGen),
      PNP.ProofComplexityGenerators.HardFor P g →
      ¬ PNP.ProofComplexityGenerators.PolyBoundedSystem P) ∧
    -- (3) Ajtai–KPW `AC⁰`-Frege `PHP` exponential lower bound & `V⁰ ⊬ PHP`:
    ((∀ d : Nat,
        let E := 5 ^ (d + 2)
        let N₀ := 4 ^ E
        ∀ n : Nat, N₀ ≤ n → ∀ π : AC0FregeRefutation (phpCNF n) d,
          4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize) ∧
      IsEmpty (V0Proof [] [phpSigmaB0Form])) ∧
    -- (4) Cook–Nguyen `V⁰ ⊊ VTC⁰` bounded reverse-mathematics separation:
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    -- (5) Razborov–Rudich natural proofs & algebrization barriers:
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (6) Pich `V⁰` witnessed circuit-LB impossibility & constructive Shannon/Kannan separations:
    ((∀ (lenTerm : NumTerm) (fBit : SigmaB0Form),
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 +
            PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun d p q c hp hpq hc => khaniki22_parity_part1_ac0_frege_lb d p q c hp hpq hc,
   fun d r hr => khaniki22_majority_part2_ac0_frege_lb d r hr,
   fun _ _ h => PNP.ProofComplexityGenerators.hard_generator_implies_not_poly_bounded h,
   ⟨ac0_frege_php_exponential_lower_bound, v0_cannot_prove_php⟩,
   ⟨PNP.SecondOrderBoundedArith.v0_strictly_below_vtc0.2.2.1,
    PNP.SecondOrderBoundedArith.v0_strictly_below_vtc0.2.2.2.1⟩,
   ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2⟩,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Isolated Peano-Consistent Capstone (`khaniki22_nw_ac0_frege_peano_capstone`):**
The sole declaration in the Khaniki formalization carrying `[FFL.Entailment.Consistent Peano]`,
pairing the unconditional `AC⁰_d`-Frege Nisan–Wigderson lower bounds with the full Peano-consistent
four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem khaniki22_nw_ac0_frege_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ d p q c : Nat, 1 ≤ p → p < q → 1 ≤ c →
      let d_row := max paritySigma11Pi11Def.negDef.body.depth paritySigma11Pi11Def.posDef.body.depth + 3
      let E' := 16 * 1 * q * 5 ^ (max (d + 2) d_row + 2)
      ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
        let M := n ^ c; let L := natRoot q (n ^ p)
        ∀ (A : SparseMatrix M n L) (b : Fin M → Bool), ¬ InNWRange parityFn A b →
        ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars [2] [2] M n L)) d
            ⟨[], [tauNWFormula A b parityNegBody parityPosBody]⟩,
          2 ^ (natRoot E' n) ≤ π.symbolSize) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨khaniki22_nw_ac0_frege_bridges_and_barriers_atlas.1,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.1⟩

end PNP.Khaniki22V10NonstandardNWHardness
