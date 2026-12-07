/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FR96RationalSymPolyClosureCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fortnow–Reingold (1996): `P^{PP}_{tt} = PP`, `PP^{PP}_{tt} = PP`, and Consequences

This module derives the main complexity-theoretic and circuit-theoretic consequences of the
Fortnow–Reingold polynomial-arity truth-table compilation lemma (`PNP.FR96RationalSymPolyClosureCore`):

1. **Section 1 — Witness-Table Complexity Classes and Theorem 1 (`P^{PP}_{tt} = PP`):**
   - Defines polynomial-bit witness-table language families `InPPFamily`, `InBinaryPPFamily`
     (proving exact equivalence `inBinaryPPFamily_iff_inPPFamily`), `InPTT_PPFamily` (`P^{PP}_{tt}`),
     `InBPPTT_PPFamily` (`BPP^{PP}_{tt}`), `InPPTT_PPFamily` (`PP^{PP}_{tt}`), and base classes
     `InNPFamily`, `InCoNPFamily`, `InCeqPFamily`, `InCoCeqPFamily`, `InBPPFamily`.
   - Proves **Theorem 1 (`fr96_p_pp_tt_eq_pp_family`, FR96 Theorem 3.1):**
     `InPTT_PPFamily L ↔ InPPFamily L`, with explicit finite-domain witness bit-length
     `m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3)` (`fr96_p_pp_tt_finite`).
2. **Section 2 — Theorem 2 (`PP^{PP}_{tt} = PP`, `BPP^{PP}_{tt} = PP`, Boolean, Symmetric, and
   Counting-Class Corollaries):**
   - Proves **Full Non-Adaptive `PP` Closure (`fr96_pp_pp_tt_eq_pp_family`):**
     `InPPTT_PPFamily L ↔ InPPFamily L` (when the `m = poly(n)` queries depend only on the input
     `x` and the post-processor is an arbitrary `PP` witness table `E_gap(x, v)`).
   - Proves **Bounded-Error Closure (`fr96_bpp_pp_tt_eq_pp_family`):**
     `InBPPTT_PPFamily L ↔ InPPFamily L` with the sharper `t = O(log m)` amplification independent
     of the post-processor's witness bit-length `bE`.
   - Proves closure of `PP` under complement, binary union and intersection (Beigel–Reingold–Spielman
     as the `m = 2` special case), and arbitrary `m = poly(n)`-ary `AND`, `OR`, `MAJ`, `THR_k`,
     `PARITY`, `MOD_q`, and arbitrary symmetric functions `SYM_m(PP) ⊆ PP`.
   - Proves base-class and truth-table inclusions: `NP ⊆ PP`, `coNP ⊆ PP`, `BPP ⊆ PP`,
     `C_=P ⊆ PP`, `coC_=P ⊆ PP`, `P^{NP}_{tt} ⊆ PP` (`Θ_2^P ⊆ PP`), and `P^{C_=P}_{tt} ⊆ PP`.
3. **Section 3 — Theorem 3 (Adaptive-to-Truth-Table Reduction `P^{PP[O(log n)]} ⊆ P^{PP}_{tt} = PP`):**
   - Defines concrete adaptive oracle query trees `QTree α Q D` of depth `D` with
     `qtreeSize D = 2 ^ D - 1` internal query nodes.
   - Compiles any `QTree α Q D` into a non-adaptive truth-table reduction of arity `2 ^ D - 1`
     (`qtreeQueries`, `qtreeEvalFromTable`, `qtree_adaptive_eq_truthTable`).
   - Proves **`fr96_p_pp_log_adaptive_subset_pp`**: every language decided by an `O(log n)`-depth
     adaptive query tree over polynomial-bit `PP` queries lies in `InPTT_PPFamily`, hence in
     `InPPFamily` (`P^{PP[O(log n)]} ⊆ P^{PP}_{tt} = PP`), and similarly `P^{NP[O(log n)]} ⊆ PP`.
4. **Section 4 — Theorem 4 (Arbitrary Boolean Circuits over Linear Threshold Gates and the Adaptive
   `P^{PP}` Boundary):**
   - Compiles any integer-weighted linear threshold gate `LTFGate n` of weight bit-length `≤ W`
     into a `GapFunc (Fin n → Bool)` (`LTFGate.toGapFunc`) of bit-length at most
     `(Nat.log 2 n + 1) + W + 1`.
   - Proves **`fr96_circuit_over_ltf_compile`**: any `m`-input Boolean function `E : (Fin m → Bool)
     → Bool` applied to `m` linear threshold gates (strictly generalizing depth-2 `MAJ ∘ LTF`,
     `SYM ∘ LTF`, `XOR ∘ LTF`, `AND ∘ LTF`, `OR ∘ LTF`) compiles to a single `GapFunc` with
     explicit polynomial witness bit-length in `(m, Nat.log 2 n, W)`.
   - Proves the honest adaptive-vs-nonadaptive boundary contrast (`qtreeSize_log_poly_bound` vs.
     `qtreeSize_linear_superpoly`): while depth `D = O(log n)` yields `2 ^ D - 1 = poly(n)` queries,
     linear adaptive depth `D = n` yields `2 ^ n - 1` queries exceeding every fixed polynomial
     `(n + 2) ^ k`, reflecting why `P^{PP[O(log n)]} ⊆ P^{PP}_{tt} = PP` does not resolve adaptive
     `P^{PP} = PP` (where Toda's `PH ⊆ P^{PP}` resides).

## References

- Lance Fortnow and Nick Reingold, *`PP` Is Closed under Truth-Table Reductions*,
  *Information and Computation* 124(1):1–6, 1996, `doi:10.1006/inco.1996.0001`.
- Richard Beigel, Nick Reingold, and Daniel Spielman, *`PP` Is Closed under Intersection*,
  *Journal of Computer and System Sciences* 50(2):191–202, 1995.
- Seinosuke Toda, *`PP` Is as Hard as the Polynomial-Time Hierarchy*,
  *SIAM Journal on Computing* 20(5):865–877, 1991.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FR96PPTruthTableClosureTheorem

open scoped BigOperators
open PNP.FR96GapPCertificateCore
open PNP.FR96RationalSymPolyClosureCore

/-! ## Section 1: Witness-Table Complexity Families and Theorem 1 (`P^{PP}_{tt} = PP`) -/

/-- A family of Boolean languages indexed by input bit-length `n`. -/
abbrev LangFamily : Type := (n : Nat) → (Fin n → Bool) → Bool

/-- Polynomial-bit `PP` family (witness-table model): `L n x = true` iff `0 < (g n).eval x` for a
family of `GapFunc`s of bit-length at most `(n + 2) ^ c`. -/
def InPPFamily (L : LangFamily) : Prop :=
  ∃ (c : Nat) (g : ∀ n : Nat, GapFunc (Fin n → Bool)),
    ∀ n : Nat, (g n).bits ≤ (n + 2) ^ c ∧
      ∀ x : Fin n → Bool, L n x = decide (0 < (g n).eval x)

/-- Strictly binary polynomial-bit `PP` family (`2 * #accept > 2 ^ b`, no neutral paths). -/
def InBinaryPPFamily (L : LangFamily) : Prop :=
  ∃ (c : Nat) (P : ∀ n : Nat, BinaryPP (Fin n → Bool)),
    ∀ n : Nat, (P n).bits ≤ (n + 2) ^ c ∧
      ∀ x : Fin n → Bool, L n x = (P n).decides x

/-- Polynomial-arity non-adaptive truth-table reduction to `PP` (`P^{PP}_{tt}` in the witness-table
model): on input length `n`, `m n ≤ (n + 2) ^ c_m` queries `gs n i` of bit-length `≤ (n + 2) ^ c_b`
are answered in parallel and combined by `E n x : (Fin (m n) → Bool) → Bool`. -/
def InPTT_PPFamily (L : LangFamily) : Prop :=
  ∃ (c_m c_b : Nat) (m : Nat → Nat)
    (gs : ∀ n : Nat, Fin (m n) → GapFunc (Fin n → Bool))
    (E : ∀ n : Nat, (Fin n → Bool) → (Fin (m n) → Bool) → Bool),
    (∀ n : Nat, m n ≤ (n + 2) ^ c_m) ∧
    (∀ n : Nat, ∀ i : Fin (m n), (gs n i).bits ≤ (n + 2) ^ c_b) ∧
    (∀ n : Nat, ∀ x : Fin n → Bool,
      L n x = E n x (fun i => decide (0 < (gs n i).eval x)))

/-- Non-adaptive bounded-error (`BPP`) truth-table reduction to `PP` (`BPP^{PP}_{tt}`): the queries
`gs n i` depend only on `x`, and the `bE`-bit post-processor `Egap n v` achieves half-scale margin
`2 ^ bE ≤ 2 * |(Egap n v*).eval x|` on the true oracle answer vector `v*`. -/
def InBPPTT_PPFamily (L : LangFamily) : Prop :=
  ∃ (c_m c_b c_E : Nat) (m : Nat → Nat)
    (gs : ∀ n : Nat, Fin (m n) → GapFunc (Fin n → Bool))
    (Egap : ∀ n : Nat, (Fin (m n) → Bool) → GapFunc (Fin n → Bool)),
    (∀ n : Nat, m n ≤ (n + 2) ^ c_m) ∧
    (∀ n : Nat, ∀ i : Fin (m n), (gs n i).bits ≤ (n + 2) ^ c_b) ∧
    (∀ n : Nat, ∀ v : Fin (m n) → Bool, (Egap n v).bits ≤ (n + 2) ^ c_E) ∧
    (∀ n : Nat, ∀ x : Fin n → Bool,
      let vStar : Fin (m n) → Bool := fun i => decide (0 < (gs n i).eval x)
      (2 : ℤ) ^ ((n + 2) ^ c_E) ≤ 2 * |(Egap n vStar).eval x| ∧
      L n x = decide (0 < (Egap n vStar).eval x))

/-- Non-adaptive `PP` truth-table reduction to `PP` (`PP^{PP}_{tt}`): the `m n = poly(n)` queries
`gs n i` depend only on `x`, and the post-processor `Egap n v` is an arbitrary polynomial-bit
`GapFunc` (with no margin restriction). -/
def InPPTT_PPFamily (L : LangFamily) : Prop :=
  ∃ (c_m c_b c_E : Nat) (m : Nat → Nat)
    (gs : ∀ n : Nat, Fin (m n) → GapFunc (Fin n → Bool))
    (Egap : ∀ n : Nat, (Fin (m n) → Bool) → GapFunc (Fin n → Bool)),
    (∀ n : Nat, m n ≤ (n + 2) ^ c_m) ∧
    (∀ n : Nat, ∀ i : Fin (m n), (gs n i).bits ≤ (n + 2) ^ c_b) ∧
    (∀ n : Nat, ∀ v : Fin (m n) → Bool, (Egap n v).bits ≤ (n + 2) ^ c_E) ∧
    (∀ n : Nat, ∀ x : Fin n → Bool,
      L n x = decide (0 < (Egap n (fun i => decide (0 < (gs n i).eval x))).eval x))

/-- Helper: absorbing an additive constant into a power of `n + 2`. -/
theorem poly_add_const_le (n c k : Nat) :
    (n + 2) ^ c + k ≤ (n + 2) ^ (c + k + 1) := by
  have hbase : 2 ≤ n + 2 := by omega
  have h1 : 1 ≤ (n + 2) ^ c := Nat.one_le_pow c (n + 2) (by omega)
  have h2 : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have h3 : 2 ^ (k + 1) ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_left hbase (k + 1)
  have h4 : (n + 2) ^ c + k ≤ (k + 1) * (n + 2) ^ c := by nlinarith
  have h5 : (k + 1) * (n + 2) ^ c ≤ (n + 2) ^ (k + 1) * (n + 2) ^ c :=
    Nat.mul_le_mul_right _ (le_trans h2 h3)
  have h6 : (n + 2) ^ (k + 1) * (n + 2) ^ c = (n + 2) ^ (c + k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  omega

/-- Helper: absorbing a multiplicative constant into a power of `n + 2`. -/
theorem poly_const_mul_le (n A c : Nat) :
    A * (n + 2) ^ c ≤ (n + 2) ^ (A + c) := by
  have h1 : A ≤ 2 ^ A := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : 2 ^ A ≤ (n + 2) ^ A := Nat.pow_le_pow_left (by omega) A
  have h3 : A * (n + 2) ^ c ≤ (n + 2) ^ A * (n + 2) ^ c :=
    Nat.mul_le_mul_right _ (le_trans h1 h2)
  rw [← pow_add] at h3
  exact h3

/-- Exact equivalence between strictly binary `PP` families (`InBinaryPPFamily`) and ternary
`GapFunc` `PP` families (`InPPFamily`). -/
theorem inBinaryPPFamily_iff_inPPFamily (L : LangFamily) :
    InBinaryPPFamily L ↔ InPPFamily L := by
  constructor
  · rintro ⟨c, P, hP⟩
    refine ⟨c, fun n => (P n).toGapFunc, fun n => ⟨(hP n).1, fun x => ?_⟩⟩
    rw [(hP n).2 x]
    exact Bool.eq_iff_iff.mpr (by simpa using (P n).decides_iff_pos_gap x)
  · rintro ⟨c, g, hg⟩
    refine ⟨c + 2, fun n => (g n).toBinaryPP, fun n => ⟨?_, fun x => ?_⟩⟩
    · have hb : (g n).toBinaryPP.bits = (g n).bits + 1 := rfl
      rw [hb]
      exact le_trans (Nat.add_le_add_right (hg n).1 1) (poly_add_const_le n c 1)
    · rw [(hg n).2 x]
      exact Bool.eq_iff_iff.mpr (by simpa using ((g n).toBinaryPP_decides_iff x).symm)

/-- **Theorem 1 (Finite-Domain Form, `fr96_p_pp_tt_finite`):** any `m`-query non-adaptive truth-table
reduction `E(x, [g_1(x) > 0], …, [g_m(x) > 0])` over `b`-bit `GapFunc` queries compiles to a single
`GapFunc` of bit-length `m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3)` that is nonzero
everywhere and decides the exact same predicate. -/
theorem fr96_p_pp_tt_finite {α : Type} {m : Nat} (b : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (E : α → (Fin m → Bool) → Bool) :
    ∃ G : GapFunc α,
      G.bits = m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3) ∧
      (∀ x, G.eval x ≠ 0) ∧
      (∀ x, decide (0 < G.eval x) = E x (fun i => decide (0 < (gs i).eval x))) := by
  refine ⟨fr96CompileDet b gs hb E, bits_fr96CompileDet b gs hb E,
    fun x => (fr96CompileDet_spec b gs hb E x).1, fun x => ?_⟩
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact (fr96CompileDet_spec b gs hb E x).2.1)

/-- **Theorem 1 (Fortnow–Reingold 1996 Theorem 3.1, `fr96_p_pp_tt_eq_pp_family`):**
`P^{PP}_{tt} = PP` in the polynomial-bit witness-table model. -/
theorem fr96_p_pp_tt_eq_pp_family (L : LangFamily) :
    InPTT_PPFamily L ↔ InPPFamily L := by
  constructor
  · rintro ⟨c_m, c_b, m, gs, E, hm, hb, hL⟩
    let C : Nat := 2 + 2 * (c_m + 3) + 2 * (c_b + 4)
    refine ⟨C, fun n => fr96CompileDet ((n + 2) ^ c_b) (gs n) (hb n) (E n), fun n => ⟨?_, ?_⟩⟩
    · have hpoly := (fr96CompileDet_bits_poly_bound ((n + 2) ^ c_b) (gs n) (hb n) (E n)).2
      have hm2 : m n + 2 ≤ (n + 2) ^ (c_m + 3) :=
        le_trans (Nat.add_le_add_right (hm n) 2) (poly_add_const_le n c_m 2)
      have hb3 : (n + 2) ^ c_b + 3 ≤ (n + 2) ^ (c_b + 4) := poly_add_const_le n c_b 3
      have h4 : 4 ≤ (n + 2) ^ 2 := by
        simpa using Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2
      have hsq1 : (m n + 2) ^ 2 ≤ ((n + 2) ^ (c_m + 3)) ^ 2 := Nat.pow_le_pow_left hm2 2
      have hsq2 : ((n + 2) ^ c_b + 3) ^ 2 ≤ ((n + 2) ^ (c_b + 4)) ^ 2 := Nat.pow_le_pow_left hb3 2
      have hmul : 4 * (m n + 2) ^ 2 * ((n + 2) ^ c_b + 3) ^ 2 ≤
          (n + 2) ^ 2 * ((n + 2) ^ (c_m + 3)) ^ 2 * ((n + 2) ^ (c_b + 4)) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul h4 hsq1) hsq2
      have hpow_eq : (n + 2) ^ 2 * ((n + 2) ^ (c_m + 3)) ^ 2 * ((n + 2) ^ (c_b + 4)) ^ 2 =
          (n + 2) ^ C := by
        dsimp only [C]
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
      exact le_trans hpoly (hpow_eq ▸ hmul)
    · intro x
      rw [hL n x]
      exact (Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        exact (fr96CompileDet_spec ((n + 2) ^ c_b) (gs n) (hb n) (E n) x).2.1)).symm
  · rintro ⟨c, g, hg⟩
    refine ⟨0, c, fun _ => 1, fun n _ => g n, fun _ _ v => v ⟨0, Nat.zero_lt_one⟩,
      fun _ => by simp, fun n _ => (hg n).1, fun n x => (hg n).2 x⟩

/-! ## Section 2: Theorem 2 (`PP^{PP}_{tt} = PP`, `BPP^{PP}_{tt} = PP`, Symmetric & Counting Classes) -/

/-- **Theorem 2a (Full Non-Adaptive `PP` Closure, `fr96_pp_pp_tt_eq_pp_family`):**
`PP^{PP}_{tt} = PP` — even replacing the deterministic truth-table evaluator `E(x, v)` with an
arbitrary `PP` witness table `E_gap(x, v)` (with no error-margin restriction) remains inside `PP`. -/
theorem fr96_pp_pp_tt_eq_pp_family (L : LangFamily) :
    InPPTT_PPFamily L ↔ InPPFamily L := by
  constructor
  · rintro ⟨c_m, c_b, c_E, m, gs, Egap, hm, hb, hbE, hL⟩
    let C : Nat := 2 + 2 * (c_m + 3) + (c_E + 5) + 2 * (c_b + 4)
    refine ⟨C, fun n =>
      fr96CompileGap ((n + 2) ^ c_b) ((n + 2) ^ c_E) (gs n) (hb n) (Egap n) (hbE n),
      fun n => ⟨?_, ?_⟩⟩
    · have hpoly :=
        fr96CompileGap_bits_poly_bound ((n + 2) ^ c_b) ((n + 2) ^ c_E) (gs n) (hb n) (Egap n) (hbE n)
      have hm2 : m n + 2 ≤ (n + 2) ^ (c_m + 3) :=
        le_trans (Nat.add_le_add_right (hm n) 2) (poly_add_const_le n c_m 2)
      have hbE4 : (n + 2) ^ c_E + 4 ≤ (n + 2) ^ (c_E + 5) := poly_add_const_le n c_E 4
      have hb3 : (n + 2) ^ c_b + 3 ≤ (n + 2) ^ (c_b + 4) := poly_add_const_le n c_b 3
      have h4 : 4 ≤ (n + 2) ^ 2 := by
        simpa using Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2
      have hsq1 : (m n + 2) ^ 2 ≤ ((n + 2) ^ (c_m + 3)) ^ 2 := Nat.pow_le_pow_left hm2 2
      have hsq2 : ((n + 2) ^ c_b + 3) ^ 2 ≤ ((n + 2) ^ (c_b + 4)) ^ 2 := Nat.pow_le_pow_left hb3 2
      have hmul : 4 * (m n + 2) ^ 2 * ((n + 2) ^ c_E + 4) * ((n + 2) ^ c_b + 3) ^ 2 ≤
          (n + 2) ^ 2 * ((n + 2) ^ (c_m + 3)) ^ 2 * (n + 2) ^ (c_E + 5) *
            ((n + 2) ^ (c_b + 4)) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 hsq1) hbE4) hsq2
      have hpow_eq :
          (n + 2) ^ 2 * ((n + 2) ^ (c_m + 3)) ^ 2 * (n + 2) ^ (c_E + 5) *
            ((n + 2) ^ (c_b + 4)) ^ 2 = (n + 2) ^ C := by
        dsimp only [C]
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring
      exact le_trans hpoly (hpow_eq ▸ hmul)
    · intro x
      rw [hL n x]
      exact (Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        exact (fr96CompileGap_spec ((n + 2) ^ c_b) ((n + 2) ^ c_E)
          (gs n) (hb n) (Egap n) (hbE n) x).2)).symm
  · rintro ⟨c, g, hg⟩
    refine ⟨0, c, 0, fun _ => 1, fun n _ => g n,
      fun _ v => GapFunc.ofBoolSign (fun _ => v ⟨0, Nat.zero_lt_one⟩),
      fun _ => by simp, fun n _ => (hg n).1, fun _ _ => by simp, fun n x => ?_⟩
    rw [(hg n).2 x]
    simp only [GapFunc.eval_ofBoolSign]
    cases decide (0 < (g n).eval x) <;> decide

/-- **Theorem 2b (Bounded-Error `BPP^{PP}_{tt} = PP`, `fr96_bpp_pp_tt_eq_pp_family`):**
non-adaptive `BPP` reductions to `PP` collapse to `PP` using the sharper `t = O(log m)`
amplification independent of `bE` (additive `bE` overhead). -/
theorem fr96_bpp_pp_tt_eq_pp_family (L : LangFamily) :
    InBPPTT_PPFamily L ↔ InPPFamily L := by
  constructor
  · rintro ⟨c_m, c_b, c_E, m, gs, Egap, hm, hb, hbE, hL⟩
    let D : Nat := max c_E (2 + 2 * (c_m + 3) + 2 * (c_b + 4))
    refine ⟨D + 1, fun n =>
      fr96CompileMarginGap ((n + 2) ^ c_b) ((n + 2) ^ c_E) (gs n) (hb n) (Egap n) (hbE n),
      fun n => ⟨?_, ?_⟩⟩
    · have hpoly := fr96CompileMarginGap_bits_poly_bound
        ((n + 2) ^ c_b) ((n + 2) ^ c_E) (gs n) (hb n) (Egap n) (hbE n)
      have hm2 : m n + 2 ≤ (n + 2) ^ (c_m + 3) :=
        le_trans (Nat.add_le_add_right (hm n) 2) (poly_add_const_le n c_m 2)
      have hb3 : (n + 2) ^ c_b + 3 ≤ (n + 2) ^ (c_b + 4) := poly_add_const_le n c_b 3
      have h4 : 4 ≤ (n + 2) ^ 2 := by
        simpa using Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2
      have hsq1 : (m n + 2) ^ 2 ≤ ((n + 2) ^ (c_m + 3)) ^ 2 := Nat.pow_le_pow_left hm2 2
      have hsq2 : ((n + 2) ^ c_b + 3) ^ 2 ≤ ((n + 2) ^ (c_b + 4)) ^ 2 := Nat.pow_le_pow_left hb3 2
      have hmul : 4 * (m n + 2) ^ 2 * ((n + 2) ^ c_b + 3) ^ 2 ≤
          (n + 2) ^ (2 + 2 * (c_m + 3) + 2 * (c_b + 4)) := by
        have h := Nat.mul_le_mul (Nat.mul_le_mul h4 hsq1) hsq2
        have heq : (n + 2) ^ 2 * ((n + 2) ^ (c_m + 3)) ^ 2 * ((n + 2) ^ (c_b + 4)) ^ 2 =
            (n + 2) ^ (2 + 2 * (c_m + 3) + 2 * (c_b + 4)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          congr 1; ring
        exact heq ▸ h
      have hbase : 1 ≤ n + 2 := by omega
      have hle1 : (n + 2) ^ c_E ≤ (n + 2) ^ D :=
        Nat.pow_le_pow_right hbase (le_max_left _ _)
      have hle2 : (n + 2) ^ (2 + 2 * (c_m + 3) + 2 * (c_b + 4)) ≤ (n + 2) ^ D :=
        Nat.pow_le_pow_right hbase (le_max_right _ _)
      have hsum : (n + 2) ^ D + (n + 2) ^ D ≤ (n + 2) ^ (D + 1) := by
        rw [pow_succ']
        have h2 : 2 ≤ n + 2 := by omega
        have hmul2 := Nat.mul_le_mul_right ((n + 2) ^ D) h2
        omega
      dsimp only
      omega
    · intro x
      have hspec := fr96CompileMarginGap_spec
        ((n + 2) ^ c_b) ((n + 2) ^ c_E) (gs n) (hb n) (Egap n) (hbE n) x (hL n x).1
      rw [(hL n x).2]
      exact (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hspec.2)).symm
  · rintro ⟨c, g, hg⟩
    refine ⟨0, c, 0, fun _ => 1, fun n _ => g n,
      fun _ v => GapFunc.ofBoolSign (fun _ => v ⟨0, Nat.zero_lt_one⟩),
      fun _ => by simp, fun n _ => (hg n).1, fun _ _ => by simp, fun n x => ?_⟩
    dsimp only
    constructor
    · simp only [GapFunc.eval_ofBoolSign, pow_zero]
      cases decide (0 < (g n).eval x) <;> decide
    · rw [(hg n).2 x]
      simp only [GapFunc.eval_ofBoolSign]
      cases decide (0 < (g n).eval x) <;> decide

/-- Number of `true` coordinates in a bit-vector `v : Fin m → Bool`. -/
def countTrue {m : Nat} (v : Fin m → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin m => v i = true).card

/-- `PP` is closed under complement (`¬L`). -/
theorem pp_closed_under_complement {L : LangFamily} (hL : InPPFamily L) :
    InPPFamily (fun n x => !L n x) := by
  rw [← fr96_p_pp_tt_eq_pp_family]
  rcases hL with ⟨c, g, hg⟩
  refine ⟨0, c, fun _ => 1, fun n _ => g n, fun _ _ v => !(v ⟨0, Nat.zero_lt_one⟩),
    fun _ => by simp, fun n _ => (hg n).1, fun n x => by dsimp only; rw [(hg n).2 x]⟩

/-- `PP` is closed under binary intersection (`L₁ ∧ L₂`, Beigel–Reingold–Spielman as `m = 2`). -/
theorem pp_closed_under_and {L₁ L₂ : LangFamily} (h₁ : InPPFamily L₁) (h₂ : InPPFamily L₂) :
    InPPFamily (fun n x => L₁ n x && L₂ n x) := by
  rw [← fr96_p_pp_tt_eq_pp_family]
  rcases h₁ with ⟨c₁, g₁, hg₁⟩
  rcases h₂ with ⟨c₂, g₂, hg₂⟩
  refine ⟨1, max c₁ c₂, fun _ => 2,
    fun n i => if i.val = 0 then g₁ n else g₂ n,
    fun _ _ v => v ⟨0, Nat.zero_lt_two⟩ && v ⟨1, Nat.one_lt_two⟩,
    fun _ => by simp, fun n i => ?_, fun n x => ?_⟩
  · by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]
      exact le_trans (hg₁ n).1 (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    · simp only [hi, ↓reduceIte]
      exact le_trans (hg₂ n).1 (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  · simp [(hg₁ n).2 x, (hg₂ n).2 x]

/-- `PP` is closed under binary union (`L₁ ∨ L₂`). -/
theorem pp_closed_under_or {L₁ L₂ : LangFamily} (h₁ : InPPFamily L₁) (h₂ : InPPFamily L₂) :
    InPPFamily (fun n x => L₁ n x || L₂ n x) := by
  rw [← fr96_p_pp_tt_eq_pp_family]
  rcases h₁ with ⟨c₁, g₁, hg₁⟩
  rcases h₂ with ⟨c₂, g₂, hg₂⟩
  refine ⟨1, max c₁ c₂, fun _ => 2,
    fun n i => if i.val = 0 then g₁ n else g₂ n,
    fun _ _ v => v ⟨0, Nat.zero_lt_two⟩ || v ⟨1, Nat.one_lt_two⟩,
    fun _ => by simp, fun n i => ?_, fun n x => ?_⟩
  · by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]
      exact le_trans (hg₁ n).1 (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    · simp only [hi, ↓reduceIte]
      exact le_trans (hg₂ n).1 (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  · simp [(hg₁ n).2 x, (hg₂ n).2 x]

/-- **Polynomial-arity symmetric closure (`SYM_m(PP) ⊆ PP`):** applying ANY symmetric Boolean
combiner `φ n (countTrue v)` (including `AND_m`, `OR_m`, `MAJ_m`, `THR_{m, k}`, `PARITY_m`,
`EXACT_k`, `MOD_q`) to `m n = poly(n)` `PP` queries stays in `PP`. -/
theorem pp_closed_under_poly_symmetric
    (c_m c_b : Nat) (m : Nat → Nat)
    (gs : ∀ n : Nat, Fin (m n) → GapFunc (Fin n → Bool))
    (hm : ∀ n, m n ≤ (n + 2) ^ c_m)
    (hb : ∀ n i, (gs n i).bits ≤ (n + 2) ^ c_b)
    (φ : Nat → Nat → Bool) :
    InPPFamily (fun n x => φ n (countTrue fun i : Fin (m n) => decide (0 < (gs n i).eval x))) := by
  rw [← fr96_p_pp_tt_eq_pp_family]
  exact ⟨c_m, c_b, m, gs, fun n _ v => φ n (countTrue v), hm, hb, fun _ _ => rfl⟩

/-- **`MAJ_m(PP) ⊆ PP`:** polynomial-arity majority of `PP` predicates is in `PP`. -/
theorem pp_closed_under_poly_maj
    (c_m c_b : Nat) (m : Nat → Nat)
    (gs : ∀ n : Nat, Fin (m n) → GapFunc (Fin n → Bool))
    (hm : ∀ n, m n ≤ (n + 2) ^ c_m)
    (hb : ∀ n i, (gs n i).bits ≤ (n + 2) ^ c_b) :
    InPPFamily (fun n x =>
      decide (m n < 2 * countTrue fun i : Fin (m n) => decide (0 < (gs n i).eval x))) :=
  pp_closed_under_poly_symmetric c_m c_b m gs hm hb (fun n k => decide (m n < 2 * k))

/-- **`PARITY_m(PP) ⊆ PP`:** polynomial-arity parity (`⊕`) of `PP` predicates is in `PP`. -/
theorem pp_closed_under_poly_parity
    (c_m c_b : Nat) (m : Nat → Nat)
    (gs : ∀ n : Nat, Fin (m n) → GapFunc (Fin n → Bool))
    (hm : ∀ n, m n ≤ (n + 2) ^ c_m)
    (hb : ∀ n i, (gs n i).bits ≤ (n + 2) ^ c_b) :
    InPPFamily (fun n x =>
      decide (countTrue (fun i : Fin (m n) => decide (0 < (gs n i).eval x)) % 2 = 1)) :=
  pp_closed_under_poly_symmetric c_m c_b m gs hm hb (fun _ k => decide (k % 2 = 1))

/-- **`MOD_q(PP) ⊆ PP`:** polynomial-arity modular counting of `PP` predicates is in `PP`. -/
theorem pp_closed_under_poly_mod (q : Nat)
    (c_m c_b : Nat) (m : Nat → Nat)
    (gs : ∀ n : Nat, Fin (m n) → GapFunc (Fin n → Bool))
    (hm : ∀ n, m n ≤ (n + 2) ^ c_m)
    (hb : ∀ n i, (gs n i).bits ≤ (n + 2) ^ c_b) :
    InPPFamily (fun n x =>
      decide (countTrue (fun i : Fin (m n) => decide (0 < (gs n i).eval x)) % q = 0)) :=
  pp_closed_under_poly_symmetric c_m c_b m gs hm hb (fun _ k => decide (k % q = 0))

/-- Polynomial-bit `NP` witness-table family: `L n x = true ↔ ∃ r : Fin b → Bool, V n x r = true`. -/
def InNPFamily (L : LangFamily) : Prop :=
  ∃ (c : Nat) (b : Nat → Nat) (V : ∀ n : Nat, (Fin n → Bool) → (Fin (b n) → Bool) → Bool),
    (∀ n, b n ≤ (n + 2) ^ c) ∧
    (∀ n x, L n x = true ↔ ∃ r : Fin (b n) → Bool, V n x r = true)

/-- Polynomial-bit exact-counting family (`C_=P`): `L n x = true ↔ (g n).eval x = 0`. -/
def InCeqPFamily (L : LangFamily) : Prop :=
  ∃ (c : Nat) (g : ∀ n : Nat, GapFunc (Fin n → Bool)),
    ∀ n, (g n).bits ≤ (n + 2) ^ c ∧
      ∀ x : Fin n → Bool, L n x = decide ((g n).eval x = 0)

/-- Polynomial-bit `coC_=P` family: `L n x = true ↔ (g n).eval x ≠ 0`. -/
def InCoCeqPFamily (L : LangFamily) : Prop :=
  ∃ (c : Nat) (g : ∀ n : Nat, GapFunc (Fin n → Bool)),
    ∀ n, (g n).bits ≤ (n + 2) ^ c ∧
      ∀ x : Fin n → Bool, L n x = decide ((g n).eval x ≠ 0)

/-- Polynomial-bit `BPP` family: half-scale margin `2 ^ b ≤ 2 * |g.eval x|`. -/
def InBPPFamily (L : LangFamily) : Prop :=
  ∃ (c : Nat) (g : ∀ n : Nat, GapFunc (Fin n → Bool)),
    ∀ n, (g n).bits ≤ (n + 2) ^ c ∧
      ∀ x : Fin n → Bool,
        (2 : ℤ) ^ (g n).bits ≤ 2 * |(g n).eval x| ∧
        L n x = decide (0 < (g n).eval x)

/-- Polynomial-arity non-adaptive truth-table reduction to `NP` (`P^{NP}_{tt} = Θ_2^P`). -/
def InPTT_NPFamily (L : LangFamily) : Prop :=
  ∃ (c_m c_b : Nat) (m : Nat → Nat) (b : Nat → Nat)
    (V : ∀ n : Nat, Fin (m n) → (Fin n → Bool) → (Fin (b n) → Bool) → Bool)
    (E : ∀ n : Nat, (Fin n → Bool) → (Fin (m n) → Bool) → Bool),
    (∀ n, m n ≤ (n + 2) ^ c_m) ∧
    (∀ n, b n ≤ (n + 2) ^ c_b) ∧
    (∀ n x, L n x = E n x (fun i => decide (∃ r : Fin (b n) → Bool, V n i x r = true)))

/-- Polynomial-arity non-adaptive truth-table reduction to `C_=P` (`P^{C_=P}_{tt}`). -/
def InPTT_CeqPFamily (L : LangFamily) : Prop :=
  ∃ (c_m c_b : Nat) (m : Nat → Nat)
    (gs : ∀ n : Nat, Fin (m n) → GapFunc (Fin n → Bool))
    (E : ∀ n : Nat, (Fin n → Bool) → (Fin (m n) → Bool) → Bool),
    (∀ n, m n ≤ (n + 2) ^ c_m) ∧
    (∀ n i, (gs n i).bits ≤ (n + 2) ^ c_b) ∧
    (∀ n x, L n x = E n x (fun i => decide ((gs n i).eval x = 0)))

/-- Convert an `NP` witness predicate `V : α → (Fin b → Bool) → Bool` into a `b`-bit `GapFunc`
evaluating to the witness count `#{r | V x r = true}`, strictly positive iff a witness exists. -/
def npWitnessToGapFunc {α : Type} (b : Nat) (V : α → (Fin b → Bool) → Bool) : GapFunc α where
  bits := b
  witness x r := if V x r then .pos else .zero

/-- `0 < (npWitnessToGapFunc b V).eval x` iff `∃ r, V x r = true`. -/
theorem npWitnessToGapFunc_pos_iff {α : Type} (b : Nat) (V : α → (Fin b → Bool) → Bool) (x : α) :
    0 < (npWitnessToGapFunc b V).eval x ↔ ∃ r : Fin b → Bool, V x r = true := by
  have hval : (npWitnessToGapFunc b V).eval x =
      ((Finset.univ.filter fun r : Fin b → Bool => V x r = true).card : ℤ) := by
    dsimp only [GapFunc.eval, npWitnessToGapFunc]
    have hpt : ∀ r : Fin b → Bool,
        (if V x r = true then WitnessSign.pos else WitnessSign.zero).toInt =
          if V x r = true then (1 : ℤ) else 0 := by
      intro r; cases V x r <;> rfl
    simp_rw [hpt, Finset.sum_boole]
  rw [hval]
  constructor
  · intro hpos
    have hcard : 0 < (Finset.univ.filter fun r : Fin b → Bool => V x r = true).card := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard
    exact ⟨r, (Finset.mem_filter.mp hr).2⟩
  · rintro ⟨r, hr⟩
    have hmem : r ∈ Finset.univ.filter (fun r : Fin b → Bool => V x r = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
    have hcard : 0 < (Finset.univ.filter fun r : Fin b → Bool => V x r = true).card :=
      Finset.card_pos.mpr ⟨r, hmem⟩
    omega

/-- `NP ⊆ PP`. -/
theorem np_subset_pp {L : LangFamily} (hL : InNPFamily L) : InPPFamily L := by
  rcases hL with ⟨c, b, V, hb, hV⟩
  refine ⟨c, fun n => npWitnessToGapFunc (b n) (V n), fun n => ⟨hb n, fun x => ?_⟩⟩
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq, npWitnessToGapFunc_pos_iff]
    exact hV n x)

/-- `BPP ⊆ PP`. -/
theorem bpp_subset_pp {L : LangFamily} (hL : InBPPFamily L) : InPPFamily L := by
  rcases hL with ⟨c, g, hg⟩
  exact ⟨c, g, fun n => ⟨(hg n).1, fun x => ((hg n).2 x).2⟩⟩

/-- `C_=P ⊆ PP` (via `exactZeroPred`: `1 - 2 * g(x)^2 > 0 ↔ g(x) = 0`). -/
theorem ceqp_subset_pp {L : LangFamily} (hL : InCeqPFamily L) : InPPFamily L := by
  rcases hL with ⟨c, g, hg⟩
  refine ⟨c + 4, fun n => (g n).exactZeroPred, fun n => ⟨?_, fun x => ?_⟩⟩
  · rw [GapFunc.bits_exactZeroPred]
    have h1 : 2 * (g n).bits ≤ 2 * (n + 2) ^ c := Nat.mul_le_mul_left 2 (hg n).1
    have h2 : 2 * (n + 2) ^ c ≤ (n + 2) ^ (c + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    have h3 : (n + 2) ^ (c + 1) + 2 ≤ (n + 2) ^ (c + 4) := by
      simpa [Nat.add_assoc] using poly_add_const_le n (c + 1) 2
    omega
  · rw [(hg n).2 x]
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact ((g n).exactZeroPred_pos_iff x).symm)

/-- `coC_=P ⊆ PP` (via `exactNonzeroPred`: `2 * g(x)^2 - 1 > 0 ↔ g(x) ≠ 0`). -/
theorem coceqp_subset_pp {L : LangFamily} (hL : InCoCeqPFamily L) : InPPFamily L := by
  rcases hL with ⟨c, g, hg⟩
  refine ⟨c + 4, fun n => (g n).exactNonzeroPred, fun n => ⟨?_, fun x => ?_⟩⟩
  · rw [GapFunc.bits_exactNonzeroPred]
    have h1 : 2 * (g n).bits ≤ 2 * (n + 2) ^ c := Nat.mul_le_mul_left 2 (hg n).1
    have h2 : 2 * (n + 2) ^ c ≤ (n + 2) ^ (c + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    have h3 : (n + 2) ^ (c + 1) + 2 ≤ (n + 2) ^ (c + 4) := by
      simpa [Nat.add_assoc] using poly_add_const_le n (c + 1) 2
    omega
  · rw [(hg n).2 x]
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact ((g n).exactNonzeroPred_pos_iff x).symm)

/-- **`P^{NP}_{tt} ⊆ PP` (`Θ_2^P ⊆ PP`):** every polynomial-arity truth-table reduction to `NP`
lies in `P^{PP}_{tt} = PP`. -/
theorem ptt_np_subset_pp {L : LangFamily} (hL : InPTT_NPFamily L) : InPPFamily L := by
  rw [← fr96_p_pp_tt_eq_pp_family]
  rcases hL with ⟨c_m, c_b, m, b, V, E, hm, hb, hE⟩
  refine ⟨c_m, c_b, m, fun n i => npWitnessToGapFunc (b n) (V n i), E,
    hm, fun n _ => hb n, fun n x => ?_⟩
  rw [hE n x]
  congr 1
  funext i
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq, npWitnessToGapFunc_pos_iff])

/-- **`P^{C_=P}_{tt} ⊆ PP`:** every polynomial-arity truth-table reduction to `C_=P` lies in
`P^{PP}_{tt} = PP`. -/
theorem ptt_ceqp_subset_pp {L : LangFamily} (hL : InPTT_CeqPFamily L) : InPPFamily L := by
  rw [← fr96_p_pp_tt_eq_pp_family]
  rcases hL with ⟨c_m, c_b, m, gs, E, hm, hb, hE⟩
  refine ⟨c_m, c_b + 4, m, fun n i => (gs n i).exactZeroPred, E, hm, fun n i => ?_, fun n x => ?_⟩
  · rw [GapFunc.bits_exactZeroPred]
    have h1 : 2 * (gs n i).bits ≤ 2 * (n + 2) ^ c_b := Nat.mul_le_mul_left 2 (hb n i)
    have h2 : 2 * (n + 2) ^ c_b ≤ (n + 2) ^ (c_b + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    have h3 : (n + 2) ^ (c_b + 1) + 2 ≤ (n + 2) ^ (c_b + 4) := by
      simpa [Nat.add_assoc] using poly_add_const_le n (c_b + 1) 2
    omega
  · rw [hE n x]
    congr 1
    funext i
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact ((gs n i).exactZeroPred_pos_iff x).symm)

/-! ## Section 3: Theorem 3 (Adaptive `P^{PP[O(log n)]} ⊆ P^{PP}_{tt} = PP`) -/

/-- Exact number of internal query nodes in a full binary adaptive query tree of depth `D`:
`qtreeSize 0 = 0`, `qtreeSize (D + 1) = 1 + qtreeSize D + qtreeSize D = 2 ^ D - 1`. -/
def qtreeSize : Nat → Nat
  | 0 => 0
  | D + 1 => 1 + qtreeSize D + qtreeSize D

/-- Closed form `qtreeSize D = 2 ^ D - 1`. -/
theorem qtreeSize_eq (D : Nat) : qtreeSize D = 2 ^ D - 1 := by
  induction D with
  | zero => rfl
  | succ D ih =>
      dsimp only [qtreeSize]
      have hpos : 1 ≤ 2 ^ D := Nat.one_le_pow D 2 (by decide)
      have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := by ring
      omega

/-- Concrete adaptive oracle query tree of depth `D` on input domain `α` with query type `Q`.
Each internal node asks `query x : Q` and branches to `lo` (answer `false`) or `hi` (answer
`true`). -/
inductive QTree (α Q : Type) : Nat → Type
  | leaf (ans : α → Bool) : QTree α Q 0
  | branch {D : Nat} (query : α → Q) (lo hi : QTree α Q D) : QTree α Q (D + 1)

/-- Adaptive evaluation of a `QTree` against an oracle `oracle : Q → Bool` on input `x`. -/
def QTree.eval {α Q : Type} (oracle : Q → Bool) (x : α) {D : Nat} : QTree α Q D → Bool
  | .leaf ans => ans x
  | .branch q lo hi =>
      if oracle (q x) then hi.eval oracle x else lo.eval oracle x

/-- Pre-order listing of all `qtreeSize D = 2 ^ D - 1` query functions appearing in `T`. -/
def QTree.queries {α Q : Type} {D : Nat} : QTree α Q D → Fin (qtreeSize D) → α → Q
  | .leaf _ => Fin.elim0
  | .branch (D := D') q lo hi => fun idx =>
      if h0 : idx.val = 0 then
        q
      else if hlo : idx.val - 1 < qtreeSize D' then
        lo.queries ⟨idx.val - 1, hlo⟩
      else
        hi.queries ⟨idx.val - 1 - qtreeSize D', by
          have hlt := idx.isLt
          dsimp only [qtreeSize] at hlt
          omega⟩

/-- Non-adaptive truth-table evaluator simulating `T` from the vector `v` of all `2 ^ D - 1`
precomputed oracle answers. -/
def QTree.evalFromTable {α Q : Type} {D : Nat} :
    QTree α Q D → α → (Fin (qtreeSize D) → Bool) → Bool
  | .leaf ans, x, _ => ans x
  | .branch (D := D') _ lo hi, x, v =>
      let rootBit := v ⟨0, by dsimp only [qtreeSize]; omega⟩
      let vLo : Fin (qtreeSize D') → Bool :=
        fun i => v ⟨1 + i.val, by have := i.isLt; dsimp only [qtreeSize]; omega⟩
      let vHi : Fin (qtreeSize D') → Bool :=
        fun i => v ⟨1 + qtreeSize D' + i.val, by have := i.isLt; dsimp only [qtreeSize]; omega⟩
      if rootBit then hi.evalFromTable x vHi else lo.evalFromTable x vLo

/-- **Exact adaptive-to-truth-table compilation (`qtree_adaptive_eq_truthTable`):**
evaluating any depth-`D` adaptive query tree `T` against `oracle` equals running the non-adaptive
truth-table evaluator `T.evalFromTable` on the `2 ^ D - 1` parallel answers
`fun i => oracle (T.queries i x)`. -/
theorem qtree_adaptive_eq_truthTable {α Q : Type} (oracle : Q → Bool) (x : α) {D : Nat} :
    ∀ (T : QTree α Q D),
      T.eval oracle x = T.evalFromTable x (fun i => oracle (T.queries i x))
  | .leaf _ => rfl
  | .branch (D := D') q lo hi => by
      simp only [QTree.eval, QTree.evalFromTable]
      have hroot : (QTree.branch q lo hi).queries ⟨0, by dsimp only [qtreeSize]; omega⟩ x = q x := by
        simp [QTree.queries]
      have hlo : (fun i : Fin (qtreeSize D') =>
          oracle ((QTree.branch q lo hi).queries
            ⟨1 + i.val, by have := i.isLt; dsimp only [qtreeSize]; omega⟩ x)) =
          (fun i => oracle (lo.queries i x)) := by
        funext i
        simp only [QTree.queries]
        have hne : 1 + i.val ≠ 0 := by omega
        have hsub : (1 + i.val) - 1 = i.val := by omega
        have hlt : (1 + i.val) - 1 < qtreeSize D' := by omega
        simp only [hne, ↓reduceDIte, hlt]
        congr 2
        exact Fin.ext hsub
      have hhi : (fun i : Fin (qtreeSize D') =>
          oracle ((QTree.branch q lo hi).queries
            ⟨1 + qtreeSize D' + i.val, by have := i.isLt; dsimp only [qtreeSize]; omega⟩ x)) =
          (fun i => oracle (hi.queries i x)) := by
        funext i
        simp only [QTree.queries]
        have hne : 1 + qtreeSize D' + i.val ≠ 0 := by omega
        have hnotlo : ¬ ((1 + qtreeSize D' + i.val) - 1 < qtreeSize D') := by omega
        have hsub : (1 + qtreeSize D' + i.val) - 1 - qtreeSize D' = i.val := by omega
        simp only [hne, ↓reduceDIte, hnotlo]
        congr 2
        exact Fin.ext hsub
      rw [hroot, hlo, hhi]
      cases oracle (q x)
      · exact qtree_adaptive_eq_truthTable oracle x lo
      · exact qtree_adaptive_eq_truthTable oracle x hi

/-- Adaptive query tree over `PP` queries: each internal node holds a `GapFunc α` whose sign
`0 < g.eval x` determines the branch. -/
abbrev PPQTree (α : Type) (D : Nat) : Type := QTree α (GapFunc α) D

/-- All queries in a `PPQTree α D` have witness bit-length at most `b`. -/
def PPQTree.BitsLe {α : Type} (b : Nat) {D : Nat} : PPQTree α D → Prop
  | .leaf _ => True
  | .branch q lo hi =>
      (∀ x, (q x).bits ≤ b) ∧ PPQTree.BitsLe b lo ∧ PPQTree.BitsLe b hi

/-- Every query in `T.queries` has bit-length at most `b` whenever `PPQTree.BitsLe b T`. -/
theorem PPQTree.queries_bits_le {α : Type} (b : Nat) {D : Nat} :
    ∀ (T : PPQTree α D), PPQTree.BitsLe b T →
      ∀ (i : Fin (qtreeSize D)) (x : α), (T.queries i x).bits ≤ b
  | .leaf _, _, i, _ => Fin.elim0 i
  | .branch q lo hi, hT, i, x => by
      simp only [PPQTree.BitsLe] at hT
      rcases hT with ⟨hq, hlo, hhi⟩
      simp only [QTree.queries]
      split_ifs with h0 hlt
      · exact hq x
      · exact PPQTree.queries_bits_le b lo hlo _ x
      · exact PPQTree.queries_bits_le b hi hhi _ x

/-- Adaptive evaluation of a `PPQTree α D` on input `x` (querying `0 < (q x).eval x` at each node). -/
def PPQTree.evalPP {α : Type} (x : α) {D : Nat} : PPQTree α D → Bool
  | .leaf ans => ans x
  | .branch q lo hi =>
      if decide (0 < (q x).eval x) then PPQTree.evalPP x hi else PPQTree.evalPP x lo

/-- Evaluation of `PPQTree.evalPP` coincides with `QTree.eval` against the sign oracle. -/
theorem PPQTree.evalPP_eq_eval {α : Type} (x : α) {D : Nat} :
    ∀ (T : PPQTree α D),
      PPQTree.evalPP x T = T.eval (fun g => decide (0 < g.eval x)) x
  | .leaf _ => rfl
  | .branch q lo hi => by
      simp only [PPQTree.evalPP, QTree.eval]
      rw [PPQTree.evalPP_eq_eval x hi, PPQTree.evalPP_eq_eval x lo]

/-- Convert an input-indexed query `q : α → GapFunc α` with uniform bit-length bound `b` into a
single `b`-bit `GapFunc α` with the same value on every `x : α`. -/
def flattenGapQuery {α : Type} (b : Nat) (q : α → GapFunc α)
    (hb : ∀ x, (q x).bits ≤ b) : GapFunc α where
  bits := b
  witness x r := ((q x).padTo b (hb x)).witness x r

/-- `flattenGapQuery` preserves `eval` on every input `x`. -/
@[simp] theorem eval_flattenGapQuery {α : Type} (b : Nat) (q : α → GapFunc α)
    (hb : ∀ x, (q x).bits ≤ b) (x : α) :
    (flattenGapQuery b q hb).eval x = (q x).eval x := by
  dsimp only [GapFunc.eval, flattenGapQuery]
  exact (q x).sum_padTo_witness b (hb x) x

/-- `flattenGapQuery` has bit-length `b`. -/
@[simp] theorem bits_flattenGapQuery {α : Type} (b : Nat) (q : α → GapFunc α)
    (hb : ∀ x, (q x).bits ≤ b) :
    (flattenGapQuery b q hb).bits = b := rfl

/-- **Finite-domain adaptive `PP` tree compilation (`fr96_adaptive_qtree_compile`):**
any depth-`D` adaptive `PP` query tree `T` with `b`-bit queries compiles to a single `GapFunc`
computing `PPQTree.evalPP x T` with bit-length
`(2 ^ D - 1) + 2 * (2 ^ D - 1) * (Nat.log 2 (2 ^ D) + 2) * (b + 2) * (b + 3)`. -/
theorem fr96_adaptive_qtree_compile {α : Type} {D : Nat} (b : Nat)
    (T : PPQTree α D) (hT : PPQTree.BitsLe b T) :
    ∃ G : GapFunc α,
      G.bits = qtreeSize D +
        2 * qtreeSize D * (Nat.log 2 (qtreeSize D + 1) + 2) * (b + 2) * (b + 3) ∧
      (∀ x, G.eval x ≠ 0) ∧
      (∀ x, decide (0 < G.eval x) = PPQTree.evalPP x T) := by
  let gs : Fin (qtreeSize D) → GapFunc α :=
    fun i => flattenGapQuery b (T.queries i) (PPQTree.queries_bits_le b T hT i)
  have hgs : ∀ i, (gs i).bits ≤ b := fun _ => le_rfl
  obtain ⟨G, hbits, hne, heval⟩ := fr96_p_pp_tt_finite b gs hgs T.evalFromTable
  refine ⟨G, hbits, hne, fun x => ?_⟩
  rw [heval x, PPQTree.evalPP_eq_eval x T, qtree_adaptive_eq_truthTable]
  congr 1
  funext i
  simp [gs]

/-- Polynomial-bit `P^{PP[O(log n)]}` language family: decided by an adaptive `PP` query tree of
depth `D n ≤ c_d * Nat.log 2 (n + 2) + c_0` whose queries have bit-length at most `(n + 2) ^ c_b`. -/
def InPAdaptiveLogPPFamily (L : LangFamily) : Prop :=
  ∃ (c_d c_0 c_b : Nat) (D : Nat → Nat) (T : ∀ n : Nat, PPQTree (Fin n → Bool) (D n)),
    (∀ n, D n ≤ c_d * Nat.log 2 (n + 2) + c_0) ∧
    (∀ n, PPQTree.BitsLe ((n + 2) ^ c_b) (T n)) ∧
    (∀ n x, L n x = PPQTree.evalPP x (T n))

/-- Logarithmic tree depth yields polynomial query count:
if `D ≤ c_d * Nat.log 2 (n + 2) + c_0`, then `qtreeSize D ≤ (n + 2) ^ (c_d + c_0)`. -/
theorem qtreeSize_log_poly_bound (n c_d c_0 D : Nat)
    (hD : D ≤ c_d * Nat.log 2 (n + 2) + c_0) :
    qtreeSize D ≤ (n + 2) ^ (c_d + c_0) := by
  rw [qtreeSize_eq]
  have hle1 : 2 ^ D - 1 ≤ 2 ^ D := Nat.sub_le _ _
  have hle2 : 2 ^ D ≤ 2 ^ (c_d * Nat.log 2 (n + 2) + c_0) :=
    Nat.pow_le_pow_right (by decide) hD
  have hsplit : 2 ^ (c_d * Nat.log 2 (n + 2) + c_0) =
      (2 ^ Nat.log 2 (n + 2)) ^ c_d * 2 ^ c_0 := by
    rw [pow_add, mul_comm c_d, pow_mul]
  have hlog : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hpow1 : (2 ^ Nat.log 2 (n + 2)) ^ c_d ≤ (n + 2) ^ c_d := Nat.pow_le_pow_left hlog c_d
  have hpow2 : 2 ^ c_0 ≤ (n + 2) ^ c_0 := Nat.pow_le_pow_left (by omega) c_0
  have hmul : (2 ^ Nat.log 2 (n + 2)) ^ c_d * 2 ^ c_0 ≤ (n + 2) ^ c_d * (n + 2) ^ c_0 :=
    Nat.mul_le_mul hpow1 hpow2
  rw [← pow_add] at hmul
  exact le_trans (le_trans hle1 hle2) (hsplit ▸ hmul)

/-- **Theorem 3 (`P^{PP[O(log n)]} ⊆ P^{PP}_{tt} = PP`, `fr96_p_pp_log_adaptive_subset_pp`):**
every adaptive `O(log n)`-query `PP` language family compiles to a polynomial-arity truth-table
reduction to `PP`, and therefore lies in `PP`. -/
theorem fr96_p_pp_log_adaptive_subset_pp {L : LangFamily} (hL : InPAdaptiveLogPPFamily L) :
    InPTT_PPFamily L ∧ InPPFamily L := by
  rcases hL with ⟨c_d, c_0, c_b, D, T, hD, hT, heval⟩
  have hptt : InPTT_PPFamily L := by
    refine ⟨c_d + c_0, c_b, fun n => qtreeSize (D n),
      fun n i => flattenGapQuery ((n + 2) ^ c_b) ((T n).queries i)
        (PPQTree.queries_bits_le ((n + 2) ^ c_b) (T n) (hT n) i),
      fun n => (T n).evalFromTable,
      fun n => qtreeSize_log_poly_bound n c_d c_0 (D n) (hD n),
      fun _ _ => le_rfl,
      fun n x => ?_⟩
    rw [heval n x, PPQTree.evalPP_eq_eval x (T n), qtree_adaptive_eq_truthTable]
    congr 1
    funext i
    simp
  exact ⟨hptt, (fr96_p_pp_tt_eq_pp_family L).mp hptt⟩

/-! ## Section 4: Theorem 4 (Circuits over Linear Threshold Gates and Adaptive `P^{PP}` Boundary) -/

/-- An integer-weighted linear threshold gate (`LTF`) on `n` Boolean inputs, firing iff
`threshold ≤ ∑_{j < n} weights j * [x j]`. -/
structure LTFGate (n : Nat) : Type where
  -- Integer weights on the `n` input wires.
  weights : Fin n → ℤ
  -- Integer firing threshold.
  threshold : ℤ

/-- Integer linear form `∑_{j < n} weights j * [x j]` of an `LTFGate`. -/
def LTFGate.linForm {n : Nat} (g : LTFGate n) (x : Fin n → Bool) : ℤ :=
  ∑ j : Fin n, if x j then g.weights j else 0

/-- Boolean output of an `LTFGate`: `true` iff `g.threshold ≤ g.linForm x`. -/
def LTFGate.eval {n : Nat} (g : LTFGate n) (x : Fin n → Bool) : Bool :=
  decide (g.threshold ≤ g.linForm x)

/-- Compile any `LTFGate n` into a `GapFunc (Fin n → Bool)` computing
`g.linForm x - g.threshold + 1`, strictly positive iff `g.eval x = true`. -/
def LTFGate.toGapFunc {n : Nat} (g : LTFGate n) : GapFunc (Fin n → Bool) :=
  (GapFunc.finSumAuto fun j : Fin n =>
    GapFunc.scale (g.weights j) (GapFunc.ofBool fun x => x j)).sub
    (GapFunc.const (g.threshold - 1))

/-- Exact evaluation of `LTFGate.toGapFunc`: `g.linForm x - (g.threshold - 1)`. -/
theorem LTFGate.eval_toGapFunc {n : Nat} (g : LTFGate n) (x : Fin n → Bool) :
    g.toGapFunc.eval x = g.linForm x - (g.threshold - 1) := by
  unfold LTFGate.toGapFunc LTFGate.linForm
  rw [GapFunc.eval_sub, GapFunc.eval_finSumAuto, GapFunc.eval_const]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GapFunc.eval_scale, GapFunc.eval_ofBool]
  cases x j <;> simp

/-- `0 < g.toGapFunc.eval x` iff `g.eval x = true`. -/
theorem LTFGate.toGapFunc_pos_iff {n : Nat} (g : LTFGate n) (x : Fin n → Bool) :
    0 < g.toGapFunc.eval x ↔ g.eval x = true := by
  rw [g.eval_toGapFunc]
  unfold LTFGate.eval
  simp only [decide_eq_true_eq]
  omega

/-- Witness bit-length bound for `LTFGate.toGapFunc`: if every weight and `threshold - 1` has
constant bit-length at most `W`, then `g.toGapFunc.bits ≤ (Nat.log 2 n + 1) + W + 1`. -/
theorem LTFGate.bits_toGapFunc_le {n : Nat} (W : Nat) (g : LTFGate n)
    (hw : ∀ j : Fin n, (GapFunc.const (g.weights j) : GapFunc (Fin n → Bool)).bits ≤ W)
    (ht : (GapFunc.const (g.threshold - 1) : GapFunc (Fin n → Bool)).bits ≤ W) :
    g.toGapFunc.bits ≤ (Nat.log 2 n + 1) + W + 1 := by
  unfold LTFGate.toGapFunc
  rw [GapFunc.bits_sub]
  have hsum : (GapFunc.finSumAuto fun j : Fin n =>
      GapFunc.scale (g.weights j) (GapFunc.ofBool fun x : Fin n → Bool => x j)).bits ≤
      (Nat.log 2 n + 1) + W := by
    refine GapFunc.bits_finSumAuto_le W _ fun j => ?_
    rw [GapFunc.bits_scale, GapFunc.bits_ofBool, add_zero]
    exact hw j
  omega

/-- **Theorem 4 (Arbitrary Boolean Function over `m` Linear Threshold Gates,
`fr96_circuit_over_ltf_compile`):** any `m`-input Boolean function `E : (Fin m → Bool) → Bool`
composed with `m` integer-weighted linear threshold gates of weight bit-length `≤ W` compiles into
a single `GapFunc (Fin n → Bool)` with explicit polynomial witness bit-length in
`(m, Nat.log 2 n, W)`. -/
theorem fr96_circuit_over_ltf_compile {n m : Nat} (W : Nat)
    (gates : Fin m → LTFGate n)
    (hw : ∀ i j, (GapFunc.const ((gates i).weights j) : GapFunc (Fin n → Bool)).bits ≤ W)
    (ht : ∀ i, (GapFunc.const ((gates i).threshold - 1) : GapFunc (Fin n → Bool)).bits ≤ W)
    (E : (Fin m → Bool) → Bool) :
    let b := (Nat.log 2 n + 1) + W + 1
    ∃ G : GapFunc (Fin n → Bool),
      G.bits = m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3) ∧
      (∀ x, G.eval x ≠ 0) ∧
      (∀ x, decide (0 < G.eval x) = E (fun i => (gates i).eval x)) := by
  intro b
  let gs : Fin m → GapFunc (Fin n → Bool) := fun i => (gates i).toGapFunc
  have hgs : ∀ i, (gs i).bits ≤ b := fun i => (gates i).bits_toGapFunc_le W (hw i) (ht i)
  obtain ⟨G, hbits, hne, heval⟩ := fr96_p_pp_tt_finite b gs hgs (fun _ v => E v)
  refine ⟨G, hbits, hne, fun x => ?_⟩
  rw [heval x]
  congr 1
  funext i
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact (gates i).toGapFunc_pos_iff x)

/-- Elementary exponential-vs-quadratic domination: `k * (k + 3) + 2 ≤ 2 ^ (k + 2)` for every
`k : Nat`. -/
theorem mul_add_three_add_two_le_two_pow : ∀ k : Nat, k * (k + 3) + 2 ≤ 2 ^ (k + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
      have ih := mul_add_three_add_two_le_two_pow (k + 2)
      have hpow : 2 ^ (k + 3 + 2) = 2 * 2 ^ (k + 2 + 2) := by
        have he : k + 3 + 2 = (k + 2 + 2) + 1 := by omega
        rw [he, pow_succ']
      have hstep : (k + 3) * (k + 3 + 3) + 2 ≤ 2 * ((k + 2) * (k + 2 + 3) + 2) := by nlinarith
      omega

/-- **Adaptive `P^{PP}` Boundary Contrast (`qtreeSize_linear_superpoly`):**
unlike `O(log n)`-depth adaptive query trees (where `qtreeSize D ≤ (n + 2) ^ (c_d + c_0)` by
`qtreeSize_log_poly_bound`), a depth-`n` adaptive query tree has `qtreeSize n = 2 ^ n - 1` nodes,
which strictly exceeds every fixed polynomial `(n + 2) ^ k` at `n = 2 ^ (k + 2)`. This captures
why Fortnow–Reingold's non-adaptive truth-table closure gives `P^{PP[O(log n)]} ⊆ P^{PP}_{tt} = PP`
while full adaptive `P^{PP} = PP` (where Toda's `PH ⊆ P^{PP}` resides) remains open. -/
theorem qtreeSize_linear_superpoly (k : Nat) :
    ∃ n : Nat, (n + 2) ^ k < qtreeSize n := by
  refine ⟨2 ^ (k + 2), ?_⟩
  rw [qtreeSize_eq]
  have hbase : 2 ≤ 2 ^ (k + 2) := by
    have h4 : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hn2 : 2 ^ (k + 2) + 2 ≤ 2 ^ (k + 3) := by
    have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
    omega
  have h1 : (2 ^ (k + 2) + 2) ^ k ≤ 2 ^ (k * (k + 3)) := by
    calc (2 ^ (k + 2) + 2) ^ k
          ≤ (2 ^ (k + 3)) ^ k := Nat.pow_le_pow_left hn2 k
      _ = 2 ^ ((k + 3) * k) := (pow_mul 2 (k + 3) k).symm
      _ = 2 ^ (k * (k + 3)) := by rw [mul_comm]
  have hexp : k * (k + 3) + 2 ≤ 2 ^ (k + 2) := mul_add_three_add_two_le_two_pow k
  have h2 : 2 ^ (k * (k + 3) + 2) ≤ 2 ^ (2 ^ (k + 2)) :=
    Nat.pow_le_pow_right (by decide) hexp
  have hquad : 2 ^ (k * (k + 3) + 2) = 4 * 2 ^ (k * (k + 3)) := by ring
  have h3 : 4 * 2 ^ (k * (k + 3)) ≤ 2 ^ (2 ^ (k + 2)) := hquad ▸ h2
  have hpos : 1 ≤ 2 ^ (k * (k + 3)) := Nat.one_le_pow _ 2 (by decide)
  have h4 : (2 ^ (k + 2) + 2) ^ k + 1 < 2 ^ (2 ^ (k + 2)) := by omega
  exact Nat.lt_sub_of_add_lt h4

end PNP.FR96PPTruthTableClosureTheorem
