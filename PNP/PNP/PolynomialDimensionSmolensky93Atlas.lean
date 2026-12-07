/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Smol93AC0pLinearAlgebraLBTheorem
import PNP.AC0ParityLowerBound
import PNP.AC0ModPFregeCountingCore
import PNP.AC0ModPFregeCountingSeparations
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.WilliamsACC0Bridge

/-!
# Polynomial-Dimension Lower Bounds & `AC⁰[p]` Separations Atlas (Smolensky 1993)

This atlas unifies the 4-module formalization of Roman Smolensky (*On representations by
low-degree polynomials*, *Proceedings of the 34th Annual IEEE Symposium on Foundations of Computer
Science (FOCS '93)*, pp. 130–138, 1993, `doi:10.1109/sfcs.1993.366874`) with five published
circuit-complexity, proof-complexity, and barrier modules in `PNP`:

1. **`PNP.Smol93HilbertDimensionCore`:**
   - Universal Boolean-cube function space `FuncSpace F n`, multilinear polynomial subspaces
     `PolyLe F n d`, linear independence of all `2^n` multilinear monomials over every field `F`,
     exact Hilbert dimensions `dim_F(PolyLe F n d) = binomSum n d`, elementary central-binomial
     upper/lower bounds (`C(n, ⌊n/2⌋)^2 * (n + 1) ≤ (2^n)^2` and `2^n ≤ (n + 1) * C(n, ⌊n/2⌋)`),
     restriction-map kernel dimension (`|Sᶜ|`), and Smolensky's universal Hilbert-function error
     lemma (`smol93_hilbert_error_lemma`, `smol93_polyLe_surjective_res_bound`).
2. **`PNP.Smol93ExactModAndMajDegreeCore`:**
   - Characteristic-independent lower/upper Hamming-layer interpolation (`lowerLayer_interpolation`,
     `upperLayer_interpolation`) yielding Smolensky's 3-line surjectivity proof for `MAJ_n` over
     **every field `F` of arbitrary characteristic (including `𝔽_2`!)** (`smol93_maj_agree_and_error_bound`,
     `smol93_maj_exact_degree_lb`: exact degree `≥ ⌈n/2⌉`, error `≥ 1/2 - 1/(2c)` for
     `c^2 * (2d + 1)^2 ≤ n + 1`).
   - Root-of-unity coordinate change (`smol93_rootChar_approx_lb`), `AdjoinRoot` field extension
     (`exists_nontrivial_root_of_unity_ext`), and `(q - 2)`-bit shift-padding reduction proving
     unconditional `MOD_q` approximation and exact-degree lower bounds (`d ≥ n - (q - 2)`) over
     every field where `q` has a divisor `r ≥ 2` with `(r : F) ≠ 0`, including `PARITY` over `𝔽_3`
     and `MOD_3` over `𝔽_2`.
3. **`PNP.Smol93AC0pLinearAlgebraLBTheorem`:**
   - Flagship `MAJ_n` (`smol93_maj_universal_field_approx_lb`) and `MOD_q`
     (`smol93_mod_q_approx_lb_over_fp`) approximation theorems, self-contained Razborov–Smolensky
     randomized low-degree `𝔽_p` polynomial approximation for acyclic unbounded-fan-in `AC⁰[p]`
     DAG circuits (`ac0pDag_razborov_smolensky_approx`), exponential `2^{Ω(n^{1/(2h)})}` lower
     bounds (`smol93_prob_poly_to_ac0p_circuit_lb`) and polynomial-size impossibility for both
     `MAJ_n` (all primes `p`, including `p = 2`) and `MOD_q` (`p ≠ q` primes), plus sharpness and
     characteristic-contrast witnesses (`MAJ_3` exact degree `2` in `𝔽_2` vs. `3` in `ℚ`;
     `PARITY_n` degree-`1` collapse in `𝔽_2` vs. degree `n` in char `≠ 2`).
4. **Live Cross-Module Bridges (`Sections 1–5`):**
   - `PNP.AC0ParityLowerBound`: bridges our characteristic-`≠ 2` `PARITY_n` Hilbert lower bound
     with `parity_not_in_AC0` via exact pointwise equivalence `parityBool n x = parityVec x`.
   - `PNP.AC0ModPFregeCountingCore` & `PNP.AC0ModPFregeCountingSeparations`: transfers our
     universal-characteristic `MAJ_n` Hilbert lower bound directly onto the live
     `PNP.ModularBoundedArith.AC0ModPCircuit` model (`smol93_maj_exp_lb_for_ac0ModPCircuit`,
     `smol93_maj_not_in_ac0ModPCircuit` for EVERY prime `p`, including `p = 2`), unified with
     `AC⁰[p]`-Frege counting and BIKPP height lower bounds.
   - `PNP.ThresholdAndNaturalProofsFrontier`: exhibits an explicit single-gate depth-`1`
     `LTFGate` (`majLTFGate n`) computing `MAJ_n`, yielding an unconditional `MAJ_n ∈ TC⁰ \ AC⁰[p]`
     separation for every prime `p` alongside `parity_separates_TC0_from_AC0_3`.
   - `PNP.WilliamsACC0Bridge`: documents the composite `ACC⁰[6]` barrier where `ZMod 6` has zero
     divisors (`2 * 3 = 0`) and is not a field, paired with `symPlus_degree_monomial_barrier` and
     `parity_ptf_requires_degree_n`.

## Honest Scope, Related Formalizations, & Limitations

- **Related Lean 4 Prior Art:** `mcmorrod-web/lean-complexity-theory` v0.5.0 (`297195e2`)
  independently formalized `SmolenskyAC0p`, proving Razborov–Smolensky's `PARITY ∉ AC⁰[p]`
  lower bound. The present 4-module formalization targets Roman Smolensky's broader 1993 FOCS
  Hilbert-function / function-space surjectivity framework (`doi:10.1109/sfcs.1993.366874`),
  working uniformly over **every field `F` of arbitrary characteristic** (including `𝔽_2` and
  characteristic `0`) to prove: (i) `MAJ_n` exact degree `⌈n/2⌉`, `1/2 - O(d/√n)` approximation
  error, and `MAJ_n ∉ AC⁰[p]` for every prime `p` (including `p = 2`, where `PARITY` collapses
  to degree `1`), (ii) coprime `MOD_q` approximation and exact-degree lower bounds via
  root-of-unity extensions and `(q - 2)`-bit shift-padding, (iii) sharpness and characteristic
  contrasts (`MAJ_3` degree `2` in `𝔽_2` vs. `3` in `ℚ`; `PARITY_n` degree `1` in `𝔽_2` vs.
  degree `n` in char `≠ 2`), and (iv) live cross-module bridges across `AC⁰`, `AC⁰[p]`-Frege,
  `TC⁰`, and `ACC⁰`.
- **Universal Field Generality of `MAJ_n`:** `smol93_maj_universal_field_approx_lb` holds
  unconditionally over **every field `F` of arbitrary characteristic** (`0` or any prime `p`,
  including `𝔽_2`) via the direct 3-line Hilbert-surjectivity proof on `(1 - P) * g_L + P * g_U`.
- **Exact Quantitative Constants:** In `smol93_prob_poly_to_ac0p_maj_circuit_lb` (and its live
  `AC0ModPCircuit` transfer), any depth-`h` `AC⁰[p]` circuit of size `S` computing `MAJ_n` obeys
  `p^ℓ ≤ 4 * S` whenever `4 * (2 * (ℓ * (p - 1))^h + 1)^2 ≤ n + 1`, giving an explicit
  `S = 2^{Ω_p(n^{1/(2h)})}` lower bound. For `MOD_q` (`p ≠ q` primes), the `(q - 2)`-bit
  shift-padding reduction yields `p^ℓ ≤ 4 * 2^(q - 2) * S` whenever
  `4 * ((ℓ * (p - 1))^h + 2)^2 ≤ n - (q - 2) + 1`, with zero degree blowup in `q` and a
  `2^{-(q - 2)}` error-density factor (explicitly `Ω_q(1)` for fixed `q`).
- **Composite-Modulus `ACC⁰[6]` Barrier:** Smolensky's Hilbert-dimension method requires the
  coefficient ring to be a **field** (used in `finrank_polyLe`, `lowerLayer_interpolation`, and
  Fermat's Little Theorem in `ZMod p`). Over composite moduli such as `ZMod 6`, `2 * 3 = 0`
  prevents field-dimension arguments from simultaneously capturing both `MOD_2` and `MOD_3` gates;
  super-polynomial `ACC⁰[6]` lower bounds for explicit functions in `P` / `TC⁰` remain open, and
  Williams' `NEXP ⊈ ACC⁰` approach (`PNP.WilliamsACC0Bridge`) bypasses polynomial approximation
  via `SYM⁺` compilation and fast circuit-SAT algorithms.
-/

namespace PNP.PolynomialDimensionSmolensky93Atlas

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.Smol93AC0pLinearAlgebraLBTheorem

/-! ## Section 1: Bridge to `PNP.AC0ParityLowerBound` (`PARITY ∉ AC⁰`) -/

/-- Exact pointwise agreement between `parityBool n x` and `PNP.AC0ParityLowerBound.parityVec x`. -/
theorem parityBool_eq_parityVec {n : Nat} (x : Cube n) :
    parityBool n x = PNP.AC0ParityLowerBound.parityVec x := by
  have hlist : ∀ l : List Bool,
      PNP.AC0ParityLowerBound.parityWord l = decide ((l.countP (fun b => b)) % 2 = 1) := by
    intro l
    induction l with
    | nil => rfl
    | cons b bs ih =>
      rw [PNP.AC0ParityLowerBound.parityWord_cons, ih]
      cases b
      · simp
      · simp only [List.countP_cons, Bool.true_xor, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one (bs.countP (fun b => b)) with h0 | h1
        · have h1' : (bs.countP (fun b => b) + 1) % 2 = 1 := by omega
          rw [h0, h1']; decide
        · have h0' : (bs.countP (fun b => b) + 1) % 2 = 0 := by omega
          rw [h1, h0']; decide
  dsimp only [PNP.AC0ParityLowerBound.parityVec, parityBool]
  rw [hlist]
  have hcnt : (List.ofFn x).countP (fun b => b) = hammingWeight x := by
    have hmap : List.ofFn x = (List.finRange n).map x := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp
    rw [hmap, List.countP_map, List.countP_eq_length_filter]
    have hnd : ((List.finRange n).filter ((fun b => b) ∘ x)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    dsimp only [hammingWeight]
    congr 1
    ext i
    simp
  rw [hcnt]

/-- **Bridge 1 (`AC0ParityLowerBound`):**
Combines `PNP.AC0ParityLowerBound.parity_not_in_AC0`, exact `parityBool = parityVec` equivalence,
the universal characteristic-`≠ 2` Hilbert lower bound for `PARITY_n`, and the characteristic-`2`
degree-`1` collapse contrast. -/
theorem smol93_bridge_ac0_parity :
    (∀ {n : Nat} (x : Cube n), parityBool n x = PNP.AC0ParityLowerBound.parityVec x) ∧
    (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        (C n).eval x = PNP.AC0ParityLowerBound.parityWord x)) ∧
    (∀ (n : Nat),
      (parityPolyF2 n ∈ PolyLe (ZMod 2) n 1 ∧
        ∀ x : Cube n, parityPolyF2 n x = parityFun (ZMod 2) n x) ∧
      (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ {d : Nat} (P : FuncSpace F n),
        P ∈ PolyLe F n d →
        (∀ S : Finset (Cube n), (∀ x ∈ S, P x = parityFun F n x) →
          2 ^ n - binomSum n ((n + d) / 2) ≤ Sᶜ.card) ∧
        ((∀ x : Cube n, P x = parityFun F n x) → n ≤ d))) :=
  ⟨fun x => parityBool_eq_parityVec x,
   fun d A k C hwf hvc hd hsz => PNP.AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hd hsz,
   fun n => ⟨(smol93_parity_deg1_collapse_over_f2.{0} n).1,
     fun F _ h2 {_d} P hP =>
       ⟨fun S hS => (smol93_parity_approx_lb F h2 P hP S hS).2,
        fun hex => smol93_parity_exact_degree_lb F h2 P hP hex⟩⟩⟩

/-! ## Section 2: Bridge to `AC0ModPFregeCountingCore` & `AC0ModPFregeCountingSeparations` -/

/-- Exact embedding of `PNP.ModularBoundedArith.MultilinearPoly F n` of degree `≤ D` into
`PolyLe F n D`. -/
theorem multilinearPoly_eval_mem_polyLe (F : Type*) [Field F] {n D : Nat}
    (P : PNP.ModularBoundedArith.MultilinearPoly F n) (hdeg : P.degLe D) :
    (fun x : Cube n =>
      PNP.ModularBoundedArith.MultilinearPoly.eval P
        (PNP.ModularBoundedArith.MultilinearPoly.boolVecToRing x)) ∈ PolyLe F n D := by
  rw [mem_polyLe_iff_exists_coeffs]
  refine ⟨P, fun T hT => hdeg T (Nat.lt_of_not_ge hT), ?_⟩
  funext x
  rw [Finset.sum_apply]
  dsimp only [PNP.ModularBoundedArith.MultilinearPoly.eval,
    PNP.ModularBoundedArith.MultilinearPoly.boolVecToRing,
    PNP.ModularBoundedArith.MultilinearPoly.boolToRing, monomialFun, boolToField]
  apply Finset.sum_congr rfl
  intro T _
  rfl

/-- **Live Cross-Model Transfer — Exponential `MAJ_n` Lower Bound for `AC0ModPCircuit` (All Primes `p`):**
Combines `PNP.ModularBoundedArith.ac0ModP_approximated_by_low_deg_poly` with Smolensky's universal
Hilbert-dimension `MAJ_n` bound `smol93_maj_quarter_error` to prove that for EVERY prime `p`
(including `p = 2`!), any `C : PNP.ModularBoundedArith.AC0ModPCircuit p n` of depth `≤ h` and
size `≤ S` computing `majBool n` satisfies `p^ℓ ≤ 4 * S` whenever
`4 * (2 * (ℓ * (p - 1))^h + 1)^2 ≤ n + 1`. -/
theorem smol93_maj_exp_lb_for_ac0ModPCircuit {p n h S ℓ : Nat} [Fact p.Prime]
    (hℓ : 1 ≤ ℓ) (hn : 4 * (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2 ≤ n + 1)
    (C : PNP.ModularBoundedArith.AC0ModPCircuit p n) (hdepth : C.depth ≤ h) (hsize : C.size ≤ S)
    (hcomp : ∀ x : Cube n, C.eval x = majBool n x) :
    p ^ ℓ ≤ 4 * S := by
  obtain ⟨P, hPdeg, _, _, hPerr, _⟩ :=
    PNP.ModularBoundedArith.ac0ModP_approximated_by_low_deg_poly (p := p) hℓ C
  have hbase : 1 ≤ ℓ * (p - 1) := by
    simpa using Nat.mul_le_mul hℓ (show 1 ≤ p - 1 by have := (Fact.out : p.Prime).two_le; omega)
  have hPdeg' : P.degLe ((ℓ * (p - 1)) ^ h) :=
    PNP.ModularBoundedArith.MultilinearPoly.degLe_mono hPdeg (Nat.pow_le_pow_right hbase hdepth)
  let Q : FuncSpace (ZMod p) n := fun x =>
    PNP.ModularBoundedArith.MultilinearPoly.eval P
      (PNP.ModularBoundedArith.MultilinearPoly.boolVecToRing x)
  have hQmem : Q ∈ PolyLe (ZMod p) n ((ℓ * (p - 1)) ^ h) :=
    multilinearPoly_eval_mem_polyLe (ZMod p) P hPdeg'
  let Ag := agreeSet Q (majFun (ZMod p) n)
  have hagree : ∀ x ∈ Ag, Q x = majFun (ZMod p) n x := fun x hx => (Finset.mem_filter.mp hx).2
  have hlb := smol93_maj_quarter_error (ZMod p) hn Q hQmem Ag hagree
  rw [← errSet_eq_compl_agreeSet] at hlb
  have herr_eq : (errSet Q (majFun (ZMod p) n)).card =
      (Finset.univ.filter fun x : Fin n → Bool =>
        PNP.ModularBoundedArith.MultilinearPoly.eval P
          (PNP.ModularBoundedArith.MultilinearPoly.boolVecToRing x) ≠
          PNP.ModularBoundedArith.MultilinearPoly.boolToRing (C.eval x)).card := by
    congr 1
    ext x
    rw [errSet, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Q, majFun, hcomp x]
    rfl
  rw [herr_eq] at hlb
  have hcomb : 2 ^ n * p ^ ℓ ≤ 2 ^ n * (4 * S) := by
    calc 2 ^ n * p ^ ℓ
        ≤ 4 * (Finset.univ.filter fun x : Fin n → Bool =>
            PNP.ModularBoundedArith.MultilinearPoly.eval P
              (PNP.ModularBoundedArith.MultilinearPoly.boolVecToRing x) ≠
              PNP.ModularBoundedArith.MultilinearPoly.boolToRing (C.eval x)).card * p ^ ℓ :=
          Nat.mul_le_mul_right _ hlb
      _ = 4 * (p ^ ℓ * (Finset.univ.filter fun x : Fin n → Bool =>
            PNP.ModularBoundedArith.MultilinearPoly.eval P
              (PNP.ModularBoundedArith.MultilinearPoly.boolVecToRing x) ≠
              PNP.ModularBoundedArith.MultilinearPoly.boolToRing (C.eval x)).card) := by ring
      _ ≤ 4 * (C.size * 2 ^ n) := Nat.mul_le_mul_left 4 hPerr
      _ ≤ 4 * (S * 2 ^ n) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hsize)
      _ = 2 ^ n * (4 * S) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))

/-- **Live Cross-Model Impossibility (`MAJ ∉ AC⁰[p]` for `AC0ModPCircuit`, All Primes `p`):**
No constant-depth, polynomial-size `PNP.ModularBoundedArith.AC0ModPCircuit p` family computes
`MAJ_n` for all `n` (for every prime `p`, including `p = 2`). -/
theorem smol93_maj_not_in_ac0ModPCircuit (p h k : Nat) [Fact p.Prime]
    (C : (n : Nat) → PNP.ModularBoundedArith.AC0ModPCircuit p n)
    (hdepth : ∀ n, (C n).depth ≤ h)
    (hsize : ∀ n, (C n).size ≤ (n + 2) ^ k) :
    ¬ ∀ (n : Nat) (x : Cube n), (C n).eval x = majBool n x := by
  intro hcomp
  let B := 4 * (3 * (p - 1) ^ h) ^ 2 + 2
  obtain ⟨ℓ, hℓ1, hbig⟩ := exists_pow_two_gt_poly (4 * B ^ k) (2 * h * k)
  let n := 4 * (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2
  have hn_cond : 4 * (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2 ≤ n + 1 := by omega
  have hlb := smol93_maj_exp_lb_for_ac0ModPCircuit hℓ1 hn_cond (C n) (hdepth n) (hsize n) (hcomp n)
  have h2le : 2 ^ ℓ ≤ p ^ ℓ := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le ℓ
  have hn_le : n + 2 ≤ B * (ℓ + 1) ^ (2 * h) := by
    have h1 : 2 * (ℓ * (p - 1)) ^ h + 1 ≤ 3 * (p - 1) ^ h * (ℓ + 1) ^ h := by
      rw [mul_pow]
      have hℓpow : ℓ ^ h ≤ (ℓ + 1) ^ h := Nat.pow_le_pow_left (by omega) h
      have hmul : ℓ ^ h * (p - 1) ^ h ≤ (p - 1) ^ h * (ℓ + 1) ^ h := by
        rw [Nat.mul_comm ((p - 1) ^ h)]
        exact Nat.mul_le_mul_right _ hℓpow
      have hpos : 1 ≤ (p - 1) ^ h * (ℓ + 1) ^ h := by
        simpa using Nat.mul_le_mul
          (Nat.one_le_pow h (p - 1) (by have := (Fact.out : p.Prime).two_le; omega))
          (Nat.one_le_pow h (ℓ + 1) (by omega))
      nlinarith
    have hsq : (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2 ≤
        (3 * (p - 1) ^ h) ^ 2 * (ℓ + 1) ^ (2 * h) := by
      calc (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2
          ≤ (3 * (p - 1) ^ h * (ℓ + 1) ^ h) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = (3 * (p - 1) ^ h) ^ 2 * ((ℓ + 1) ^ h) ^ 2 := by ring
        _ = (3 * (p - 1) ^ h) ^ 2 * (ℓ + 1) ^ (2 * h) := by
            rw [← pow_mul, Nat.mul_comm h 2]
    have hpos2 : 1 ≤ (ℓ + 1) ^ (2 * h) := Nat.one_le_pow _ _ (by omega)
    calc n + 2 = 4 * (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2 + 2 := rfl
      _ ≤ 4 * ((3 * (p - 1) ^ h) ^ 2 * (ℓ + 1) ^ (2 * h)) + 2 * (ℓ + 1) ^ (2 * h) := by nlinarith
      _ = B * (ℓ + 1) ^ (2 * h) := by dsimp [B]; ring
  have h4S : 4 * (n + 2) ^ k ≤ 4 * B ^ k * (ℓ + 1) ^ (2 * h * k) := by
    calc 4 * (n + 2) ^ k ≤ 4 * (B * (ℓ + 1) ^ (2 * h)) ^ k :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn_le k)
      _ = 4 * (B ^ k * ((ℓ + 1) ^ (2 * h)) ^ k) := by rw [mul_pow]
      _ = 4 * B ^ k * (ℓ + 1) ^ (2 * h * k) := by rw [← pow_mul]; ring
  omega

/-- **Bridge 2 (`AC0ModPFregeCountingCore` & `AC0ModPFregeCountingSeparations`):**
Unifies our universal `MAJ_n` impossibility for `AC0ModPCircuit` (all primes `p`) and distinct-prime
`MOD_q` lower bounds with `AC⁰[p]`-Frege counting dominance and BIKPP `QMatchTreeDeriv` height lower
bounds. -/
theorem smol93_bridge_ac0ModP_frege_counting (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    (∀ (h k : Nat) (C : (n : Nat) → PNP.ModularBoundedArith.AC0ModPCircuit p n),
      (∀ n, (C n).depth ≤ h) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Cube n), (C n).eval x = majBool n x) ∧
    (∀ (h k : Nat) (C : (n : Nat) → PNP.ModularBoundedArith.AC0ModPCircuit p n),
      (∀ n, (C n).depth ≤ h) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Cube n), (C n).eval x = PNP.ModularBoundedArith.modQFin q n x) ∧
    (∀ (d : Nat), 1 ≤ d →
      PNP.AC0FregeTseitinSeparations.StrictPSimulates
        (PNP.ModularFregeCore.ac0ModPFregeSystem p d (Fact.out : p.Prime).pos)
        (PNP.ParisWilkieAC0FregeIndependence.ac0PKFregeSystem d)) ∧
    (∀ (N h : Nat), ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
      PNP.AC0ModPFregeCountingCore.QMatchTreeDeriv p q N h (.leaf false) →
        ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2) := by
  have hbundle := PNP.AC0ModPFregeCountingSeparations.ac0ModPFrege_counting_and_smolensky_bundle
    p q hne
  exact ⟨fun h k C hd hs => smol93_maj_not_in_ac0ModPCircuit p h k C hd hs,
    hbundle.2.2.2.1,
    fun d hd => (PNP.AC0ModPFregeCountingCore.ac0ModP_strictly_p_dominates_ac0PKFrege_all
      p d (Fact.out : p.Prime).two_le hd).1,
    fun N h hndiv hN π =>
      PNP.AC0ModPFregeCountingCore.bikpp_ac0_plus_countP_on_countQ_height_lb hne hndiv hN π⟩

/-! ## Section 3: Bridge to `PNP.ThresholdAndNaturalProofsFrontier` (`MAJ ∈ TC⁰ \ AC⁰[p]`) -/

/-- Explicit single-gate `LTFGate n` with uniform weight `2` and threshold `n` computing `MAJ_n`. -/
def majLTFGate (n : Nat) : PNP.ThresholdAndNaturalProofsFrontier.LTFGate n where
  weights := fun _ => 2
  threshold := (n : Int)

/-- The weighted sum of `majLTFGate n` equals `2 * hammingWeight x`. -/
theorem majLTFGate_weightedSum {n : Nat} (x : Cube n) :
    (majLTFGate n).weightedSum x = (2 * hammingWeight x : Int) := by
  dsimp only [PNP.ThresholdAndNaturalProofsFrontier.LTFGate.weightedSum, majLTFGate]
  have hcast : ∀ (l : List (Fin n)),
      PNP.ThresholdAndNaturalProofsFrontier.intSum l (fun i => if x i then (2 : Int) else 0) =
      (2 * l.countP (fun i => x i = true) : Int) := by
    intro l
    induction l with
    | nil => simp [PNP.ThresholdAndNaturalProofsFrontier.intSum]
    | cons a as ih =>
      have hstep : PNP.ThresholdAndNaturalProofsFrontier.intSum (a :: as)
          (fun i => if x i then (2 : Int) else 0) =
          (if x a then (2 : Int) else 0) +
          PNP.ThresholdAndNaturalProofsFrontier.intSum as
            (fun i => if x i then (2 : Int) else 0) := by
        have hcons : a :: as = [a] ++ as := rfl
        rw [hcons, PNP.ThresholdAndNaturalProofsFrontier.intSum_append]
        simp [PNP.ThresholdAndNaturalProofsFrontier.intSum]
      rw [hstep, ih, List.countP_cons]
      cases hxa : x a
      · simp
      · simp only [↓reduceIte, decide_true, Nat.cast_add, Nat.cast_one]
        ring
  rw [hcast]
  have hcnt : (List.finRange n).countP (fun i => x i = true) = hammingWeight x := by
    rw [List.countP_eq_length_filter]
    have hnd : ((List.finRange n).filter (fun i => decide (x i = true))).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    dsimp only [hammingWeight]
    congr 1
    ext i
    simp
  rw [hcnt]

/-- `majLTFGate n` computes `majBool n` exactly on every Boolean cube input `x : Cube n`. -/
theorem majLTFGate_eval {n : Nat} (x : Cube n) :
    (majLTFGate n).eval x = majBool n x := by
  dsimp only [PNP.ThresholdAndNaturalProofsFrontier.LTFGate.eval, majBool]
  rw [majLTFGate_weightedSum]
  dsimp only [majLTFGate]
  have hiff : ((n : Int) ≤ (2 * hammingWeight x : Int)) ↔ n ≤ 2 * hammingWeight x := by
    exact_mod_cast Iff.rfl
  simp [hiff]

/-- **Bridge 3 (`ThresholdAndNaturalProofsFrontier` — `MAJ ∈ TC⁰ \ AC⁰[p]` for Every Prime `p`):**
Combines the single-gate `LTFGate` upper bound (`majLTFGate n`) with Smolensky's universal
impossibility `MAJ ∉ AC⁰[p]` (for every prime `p`, including `p = 2`, on both `AC0pDagCircuit`
and `AC0ModPCircuit`), alongside the live `TC⁰` vs. `AC⁰[3]` separation for `PARITY`. -/
theorem smol93_bridge_tc0_vs_ac0p_separation (p : Nat) [Fact p.Prime] :
    (∀ (n : Nat) (x : Cube n), (majLTFGate n).eval x = majBool n x) ∧
    (∀ (h k : Nat) (C : (n : Nat) → AC0pDagCircuit n p),
      (∀ n, (C n).depth ≤ h) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Cube n), (C n).eval x = majBool n x) ∧
    (∀ (h k : Nat) (C : (n : Nat) → PNP.ModularBoundedArith.AC0ModPCircuit p n),
      (∀ n, (C n).depth ≤ h) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Cube n), (C n).eval x = majBool n x) ∧
    (PNP.ThresholdAndNaturalProofsFrontier.InTC0 PNP.AC0ParityLowerBound.parityWord ∧
      ¬ PNP.ThresholdAndNaturalProofsFrontier.InAC0_3 PNP.AC0ParityLowerBound.parityWord) :=
  ⟨fun _ x => majLTFGate_eval x,
   fun h k C hd hs => smol93_maj_not_in_poly_size_ac0p p h k C hd hs,
   fun h k C hd hs => smol93_maj_not_in_ac0ModPCircuit p h k C hd hs,
   ⟨PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3.1,
    PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3.2.1⟩⟩

/-! ## Section 4: Bridge to `PNP.WilliamsACC0Bridge` (Composite `ACC⁰[6]` Barrier Context) -/

/-- Witness that `ZMod 6` has nonzero zero divisors (`2 * 3 = 0`), obstructing field-dimension
Smolensky arguments for composite `ACC⁰[6]`. -/
theorem zmod6_has_zero_divisors :
    ((2 : ZMod 6) ≠ 0) ∧ ((3 : ZMod 6) ≠ 0) ∧ ((2 : ZMod 6) * (3 : ZMod 6) = 0) := by
  decide

/-- **Bridge 4 (`WilliamsACC0Bridge` — `AC⁰[p]` Prime-Field Wall vs. Composite `ACC⁰[6]` Barrier):**
Pairs Smolensky's prime-field `MAJ_n` / `MOD_q` lower bounds and the `ZMod 6` zero-divisor barrier
with Williams' `SYM⁺` monomial-degree barrier (`symPlus_degree_monomial_barrier`) and exact
degree-`n` integer PTF wall for `PARITY` (`parity_ptf_requires_degree_n`). -/
theorem smol93_bridge_williams_acc0_barrier (n : Nat) :
    (((2 : ZMod 6) ≠ 0) ∧ ((3 : ZMod 6) ≠ 0) ∧ ((2 : ZMod 6) * (3 : ZMod 6) = 0)) ∧
    (∀ (P : PNP.WilliamsACC0Bridge.IntPTF n),
      (∀ x : PNP.WilliamsACC0Bridge.Word, x.length = n →
        P.evalMask (PNP.WilliamsPolynomialMethod.wordToMask x) =
          (PNP.WilliamsACC0Bridge.majMajParity n).eval x) →
      n ≤ P.deg) ∧
    (∀ (F : Type) [Field F], ∀ {d : Nat} (P : FuncSpace F n), P ∈ PolyLe F n d →
      (∀ x : Cube n, P x = majFun F n x) → (n + 1) / 2 ≤ d) ∧
    (∀ (d : Nat) (ms : List Nat), ms.Nodup →
      (∀ s ∈ ms, s < 2 ^ n ∧ PNP.WilliamsPolynomialMethod.popcount n s ≤ d) →
      ms.length ≤ PNP.AC0ParityLowerBound.sumChoose n d ∧ ms.length ≤ 2 ^ n) :=
  ⟨zmod6_has_zero_divisors,
   fun P hP => PNP.WilliamsACC0Bridge.parity_ptf_requires_degree_n n P hP,
   fun F _ {_d} P hP hex => smol93_maj_exact_degree_lb F P hP hex,
   (PNP.WilliamsACC0Bridge.symPlus_degree_monomial_barrier n).1⟩

/-! ## Section 5: Master Smolensky (1993) Atlas Theorem -/

/-- **Master Atlas Theorem (`polynomial_dimension_smolensky93_master_atlas`):**
Packages the complete Smolensky (1993) polynomial-dimension lower-bound pipeline together with
its sharpness witnesses and all five live `PNP` bridges. -/
theorem polynomial_dimension_smolensky93_master_atlas (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    (∀ (F : Type) [Field F], ∀ {n d : Nat} (P : FuncSpace F n), P ∈ PolyLe F n d →
      ∀ (S : Finset (Cube n)), (∀ x ∈ S, P x = majFun F n x) →
        S.card ≤ binomSum n (d + n / 2) ∧ 2 ^ n - binomSum n (d + n / 2) ≤ Sᶜ.card) ∧
    (∀ {n h S ℓ : Nat}, 1 ≤ ℓ → 4 * (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2 ≤ n + 1 →
      ∀ (C : AC0pDagCircuit n p), C.depth ≤ h → C.size ≤ S →
      (∀ x : Cube n, C.eval x = majBool n x) → p ^ ℓ ≤ 4 * S) ∧
    (∀ {n h S ℓ : Nat}, q - 2 ≤ n → 1 ≤ ℓ →
      4 * ((ℓ * (p - 1)) ^ h + 2) ^ 2 ≤ n - (q - 2) + 1 →
      ∀ (C : AC0pDagCircuit n p), C.depth ≤ h → C.size ≤ S →
      (∀ x : Cube n, C.eval x = modQBool q n x) → p ^ ℓ ≤ 4 * 2 ^ (q - 2) * S) ∧
    (maj3PolyF2 ∈ PolyLe (ZMod 2) 3 2 ∧
      (∀ x : Cube 3, maj3PolyF2 x = majFun (ZMod 2) 3 x) ∧
      (¬ ∃ P ∈ PolyLe (ZMod 2) 3 1, ∀ x : Cube 3, P x = majFun (ZMod 2) 3 x)) ∧
    (maj3PolyRat ∈ PolyLe ℚ 3 3 ∧
      (∀ x : Cube 3, maj3PolyRat x = majFun ℚ 3 x) ∧
      (¬ ∃ P ∈ PolyLe ℚ 3 2, ∀ x : Cube 3, P x = majFun ℚ 3 x)) ∧
    (∀ (n : Nat) (x : Cube n), (majLTFGate n).eval x = majBool n x) ∧
    (∀ (h k : Nat) (C : (n : Nat) → PNP.ModularBoundedArith.AC0ModPCircuit p n),
      (∀ n, (C n).depth ≤ h) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Cube n), (C n).eval x = majBool n x) ∧
    (((2 : ZMod 6) ≠ 0) ∧ ((3 : ZMod 6) ≠ 0) ∧ ((2 : ZMod 6) * (3 : ZMod 6) = 0)) :=
  ⟨fun F _ {_n _d} P hP S hS => smol93_maj_agree_and_error_bound F P hP S hS,
   fun hℓ hn C hd hs hc => smol93_prob_poly_to_ac0p_maj_circuit_lb hℓ hn C hd hs hc,
   fun hnq hℓ hn C hd hs hc =>
     smol93_prob_poly_to_ac0p_modq_circuit_lb (Fact.out : q.Prime) hne hnq hℓ hn C hd hs hc,
   smol93_maj3_exact_deg2_over_f2,
   smol93_maj3_exact_deg3_over_rat,
   fun _ x => majLTFGate_eval x,
   fun h k C hd hs => smol93_maj_not_in_ac0ModPCircuit p h k C hd hs,
   zmod6_has_zero_divisors⟩

end PNP.PolynomialDimensionSmolensky93Atlas
