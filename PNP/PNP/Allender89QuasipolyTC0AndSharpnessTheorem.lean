/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Allender89Depth3ThresholdCollapseCore

/-!
# Allender (1989) `AC⁰ ⊆ qTC⁰_3` Theorems and Sharpness (`PNP.Allender89QuasipolyTC0AndSharpnessTheorem`)

This module packages the flagship simulation and lower-bound transfer theorems of Eric Allender
(1989), together with structural sharpness bounds and kernel-checked `decide` witnesses:

- Eric Allender (1989), *"A note on the power of threshold circuits"*,
  *Proceedings of the 30th Annual Symposium on Foundations of Computer Science (FOCS 1989)*,
  pp. 580–584 (`doi:10.1109/sfcs.1989.63538`).

Specifically, this module proves:

1. **Flagship Theorem 1 (`allender89_ac0_in_depth3_quasipoly_maj`,
   `allender89_ac0_subset_quasipoly_tc0_3`):**
   Every depth-`d`, size-`s` layered `AC⁰` circuit `C` on `n` inputs is computed **EXACTLY on all
   `{0, 1}^n`** by a well-formed unweighted depth-3 `MAJ ∘ MAJ ∘ AND` circuit (`Depth3MAJCircuit n`)
   with bottom `AND` fan-in `D ≤ (Nat.log 2 (4 * s) + 2) ^ d` and total size
   `≤ 1 + (8 * n + 1) * (2 * (n + 1) ^ D + 1)`, yielding the uniform asymptotic inclusion
   `InAC0Family F → InQuasipolyDepth3MAJFamily F` (`2 ^ (O((log n)^{d+1}))`).
2. **Flagship Theorem 2 (`allender89_lower_bound_transfer`,
   `allender89_super_quasipoly_not_in_ac0`):**
   Contrapositive lower-bound transfer: any Boolean function family requiring super-quasipolynomial
   unweighted depth-3 `MAJ ∘ MAJ ∘ AND` circuits lies unconditionally outside `AC⁰`.
3. **Structural Sharpness and Counterexamples:**
   - **Exact `PARITY_n` Depth-2 `MAJ ∘ MAJ` Upper Bound (`parity_exact_depth2_maj_size`):**
     Constructive unweighted depth-2 `MAJ ∘ MAJ` circuit (`maxAndFanIn ≤ 1`, `topFanIn ≤ n + 1`,
     `totalSize ≤ 2 * n + 2`) computing `parityFn n` exactly on all `x : Fin n → Bool`.
   - **Depth-1 Linear Threshold Impossibility (`xor2_not_single_threshold`,
     `parity_not_single_threshold`):** Exact 4-point linear-inequality contradiction showing no
     single linear threshold gate (even with arbitrary signed integer weights) computes `PARITY_n`
     for any `n ≥ 2`.
   - **Deterministic `GF(2)` Degree Sharpness (`det_gf2_poly_or_degree_ge`):** Every deterministic
     `GF2Poly n` computing `OR_n` (`n ≥ 1`) has degree `≥ n`, proved via hypercube parity
     summation, demonstrating why probabilistic `GF(2)` polynomials are essential.
4. **Executable `decide` Witnesses:**
   Kernel-checked `decide` verifications (pure kernel reduction) for `parity_eq_alt_sum_thresholds`
   (`m = 3, 4`), exact `2 ^ (-t)` error counts of `probOrGF2` (`m = 3, t = 2`), exact `parityFn`
   evaluation of `parityDepth2MAJ` (`n = 3, 4`), and concrete `Depth3MAJCircuit` realizations of
   `OR_3` and `AND_2 ∘ OR_2` across all `2 ^ n` inputs.
-/

namespace PNP.Allender89QuasipolyTC0AndSharpnessTheorem

open PNP.Allender89ProbGF2PolyAndParityCore
open PNP.Allender89Depth3ThresholdCollapseCore

/-! ## Section 1: Flagship Simulation and Quasipolynomial Inclusion (`AC⁰ ⊆ qTC⁰_3`) -/

/-- Explicit degree ceiling `(Nat.log 2 (4 * s) + 2) ^ d` for Allender (1989)'s simulation of a
depth-`d`, size-`s` `AC⁰` circuit. -/
def allender89DegBound (d s : Nat) : Nat :=
  (Nat.log 2 (4 * s) + 2) ^ d

/-- Explicit unweighted depth-3 `MAJ ∘ MAJ ∘ AND` total-size ceiling
`1 + (8 * n + 1) * (2 * (n + 1) ^ D + 1)` where `D = allender89DegBound d s`. -/
def allender89SizeBound (n d s : Nat) : Nat :=
  let D := allender89DegBound d s
  1 + (8 * n + 1) * (2 * (n + 1) ^ D + 1)

/-- Tighter degree ceiling `(Nat.log 2 (4 * s) + 1) ^ d` is bounded by `allender89DegBound d s`. -/
theorem repParam_pow_le_allender89DegBound (d s : Nat) :
    (allenderRepParam s) ^ d ≤ allender89DegBound d s := by
  unfold allenderRepParam allender89DegBound
  exact Nat.pow_le_pow_left (Nat.le_succ _) d

/-- **Flagship Theorem 1 (`allender89_ac0_in_depth3_quasipoly_maj`):**
Every depth-`d`, size-`s` layered `AC⁰` circuit `C` on `n` inputs is computed **EXACTLY on all
`x : Fin n → Bool`** by a well-formed unweighted depth-3 `MAJ ∘ MAJ ∘ AND` circuit
`M : Depth3MAJCircuit n` with:
- bottom `AND` fan-in `≤ allender89DegBound d s = (Nat.log 2 (4 * s) + 2) ^ d`,
- Layer-2 threshold fan-in `≤ (n + 1) ^ (allender89DegBound d s)`,
- top `MAJ` fan-in `≤ (8 * n + 1) * ((n + 1) ^ (allender89DegBound d s) + 1)`,
- total circuit size `≤ allender89SizeBound n d s`. -/
theorem allender89_ac0_in_depth3_quasipoly_maj {n d : Nat} (C : AC0Circuit n d) :
    let D := allender89DegBound d C.size
    ∃ M : Depth3MAJCircuit n,
      M.WellFormed ∧
      (∀ x : Fin n → Bool, M.eval x = C.eval x) ∧
      M.maxAndFanIn ≤ D ∧
      M.maxMidFanIn ≤ (n + 1) ^ D ∧
      M.topFanIn ≤ (8 * n + 1) * ((n + 1) ^ D + 1) ∧
      M.totalSize ≤ allender89SizeBound n d C.size := by
  intro D
  obtain ⟨M, hwf, hev, hand, hmid, htop, htot⟩ := allender89_ac0_to_depth3_maj C
  have hDle : (allenderRepParam C.size) ^ d ≤ D := repParam_pow_le_allender89DegBound d C.size
  have hpow : (n + 1) ^ ((allenderRepParam C.size) ^ d) ≤ (n + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos n) hDle
  refine ⟨M, hwf, hev, Nat.le_trans hand hDle, Nat.le_trans hmid hpow, ?_, ?_⟩
  · exact Nat.le_trans htop (Nat.mul_le_mul_left _ (Nat.add_le_add_right hpow 1))
  · unfold allender89SizeBound
    exact Nat.le_trans htot
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpow) 1)) 1)

/-- Predicate stating that `f : (Fin n → Bool) → Bool` is computed by a depth-`d` `AC⁰` circuit of
gate count at most `s`. -/
def HasAC0Circuit {n : Nat} (f : (Fin n → Bool) → Bool) (d s : Nat) : Prop :=
  ∃ C : AC0Circuit n d, C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval x = f x

/-- Predicate stating that `f : (Fin n → Bool) → Bool` is computed by a well-formed unweighted
depth-3 `MAJ ∘ MAJ ∘ AND` circuit of total size at most `S`. -/
def HasDepth3MAJCircuit {n : Nat} (f : (Fin n → Bool) → Bool) (S : Nat) : Prop :=
  ∃ M : Depth3MAJCircuit n, M.WellFormed ∧ M.totalSize ≤ S ∧ ∀ x : Fin n → Bool, M.eval x = f x

/-- Uniform constant-depth, polynomial-size `AC⁰` Boolean function family class. -/
def InAC0Family (F : ∀ n : Nat, (Fin n → Bool) → Bool) : Prop :=
  ∃ d A k : Nat, ∀ n : Nat, HasAC0Circuit (F n) d (A * (n + 2) ^ k)

/-- Quasipolynomial-size unweighted depth-3 `MAJ ∘ MAJ ∘ AND` (`qTC⁰_3`) Boolean function family
class: total size bounded by `2 ^ (c * (Nat.log 2 (n + 2) + 1) ^ e)`. -/
def InQuasipolyDepth3MAJFamily (F : ∀ n : Nat, (Fin n → Bool) → Bool) : Prop :=
  ∃ c e : Nat, ∀ n : Nat, HasDepth3MAJCircuit (F n) (2 ^ (c * (Nat.log 2 (n + 2) + 1) ^ e))

/-- Monotonicity of `allender89DegBound d s` in the circuit size `s`. -/
theorem allender89DegBound_mono {d s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    allender89DegBound d s₁ ≤ allender89DegBound d s₂ := by
  unfold allender89DegBound
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left 4 h)) 2) d

/-- Monotonicity of `allender89SizeBound n d s` in the circuit size `s`. -/
theorem allender89SizeBound_mono {n d s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    allender89SizeBound n d s₁ ≤ allender89SizeBound n d s₂ := by
  unfold allender89SizeBound
  have hD := allender89DegBound_mono (d := d) h
  have hpow := Nat.pow_le_pow_right (Nat.succ_pos n) hD
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpow) 1)) 1

private theorem log_mul_le_add (a b : Nat) : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have ha1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
      have hb1 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
      have hprod : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
        have hlt : a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt ha1 hb1
        rw [← Nat.pow_add] at hlt
        have hexp : Nat.log 2 a + 1 + (Nat.log 2 b + 1) = Nat.log 2 a + Nat.log 2 b + 2 := by omega
        rwa [hexp] at hlt
      have hlog : Nat.log 2 (a * b) < Nat.log 2 a + Nat.log 2 b + 2 :=
        (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero ha hb)).mpr hprod
      omega

private theorem log_pow_le_mul (b k : Nat) : Nat.log 2 (b ^ k) ≤ k * (Nat.log 2 b + 1) := by
  induction k with
  | zero => simp
  | succ k' ih =>
      rw [Nat.pow_succ, Nat.succ_mul]
      have h := log_mul_le_add (b ^ k') b
      omega

/-- Explicit quasipolynomial power-of-two upper bound on `allender89SizeBound` for polynomial
`AC⁰` circuit size `s = A * (n + 2) ^ k`:
`allender89SizeBound n d (A * (n + 2) ^ k) ≤ 2 ^ (c * (Nat.log 2 (n + 2) + 1) ^ (d + 1))`. -/
theorem allender89SizeBound_quasipoly (d A k : Nat) :
    ∃ c : Nat, ∀ n : Nat,
      allender89SizeBound n d (A * (n + 2) ^ k) ≤
        2 ^ (c * (Nat.log 2 (n + 2) + 1) ^ (d + 1)) := by
  let B := Nat.log 2 (4 * A) + k + 4
  refine ⟨B ^ d + 10, ?_⟩
  intro n
  let L := Nat.log 2 (n + 2) + 1
  have hL_pos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hlog_s : Nat.log 2 (4 * (A * (n + 2) ^ k)) + 2 ≤ B * L := by
    have hmul : 4 * (A * (n + 2) ^ k) = (4 * A) * (n + 2) ^ k := (Nat.mul_assoc 4 A _).symm
    rw [hmul]
    have h1 := log_mul_le_add (4 * A) ((n + 2) ^ k)
    have h2 : Nat.log 2 ((n + 2) ^ k) ≤ k * L := log_pow_le_mul (n + 2) k
    have h3 : Nat.log 2 (4 * A) + 4 ≤ (Nat.log 2 (4 * A) + 4) * L :=
      Nat.le_mul_of_pos_right _ hL_pos
    have h4 : k * L + (Nat.log 2 (4 * A) + 4) * L = B * L := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  have hD_le : allender89DegBound d (A * (n + 2) ^ k) ≤ B ^ d * L ^ d := by
    unfold allender89DegBound
    calc (Nat.log 2 (4 * (A * (n + 2) ^ k)) + 2) ^ d
        ≤ (B * L) ^ d := Nat.pow_le_pow_left hlog_s d
      _ = B ^ d * L ^ d := Nat.mul_pow B L d
  have hn1_le : n + 1 ≤ 2 ^ L := by
    have hlt : n + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
    omega
  have hpow_le : (n + 1) ^ (allender89DegBound d (A * (n + 2) ^ k)) ≤
      2 ^ (B ^ d * L ^ (d + 1)) := by
    calc (n + 1) ^ (allender89DegBound d (A * (n + 2) ^ k))
        ≤ (2 ^ L) ^ (allender89DegBound d (A * (n + 2) ^ k)) := Nat.pow_le_pow_left hn1_le _
      _ = 2 ^ (L * allender89DegBound d (A * (n + 2) ^ k)) := (Nat.pow_mul 2 L _).symm
      _ ≤ 2 ^ (L * (B ^ d * L ^ d)) := Nat.pow_le_pow_right (by decide : 0 < 2)
            (Nat.mul_le_mul_left L hD_le)
      _ = 2 ^ (B ^ d * L ^ (d + 1)) := by
            congr 1
            rw [Nat.pow_succ]
            ac_rfl
  have h8n_le : 8 * n + 1 ≤ 2 ^ (L + 3) := by
    have hlt : n + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
    have hpow3 : 2 ^ (L + 3) = 8 * 2 ^ L := by
      rw [Nat.pow_add, Nat.mul_comm]
    omega
  have h2pow_pos : 1 ≤ 2 ^ (B ^ d * L ^ (d + 1)) := Nat.pow_pos (by decide : 0 < 2)
  have hinner : 2 * (n + 1) ^ (allender89DegBound d (A * (n + 2) ^ k)) + 1 ≤
      4 * 2 ^ (B ^ d * L ^ (d + 1)) := by
    omega
  have htot_step : allender89SizeBound n d (A * (n + 2) ^ k) ≤
      2 ^ (L + 6 + B ^ d * L ^ (d + 1)) := by
    unfold allender89SizeBound
    have hmul1 : (8 * n + 1) * (2 * (n + 1) ^ (allender89DegBound d (A * (n + 2) ^ k)) + 1) ≤
        2 ^ (L + 3) * (4 * 2 ^ (B ^ d * L ^ (d + 1))) :=
      Nat.mul_le_mul h8n_le hinner
    have hrhs : 2 ^ (L + 3) * (4 * 2 ^ (B ^ d * L ^ (d + 1))) =
        2 ^ (L + 5 + B ^ d * L ^ (d + 1)) := by
      have h4 : (4 : Nat) = 2 ^ 2 := rfl
      rw [h4, ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    have h1_le : 1 ≤ 2 ^ (L + 5 + B ^ d * L ^ (d + 1)) := Nat.pow_pos (by decide : 0 < 2)
    have hdouble : 2 ^ (L + 5 + B ^ d * L ^ (d + 1)) + 2 ^ (L + 5 + B ^ d * L ^ (d + 1)) =
        2 ^ (L + 6 + B ^ d * L ^ (d + 1)) := by
      have hexp : L + 6 + B ^ d * L ^ (d + 1) = (L + 5 + B ^ d * L ^ (d + 1)) + 1 := by omega
      conv_rhs => rw [hexp, Nat.pow_succ, Nat.mul_two]
    dsimp only
    omega
  have hL_pow : L ≤ L ^ (d + 1) := by
    calc L = L ^ 1 := (Nat.pow_one L).symm
      _ ≤ L ^ (d + 1) := Nat.pow_le_pow_right hL_pos (Nat.succ_le_succ (Nat.zero_le d))
  have h1_pow : 1 ≤ L ^ (d + 1) := Nat.pow_pos hL_pos
  have hexp_le : L + 6 + B ^ d * L ^ (d + 1) ≤ (B ^ d + 10) * L ^ (d + 1) := by
    rw [Nat.add_mul]
    have h7 : L + 6 ≤ 10 * L ^ (d + 1) := by omega
    omega
  exact Nat.le_trans htot_step (Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le)

/-- **Uniform Quasipolynomial Inclusion `AC⁰ ⊆ qTC⁰_3` (`allender89_ac0_subset_quasipoly_tc0_3`):**
Every constant-depth, polynomial-size `AC⁰` Boolean function family is computed exactly by a
quasipolynomial-size unweighted depth-3 `MAJ ∘ MAJ ∘ AND` circuit family. -/
theorem allender89_ac0_subset_quasipoly_tc0_3 {F : ∀ n : Nat, (Fin n → Bool) → Bool}
    (hF : InAC0Family F) : InQuasipolyDepth3MAJFamily F := by
  rcases hF with ⟨d, A, k, hAC0⟩
  obtain ⟨c, hc⟩ := allender89SizeBound_quasipoly d A k
  refine ⟨c, d + 1, ?_⟩
  intro n
  rcases hAC0 n with ⟨C, hsz, hev⟩
  obtain ⟨M, hwf, hMev, _, _, _, hMtot⟩ := allender89_ac0_in_depth3_quasipoly_maj C
  refine ⟨M, hwf, ?_, fun x => (hMev x).trans (hev x)⟩
  exact Nat.le_trans hMtot (Nat.le_trans (allender89SizeBound_mono hsz) (hc n))

/-! ## Section 2: Flagship Theorem 2 — Contrapositive Lower-Bound Transfer -/

/-- **Flagship Theorem 2 (`allender89_lower_bound_transfer`):**
Pointwise contrapositive lower-bound transfer: if `f : (Fin n → Bool) → Bool` has NO well-formed
unweighted depth-3 `MAJ ∘ MAJ ∘ AND` circuit of size `≤ allender89SizeBound n d s`, then `f` has NO
depth-`d` `AC⁰` circuit of size `≤ s`. -/
theorem allender89_lower_bound_transfer {n d s : Nat} {f : (Fin n → Bool) → Bool}
    (hlb : ¬ HasDepth3MAJCircuit f (allender89SizeBound n d s)) :
    ¬ HasAC0Circuit f d s := by
  intro ⟨C, hsz, hev⟩
  obtain ⟨M, hwf, hMev, _, _, _, hMtot⟩ := allender89_ac0_in_depth3_quasipoly_maj C
  apply hlb
  exact ⟨M, hwf, Nat.le_trans hMtot (allender89SizeBound_mono hsz),
    fun x => (hMev x).trans (hev x)⟩

/-- Asymptotic contrapositive lower-bound transfer: any Boolean function family outside
quasipolynomial unweighted depth-3 `MAJ ∘ MAJ ∘ AND` (`qTC⁰_3`) is unconditionally outside `AC⁰`. -/
theorem allender89_super_quasipoly_not_in_ac0 {F : ∀ n : Nat, (Fin n → Bool) → Bool}
    (hlb : ¬ InQuasipolyDepth3MAJFamily F) : ¬ InAC0Family F :=
  fun hAC0 => hlb (allender89_ac0_subset_quasipoly_tc0_3 hAC0)

/-! ## Section 3: Exact `PARITY_n` Depth-2 `MAJ ∘ MAJ` Upper Bound -/

/-- Exact `n`-variable Boolean parity function `x_0 ⊕ x_1 ⊕ ⋯ ⊕ x_{n-1}`. -/
def parityFn (n : Nat) (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldr (fun i acc => Bool.xor (x i) acc) false

/-- Degree-1 multilinear `GF(2)` polynomial `x_0 ⊕ x_1 ⊕ ⋯ ⊕ x_{n-1}` representing `PARITY_n`. -/
def parityGF2Poly (n : Nat) : GF2Poly n :=
  (List.finRange n).map (fun i => ({i} : Finset (Fin n)))

/-- `parityGF2Poly n` evaluates identically to `parityFn n`. -/
theorem eval_parityGF2Poly (n : Nat) (x : Fin n → Bool) :
    GF2Poly.eval (parityGF2Poly n) x = parityFn n x := by
  unfold parityGF2Poly parityFn
  have h : ∀ l : List (Fin n),
      GF2Poly.eval (l.map (fun i => ({i} : Finset (Fin n)))) x =
      l.foldr (fun i acc => Bool.xor (x i) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
        simp only [List.map_cons, GF2Poly.eval_cons, evalMono_singleton, List.foldr_cons, ih]
  exact h (List.finRange n)

/-- `parityGF2Poly n` has degree at most `1`. -/
theorem deg_parityGF2Poly_le_one (n : Nat) : GF2Poly.deg (parityGF2Poly n) ≤ 1 := by
  rw [GF2Poly.deg_le_iff]
  intro m hm
  simp only [parityGF2Poly, List.mem_map] at hm
  rcases hm with ⟨i, _, rfl⟩
  simp

/-- `parityGF2Poly n` has exact monomial count `n`. -/
theorem monomialCount_parityGF2Poly (n : Nat) :
    GF2Poly.monomialCount (parityGF2Poly n) = n := by
  simp [GF2Poly.monomialCount, parityGF2Poly]

/-- Constructive unweighted depth-2 `MAJ ∘ MAJ` circuit for `PARITY_n` (realized as a
`Depth3MAJCircuit n` with `maxAndFanIn ≤ 1`, i.e., trivial fan-in-1 input wires feeding `≤ n + 1`
Layer-2 unweighted threshold gates and a single top unweighted `MAJ` gate). -/
def parityDepth2MAJ (n : Nat) : Depth3MAJCircuit n :=
  compileMajOfGF2Polys [parityGF2Poly n]

/-- **Sharpness Theorem 1 (`parity_exact_depth2_maj_size`):**
For every `n : Nat`, `parityDepth2MAJ n` is a well-formed unweighted depth-2 `MAJ ∘ MAJ` circuit
(`maxAndFanIn ≤ 1`) computing `parityFn n` **EXACTLY on all `x : Fin n → Bool`** with:
- `n` fan-in-1 wire nodes,
- `topFanIn ≤ n + 1` Layer-2 unweighted threshold gates,
- `maxMidFanIn ≤ n`,
- `totalSize ≤ 2 * n + 2` (linear `O(n)` size, contrasting with exponential `AC⁰` lower bounds!). -/
theorem parity_exact_depth2_maj_size (n : Nat) :
    let C := parityDepth2MAJ n
    C.WellFormed ∧
    (∀ x : Fin n → Bool, C.eval x = parityFn n x) ∧
    C.maxAndFanIn ≤ 1 ∧
    C.andGates.length = n ∧
    C.maxMidFanIn ≤ n ∧
    C.topFanIn ≤ n + 1 ∧
    C.totalSize ≤ 2 * n + 2 := by
  intro C
  have hodd : ([parityGF2Poly n] : List (GF2Poly n)).length % 2 = 1 := rfl
  have hbounds := compileMajOfGF2Polys_bounds [parityGF2Poly n] hodd 1 n
    (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact deg_parityGF2Poly_le_one n)
    (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact Nat.le_of_eq (monomialCount_parityGF2Poly n))
  have handLen : C.andGates.length = n := by
    simp [C, parityDepth2MAJ, compileMajOfGF2Polys, length_concatPolyAndGates, totalMonomials,
      parityGF2Poly]
  refine ⟨hbounds.1, ?_, hbounds.2.1, handLen, hbounds.2.2.1, ?_, ?_⟩
  · intro x
    dsimp only [C, parityDepth2MAJ]
    rw [compileMajOfGF2Polys_eval [parityGF2Poly n] hodd x]
    simp only [List.countP_singleton, List.length_singleton, eval_parityGF2Poly]
    cases parityFn n x <;> decide
  · have htop := hbounds.2.2.2.2.1
    simpa [C, parityDepth2MAJ] using htop
  · have htot := hbounds.2.2.2.2.2
    simp only [List.length_singleton, Nat.one_mul] at htot
    change (compileMajOfGF2Polys [parityGF2Poly n]).totalSize ≤ 2 * n + 2
    omega

/-! ## Section 4: Depth-1 Threshold Failure on `PARITY` and Deterministic `GF(2)` Degree Sharpness -/

/-- A single weighted linear threshold gate (`LTF`) over `n` Boolean inputs with arbitrary signed
integer weights `w : Fin n → Int` and integer threshold `θ : Int`. -/
structure LinearThresholdGate (n : Nat) where
  -- Signed integer input weights.
  weights : Fin n → Int
  -- Integer threshold `θ`.
  threshold : Int

namespace LinearThresholdGate

/-- Evaluates a `LinearThresholdGate n` on `x : Fin n → Bool`: outputs `true` iff
`θ ≤ ∑_{i : Fin n} (if x i then weights i else 0)`. -/
def eval {n : Nat} (g : LinearThresholdGate n) (x : Fin n → Bool) : Bool :=
  decide (g.threshold ≤ ∑ i : Fin n, if x i then g.weights i else 0)

end LinearThresholdGate

/-- **Sharpness Theorem 2 (`xor2_not_single_threshold`):**
Exact 4-point linear-inequality contradiction showing `PARITY_2` (`x_0 ⊕ x_1`) CANNOT be computed
by any single linear threshold gate (even with arbitrary signed integer weights), proving depth-2
threshold circuits are strictly necessary for `PARITY` and depth-3 `MAJ ∘ MAJ ∘ AND` is tight. -/
theorem xor2_not_single_threshold (w₀ w₁ θ : Int) :
    ¬ (∀ x : Fin 2 → Bool,
      decide (θ ≤ (if x 0 then w₀ else 0) + (if x 1 then w₁ else 0)) = Bool.xor (x 0) (x 1)) := by
  intro h
  have h00 := h (fun _ => false)
  have h10 := h (fun i => decide (i = 0))
  have h01 := h (fun i => decide (i = 1))
  have h11 := h (fun _ => true)
  simp only [Bool.false_xor, decide_eq_false_iff_not, not_le] at h00
  have h00' : (0 : Int) < θ := by simpa using h00
  have h10' : θ ≤ w₀ := by
    have : decide (θ ≤ w₀ + 0) = true := by simpa using h10
    have := decide_eq_true_eq.mp this
    omega
  have h01' : θ ≤ w₁ := by
    have : decide (θ ≤ 0 + w₁) = true := by simpa using h01
    have := decide_eq_true_eq.mp this
    omega
  have h11' : w₀ + w₁ < θ := by
    have : decide (θ ≤ w₀ + w₁) = false := by simpa using h11
    exact Int.not_le.mp (decide_eq_false_iff_not.mp this)
  omega

/-- General depth-1 impossibility: for every `n ≥ 2`, no `LinearThresholdGate n` computes
`parityFn n` on all `x : Fin n → Bool`. -/
theorem parity_not_single_threshold {n : Nat} (hn : 2 ≤ n) (g : LinearThresholdGate n) :
    ¬ (∀ x : Fin n → Bool, g.eval x = parityFn n x) := by
  intro h
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [i₀, i₁] at hval
    omega
  let embed : (Fin 2 → Bool) → (Fin n → Bool) := fun y i =>
    if i = i₀ then y 0 else if i = i₁ then y 1 else false
  apply xor2_not_single_threshold (g.weights i₀) (g.weights i₁) g.threshold
  intro y
  have hsum :
      (∑ i : Fin n, if embed y i then g.weights i else 0) =
      (if y 0 then g.weights i₀ else 0) + (if y 1 then g.weights i₁ else 0) := by
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert i₀ (insert i₁ (Finset.univ.erase i₀ |>.erase i₁)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
      by_cases h0 : i = i₀
      · exact Or.inl h0
      · by_cases h1 : i = i₁
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨h1, h0, trivial⟩)
    have hi₀_not : i₀ ∉ insert i₁ ((Finset.univ.erase i₀).erase i₁) := by
      simp [hne]
    have hi₁_not : i₁ ∉ (Finset.univ.erase i₀).erase i₁ := by
      simp
    rw [hsplit, Finset.sum_insert hi₀_not, Finset.sum_insert hi₁_not]
    have hrest :
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, (if embed y i then g.weights i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_erase] at hi
      simp [embed, hi.1, hi.2.1]
    rw [hrest, add_zero]
    simp [embed, hne.symm]
  have hpar : parityFn n (embed y) = Bool.xor (y 0) (y 1) := by
    have hcnt : (List.finRange n).countP (fun i => embed y i) =
        (if y 0 then 1 else 0) + (if y 1 then 1 else 0) := by
      have hnodup : ((List.finRange n).filter (fun i => embed y i)).Nodup :=
        (List.nodup_finRange n).filter _
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup]
      have hset : ((List.finRange n).filter (fun i => embed y i)).toFinset =
          (if y 0 then ({i₀} : Finset (Fin n)) else ∅) ∪
          (if y 1 then ({i₁} : Finset (Fin n)) else ∅) := by
        ext i
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Finset.mem_union]
        by_cases h0 : i = i₀
        · subst h0
          cases h0v : y 0 <;> cases h1v : y 1 <;> simp [embed, h0v, hne]
        · by_cases h1 : i = i₁
          · subst h1
            cases h0v : y 0 <;> cases h1v : y 1 <;> simp [embed, h1v, hne.symm]
          · cases h0v : y 0 <;> cases h1v : y 1 <;> simp [embed, h0, h1]
      rw [hset]
      have hdisj : Disjoint
          (if y 0 then ({i₀} : Finset (Fin n)) else ∅)
          (if y 1 then ({i₁} : Finset (Fin n)) else ∅) := by
        cases y 0 <;> cases y 1 <;> simp [hne]
      rw [Finset.card_union_of_disjoint hdisj]
      cases y 0 <;> cases y 1 <;> simp
    have hp : parityFn n (embed y) = listParity ((List.finRange n).map (embed y)) := by
      unfold parityFn listParity
      have hmap : ∀ l : List (Fin n),
          l.foldr (fun i acc => Bool.xor (embed y i) acc) false =
          (l.map (embed y)).foldr Bool.xor false := by
        intro l
        induction l with
        | nil => rfl
        | cons a rest ih => simp [ih]
      exact hmap (List.finRange n)
    rw [hp, listParity_eq_count_mod_two, List.countP_map]
    have hcnt' : (List.finRange n).countP (fun i => (fun b => b) (embed y i)) =
        (if y 0 then 1 else 0) + (if y 1 then 1 else 0) := hcnt
    change decide ((List.finRange n).countP (fun i => embed y i) % 2 = 1) = _
    rw [hcnt']
    cases y 0 <;> cases y 1 <;> decide
  have hev := h (embed y)
  unfold LinearThresholdGate.eval at hev
  rw [hsum, hpar] at hev
  exact hev

private theorem evalMono_true_card_even_of_ne_univ {n : Nat} {m : Finset (Fin n)}
    (hm : m ≠ Finset.univ) :
    (Finset.univ.filter (fun x : Fin n → Bool => evalMono m x = true)).card % 2 = 0 := by
  have hex : ∃ k : Fin n, k ∉ m := by
    by_contra hall
    push Not at hall
    apply hm
    ext i
    simp [hall i]
  rcases hex with ⟨k, hk⟩
  let S := Finset.univ.filter (fun x : Fin n → Bool => evalMono m x = true)
  let S₀ := S.filter (fun x => x k = false)
  let S₁ := S.filter (fun x => x k = true)
  have hflip : ∀ x : Fin n → Bool, evalMono m (flipCoord k x) = evalMono m x := by
    intro x
    unfold evalMono
    congr 1
    apply propext
    constructor
    · intro h i hi
      have hne : i ≠ k := fun heq => hk (heq ▸ hi)
      simpa [flipCoord, hne] using h i hi
    · intro h i hi
      have hne : i ≠ k := fun heq => hk (heq ▸ hi)
      simpa [flipCoord, hne] using h i hi
  have hbij : S₀.card = S₁.card := by
    refine Finset.card_bij (fun x _ => flipCoord k x) ?_ ?_ ?_
    · intro x hx
      simp only [S₀, S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨by rw [hflip]; exact hx.1, by simp [flipCoord, hx.2]⟩
    · intro x₁ _ x₂ _ heq
      have := congrArg (flipCoord k) heq
      simpa [flipCoord_involutive] using this
    · intro y hy
      refine ⟨flipCoord k y, ?_, flipCoord_involutive k y⟩
      simp only [S₀, S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨by rw [hflip]; exact hy.1, by simp [flipCoord, hy.2]⟩
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    simp only [S₀, S₁, Finset.mem_filter] at hx₀ hx₁
    rw [hx₀.2] at hx₁
    cases hx₁.2
  have hunion : S₀ ∪ S₁ = S := by
    ext x
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
    cases x k <;> simp
  have hsum : S.card = S₀.card + S₁.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  change S.card % 2 = 0
  omega

private theorem evalMono_univ_true_card (n : Nat) :
    (Finset.univ.filter (fun x : Fin n → Bool => evalMono (Finset.univ : Finset (Fin n)) x = true)).card =
      1 := by
  have hset : Finset.univ.filter
      (fun x : Fin n → Bool => evalMono (Finset.univ : Finset (Fin n)) x = true) =
      {fun _ => true} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, evalMono,
      decide_eq_true_eq]
    constructor
    · intro h
      funext i
      exact h i trivial
    · intro h i _
      subst h
      rfl
  rw [hset, Finset.card_singleton]

private theorem xor_filter_card_mod_two {α : Type} [Fintype α] [DecidableEq α]
    (f g : α → Bool) :
    (Finset.univ.filter (fun a => Bool.xor (f a) (g a) = true)).card % 2 =
      ((Finset.univ.filter (fun a => f a = true)).card +
       (Finset.univ.filter (fun a => g a = true)).card) % 2 := by
  let A := Finset.univ.filter (fun a => f a = true)
  let B := Finset.univ.filter (fun a => g a = true)
  let C := Finset.univ.filter (fun a => Bool.xor (f a) (g a) = true)
  have h1 : C = (A \ B) ∪ (B \ A) := by
    ext a
    simp only [A, B, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases f a <;> cases g a <;> simp
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_sdiff] at ha hb
    exact hb.2 ha.1
  have hC : C.card = (A \ B).card + (B \ A).card := by
    rw [h1, Finset.card_union_of_disjoint hdisj]
  have hA : A.card = (A \ B).card + (A ∩ B).card := by
    have := Finset.card_sdiff_add_card_inter A B
    omega
  have hB : B.card = (B \ A).card + (A ∩ B).card := by
    have := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at this
    omega
  change C.card % 2 = (A.card + B.card) % 2
  omega

/-- Hypercube parity Möbius identity: the parity of the number of inputs `x : Fin n → Bool` where
`GF2Poly.eval p x = true` equals the parity of the multiplicity of the top monomial `Finset.univ`
in `p`. -/
theorem gf2Poly_hypercube_parity_eq_top_coeff {n : Nat} (p : GF2Poly n) :
    (Finset.univ.filter (fun x : Fin n → Bool => GF2Poly.eval p x = true)).card % 2 =
      (p.count (Finset.univ : Finset (Fin n))) % 2 := by
  induction p with
  | nil => simp
  | cons m rest ih =>
      have hxor := xor_filter_card_mod_two (fun x => evalMono m x) (fun x => GF2Poly.eval rest x)
      have hcons :
          (Finset.univ.filter (fun x : Fin n → Bool => GF2Poly.eval (m :: rest) x = true)).card % 2 =
          ((Finset.univ.filter (fun x : Fin n → Bool => evalMono m x = true)).card +
           (Finset.univ.filter (fun x : Fin n → Bool => GF2Poly.eval rest x = true)).card) % 2 :=
        hxor
      rw [hcons, List.count_cons]
      by_cases hm : m = Finset.univ
      · subst hm
        rw [evalMono_univ_true_card]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hev := evalMono_true_card_even_of_ne_univ hm
        have hbeq : (m == Finset.univ) = false := beq_false_of_ne hm
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega

/-- **Sharpness Theorem 3 (`det_gf2_poly_or_degree_ge`):**
For every `n ≥ 1`, any deterministic `GF2Poly n` computing `exactOr` on all `{0, 1}^n` MUST have
degree at least `n`, proving why probabilistic `GF(2)` polynomials (degree `O(log s)` per layer)
are indispensable in Allender's simulation. -/
theorem det_gf2_poly_or_degree_ge {n : Nat} (hn : 1 ≤ n) (p : GF2Poly n)
    (hor : ∀ x : Fin n → Bool, GF2Poly.eval p x = exactOr x) :
    n ≤ GF2Poly.deg p := by
  have hfilt :
      Finset.univ.filter (fun x : Fin n → Bool => GF2Poly.eval p x = true) =
      Finset.univ \ {fun _ => false} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, hor x]
    constructor
    · intro ht hzero
      subst hzero
      have hf : exactOr (fun _ : Fin n => false) = false :=
        (exactOr_eq_false_iff _).mpr (fun _ => rfl)
      rw [hf] at ht
      cases ht
    · intro hne
      rw [exactOr_eq_true_iff]
      by_contra hall
      push Not at hall
      apply hne
      funext i
      exact Bool.eq_false_iff.mpr (hall i)
  have hcard :
      (Finset.univ.filter (fun x : Fin n → Bool => GF2Poly.eval p x = true)).card = 2 ^ n - 1 := by
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hodd_pow : (2 ^ n - 1) % 2 = 1 := by
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      conv_lhs => rw [hn_eq, Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.pow_pos (by decide : 0 < 2)
    omega
  have htop : (p.count (Finset.univ : Finset (Fin n))) % 2 = 1 := by
    rw [← gf2Poly_hypercube_parity_eq_top_coeff p, hcard, hodd_pow]
  have hpos_cnt : 0 < p.count (Finset.univ : Finset (Fin n)) := by omega
  have hmem : (Finset.univ : Finset (Fin n)) ∈ p := List.count_pos_iff.mp hpos_cnt
  have hcard_le := GF2Poly.card_le_deg hmem
  simpa using hcard_le

/-! ## Section 5: Executable Kernel-Checked `decide` Witnesses -/

/-- Executable `decide` witness verifying `parity_eq_alt_sum_thresholds` and
`posParityThresholdCount_eq` across all `S ∈ {0, 1, 2, 3}` for `m = 3`. -/
theorem parity_telescoping_m3_decide :
    ∀ S : Fin 4,
      (parityThrSpecs 3).countP (fun sp => decide (sp.2 ≤ (if sp.1 then 3 - S.val else S.val))) =
        3 / 2 + (if S.val % 2 = 1 then 1 else 0) := by
  decide

/-- Executable `decide` witness verifying `posParityThresholdCount_eq` across all
`S ∈ {0, 1, 2, 3, 4}` for `m = 4`. -/
theorem parity_telescoping_m4_decide :
    ∀ S : Fin 5,
      (parityThrSpecs 4).countP (fun sp => decide (sp.2 ≤ (if sp.1 then 4 - S.val else S.val))) =
        4 / 2 + (if S.val % 2 = 1 then 1 else 0) := by
  decide

/-- Executable bit-unpacking helper turning an integer mask `k < 2 ^ m` into `Fin m → Bool`. -/
def maskToVec (m k : Nat) : Fin m → Bool :=
  fun i => decide ((k / 2 ^ i.val) % 2 = 1)

/-- Executable seed-unpacking helper turning a 6-bit integer `s < 64` into `Fin 2 → Fin 3 → Bool`. -/
def maskToSeed3x2 (s : Nat) : Fin 2 → Fin 3 → Bool :=
  fun j i => decide ((s / 2 ^ (3 * j.val + i.val)) % 2 = 1)

/-- Executable `decide` witness verifying `probOrGF2 3 2` across ALL `64` seeds and ALL `8` inputs:
`0` errors on input `000` and **exact count `16 = 64 / 4`** errors on every nonzero input! -/
theorem probOrGF2_m3_t2_exact_err_decide :
    ((List.range 64).countP (fun s =>
      decide (probOrGF2 3 2 (maskToSeed3x2 s) (maskToVec 3 0) ≠ exactOr (maskToVec 3 0))) = 0) ∧
    (∀ k : Fin 7,
      (List.range 64).countP (fun s =>
        decide (probOrGF2 3 2 (maskToSeed3x2 s) (maskToVec 3 (k.val + 1)) ≠
          exactOr (maskToVec 3 (k.val + 1)))) = 16) := by
  decide

/-- Executable `decide` witness verifying `parityDepth2MAJ 3` computes `parityFn 3` exactly across
all `8` inputs in `{0, 1}^3`. -/
theorem parityDepth2MAJ_n3_decide :
    ∀ k : Fin 8, (parityDepth2MAJ 3).eval (maskToVec 3 k.val) = parityFn 3 (maskToVec 3 k.val) := by
  decide

/-- Executable `decide` witness verifying `parityDepth2MAJ 4` computes `parityFn 4` exactly across
all `16` inputs in `{0, 1}^4`. -/
theorem parityDepth2MAJ_n4_decide :
    ∀ k : Fin 16,
      (parityDepth2MAJ 4).eval (maskToVec 4 k.val) = parityFn 4 (maskToVec 4 k.val) := by
  decide

/-- Concrete 3-seed derandomized `Depth3MAJCircuit 3` for `OR_3`, compiled directly via
`compileMajOfGF2Polys` from three degree-2 `probOrGF2Poly` approximations (`x₀ ∨ x₁`, `x₁ ∨ x₂`,
and `x₀ ∨ x₂`). -/
def or3WitnessCircuit : Depth3MAJCircuit 3 :=
  let vars : Fin 3 → GF2Poly 3 := fun i => GF2Poly.var i
  let r₀ : Fin 2 → Fin 3 → Bool := fun j i =>
    if j.val = 0 then decide (i.val = 0) else decide (i.val = 1)
  let r₁ : Fin 2 → Fin 3 → Bool := fun j i =>
    if j.val = 0 then decide (i.val = 1) else decide (i.val = 2)
  let r₂ : Fin 2 → Fin 3 → Bool := fun j i =>
    if j.val = 0 then decide (i.val = 0) else decide (i.val = 2)
  compileMajOfGF2Polys [
    (probOrGF2Poly r₀ vars).reduce,
    (probOrGF2Poly r₁ vars).reduce,
    (probOrGF2Poly r₂ vars).reduce
  ]

/-- Executable `decide` witness verifying `or3WitnessCircuit` computes `OR_3` exactly across all
`8` inputs in `{0, 1}^3` (with `maxAndFanIn ≤ 2`). -/
theorem or3_depth3_maj_witness_decide :
    (or3WitnessCircuit.maxAndFanIn ≤ 2) ∧
    (∀ k : Fin 8, or3WitnessCircuit.eval (maskToVec 3 k.val) = exactOr (maskToVec 3 k.val)) := by
  decide

/-- Concrete depth-2 `AC0Circuit 4 2` computing `(x₀ ∨ x₁) ∧ (x₂ ∨ x₃)`. -/
def and2Or2AC0 : AC0Circuit 4 2 where
  outWidth := 1
  layers :=
    AC0Layers.cons
      (fun j : Fin 2 =>
        if j.val = 0 then AC0Gate.orGate [0, 1] else AC0Gate.orGate [2, 3])
      (AC0Layers.cons
        (fun _ : Fin 1 => AC0Gate.andGate [0, 1])
        (AC0Layers.nil 1))
  outWire := 0

/-- Concrete `Depth3MAJCircuit 4` compiled via `compileMajOfGF2Polys` for `(x₀ ∨ x₁) ∧ (x₂ ∨ x₃)`. -/
def and2Or2WitnessCircuit : Depth3MAJCircuit 4 :=
  let vars : Fin 4 → GF2Poly 4 := fun i => GF2Poly.var i
  let rExact : Fin 2 → Fin 2 → Bool := fun j i => decide (j.val = i.val)
  let orL := probOrGF2Poly rExact (fun i : Fin 2 => vars ⟨i.val, by omega⟩)
  let orR := probOrGF2Poly rExact (fun i : Fin 2 => vars ⟨i.val + 2, by omega⟩)
  compileMajOfGF2Polys [(GF2Poly.mul orL orR).reduce]

/-- Executable `decide` witness verifying `and2Or2WitnessCircuit` agrees with `and2Or2AC0` across
all `16` inputs in `{0, 1}^4`. -/
theorem and2_or2_depth3_maj_witness_decide :
    (∀ k : Fin 16,
      and2Or2WitnessCircuit.eval (maskToVec 4 k.val) = and2Or2AC0.eval (maskToVec 4 k.val)) := by
  decide

end PNP.Allender89QuasipolyTC0AndSharpnessTheorem
