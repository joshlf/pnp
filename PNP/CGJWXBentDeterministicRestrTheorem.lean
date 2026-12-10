/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGJWXDepth4IPLowerBoundTheorem
import PNP.Smol93AC0pLinearAlgebraLBTheorem
import PNP.NearMaxCircuitAndLinearBounds
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Arbitrary-Depth `AC⁰ ∘ MOD₂` Lower Bounds for Bent Functions & `IP`, Circuit Bridges, and Barriers

This module formalizes Section 3 and Appendix A of Mahdi Cheraghchi, Elena Grigorescu, Brendan Juba,
Karl Wimmer, and Ning Xie (*AC⁰ ∘ MOD₂ Lower Bounds for the Boolean Inner Product*, *ICALP 2016*,
`https://doi.org/10.4230/LIPIcs.ICALP.2016.35`, *ECCC TR15-030 Rev #1*,
`https://eccc.weizmann.ac.il/report/2015/030/`, and *JCSS 2018*,
`https://doi.org/10.1016/j.jcss.2018.04.006`), together with `Type 0` physical circuit/`BinaryMachine`
bridges and the complexity-theoretic barrier syntheses:

1. **Integer Walsh–Hadamard Bent Functions & Appendix A (`Lemma A.1`):**
   - Defines `boolSign`, `linearParityBool`, `walshSum`, and the totalized integer Walsh–Hadamard
     predicate `IsBentFn f := ∀ α, (walshSum f α) ^ 2 = (2 ^ n : Int)`.
   - Proves `innerProdCube_isBent` (`IP_n` is bent on `Cube (2 * n)`) and
     `cgjwx_lemA1_bent_nonconstant_on_linear_subspace` (no bent function is constant on an `𝔽₂`
     affine subspace defined by `t < n / 2` linearly independent parity constraints), plus the `IP_n`
     corollary `cgjwx_lem32_ip_nonconstant_on_linear_subspace` (`Lemma 3.2`).
2. **Deterministic Linear Restrictions & Arbitrary-Depth Lower Bounds (`Lemma 3.3`, `Theorem 3.1 / 3.4`):**
   - Implements the complete level-by-level `FixIndegree` / `FixOutdegree` deterministic restriction
     procedure directly over `AC0Mod2Circuit` and semantic constancy `nodeConstVal` on `V(P)`
     (`cgjwx_lem33_deterministic_linear_restriction`: `t ^ (4 ^ k) < 7 ^ (4 ^ k) * S' ^ (4 ^ k - 1)`
     for `k ≥ 1` and `S' = max C.size n`, plus `t ≤ 1` for `k = 0`).
   - Derives `cgjwx_thm31_34_arbitrary_depth_bent_lb` (`n ^ (4 ^ k + 1) ≤ (15 * C.size) ^ (4 ^ k)` for
     `n ≥ 15 ^ (4 ^ k)` and `k ≥ 1`) and `cgjwx_thm31_ip_lb`.
3. **Physical Circuit & `BinaryMachine` Bridges (`AC0pDagCircuit`, `B2Circuit`, `BMDecidableInP`):**
   - `innerProdAC02Dag` (`AC0pDagCircuit (2 * n) 2` of size `n + 1 ≤ 3 * n + 1` and depth `≤ 2`),
     `AC0Mod2Circuit.toAC0pDagCircuit`, `innerProdB2Circuit` (`HasB2Size` of size `2 * n`),
     `AC0Mod2Circuit.toB2Circuit`, and clocked `BinaryMachine` witnesses (`BMPolyTimeBoolFn2` and
     `BMDecidableInP` for paired Boolean inner product).
4. **Complexity Barrier Syntheses:**
   - Peano-free syntheses (`cgjwx_three_barriers_synthesis` and
     `cgjwx_natural_proofs_and_witnessing_synthesis`), and the strictly isolated
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone
     (`cgjwx_peano_consistent_grand_barrier_capstone`).
-/

namespace PNP.CGJWXBentDeterministicRestrTheorem

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.CGJWXAC0Mod2MomentMatchingCore
open PNP.CGJWXDepth4IPLowerBoundTheorem

/-! ## Section 1: Integer Walsh–Hadamard Bent Functions & Appendix A (`Lemma A.1`) -/

/-- `{±1}` Boolean sign map in `Int` (`false ↦ 1`, `true ↦ -1`). -/
def boolSign (b : Bool) : Int :=
  if b then -1 else 1

/-- Linear Boolean inner-product predicate `⟨α, x⟩ = 1` over `𝔽₂`. -/
def linearParityBool {n : Nat} (α x : Cube n) : Bool :=
  decide ((∑ i : Fin n, bitToZ2 (α i) * cubeToZ2 x i) = 1)

/-- Integer Walsh–Hadamard transform sum `∑ x, (-1)^{f(x) ⊕ ⟨α, x⟩}` in `Int`. -/
def walshSum {n : Nat} (f : Cube n → Bool) (α : Cube n) : Int :=
  ∑ x : Cube n, boolSign (f x) * boolSign (linearParityBool α x)

/-- Totalized integer Walsh–Hadamard bent-function predicate:
`(∑ x, (-1)^{f(x) ⊕ ⟨α, x⟩})² = 2^n` for every `α : Cube n` (well-defined for all `n : Nat`). -/
def IsBentFn {n : Nat} (f : Cube n → Bool) : Prop :=
  ∀ α : Cube n, (walshSum f α) ^ 2 = (2 ^ n : Int)

private theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = (1 : Int) := by
  cases b <;> decide

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx := ZMod.val_lt x
  rcases h : x.val with _ | _ | k
  · exact Or.inl (ZMod.val_injective 2 (by rw [h]; decide))
  · exact Or.inr (ZMod.val_injective 2 (by rw [h]; decide))
  · omega

private theorem boolSign_cast_linearParity {n : Nat} (α x : Cube n) :
    (boolSign (linearParityBool α x) : ℚ) = chi (cubeToZ2 α) x := by
  have hsum : (∑ i : Fin n, bitToZ2 (α i) * cubeToZ2 x i) =
      ∑ i : Fin n, cubeToZ2 α i * cubeToZ2 x i := rfl
  dsimp only [boolSign, linearParityBool, chi]
  rw [hsum]
  rcases zmod2_eq_zero_or_one (∑ i : Fin n, cubeToZ2 α i * cubeToZ2 x i) with h | h
  · simp [h]
  · simp [h, show (1 : ZMod 2) ≠ 0 from by decide]

private theorem boolSign_linearParity_join {n : Nat} (αL αR x y : Cube n) :
    (boolSign (linearParityBool (joinCube αL αR) (joinCube x y)) : ℚ) =
      chi (cubeToZ2 αL) x * chi (cubeToZ2 αR) y := by
  have hsplit : (∑ k : Fin (2 * n), bitToZ2 (joinCube αL αR k) * cubeToZ2 (joinCube x y) k) =
      (∑ i : Fin n, bitToZ2 (αL i) * cubeToZ2 x i) +
      (∑ j : Fin n, bitToZ2 (αR j) * cubeToZ2 y j) := by
    have h2n : n + n = 2 * n := (two_mul n).symm
    rw [← Equiv.sum_comp (finCongr h2n), Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [joinCube, cubeToZ2, i.isLt]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [joinCube, cubeToZ2]
  have hsum : linearParityBool (joinCube αL αR) (joinCube x y) =
      Bool.xor (linearParityBool αL x) (linearParityBool αR y) := by
    dsimp only [linearParityBool]
    rw [hsplit]
    rcases zmod2_eq_zero_or_one (∑ i : Fin n, bitToZ2 (αL i) * cubeToZ2 x i) with hL | hL <;>
      rcases zmod2_eq_zero_or_one (∑ j : Fin n, bitToZ2 (αR j) * cubeToZ2 y j) with hR | hR <;>
      simp [hL, hR, show (1 : ZMod 2) + 1 = 0 from by decide]
  rw [hsum, ← boolSign_cast_linearParity αL x, ← boolSign_cast_linearParity αR y]
  cases linearParityBool αL x <;> cases linearParityBool αR y <;> norm_num [boolSign]

/-- `innerProdCube n : Cube (2 * n) → Bool` is a bent function for every `n : Nat`. -/
theorem innerProdCube_isBent (n : Nat) : IsBentFn (innerProdCube n) := by
  intro α
  let αL := splitLeft α
  let αR := splitRight α
  have hα : joinCube αL αR = α := (joinCubeEquiv n).right_inv α
  have hcast : ((walshSum (innerProdCube n) α : Int) : ℚ) =
      (2 ^ n : ℚ) * chi (cubeToZ2 αR) αL := by
    dsimp only [walshSum]
    have hcomp_sum : (∑ x : Cube (2 * n),
        ((boolSign (innerProdCube n x) *
          boolSign (linearParityBool (joinCube αL αR) x) : Int) : ℚ)) =
        ∑ p : Cube n × Cube n,
          ((boolSign (innerProdCube n (joinCube p.1 p.2)) *
            boolSign (linearParityBool (joinCube αL αR) (joinCube p.1 p.2)) : Int) : ℚ) :=
      (Equiv.sum_comp (joinCubeEquiv n) _).symm
    rw [Int.cast_sum, ← hα, hcomp_sum, Fintype.sum_prod_type]
    have hterm : ∀ x y : Cube n,
        ((boolSign (innerProdCube n (joinCube x y)) *
          boolSign (linearParityBool (joinCube αL αR) (joinCube x y)) : Int) : ℚ) =
          chi (cubeToZ2 y) x * (chi (cubeToZ2 αL) x * chi (cubeToZ2 αR) y) := by
      intro x y
      rw [Int.cast_mul, boolSign_linearParity_join]
      congr 1
      have hip : innerProdCube n (joinCube x y) = innerProdBool n x y := by
        simp [innerProdCube]
      rw [hip, chi_cubeToZ2_eq_ip]
      cases innerProdBool n x y <;> norm_num [boolSign]
    calc ∑ x : Cube n, ∑ y : Cube n,
          ((boolSign (innerProdCube n (joinCube x y)) *
            boolSign (linearParityBool (joinCube αL αR) (joinCube x y)) : Int) : ℚ)
        = ∑ x : Cube n, ∑ y : Cube n,
            chi (cubeToZ2 y) x * (chi (cubeToZ2 αL) x * chi (cubeToZ2 αR) y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
      _ = ∑ y : Cube n, chi (cubeToZ2 αR) y *
            (∑ x : Cube n, chi (cubeToZ2 y) x * chi (cubeToZ2 αL) x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ y : Cube n, chi (cubeToZ2 αR) y *
            (if cubeToZ2 y = cubeToZ2 αL then (2 ^ n : ℚ) else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [sum_chi_mul_eq_ite]
      _ = (2 ^ n : ℚ) * chi (cubeToZ2 αR) αL := by
          rw [Finset.sum_eq_single αL]
          · simp [mul_comm]
          · intro y _ hy
            have hne : cubeToZ2 y ≠ cubeToZ2 αL := fun h => hy ((cubeZ2Equiv n).injective h)
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ αL))
  have hsq : ((walshSum (innerProdCube n) α ^ 2 : Int) : ℚ) = ((2 ^ (2 * n) : Int) : ℚ) := by
    push_cast
    rw [hcast, mul_pow]
    have hchi2 : chi (cubeToZ2 αR) αL ^ 2 = 1 := by
      dsimp only [chi]
      split_ifs <;> norm_num
    rw [hchi2, mul_one, ← pow_mul, Nat.mul_comm n 2]
  exact_mod_cast hsq

private theorem int_sum_mul_sq_le_sq_mul_sq {ι : Type*} [Fintype ι] (a b : ι → Int) :
    (∑ s : ι, a s * b s) ^ 2 ≤ (∑ s : ι, a s ^ 2) * (∑ s : ι, b s ^ 2) := by
  have hnonneg : (0 : Int) ≤ ∑ s : ι, ∑ t : ι, (a s * b t - a t * b s) ^ 2 :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => sq_nonneg _
  have hstep : ∑ s : ι, ∑ t : ι, (a s * b t - a t * b s) ^ 2 =
      ∑ s : ι, ∑ t : ι, (a s ^ 2 * b t ^ 2 + a t ^ 2 * b s ^ 2 - 2 * ((a s * b s) * (a t * b t))) := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  have hadd : (∑ s : ι, ∑ t : ι, (a s ^ 2 * b t ^ 2 + a t ^ 2 * b s ^ 2 - 2 * ((a s * b s) * (a t * b t)))) =
      (∑ s : ι, ∑ t : ι, a s ^ 2 * b t ^ 2) + (∑ s : ι, ∑ t : ι, a t ^ 2 * b s ^ 2) -
        2 * (∑ s : ι, ∑ t : ι, (a s * b s) * (a t * b t)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ s : ι, ∑ t : ι, a s ^ 2 * b t ^ 2) = (∑ s : ι, a s ^ 2) * (∑ t : ι, b t ^ 2) :=
    (Fintype.sum_mul_sum _ _).symm
  have h2 : (∑ s : ι, ∑ t : ι, a t ^ 2 * b s ^ 2) = (∑ s : ι, a s ^ 2) * (∑ t : ι, b t ^ 2) := by
    rw [Finset.sum_comm]
    exact (Fintype.sum_mul_sum _ _).symm
  have h3 : (∑ s : ι, ∑ t : ι, (a s * b s) * (a t * b t)) = (∑ s : ι, a s * b s) ^ 2 := by
    rw [← Fintype.sum_mul_sum, sq]
  rw [hstep, hadd, h1, h2, h3] at hnonneg
  linarith

private theorem boolSign_linearParity_add {n : Nat} (α β : Fin n → ZMod 2) (x : Cube n) :
    boolSign (linearParityBool (z2ToCube (α + β)) x) =
      boolSign (linearParityBool (z2ToCube α) x) * boolSign (linearParityBool (z2ToCube β) x) := by
  have hq : ((boolSign (linearParityBool (z2ToCube (α + β)) x) : Int) : ℚ) =
      ((boolSign (linearParityBool (z2ToCube α) x) *
        boolSign (linearParityBool (z2ToCube β) x) : Int) : ℚ) := by
    push_cast
    rw [boolSign_cast_linearParity, boolSign_cast_linearParity, boolSign_cast_linearParity,
      cubeToZ2_z2ToCube, cubeToZ2_z2ToCube, cubeToZ2_z2ToCube, chi_mul]
  exact_mod_cast hq

private theorem boolSign_linearParity_sum {n t : Nat} (v : Cube t)
    (c : Fin t → (Fin n → ZMod 2)) (x : Cube n) :
    boolSign (linearParityBool (z2ToCube (∑ j : Fin t, if v j then c j else 0)) x) =
      ∏ j : Fin t, if v j then boolSign (linearParityBool (z2ToCube (c j)) x) else 1 := by
  have hl0 : boolSign (linearParityBool (z2ToCube (0 : Fin n → ZMod 2)) x) = 1 := by
    have hsum : (∑ i : Fin n, bitToZ2 (z2ToCube (0 : Fin n → ZMod 2) i) * cubeToZ2 x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : bitToZ2 (z2ToCube (0 : Fin n → ZMod 2) i) = 0 :=
        congrFun (cubeToZ2_z2ToCube (0 : Fin n → ZMod 2)) i
      rw [hi, zero_mul]
    dsimp only [linearParityBool, boolSign]
    rw [hsum]
    decide
  induction t with
  | zero =>
      rw [Fin.prod_univ_zero]
      exact hl0
  | succ m ih =>
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ, boolSign_linearParity_add,
        ih (fun j => v j.succ) (fun j => c j.succ)]
      congr 1
      cases hv0 : v 0
      · simp [hl0]
      · simp

private theorem boolSign_affineParity_eq {n : Nat} (p : AffineParity n) (x : Cube n) :
    boolSign (p.eval x) =
      boolSign p.constBit * boolSign (linearParityBool (z2ToCube p.coeffs) x) := by
  have hsum : (∑ i : Fin n, bitToZ2 (z2ToCube p.coeffs i) * cubeToZ2 x i) =
      ∑ i : Fin n, p.coeffs i * cubeToZ2 x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : bitToZ2 (z2ToCube p.coeffs i) = p.coeffs i :=
      congrFun (cubeToZ2_z2ToCube p.coeffs) i
    rw [hi]
  dsimp only [AffineParity.eval, AffineParity.evalZ2, AffineParity.evalVec, linearParityBool,
    boolSign]
  rw [hsum]
  have hcb : p.constBit = false ∨ p.constBit = true := by cases p.constBit <;> simp
  rcases zmod2_eq_zero_or_one (∑ i : Fin n, p.coeffs i * cubeToZ2 x i) with hs | hs <;>
    rcases hcb with hc | hc <;> · simp only [hs, hc]; decide

/-- **CGJWX Appendix A (`Lemma A.1`):**
No bent function `f : Cube n → Bool` can be constant on a linear/affine subspace defined by
`t` linearly independent `𝔽₂` parity constraints whenever `2 * t < n`. -/
theorem cgjwx_lemA1_bent_nonconstant_on_linear_subspace {n : Nat}
    {f : Cube n → Bool} (hf : IsBentFn f) (ps : List (AffineParity n))
    (hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs))
    (h2t : 2 * ps.length < n) :
    ∃ x₀ x₁ : Cube n, (∀ p ∈ ps, p.eval x₀ = true) ∧ (∀ p ∈ ps, p.eval x₁ = true) ∧
      f x₀ ≠ f x₁ := by
  have hsat := affineSatSet_card_of_linearIndependent ps hli
  let t := ps.length
  let V := Finset.univ.filter (fun x : Cube n => ∀ p ∈ ps, p.eval x = true)
  have hV_card : V.card = 2 ^ (n - t) := hsat.2
  have hV_pos : 0 < V.card := by rw [hV_card]; exact Nat.pow_pos (by decide)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hV_pos
  have hx₀_sat : ∀ p ∈ ps, p.eval x₀ = true := (Finset.mem_filter.mp hx₀).2
  by_contra hconst
  have hall_eq : ∀ x ∈ V, f x = f x₀ := by
    intro x hx
    by_contra hne
    exact hconst ⟨x₀, x, hx₀_sat, (Finset.mem_filter.mp hx).2, fun h => hne h.symm⟩
  let indV (x : Cube n) : Int := ∏ j : Fin t, (1 - boolSign (ps[j.val].eval x))
  have hind_on : ∀ x ∈ V, indV x = (2 ^ t : Int) := by
    intro x hx
    have hsat_x := (Finset.mem_filter.mp hx).2
    dsimp only [indV]
    have hterm : ∀ j : Fin t, 1 - boolSign (ps[j.val].eval x) = 2 := by
      intro j
      have hj : ps[j.val].eval x = true := hsat_x ps[j.val] (List.getElem_mem j.isLt)
      rw [hj]
      rfl
    simp [hterm]
  have hind_off : ∀ x ∉ V, indV x = 0 := by
    intro x hx
    have hnot : ¬ (∀ p ∈ ps, p.eval x = true) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    push Not at hnot
    rcases hnot with ⟨p, hp, hpf⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hpf' : ps[j].eval x = false := Bool.eq_false_iff.mpr hpf
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : Fin t)) ?_
    rw [hpf']
    rfl
  have hlhs_val : (∑ x : Cube n, boolSign (f x) * indV x) ^ 2 = (2 ^ (2 * n) : Int) := by
    have hsplit : ∑ x : Cube n, boolSign (f x) * indV x =
        ∑ x ∈ V, boolSign (f x₀) * (2 ^ t : Int) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ V)]
      have hV_filt : Finset.univ.filter (fun x => x ∈ V) = V := by ext x; simp
      have hzero : ∑ x ∈ Finset.univ.filter (fun x => x ∉ V), boolSign (f x) * indV x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hind_off x (Finset.mem_filter.mp hx).2, mul_zero]
      rw [hV_filt, hzero, add_zero]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hall_eq x hx, hind_on x hx]
    rw [hsplit, Finset.sum_const, hV_card, nsmul_eq_mul, mul_pow, mul_pow, boolSign_sq, one_mul]
    have hnt : n - t + t = n := Nat.sub_add_cancel hsat.1
    calc ((2 ^ (n - t) : Nat) : Int) ^ 2 * ((2 ^ t : Int)) ^ 2
        = ((2 ^ (n - t) * 2 ^ t : Nat) : Int) ^ 2 := by push_cast; ring
      _ = ((2 ^ (n - t + t) : Nat) : Int) ^ 2 := by rw [pow_add]
      _ = ((2 ^ n : Nat) : Int) ^ 2 := by rw [hnt]
      _ = (2 ^ (2 * n) : Int) := by push_cast; rw [← pow_mul, Nat.mul_comm n 2]
  let cSign (v : Cube t) : Int := ∏ j : Fin t, if v j then -boolSign ps[j.val].constBit else 1
  let cVec (v : Cube t) : Cube n := z2ToCube (∑ j : Fin t, if v j then ps[j.val].coeffs else 0)
  have hind_expand : ∀ x : Cube n,
      indV x = ∑ v : Cube t, cSign v * boolSign (linearParityBool (cVec v) x) := by
    intro x
    dsimp only [indV]
    have h1 : (∏ j : Fin t, (1 - boolSign (ps[j.val].eval x))) =
        ∏ j : Fin t, ∑ b : Bool,
          if b then (-boolSign ps[j.val].constBit *
            boolSign (linearParityBool (z2ToCube ps[j.val].coeffs) x)) else 1 := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool, boolSign_affineParity_eq]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsplit : (∏ j : Fin t, if v j then
          (-boolSign ps[j.val].constBit * boolSign (linearParityBool (z2ToCube ps[j.val].coeffs) x))
          else 1) =
        cSign v * (∏ j : Fin t, if v j then boolSign (linearParityBool (z2ToCube ps[j.val].coeffs) x) else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases v j <;> simp
    rw [hsplit, boolSign_linearParity_sum]
  have hsum_expand : ∑ x : Cube n, boolSign (f x) * indV x =
      ∑ v : Cube t, cSign v * walshSum f (cVec v) := by
    calc ∑ x : Cube n, boolSign (f x) * indV x
        = ∑ x : Cube n, ∑ v : Cube t,
            boolSign (f x) * (cSign v * boolSign (linearParityBool (cVec v) x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hind_expand x, Finset.mul_sum]
      _ = ∑ v : Cube t, ∑ x : Cube n,
            cSign v * (boolSign (f x) * boolSign (linearParityBool (cVec v) x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ v : Cube t, cSign v * walshSum f (cVec v) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.mul_sum]
          rfl
  have hcs := int_sum_mul_sq_le_sq_mul_sq cSign (fun v => walshSum f (cVec v))
  have hcSign_sq : ∀ v : Cube t, cSign v ^ 2 = 1 := by
    intro v
    dsimp only [cSign]
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun j _ => ?_
    cases v j <;> cases ps[j.val].constBit <;> decide
  have hcard_cube : (Finset.univ : Finset (Cube t)).card = 2 ^ t := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsum_c : ∑ v : Cube t, cSign v ^ 2 = (2 ^ t : Int) := by
    calc ∑ v : Cube t, cSign v ^ 2
        = ∑ _v : Cube t, (1 : Int) := Finset.sum_congr rfl fun v _ => hcSign_sq v
      _ = (2 ^ t : Int) := by rw [Finset.sum_const, hcard_cube, nsmul_eq_mul, mul_one]; norm_cast
  have hsum_w : ∑ v : Cube t, walshSum f (cVec v) ^ 2 = (2 ^ t : Int) * (2 ^ n : Int) := by
    calc ∑ v : Cube t, walshSum f (cVec v) ^ 2
        = ∑ _v : Cube t, (2 ^ n : Int) := Finset.sum_congr rfl fun v _ => hf (cVec v)
      _ = (2 ^ t : Int) * (2 ^ n : Int) := by
          rw [Finset.sum_const, hcard_cube, nsmul_eq_mul]
          push_cast
          rfl
  have hrhs_le : (2 ^ (2 * n) : Int) ≤ (2 ^ (2 * t + n) : Int) := by
    rw [← hlhs_val, hsum_expand]
    refine le_trans hcs ?_
    rw [hsum_c, hsum_w]
    have hpow : (2 ^ t : Int) * ((2 ^ t : Int) * (2 ^ n : Int)) = (2 ^ (2 * t + n) : Int) := by
      have ht2 : 2 * t + n = t + (t + n) := by omega
      rw [ht2, pow_add, pow_add]
    rw [hpow]
  have hnat_le : 2 ^ (2 * n) ≤ 2 ^ (2 * t + n) := by exact_mod_cast hrhs_le
  have hlt_pow : 2 ^ (2 * t + n) < 2 ^ (2 * n) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  omega

/-- **CGJWX `Lemma 3.2` (`IP_n` Non-Constancy Under `< n` Linear Restrictions on `2n` Bits):**
Imposing fewer than `n` linearly independent `𝔽₂` affine parity constraints on `Cube (2 * n)`
never forces `innerProdCube n` to be constant. -/
theorem cgjwx_lem32_ip_nonconstant_on_linear_subspace {n : Nat} (ps : List (AffineParity (2 * n)))
    (hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs))
    (ht : ps.length < n) :
    ∃ x₀ x₁ : Cube (2 * n), (∀ p ∈ ps, p.eval x₀ = true) ∧ (∀ p ∈ ps, p.eval x₁ = true) ∧
      innerProdCube n x₀ ≠ innerProdCube n x₁ :=
  cgjwx_lemA1_bent_nonconstant_on_linear_subspace (innerProdCube_isBent n) ps hli (by omega)

/-! ## Section 2: Deterministic Linear Restrictions & Arbitrary-Depth Lower Bounds (`Lemma 3.3`, `Theorem 3.1 / 3.4`) -/

private theorem linearIndependent_cons_parity {m : Nat}
    {p : AffineParity m} {kept out : List (AffineParity m)} (hout : out = p :: kept)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin kept.length => kept[i].coeffs))
    (hnot : p.coeffs ∉ Submodule.span (ZMod 2)
      (Set.range (fun i : Fin kept.length => kept[i].coeffs))) :
    LinearIndependent (ZMod 2) (fun i : Fin out.length => out[i].coeffs) := by
  subst hout
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg0 : g 0 = 0 := by
    by_contra hne
    have h1 : g 0 = 1 := by
      rcases zmod2_eq_zero_or_one (g 0) with h | h
      · exact False.elim (hne h)
      · exact h
    have hsum : p.coeffs + ∑ i : Fin kept.length, g i.succ • kept[i.val].coeffs = 0 := by
      have h := hg
      dsimp only [List.length_cons] at h
      rw [Fin.sum_univ_succ] at h
      simpa [h1] using h
    have hv_eq : p.coeffs = ∑ i : Fin kept.length, (-g i.succ) • kept[i.val].coeffs := by
      have hneg := eq_neg_of_add_eq_zero_left hsum
      rw [hneg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => (neg_smul _ _).symm
    apply hnot
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩
  have hrest : ∑ i : Fin kept.length, g i.succ • kept[i.val].coeffs = 0 := by
    have h := hg
    dsimp only [List.length_cons] at h
    rw [Fin.sum_univ_succ, hg0, zero_smul, zero_add] at h
    simpa using h
  have hli' := Fintype.linearIndependent_iff.mp hli (fun i => g i.succ) hrest
  intro i
  cases i using Fin.cases with
  | zero => exact hg0
  | succ j => exact hli' j

private theorem eval_const_on_sat_of_coeffs_mem_span {m : Nat}
    {p : AffineParity m} {kept : List (AffineParity m)}
    (hmem : p.coeffs ∈ Submodule.span (ZMod 2)
      (Set.range (fun i : Fin kept.length => kept[i].coeffs)))
    {x₁ x₂ : Fin m → Bool}
    (hx₁ : ∀ q ∈ kept, q.eval x₁ = true)
    (hx₂ : ∀ q ∈ kept, q.eval x₂ = true) :
    p.eval x₁ = p.eval x₂ := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  have hev (x : Fin m → Bool) (hx : ∀ q ∈ kept, q.eval x = true) :
      p.evalZ2 x = bitToZ2 p.constBit +
        ∑ j : Fin kept.length, c j * (1 + bitToZ2 kept[j.val].constBit) := by
    dsimp [AffineParity.evalZ2, AffineParity.evalVec]
    rw [← hc]
    congr 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul_assoc : (∑ i : Fin m, c j * kept[j.val].coeffs i * cubeToZ2 x i) =
        c j * ∑ i : Fin m, kept[j.val].coeffs i * cubeToZ2 x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    change (∑ i : Fin m, c j * kept[j.val].coeffs i * cubeToZ2 x i) =
      c j * (1 + bitToZ2 kept[j.val].constBit)
    rw [hmul_assoc]
    have hj_eval := (AffineParity.eval_eq_true_iff kept[j.val] x).mp
      (hx kept[j.val] (List.getElem_mem j.isLt))
    dsimp [AffineParity.evalZ2, AffineParity.evalVec] at hj_eval
    have hchar : (2 : ZMod 2) = 0 := by decide
    have h2 : bitToZ2 kept[j.val].constBit + bitToZ2 kept[j.val].constBit = 0 := by
      rw [← two_mul, hchar, zero_mul]
    have hs : (∑ i : Fin m, kept[j.val].coeffs i * cubeToZ2 x i) =
        1 + bitToZ2 kept[j.val].constBit := by
      calc (∑ i : Fin m, kept[j.val].coeffs i * cubeToZ2 x i)
          = (bitToZ2 kept[j.val].constBit + bitToZ2 kept[j.val].constBit) +
              ∑ i : Fin m, kept[j.val].coeffs i * cubeToZ2 x i := by rw [h2, zero_add]
        _ = bitToZ2 kept[j.val].constBit +
              (bitToZ2 kept[j.val].constBit +
                ∑ i : Fin m, kept[j.val].coeffs i * cubeToZ2 x i) := by ring
        _ = bitToZ2 kept[j.val].constBit + 1 := by rw [hj_eval]
        _ = 1 + bitToZ2 kept[j.val].constBit := add_comm _ _
    rw [hs]
  simp only [AffineParity.eval, hev x₁ hx₁, hev x₂ hx₂]

/-- Node index type for an `AC0Mod2Circuit n` (`inputs`, `parities`, and `AND`/`OR` gates). -/
abbrev AC0Mod2Node {n : Nat} (C : AC0Mod2Circuit n) : Type :=
  Fin (n + C.parities.length + C.numGates)

/-- Lift an input wire of gate `i` into `AC0Mod2Node C`. -/
def liftGateInput {n : Nat} (C : AC0Mod2Circuit n) (i : Fin C.numGates)
    (v : Fin (n + C.parities.length + i.val)) : AC0Mod2Node C :=
  ⟨v.val, by omega⟩

/-- Node index corresponding to internal gate `i : Fin C.numGates`. -/
def gateNode {n : Nat} (C : AC0Mod2Circuit n) (i : Fin C.numGates) : AC0Mod2Node C :=
  ⟨n + C.parities.length + i.val, by omega⟩

private theorem evalNode_gateNode {n : Nat} (C : AC0Mod2Circuit n)
    (x : Cube n) (g : Fin C.numGates) :
    C.evalNode x (gateNode C g) =
      if C.gateKind g then
        decide (∀ v ∈ C.gateInputs g, C.evalNode x (liftGateInput C g v) = true)
      else
        decide (∃ v ∈ C.gateInputs g, C.evalNode x (liftGateInput C g v) = true) := by
  have h1 : ¬ (gateNode C g).val < n := by dsimp [gateNode]; omega
  have h2 : ¬ (gateNode C g).val < n + C.parities.length := by dsimp [gateNode]; omega
  rw [AC0Mod2Circuit.evalNode]
  simp only [h1, h2, ↓reduceDIte]
  have hgg : (⟨(gateNode C g).val - (n + C.parities.length), by omega⟩ : Fin C.numGates) = g :=
    Fin.ext (by dsimp [gateNode]; omega)
  have hfun : ∀ (g0 : Fin C.numGates), g0 = g →
      (if C.gateKind g0 then
        decide (∀ v ∈ C.gateInputs g0, C.evalNode x ⟨v.val, by omega⟩ = true)
      else
        decide (∃ v ∈ C.gateInputs g0, C.evalNode x ⟨v.val, by omega⟩ = true)) =
      (if C.gateKind g then
        decide (∀ v ∈ C.gateInputs g, C.evalNode x (liftGateInput C g v) = true)
      else
        decide (∃ v ∈ C.gateInputs g, C.evalNode x (liftGateInput C g v) = true)) := by
    intro g0 hg0; subst hg0; rfl
  exact hfun ⟨(gateNode C g).val - (n + C.parities.length), by omega⟩ hgg

/-- Subspace satisfaction predicate for a list of affine parity constraints. -/
def satSubspace {n : Nat} (ps : List (AffineParity n)) (x : Cube n) : Prop :=
  ∀ p ∈ ps, p.eval x = true

private theorem satSubspace_nonempty {n : Nat} {ps : List (AffineParity n)}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs)) :
    ∃ x : Cube n, satSubspace ps x := by
  have hsat := affineSatSet_card_of_linearIndependent ps hli
  have hpos : 0 < (Finset.univ.filter (fun x : Cube n => ∀ p ∈ ps, p.eval x = true)).card := by
    rw [hsat.2]
    exact Nat.pow_pos (by decide)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- Semantic constant value of node `u` on `V(ps)` (`none` iff `u` takes both `false` and `true`). -/
noncomputable def nodeConstVal {n : Nat} (C : AC0Mod2Circuit n) (ps : List (AffineParity n))
    (u : AC0Mod2Node C) : Option Bool := by
  classical
  exact
    if ∀ x : Cube n, satSubspace ps x → C.evalNode x u = true then some true
    else if ∀ x : Cube n, satSubspace ps x → C.evalNode x u = false then some false
    else none

private theorem nodeConstVal_eq_some_iff {n : Nat} (C : AC0Mod2Circuit n)
    {ps : List (AffineParity n)}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs))
    (u : AC0Mod2Node C) (b : Bool) :
    nodeConstVal C ps u = some b ↔ ∀ x : Cube n, satSubspace ps x → C.evalNode x u = b := by
  obtain ⟨x0, hx0⟩ := satSubspace_nonempty hli
  classical
  dsimp only [nodeConstVal]
  cases b
  · split_ifs with ht hf
    · constructor
      · intro h; cases h
      · intro hfa
        have h1 := ht x0 hx0
        have h2 := hfa x0 hx0
        rw [h1] at h2
        cases h2
    · constructor
      · intro _; exact hf
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro hfa; exact False.elim (hf hfa)
  · split_ifs with ht hf
    · constructor
      · intro _; exact ht
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro htr
        have h1 := hf x0 hx0
        have h2 := htr x0 hx0
        rw [h1] at h2
        cases h2
    · constructor
      · intro h; cases h
      · intro htr; exact False.elim (ht htr)

private theorem nodeConstVal_eq_none_iff {n : Nat} (C : AC0Mod2Circuit n)
    {ps : List (AffineParity n)}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs))
    (u : AC0Mod2Node C) :
    nodeConstVal C ps u = none ↔
      (∃ x₀ : Cube n, satSubspace ps x₀ ∧ C.evalNode x₀ u = false) ∧
      (∃ x₁ : Cube n, satSubspace ps x₁ ∧ C.evalNode x₁ u = true) := by
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · by_contra hno
      push Not at hno
      have hall : ∀ x, satSubspace ps x → C.evalNode x u = true := fun x hx =>
        Bool.eq_true_of_not_eq_false (hno x hx)
      rw [(nodeConstVal_eq_some_iff C hli u true).mpr hall] at hn
      cases hn
    · by_contra hno
      push Not at hno
      have hall : ∀ x, satSubspace ps x → C.evalNode x u = false := fun x hx =>
        Bool.eq_false_iff.mpr (hno x hx)
      rw [(nodeConstVal_eq_some_iff C hli u false).mpr hall] at hn
      cases hn
  · rintro ⟨⟨x0, hx0, hf⟩, ⟨x1, hx1, ht⟩⟩
    cases h : nodeConstVal C ps u with
    | none => rfl
    | some b =>
        have hst := (nodeConstVal_eq_some_iff C hli u b).mp h
        cases b
        · have := hst x1 hx1; rw [ht] at this; cases this
        · have := hst x0 hx0; rw [hf] at this; cases this

private theorem nodeConstVal_mono {n : Nat} (C : AC0Mod2Circuit n)
    {ps ps' : List (AffineParity n)}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs))
    (hli' : LinearIndependent (ZMod 2) (fun i : Fin ps'.length => ps'[i].coeffs))
    (hsub : ∀ p ∈ ps, p ∈ ps') (u : AC0Mod2Node C) :
    (nodeConstVal C ps' u).isNone = true → (nodeConstVal C ps u).isNone = true := by
  intro hn'
  have hnone' : nodeConstVal C ps' u = none := Option.isNone_iff_eq_none.mp hn'
  rw [nodeConstVal_eq_none_iff C hli' u] at hnone'
  rcases hnone' with ⟨⟨x0, hx0, h0⟩, ⟨x1, hx1, h1⟩⟩
  have hx0' : satSubspace ps x0 := fun p hp => hx0 p (hsub p hp)
  have hx1' : satSubspace ps x1 := fun p hp => hx1 p (hsub p hp)
  have hn : nodeConstVal C ps u = none :=
    (nodeConstVal_eq_none_iff C hli u).mpr ⟨⟨x0, hx0', h0⟩, ⟨x1, hx1', h1⟩⟩
  simp [hn]

private theorem nodeConstVal_isSome_mono {n : Nat} (C : AC0Mod2Circuit n)
    {ps ps' : List (AffineParity n)}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs))
    (hli' : LinearIndependent (ZMod 2) (fun i : Fin ps'.length => ps'[i].coeffs))
    (hsub : ∀ p ∈ ps, p ∈ ps') {u : AC0Mod2Node C} {b : Bool}
    (hb : nodeConstVal C ps u = some b) :
    nodeConstVal C ps' u = some b :=
  (nodeConstVal_eq_some_iff C hli' u b).mpr fun x hx =>
    (nodeConstVal_eq_some_iff C hli u b).mp hb x fun p hp => hx p (hsub p hp)

private def nodeFeedsGate {n : Nat} (C : AC0Mod2Circuit n) (u : AC0Mod2Node C)
    (i : Fin C.numGates) : Bool :=
  if h : u.val < n + C.parities.length + i.val then decide (⟨u.val, h⟩ ∈ C.gateInputs i) else false

private theorem nodeFeedsGate_iff {n : Nat} (C : AC0Mod2Circuit n) (u : AC0Mod2Node C)
    (i : Fin C.numGates) :
    nodeFeedsGate C u i = true ↔
      ∃ h : u.val < n + C.parities.length + i.val, ⟨u.val, h⟩ ∈ C.gateInputs i := by
  dsimp only [nodeFeedsGate]
  split_ifs with h
  · simp [h]
  · simp [h]

private noncomputable def freeIndeg {n : Nat} (C : AC0Mod2Circuit n)
    (ps : List (AffineParity n)) (i : Fin C.numGates) : Nat :=
  ((C.gateInputs i).filter fun v => (nodeConstVal C ps (liftGateInput C i v)).isNone = true).card

private noncomputable def freeOutdeg {n : Nat} (C : AC0Mod2Circuit n)
    (ps : List (AffineParity n)) (u : AC0Mod2Node C) : Nat :=
  (Finset.univ.filter fun i : Fin C.numGates =>
    ((nodeConstVal C ps (gateNode C i)).isNone && nodeFeedsGate C u i) = true).card

private noncomputable def fixedGateCount {n : Nat} (C : AC0Mod2Circuit n)
    (ps : List (AffineParity n)) : Nat :=
  (Finset.univ.filter fun i : Fin C.numGates =>
    (nodeConstVal C ps (gateNode C i)).isSome = true).card

private theorem fixedGateCount_le {n : Nat} (C : AC0Mod2Circuit n)
    (ps : List (AffineParity n)) :
    fixedGateCount C ps ≤ C.numGates :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

private theorem fixedGateCount_mono {n : Nat} (C : AC0Mod2Circuit n)
    {ps ps' : List (AffineParity n)}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs))
    (hli' : LinearIndependent (ZMod 2) (fun i : Fin ps'.length => ps'[i].coeffs))
    (hsub : ∀ p ∈ ps, p ∈ ps') :
    fixedGateCount C ps ≤ fixedGateCount C ps' := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  rcases Option.isSome_iff_exists.mp hi.2 with ⟨b, hb⟩
  rw [nodeConstVal_isSome_mono C hli hli' hsub hb]
  rfl

private theorem freeIndeg_mono {n : Nat} (C : AC0Mod2Circuit n)
    {ps ps' : List (AffineParity n)}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs))
    (hli' : LinearIndependent (ZMod 2) (fun i : Fin ps'.length => ps'[i].coeffs))
    (hsub : ∀ p ∈ ps, p ∈ ps') (i : Fin C.numGates) :
    freeIndeg C ps' i ≤ freeIndeg C ps i := by
  refine Finset.card_le_card fun v hv => ?_
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, nodeConstVal_mono C hli hli' hsub _ hv.2⟩

private theorem freeOutdeg_mono {n : Nat} (C : AC0Mod2Circuit n)
    {ps ps' : List (AffineParity n)}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs))
    (hli' : LinearIndependent (ZMod 2) (fun i : Fin ps'.length => ps'[i].coeffs))
    (hsub : ∀ p ∈ ps, p ∈ ps') (u : AC0Mod2Node C) :
    freeOutdeg C ps' u ≤ freeOutdeg C ps u := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi ⊢
  simp only [Bool.and_eq_true] at hi ⊢
  exact ⟨hi.1, nodeConstVal_mono C hli hli' hsub _ hi.2.1, hi.2.2⟩

private noncomputable def levelFreeEdges {n : Nat} (C : AC0Mod2Circuit n)
    (ps : List (AffineParity n)) (lvl : Nat) : Nat :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin C.numGates =>
      (C.gateLevel i == lvl && (nodeConstVal C ps (gateNode C i)).isNone) = true),
    freeIndeg C ps i

private theorem levelFreeEdges_le_sum_outdeg {n : Nat} (C : AC0Mod2Circuit n)
    (ps : List (AffineParity n)) (lvl : Nat) :
    levelFreeEdges C ps lvl ≤
      ∑ u ∈ Finset.univ.filter (fun u : AC0Mod2Node C =>
          (decide (C.nodeLevel u < lvl) && (nodeConstVal C ps u).isNone) = true),
        freeOutdeg C ps u := by
  let L := Finset.univ.filter (fun i : Fin C.numGates =>
    (C.gateLevel i == lvl && (nodeConstVal C ps (gateNode C i)).isNone) = true)
  let R := Finset.univ.filter (fun u : AC0Mod2Node C =>
    (decide (C.nodeLevel u < lvl) && (nodeConstVal C ps u).isNone) = true)
  let pairSetL := L.sigma fun i =>
    (C.gateInputs i).filter fun v => (nodeConstVal C ps (liftGateInput C i v)).isNone = true
  let pairSetR := R.sigma fun u =>
    Finset.univ.filter fun i : Fin C.numGates =>
      ((nodeConstVal C ps (gateNode C i)).isNone && nodeFeedsGate C u i) = true
  have hL : levelFreeEdges C ps lvl = pairSetL.card := by
    dsimp only [levelFreeEdges, freeIndeg, pairSetL, L]
    rw [Finset.card_sigma]
  have hR : (∑ u ∈ R, freeOutdeg C ps u) = pairSetR.card := by
    dsimp only [freeOutdeg, pairSetR, R]
    rw [Finset.card_sigma]
  rw [hL, hR]
  refine Finset.card_le_card_of_injOn
    (fun p => ⟨liftGateInput C p.1 p.2, p.1⟩) ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hi, hv⟩
    rw [Finset.mem_filter] at hi hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    have hlt_lvl : C.nodeLevel (liftGateInput C p.1 p.2) < lvl := by
      have hg := C.gateInputs_level_lt p.1 p.2 hv.1
      dsimp only [AC0Mod2Circuit.nodeLevel, liftGateInput]
      omega
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_filter]
      simp only [Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq, true_and]
      exact ⟨hlt_lvl, hv.2⟩
    · rw [Finset.mem_filter]
      simp only [Finset.mem_univ, Bool.and_eq_true, true_and]
      exact ⟨hi.2.2, (nodeFeedsGate_iff C _ _).mpr ⟨p.2.isLt, hv.1⟩⟩
  · intro p1 hp1 p2 hp2 hEq
    have h1 : p1.1 = p2.1 := congrArg Sigma.snd hEq
    cases p1; cases p2
    dsimp only at h1 hEq
    subst h1
    have h2 : liftGateInput C _ _ = liftGateInput C _ _ := congrArg Sigma.fst hEq
    have hval : _ = _ := congrArg Fin.val h2
    congr 1
    exact Fin.ext hval

private def degExp : Nat → Nat
  | 0 => 0
  | 1 => 2
  | j + 2 => 4 * degExp (j + 1)

private def coneExp : Nat → Nat
  | 0 => 0
  | i + 1 => coneExp i + degExp (i + 1)

private def degSeq (M : Nat) (i : Nat) : Nat :=
  M ^ degExp i

private def coneBudget (M : Nat) (l : Nat) : Nat :=
  M ^ coneExp l

private theorem degExp_pos {i : Nat} (hi : 1 ≤ i) : 2 ≤ degExp i := by
  cases i with
  | zero => omega
  | succ j =>
      induction j with
      | zero => decide
      | succ m ih =>
          have ih' := ih (Nat.succ_pos m)
          change 2 ≤ 4 * degExp (m + 1)
          omega

private theorem degExp_one (M : Nat) : degSeq M 0 = 1 := rfl

private theorem coneBudget_succ (M l : Nat) :
    coneBudget M (l + 1) = coneBudget M l * degSeq M (l + 1) := by
  simp only [coneBudget, degSeq, coneExp, pow_add]

private theorem coneBudget_mono {M l₁ l₂ : Nat} (hM : 1 ≤ M) (hl : l₁ ≤ l₂) :
    coneBudget M l₁ ≤ coneBudget M l₂ := by
  refine Nat.pow_le_pow_right hM ?_
  induction hl with
  | refl => exact le_rfl
  | step _ ih =>
      simp only [coneExp]
      omega

private theorem two_coneExp_le_degExp {i : Nat} (hi : 1 ≤ i) :
    2 * coneExp (i - 1) + 2 * i ≤ degExp i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
      have hj2 : 2 ≤ degExp j := degExp_pos hj
      have hsucc : coneExp j = coneExp (j - 1) + degExp j := by
        cases j with | zero => omega | succ m => rfl
      have hds : degExp (j + 1) = 4 * degExp j := by
        cases j with | zero => omega | succ m => rfl
      rw [Nat.add_sub_cancel, hsucc, hds]
      omega

private theorem coneExp_le_four_pow_sub_two {k : Nat} (hk : 1 ≤ k) :
    coneExp (k - 1) + 2 ≤ 4 ^ k := by
  have hdeg : ∀ j : Nat, degExp (j + 1) ≤ 2 * 4 ^ j := by
    intro j
    induction j with
    | zero => decide
    | succ m ih =>
        have hds : degExp (m + 2) = 4 * degExp (m + 1) := rfl
        rw [hds, pow_succ]
        omega
  have hcone : ∀ j : Nat, coneExp j + 1 ≤ 4 ^ j := by
    intro j
    induction j with
    | zero => decide
    | succ m ih =>
        rw [coneExp, pow_succ]
        have := hdeg m
        omega
  have hk1 := hcone (k - 1)
  have hk4 : 4 ^ (k - 1) * 4 = 4 ^ k := by
    have : k - 1 + 1 = k := Nat.sub_add_cancel hk
    conv_rhs => rw [← this, pow_succ]
  have h1 : 1 ≤ 4 ^ (k - 1) := Nat.pow_pos (by decide)
  omega

private theorem four_pow_mul_cone_sq_le_degSeq {M i : Nat} (hM : 2 ≤ M) (hi : 1 ≤ i) :
    4 ^ (i - 1) * M ^ 2 * (coneBudget M (i - 1)) ^ 2 ≤ degSeq M i := by
  have h4M : 4 ≤ M ^ 2 := by nlinarith
  have h4pow : 4 ^ (i - 1) ≤ (M ^ 2) ^ (i - 1) := Nat.pow_le_pow_left h4M (i - 1)
  have hMpow : (M ^ 2) ^ (i - 1) * M ^ 2 = M ^ (2 * i) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hcomb : 4 ^ (i - 1) * M ^ 2 * (coneBudget M (i - 1)) ^ 2 ≤
      M ^ (2 * coneExp (i - 1) + 2 * i) := by
    calc 4 ^ (i - 1) * M ^ 2 * (coneBudget M (i - 1)) ^ 2
        ≤ (M ^ 2) ^ (i - 1) * M ^ 2 * (M ^ coneExp (i - 1)) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4pow)
      _ = M ^ (2 * i) * M ^ (2 * coneExp (i - 1)) := by
          rw [hMpow, ← pow_mul, Nat.mul_comm (coneExp (i - 1)) 2]
      _ = M ^ (2 * coneExp (i - 1) + 2 * i) := by
          rw [← pow_add, Nat.add_comm]
  exact le_trans hcomb (Nat.pow_le_pow_right (by omega) (two_coneExp_le_degExp hi))

private theorem fixNodeTo_exists {n : Nat} (C : AC0Mod2Circuit n) {M : Nat} (hM : 1 ≤ M) :
    ∀ (l : Nat) (ps : List (AffineParity n)),
      LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs) →
      (∀ g : Fin C.numGates, C.gateLevel g ≤ l →
        (nodeConstVal C ps (gateNode C g)).isNone = true →
        freeIndeg C ps g ≤ degSeq M (C.gateLevel g)) →
      ∀ (u : AC0Mod2Node C) (b : Bool) (xStar : Cube n),
        C.nodeLevel u ≤ l →
        satSubspace ps xStar →
        C.evalNode xStar u = b →
        ∃ ps' : List (AffineParity n),
          LinearIndependent (ZMod 2) (fun i : Fin ps'.length => ps'[i].coeffs) ∧
          (∀ p ∈ ps, p ∈ ps') ∧
          satSubspace ps' xStar ∧
          ps.length ≤ ps'.length ∧
          ps'.length ≤ ps.length + coneBudget M l ∧
          ∀ x : Cube n, satSubspace ps' x → C.evalNode x u = b := by
  intro l
  induction l with
  | zero =>
      intro ps hli _ u b xStar hu_lvl hxStar huv
      have hu_lt : u.val < n + C.parities.length := by
        by_contra hge
        have h1 : 1 ≤ C.gateLevel ⟨u.val - (n + C.parities.length), by omega⟩ :=
          (C.gateLevel_bounds _).1
        dsimp only [AC0Mod2Circuit.nodeLevel] at hu_lvl
        simp only [hge, ↓reduceDIte] at hu_lvl
        omega
      cases hval : nodeConstVal C ps u with
      | some b0 =>
          have hb0 := (nodeConstVal_eq_some_iff C hli u b0).mp hval
          have heqb : b0 = b := by rw [← huv, hb0 xStar hxStar]
          subst heqb
          exact ⟨ps, hli, fun _ h => h, hxStar, le_rfl, Nat.le_add_right _ _, hb0⟩
      | none =>
          have hpair : ∃ p : AffineParity n, p.eval xStar = true ∧
              ∀ x : Cube n, p.eval x = true → C.evalNode x u = b := by
            by_cases hun : u.val < n
            · let p0 : AffineParity n := AffineParity.var ⟨u.val, hun⟩
              let p : AffineParity n := if b then p0 else p0.negate
              refine ⟨p, ?_, ?_⟩
              · have hx_b : xStar ⟨u.val, hun⟩ = b := by
                  rw [← huv, AC0Mod2Circuit.evalNode]
                  simp only [hun, ↓reduceDIte]
                cases b
                · simp [p, p0, AffineParity.eval_var, AffineParity.eval_negate, hx_b]
                · simp [p, p0, AffineParity.eval_var, hx_b]
              · intro x hx
                rw [AC0Mod2Circuit.evalNode]
                simp only [hun, ↓reduceDIte]
                cases b <;> simp [p, p0, AffineParity.eval_var, AffineParity.eval_negate] at hx ⊢ <;>
                  exact hx
            · let p0 : AffineParity n := C.parities[u.val - n]'(by omega)
              let p : AffineParity n := if b then p0 else p0.negate
              refine ⟨p, ?_, ?_⟩
              · have hp_b : p0.eval xStar = b := by
                  rw [← huv, AC0Mod2Circuit.evalNode]
                  simp only [hun, hu_lt, ↓reduceDIte]
                  rfl
                cases b
                · simp [p, p0, AffineParity.eval_negate, hp_b]
                · simp [p, p0, hp_b]
              · intro x hx
                rw [AC0Mod2Circuit.evalNode]
                simp only [hun, hu_lt, ↓reduceDIte]
                cases b <;> simp [p, p0, AffineParity.eval_negate] at hx ⊢ <;> exact hx
          rcases hpair with ⟨p, hpStar, hpForces⟩
          have hp_not_span : p.coeffs ∉ Submodule.span (ZMod 2)
              (Set.range (fun i : Fin ps.length => ps[i].coeffs)) := by
            intro hmem
            have hn_all := (nodeConstVal_eq_none_iff C hli u).mp hval
            rcases hn_all with ⟨⟨x0, hx0, h0⟩, ⟨x1, hx1, h1⟩⟩
            have hconst_p := eval_const_on_sat_of_coeffs_mem_span hmem hxStar hx0
            have hconst_p' := eval_const_on_sat_of_coeffs_mem_span hmem hxStar hx1
            have hp0 : p.eval x0 = true := hconst_p.symm.trans hpStar
            have hp1 : p.eval x1 = true := hconst_p'.symm.trans hpStar
            have hb0 := hpForces x0 hp0
            have hb1 := hpForces x1 hp1
            rw [hb0] at h0
            rw [hb1] at h1
            cases b <;> simp at h0 h1
          refine ⟨p :: ps, linearIndependent_cons_parity rfl hli hp_not_span,
            fun q hq => List.mem_cons_of_mem p hq, ?_, Nat.le_succ _, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hpStar
            · exact hxStar q hq'
          · simp [coneBudget, coneExp]
          · intro x hx
            exact hpForces x (hx p List.mem_cons_self)
  | succ m ih =>
      intro ps hli hindeg u b xStar hu_lvl hxStar huv
      by_cases hle_m : C.nodeLevel u ≤ m
      · obtain ⟨ps', hli', hsub, hxStar', hlen_ge, hlen, hforces⟩ :=
          ih ps hli (fun g hg hn => hindeg g (Nat.le_trans hg (Nat.le_succ m)) hn)
            u b xStar hle_m hxStar huv
        have hc_le : coneBudget M m ≤ coneBudget M (m + 1) :=
          coneBudget_mono hM (Nat.le_succ m)
        exact ⟨ps', hli', hsub, hxStar', hlen_ge, le_trans hlen (by omega), hforces⟩
      · have hnot_lt : ¬ u.val < n + C.parities.length := by
          intro hlt
          apply hle_m
          dsimp only [AC0Mod2Circuit.nodeLevel]
          simp only [hlt, ↓reduceDIte]
          exact Nat.zero_le m
        let g : Fin C.numGates := ⟨u.val - (n + C.parities.length), by omega⟩
        have hu_eq : u = gateNode C g := Fin.ext (by dsimp [gateNode, g]; omega)
        have hg_lvl : C.gateLevel g = m + 1 := by
          dsimp only [AC0Mod2Circuit.nodeLevel] at hu_lvl hle_m
          simp only [hnot_lt, ↓reduceDIte] at hu_lvl hle_m
          change C.gateLevel g ≤ m + 1 at hu_lvl
          change ¬ C.gateLevel g ≤ m at hle_m
          omega
        cases hval : nodeConstVal C ps u with
        | some b0 =>
            have hb0 := (nodeConstVal_eq_some_iff C hli u b0).mp hval
            have heqb : b0 = b := by rw [← huv, hb0 xStar hxStar]
            subst heqb
            exact ⟨ps, hli, fun _ h => h, hxStar, le_rfl, Nat.le_add_right _ _, hb0⟩
        | none =>
            have hindeg_g : freeIndeg C ps g ≤ degSeq M (m + 1) := by
              rw [← hg_lvl]
              refine hindeg g (by rw [hg_lvl]) ?_
              rw [← hu_eq]
              simp [hval]
            have heval_gate : ∀ x : Cube n, C.evalNode x u =
                if C.gateKind g then
                  decide (∀ v ∈ C.gateInputs g, C.evalNode x (liftGateInput C g v) = true)
                else
                  decide (∃ v ∈ C.gateInputs g, C.evalNode x (liftGateInput C g v) = true) := by
              intro x
              rw [hu_eq, evalNode_gateNode]
            by_cases heasy : C.gateKind g = !b
            · have hex_child : ∃ v ∈ C.gateInputs g, C.evalNode xStar (liftGateInput C g v) = b := by
                have hgx := heval_gate xStar
                rw [huv, heasy] at hgx
                cases b <;> simp at hgx
                · exact hgx
                · exact hgx
              rcases hex_child with ⟨v, hv_mem, hv_eval⟩
              have hv_lvl : C.nodeLevel (liftGateInput C g v) ≤ m := by
                have hlt := C.gateInputs_level_lt g v hv_mem
                dsimp only [AC0Mod2Circuit.nodeLevel, liftGateInput]
                omega
              obtain ⟨ps', hli', hsub, hxStar', hlen_ge, hlen, hforces⟩ :=
                ih ps hli (fun g' hg' hn' => hindeg g' (Nat.le_trans hg' (Nat.le_succ m)) hn')
                  (liftGateInput C g v) b xStar hv_lvl hxStar hv_eval
              have hc_le : coneBudget M m ≤ coneBudget M (m + 1) :=
                coneBudget_mono hM (Nat.le_succ m)
              refine ⟨ps', hli', hsub, hxStar', hlen_ge, le_trans hlen (by omega), fun x hx => ?_⟩
              rw [heval_gate x, heasy]
              have hfx := hforces x hx
              cases b <;> simp
              · exact ⟨v, hv_mem, by rw [hfx]⟩
              · exact ⟨v, hv_mem, hfx⟩
            · have hhard : C.gateKind g = b := by
                cases hk : C.gateKind g <;> cases hb : b <;> simp [hk, hb] at heasy ⊢
              have hall_child : ∀ v ∈ C.gateInputs g, C.evalNode xStar (liftGateInput C g v) = b := by
                have hgx := heval_gate xStar
                rw [huv, hhard] at hgx
                cases hb : b <;> simp [hb] at hgx
                · exact hgx
                · exact hgx
              let W := (C.gateInputs g).filter fun v =>
                (nodeConstVal C ps (liftGateInput C g v)).isNone = true
              let vs := W.toList
              have hvs_len : vs.length ≤ degSeq M (m + 1) := by
                have hc : vs.length = W.card := Finset.length_toList W
                rw [hc]
                exact hindeg_g
              have hvs_mem : ∀ v ∈ vs, v ∈ C.gateInputs g := fun v hv =>
                (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1
              have hvs_seq : ∀ (lws : List (Fin (n + C.parities.length + g.val)))
                  (ps0 : List (AffineParity n)),
                  LinearIndependent (ZMod 2) (fun i : Fin ps0.length => ps0[i].coeffs) →
                  (∀ g' : Fin C.numGates, C.gateLevel g' ≤ m →
                    (nodeConstVal C ps0 (gateNode C g')).isNone = true →
                    freeIndeg C ps0 g' ≤ degSeq M (C.gateLevel g')) →
                  satSubspace ps0 xStar →
                  (∀ v ∈ lws, v ∈ C.gateInputs g) →
                  ∃ ps' : List (AffineParity n),
                    LinearIndependent (ZMod 2) (fun i : Fin ps'.length => ps'[i].coeffs) ∧
                    (∀ p ∈ ps0, p ∈ ps') ∧
                    satSubspace ps' xStar ∧
                    ps0.length ≤ ps'.length ∧
                    ps'.length ≤ ps0.length + lws.length * coneBudget M m ∧
                    (∀ v ∈ lws, ∀ x : Cube n, satSubspace ps' x →
                      C.evalNode x (liftGateInput C g v) = b) := by
                intro lws
                induction lws with
                | nil =>
                    intro ps0 hli0 _ hx0 _
                    exact ⟨ps0, hli0, fun _ h => h, hx0, le_rfl, by simp, fun _ hv => by cases hv⟩
                | cons v rest ihrest =>
                    intro ps0 hli0 hind0 hx0 hlws
                    have hv_in := hlws v List.mem_cons_self
                    have hv_lvl : C.nodeLevel (liftGateInput C g v) ≤ m := by
                      have hlt := C.gateInputs_level_lt g v hv_in
                      dsimp only [AC0Mod2Circuit.nodeLevel, liftGateInput]
                      omega
                    obtain ⟨ps1, hli1, hsub1, hx1, hge1, hlen1, hf1⟩ :=
                      ih ps0 hli0 hind0 (liftGateInput C g v) b xStar hv_lvl hx0 (hall_child v hv_in)
                    have hind1 : ∀ g' : Fin C.numGates, C.gateLevel g' ≤ m →
                        (nodeConstVal C ps1 (gateNode C g')).isNone = true →
                        freeIndeg C ps1 g' ≤ degSeq M (C.gateLevel g') := fun g' hg' hn' =>
                      le_trans (freeIndeg_mono C hli0 hli1 hsub1 g')
                        (hind0 g' hg' (nodeConstVal_mono C hli0 hli1 hsub1 _ hn'))
                    obtain ⟨ps2, hli2, hsub2, hx2, hge2, hlen2, hf2⟩ :=
                      ihrest ps1 hli1 hind1 hx1 (fun w hw => hlws w (List.mem_cons_of_mem v hw))
                    refine ⟨ps2, hli2, fun p hp => hsub2 p (hsub1 p hp), hx2,
                      le_trans hge1 hge2, ?_, ?_⟩
                    · simp only [List.length_cons, Nat.succ_mul]
                      omega
                    · intro w hw x hx2'
                      rcases List.mem_cons.mp hw with rfl | hw'
                      · exact hf1 x fun p hp => hx2' p (hsub2 p hp)
                      · exact hf2 w hw' x hx2'
              obtain ⟨ps', hli', hsub', hxStar', hge', hlen', hfvs⟩ :=
                hvs_seq vs ps hli
                  (fun g' hg' hn' => hindeg g' (Nat.le_trans hg' (Nat.le_succ m)) hn')
                  hxStar hvs_mem
              refine ⟨ps', hli', hsub', hxStar', hge', ?_, fun x hx => ?_⟩
              · have hmul : vs.length * coneBudget M m ≤ coneBudget M (m + 1) := by
                  calc vs.length * coneBudget M m
                      ≤ degSeq M (m + 1) * coneBudget M m := Nat.mul_le_mul_right _ hvs_len
                    _ = coneBudget M m * degSeq M (m + 1) := Nat.mul_comm _ _
                    _ = coneBudget M (m + 1) := (coneBudget_succ M m).symm
                omega
              · rw [heval_gate x, hhard]
                have hall_x : ∀ v ∈ C.gateInputs g,
                    C.evalNode x (liftGateInput C g v) = b := by
                  intro v hv
                  by_cases hnone : (nodeConstVal C ps (liftGateInput C g v)).isNone = true
                  · exact hfvs v (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hv, hnone⟩)) x hx
                  · have hs : (nodeConstVal C ps (liftGateInput C g v)).isSome = true := by
                      cases hcv : nodeConstVal C ps (liftGateInput C g v) with
                      | none => simp [hcv] at hnone
                      | some _ => rfl
                    rcases Option.isSome_iff_exists.mp hs with ⟨b0, hb0⟩
                    have hconst := (nodeConstVal_eq_some_iff C hli _ b0).mp hb0
                    have heq_b : b0 = b := by
                      rw [← hall_child v hv, hconst xStar hxStar]
                    subst heq_b
                    exact hconst x fun p hp => hx p (hsub' p hp)
                cases b <;> simp
                · intro v hv; rw [hall_x v hv]
                · intro v hv; exact hall_x v hv

private theorem fixOutdegree_level_exists {n : Nat} (C : AC0Mod2Circuit n) {M : Nat} (hM : 1 ≤ M)
    (l : Nat) :
    ∀ (rem : Nat) (ps : List (AffineParity n)),
      LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs) →
      (∀ g : Fin C.numGates, C.gateLevel g ≤ l →
        (nodeConstVal C ps (gateNode C g)).isNone = true →
        freeIndeg C ps g ≤ degSeq M (C.gateLevel g)) →
      rem = C.numGates - fixedGateCount C ps →
      ∃ ps' : List (AffineParity n),
        LinearIndependent (ZMod 2) (fun i : Fin ps'.length => ps'[i].coeffs) ∧
        (∀ p ∈ ps, p ∈ ps') ∧
        ps.length ≤ ps'.length ∧
        (∀ g : Fin C.numGates, C.gateLevel g ≤ l →
          (nodeConstVal C ps' (gateNode C g)).isNone = true →
          freeIndeg C ps' g ≤ degSeq M (C.gateLevel g)) ∧
        (∀ u : AC0Mod2Node C, C.nodeLevel u ≤ l →
          (nodeConstVal C ps' u).isNone = true → freeOutdeg C ps' u ≤ M * coneBudget M l) ∧
        M * (ps'.length - ps.length) ≤ 2 * (fixedGateCount C ps' - fixedGateCount C ps) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
      intro ps hli hindeg hrem
      by_cases hdone : ∃ u : AC0Mod2Node C, C.nodeLevel u ≤ l ∧
          (nodeConstVal C ps u).isNone = true ∧ M * coneBudget M l < freeOutdeg C ps u
      · rcases hdone with ⟨u, hu_lvl, hu_none, hu_out⟩
        let Pu := Finset.univ.filter fun i : Fin C.numGates =>
          ((nodeConstVal C ps (gateNode C i)).isNone && nodeFeedsGate C u i) = true
        let PuOr := Pu.filter fun i => C.gateKind i = false
        let PuAnd := Pu.filter fun i => C.gateKind i = true
        have hpart : PuOr.card + PuAnd.card = Pu.card := by
          have hdisj : Disjoint PuOr PuAnd := by
            rw [Finset.disjoint_left]
            intro i h1 h2
            dsimp only [PuOr, PuAnd] at h1 h2
            rw [Finset.mem_filter] at h1 h2
            rw [h1.2] at h2
            simp at h2
          have hu_eq : PuOr ∪ PuAnd = Pu := by
            ext i
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rcases Finset.mem_union.mp h with h1 | h1
              · exact (Finset.mem_filter.mp h1).1
              · exact (Finset.mem_filter.mp h1).1
            · by_cases hgk : C.gateKind i = true
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨h, hgk⟩))
              · exact Finset.mem_union.mpr
                  (Or.inl (Finset.mem_filter.mpr ⟨h, Bool.eq_false_iff.mpr hgk⟩))
          rw [← hu_eq, Finset.card_union_of_disjoint hdisj]
        let bDom : Bool := decide (PuAnd.card ≤ PuOr.card)
        let newlyFixed := if bDom then PuOr else PuAnd
        have h2new : Pu.card ≤ 2 * newlyFixed.card := by
          dsimp only [newlyFixed]
          by_cases hle : PuAnd.card ≤ PuOr.card
          · have hb : bDom = true := decide_eq_true hle
            simp only [hb, ↓reduceIte]
            omega
          · have hb : bDom = false := decide_eq_false hle
            simp only [hb, Bool.false_eq_true, ↓reduceIte]
            omega
        have hu_none' : nodeConstVal C ps u = none := Option.isNone_iff_eq_none.mp hu_none
        rcases (nodeConstVal_eq_none_iff C hli u).mp hu_none' with
          ⟨⟨x0, hx0, h0⟩, ⟨x1, hx1, h1⟩⟩
        have hexStar : ∃ xStar : Cube n, satSubspace ps xStar ∧ C.evalNode xStar u = bDom := by
          cases hb : bDom
          · exact ⟨x0, hx0, h0⟩
          · exact ⟨x1, hx1, h1⟩
        rcases hexStar with ⟨xStar, hxStar, huv⟩
        obtain ⟨ps1, hli1, hsub1, _, hge1, hlen1, hforces1⟩ :=
          fixNodeTo_exists C hM l ps hli hindeg u bDom xStar hu_lvl hxStar huv
        have hkills : ∀ i ∈ newlyFixed, nodeConstVal C ps1 (gateNode C i) = some bDom := by
          intro i hi
          have hi_pu : i ∈ Pu := by
            dsimp only [newlyFixed] at hi
            split_ifs at hi <;> exact (Finset.mem_filter.mp hi).1
          have hi_feed : nodeFeedsGate C u i = true := by
            rw [Finset.mem_filter] at hi_pu
            simp only [Bool.and_eq_true] at hi_pu
            exact hi_pu.2.2
          obtain ⟨hu_lt, hu_in⟩ := (nodeFeedsGate_iff C u i).mp hi_feed
          have hkind : C.gateKind i = !bDom := by
            dsimp only [newlyFixed] at hi
            split_ifs at hi with hb
            · have := (Finset.mem_filter.mp hi).2
              cases hk : C.gateKind i <;> simp_all
            · have := (Finset.mem_filter.mp hi).2
              have hnot : bDom = false := Bool.eq_false_iff.mpr hb
              simp [hnot, this]
          refine (nodeConstVal_eq_some_iff C hli1 (gateNode C i) bDom).mpr fun x hx => ?_
          have hfx := hforces1 x hx
          have hfx' : C.evalNode x (liftGateInput C i ⟨u.val, hu_lt⟩) = bDom := hfx
          rw [evalNode_gateNode, hkind]
          cases hb : bDom <;> simp [hb] at hfx' ⊢
          · exact ⟨⟨u.val, hu_lt⟩, hu_in, hfx'⟩
          · exact ⟨⟨u.val, hu_lt⟩, hu_in, hfx'⟩
        have hinc : fixedGateCount C ps + newlyFixed.card ≤ fixedGateCount C ps1 := by
          let Fps := Finset.univ.filter fun i : Fin C.numGates =>
            (nodeConstVal C ps (gateNode C i)).isSome = true
          let Fps1 := Finset.univ.filter fun i : Fin C.numGates =>
            (nodeConstVal C ps1 (gateNode C i)).isSome = true
          have hsubF : Fps ⊆ Fps1 := by
            intro i hi
            rw [Finset.mem_filter] at hi ⊢
            rcases Option.isSome_iff_exists.mp hi.2 with ⟨b, hb⟩
            exact ⟨hi.1, by rw [nodeConstVal_isSome_mono C hli hli1 hsub1 hb]; rfl⟩
          have hsubN : newlyFixed ⊆ Fps1 \ Fps := by
            intro i hi
            rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ i, ?_⟩, ?_⟩
            · rw [hkills i hi]; rfl
            · have hi_pu : i ∈ Pu := by
                dsimp only [newlyFixed] at hi
                split_ifs at hi <;> exact (Finset.mem_filter.mp hi).1
              rw [Finset.mem_filter] at hi_pu
              simp only [Bool.and_eq_true] at hi_pu
              intro hsome
              have hnone := Option.isNone_iff_eq_none.mp hi_pu.2.1
              rw [hnone] at hsome
              cases hsome.2
          have hc1 := Finset.card_le_card hsubN
          rw [Finset.card_sdiff_of_subset hsubF] at hc1
          have hFle : Fps.card ≤ Fps1.card := Finset.card_le_card hsubF
          change Fps.card + newlyFixed.card ≤ Fps1.card
          omega
        have hpos_new : 1 ≤ newlyFixed.card := by
          have hpu_pos : 2 ≤ Pu.card := by
            have h1 : 1 ≤ M * coneBudget M l := Nat.mul_pos hM (Nat.pow_pos hM)
            exact Nat.le_trans (by omega) hu_out
          omega
        have hlt_rem : C.numGates - fixedGateCount C ps1 < rem := by
          have hle1 := fixedGateCount_le C ps1
          omega
        have hind1 : ∀ g : Fin C.numGates,
            C.gateLevel g ≤ l →
            (nodeConstVal C ps1 (gateNode C g)).isNone = true →
            freeIndeg C ps1 g ≤ degSeq M (C.gateLevel g) := fun g hg hn =>
          le_trans (freeIndeg_mono C hli hli1 hsub1 g)
            (hindeg g hg (nodeConstVal_mono C hli hli1 hsub1 _ hn))
        obtain ⟨ps', hli', hsub', hge', hind', hout', hchg⟩ :=
          ih (C.numGates - fixedGateCount C ps1) hlt_rem ps1 hli1 hind1 rfl
        have hm1 : M * (ps1.length - ps.length) ≤ 2 * newlyFixed.card := by
          have hmul : M * (ps1.length - ps.length) ≤ M * coneBudget M l :=
            Nat.mul_le_mul_left M (by omega)
          have hpu_eq : Pu.card = freeOutdeg C ps u := rfl
          omega
        have hmonoF : fixedGateCount C ps1 ≤ fixedGateCount C ps' :=
          fixedGateCount_mono C hli1 hli' hsub'
        refine ⟨ps', hli', fun p hp => hsub' p (hsub1 p hp), le_trans hge1 hge',
          hind', hout', ?_⟩
        calc M * (ps'.length - ps.length)
            = M * ((ps'.length - ps1.length) + (ps1.length - ps.length)) := by
                congr 1; omega
          _ = M * (ps'.length - ps1.length) + M * (ps1.length - ps.length) := Nat.mul_add _ _ _
          _ ≤ 2 * (fixedGateCount C ps' - fixedGateCount C ps1) + 2 * newlyFixed.card := by
                omega
          _ ≤ 2 * (fixedGateCount C ps' - fixedGateCount C ps) := by omega
      · push Not at hdone
        refine ⟨ps, hli, fun _ h => h, le_rfl, hindeg, fun u hu_lvl hu_none => ?_, by simp⟩
        exact hdone u hu_lvl hu_none

private theorem fixIndegree_level_exists {n : Nat} (C : AC0Mod2Circuit n) {M : Nat} (hM : 1 ≤ M)
    (l : Nat) :
    ∀ (W : Nat) (ps : List (AffineParity n)),
      LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs) →
      (∀ g : Fin C.numGates, C.gateLevel g ≤ l →
        (nodeConstVal C ps (gateNode C g)).isNone = true →
        freeIndeg C ps g ≤ degSeq M (C.gateLevel g)) →
      (∀ u : AC0Mod2Node C, C.nodeLevel u ≤ l →
        (nodeConstVal C ps u).isNone = true → freeOutdeg C ps u ≤ M * coneBudget M l) →
      W = levelFreeEdges C ps (l + 1) →
      ∃ ps' : List (AffineParity n),
        LinearIndependent (ZMod 2) (fun i : Fin ps'.length => ps'[i].coeffs) ∧
        (∀ p ∈ ps, p ∈ ps') ∧
        ps.length ≤ ps'.length ∧
        (∀ g : Fin C.numGates, C.gateLevel g ≤ l + 1 →
          (nodeConstVal C ps' (gateNode C g)).isNone = true →
          freeIndeg C ps' g ≤ degSeq M (C.gateLevel g)) ∧
        degSeq M (l + 1) * (ps'.length - ps.length) ≤
          coneBudget M l * levelFreeEdges C ps (l + 1) := by
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
      intro ps hli hindeg houtdeg hW
      by_cases hdone : ∃ g : Fin C.numGates, C.gateLevel g = l + 1 ∧
          (nodeConstVal C ps (gateNode C g)).isNone = true ∧ degSeq M (l + 1) < freeIndeg C ps g
      · rcases hdone with ⟨g, hg_lvl, hg_none, hg_in⟩
        let Wg := (C.gateInputs g).filter fun v =>
          (nodeConstVal C ps (liftGateInput C g v)).isNone = true
        have hWg_pos : 0 < Wg.card := by
          have hd_pos : 0 < degSeq M (l + 1) := Nat.pow_pos hM
          exact Nat.lt_of_lt_of_le hd_pos (le_of_lt hg_in)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hWg_pos
        rw [Finset.mem_filter] at hv
        have hv_in : v ∈ C.gateInputs g := hv.1
        have hv_none : nodeConstVal C ps (liftGateInput C g v) = none :=
          Option.isNone_iff_eq_none.mp hv.2
        have hv_lvl : C.nodeLevel (liftGateInput C g v) ≤ l := by
          have hlt := C.gateInputs_level_lt g v hv_in
          dsimp only [AC0Mod2Circuit.nodeLevel, liftGateInput]
          omega
        let bKill : Bool := !(C.gateKind g)
        rcases (nodeConstVal_eq_none_iff C hli (liftGateInput C g v)).mp hv_none with
          ⟨⟨x0, hx0, h0⟩, ⟨x1, hx1, h1⟩⟩
        have hexStar : ∃ xStar : Cube n, satSubspace ps xStar ∧
            C.evalNode xStar (liftGateInput C g v) = bKill := by
          cases hb : bKill
          · exact ⟨x0, hx0, h0⟩
          · exact ⟨x1, hx1, h1⟩
        rcases hexStar with ⟨xStar, hxStar, hvStar⟩
        obtain ⟨ps1, hli1, hsub1, _, hge1, hlen1, hforces1⟩ :=
          fixNodeTo_exists C hM l ps hli hindeg (liftGateInput C g v) bKill xStar
            hv_lvl hxStar hvStar
        have hg_killed : nodeConstVal C ps1 (gateNode C g) = some bKill := by
          refine (nodeConstVal_eq_some_iff C hli1 (gateNode C g) bKill).mpr fun x hx => ?_
          have hfx := hforces1 x hx
          rw [evalNode_gateNode]
          cases hk : C.gateKind g <;> simp [hk, bKill] at hfx ⊢
          · exact ⟨v, hv_in, hfx⟩
          · exact ⟨v, hv_in, by rw [hfx]⟩
        let S0 := Finset.univ.filter fun j : Fin C.numGates =>
          (C.gateLevel j == l + 1 && (nodeConstVal C ps (gateNode C j)).isNone) = true
        let S1 := Finset.univ.filter fun j : Fin C.numGates =>
          (C.gateLevel j == l + 1 && (nodeConstVal C ps1 (gateNode C j)).isNone) = true
        have hgS0 : g ∈ S0 := by
          rw [Finset.mem_filter]
          simp [hg_lvl, hg_none]
        have hS1_sub : S1 ⊆ S0.erase g := by
          intro j hj
          rw [Finset.mem_erase]
          rw [Finset.mem_filter] at hj
          simp only [Bool.and_eq_true, beq_iff_eq] at hj
          refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
          · intro hEq
            subst hEq
            have hn := Option.isNone_iff_eq_none.mp hj.2.2
            rw [hg_killed] at hn
            cases hn
          · simp only [Bool.and_eq_true, beq_iff_eq]
            exact ⟨hj.2.1, nodeConstVal_mono C hli hli1 hsub1 _ hj.2.2⟩
        have hW_drop : levelFreeEdges C ps1 (l + 1) + freeIndeg C ps g ≤
            levelFreeEdges C ps (l + 1) := by
          have hle1 : (∑ j ∈ S1, freeIndeg C ps1 j) ≤ ∑ j ∈ S0.erase g, freeIndeg C ps1 j :=
            Finset.sum_le_sum_of_subset hS1_sub
          have hle2 : (∑ j ∈ S0.erase g, freeIndeg C ps1 j) ≤
              ∑ j ∈ S0.erase g, freeIndeg C ps j :=
            Finset.sum_le_sum fun j _ => freeIndeg_mono C hli hli1 hsub1 j
          have hsplit := Finset.add_sum_erase S0 (freeIndeg C ps) hgS0
          change (∑ j ∈ S1, freeIndeg C ps1 j) + freeIndeg C ps g ≤ ∑ j ∈ S0, freeIndeg C ps j
          omega
        have hlt_W : levelFreeEdges C ps1 (l + 1) < W := by
          have hd_pos : 1 ≤ degSeq M (l + 1) := Nat.pow_pos hM
          omega
        have hind1 : ∀ g' : Fin C.numGates,
            C.gateLevel g' ≤ l →
            (nodeConstVal C ps1 (gateNode C g')).isNone = true →
            freeIndeg C ps1 g' ≤ degSeq M (C.gateLevel g') := fun g' hg' hn' =>
          le_trans (freeIndeg_mono C hli hli1 hsub1 g')
            (hindeg g' hg' (nodeConstVal_mono C hli hli1 hsub1 _ hn'))
        have hout1 : ∀ u : AC0Mod2Node C, C.nodeLevel u ≤ l →
            (nodeConstVal C ps1 u).isNone = true → freeOutdeg C ps1 u ≤ M * coneBudget M l :=
          fun u hu hn => le_trans (freeOutdeg_mono C hli hli1 hsub1 u)
            (houtdeg u hu (nodeConstVal_mono C hli hli1 hsub1 u hn))
        obtain ⟨ps', hli', hsub', hge', hind', hdeg'⟩ :=
          ih (levelFreeEdges C ps1 (l + 1)) hlt_W ps1 hli1 hind1 hout1 rfl
        refine ⟨ps', hli', fun p hp => hsub' p (hsub1 p hp), le_trans hge1 hge', hind', ?_⟩
        have hstep1 : degSeq M (l + 1) * (ps1.length - ps.length) ≤
            coneBudget M l * (levelFreeEdges C ps (l + 1) - levelFreeEdges C ps1 (l + 1)) := by
          have h1 : degSeq M (l + 1) * (ps1.length - ps.length) ≤
              degSeq M (l + 1) * coneBudget M l := Nat.mul_le_mul_left _ (by omega)
          have h2 : degSeq M (l + 1) ≤
              levelFreeEdges C ps (l + 1) - levelFreeEdges C ps1 (l + 1) := by omega
          calc degSeq M (l + 1) * (ps1.length - ps.length)
              ≤ degSeq M (l + 1) * coneBudget M l := h1
            _ = coneBudget M l * degSeq M (l + 1) := Nat.mul_comm _ _
            _ ≤ coneBudget M l *
                  (levelFreeEdges C ps (l + 1) - levelFreeEdges C ps1 (l + 1)) :=
                Nat.mul_le_mul_left _ h2
        calc degSeq M (l + 1) * (ps'.length - ps.length)
            = degSeq M (l + 1) * ((ps'.length - ps1.length) + (ps1.length - ps.length)) := by
                congr 1; omega
          _ = degSeq M (l + 1) * (ps'.length - ps1.length) +
                degSeq M (l + 1) * (ps1.length - ps.length) := Nat.mul_add _ _ _
          _ ≤ coneBudget M l * levelFreeEdges C ps1 (l + 1) +
                coneBudget M l * (levelFreeEdges C ps (l + 1) - levelFreeEdges C ps1 (l + 1)) := by
                omega
          _ = coneBudget M l *
                (levelFreeEdges C ps1 (l + 1) +
                  (levelFreeEdges C ps (l + 1) - levelFreeEdges C ps1 (l + 1))) := by
                rw [← Nat.mul_add]
          _ = coneBudget M l * levelFreeEdges C ps (l + 1) := by
                congr 1; omega
      · push Not at hdone
        refine ⟨ps, hli, fun _ h => h, le_rfl, fun g hg hn => ?_, by simp⟩
        by_cases hgl : C.gateLevel g ≤ l
        · exact hindeg g hgl hn
        · have heq : C.gateLevel g = l + 1 := by omega
          have hle := hdone g heq hn
          simpa [heq] using hle

private theorem fixUpToLevel_exists {n : Nat} (C : AC0Mod2Circuit n) {M : Nat} (hM : 2 ≤ M) :
    ∀ l : Nat,
      ∃ (ps : List (AffineParity n)) (tOut tIn : Nat),
        LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs) ∧
        ps.length = tOut + tIn ∧
        M * tOut ≤ 2 * fixedGateCount C ps ∧
        3 * 4 ^ l * M * tIn + 8 * max C.size n ≤ 8 * 4 ^ l * max C.size n ∧
        (∀ g : Fin C.numGates, C.gateLevel g ≤ l →
          (nodeConstVal C ps (gateNode C g)).isNone = true →
          freeIndeg C ps g ≤ degSeq M (C.gateLevel g)) ∧
        (∀ u : AC0Mod2Node C, C.nodeLevel u ≤ l →
          (nodeConstVal C ps u).isNone = true → freeOutdeg C ps u ≤ M * coneBudget M l) := by
  intro l
  let S' := max C.size n
  have hM1 : 1 ≤ M := by omega
  induction l with
  | zero =>
      let emptyPs : List (AffineParity n) := []
      have hli0 : LinearIndependent (ZMod 2)
          (fun i : Fin emptyPs.length => emptyPs[i].coeffs) := by
        rw [Fintype.linearIndependent_iff]
        intro _ _ i
        exact Fin.elim0 i
      have hind0 : ∀ g : Fin C.numGates, C.gateLevel g ≤ 0 →
          (nodeConstVal C emptyPs (gateNode C g)).isNone = true →
          freeIndeg C emptyPs g ≤ degSeq M (C.gateLevel g) := fun g hg _ => by
        have h1 := (C.gateLevel_bounds g).1
        omega
      obtain ⟨ps, hli, _, _, hind, hout, hchg⟩ :=
        fixOutdegree_level_exists C hM1 0 (C.numGates - fixedGateCount C emptyPs) emptyPs
          hli0 hind0 rfl
      refine ⟨ps, ps.length, 0, hli, by simp, ?_, by simp, hind, hout⟩
      rw [show ps.length - emptyPs.length = ps.length from Nat.sub_zero _] at hchg
      have := Nat.sub_le (fixedGateCount C ps) (fixedGateCount C emptyPs)
      omega
  | succ m ih =>
      rcases ih with ⟨ps, tOut, tIn, hli, hlen, htOut, htIn, hind, hout⟩
      obtain ⟨ps1, hli1, hsub1, hge1, hind1, hdeg1⟩ :=
        fixIndegree_level_exists C hM1 m (levelFreeEdges C ps (m + 1)) ps hli hind hout rfl
      let dtIn := ps1.length - ps.length
      have hW_ub : levelFreeEdges C ps (m + 1) ≤ 2 * S' * (M * coneBudget M m) := by
        let R := Finset.univ.filter fun u : AC0Mod2Node C =>
          (decide (C.nodeLevel u < m + 1) && (nodeConstVal C ps u).isNone) = true
        have hR_le : R.card ≤ 2 * S' := by
          have hc : R.card ≤ n + C.parities.length + C.numGates :=
            (Finset.card_le_univ R).trans_eq (Fintype.card_fin _)
          have hS : C.size = C.parities.length + C.numGates := rfl
          omega
        have hsum : ∑ u ∈ R, freeOutdeg C ps u ≤ R.card * (M * coneBudget M m) := by
          have hpt : ∀ u ∈ R, freeOutdeg C ps u ≤ M * coneBudget M m := fun u hu => by
            rw [Finset.mem_filter] at hu
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
            exact hout u (by omega) hu.2.2
          calc ∑ u ∈ R, freeOutdeg C ps u
              ≤ ∑ _u ∈ R, M * coneBudget M m := Finset.sum_le_sum hpt
            _ = R.card * (M * coneBudget M m) := by rw [Finset.sum_const, smul_eq_mul]
        exact le_trans (levelFreeEdges_le_sum_outdeg C ps (m + 1))
          (le_trans hsum (Nat.mul_le_mul_right _ hR_le))
      have hdtIn_bd : 4 ^ m * M * dtIn ≤ 2 * S' := by
        have h1 : degSeq M (m + 1) * dtIn ≤ 2 * S' * M * (coneBudget M m) ^ 2 := by
          calc degSeq M (m + 1) * dtIn
              ≤ coneBudget M m * levelFreeEdges C ps (m + 1) := hdeg1
            _ ≤ coneBudget M m * (2 * S' * (M * coneBudget M m)) := Nat.mul_le_mul_left _ hW_ub
            _ = 2 * S' * M * (coneBudget M m) ^ 2 := by ring
        have h2 : degSeq M (m + 1) * (4 ^ m * M * dtIn) ≤
            2 * S' * (4 ^ m * M ^ 2 * (coneBudget M m) ^ 2) := by
          calc degSeq M (m + 1) * (4 ^ m * M * dtIn)
              = 4 ^ m * M * (degSeq M (m + 1) * dtIn) := by ring
            _ ≤ 4 ^ m * M * (2 * S' * M * (coneBudget M m) ^ 2) := Nat.mul_le_mul_left _ h1
            _ = 2 * S' * (4 ^ m * M ^ 2 * (coneBudget M m) ^ 2) := by ring
        have h3 := four_pow_mul_cone_sq_le_degSeq hM (Nat.succ_pos m)
        simp only [Nat.succ_sub_one] at h3
        have h4 : degSeq M (m + 1) * (4 ^ m * M * dtIn) ≤ degSeq M (m + 1) * (2 * S') := by
          calc degSeq M (m + 1) * (4 ^ m * M * dtIn)
              ≤ 2 * S' * (4 ^ m * M ^ 2 * (coneBudget M m) ^ 2) := h2
            _ ≤ 2 * S' * degSeq M (m + 1) := Nat.mul_le_mul_left _ h3
            _ = degSeq M (m + 1) * (2 * S') := Nat.mul_comm _ _
        have hdeg_pos : 0 < degSeq M (m + 1) := Nat.pow_pos hM1
        exact Nat.le_of_mul_le_mul_left h4 hdeg_pos
      obtain ⟨ps2, hli2, hsub2, hge2, hind2, hout2, hchg2⟩ :=
        fixOutdegree_level_exists C hM1 (m + 1) (C.numGates - fixedGateCount C ps1) ps1 hli1 hind1 rfl
      let dtOut := ps2.length - ps1.length
      refine ⟨ps2, tOut + dtOut, tIn + dtIn, hli2, ?_, ?_, ?_, hind2, hout2⟩
      · omega
      · have hF1 : fixedGateCount C ps ≤ fixedGateCount C ps1 :=
          fixedGateCount_mono C hli hli1 hsub1
        have hF2 : fixedGateCount C ps1 ≤ fixedGateCount C ps2 :=
          fixedGateCount_mono C hli1 hli2 hsub2
        have hm1 : M * (tOut + dtOut) = M * tOut + M * dtOut := Nat.mul_add M tOut dtOut
        change M * dtOut ≤ 2 * (fixedGateCount C ps2 - fixedGateCount C ps1) at hchg2
        omega
      · have h4eq : 4 ^ (m + 1) = 4 ^ m * 4 := pow_succ 4 m
        change 3 * 4 ^ m * M * tIn + 8 * S' ≤ 8 * 4 ^ m * S' at htIn
        have h1p : 1 ≤ 4 ^ m := Nat.pow_pos (by decide)
        have h8 : 8 * S' ≤ 8 * 4 ^ m * S' := by
          calc 8 * S' = 8 * 1 * S' := by ring
            _ ≤ 8 * 4 ^ m * S' := Nat.mul_le_mul_right S' (Nat.mul_le_mul_left 8 h1p)
        calc 3 * 4 ^ (m + 1) * M * (tIn + dtIn) + 8 * S'
            = 4 * (3 * 4 ^ m * M * tIn) + 12 * (4 ^ m * M * dtIn) + 8 * S' := by
                rw [h4eq]; ring
          _ ≤ 4 * (8 * 4 ^ m * S' - 8 * S') + 12 * (2 * S') + 8 * S' := by
                have hA : 3 * 4 ^ m * M * tIn ≤ 8 * 4 ^ m * S' - 8 * S' := by omega
                have hB : 4 * (3 * 4 ^ m * M * tIn) ≤ 4 * (8 * 4 ^ m * S' - 8 * S') :=
                  Nat.mul_le_mul_left 4 hA
                have hC : 12 * (4 ^ m * M * dtIn) ≤ 12 * (2 * S') :=
                  Nat.mul_le_mul_left 12 hdtIn_bd
                omega
          _ = 4 * (8 * 4 ^ m * S' - 8 * S') + 4 * (8 * S') := by ring
          _ = 4 * ((8 * 4 ^ m * S' - 8 * S') + 8 * S') := (Nat.mul_add 4 _ _).symm
          _ = 4 * (8 * 4 ^ m * S') := by rw [Nat.sub_add_cancel h8]
          _ = 8 * 4 ^ (m + 1) * S' := by rw [h4eq]; ring

/-- **CGJWX `Lemma 3.3` (`[CR96]` Deterministic Linear Restrictions for Arbitrary-Depth `AC⁰ ∘ MOD₂`):**
For every `AC0Mod2Circuit n` (`1 ≤ n`, `k := C.ac0Depth`, `S' := max C.size n`), there exists a linearly
independent list `ps : List (AffineParity n)` forcing `C.eval` constant on `V(ps)` such that:
- if `k = 0`, `ps.length ≤ 1`;
- if `1 ≤ k`, `ps.length ^ (4 ^ k) < 7 ^ (4 ^ k) * S' ^ (4 ^ k - 1)`. -/
theorem cgjwx_lem33_deterministic_linear_restriction {n : Nat} (hn : 1 ≤ n)
    (C : AC0Mod2Circuit n) :
    ∃ ps : List (AffineParity n),
      LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs) ∧
      (∃ bConst : Bool, ∀ x : Cube n, satSubspace ps x → C.eval x = bConst) ∧
      (C.ac0Depth = 0 → ps.length ≤ 1) ∧
      (1 ≤ C.ac0Depth → ps.length ^ (4 ^ C.ac0Depth) <
        7 ^ (4 ^ C.ac0Depth) * (max C.size n) ^ (4 ^ C.ac0Depth - 1)) := by
  let emptyPs : List (AffineParity n) := []
  have hli0 : LinearIndependent (ZMod 2)
      (fun i : Fin emptyPs.length => emptyPs[i].coeffs) := by
    rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact Fin.elim0 i
  by_cases hk0 : C.ac0Depth = 0
  · have hS1 : 1 ≤ 1 := le_refl 1
    have hind0 : ∀ g : Fin C.numGates, C.gateLevel g ≤ 0 →
        (nodeConstVal C emptyPs (gateNode C g)).isNone = true →
        freeIndeg C emptyPs g ≤ degSeq 1 (C.gateLevel g) := fun g hg _ => by
      have h1 := (C.gateLevel_bounds g).1
      omega
    have hout_lvl : C.nodeLevel C.output ≤ 0 := by
      dsimp only [AC0Mod2Circuit.nodeLevel]
      split_ifs with hlt
      · exact le_rfl
      · have hle := (C.gateLevel_bounds ⟨C.output.val - (n + C.parities.length), by omega⟩).2
        omega
    let x0 : Cube n := fun _ => false
    have hx0 : satSubspace emptyPs x0 := fun _ h => by simp [emptyPs] at h
    obtain ⟨ps, hli, _, _, _, hlen, hforces⟩ :=
      fixNodeTo_exists C hS1 0 emptyPs hli0 hind0 C.output (C.eval x0) x0 hout_lvl hx0 rfl
    refine ⟨ps, hli, ⟨C.eval x0, hforces⟩, fun _ => by simpa [coneBudget, coneExp, emptyPs] using hlen,
      fun h => by omega⟩
  · have hk : 1 ≤ C.ac0Depth := Nat.one_le_iff_ne_zero.mpr hk0
    let r := 4 ^ C.ac0Depth
    let S' := max C.size n
    have hS'_pos : 1 ≤ S' := le_trans hn (le_max_right _ _)
    by_cases hsmall : S' < 4 ^ r
    · have hc_all : ∃ ps : List (AffineParity n),
          LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs) ∧
          ps.length = n ∧
          ∀ x y : Cube n, satSubspace ps x → satSubspace ps y → x = y := by
        let ps : List (AffineParity n) := (List.finRange n).map AffineParity.var
        have hlen : ps.length = n := by simp [ps]
        have hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          have hi_val : i.val < n := by have := i.isLt; omega
          have hcol := congrFun hg ⟨i.val, hi_val⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
          have hsingle : ∑ j : Fin ps.length, g j * ps[j.val].coeffs ⟨i.val, hi_val⟩ = g i := by
            rw [Finset.sum_eq_single i]
            · have hp : ps[i.val] = AffineParity.var ⟨i.val, hi_val⟩ := by simp [ps]
              rw [hp]
              simp [AffineParity.var]
            · intro j _ hj
              have hj_val : j.val < n := by have := j.isLt; omega
              have hp : ps[j.val] = AffineParity.var ⟨j.val, hj_val⟩ := by simp [ps]
              rw [hp]
              have hne : (⟨i.val, hi_val⟩ : Fin n) ≠ ⟨j.val, hj_val⟩ := fun h =>
                hj (Fin.ext (congrArg Fin.val h).symm)
              simp [AffineParity.var, Pi.single_eq_of_ne hne]
            · intro hi_m; exact False.elim (hi_m (Finset.mem_univ i))
          rw [← hsingle]
          exact hcol
        refine ⟨ps, hli, hlen, fun x y hx hy => ?_⟩
        ext i
        have hpx : (AffineParity.var i).eval x = true :=
          hx _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        have hpy : (AffineParity.var i).eval y = true :=
          hy _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        simp only [AffineParity.eval_var] at hpx hpy
        rw [hpx, hpy]
      rcases hc_all with ⟨ps, hli, hlen, huniq⟩
      obtain ⟨x0, hx0⟩ := satSubspace_nonempty hli
      refine ⟨ps, hli, ⟨C.eval x0, fun x hx => ?_⟩, fun h => by omega, fun _ => ?_⟩
      · rw [huniq x x0 hx hx0]
      · have hle_S : ps.length ≤ S' := by rw [hlen]; exact le_max_right _ _
        have hr_pos : 1 ≤ r := Nat.pow_pos (by decide)
        have hS_pow : ps.length ^ r ≤ S' ^ r := Nat.pow_le_pow_left hle_S r
        have hS_split : S' ^ r = S' * S' ^ (r - 1) := by
          have : r = (r - 1) + 1 := (Nat.sub_add_cancel hr_pos).symm
          conv_lhs => rw [this, pow_succ']
        have h47 : 4 ^ r < 7 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
        have hS1_pos : 0 < S' ^ (r - 1) := Nat.pow_pos hS'_pos
        calc ps.length ^ r ≤ S' * S' ^ (r - 1) := hS_split ▸ hS_pow
          _ < 4 ^ r * S' ^ (r - 1) := Nat.mul_lt_mul_of_pos_right hsmall hS1_pos
          _ < 7 ^ r * S' ^ (r - 1) := Nat.mul_lt_mul_of_pos_right h47 hS1_pos
    · have hge_4r : 4 ^ r ≤ S' := Nat.le_of_not_lt hsmall
      have hr_pos : 1 ≤ r := Nat.pow_pos (by decide)
      have hr_ne : r ≠ 0 := by omega
      have hex_M : ∃ M : Nat, 4 ≤ M ∧ M ^ r ≤ S' ∧ S' < (M + 1) ^ r := by
        let A := Finset.Icc 4 S' |>.filter fun m => m ^ r ≤ S'
        have h4_mem : 4 ∈ A := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_trans (Nat.le_self_pow hr_ne 4) hge_4r⟩, hge_4r⟩
        have hAne : A.Nonempty := ⟨4, h4_mem⟩
        let M := A.max' hAne
        have hM_mem := Finset.mem_filter.mp (Finset.max'_mem A hAne)
        have hM_4 : 4 ≤ M := (Finset.mem_Icc.mp hM_mem.1).1
        have hM_le : M ^ r ≤ S' := hM_mem.2
        have hM1_gt : S' < (M + 1) ^ r := by
          by_contra hle
          push Not at hle
          have hm1_le_S : M + 1 ≤ S' := le_trans (Nat.le_self_pow hr_ne (M + 1)) hle
          have hm1_mem : M + 1 ∈ A := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hm1_le_S⟩, hle⟩
          have := Finset.le_max' A (M + 1) hm1_mem
          omega
        exact ⟨M, hM_4, hM_le, hM1_gt⟩
      rcases hex_M with ⟨M, hM4, hMpow_le, hMpow_lt⟩
      have hM2 : 2 ≤ M := by omega
      have hM1 : 1 ≤ M := by omega
      obtain ⟨ps0, tOut, tIn, hli0, hlen0, htOut, htIn, hind0, hout0⟩ :=
        fixUpToLevel_exists C hM2 C.ac0Depth
      have htOut_S : M * tOut ≤ 2 * S' := by
        have hF : fixedGateCount C ps0 ≤ C.numGates := fixedGateCount_le C ps0
        have hC : C.numGates ≤ S' := le_trans (by simp [AC0Mod2Circuit.size]) (le_max_left _ _)
        omega
      have htIn_S : 3 * M * tIn ≤ 8 * S' := by
        change 3 * 4 ^ C.ac0Depth * M * tIn + 8 * S' ≤ 8 * 4 ^ C.ac0Depth * S' at htIn
        have h1 : 4 ^ C.ac0Depth * (3 * M * tIn) ≤ 4 ^ C.ac0Depth * (8 * S') := by
          calc 4 ^ C.ac0Depth * (3 * M * tIn)
              = 3 * 4 ^ C.ac0Depth * M * tIn := by ring
            _ ≤ 8 * 4 ^ C.ac0Depth * S' := by omega
            _ = 4 ^ C.ac0Depth * (8 * S') := by ring
        exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide : 0 < 4))
      have hfinal : ∃ ps : List (AffineParity n),
          LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs) ∧
          ps.length ≤ ps0.length + coneBudget M (C.ac0Depth - 1) ∧
          ∃ bConst : Bool, ∀ x : Cube n, satSubspace ps x → C.eval x = bConst := by
        cases hcv : nodeConstVal C ps0 C.output with
        | some bConst =>
            exact ⟨ps0, hli0, Nat.le_add_right _ _, bConst,
              (nodeConstVal_eq_some_iff C hli0 C.output bConst).mp hcv⟩
        | none =>
            by_cases hout_lt : C.output.val < n + C.parities.length
            · obtain ⟨x0, hx0⟩ := satSubspace_nonempty hli0
              have hout0_lvl : C.nodeLevel C.output ≤ 0 := by
                dsimp only [AC0Mod2Circuit.nodeLevel]
                simp only [hout_lt, ↓reduceDIte]
                exact le_rfl
              obtain ⟨ps, hli, _, _, _, hlen, hf⟩ :=
                fixNodeTo_exists C hM1 0 ps0 hli0
                  (fun g hg _ => by have := (C.gateLevel_bounds g).1; omega)
                  C.output (C.eval x0) x0 hout0_lvl hx0 rfl
              have hc_le : coneBudget M 0 ≤ coneBudget M (C.ac0Depth - 1) :=
                coneBudget_mono hM1 (Nat.zero_le _)
              exact ⟨ps, hli, le_trans hlen (by omega), C.eval x0, hf⟩
            · let gOut : Fin C.numGates := ⟨C.output.val - (n + C.parities.length), by omega⟩
              have hout_eq : C.output = gateNode C gOut := Fin.ext (by dsimp [gateNode, gOut]; omega)
              let bKill : Bool := !(C.gateKind gOut)
              rcases (nodeConstVal_eq_none_iff C hli0 C.output).mp hcv with
                ⟨⟨x0, hx0, h0⟩, ⟨x1, hx1, h1⟩⟩
              have hexStar : ∃ xStar : Cube n, satSubspace ps0 xStar ∧ C.eval xStar = bKill := by
                cases hb : bKill
                · exact ⟨x0, hx0, h0⟩
                · exact ⟨x1, hx1, h1⟩
              rcases hexStar with ⟨xStar, hxStar, hxEv⟩
              have hex_child : ∃ v ∈ C.gateInputs gOut,
                  C.evalNode xStar (liftGateInput C gOut v) = bKill := by
                have hgx : C.eval xStar = if C.gateKind gOut then
                    decide (∀ v ∈ C.gateInputs gOut,
                      C.evalNode xStar (liftGateInput C gOut v) = true)
                  else
                    decide (∃ v ∈ C.gateInputs gOut,
                      C.evalNode xStar (liftGateInput C gOut v) = true) := by
                  dsimp only [AC0Mod2Circuit.eval]
                  rw [hout_eq, evalNode_gateNode]
                rw [hxEv] at hgx
                cases hk_out : C.gateKind gOut <;> simp [hk_out, bKill] at hgx ⊢
                · exact hgx
                · exact hgx
              rcases hex_child with ⟨v, hv_mem, hv_ev⟩
              have hv_lvl : C.nodeLevel (liftGateInput C gOut v) ≤ C.ac0Depth - 1 := by
                have hlt := C.gateInputs_level_lt gOut v hv_mem
                have hbd := (C.gateLevel_bounds gOut).2
                dsimp only [AC0Mod2Circuit.nodeLevel, liftGateInput]
                omega
              have hind_sub : ∀ g' : Fin C.numGates, C.gateLevel g' ≤ C.ac0Depth - 1 →
                  (nodeConstVal C ps0 (gateNode C g')).isNone = true →
                  freeIndeg C ps0 g' ≤ degSeq M (C.gateLevel g') := fun g' hg' hn' =>
                hind0 g' (Nat.le_trans hg' (Nat.sub_le _ _)) hn'
              obtain ⟨ps, hli, _, _, _, hlen, hf⟩ :=
                fixNodeTo_exists C hM1 (C.ac0Depth - 1) ps0 hli0 hind_sub
                  (liftGateInput C gOut v) bKill xStar hv_lvl hxStar hv_ev
              refine ⟨ps, hli, hlen, bKill, fun x hx => ?_⟩
              have hfx := hf x hx
              dsimp only [AC0Mod2Circuit.eval]
              rw [hout_eq, evalNode_gateNode]
              cases hk_out : C.gateKind gOut <;> simp [hk_out, bKill] at hfx ⊢
              · exact ⟨v, hv_mem, hfx⟩
              · exact ⟨v, hv_mem, by rw [hfx]⟩
      rcases hfinal with ⟨ps, hli, hlen_ps, hconst⟩
      let dtFin := ps.length - ps0.length
      have hcone_bd : 4 * M * coneBudget M (C.ac0Depth - 1) ≤ S' := by
        have hexp := coneExp_le_four_pow_sub_two hk
        have hM_le : M ^ (coneExp (C.ac0Depth - 1) + 2) ≤ M ^ r :=
          Nat.pow_le_pow_right hM1 hexp
        have h1 : 4 * M * coneBudget M (C.ac0Depth - 1) ≤
            M * M * M ^ coneExp (C.ac0Depth - 1) := by
          dsimp only [coneBudget]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right M hM4)
        have h2 : M * M * M ^ coneExp (C.ac0Depth - 1) = M ^ (coneExp (C.ac0Depth - 1) + 2) := by
          rw [pow_add, pow_two]; ring
        exact le_trans h1 (le_trans (by rw [h2]; exact hM_le) hMpow_le)
      have hMt : M * ps.length ≤ 5 * S' := by
        have h1 : 4 * M * dtFin ≤ S' :=
          le_trans (Nat.mul_le_mul_left (4 * M) (by omega : dtFin ≤ coneBudget M (C.ac0Depth - 1)))
            hcone_bd
        have hps_sum : ps.length ≤ tOut + tIn + dtFin := by omega
        have h12 : 12 * (M * ps.length) ≤ 12 * (5 * S') := by
          calc 12 * (M * ps.length)
              ≤ 12 * (M * tOut) + 4 * (3 * M * tIn) + 3 * (4 * M * dtFin) := by
                have hmp : M * ps.length ≤ M * (tOut + tIn + dtFin) := Nat.mul_le_mul_left M hps_sum
                calc 12 * (M * ps.length) ≤ 12 * (M * (tOut + tIn + dtFin)) :=
                      Nat.mul_le_mul_left 12 hmp
                  _ = 12 * (M * tOut) + 4 * (3 * M * tIn) + 3 * (4 * M * dtFin) := by ring
            _ ≤ 12 * (2 * S') + 4 * (8 * S') + 3 * S' := by omega
            _ = 59 * S' := by ring
            _ ≤ 12 * (5 * S') := by omega
        exact Nat.le_of_mul_le_mul_left h12 (by decide)
      have hpow_strict : ps.length ^ r < 7 ^ r * S' ^ (r - 1) := by
        have h4S : 4 ^ r * S' < 5 ^ r * M ^ r := by
          have h4M : 4 * (M + 1) ≤ 5 * M := by omega
          have hpow4 : (4 * (M + 1)) ^ r ≤ (5 * M) ^ r := Nat.pow_le_pow_left h4M r
          calc 4 ^ r * S' < 4 ^ r * (M + 1) ^ r :=
                Nat.mul_lt_mul_of_pos_left hMpow_lt (Nat.pow_pos (by decide))
            _ = (4 * (M + 1)) ^ r := (Nat.mul_pow 4 (M + 1) r).symm
            _ ≤ (5 * M) ^ r := hpow4
            _ = 5 ^ r * M ^ r := Nat.mul_pow 5 M r
        have hr_pos : 1 ≤ r := Nat.pow_pos (by decide)
        have hS_split : S' ^ r = S' ^ (r - 1) * S' := by
          have : r = (r - 1) + 1 := (Nat.sub_add_cancel hr_pos).symm
          conv_lhs => rw [this, pow_succ]
        have h4Mt : (4 * M) ^ r * ps.length ^ r < (4 * M) ^ r * (7 ^ r * S' ^ (r - 1)) := by
          have h1 : (4 * M) ^ r * ps.length ^ r ≤ 20 ^ r * S' ^ r := by
            have hmp : (M * ps.length) ^ r ≤ (5 * S') ^ r := Nat.pow_le_pow_left hMt r
            calc (4 * M) ^ r * ps.length ^ r
                = 4 ^ r * (M * ps.length) ^ r := by rw [mul_pow, mul_pow]; ring
              _ ≤ 4 ^ r * (5 * S') ^ r := Nat.mul_le_mul_left _ hmp
              _ = 20 ^ r * S' ^ r := by rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
          have h2 : 20 ^ r * S' ^ r < 25 ^ r * M ^ r * S' ^ (r - 1) := by
            have hS1_pos : 0 < 5 ^ r * S' ^ (r - 1) :=
              Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hS'_pos)
            calc 20 ^ r * S' ^ r
                = (4 ^ r * S') * (5 ^ r * S' ^ (r - 1)) := by
                    rw [hS_split, show (20 : Nat) = 4 * 5 from rfl, mul_pow]; ring
              _ < (5 ^ r * M ^ r) * (5 ^ r * S' ^ (r - 1)) :=
                    Nat.mul_lt_mul_of_pos_right h4S hS1_pos
              _ = 25 ^ r * M ^ r * S' ^ (r - 1) := by
                    rw [show (25 : Nat) = 5 * 5 from rfl, mul_pow]; ring
          have h25_28 : 25 ^ r < 28 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
          have hMS1_pos : 0 < M ^ r * S' ^ (r - 1) :=
            Nat.mul_pos (Nat.pow_pos hM1) (Nat.pow_pos hS'_pos)
          calc (4 * M) ^ r * ps.length ^ r
              ≤ 20 ^ r * S' ^ r := h1
            _ < 25 ^ r * M ^ r * S' ^ (r - 1) := h2
            _ = 25 ^ r * (M ^ r * S' ^ (r - 1)) := by ring
            _ < 28 ^ r * (M ^ r * S' ^ (r - 1)) := Nat.mul_lt_mul_of_pos_right h25_28 hMS1_pos
            _ = (4 * M) ^ r * (7 ^ r * S' ^ (r - 1)) := by
                rw [show (28 : Nat) = 4 * 7 from rfl, mul_pow, mul_pow]; ring
        exact Nat.lt_of_mul_lt_mul_left h4Mt
      exact ⟨ps, hli, hconst, fun h => by omega, fun _ => hpow_strict⟩

/-- **CGJWX Theorem 3.1 / Theorem 3.4 (`Ω(n^{1 + 4^{-k}})` Arbitrary-Depth `AC⁰ ∘ MOD₂`
Lower Bound for Bent Functions):**
For every `k ≥ 1`, `n ≥ 15 ^ (4 ^ k)`, bent function `f : Cube n → Bool`, and `AC0Mod2Circuit n`
`C` of `AC⁰` depth `k` computing `f`, `(n ^ (4 ^ k + 1) ≤ (15 * C.size) ^ (4 ^ k))`. -/
theorem cgjwx_thm31_34_arbitrary_depth_bent_lb {n k : Nat} (hk : 1 ≤ k)
    (hn : 15 ^ (4 ^ k) ≤ n) {f : Cube n → Bool} (hf : IsBentFn f)
    (C : AC0Mod2Circuit n) (hdep : C.ac0Depth = k) (hcomp : ∀ x : Cube n, C.eval x = f x) :
    n ^ (4 ^ k + 1) ≤ (15 * C.size) ^ (4 ^ k) := by
  by_contra hlt
  push Not at hlt
  have hn1 : 1 ≤ n := le_trans (Nat.pow_pos (by decide)) hn
  obtain ⟨ps, hli, ⟨bConst, hC_const⟩, _, hps_bd⟩ := cgjwx_lem33_deterministic_linear_restriction hn1 C
  have hps_bd' : ps.length ^ (4 ^ k) < 7 ^ (4 ^ k) * (max C.size n) ^ (4 ^ k - 1) := by
    simpa [hdep] using hps_bd (hdep ▸ hk)
  let r := 4 ^ k
  have hr_pos : 1 ≤ r := Nat.pow_pos (by decide)
  have h2t_lt : 2 * ps.length < n := by
    by_cases hSn : C.size ≤ n
    · have hmax : max C.size n = n := max_eq_right hSn
      rw [hmax] at hps_bd'
      have h14_15 : 14 ^ r < 15 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
      have hn_r1_pos : 0 < n ^ (r - 1) := Nat.pow_pos hn1
      have hnr : 2 ^ r * ps.length ^ r < n ^ r := by
        calc 2 ^ r * ps.length ^ r
            < 2 ^ r * (7 ^ r * n ^ (r - 1)) :=
              Nat.mul_lt_mul_of_pos_left hps_bd' (Nat.pow_pos (by decide))
          _ = 14 ^ r * n ^ (r - 1) := by
              rw [← mul_assoc, ← mul_pow]; norm_num
          _ < 15 ^ r * n ^ (r - 1) := Nat.mul_lt_mul_of_pos_right h14_15 hn_r1_pos
          _ ≤ n * n ^ (r - 1) := Nat.mul_le_mul_right _ hn
          _ = n ^ r := by
              have : r = (r - 1) + 1 := (Nat.sub_add_cancel hr_pos).symm
              conv_rhs => rw [this, pow_succ']
      rw [← mul_pow] at hnr
      by_contra hge
      push Not at hge
      exact absurd (Nat.pow_le_pow_left hge r) (not_le_of_gt hnr)
    · have hmax : max C.size n = C.size := max_eq_left (by omega)
      rw [hmax] at hps_bd'
      have hr2_pos : 1 ≤ r ^ 2 := Nat.pow_pos hr_pos
      have h2t_pow : 15 ^ (r * (r - 1)) * (2 * ps.length) ^ (r ^ 2) <
          15 ^ (r * (r - 1)) * n ^ (r ^ 2) := by
        have hstep1 : (2 * ps.length) ^ r < 14 ^ r * C.size ^ (r - 1) := by
          calc (2 * ps.length) ^ r = 2 ^ r * ps.length ^ r := mul_pow 2 ps.length r
            _ < 2 ^ r * (7 ^ r * C.size ^ (r - 1)) :=
                Nat.mul_lt_mul_of_pos_left hps_bd' (Nat.pow_pos (by decide))
            _ = 14 ^ r * C.size ^ (r - 1) := by
                rw [← mul_assoc, ← mul_pow]; norm_num
        have hstep2 : (2 * ps.length) ^ (r ^ 2) < (14 ^ r * C.size ^ (r - 1)) ^ r := by
          rw [sq, pow_mul]
          exact Nat.pow_lt_pow_left hstep1 (by omega)
        have hstep3 : 15 ^ (r * (r - 1)) * (2 * ps.length) ^ (r ^ 2) <
            14 ^ (r ^ 2) * (15 ^ r * C.size ^ r) ^ (r - 1) := by
          have hpow15_pos : 0 < 15 ^ (r * (r - 1)) := Nat.pow_pos (by decide)
          have hl := Nat.mul_lt_mul_of_pos_left hstep2 hpow15_pos
          have heq : 15 ^ (r * (r - 1)) * (14 ^ r * C.size ^ (r - 1)) ^ r =
              14 ^ (r ^ 2) * (15 ^ r * C.size ^ r) ^ (r - 1) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← sq, mul_pow, ← pow_mul, ← pow_mul,
              Nat.mul_comm (r - 1) r, pow_mul]
            ring
          exact lt_of_lt_of_eq hl heq
        have hlt_S : 15 ^ r * C.size ^ r < n ^ (r + 1) := by
          rw [← mul_pow]
          exact hlt
        have hstep4 : 14 ^ (r ^ 2) * (15 ^ r * C.size ^ r) ^ (r - 1) <
            14 ^ (r ^ 2) * n ^ (r ^ 2 - 1) := by
          have hr_ge4 : 4 ≤ r := by
            have : 4 ^ 1 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk
            simpa [r] using this
          have hpow_lt := Nat.pow_lt_pow_left hlt_S (by omega : r - 1 ≠ 0)
          have hpow_n : (n ^ (r + 1)) ^ (r - 1) = n ^ (r ^ 2 - 1) := by
            rw [← pow_mul]
            congr 1
            have hr_eq : (r + 1) * (r - 1) = r * r - 1 := by
              have : r ≤ r * r := Nat.le_mul_self r
              calc (r + 1) * (r - 1) = r * (r - 1) + 1 * (r - 1) := Nat.add_mul r 1 (r - 1)
                _ = r * r - r + (r - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.one_mul]
                _ = r * r - 1 := by omega
            rw [hr_eq, sq]
          rw [hpow_n] at hpow_lt
          exact Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.pow_pos (by decide))
        have hstep5 : 14 ^ (r ^ 2) * n ^ (r ^ 2 - 1) ≤ 15 ^ (r * (r - 1)) * n ^ (r ^ 2) := by
          have h14_15 : 14 ^ (r ^ 2) ≤ 15 ^ (r ^ 2) := Nat.pow_le_pow_left (by decide) (r ^ 2)
          have h15_split : 15 ^ (r ^ 2) = 15 ^ (r * (r - 1)) * 15 ^ r := by
            rw [← pow_add]
            congr 1
            calc r ^ 2 = r * r := sq r
              _ = r * ((r - 1) + 1) := by congr 1; omega
              _ = r * (r - 1) + r := by ring
          have hn_split : n ^ (r ^ 2) = n * n ^ (r ^ 2 - 1) := by
            have : r ^ 2 = (r ^ 2 - 1) + 1 := (Nat.sub_add_cancel hr2_pos).symm
            conv_lhs => rw [this, pow_succ']
          calc 14 ^ (r ^ 2) * n ^ (r ^ 2 - 1)
              ≤ 15 ^ (r ^ 2) * n ^ (r ^ 2 - 1) := Nat.mul_le_mul_right _ h14_15
            _ = 15 ^ (r * (r - 1)) * (15 ^ r * n ^ (r ^ 2 - 1)) := by rw [h15_split]; ring
            _ ≤ 15 ^ (r * (r - 1)) * (n * n ^ (r ^ 2 - 1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)
            _ = 15 ^ (r * (r - 1)) * n ^ (r ^ 2) := by rw [hn_split]
        exact lt_of_lt_of_le (lt_trans hstep3 hstep4) hstep5
      have hpow_lt := Nat.lt_of_mul_lt_mul_left h2t_pow
      by_contra hge
      push Not at hge
      exact absurd (Nat.pow_le_pow_left hge (r ^ 2)) (not_le_of_gt hpow_lt)
  obtain ⟨x0, x1, hx0, hx1, hne⟩ :=
    cgjwx_lemA1_bent_nonconstant_on_linear_subspace hf ps hli h2t_lt
  have hf0 : f x0 = bConst := (hcomp x0).symm.trans (hC_const x0 hx0)
  have hf1 : f x1 = bConst := (hcomp x1).symm.trans (hC_const x1 hx1)
  exact hne (hf0.trans hf1.symm)

/-- **CGJWX `Theorem 3.1` (`IP_n` Arbitrary-Depth `AC⁰ ∘ MOD₂` Lower Bound):**
For every `k ≥ 1`, `2 * n ≥ 15 ^ (4 ^ k)`, and `AC0Mod2Circuit (2 * n)` `C` of `AC⁰` depth `k`
computing `innerProdCube n`, `(2 * n) ^ (4 ^ k + 1) ≤ (15 * C.size) ^ (4 ^ k)`. -/
theorem cgjwx_thm31_ip_lb {n k : Nat} (hk : 1 ≤ k) (hn : 15 ^ (4 ^ k) ≤ 2 * n)
    (C : AC0Mod2Circuit (2 * n)) (hdep : C.ac0Depth = k)
    (hcomp : ∀ x : Cube (2 * n), C.eval x = innerProdCube n x) :
    (2 * n) ^ (4 ^ k + 1) ≤ (15 * C.size) ^ (4 ^ k) :=
  cgjwx_thm31_34_arbitrary_depth_bent_lb hk hn (innerProdCube_isBent n) C hdep hcomp

/-! ## Section 3: Physical Circuit & `BinaryMachine` Bridges (`AC0pDagCircuit`, `B2Circuit`, `BMDecidableInP`) -/

private theorem zmod2_eq_one_iff_mod_two_ne_zero (c : Nat) :
    (c : ZMod 2) = 1 ↔ c % 2 ≠ 0 := by
  have hdvd : 2 ∣ c ↔ c % 2 = 0 := Nat.dvd_iff_mod_eq_zero
  rcases zmod2_eq_zero_or_one (c : ZMod 2) with h0 | h1
  · rw [h0]
    have hc0 : c % 2 = 0 := hdvd.mp ((ZMod.natCast_eq_zero_iff c 2).mp h0)
    simp [hc0, show (0 : ZMod 2) ≠ 1 from by decide]
  · rw [h1]
    have hnd : ¬ 2 ∣ c := by
      intro hd
      have hz := (ZMod.natCast_eq_zero_iff c 2).mpr hd
      rw [h1] at hz
      exact absurd hz (by decide)
    have hne : c % 2 ≠ 0 := fun h => hnd (hdvd.mpr h)
    simp [hne]

/-- Explicit depth-2 `AC⁰[2]` circuit (`AC0pDagCircuit (2 * n) 2`) computing `innerProdCube n`
with `n + 1 ≤ 3 * n + 1` gates (`n` pairwise `AND` gates feeding a single top `MOD₂` gate). -/
def innerProdAC02Dag (n : Nat) :
    PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit (2 * n) 2 where
  numGates := n + 1
  gates i :=
    if hi : i.val < n then
      .bigAnd {⟨i.val, by omega⟩, ⟨n + i.val, by omega⟩}
    else
      .modP (Finset.univ.image fun j : Fin n => ⟨2 * n + j.val, by omega⟩)
  output := ⟨2 * n + n, by omega⟩

private theorem innerProdAC02Dag_gates_lt (n : Nat) (i : Fin (innerProdAC02Dag n).numGates)
    (hi : i.val < n) :
    (innerProdAC02Dag n).gates i = .bigAnd {⟨i.val, by omega⟩, ⟨n + i.val, by omega⟩} := by
  dsimp only [innerProdAC02Dag]
  simp only [hi, ↓reduceDIte]

private theorem innerProdAC02Dag_gates_ge (n : Nat) (i : Fin (innerProdAC02Dag n).numGates)
    (hi : ¬ i.val < n) :
    (innerProdAC02Dag n).gates i =
      .modP (Finset.univ.image fun j : Fin n => ⟨2 * n + j.val, by omega⟩) := by
  dsimp only [innerProdAC02Dag]
  simp only [hi, ↓reduceDIte]

/-- Exact evaluation, size, and depth specification of `innerProdAC02Dag n`. -/
theorem innerProdAC02Dag_spec (n : Nat) :
    (innerProdAC02Dag n).size = n + 1 ∧
    (innerProdAC02Dag n).size ≤ 3 * n + 1 ∧
    (innerProdAC02Dag n).depth ≤ 2 ∧
    ∀ z : Cube (2 * n), (innerProdAC02Dag n).eval z = innerProdCube n z := by
  have hng : (innerProdAC02Dag n).numGates = n + 1 := rfl
  have hand : ∀ (z : Cube (2 * n)) (j : Fin n),
      (innerProdAC02Dag n).evalWire z ⟨2 * n + j.val, by rw [hng]; omega⟩ =
        (z ⟨j.val, by omega⟩ && z ⟨n + j.val, by omega⟩) := by
    intro z j
    rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.evalWire]
    simp only [show ¬ (2 * n + j.val < 2 * n) by omega, ↓reduceDIte]
    rw [innerProdAC02Dag_gates_lt n ⟨(2 * n + j.val) - 2 * n, by rw [hng]; omega⟩
      (by dsimp; omega)]
    have h0 : (innerProdAC02Dag n).evalWire z ⟨j.val, by rw [hng]; omega⟩ =
        z ⟨j.val, by omega⟩ := by
      rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.evalWire]
      simp only [show j.val < 2 * n by omega, ↓reduceDIte]
    have h1 : (innerProdAC02Dag n).evalWire z ⟨n + j.val, by rw [hng]; omega⟩ =
        z ⟨n + j.val, by omega⟩ := by
      rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.evalWire]
      simp only [show n + j.val < 2 * n by omega, ↓reduceDIte]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, Bool.and_eq_true]
    have hw0 : (⟨(⟨(⟨(2 * n + j.val) - 2 * n, by rw [hng]; omega⟩ :
          Fin (innerProdAC02Dag n).numGates).val, by omega⟩ :
          Fin (2 * n + (2 * n + j.val - 2 * n))).val, by omega⟩ :
          Fin (2 * n + (innerProdAC02Dag n).numGates)) =
        ⟨j.val, by rw [hng]; omega⟩ := Fin.ext (by dsimp; omega)
    have hw1 : (⟨(⟨n + (⟨(2 * n + j.val) - 2 * n, by rw [hng]; omega⟩ :
          Fin (innerProdAC02Dag n).numGates).val, by dsimp; omega⟩ :
          Fin (2 * n + (2 * n + j.val - 2 * n))).val, by dsimp; omega⟩ :
          Fin (2 * n + (innerProdAC02Dag n).numGates)) =
        ⟨n + j.val, by rw [hng]; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hw0, hw1, h0, h1]
  have hdepth_j : ∀ j : Fin n,
      (innerProdAC02Dag n).wireDepth ⟨2 * n + j.val, by rw [hng]; omega⟩ ≤ 1 := by
    intro j
    rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.wireDepth]
    simp only [show ¬ (2 * n + j.val < 2 * n) by omega, ↓reduceDIte]
    rw [innerProdAC02Dag_gates_lt n ⟨(2 * n + j.val) - 2 * n, by rw [hng]; omega⟩
      (by dsimp; omega)]
    have hs : ∀ u ∈ ({⟨(⟨(2 * n + j.val) - 2 * n, by rw [hng]; omega⟩ :
            Fin (innerProdAC02Dag n).numGates).val, by omega⟩,
          ⟨n + (⟨(2 * n + j.val) - 2 * n, by rw [hng]; omega⟩ :
            Fin (innerProdAC02Dag n).numGates).val, by dsimp; omega⟩} :
          Finset (Fin (2 * n + (2 * n + j.val - 2 * n)))),
        (innerProdAC02Dag n).wireDepth ⟨u.val, by rw [hng]; omega⟩ ≤ 0 := by
      intro u hu
      have hu_lt : u.val < 2 * n := by
        rcases Finset.mem_insert.mp hu with rfl | hu1
        · dsimp; omega
        · rw [Finset.mem_singleton] at hu1
          subst hu1
          dsimp; omega
      rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.wireDepth]
      simp only [show (⟨u.val, by rw [hng]; omega⟩ :
        Fin (2 * n + (innerProdAC02Dag n).numGates)).val < 2 * n from hu_lt, ↓reduceDIte]
      exact le_rfl
    have hsup := Finset.sup_le hs
    dsimp only at hsup ⊢
    omega
  refine ⟨rfl, by simp [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.size,
    innerProdAC02Dag]; omega, ?_, ?_⟩
  · change (innerProdAC02Dag n).wireDepth ⟨2 * n + n, by rw [hng]; omega⟩ ≤ 2
    rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.wireDepth]
    simp only [show ¬ (2 * n + n < 2 * n) by omega, ↓reduceDIte]
    rw [innerProdAC02Dag_gates_ge n ⟨(2 * n + n) - 2 * n, by rw [hng]; omega⟩
      (by dsimp; omega)]
    have hsup : (Finset.univ.image fun j : Fin n =>
          (⟨2 * n + j.val, by omega⟩ : Fin (2 * n + (2 * n + n - 2 * n)))).sup
        (fun u => (innerProdAC02Dag n).wireDepth ⟨u.val, by rw [hng]; omega⟩) ≤ 1 := by
      refine Finset.sup_le fun u hu => ?_
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
      simpa using hdepth_j j
    dsimp only
    omega
  · intro z
    change (innerProdAC02Dag n).evalWire z ⟨2 * n + n, by rw [hng]; omega⟩ =
      innerProdCube n z
    rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.evalWire]
    simp only [show ¬ (2 * n + n < 2 * n) by omega, ↓reduceDIte]
    rw [innerProdAC02Dag_gates_ge n ⟨(2 * n + n) - 2 * n, by rw [hng]; omega⟩
      (by dsimp; omega)]
    let f : Fin n → Bool := fun j => z ⟨j.val, by omega⟩ && z ⟨n + j.val, by omega⟩
    let S := Finset.univ.image fun j : Fin n =>
      (⟨2 * n + j.val, by omega⟩ : Fin (2 * n + (2 * n + n - 2 * n)))
    have hcard : (S.filter fun u =>
        (innerProdAC02Dag n).evalWire z ⟨u.val, by rw [hng]; omega⟩ = true).card =
        (Finset.univ.filter fun j : Fin n => f j = true).card := by
      refine Finset.card_bij (fun u hu => ⟨u.val - 2 * n, by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨j, _, hj⟩
        have := congrArg Fin.val hj
        dsimp only at this; omega⟩) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        rcases Finset.mem_image.mp hu.1 with ⟨j, _, hj⟩
        have hju : u.val - 2 * n = j.val := by
          have := congrArg Fin.val hj; dsimp only at this; omega
        have hj' : (⟨u.val - 2 * n, by omega⟩ : Fin n) = j := Fin.ext hju
        rw [hj']
        refine ⟨Finset.mem_univ j, ?_⟩
        have heq := hand z j
        have hu' : (⟨u.val, by rw [hng]; omega⟩ :
            Fin (2 * n + (innerProdAC02Dag n).numGates)) =
            ⟨2 * n + j.val, by rw [hng]; omega⟩ :=
          Fin.ext (by have := congrArg Fin.val hj; dsimp only at this; exact this.symm)
        rw [hu', heq] at hu
        exact hu.2
      · intro u1 hu1 u2 hu2 hEq
        have hv : u1.val - 2 * n = u2.val - 2 * n := congrArg Fin.val hEq
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hu1).1 with ⟨j1, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hu2).1 with ⟨j2, _, rfl⟩
        apply Fin.ext
        dsimp only at hv ⊢
        omega
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨⟨2 * n + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨j, Finset.mem_univ j, rfl⟩, ?_⟩, Fin.ext (by simp)⟩
        have hu' : (⟨(⟨2 * n + j.val, by omega⟩ : Fin (2 * n + (2 * n + n - 2 * n))).val,
            by rw [hng]; omega⟩ :
            Fin (2 * n + (innerProdAC02Dag n).numGates)) =
            ⟨2 * n + j.val, by rw [hng]; omega⟩ := Fin.ext rfl
        rw [hu', hand z j]
        exact hj.2
    have hip_eq : innerProdCube n z = decide ((Finset.univ.filter fun j : Fin n => f j = true).card % 2 ≠ 0) := by
      have hz2 : innerProdZ2 n (splitLeft z) (splitRight z) =
          ((Finset.univ.filter fun j : Fin n => f j = true).card : ZMod 2) := by
        dsimp only [innerProdZ2, splitLeft, splitRight, cubeToZ2]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases hj1 : z ⟨j.val, by omega⟩ <;> cases hj2 : z ⟨n + j.val, by omega⟩ <;>
          simp [f, hj1, hj2, bitToZ2]
      dsimp only [innerProdCube, innerProdBool]
      rw [hz2, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact zmod2_eq_one_iff_mod_two_ne_zero _
    dsimp only
    change decide ((S.filter fun u =>
        (innerProdAC02Dag n).evalWire z ⟨u.val, by rw [hng]; omega⟩ = true).card % 2 ≠ 0) =
      innerProdCube n z
    rw [hcard, ← hip_eq]

/-- Embed any `AC0Mod2Circuit m` into `AC0pDagCircuit m 2` preserving evaluation, size (`+ 1`),
and depth (`≤ C.totalDepth`). -/
def AC0Mod2Circuit.toAC0pDagCircuit {m : Nat} (C : AC0Mod2Circuit m) :
    PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit m 2 where
  numGates := 1 + C.parities.length + C.numGates
  gates idx :=
    if h0 : idx.val = 0 then
      .const true
    else if hp : idx.val < 1 + C.parities.length then
      let p := C.parities[idx.val - 1]'(by omega)
      let varSet : Finset (Fin (m + idx.val)) :=
        (Finset.univ.filter fun i : Fin m => p.coeffs i = 1).map
          ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let allSet := if p.constBit then insert ⟨m, by omega⟩ varSet else varSet
      .modP allSet
    else
      let g : Fin C.numGates := ⟨idx.val - (1 + C.parities.length), by omega⟩
      let mapped : Finset (Fin (m + idx.val)) :=
        (C.gateInputs g).image fun v =>
          if hv : v.val < m then ⟨v.val, by omega⟩
          else ⟨v.val + 1, by
            have hvlt : v.val < m + C.parities.length + g.val := v.isLt
            dsimp only [g] at hvlt
            omega⟩
      if C.gateKind g then .bigAnd mapped else .bigOr mapped
  output := if h : C.output.val < m then ⟨C.output.val, by omega⟩ else ⟨C.output.val + 1, by omega⟩

private theorem toAC0pDagCircuit_gates_zero {m : Nat} (C : AC0Mod2Circuit m)
    (idx : Fin (AC0Mod2Circuit.toAC0pDagCircuit C).numGates) (h0 : idx.val = 0) :
    (AC0Mod2Circuit.toAC0pDagCircuit C).gates idx = .const true := by
  dsimp only [AC0Mod2Circuit.toAC0pDagCircuit]
  simp only [h0, ↓reduceDIte]

private theorem toAC0pDagCircuit_gates_parity {m : Nat} (C : AC0Mod2Circuit m)
    (idx : Fin (AC0Mod2Circuit.toAC0pDagCircuit C).numGates)
    (h0 : idx.val ≠ 0) (hp : idx.val < 1 + C.parities.length) :
    (AC0Mod2Circuit.toAC0pDagCircuit C).gates idx =
      let p := C.parities[idx.val - 1]'(by omega)
      let varSet : Finset (Fin (m + idx.val)) :=
        (Finset.univ.filter fun i : Fin m => p.coeffs i = 1).map
          ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let allSet := if p.constBit then insert ⟨m, by omega⟩ varSet else varSet
      .modP allSet := by
  dsimp only [AC0Mod2Circuit.toAC0pDagCircuit]
  simp only [h0, hp, ↓reduceDIte]

private theorem toAC0pDagCircuit_gates_gate_subst {m k : Nat} (C : AC0Mod2Circuit m)
    {g0 g : Fin C.numGates} (hg0 : g0 = g)
    (h0 : ∀ v : Fin (m + C.parities.length + g0.val), ¬ v.val < m → v.val + 1 < m + k)
    (h1 : ∀ v : Fin (m + C.parities.length + g.val), ¬ v.val < m → v.val + 1 < m + k)
    (hvm0 : ∀ v : Fin (m + C.parities.length + g0.val), v.val < m → v.val < m + k)
    (hvm1 : ∀ v : Fin (m + C.parities.length + g.val), v.val < m → v.val < m + k) :
    (let mapped : Finset (Fin (m + k)) :=
      (C.gateInputs g0).image fun v =>
        if hv : v.val < m then ⟨v.val, hvm0 v hv⟩ else ⟨v.val + 1, h0 v hv⟩
     if C.gateKind g0 then PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pGateOp.bigAnd mapped
     else PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pGateOp.bigOr mapped) =
    (let mapped : Finset (Fin (m + k)) :=
      (C.gateInputs g).image fun v =>
        if hv : v.val < m then ⟨v.val, hvm1 v hv⟩ else ⟨v.val + 1, h1 v hv⟩
     if C.gateKind g then PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pGateOp.bigAnd mapped
     else PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pGateOp.bigOr mapped) := by
  subst hg0
  rfl

private theorem toAC0pDagCircuit_gates_gate {m : Nat} (C : AC0Mod2Circuit m)
    (idx : Fin (AC0Mod2Circuit.toAC0pDagCircuit C).numGates)
    (g : Fin C.numGates) (hg : idx.val = 1 + C.parities.length + g.val) :
    (AC0Mod2Circuit.toAC0pDagCircuit C).gates idx =
      let mapped : Finset (Fin (m + idx.val)) :=
        (C.gateInputs g).image fun v =>
          if _hv : v.val < m then ⟨v.val, by omega⟩
          else ⟨v.val + 1, by have := v.isLt; omega⟩
      if C.gateKind g then .bigAnd mapped else .bigOr mapped := by
  have h0 : idx.val ≠ 0 := by omega
  have hp : ¬ idx.val < 1 + C.parities.length := by omega
  dsimp only [AC0Mod2Circuit.toAC0pDagCircuit]
  simp only [h0, hp, ↓reduceDIte]
  have hgg : (⟨idx.val - (1 + C.parities.length), by omega⟩ : Fin C.numGates) = g :=
    Fin.ext (by dsimp; omega)
  exact toAC0pDagCircuit_gates_gate_subst C hgg
    (fun v _ => by have := v.isLt; dsimp; omega)
    (fun v _ => by have := v.isLt; omega)
    (fun _ hv => by omega)
    (fun _ hv => by omega)

private def shiftNodeToAC0p {m : Nat} (C : AC0Mod2Circuit m) (u : AC0Mod2Node C) :
    Fin (m + (AC0Mod2Circuit.toAC0pDagCircuit C).numGates) :=
  if u.val < m then ⟨u.val, by dsimp [AC0Mod2Circuit.toAC0pDagCircuit]; omega⟩
  else ⟨u.val + 1, by dsimp [AC0Mod2Circuit.toAC0pDagCircuit]; omega⟩

/-- Exact size, depth, and evaluation preservation for `AC0Mod2Circuit.toAC0pDagCircuit`. -/
theorem AC0Mod2Circuit.toAC0pDagCircuit_spec {m : Nat} (C : AC0Mod2Circuit m) :
    (AC0Mod2Circuit.toAC0pDagCircuit C).size = C.size + 1 ∧
    (AC0Mod2Circuit.toAC0pDagCircuit C).depth ≤ C.totalDepth ∧
    ∀ x : Cube m, (AC0Mod2Circuit.toAC0pDagCircuit C).eval x = C.eval x := by
  have heval_node : ∀ (k : Nat) (u : AC0Mod2Node C), u.val = k →
      ∀ x : Cube m,
        (AC0Mod2Circuit.toAC0pDagCircuit C).evalWire x (shiftNodeToAC0p C u) =
          C.evalNode x u := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro u hk x
        by_cases h1 : u.val < m
        · have hs : (shiftNodeToAC0p C u).val < m := by simp [shiftNodeToAC0p, h1]
          rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.evalWire,
            AC0Mod2Circuit.evalNode]
          simp only [hs, h1, ↓reduceDIte]
          simp [shiftNodeToAC0p, h1]
        · have hs_ge : ¬ (shiftNodeToAC0p C u).val < m := by simp [shiftNodeToAC0p, h1]; omega
          by_cases h2 : u.val < m + C.parities.length
          · rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.evalWire]
            simp only [hs_ge, ↓reduceDIte]
            have hidx_val : (shiftNodeToAC0p C u).val - m = u.val - m + 1 := by
              simp [shiftNodeToAC0p, h1]; omega
            have hng : (AC0Mod2Circuit.toAC0pDagCircuit C).numGates =
                1 + C.parities.length + C.numGates := rfl
            have hlt_sub : (shiftNodeToAC0p C u).val - m <
                (AC0Mod2Circuit.toAC0pDagCircuit C).numGates := by
              have := (shiftNodeToAC0p C u).isLt; omega
            rw [toAC0pDagCircuit_gates_parity C
              ⟨(shiftNodeToAC0p C u).val - m, hlt_sub⟩
              (by dsimp; omega) (by dsimp; omega)]
            dsimp only
            let p := C.parities[u.val - m]'(by omega)
            have hp_eq : C.parities[(shiftNodeToAC0p C u).val - m - 1] = p := by
              congr 1; simp [hidx_val]
            have hconst_wire : (AC0Mod2Circuit.toAC0pDagCircuit C).evalWire x
                ⟨m, by rw [hng]; omega⟩ = true := by
              rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.evalWire]
              simp only [show ¬ (m < m) by omega, ↓reduceDIte]
              rw [toAC0pDagCircuit_gates_zero C ⟨m - m, by rw [hng]; omega⟩ (by simp)]
            have hin_wire : ∀ i : Fin m, (AC0Mod2Circuit.toAC0pDagCircuit C).evalWire x
                ⟨i.val, by rw [hng]; omega⟩ = x i := by
              intro i
              rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.evalWire]
              simp only [i.isLt, ↓reduceDIte]
            rw [AC0Mod2Circuit.evalNode]
            simp only [h1, h2, ↓reduceDIte, AffineParity.eval]
            let S0 : Finset (Fin m) := Finset.univ.filter fun i : Fin m => p.coeffs i = 1 ∧ x i = true
            let varSet : Finset (Fin (m + ((shiftNodeToAC0p C u).val - m))) :=
              (Finset.univ.filter fun i : Fin m => p.coeffs i = 1).map
                ⟨fun i => ⟨i.val, by omega⟩,
                  fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            have hm_not : (⟨m, by omega⟩ : Fin (m + ((shiftNodeToAC0p C u).val - m))) ∉ varSet := by
              intro hmem
              rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
              have hv : i.val = m := congrArg Fin.val hi
              exact absurd hv (Nat.ne_of_lt i.isLt)
            have hcard0 : (varSet.filter fun w =>
                (AC0Mod2Circuit.toAC0pDagCircuit C).evalWire x ⟨w.val, by omega⟩ = true).card = S0.card := by
              refine Finset.card_bij (fun w hw => ⟨w.val, by
                rcases Finset.mem_map.mp (Finset.mem_filter.mp hw).1 with ⟨i, _, hi⟩
                have hv : i.val = w.val := congrArg Fin.val hi
                omega⟩) ?_ ?_ ?_
              · intro w hw
                rw [Finset.mem_filter] at hw ⊢
                rcases Finset.mem_map.mp hw.1 with ⟨i, hi, hiw⟩
                have hwi : w.val = i.val := (congrArg Fin.val hiw).symm
                have hi' : (⟨w.val, by omega⟩ : Fin m) = i := Fin.ext hwi
                rw [hi']
                have hci := (Finset.mem_filter.mp hi).2
                have hxi : x i = true := by
                  have := hw.2
                  rw [show (⟨w.val, by omega⟩ : Fin (m + (AC0Mod2Circuit.toAC0pDagCircuit C).numGates)) =
                      ⟨i.val, by rw [hng]; omega⟩ from Fin.ext hwi] at this
                  rw [hin_wire i] at this
                  exact this
                exact ⟨Finset.mem_univ i, hci, hxi⟩
              · intro w1 _ w2 _ hEq
                exact Fin.ext (by simpa using congrArg Fin.val hEq)
              · intro i hi
                rw [Finset.mem_filter] at hi
                refine ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr
                  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2.1⟩, rfl⟩, ?_⟩,
                  Fin.ext rfl⟩
                simpa using (hin_wire i).trans hi.2.2
            have hz2 : (bitToZ2 p.constBit + ∑ i : Fin m, p.coeffs i * cubeToZ2 x i) =
                (((if p.constBit then 1 else 0) + S0.card : Nat) : ZMod 2) := by
              dsimp only [S0]
              rw [Nat.cast_add, Finset.card_filter, Nat.cast_sum]
              congr 1
              · cases p.constBit <;> simp [bitToZ2]
              · refine Finset.sum_congr rfl fun i _ => ?_
                dsimp only [cubeToZ2]
                have hci := zmod2_eq_zero_or_one (p.coeffs i)
                have hxi : x i = false ∨ x i = true := by cases x i <;> simp
                rcases hci with hc | hc <;> rcases hxi with hx | hx <;> · rw [hc, hx]; decide
            let idxP : Fin C.parities.length := ⟨(shiftNodeToAC0p C u).val - m - 1, by omega⟩
            have hp_eq' : C.parities[idxP.val] = p := hp_eq
            have hfilt_eq : (((if C.parities[(shiftNodeToAC0p C u).val - m - 1].constBit then
                  insert ⟨m, by omega⟩
                    ((Finset.univ.filter fun i : Fin m =>
                        C.parities[(shiftNodeToAC0p C u).val - m - 1].coeffs i = 1).map
                      ⟨fun i => ⟨i.val, by omega⟩,
                        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩)
                else
                  (Finset.univ.filter fun i : Fin m =>
                      C.parities[(shiftNodeToAC0p C u).val - m - 1].coeffs i = 1).map
                    ⟨fun i => ⟨i.val, by omega⟩,
                      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩) :
                  Finset (Fin (m + ((shiftNodeToAC0p C u).val - m)))).filter
                fun w => (AC0Mod2Circuit.toAC0pDagCircuit C).evalWire x
                  ⟨w.val, by have := w.isLt; have := (shiftNodeToAC0p C u).isLt; omega⟩ = true).card =
                (if p.constBit then 1 else 0) + S0.card := by
              change (((if C.parities[idxP.val].constBit then
                  insert ⟨m, by omega⟩
                    ((Finset.univ.filter fun i : Fin m => C.parities[idxP.val].coeffs i = 1).map
                      ⟨fun i => ⟨i.val, by omega⟩,
                        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩)
                else
                  (Finset.univ.filter fun i : Fin m => C.parities[idxP.val].coeffs i = 1).map
                    ⟨fun i => ⟨i.val, by omega⟩,
                      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩) :
                  Finset (Fin (m + ((shiftNodeToAC0p C u).val - m)))).filter
                fun w => (AC0Mod2Circuit.toAC0pDagCircuit C).evalWire x
                  ⟨w.val, by have := w.isLt; have := (shiftNodeToAC0p C u).isLt; omega⟩ = true).card =
                (if p.constBit then 1 else 0) + S0.card
              rw [hp_eq']
              cases hc : p.constBit
              · simp [varSet, hcard0]
              · simp only [↓reduceIte]
                have hconst' : (AC0Mod2Circuit.toAC0pDagCircuit C).evalWire x
                    ⟨(⟨m, by omega⟩ : Fin (m + ((shiftNodeToAC0p C u).val - m))).val, by omega⟩ =
                    true := hconst_wire
                rw [Finset.filter_insert]
                simp only [hconst', ↓reduceIte]
                rw [Finset.card_insert_of_notMem (by
                    intro hm
                    exact hm_not (Finset.mem_filter.mp hm).1),
                  hcard0, Nat.add_comm]
            rw [hfilt_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
            dsimp only [AffineParity.evalZ2, AffineParity.evalVec]
            change ((if p.constBit then 1 else 0) + S0.card) % 2 ≠ 0 ↔
                bitToZ2 p.constBit + ∑ i : Fin m, p.coeffs i * cubeToZ2 x i = 1
            rw [hz2]
            exact (zmod2_eq_one_iff_mod_two_ne_zero _).symm
          · rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.evalWire]
            simp only [hs_ge, ↓reduceDIte]
            have hidx_val : (shiftNodeToAC0p C u).val - m = u.val - m + 1 := by
              simp [shiftNodeToAC0p, h1]; omega
            have hlt_sub : (shiftNodeToAC0p C u).val - m <
                (AC0Mod2Circuit.toAC0pDagCircuit C).numGates := by
              have := (shiftNodeToAC0p C u).isLt; omega
            let idx : Fin (AC0Mod2Circuit.toAC0pDagCircuit C).numGates :=
              ⟨(shiftNodeToAC0p C u).val - m, hlt_sub⟩
            have hidx_eq : idx.val = u.val - m + 1 := hidx_val
            let g : Fin C.numGates := ⟨u.val - (m + C.parities.length), by omega⟩
            have hidx_g : idx.val = 1 + C.parities.length + g.val := by dsimp [g]; omega
            rw [toAC0pDagCircuit_gates_gate C idx g hidx_g]
            have hu_eq : u = gateNode C g := Fin.ext (by dsimp [gateNode, g]; omega)
            have hrhs_eq : C.evalNode x u = C.evalNode x (gateNode C g) :=
              congrArg (C.evalNode x) hu_eq
            rw [hrhs_eq, evalNode_gateNode]
            have hchild : ∀ v ∈ C.gateInputs g,
                (AC0Mod2Circuit.toAC0pDagCircuit C).evalWire x
                  (shiftNodeToAC0p C (liftGateInput C g v)) =
                C.evalNode x (liftGateInput C g v) := fun v _ =>
              ih v.val (by rw [← hk]; dsimp [g] at *; omega) (liftGateInput C g v) rfl x
            have hmap_eq : ∀ (v : Fin (m + C.parities.length + g.val)) (w : Fin (m + idx.val)),
                (if hv' : v.val < m then (⟨v.val, by omega⟩ : Fin (m + idx.val))
                 else ⟨v.val + 1, by have := v.isLt; omega⟩) = w →
                (⟨w.val, Nat.lt_trans w.isLt (Nat.add_lt_add_left idx.isLt m)⟩ :
                  Fin (m + (AC0Mod2Circuit.toAC0pDagCircuit C).numGates)) =
                shiftNodeToAC0p C (liftGateInput C g v) := by
              intro v w hw
              refine Fin.ext ?_
              rw [← hw]
              by_cases hvm : v.val < m <;> simp [shiftNodeToAC0p, liftGateInput, hvm]
            dsimp only
            cases hgk : C.gateKind g
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Bool.eq_iff_iff]
              simp only [decide_eq_true_eq, Finset.mem_image]
              constructor
              · rintro ⟨w, ⟨v, hv, hw_eq⟩, hw⟩
                refine ⟨v, hv, ?_⟩
                rwa [← hchild v hv, ← hmap_eq v w hw_eq]
              · rintro ⟨v, hv, hv_ev⟩
                refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
                rw [← hchild v hv] at hv_ev
                rwa [hmap_eq v _ rfl]
            · simp only [↓reduceIte]
              rw [Bool.eq_iff_iff]
              simp only [decide_eq_true_eq, Finset.mem_image]
              constructor
              · intro hall v hv
                rw [← hchild v hv]
                have := hall _ ⟨v, hv, rfl⟩
                rwa [← hmap_eq v _ rfl]
              · rintro hall w ⟨v, hv, hw_eq⟩
                have := hall v hv
                rw [← hchild v hv] at this
                rwa [← hmap_eq v w hw_eq] at this
  have hdepth_node : ∀ (k : Nat) (u : AC0Mod2Node C), u.val = k →
      (AC0Mod2Circuit.toAC0pDagCircuit C).wireDepth (shiftNodeToAC0p C u) ≤ C.nodeLevel u + 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro u hk
        by_cases h1 : u.val < m
        · have hs : (shiftNodeToAC0p C u).val < m := by simp [shiftNodeToAC0p, h1]
          rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.wireDepth]
          simp only [hs, ↓reduceDIte]
          exact Nat.zero_le _
        · have hs_ge : ¬ (shiftNodeToAC0p C u).val < m := by simp [shiftNodeToAC0p, h1]; omega
          by_cases h2 : u.val < m + C.parities.length
          · rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.wireDepth]
            simp only [hs_ge, ↓reduceDIte]
            have hidx_val : (shiftNodeToAC0p C u).val - m = u.val - m + 1 := by
              simp [shiftNodeToAC0p, h1]; omega
            have hlt_sub : (shiftNodeToAC0p C u).val - m <
                (AC0Mod2Circuit.toAC0pDagCircuit C).numGates := by
              have := (shiftNodeToAC0p C u).isLt; omega
            rw [toAC0pDagCircuit_gates_parity C
              ⟨(shiftNodeToAC0p C u).val - m, hlt_sub⟩
              (by dsimp; omega) (by dsimp; omega)]
            dsimp only
            have hzero : ∀ w : Fin (m + ((shiftNodeToAC0p C u).val - m)),
                w.val ≤ m →
                (AC0Mod2Circuit.toAC0pDagCircuit C).wireDepth ⟨w.val, by omega⟩ = 0 := by
              intro w hw
              by_cases hwm : w.val < m
              · rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.wireDepth]
                simp only [hwm, ↓reduceDIte]
              · have hweq : w.val = m := by omega
                have hlt_w : w.val - m < (AC0Mod2Circuit.toAC0pDagCircuit C).numGates := by
                  have := w.isLt; have := (shiftNodeToAC0p C u).isLt; omega
                rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.wireDepth]
                simp only [show ¬ (w.val < m) by omega, ↓reduceDIte]
                rw [toAC0pDagCircuit_gates_zero C ⟨w.val - m, hlt_w⟩
                  (by dsimp; omega)]
            have hsup : (((if C.parities[(shiftNodeToAC0p C u).val - m - 1].constBit then
                  insert (⟨m, by omega⟩ : Fin (m + ((shiftNodeToAC0p C u).val - m)))
                    ((Finset.univ.filter fun i : Fin m =>
                        C.parities[(shiftNodeToAC0p C u).val - m - 1].coeffs i = 1).map
                      ⟨fun i => ⟨i.val, by omega⟩,
                        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩)
                else
                  (Finset.univ.filter fun i : Fin m =>
                      C.parities[(shiftNodeToAC0p C u).val - m - 1].coeffs i = 1).map
                    ⟨fun i => (⟨i.val, by omega⟩ : Fin (m + ((shiftNodeToAC0p C u).val - m))),
                      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩) :
                  Finset (Fin (m + ((shiftNodeToAC0p C u).val - m)))).sup
                fun w => (AC0Mod2Circuit.toAC0pDagCircuit C).wireDepth
                  ⟨w.val, by have := w.isLt; have := (shiftNodeToAC0p C u).isLt; omega⟩) ≤ 0 := by
              refine Finset.sup_le fun w hw => ?_
              apply Nat.le_of_eq
              apply hzero
              split_ifs at hw with hc
              · rcases Finset.mem_insert.mp hw with rfl | hwm
                · exact le_rfl
                · rcases Finset.mem_map.mp hwm with ⟨i, _, hi⟩
                  have hv : i.val = w.val := congrArg Fin.val hi; omega
              · rcases Finset.mem_map.mp hw with ⟨i, _, hi⟩
                have hv : i.val = w.val := congrArg Fin.val hi; omega
            dsimp only [AC0Mod2Circuit.nodeLevel]
            simp only [h2, ↓reduceDIte]
            omega
          · rw [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.wireDepth]
            simp only [hs_ge, ↓reduceDIte]
            have hidx_val : (shiftNodeToAC0p C u).val - m = u.val - m + 1 := by
              simp [shiftNodeToAC0p, h1]; omega
            have hlt_sub : (shiftNodeToAC0p C u).val - m <
                (AC0Mod2Circuit.toAC0pDagCircuit C).numGates := by
              have := (shiftNodeToAC0p C u).isLt; omega
            let idx : Fin (AC0Mod2Circuit.toAC0pDagCircuit C).numGates :=
              ⟨(shiftNodeToAC0p C u).val - m, hlt_sub⟩
            have hidx_eq : idx.val = u.val - m + 1 := hidx_val
            let g : Fin C.numGates := ⟨u.val - (m + C.parities.length), by omega⟩
            have hidx_g : idx.val = 1 + C.parities.length + g.val := by dsimp [g]; omega
            rw [toAC0pDagCircuit_gates_gate C idx g hidx_g]
            have hsup : ∀ ws, ws = ((C.gateInputs g).image fun v =>
                  if hv : v.val < m then (⟨v.val, by omega⟩ : Fin (m + idx.val))
                  else ⟨v.val + 1, by have := v.isLt; omega⟩) →
                ws.sup (fun w => (AC0Mod2Circuit.toAC0pDagCircuit C).wireDepth
                  ⟨w.val, Nat.lt_trans w.isLt (Nat.add_lt_add_left idx.isLt m)⟩) ≤
                C.gateLevel g := by
              rintro ws rfl
              refine Finset.sup_le fun w hw => ?_
              rcases Finset.mem_image.mp hw with ⟨v, hv, hw_eq⟩
              have hv_lt := C.gateInputs_level_lt g v hv
              have ihv := ih v.val (by rw [← hk]; dsimp [g] at *; omega) (liftGateInput C g v) rfl
              have hlev : C.nodeLevel (liftGateInput C g v) + 1 ≤ C.gateLevel g := by
                dsimp only [AC0Mod2Circuit.nodeLevel, liftGateInput]
                omega
              have hw_eq' : (⟨w.val, Nat.lt_trans w.isLt (Nat.add_lt_add_left idx.isLt m)⟩ :
                    Fin (m + (AC0Mod2Circuit.toAC0pDagCircuit C).numGates)) =
                  shiftNodeToAC0p C (liftGateInput C g v) := by
                refine Fin.ext ?_
                rw [← hw_eq]
                by_cases hvm : v.val < m <;> simp [shiftNodeToAC0p, liftGateInput, hvm]
              rw [hw_eq']
              exact le_trans ihv hlev
            have hnl : C.nodeLevel u = C.gateLevel g := by
              dsimp only [AC0Mod2Circuit.nodeLevel, g]
              simp only [h2, ↓reduceDIte]
            rw [hnl]
            dsimp only
            cases C.gateKind g
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact (Nat.add_le_add_left (hsup _ rfl) 1).trans_eq (Nat.add_comm 1 _)
            · simp only [↓reduceIte]
              exact (Nat.add_le_add_left (hsup _ rfl) 1).trans_eq (Nat.add_comm 1 _)
  refine ⟨by simp [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.size,
    AC0Mod2Circuit.toAC0pDagCircuit, AC0Mod2Circuit.size]; omega, ?_, ?_⟩
  · have hnd := hdepth_node C.output.val C.output rfl
    have hout_eq : (AC0Mod2Circuit.toAC0pDagCircuit C).output = shiftNodeToAC0p C C.output := by
      dsimp only [AC0Mod2Circuit.toAC0pDagCircuit, shiftNodeToAC0p]
      split_ifs <;> rfl
    have hbd : C.nodeLevel C.output ≤ C.ac0Depth := by
      dsimp only [AC0Mod2Circuit.nodeLevel]
      split_ifs
      · exact Nat.zero_le _
      · exact (C.gateLevel_bounds _).2
    dsimp only [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.depth, AC0Mod2Circuit.totalDepth]
    rw [hout_eq]
    exact le_trans hnd (Nat.add_le_add_right hbd 1)
  · intro x
    have he := heval_node C.output.val C.output rfl x
    have hout_eq : (AC0Mod2Circuit.toAC0pDagCircuit C).output = shiftNodeToAC0p C C.output := by
      dsimp only [AC0Mod2Circuit.toAC0pDagCircuit, shiftNodeToAC0p]
      split_ifs <;> rfl
    dsimp only [PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit.eval, AC0Mod2Circuit.eval]
    rw [hout_eq]
    exact he

/-- Bitwise Boolean inner-product specification over arbitrary `List Bool` pairs. -/
def innerProdWordList : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: xs, b :: ys => Bool.xor (a && b) (innerProdWordList xs ys)

/-- Slice function `IP_n` on length-`(2 * n)` words (`z.take n` paired with `z.drop n`). -/
def innerProdSliceWord (n : Nat) (z : PNP.NearMaxCircuitAndLinearBounds.Word) : Bool :=
  innerProdWordList (z.take n) (z.drop n)

/-- Paired binary inner product predicate on `pairWord x y`. -/
def innerProdPairedWord (z : PNP.HeytingRefutationLattice.Word) : Bool :=
  innerProdWordList (PNP.HeytingRefutationLattice.fstWord z)
    (PNP.HeytingRefutationLattice.sndWord z)

private def foldOpPrefixB2 (op : PNP.NearMaxCircuitAndLinearBounds.B2Op)
    (nextIdx accWire : Nat) : List Nat →
    PNP.NearMaxCircuitAndLinearBounds.B2Out × List PNP.NearMaxCircuitAndLinearBounds.B2Gate
  | [] => (.wire accWire false, [])
  | w :: ws =>
      let res := foldOpPrefixB2 op (nextIdx + 1) nextIdx ws
      (res.1, ⟨op, accWire, w⟩ :: res.2)

private theorem foldOpPrefixB2_len (op : PNP.NearMaxCircuitAndLinearBounds.B2Op)
    (nextIdx accWire : Nat) (ws : List Nat) :
    (foldOpPrefixB2 op nextIdx accWire ws).2.length = ws.length := by
  induction ws generalizing nextIdx accWire with
  | nil => rfl
  | cons _ _ ih => simp [foldOpPrefixB2, ih]

private theorem foldOpPrefixB2_valid (op : PNP.NearMaxCircuitAndLinearBounds.B2Op)
    (nextIdx accWire : Nat) (ws : List Nat)
    (hacc : accWire < nextIdx) (hws : ∀ w ∈ ws, w < nextIdx) :
    (foldOpPrefixB2 op nextIdx accWire ws).1.valid (nextIdx + ws.length) = true ∧
    ∀ i : Nat, ∀ hi : i < (foldOpPrefixB2 op nextIdx accWire ws).2.length,
      (foldOpPrefixB2 op nextIdx accWire ws).2[i].lhs < nextIdx + i ∧
      (foldOpPrefixB2 op nextIdx accWire ws).2[i].rhs < nextIdx + i := by
  induction ws generalizing nextIdx accWire with
  | nil =>
      refine ⟨by simpa [foldOpPrefixB2, PNP.NearMaxCircuitAndLinearBounds.B2Out.valid],
        fun i hi => by simp [foldOpPrefixB2] at hi⟩
  | cons w rest ih =>
      have hw : w < nextIdx := hws w List.mem_cons_self
      have hrest : ∀ u ∈ rest, u < nextIdx + 1 := fun u hu =>
        Nat.lt_trans (hws u (List.mem_cons_of_mem w hu)) (Nat.lt_succ_self _)
      obtain ⟨hv, hg⟩ := ih (nextIdx + 1) nextIdx (Nat.lt_succ_self _) hrest
      have hv' : (foldOpPrefixB2 op nextIdx accWire (w :: rest)).1.valid (nextIdx + (w :: rest).length) =
          true := by
        simpa [foldOpPrefixB2, Nat.add_assoc, Nat.add_comm 1 rest.length] using hv
      refine ⟨hv', fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨hacc, hw⟩
      | succ j =>
          have hj : j < (foldOpPrefixB2 op (nextIdx + 1) nextIdx rest).2.length := by
            simpa [foldOpPrefixB2] using hi
          have hg' := hg j hj
          simpa [foldOpPrefixB2, Nat.add_assoc, Nat.add_comm 1 j] using hg'

private theorem foldOpPrefixB2_eval (op : PNP.NearMaxCircuitAndLinearBounds.B2Op)
    (nextIdx accWire : Nat) (ws : List Nat)
    (vals : PNP.NearMaxCircuitAndLinearBounds.Word) (hlen : vals.length = nextIdx)
    (hacc : accWire < nextIdx) (hws : ∀ w ∈ ws, w < nextIdx) :
    (foldOpPrefixB2 op nextIdx accWire ws).1.eval
        (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates
          (foldOpPrefixB2 op nextIdx accWire ws).2 vals) =
      ws.foldl (fun acc w => op.eval acc (PNP.OracleCircuit.lookup vals w))
        (PNP.OracleCircuit.lookup vals accWire) := by
  induction ws generalizing nextIdx accWire vals with
  | nil =>
      simp [foldOpPrefixB2, PNP.NearMaxCircuitAndLinearBounds.evalB2Gates,
        PNP.NearMaxCircuitAndLinearBounds.B2Out.eval]
  | cons w rest ih =>
      let v := op.eval (PNP.OracleCircuit.lookup vals accWire) (PNP.OracleCircuit.lookup vals w)
      have hv_len : (vals ++ [v]).length = nextIdx + 1 := by simp [hlen]
      have hrest : ∀ u ∈ rest, u < nextIdx + 1 := fun u hu =>
        Nat.lt_trans (hws u (List.mem_cons_of_mem w hu)) (Nat.lt_succ_self _)
      have hev := ih (nextIdx + 1) nextIdx (vals ++ [v]) hv_len
        (Nat.lt_succ_self _) hrest
      simp only [foldOpPrefixB2, PNP.NearMaxCircuitAndLinearBounds.evalB2Gates, List.foldl_cons]
      rw [hev]
      have hacc_v : PNP.OracleCircuit.lookup (vals ++ [v]) nextIdx = v :=
        PNP.NearMaxCircuitAndLinearBounds.lookup_append_singleton_eq hlen
      rw [hacc_v]
      have hlook : ∀ u ∈ rest,
          PNP.OracleCircuit.lookup (vals ++ [v]) u = PNP.OracleCircuit.lookup vals u :=
        fun u hu => PNP.NearMaxCircuitAndLinearBounds.lookup_append_left_lt
          (hlen ▸ hws u (List.mem_cons_of_mem w hu))
      have hfl : ∀ (x0 : Bool) (l : List Nat),
          (∀ u ∈ l, PNP.OracleCircuit.lookup (vals ++ [v]) u = PNP.OracleCircuit.lookup vals u) →
          l.foldl (fun acc u => op.eval acc (PNP.OracleCircuit.lookup (vals ++ [v]) u)) x0 =
          l.foldl (fun acc u => op.eval acc (PNP.OracleCircuit.lookup vals u)) x0 := by
        intro x0 l hl
        induction l generalizing x0 with
        | nil => rfl
        | cons u' us' ihu =>
            simp only [List.foldl_cons, hl u' List.mem_cons_self]
            exact ihu _ fun z hz => hl z (List.mem_cons_of_mem u' hz)
      exact hfl v rest hlook

private theorem bool_xor_foldl_shift (a : Bool) (l : List Bool) :
    l.foldl Bool.xor a = Bool.xor a (l.foldl Bool.xor false) := by
  induction l generalizing a with
  | nil => simp
  | cons b bs ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (Bool.xor a b), ih b, Bool.xor_assoc]

/-- Explicit `B_2` circuit of size `≤ 2 * n` computing `innerProdSliceWord n` on `{0, 1}^{2n}`. -/
def innerProdB2Circuit (n : Nat) : PNP.NearMaxCircuitAndLinearBounds.B2Circuit :=
  match n with
  | 0 => ⟨0, [], .const false⟩
  | m + 1 =>
      let ands := (List.range (m + 1)).map fun i =>
        PNP.NearMaxCircuitAndLinearBounds.B2Gate.mk
          PNP.NearMaxCircuitAndLinearBounds.B2Op.andOp i (m + 1 + i)
      let xors := foldOpPrefixB2 PNP.NearMaxCircuitAndLinearBounds.B2Op.xorOp
        (3 * (m + 1)) (2 * (m + 1))
        ((List.range m).map fun j => 2 * (m + 1) + 1 + j)
      ⟨2 * (m + 1), ands ++ xors.2, xors.1⟩

/-- `innerProdB2Circuit n` computes `innerProdSliceWord n` on `{0, 1}^{2n}` with `≤ 2 * n` gates
(`HasB2Size (innerProdSliceWord n) (2 * n) (2 * n)`). -/
theorem innerProdB2Circuit_hasB2Size (n : Nat) :
    PNP.NearMaxCircuitAndLinearBounds.HasB2Size (innerProdSliceWord n) (2 * n) (2 * n) := by
  refine ⟨innerProdB2Circuit n, ?_, ?_⟩
  · cases n with
    | zero => simp [innerProdB2Circuit, PNP.NearMaxCircuitAndLinearBounds.B2Circuit.size]
    | succ m =>
        simp only [innerProdB2Circuit, PNP.NearMaxCircuitAndLinearBounds.B2Circuit.size,
          List.length_append, List.length_map, List.length_range, foldOpPrefixB2_len]
        omega
  · cases n with
    | zero =>
        refine ⟨PNP.NearMaxCircuitAndLinearBounds.B2Circuit.wellFormed_of_forall rfl
          (fun _ hi => by simp [innerProdB2Circuit] at hi), rfl, fun z hz => ?_⟩
        have hz0 : z = [] := List.length_eq_zero_iff.mp hz
        subst hz0
        rfl
    | succ m =>
        let C := innerProdB2Circuit (m + 1)
        let ands := (List.range (m + 1)).map fun i =>
          PNP.NearMaxCircuitAndLinearBounds.B2Gate.mk
            PNP.NearMaxCircuitAndLinearBounds.B2Op.andOp i (m + 1 + i)
        let xors := foldOpPrefixB2 PNP.NearMaxCircuitAndLinearBounds.B2Op.xorOp
          (3 * (m + 1)) (2 * (m + 1))
          ((List.range m).map fun j => 2 * (m + 1) + 1 + j)
        have hands_len : ands.length = m + 1 := by simp [ands]
        have hxors_valid := foldOpPrefixB2_valid PNP.NearMaxCircuitAndLinearBounds.B2Op.xorOp
          (3 * (m + 1)) (2 * (m + 1)) ((List.range m).map fun j => 2 * (m + 1) + 1 + j)
          (by omega) (fun w hw => by
            rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
            rw [List.mem_range] at hj
            omega)
        have hwf : C.WellFormed := by
          refine PNP.NearMaxCircuitAndLinearBounds.B2Circuit.wellFormed_of_forall ?_ ?_
          · simpa [C, innerProdB2Circuit, List.length_append, hands_len, foldOpPrefixB2_len,
              show 2 * (m + 1) + (m + 1 + m) = 3 * (m + 1) + m by omega] using hxors_valid.1
          · intro i hi
            have hget_congr : ∀ (l₁ l₂ : List PNP.NearMaxCircuitAndLinearBounds.B2Gate),
                l₁ = l₂ → ∀ (idx : Nat) (h1 : idx < l₁.length) (h2 : idx < l₂.length),
                l₁[idx]'h1 = l₂[idx]'h2 := fun _ _ h _ _ _ => by subst h; rfl
            let gatesAx := ands ++ xors.2
            by_cases him : i < m + 1
            · have hlen_ax : i < gatesAx.length := by
                simp only [gatesAx, List.length_append, hands_len]
                have := hi; dsimp only [C, innerProdB2Circuit] at this
                simp only [List.length_append, List.length_map, List.length_range,
                  foldOpPrefixB2_len] at this
                omega
              have hget1 : C.gates[i]'hi = gatesAx[i]'hlen_ax :=
                hget_congr C.gates gatesAx rfl i hi hlen_ax
              have hget2 : gatesAx[i]'hlen_ax = ands[i]'(by omega) :=
                List.getElem_append_left (by omega)
              rw [hget1, hget2]
              simp only [ands, List.getElem_map, List.getElem_range]
              dsimp only [C, innerProdB2Circuit]
              omega
            · let j := i - (m + 1)
              have hj : j < xors.2.length := by
                have hlen : C.gates.length = ands.length + xors.2.length := List.length_append
                omega
              have hlen_ax : i < gatesAx.length := by
                simp only [gatesAx, List.length_append, hands_len]
                omega
              have hget1 : C.gates[i]'hi = gatesAx[i]'hlen_ax :=
                hget_congr C.gates gatesAx rfl i hi hlen_ax
              have hget2 : gatesAx[i]'hlen_ax = xors.2[j]'hj := by
                simp only [gatesAx]
                rw [List.getElem_append_right (by rw [hands_len]; omega)]
                congr 1; omega
              rw [hget1, hget2]
              have hgj := hxors_valid.2 j hj
              dsimp only [C, innerProdB2Circuit, xors] at *
              omega
        refine ⟨hwf, rfl, fun z hz => ?_⟩
        dsimp only [C, innerProdB2Circuit, PNP.NearMaxCircuitAndLinearBounds.B2Circuit.eval]
        rw [PNP.NearMaxCircuitAndLinearBounds.padInput_eq_self hz,
          PNP.NearMaxCircuitAndLinearBounds.evalB2Gates_append]
        have hands_eval : ∀ (k : Nat) (hk : k ≤ m + 1),
            PNP.NearMaxCircuitAndLinearBounds.evalB2Gates
              ((List.range k).map fun i => PNP.NearMaxCircuitAndLinearBounds.B2Gate.mk
                PNP.NearMaxCircuitAndLinearBounds.B2Op.andOp i (m + 1 + i)) z =
            z ++ (List.range k).map fun i =>
              PNP.OracleCircuit.lookup z i && PNP.OracleCircuit.lookup z (m + 1 + i) := by
          intro k
          induction k with
          | zero => intro _; simp [PNP.NearMaxCircuitAndLinearBounds.evalB2Gates]
          | succ k' ih =>
              intro hk'
              rw [List.range_succ, List.map_append,
                PNP.NearMaxCircuitAndLinearBounds.evalB2Gates_append, ih (by omega)]
              simp only [List.map_cons, List.map_nil, PNP.NearMaxCircuitAndLinearBounds.evalB2Gates,
                List.append_assoc]
              congr 2
              have hl1 := PNP.NearMaxCircuitAndLinearBounds.lookup_append_left_lt
                (xs := z)
                (ys := (List.range k').map fun i =>
                  PNP.OracleCircuit.lookup z i && PNP.OracleCircuit.lookup z (m + 1 + i))
                (k := k') (by omega)
              have hl2 := PNP.NearMaxCircuitAndLinearBounds.lookup_append_left_lt
                (xs := z)
                (ys := (List.range k').map fun i =>
                  PNP.OracleCircuit.lookup z i && PNP.OracleCircuit.lookup z (m + 1 + i))
                (k := m + 1 + k') (by omega)
              rw [hl1, hl2, List.map_append, List.map_singleton]
              cases PNP.OracleCircuit.lookup z k' <;>
                cases PNP.OracleCircuit.lookup z (m + 1 + k') <;> rfl
        have hands_eq := hands_eval (m + 1) le_rfl
        let vals := z ++ (List.range (m + 1)).map fun i =>
          PNP.OracleCircuit.lookup z i && PNP.OracleCircuit.lookup z (m + 1 + i)
        have hvals_len : vals.length = 3 * (m + 1) := by
          simp [vals, hz]; omega
        rw [show (List.range (m + 1)).map (fun i =>
              PNP.NearMaxCircuitAndLinearBounds.B2Gate.mk
                PNP.NearMaxCircuitAndLinearBounds.B2Op.andOp i (m + 1 + i)) = ands from rfl,
          hands_eq]
        rw [foldOpPrefixB2_eval _ (3 * (m + 1)) (2 * (m + 1)) _ vals hvals_len (by omega)
          (fun w hw => by
            rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
            rw [List.mem_range] at hj
            omega)]
        have hvals_acc : PNP.OracleCircuit.lookup vals (2 * (m + 1)) =
            (PNP.OracleCircuit.lookup z 0 && PNP.OracleCircuit.lookup z (m + 1)) := by
          dsimp only [vals]
          let mapped := (List.range (m + 1)).map fun i =>
            PNP.OracleCircuit.lookup z i && PNP.OracleCircuit.lookup z (m + 1 + i)
          have hlt0 : 2 * (m + 1) < (z ++ mapped).length := by simp [mapped, hz]
          rw [PNP.NearMaxCircuitAndLinearBounds.lookup_eq_getElem hlt0,
            List.getElem_append_right (by omega)]
          have hidx0 : mapped[2 * (m + 1) - z.length]'(by simp [mapped, hz]) =
              mapped[0]'(by simp [mapped]) := by
            congr 1; omega
          rw [hidx0]
          simp [mapped]
        have hvals_step : ∀ j : Nat, j < m →
            PNP.OracleCircuit.lookup vals (2 * (m + 1) + 1 + j) =
              (PNP.OracleCircuit.lookup z (j + 1) && PNP.OracleCircuit.lookup z (m + 1 + (j + 1))) := by
          intro j hj
          dsimp only [vals]
          let mapped := (List.range (m + 1)).map fun i =>
            PNP.OracleCircuit.lookup z i && PNP.OracleCircuit.lookup z (m + 1 + i)
          have hltj : 2 * (m + 1) + 1 + j < (z ++ mapped).length := by simp [mapped, hz]; omega
          rw [PNP.NearMaxCircuitAndLinearBounds.lookup_eq_getElem hltj,
            List.getElem_append_right (by omega)]
          have hidxj : mapped[2 * (m + 1) + 1 + j - z.length]'(by simp [mapped, hz]; omega) =
              mapped[j + 1]'(by simp [mapped]; omega) := by
            congr 1; omega
          rw [hidxj]
          simp [mapped, Nat.add_assoc]
        have hdrop : ∀ (k : Nat), k ≤ m + 1 →
            innerProdWordList ((z.take (m + 1)).drop (m + 1 - k)) (z.drop (2 * (m + 1) - k)) =
              ((List.range k).map fun t =>
                PNP.OracleCircuit.lookup z (m + 1 - k + t) &&
                PNP.OracleCircuit.lookup z (2 * (m + 1) - k + t)).foldl Bool.xor false := by
          intro k
          induction k with
          | zero =>
              intro _
              have hd1 : (z.take (m + 1)).drop (m + 1 - 0) = [] :=
                List.drop_eq_nil_iff.mpr (by simp [hz])
              have hd2 : z.drop (2 * (m + 1) - 0) = [] :=
                List.drop_eq_nil_iff.mpr (by omega)
              rw [hd1, hd2]
              rfl
          | succ k' ih =>
              intro hk'
              have hd1 : (z.take (m + 1)).drop (m + 1 - (k' + 1)) =
                  PNP.OracleCircuit.lookup z (m + 1 - (k' + 1)) ::
                    (z.take (m + 1)).drop (m + 1 - k') := by
                have hlt1 : m + 1 - (k' + 1) < (z.take (m + 1)).length := by simp [hz]
                rw [List.drop_eq_getElem_cons hlt1, List.getElem_take,
                  PNP.NearMaxCircuitAndLinearBounds.lookup_eq_getElem (by omega)]
                congr 2; omega
              have hd2 : z.drop (2 * (m + 1) - (k' + 1)) =
                  PNP.OracleCircuit.lookup z (2 * (m + 1) - (k' + 1)) ::
                    z.drop (2 * (m + 1) - k') := by
                have hlt2 : 2 * (m + 1) - (k' + 1) < z.length := by omega
                rw [List.drop_eq_getElem_cons hlt2,
                  PNP.NearMaxCircuitAndLinearBounds.lookup_eq_getElem hlt2]
                congr 2; omega
              rw [hd1, hd2, innerProdWordList, ih (by omega)]
              have hrange : List.range (k' + 1) = 0 :: (List.range k').map (· + 1) :=
                List.range_succ_eq_map
              rw [hrange, List.map_cons, List.map_map, List.foldl_cons, Bool.false_xor]
              have hmap : ((List.range k').map ((fun t =>
                  PNP.OracleCircuit.lookup z (m + 1 - (k' + 1) + t) &&
                  PNP.OracleCircuit.lookup z (2 * (m + 1) - (k' + 1) + t)) ∘ (· + 1))) =
                  (List.range k').map fun t =>
                    PNP.OracleCircuit.lookup z (m + 1 - k' + t) &&
                    PNP.OracleCircuit.lookup z (2 * (m + 1) - k' + t) := by
                refine List.map_congr_left fun t ht => ?_
                rw [List.mem_range] at ht
                simp only [Function.comp_apply]
                congr 1 <;> congr 1 <;> omega
              rw [hmap]
              simp only [Nat.add_zero]
              rw [← bool_xor_foldl_shift]
        have hdrop_top := hdrop (m + 1) le_rfl
        simp only [Nat.sub_self, List.drop_zero, show 2 * (m + 1) - (m + 1) = m + 1 by omega,
          Nat.zero_add] at hdrop_top
        dsimp only [innerProdSliceWord]
        rw [hdrop_top, hvals_acc]
        have hrange_m : List.range (m + 1) = 0 :: (List.range m).map (· + 1) :=
          List.range_succ_eq_map
        rw [hrange_m, List.map_cons, List.foldl_cons, Bool.false_xor, Nat.add_zero]
        have hfold_eq : ∀ (x0 : Bool) (l : List Nat), (∀ j ∈ l, j < m) →
            l.foldl (fun acc j => PNP.NearMaxCircuitAndLinearBounds.B2Op.xorOp.eval acc
              (PNP.OracleCircuit.lookup vals (2 * (m + 1) + 1 + j))) x0 =
            l.foldl (fun acc j => Bool.xor acc
              (PNP.OracleCircuit.lookup z (j + 1) && PNP.OracleCircuit.lookup z (m + 1 + (j + 1))))
              x0 := by
          intro x0 l hl
          induction l generalizing x0 with
          | nil => rfl
          | cons j js ihj =>
              have hj := hl j List.mem_cons_self
              simp only [List.foldl_cons]
              rw [hvals_step j hj]
              have hxor : PNP.NearMaxCircuitAndLinearBounds.B2Op.xorOp.eval x0
                  (PNP.OracleCircuit.lookup z (j + 1) &&
                    PNP.OracleCircuit.lookup z (m + 1 + (j + 1))) =
                  Bool.xor x0 (PNP.OracleCircuit.lookup z (j + 1) &&
                    PNP.OracleCircuit.lookup z (m + 1 + (j + 1))) := by
                cases x0 <;>
                  cases PNP.OracleCircuit.lookup z (j + 1) &&
                    PNP.OracleCircuit.lookup z (m + 1 + (j + 1)) <;> rfl
              rw [hxor]
              exact ihj _ fun u hu => hl u (List.mem_cons_of_mem j hu)
        rw [List.foldl_map]
        have h1 := hfold_eq (PNP.OracleCircuit.lookup z 0 && PNP.OracleCircuit.lookup z (m + 1))
          (List.range m) (fun j hj => List.mem_range.mp hj)
        rw [List.foldl_map, List.foldl_map] at *
        exact h1

private theorem core_headBit_of {f : PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word}
    (hf : PNP.HeytingFPBinaryBridge.CorePolyTimeFn f) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  PNP.HeytingFPBinaryBridge.core_comp PNP.HeytingFPBinaryBridge.core_headBit hf

private theorem core_innerProdPairedWord :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun z => [innerProdPairedWord z]) := by
  let step : Bool → PNP.HeytingRefutationLattice.Word →
      PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word :=
    fun b acc _ =>
      let ys := PNP.HeytingRefutationLattice.fstWord acc
      let accBit := (PNP.HeytingRefutationLattice.sndWord acc).headD false
      if ys.isEmpty then acc
      else PNP.HeytingRefutationLattice.pairWord ys.tail [Bool.xor accBit (b && ys.headD false)]
  have hb_core := core_headBit_of PNP.HeytingFPBinaryBridge.core_fst
  have hacc := PNP.HeytingFPBinaryBridge.core_fst_of PNP.HeytingFPBinaryBridge.core_snd
  have hys := PNP.HeytingFPBinaryBridge.core_fst_of hacc
  have hpar := PNP.HeytingFPBinaryBridge.core_snd_of hacc
  have hpar_bit : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun p => [(PNP.HeytingRefutationLattice.sndWord
        (PNP.HeytingRefutationLattice.fstWord
          (PNP.HeytingRefutationLattice.sndWord p))).headD false]) :=
    (PNP.HeytingFPBinaryBridge.core_ite (core_headBit_of hpar)
      (PNP.HeytingFPBinaryBridge.core_const [true])
      (PNP.HeytingFPBinaryBridge.core_const [false])).of_eq fun p => by
        cases PNP.HeytingRefutationLattice.sndWord
            (PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p)) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  have hxor_bit : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun p =>
      [Bool.xor ((PNP.HeytingRefutationLattice.sndWord
        (PNP.HeytingRefutationLattice.fstWord
          (PNP.HeytingRefutationLattice.sndWord p))).headD false)
        (((PNP.HeytingRefutationLattice.fstWord p).headD false) &&
          (PNP.HeytingRefutationLattice.fstWord
            (PNP.HeytingRefutationLattice.fstWord
              (PNP.HeytingRefutationLattice.sndWord p))).headD false)]) :=
    (PNP.HeytingFPBinaryBridge.core_ite hb_core
      (PNP.HeytingFPBinaryBridge.core_ite (core_headBit_of hys)
        (PNP.HeytingFPBinaryBridge.core_ite hpar_bit
          (PNP.HeytingFPBinaryBridge.core_const [false])
          (PNP.HeytingFPBinaryBridge.core_const [true]))
        hpar_bit)
      hpar_bit).of_eq fun p => by
        cases PNP.HeytingRefutationLattice.fstWord p with
        | nil => simp
        | cons b _ =>
            cases PNP.HeytingRefutationLattice.fstWord
                (PNP.HeytingRefutationLattice.fstWord
                  (PNP.HeytingRefutationLattice.sndWord p)) with
            | nil => cases b <;> simp
            | cons c _ =>
                cases b <;> cases c <;>
                  cases PNP.HeytingRefutationLattice.sndWord
                      (PNP.HeytingRefutationLattice.fstWord
                        (PNP.HeytingRefutationLattice.sndWord p)) with
                  | nil => rfl
                  | cons a _ => cases a <;> rfl
  have hstep : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun p => step ((PNP.HeytingRefutationLattice.fstWord p).headD false)
        (PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p))
        (PNP.HeytingRefutationLattice.sndWord (PNP.HeytingRefutationLattice.sndWord p))) :=
    (PNP.HeytingFPBinaryBridge.core_ite (PNP.HeytingFPBinaryBridge.core_isNil_of hys) hacc
      (PNP.HeytingFPBinaryBridge.core_pair
        (PNP.HeytingFPBinaryBridge.core_tailW_of hys) hxor_bit)).of_eq fun p => by
      dsimp only [step]
      cases (PNP.HeytingRefutationLattice.fstWord
        (PNP.HeytingRefutationLattice.fstWord
          (PNP.HeytingRefutationLattice.sndWord p))).isEmpty <;> rfl
  let Inv (u acc : PNP.HeytingRefutationLattice.Word) : Prop :=
    ∃ ys accBit, acc = PNP.HeytingRefutationLattice.pairWord ys [accBit] ∧ ys.length ≤ u.length
  have hloop := PNP.HeytingFPBinaryBridge.core_loopBits_bounded
    PNP.HeytingFPBinaryBridge.core_fst
    (PNP.HeytingFPBinaryBridge.core_pair PNP.HeytingFPBinaryBridge.core_snd
      (PNP.HeytingFPBinaryBridge.core_const [false]))
    hstep Inv 3 1
    (fun u => ⟨PNP.HeytingRefutationLattice.sndWord u, false, rfl,
      PNP.HeytingRefutationLattice.sndWord_length_le u⟩)
    (fun u b acc ⟨ys, accBit, hacc_eq, hys_len⟩ => by
      subst hacc_eq
      refine ⟨by rw [PNP.HeytingRefutationLattice.pairWord_length, pow_one]; simp; omega, ?_⟩
      cases ys with
      | nil =>
          exact ⟨[], accBit, by
            simp [step, PNP.HeytingRefutationLattice.fstWord_pairWord], by simp⟩
      | cons c cs =>
          refine ⟨cs, Bool.xor accBit (b && c), by
            simp [step, PNP.HeytingRefutationLattice.fstWord_pairWord,
              PNP.HeytingRefutationLattice.sndWord_pairWord],
            by simp only [List.length_cons] at hys_len; omega⟩)
  have hfold : ∀ (xs ys : PNP.HeytingRefutationLattice.Word) (accBit : Bool)
      (u : PNP.HeytingRefutationLattice.Word),
      xs.foldl (fun a b => step b a u) (PNP.HeytingRefutationLattice.pairWord ys [accBit]) =
        PNP.HeytingRefutationLattice.pairWord (ys.drop xs.length)
          [Bool.xor accBit (innerProdWordList xs ys)] := by
    intro xs
    induction xs with
    | nil => intro ys accBit _; simp [innerProdWordList]
    | cons b bs ih =>
        intro ys accBit u
        cases ys with
        | nil =>
            have hstep_nil : step b (PNP.HeytingRefutationLattice.pairWord [] [accBit]) u =
                PNP.HeytingRefutationLattice.pairWord [] [accBit] := by
              simp only [step, PNP.HeytingRefutationLattice.fstWord_pairWord,
                List.isEmpty_nil, ↓reduceIte]
            have hnil_r : ∀ xs : List Bool, innerProdWordList xs [] = false := fun xs => by
              cases xs <;> rfl
            rw [List.foldl_cons, hstep_nil]
            simpa [innerProdWordList, hnil_r bs, Bool.xor_false] using ih [] accBit u
        | cons c cs =>
            simp only [List.foldl_cons, step,
              PNP.HeytingRefutationLattice.fstWord_pairWord,
              PNP.HeytingRefutationLattice.sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.tail_cons, List.headD_cons, innerProdWordList]
            rw [ih cs (Bool.xor accBit (b && c)) u, Bool.xor_assoc]
            simp
  exact (core_headBit_of
    (PNP.HeytingFPBinaryBridge.core_snd_of hloop)).of_eq fun z => by
      have hfl := hfold (PNP.HeytingRefutationLattice.fstWord z)
        (PNP.HeytingRefutationLattice.sndWord z) false z
      change (match PNP.HeytingRefutationLattice.sndWord
            ((PNP.HeytingRefutationLattice.fstWord z).foldl (fun a b => step b a z)
              (PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.sndWord z) [false])) with
          | [] => ([] : PNP.HeytingRefutationLattice.Word)
          | b :: _ => [b]) = [innerProdPairedWord z]
      rw [hfl, PNP.HeytingRefutationLattice.sndWord_pairWord, Bool.false_xor]
      rfl

private theorem bmPolyTimeBool_to_bmDecidableInP {L : PNP.HeytingRefutationLattice.Word → Bool}
    (h : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x])) :
    PNP.HeytingFPBinaryBridge.BMDecidableInP L := by
  rcases h with ⟨w⟩
  refine ⟨⟨w.prog, w.coeff, w.deg, fun x => ?_⟩⟩
  have hspec := w.spec x
  dsimp only [PNP.HeytingFPBinaryBridge.evalTransducer,
    PNP.HeytingFPBinaryBridge.haltWordOutput, PNP.HeytingFPBinaryBridge.isHaltConfig] at hspec
  dsimp only [PNP.BinaryMachine.evaluate, PNP.BinaryMachine.haltOutput]
  cases hl : PNP.BinaryMachine.lookup w.prog
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.1
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.2.2.1 with
  | none => simp [hl] at hspec
  | some ins =>
      simp only [hl] at hspec
      by_cases h0 : ins.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hspec
        dsimp only [PNP.HeytingFPBinaryBridge.tapeWord] at hspec
        cases hhd : (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
            (PNP.BinaryMachine.initial x)).1.2.2.1 with
        | none => simp [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix] at hspec
        | some b =>
            simp only [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix, List.cons.injEq] at hspec
            simp [h0, hspec.1]
      · simp [h0] at hspec

/-- Polynomial-time clocked `BinaryMachine` computability (`BMPolyTimeBoolFn2` and `BMDecidableInP`)
for paired Boolean inner product `innerProdWordList` / `innerProdPairedWord`. -/
theorem innerProd_bmDecidableInP :
    PNP.HeytingFPBinaryBridge.BMPolyTimeBoolFn2 innerProdWordList ∧
    PNP.HeytingFPBinaryBridge.BMDecidableInP innerProdPairedWord := by
  have hbm : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun z => [innerProdPairedWord z]) :=
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp core_innerProdPairedWord
  exact ⟨hbm, bmPolyTimeBool_to_bmDecidableInP hbm⟩

/-! ## Section 4: Complexity Barrier Syntheses (`BGS`, `RR`, `AW`, `V⁰`/`VTC⁰`/`VNC¹`) -/

/-- **Barrier Context Synthesis I (`Three Classical Barriers`, Peano-Free):**
Combines the CGJWX depth-4 (`cgjwx_thm3_depth4_ac0_mod2_ip_lb`) and arbitrary-depth
(`cgjwx_thm31_ip_lb`) `AC⁰ ∘ MOD₂` inner-product lower bounds with the repository's Baker–Gill–Solovay
relativization, Razborov–Rudich natural proofs, and Aaronson–Wigderson algebrization barriers. -/
theorem cgjwx_three_barriers_synthesis :
    (∀ {n : Nat}, 65536 ≤ n → ∀ C : ParityANDORDepth4 (2 * n),
      (∀ z : Cube (2 * n), C.eval z = innerProdCube n z) →
      n ^ 2 ≤ 2 ^ 20 * C.size * (Nat.log2 n) ^ 6) ∧
    (∀ {n k : Nat}, 1 ≤ k → 15 ^ (4 ^ k) ≤ 2 * n → ∀ C : AC0Mod2Circuit (2 * n),
      C.ac0Depth = k → (∀ x : Cube (2 * n), C.eval x = innerProdCube n x) →
      (2 * n) ^ (4 ^ k + 1) ≤ (15 * C.size) ^ (4 ^ k)) ∧
    (((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        (∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ OracleCircuit.Sat A x))) ∧
     ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T)))) ∧
    (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
      ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
          PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
       (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
          PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
      n ≤ P.totalDeg) :=
  ⟨fun hn C hc => cgjwx_thm3_depth4_ac0_mod2_ip_lb hn C hc,
    fun hk hn C hd hc => cgjwx_thm31_ip_lb hk hn C hd hc,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1,
     PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.1⟩,
    PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2⟩

/-- **Barrier Context Synthesis II (`Natural Proofs`, Bounded Arithmetic `V⁰`/`VTC⁰`/`VNC¹`,
and Seven-Way `¬InP satWord` Neutrality, Peano-Free):**
Situates the unconditional CGJWX bent-function lower bound alongside the natural-proofs barrier,
the unconditional `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing contrast, and neutral `¬InP satWord`. -/
theorem cgjwx_natural_proofs_and_witnessing_synthesis :
    (∀ {n k : Nat}, 1 ≤ k → 15 ^ (4 ^ k) ≤ n → ∀ {f : Cube n → Bool}, IsBentFn f →
      ∀ C : AC0Mod2Circuit n, C.ac0Depth = k → (∀ x : Cube n, C.eval x = f x) →
      n ^ (4 ^ k + 1) ≤ (15 * C.size) ^ (4 ^ k)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.s0 (.neg PNP.SecondOrderBoundedArith.phpSigmaB0Form)]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     (∀ lenTerm fBit,
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
          (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨fun {_n _k} hk hn {_f} hf C hd hc => cgjwx_thm31_34_arbitrary_depth_bent_lb hk hn hf C hd hc,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.2.1⟩,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

/-- **Grand Isolated Capstone (`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Packages the full CGJWX chain—depth-4 `Ω(n² / log⁶ n)`, bent-function `Ω(n^{1+4^{-k}})`,
depth-2 `AC⁰[2]` separation (`innerProdAC02Dag`), linear `B_2` and `BinaryMachine` witnesses—
alongside `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, isolating the
`Peano`-consistency assumption strictly to this final capstone theorem. -/
theorem cgjwx_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat}, 65536 ≤ n → ∀ C : ParityANDORDepth4 (2 * n),
      (∀ z : Cube (2 * n), C.eval z = innerProdCube n z) →
      n ^ 2 ≤ 2 ^ 20 * C.size * (Nat.log2 n) ^ 6) ∧
    (∀ {n k : Nat}, 1 ≤ k → 15 ^ (4 ^ k) ≤ n → ∀ {f : Cube n → Bool}, IsBentFn f →
      ∀ C : AC0Mod2Circuit n, C.ac0Depth = k → (∀ x : Cube n, C.eval x = f x) →
      n ^ (4 ^ k + 1) ≤ (15 * C.size) ^ (4 ^ k)) ∧
    (∀ n : Nat,
      (innerProdAC02Dag n).size ≤ 3 * n + 1 ∧
      (innerProdAC02Dag n).depth ≤ 2 ∧
      (∀ z : Cube (2 * n), (innerProdAC02Dag n).eval z = innerProdCube n z)) ∧
    (∀ n : Nat,
      PNP.NearMaxCircuitAndLinearBounds.HasB2Size (innerProdSliceWord n) (2 * n) (2 * n)) ∧
    (PNP.HeytingFPBinaryBridge.BMPolyTimeBoolFn2 innerProdWordList ∧
      PNP.HeytingFPBinaryBridge.BMDecidableInP innerProdPairedWord) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) :=
  ⟨fun hn C hc => cgjwx_thm3_depth4_ac0_mod2_ip_lb hn C hc,
    fun {_n _k} hk hn {_f} hf C hd hc => cgjwx_thm31_34_arbitrary_depth_bent_lb hk hn hf C hd hc,
    fun n => let h := innerProdAC02Dag_spec n; ⟨h.2.1, h.2.2.1, h.2.2.2⟩,
    fun n => innerProdB2Circuit_hasB2Size n,
    innerProd_bmDecidableInP,
    ⟨⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩,
     PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1⟩⟩

end PNP.CGJWXBentDeterministicRestrTheorem
