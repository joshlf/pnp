/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GowersCubeSumF2Core
import PNP.GowersCubeSumFirstMomentCore
import PNP.CGW89BoxNormConstructiveMachine

/-!
# Integer Gowers–Cauchy–Schwarz, `N/4`-Robust Usefulness, and `InBM_P` Constructivity of `P_k`

This module proves the remaining two pillars of the `AKKLR '05` Gowers `U^k` natural property
`akklrGowersProp k`:

1. **Integer Gowers–Cauchy–Schwarz Inequality & Norm Monotonicity (`Section 1`):**
   - Defines the `2^k`-function cube inner product `cubeInner k F` and proves the full integer
     Gowers–Cauchy–Schwarz inequality `(cubeInner k F)^(2^k) ≤ ∏ ω, cubeSum k (F ω)`
     (`gowers_cauchy_schwarz_int`).
   - Proves integer Gowers norm monotonicity `(cubeSum m f)^2 ≤ (2^n)^m · cubeSum (m + 1) f`
     (`cubeSum_sq_le_cubeSum_succ`), `(cubeSum 0 f)^(2^k) ≤ (2^n)^(2^k - (k + 1)) · cubeSum k f`
     (`cubeSum_zero_pow_le_cubeSum`), and the strict variance gap `(cubeSum 1 f)^2 < N · cubeSum 2 f`
     whenever `cubeSum 1 f < N^2` (`cubeSum_one_sq_lt_cubeSum_two`).
2. **Phase Invariance, Correlation Bounds, and `N/4` Robust Usefulness (`Section 2`):**
   - Proves `cubeSum_xor_of_deg_lt`: `cubeSum k (f ⊕ g) = cubeSum k f` for every `g` of
     `𝔽₂`-degree `< k`.
   - Proves integer correlation control (`corrF2_pow_le_cubeSum`):
     `(∑ x, sgnBool (f x) * sgnBool (p x))^(2^k) ≤ N^(2^k - (k + 1)) · cubeSum k f` for every
     degree-`≤ k - 1` polynomial `p`.
   - Derives **robust usefulness**: every truth table `T` within Hamming distance `≤ N / 4`
     (for every `k ≥ 2`, or `< N / 4` for every `k ≥ 1`) of ANY degree-`≤ k - 1` polynomial
     fails `akklrGowersProp k` for all `n ≥ n₀(k)` (`akklrGowersProp_robustUseful`,
     `akklrGowersProp_robustUseful_word`), strictly extending exact Reed–Muller testing to the
     `N / 4` proximity radius.
3. **Unconditional Polynomial-Time `BinaryMachine` Constructivity (`Section 3`):**
   - Compiles the `AKKLR` Gowers `U^k` threshold test `akklrDecide k` into pure unrelativized
     Cobham `PV₁` (`akklrDecider k : PV1Func false 1`) using `addF`, `mulF`, `sumF`, `bitAtF`,
     `leF`, `eqF`, `pow2F`, `NF`, `nF`, and `entF` from `PNP.CGW89BoxNormConstructiveMachine`,
     proving `akklrDecide_inBM_P` and `akklrGowersProp_constructive` for every `k : Nat`.

## References & Prior-Art Credits

- Noga Alon, Tali Kaufman, Michael Krivelevich, Simon Litsyn, and Dana Ron,
  *Testing Reed–Muller Codes*, IEEE Trans. Inform. Theory 51(11):4032–4039,
  2005, `doi:10.1109/TIT.2005.856958`.
- W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11(3):465–588, 2001,
  `doi:10.1007/s00039-001-0332-9`.
- Alexander A. Razborov and Steven Rudich, *Natural Proofs*, J. Comput. System Sci.
  55(1):24–35, 1997, `doi:10.1006/jcss.1997.1494`.
- Emanuele Viola and Avi Wigderson, *Norms, XOR Lemmas, and Lower Bounds for Polynomials and
  Protocols*, Theory Comput. 4(1):137–168, 2008, `doi:10.4086/toc.2008.v004a007`.
- We credit `https://github.com/cslib-community/cslib-frontier`
  (`Computability/MCSP/PolynomialBarrier.lean` exact Reed–Muller `isDeg` test `complexity_isDeg_le`,
  `card_accepting_isDeg`) and `https://github.com/facebookresearch/atlas-lean` (`GowersNorm.lean`).
  Our contribution adds `N/4`-robust usefulness beyond exact degree-`< k` testing and proves
  unconditional `InBM_P` constructivity for `akklrGowersProp k`.
-/

namespace PNP.GowersCorrelationRobustnessCore

open scoped BigOperators
open PNP.ConstructiveKarpLipton hiding Word
open PNP.NaturalProofsBarrier
open PNP.GowersCubeSumF2Core
open PNP.GowersRandomPolyFirstMomentCore
open PNP.GowersCubeSumFirstMomentCore
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding Word
open PNP.BoundedArithmeticCollapseCore
open PNP.HeytingRefutationLattice (encodeWordNZ decodeWordNZ decodeWordNZ_encodeWordNZ)
open PNP.CGW89FourCycleQuasirandomCore (tableExp)
open PNP.CGW89BoxNormConstructiveMachine

/-! ## Section 1: Integer Gowers–Cauchy–Schwarz Inequality & Norm Monotonicity -/

/-- `2^k`-function Gowers cube inner product over `F2Vec n`:
`∑_{x, h} ∏_{ω ∈ {0,1}^k} sgnBool (F ω (x + ω · h))`. -/
def cubeInner (k : Nat) {n : Nat} (F : (Fin k → Bool) → F2Vec n → Bool) : Int :=
  ∑ x : F2Vec n, ∑ h : Fin k → F2Vec n, ∏ ω : Fin k → Bool, sgnBool (F ω (cubeCorner x h ω))

/-- On a constant family `fun _ => f`, `cubeInner k` equals `cubeSum k f`. -/
theorem cubeInner_const (k : Nat) {n : Nat} (f : F2Vec n → Bool) :
    cubeInner k (fun _ => f) = cubeSum k f := rfl

/-- Coordinate-`i` false duplication of a `2^k`-function family `F`. -/
def dupFalse {k n : Nat} (i : Fin k) (F : (Fin k → Bool) → F2Vec n → Bool) :
    (Fin k → Bool) → F2Vec n → Bool :=
  fun ω => F (Function.update ω i false)

/-- Coordinate-`i` true duplication of a `2^k`-function family `F`. -/
def dupTrue {k n : Nat} (i : Fin k) (F : (Fin k → Bool) → F2Vec n → Bool) :
    (Fin k → Bool) → F2Vec n → Bool :=
  fun ω => F (Function.update ω i true)

private theorem cubeInner_perm {k n : Nat} (σ : Fin k ≃ Fin k)
    (F : (Fin k → Bool) → F2Vec n → Bool) :
    cubeInner k (fun ω => F (ω ∘ σ.symm)) = cubeInner k F := by
  unfold cubeInner
  refine Finset.sum_congr rfl fun x _ => ?_
  let eH : (Fin k → F2Vec n) ≃ (Fin k → F2Vec n) :=
    { toFun := fun h => h ∘ σ.symm
      invFun := fun h => h ∘ σ
      left_inv := fun h => by ext j; simp
      right_inv := fun h => by ext j; simp }
  refine Fintype.sum_equiv eH _ _ fun h => ?_
  let eW : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun ω => ω ∘ σ.symm
      invFun := fun ω => ω ∘ σ
      left_inv := fun ω => by ext j; simp
      right_inv := fun ω => by ext j; simp }
  refine Fintype.prod_equiv eW _
    (fun ω' => sgnBool (F ω' (cubeCorner x (eH h) ω'))) fun ω => ?_
  have hcorner : cubeCorner x (eH h) (eW ω) = cubeCorner x h ω := by
    unfold cubeCorner
    congr 1
    exact Fintype.sum_equiv σ.symm _ _ fun j => rfl
  rw [hcorner]
  rfl

private theorem cubeInner_succ_eq_sum_mul {m n : Nat}
    (F : (Fin (m + 1) → Bool) → F2Vec n → Bool) :
    cubeInner (m + 1) F =
      ∑ h' : Fin m → F2Vec n,
        (∑ x : F2Vec n, ∏ ω' : Fin m → Bool,
          sgnBool (F (Fin.cons false ω') (cubeCorner x h' ω'))) *
        (∑ y : F2Vec n, ∏ ω' : Fin m → Bool,
          sgnBool (F (Fin.cons true ω') (cubeCorner y h' ω'))) := by
  unfold cubeInner
  let eH : (Fin (m + 1) → F2Vec n) ≃ F2Vec n × (Fin m → F2Vec n) :=
    { toFun := fun h => (h 0, h ∘ Fin.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun h => by ext i; refine Fin.cases rfl (fun _ => rfl) i
      right_inv := fun ⟨_, _⟩ => by ext <;> simp }
  let eW : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
    { toFun := fun ω => (ω 0, ω ∘ Fin.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun ω => by ext i; refine Fin.cases rfl (fun _ => rfl) i
      right_inv := fun ⟨_, _⟩ => by ext <;> simp }
  have hprod : ∀ (x : F2Vec n) (h₀ : F2Vec n) (h' : Fin m → F2Vec n),
      (∏ ω : Fin (m + 1) → Bool, sgnBool (F ω (cubeCorner x (Fin.cons h₀ h') ω))) =
        (∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons false ω') (cubeCorner x h' ω'))) *
        (∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons true ω') (cubeCorner (x + h₀) h' ω'))) := by
    intro x h₀ h'
    rw [Fintype.prod_equiv eW _ (fun p =>
        sgnBool (F (Fin.cons p.1 p.2) (cubeCorner x (Fin.cons h₀ h') (Fin.cons p.1 p.2))))
      (fun ω => by
        change sgnBool (F ω (cubeCorner x (Fin.cons h₀ h') ω)) =
          sgnBool (F (eW.symm (eW ω)) (cubeCorner x (Fin.cons h₀ h') (eW.symm (eW ω))))
        rw [eW.symm_apply_apply])]
    rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
    have hfalse : ∀ ω' : Fin m → Bool,
        cubeCorner x (Fin.cons h₀ h') (Fin.cons false ω') = cubeCorner x h' ω' := by
      intro ω'
      simp [cubeCorner, Fin.sum_univ_succ]
    have htrue : ∀ ω' : Fin m → Bool,
        cubeCorner x (Fin.cons h₀ h') (Fin.cons true ω') = cubeCorner (x + h₀) h' ω' := by
      intro ω'
      simp [cubeCorner, Fin.sum_univ_succ, add_assoc]
    simp only [hfalse, htrue]
  have hre : (∑ x : F2Vec n, ∑ h : Fin (m + 1) → F2Vec n,
        ∏ ω : Fin (m + 1) → Bool, sgnBool (F ω (cubeCorner x h ω))) =
      ∑ x : F2Vec n, ∑ h₀ : F2Vec n, ∑ h' : Fin m → F2Vec n,
        (∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons false ω') (cubeCorner x h' ω'))) *
        (∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons true ω') (cubeCorner (x + h₀) h' ω'))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_equiv eH _ (fun p => ∏ ω : Fin (m + 1) → Bool,
        sgnBool (F ω (cubeCorner x (Fin.cons p.1 p.2) ω)))
      (fun h => by
        change (∏ ω, sgnBool (F ω (cubeCorner x h ω))) =
          ∏ ω, sgnBool (F ω (cubeCorner x (eH.symm (eH h)) ω))
        rw [eH.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun h' _ => hprod x h₀ h'
  rw [hre]
  calc
    (∑ x : F2Vec n, ∑ h₀ : F2Vec n, ∑ h' : Fin m → F2Vec n,
        (∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons false ω') (cubeCorner x h' ω'))) *
        (∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons true ω') (cubeCorner (x + h₀) h' ω'))))
      = ∑ x : F2Vec n, ∑ h' : Fin m → F2Vec n, ∑ h₀ : F2Vec n,
          (∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons false ω') (cubeCorner x h' ω'))) *
          (∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons true ω') (cubeCorner (x + h₀) h' ω'))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ h' : Fin m → F2Vec n, ∑ x : F2Vec n, ∑ h₀ : F2Vec n,
          (∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons false ω') (cubeCorner x h' ω'))) *
          (∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons true ω') (cubeCorner (x + h₀) h' ω'))) :=
            Finset.sum_comm
    _ = ∑ h' : Fin m → F2Vec n,
          (∑ x : F2Vec n, ∏ ω' : Fin m → Bool,
            sgnBool (F (Fin.cons false ω') (cubeCorner x h' ω'))) *
          (∑ y : F2Vec n, ∏ ω' : Fin m → Bool,
            sgnBool (F (Fin.cons true ω') (cubeCorner y h' ω'))) := by
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.addLeft x) _
          (fun y => ∏ ω' : Fin m → Bool,
            sgnBool (F (Fin.cons (α := fun _ => Bool) true ω') (cubeCorner y h' ω')))
          (fun _ => rfl)

private theorem cubeInner_zero_cauchy_schwarz {m n : Nat}
    (F : (Fin (m + 1) → Bool) → F2Vec n → Bool) :
    (cubeInner (m + 1) F) ^ 2 ≤
      cubeInner (m + 1) (dupFalse 0 F) * cubeInner (m + 1) (dupTrue 0 F) ∧
    0 ≤ cubeInner (m + 1) (dupFalse 0 F) ∧
    0 ≤ cubeInner (m + 1) (dupTrue 0 F) := by
  let A : (Fin m → F2Vec n) → Int := fun h' =>
    ∑ x : F2Vec n, ∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons false ω') (cubeCorner x h' ω'))
  let B : (Fin m → F2Vec n) → Int := fun h' =>
    ∑ y : F2Vec n, ∏ ω' : Fin m → Bool, sgnBool (F (Fin.cons true ω') (cubeCorner y h' ω'))
  have hF : cubeInner (m + 1) F = ∑ h' : Fin m → F2Vec n, A h' * B h' :=
    cubeInner_succ_eq_sum_mul F
  have hupd0 : ∀ b : Bool, ∀ ω' : Fin m → Bool,
      Function.update (Fin.cons (α := fun _ => Bool) b ω') 0 false =
        Fin.cons (α := fun _ => Bool) false ω' := by
    intro b ω'; ext j; refine Fin.cases rfl (fun r => by simp) j
  have hupd1 : ∀ b : Bool, ∀ ω' : Fin m → Bool,
      Function.update (Fin.cons (α := fun _ => Bool) b ω') 0 true =
        Fin.cons (α := fun _ => Bool) true ω' := by
    intro b ω'; ext j; refine Fin.cases rfl (fun r => by simp) j
  have hDF : cubeInner (m + 1) (dupFalse 0 F) = ∑ h' : Fin m → F2Vec n, (A h') ^ 2 := by
    rw [cubeInner_succ_eq_sum_mul (dupFalse 0 F)]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [dupFalse, hupd0, sq]
    rfl
  have hDT : cubeInner (m + 1) (dupTrue 0 F) = ∑ h' : Fin m → F2Vec n, (B h') ^ 2 := by
    rw [cubeInner_succ_eq_sum_mul (dupTrue 0 F)]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [dupTrue, hupd1, sq]
    rfl
  rw [hF, hDF, hDT]
  refine ⟨Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B,
    Finset.sum_nonneg fun _ _ => sq_nonneg _,
    Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

/-- One-step Gowers–Cauchy–Schwarz coordinate symmetrization along any direction `i : Fin k`. -/
theorem cubeInner_sq_le_dup :
    ∀ {k n : Nat} (i : Fin k) (F : (Fin k → Bool) → F2Vec n → Bool),
      (cubeInner k F) ^ 2 ≤ cubeInner k (dupFalse i F) * cubeInner k (dupTrue i F) ∧
      0 ≤ cubeInner k (dupFalse i F) ∧
      0 ≤ cubeInner k (dupTrue i F)
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, n, i, F => by
      let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i
      let G : (Fin (m + 1) → Bool) → F2Vec n → Bool := fun ω => F (ω ∘ σ.symm)
      have hG : cubeInner (m + 1) G = cubeInner (m + 1) F := cubeInner_perm σ F
      have hGfalse : cubeInner (m + 1) (dupFalse 0 G) = cubeInner (m + 1) (dupFalse i F) := by
        have hfn : dupFalse 0 G = fun ω => dupFalse i F (ω ∘ σ.symm) := by
          ext ω x
          simp only [dupFalse, G]
          congr 1
          ext j
          by_cases hj : j = i
          · have hσ : σ.symm i = 0 := by simp [σ]
            simp [Function.update, hj, hσ]
          · have hσ : σ.symm j ≠ 0 := by
              intro h0
              have : j = σ 0 := by rw [← h0, σ.apply_symm_apply]
              simp only [σ, Equiv.swap_apply_left] at this
              exact hj this
            simp [Function.update, hj, hσ]
        rw [hfn]
        exact cubeInner_perm σ (dupFalse i F)
      have hGtrue : cubeInner (m + 1) (dupTrue 0 G) = cubeInner (m + 1) (dupTrue i F) := by
        have hfn : dupTrue 0 G = fun ω => dupTrue i F (ω ∘ σ.symm) := by
          ext ω x
          simp only [dupTrue, G]
          congr 1
          ext j
          by_cases hj : j = i
          · have hσ : σ.symm i = 0 := by simp [σ]
            simp [Function.update, hj, hσ]
          · have hσ : σ.symm j ≠ 0 := by
              intro h0
              have : j = σ 0 := by rw [← h0, σ.apply_symm_apply]
              simp only [σ, Equiv.swap_apply_left] at this
              exact hj this
            simp [Function.update, hj, hσ]
        rw [hfn]
        exact cubeInner_perm σ (dupTrue i F)
      have hcs := cubeInner_zero_cauchy_schwarz G
      rw [hG, hGfalse, hGtrue] at hcs
      exact hcs

private theorem gowers_cs_ind {k n : Nat} :
    ∀ (m : Nat), m ≤ k → ∀ (F : (Fin k → Bool) → F2Vec n → Bool),
      (∀ ω₁ ω₂ : Fin k → Bool, (∀ j : Fin k, j.val < m → ω₁ j = ω₂ j) → F ω₁ = F ω₂) →
      (cubeInner k F) ^ (2 ^ m) ≤
        ∏ σ : Fin m → Bool,
          cubeSum k (F (fun j => if hj : j.val < m then σ ⟨j.val, hj⟩ else false))
  | 0, _, F, hconst => by
      have hFconst : F = fun _ => F (fun _ => false) := by
        ext ω x
        have h := hconst ω (fun _ => false) (fun _ hj => absurd hj (Nat.not_lt_zero _))
        exact congrFun h x
      have hLHS : cubeInner k F = cubeSum k (F (fun _ => false)) := by
        rw [hFconst, cubeInner_const]
      have hRHS : (∏ σ : Fin 0 → Bool,
          cubeSum k (F (fun j => if hj : j.val < 0 then σ ⟨j.val, hj⟩ else false))) =
          cubeSum k (F (fun _ => false)) := by
        rw [Fintype.prod_unique]
        congr 2
      rw [pow_zero, pow_one, hLHS, hRHS]
  | m + 1, hm, F, hconst => by
      let i : Fin k := ⟨m, hm⟩
      have hcs := cubeInner_sq_le_dup i F
      have hDF_const : ∀ ω₁ ω₂ : Fin k → Bool,
          (∀ j : Fin k, j.val < m → ω₁ j = ω₂ j) → dupFalse i F ω₁ = dupFalse i F ω₂ := by
        intro ω₁ ω₂ heq
        refine hconst _ _ fun j hj => ?_
        by_cases hji : j = i
        · subst hji; simp
        · have hjlt : j.val < m := by
            have hne : j.val ≠ m := fun h => hji (Fin.ext h)
            omega
          simp [Function.update, hji, heq j hjlt]
      have hDT_const : ∀ ω₁ ω₂ : Fin k → Bool,
          (∀ j : Fin k, j.val < m → ω₁ j = ω₂ j) → dupTrue i F ω₁ = dupTrue i F ω₂ := by
        intro ω₁ ω₂ heq
        refine hconst _ _ fun j hj => ?_
        by_cases hji : j = i
        · subst hji; simp
        · have hjlt : j.val < m := by
            have hne : j.val ≠ m := fun h => hji (Fin.ext h)
            omega
          simp [Function.update, hji, heq j hjlt]
      have ihF := gowers_cs_ind m (Nat.le_of_succ_le hm) (dupFalse i F) hDF_const
      have ihT := gowers_cs_ind m (Nat.le_of_succ_le hm) (dupTrue i F) hDT_const
      have hpow : (cubeInner k F) ^ (2 ^ (m + 1)) ≤
          (cubeInner k (dupFalse i F)) ^ (2 ^ m) * (cubeInner k (dupTrue i F)) ^ (2 ^ m) := by
        rw [pow_succ', pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (sq_nonneg _) hcs.1 (2 ^ m)
      have hDF_nn : 0 ≤ (cubeInner k (dupFalse i F)) ^ (2 ^ m) := pow_nonneg hcs.2.1 _
      have hDT_nn : 0 ≤ (cubeInner k (dupTrue i F)) ^ (2 ^ m) := pow_nonneg hcs.2.2 _
      have hprod_le :
          (cubeInner k (dupFalse i F)) ^ (2 ^ m) * (cubeInner k (dupTrue i F)) ^ (2 ^ m) ≤
            (∏ σ : Fin m → Bool,
              cubeSum k (dupFalse i F
                (fun j => if hj : j.val < m then σ ⟨j.val, hj⟩ else false))) *
            (∏ σ : Fin m → Bool,
              cubeSum k (dupTrue i F
                (fun j => if hj : j.val < m then σ ⟨j.val, hj⟩ else false))) :=
        mul_le_mul ihF ihT hDT_nn (le_trans hDF_nn ihF)
      let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun σ => (σ (Fin.last m), fun r => σ r.castSucc)
          invFun := fun p => Fin.snoc p.2 p.1
          left_inv := fun σ => by
            ext j
            refine Fin.lastCases (by simp) (fun r => by simp) j
          right_inv := fun ⟨_, _⟩ => by ext <;> simp }
      have hsplit : (∏ σ : Fin (m + 1) → Bool,
            cubeSum k (F (fun j => if hj : j.val < m + 1 then σ ⟨j.val, hj⟩ else false))) =
          (∏ σ : Fin m → Bool,
            cubeSum k (dupFalse i F
              (fun j => if hj : j.val < m then σ ⟨j.val, hj⟩ else false))) *
          (∏ σ : Fin m → Bool,
            cubeSum k (dupTrue i F
              (fun j => if hj : j.val < m then σ ⟨j.val, hj⟩ else false))) := by
        rw [Fintype.prod_equiv e _ (fun p => cubeSum k (F (fun j =>
            if hj : j.val < m + 1 then Fin.snoc (α := fun _ => Bool) p.2 p.1 ⟨j.val, hj⟩
            else false)))
          (fun σ => by
            congr 3
            ext j
            split_ifs with hj
            · exact (congrFun (e.symm_apply_apply σ) ⟨j.val, hj⟩).symm
            · rfl)]
        rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun σ _ => ?_
          congr 2
          ext j
          by_cases hji : j = i
          · rw [hji, Function.update_self]
            have hlt : i.val < m + 1 := Nat.lt_succ_self m
            have hlast : (⟨i.val, hlt⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
            split_ifs
            rw [hlast, Fin.snoc_last]
          · rw [Function.update_of_ne hji]
            have hne : j.val ≠ m := fun h => hji (Fin.ext h)
            split_ifs with hj1 hjm
            · have hcast : (⟨j.val, hj1⟩ : Fin (m + 1)) = (⟨j.val, hjm⟩ : Fin m).castSucc := rfl
              rw [hcast, Fin.snoc_castSucc]
            · omega
            · omega
            · rfl
        · refine Finset.prod_congr rfl fun σ _ => ?_
          congr 2
          ext j
          by_cases hji : j = i
          · rw [hji, Function.update_self]
            have hlt : i.val < m + 1 := Nat.lt_succ_self m
            have hlast : (⟨i.val, hlt⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
            split_ifs
            rw [hlast, Fin.snoc_last]
          · rw [Function.update_of_ne hji]
            have hne : j.val ≠ m := fun h => hji (Fin.ext h)
            split_ifs with hj1 hjm
            · have hcast : (⟨j.val, hj1⟩ : Fin (m + 1)) = (⟨j.val, hjm⟩ : Fin m).castSucc := rfl
              rw [hcast, Fin.snoc_castSucc]
            · omega
            · omega
            · rfl
      rw [hsplit]
      exact le_trans hpow hprod_le

/-- **Integer Gowers–Cauchy–Schwarz Inequality:**
For every `k, n : Nat` and every family `F : (Fin k → Bool) → F2Vec n → Bool`:
`(cubeInner k F) ^ (2 ^ k) ≤ ∏ ω : Fin k → Bool, cubeSum k (F ω)`. -/
theorem gowers_cauchy_schwarz_int (k n : Nat) (F : (Fin k → Bool) → F2Vec n → Bool) :
    (cubeInner k F) ^ (2 ^ k) ≤ ∏ ω : Fin k → Bool, cubeSum k (F ω) := by
  have h := gowers_cs_ind k (le_refl k) F (fun ω₁ ω₂ hω => by
    ext x
    congr 1
    ext j
    exact hω j j.isLt)
  have hcongr : (∏ ω : Fin k → Bool,
      cubeSum k (F (fun j => if hj : j.val < k then ω ⟨j.val, hj⟩ else false))) =
      ∏ ω : Fin k → Bool, cubeSum k (F ω) := by
    refine Finset.prod_congr rfl fun ω _ => ?_
    congr 2
    ext j
    simp [j.isLt]
  rwa [hcongr] at h

/-- **One-Step Integer Gowers Norm Monotonicity:**
`(cubeSum k f) ^ 2 ≤ (2 ^ n) ^ k · cubeSum (k + 1) f` for all `k, n` and `f : F2Vec n → Bool`. -/
theorem cubeSum_sq_le_cubeSum_succ (k n : Nat) (f : F2Vec n → Bool) :
    (cubeSum k f) ^ 2 ≤ (2 ^ n : Int) ^ k * cubeSum (k + 1) f := by
  rw [cubeSum_succ_eq_sum_sq]
  have hcomm : cubeSum k f = ∑ h : Fin k → F2Vec n, (1 : Int) * (∑ x : F2Vec n, cubeProd f x h) := by
    unfold cubeSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => (one_mul _).symm
  rw [hcomm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → F2Vec n))
    (fun _ => (1 : Int)) (fun h => ∑ x : F2Vec n, cubeProd f x h)
  have hones : (∑ _h : Fin k → F2Vec n, (1 : Int) ^ 2) = (2 ^ n : Int) ^ k := by
    simp
  rwa [hones] at hcs

/-- Elementary exponent bound `k + 1 ≤ 2 ^ k` for all `k : Nat`. -/
theorem succ_le_two_pow (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]
      omega

/-- **Multi-Step Integer Gowers Norm Monotonicity (`0 → k`):**
`(cubeSum 0 f) ^ (2 ^ k) ≤ (2 ^ n) ^ (2 ^ k - (k + 1)) · cubeSum k f`. -/
theorem cubeSum_zero_pow_le_cubeSum :
    ∀ (k n : Nat) (f : F2Vec n → Bool),
      (cubeSum 0 f) ^ (2 ^ k) ≤ (2 ^ n : Int) ^ (2 ^ k - (k + 1)) * cubeSum k f
  | 0, _, _ => by simp
  | 1, n, f => by
      simpa using cubeSum_sq_le_cubeSum_succ 0 n f
  | k + 2, n, f => by
      have ih := cubeSum_zero_pow_le_cubeSum (k + 1) n f
      have h1 : k + 2 ≤ 2 ^ (k + 1) := succ_le_two_pow (k + 1)
      have heven : Even (2 ^ (k + 1) : Nat) := by
        rw [pow_succ']
        exact even_two_mul _
      have hsq : ((cubeSum 0 f) ^ (2 ^ (k + 1))) ^ 2 ≤
          ((2 ^ n : Int) ^ (2 ^ (k + 1) - (k + 2)) * cubeSum (k + 1) f) ^ 2 :=
        pow_le_pow_left₀ (heven.pow_nonneg (cubeSum 0 f)) ih 2
      have hstep := cubeSum_sq_le_cubeSum_succ (k + 1) n f
      have hpow_nn : (0 : Int) ≤ (2 ^ n : Int) ^ (2 * (2 ^ (k + 1) - (k + 2))) := by positivity
      have hexp : 2 * (2 ^ (k + 1) - (k + 2)) + (k + 1) = 2 ^ (k + 2) - (k + 3) := by
        rw [Nat.pow_succ 2 (k + 1)]
        omega
      calc
        (cubeSum 0 f) ^ (2 ^ (k + 2))
          = ((cubeSum 0 f) ^ (2 ^ (k + 1))) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ ((2 ^ n : Int) ^ (2 ^ (k + 1) - (k + 2)) * cubeSum (k + 1) f) ^ 2 := hsq
        _ = (2 ^ n : Int) ^ (2 * (2 ^ (k + 1) - (k + 2))) * (cubeSum (k + 1) f) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ (k + 1) - (k + 2)) 2]
        _ ≤ (2 ^ n : Int) ^ (2 * (2 ^ (k + 1) - (k + 2))) *
              ((2 ^ n : Int) ^ (k + 1) * cubeSum (k + 2) f) :=
            mul_le_mul_of_nonneg_left hstep hpow_nn
        _ = (2 ^ n : Int) ^ (2 * (2 ^ (k + 1) - (k + 2)) + (k + 1)) * cubeSum (k + 2) f := by
            rw [← mul_assoc, ← pow_add]
        _ = (2 ^ n : Int) ^ (2 ^ (k + 2) - (k + 2 + 1)) * cubeSum (k + 2) f := by
            rw [hexp]

/-- **Multi-Step Integer Gowers Norm Monotonicity (`2 → m + 2`):**
`(cubeSum 2 f) ^ (2 ^ m) ≤ (2 ^ n) ^ (3 · 2^m - (m + 3)) · cubeSum (m + 2) f`. -/
theorem cubeSum_two_pow_le_cubeSum (m n : Nat) (f : F2Vec n → Bool) :
    (cubeSum 2 f) ^ (2 ^ m) ≤ (2 ^ n : Int) ^ (3 * 2 ^ m - (m + 3)) * cubeSum (m + 2) f := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hge : m + 3 ≤ 3 * 2 ^ m := by
        have h1 := succ_le_two_pow m
        omega
      have hcs2_nn : 0 ≤ cubeSum 2 f := cubeSum_nonneg (by decide) f
      have hsq : ((cubeSum 2 f) ^ (2 ^ m)) ^ 2 ≤
          ((2 ^ n : Int) ^ (3 * 2 ^ m - (m + 3)) * cubeSum (m + 2) f) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hcs2_nn _) ih 2
      have hstep := cubeSum_sq_le_cubeSum_succ (m + 2) n f
      have hpow_nn : (0 : Int) ≤ (2 ^ n : Int) ^ (2 * (3 * 2 ^ m - (m + 3))) := by positivity
      have hexp : 2 * (3 * 2 ^ m - (m + 3)) + (m + 2) = 3 * 2 ^ (m + 1) - (m + 1 + 3) := by
        rw [pow_succ]
        omega
      calc
        (cubeSum 2 f) ^ (2 ^ (m + 1))
          = ((cubeSum 2 f) ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ ((2 ^ n : Int) ^ (3 * 2 ^ m - (m + 3)) * cubeSum (m + 2) f) ^ 2 := hsq
        _ = (2 ^ n : Int) ^ (2 * (3 * 2 ^ m - (m + 3))) * (cubeSum (m + 2) f) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (3 * 2 ^ m - (m + 3)) 2]
        _ ≤ (2 ^ n : Int) ^ (2 * (3 * 2 ^ m - (m + 3))) *
              ((2 ^ n : Int) ^ (m + 2) * cubeSum (m + 3) f) :=
            mul_le_mul_of_nonneg_left hstep hpow_nn
        _ = (2 ^ n : Int) ^ (2 * (3 * 2 ^ m - (m + 3)) + (m + 2)) * cubeSum (m + 3) f := by
            rw [← mul_assoc, ← pow_add]
        _ = (2 ^ n : Int) ^ (3 * 2 ^ (m + 1) - (m + 1 + 3)) * cubeSum (m + 1 + 2) f := by
            rw [hexp]

private def slice1CubeSum {n : Nat} (f : F2Vec n → Bool) (h : Fin 1 → F2Vec n) : Int :=
  ∑ x : F2Vec n, cubeProd f x h

/-- **Strict Variance Gap (`1 → 2`):**
Whenever `cubeSum 1 f < (2 ^ n) ^ 2` (i.e., `f` is non-constant), the Cauchy–Schwarz inequality
between `cubeSum 1 f` and `cubeSum 2 f` is strict: `(cubeSum 1 f) ^ 2 < (2 ^ n) · cubeSum 2 f`. -/
theorem cubeSum_one_sq_lt_cubeSum_two {n : Nat} {f : F2Vec n → Bool}
    (hlt : cubeSum 1 f < (2 ^ n : Int) ^ 2) :
    (cubeSum 1 f) ^ 2 < (2 ^ n : Int) * cubeSum 2 f := by
  have hS : (∑ h : Fin 1 → F2Vec n, slice1CubeSum f h) = cubeSum 1 f := by
    unfold slice1CubeSum cubeSum
    exact Finset.sum_comm
  have hSSq : (∑ h : Fin 1 → F2Vec n, (slice1CubeSum f h) ^ 2) = cubeSum 2 f :=
    (cubeSum_succ_eq_sum_sq 1 f).symm
  have hvar : (∑ h : Fin 1 → F2Vec n, ((2 ^ n : Int) * slice1CubeSum f h - cubeSum 1 f) ^ 2) =
      (2 ^ n : Int) * ((2 ^ n : Int) * cubeSum 2 f - (cubeSum 1 f) ^ 2) := by
    have hexp : ∀ h : Fin 1 → F2Vec n,
        ((2 ^ n : Int) * slice1CubeSum f h - cubeSum 1 f) ^ 2 =
          ((2 ^ n : Int) ^ 2 * (slice1CubeSum f h) ^ 2 -
            2 * (2 ^ n : Int) * cubeSum 1 f * slice1CubeSum f h) +
            (cubeSum 1 f) ^ 2 := fun h => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum (s := Finset.univ) (f := fun h => (slice1CubeSum f h) ^ 2)]
    rw [← Finset.mul_sum (s := Finset.univ) (f := slice1CubeSum f)]
    rw [hS, hSSq]
    have hconst : (∑ _h : Fin 1 → F2Vec n, (cubeSum 1 f) ^ 2) =
        (2 ^ n : Int) * (cubeSum 1 f) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, card_f2Vec_tuple, pow_one, nsmul_eq_mul]
      push_cast
      ring
    rw [hconst]
    ring
  have hG0 : slice1CubeSum f (fun _ => 0) = (2 ^ n : Int) := by
    have hpt : ∀ x : F2Vec n, cubeProd f x (fun _ => 0) = 1 := fun x =>
      cubeProd_eq_one_of_not_isLinIndepF2 f x (fun hlin => by
        have h0 : (∑ i : Fin 1, (1 : ZMod 2) • (0 : F2Vec n)) = 0 := by simp
        exact absurd (congrFun (hlin (fun _ => 1) h0) 0) (by decide))
    unfold slice1CubeSum
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    simp
  have hsingle : ((2 ^ n : Int) * slice1CubeSum f (fun _ => 0) - cubeSum 1 f) ^ 2 ≤
      ∑ h : Fin 1 → F2Vec n, ((2 ^ n : Int) * slice1CubeSum f h - cubeSum 1 f) ^ 2 :=
    Finset.single_le_sum
      (f := fun h : Fin 1 → F2Vec n => ((2 ^ n : Int) * slice1CubeSum f h - cubeSum 1 f) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun _ : Fin 1 => (0 : F2Vec n)))
  have hG0' : (2 ^ n : Int) * slice1CubeSum f (fun _ => 0) = (2 ^ n : Int) ^ 2 := by rw [hG0, sq]
  rw [hG0', hvar] at hsingle
  have hdiff_pos : (0 : Int) < ((2 ^ n : Int) ^ 2 - cubeSum 1 f) ^ 2 :=
    sq_pos_of_ne_zero (by omega)
  have hprod_pos : (0 : Int) < (2 ^ n : Int) * ((2 ^ n : Int) * cubeSum 2 f - (cubeSum 1 f) ^ 2) :=
    lt_of_lt_of_le hdiff_pos hsingle
  have hNpos : (0 : Int) < (2 ^ n : Int) := by positivity
  have hsub_pos : 0 < (2 ^ n : Int) * cubeSum 2 f - (cubeSum 1 f) ^ 2 :=
    (mul_pos_iff_of_pos_left hNpos).mp hprod_pos
  omega

/-! ## Section 2: Phase Invariance, Correlation Bounds, and `N/4` Robust Usefulness -/

/-- Exact multiplicative factorization of `cubeProd` under pointwise Boolean `xor`. -/
theorem cubeProd_xor {k n : Nat} (f g : F2Vec n → Bool) (x : F2Vec n)
    (h : Fin k → F2Vec n) :
    cubeProd (fun y => xor (f y) (g y)) x h = cubeProd f x h * cubeProd g x h := by
  unfold cubeProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => sgnBool_xor _ _

/-- **Phase Invariance Under Degree `< k`:**
XORing any function `f` with a Boolean function `g` of `𝔽₂`-degree `< k` leaves `cubeSum k`
strictly unchanged: `cubeSum k (f ⊕ g) = cubeSum k f`. -/
theorem cubeSum_xor_of_deg_lt {k : Nat} (hk : 1 ≤ k) {n : Nat} (f g : F2Vec n → Bool)
    (hdeg : (polyOfF2Fn g).degree < k) :
    cubeSum k (fun y => xor (f y) (g y)) = cubeSum k f := by
  have hmax : cubeSum k g = (2 ^ n : Int) ^ (k + 1) := (cubeSum_eq_max_iff_deg_lt hk g).mpr hdeg
  have hall : ∀ x h, cubeProd g x h = 1 :=
    (cubeSum_eq_max_iff_forall_cubeProd_eq_one k g).mp hmax
  unfold cubeSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
  rw [cubeProd_xor, hall x h, mul_one]

/-- Integer inner-product correlation `∑_{x ∈ 𝔽₂ⁿ} sgnBool (f x) · sgnBool (g x)`. -/
def corrF2 {n : Nat} (f g : F2Vec n → Bool) : Int :=
  ∑ x : F2Vec n, sgnBool (f x) * sgnBool (g x)

/-- `corrF2 f g` equals `cubeSum 0 (f ⊕ g)`. -/
theorem corrF2_eq_cubeSum_zero {n : Nat} (f g : F2Vec n → Bool) :
    corrF2 f g = cubeSum 0 (fun y => xor (f y) (g y)) := by
  unfold corrF2 cubeSum cubeProd
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_unique, Fintype.prod_unique]
  simp [cubeCorner, sgnBool_xor]

/-- **Integer Correlation Control by `cubeSum k`:**
For every `k ≥ 1`, every `f : F2Vec n → Bool`, and every `g` of `𝔽₂`-degree `< k`:
`(corrF2 f g) ^ (2 ^ k) ≤ (2 ^ n) ^ (2 ^ k - (k + 1)) · cubeSum k f`. -/
theorem corrF2_pow_le_cubeSum_of_deg_lt {k : Nat} (hk : 1 ≤ k) {n : Nat}
    (f g : F2Vec n → Bool) (hdeg : (polyOfF2Fn g).degree < k) :
    (corrF2 f g) ^ (2 ^ k) ≤ (2 ^ n : Int) ^ (2 ^ k - (k + 1)) * cubeSum k f := by
  rw [corrF2_eq_cubeSum_zero, ← cubeSum_xor_of_deg_lt hk f g hdeg]
  exact cubeSum_zero_pow_le_cubeSum k n (fun y => xor (f y) (g y))

/-- **Integer Correlation Control Against `RM(k - 1, n)`:**
For every `k ≥ 1`, `f : F2Vec n → Bool`, and `p : RMPoly (k - 1) n`:
`(corrF2 f p.evalFn) ^ (2 ^ k) ≤ (2 ^ n) ^ (2 ^ k - (k + 1)) · cubeSum k f`. -/
theorem corrF2_pow_le_cubeSum {k : Nat} (hk : 1 ≤ k) {n : Nat}
    (f : F2Vec n → Bool) (p : RMPoly (k - 1) n) :
    (corrF2 f p.evalFn) ^ (2 ^ k) ≤ (2 ^ n : Int) ^ (2 ^ k - (k + 1)) * cubeSum k f := by
  refine corrF2_pow_le_cubeSum_of_deg_lt hk f p.evalFn ?_
  rw [polyOfF2Fn_rmPoly]
  have hle := p.degree_le
  omega

/-- Hamming distance `|{x ∈ 𝔽₂ⁿ : f x ≠ g x}|` between two Boolean functions. -/
def hammingDistF2 {n : Nat} (f g : F2Vec n → Bool) : Nat :=
  (Finset.univ.filter (fun x : F2Vec n => f x ≠ g x)).card

/-- Exact relation between correlation and Hamming distance:
`corrF2 f g = 2^n - 2 · hammingDistF2 f g`. -/
theorem corrF2_eq_sub_two_mul_hammingDist {n : Nat} (f g : F2Vec n → Bool) :
    corrF2 f g = (2 ^ n : Int) - 2 * (hammingDistF2 f g : Int) := by
  unfold corrF2 hammingDistF2
  have hterm : ∀ x : F2Vec n,
      sgnBool (f x) * sgnBool (g x) = 1 - 2 * (if f x ≠ g x then (1 : Int) else 0) := by
    intro x
    cases hfx : f x <;> cases hgx : g x <;> simp [sgnBool]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have h1 : (∑ _x : F2Vec n, (1 : Int)) = (2 ^ n : Int) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp
  have h2 : (∑ x : F2Vec n, 2 * (if f x ≠ g x then (1 : Int) else 0)) =
      2 * ((Finset.univ.filter (fun x : F2Vec n => f x ≠ g x)).card : Int) := by
    rw [← Finset.mul_sum (s := Finset.univ) (f := fun x : F2Vec n => if f x ≠ g x then (1 : Int) else 0)]
    congr 1
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [h1, h2]

/-- Strict `< N / 4` Hamming-distance rejection for all `k ≥ 1`:
any function strictly closer than `N / 4` (or `> 3 N / 4` far, i.e., `2 · |corr| > N`) to a
degree-`< k` function fails `gowersRawThresholdFn k n`. -/
theorem gowersRawThresholdFn_false_of_two_mul_abs_corr_gt {k : Nat} (hk : 1 ≤ k) {n : Nat}
    (f g : F2Vec n → Bool) (hdeg : (polyOfF2Fn g).degree < k)
    (hcorr : (2 ^ n : Int) < 2 * |corrF2 f g|) :
    gowersRawThresholdFn k n f = false := by
  have hcs := corrF2_pow_le_cubeSum_of_deg_lt hk f g hdeg
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow_lt : (2 ^ n : Int) ^ (2 ^ k) < (2 * |corrF2 f g|) ^ (2 ^ k) := by
    have hNnn : (0 : Int) ≤ (2 ^ n : Int) := by positivity
    exact pow_lt_pow_left₀ hcorr hNnn (by omega)
  have heven : 2 ∣ 2 ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ]
    exact dvd_mul_left 2 _
  have habs_pow : |corrF2 f g| ^ (2 ^ k) = (corrF2 f g) ^ (2 ^ k) := by
    obtain ⟨t, ht⟩ := heven
    rw [ht, pow_mul, pow_mul, sq_abs]
  rw [mul_pow, habs_pow] at hpow_lt
  have hexp : 2 ^ k - (k + 1) + (k + 1) = 2 ^ k := by
    have := succ_le_two_pow k
    omega
  have hNpos : (0 : Int) < (2 ^ n : Int) ^ (2 ^ k - (k + 1)) := by positivity
  have hchain : (2 ^ n : Int) ^ (2 ^ k - (k + 1)) * (2 ^ n : Int) ^ (k + 1) <
      (2 ^ n : Int) ^ (2 ^ k - (k + 1)) * ((2 ^ (2 ^ k) : Int) * cubeSum k f) := by
    calc
      (2 ^ n : Int) ^ (2 ^ k - (k + 1)) * (2 ^ n : Int) ^ (k + 1)
        = (2 ^ n : Int) ^ (2 ^ k) := by rw [← pow_add, hexp]
      _ < (2 ^ (2 ^ k) : Int) * (corrF2 f g) ^ (2 ^ k) := hpow_lt
      _ ≤ (2 ^ (2 ^ k) : Int) * ((2 ^ n : Int) ^ (2 ^ k - (k + 1)) * cubeSum k f) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (2 ^ n : Int) ^ (2 ^ k - (k + 1)) * ((2 ^ (2 ^ k) : Int) * cubeSum k f) := by ring
  have hstrict : (2 ^ n : Int) ^ (k + 1) < (2 ^ (2 ^ k) : Int) * cubeSum k f :=
    lt_of_mul_lt_mul_left hchain (le_of_lt hNpos)
  simp only [gowersRawThresholdFn, decide_eq_false_iff_not, not_le]
  exact hstrict

/-- **Strict `N / 4` Robust Rejection (`k ≥ 1`):**
Every function `f` with `4 · hammingDistF2 f g < 2 ^ n` for some `deg(g) < k` fails
`gowersRawThresholdFn k n`. -/
theorem gowersRawThresholdFn_false_of_lt_quarter {k : Nat} (hk : 1 ≤ k) {n : Nat}
    (f g : F2Vec n → Bool) (hdeg : (polyOfF2Fn g).degree < k)
    (hdist : 4 * hammingDistF2 f g < 2 ^ n) :
    gowersRawThresholdFn k n f = false := by
  refine gowersRawThresholdFn_false_of_two_mul_abs_corr_gt hk f g hdeg ?_
  rw [corrF2_eq_sub_two_mul_hammingDist]
  have hd : (4 : Int) * (hammingDistF2 f g : Int) < (2 ^ n : Int) := by exact_mod_cast hdist
  have hpos : 0 ≤ (2 ^ n : Int) - 2 * (hammingDistF2 f g : Int) := by omega
  rw [abs_of_nonneg hpos]
  omega

/-- **Inclusive `N / 4` Robust Rejection (`k ≥ 2`):**
For EVERY `k ≥ 2`, even at the exact boundary `4 · hammingDistF2 f g ≤ 2 ^ n` (or
`2 · |corrF2 f g| ≥ 2 ^ n`), `f` fails `gowersRawThresholdFn k n` strictly! -/
theorem gowersRawThresholdFn_false_of_two_mul_abs_corr_ge {k : Nat} (hk : 2 ≤ k) {n : Nat}
    (f g : F2Vec n → Bool) (hdeg : (polyOfF2Fn g).degree < k)
    (hcorr : (2 ^ n : Int) ≤ 2 * |corrF2 f g|) :
    gowersRawThresholdFn k n f = false := by
  let φ : F2Vec n → Bool := fun y => xor (f y) (g y)
  have hcs_eq : cubeSum k φ = cubeSum k f := cubeSum_xor_of_deg_lt (by omega) f g hdeg
  have h1_eq : cubeSum 1 φ = (corrF2 f g) ^ 2 := by
    have hstep := cubeSum_succ_eq_sum_sq 0 φ
    have h0 : cubeSum 0 φ = corrF2 f g := (corrF2_eq_cubeSum_zero f g).symm
    have hprod0 : (∑ h : Fin 0 → F2Vec n, (∑ x : F2Vec n, cubeProd φ x h) ^ 2) =
        (cubeSum 0 φ) ^ 2 := by
      rw [Fintype.sum_unique]
      congr 1
      unfold cubeSum
      simp only [Fintype.sum_unique]
    rw [hstep, hprod0, h0]
  have h1_ge : (2 ^ n : Int) ^ 2 ≤ 4 * cubeSum 1 φ := by
    have hsq : (2 ^ n : Int) ^ 2 ≤ (2 * |corrF2 f g|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcorr 2
    rw [mul_pow, sq_abs] at hsq
    simpa [h1_eq] using hsq
  have h1_le : cubeSum 1 φ ≤ (2 ^ n : Int) ^ 2 := cubeSum_le_max 1 φ
  have h2_strict : (2 ^ n : Int) ^ 3 < 16 * cubeSum 2 φ := by
    by_cases heq : cubeSum 1 φ = (2 ^ n : Int) ^ 2
    · have hmono := cubeSum_sq_le_cubeSum_succ 1 n φ
      rw [heq, pow_one] at hmono
      have hNpos : (0 : Int) < (2 ^ n : Int) := by positivity
      have hcub : ((2 ^ n : Int) ^ 2) ^ 2 = (2 ^ n : Int) * (2 ^ n : Int) ^ 3 := by ring
      rw [hcub] at hmono
      have hle2 : (2 ^ n : Int) ^ 3 ≤ cubeSum 2 φ := le_of_mul_le_mul_left hmono hNpos
      have hN3pos : (0 : Int) < (2 ^ n : Int) ^ 3 := by positivity
      nlinarith
    · have hlt1 : cubeSum 1 φ < (2 ^ n : Int) ^ 2 := lt_of_le_of_ne h1_le heq
      have hvar := cubeSum_one_sq_lt_cubeSum_two hlt1
      have hsq_ge : (2 ^ n : Int) ^ 4 ≤ 16 * (cubeSum 1 φ) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) h1_ge 2
        rw [mul_pow, ← pow_mul] at h
        simpa using h
      have hNpow4 : (2 ^ n : Int) ^ 4 = (2 ^ n : Int) * (2 ^ n : Int) ^ 3 := by ring
      have hlt_mul : (2 ^ n : Int) * (2 ^ n : Int) ^ 3 < (2 ^ n : Int) * (16 * cubeSum 2 φ) := by
        calc
          (2 ^ n : Int) * (2 ^ n : Int) ^ 3 = (2 ^ n : Int) ^ 4 := hNpow4.symm
          _ ≤ 16 * (cubeSum 1 φ) ^ 2 := hsq_ge
          _ < 16 * ((2 ^ n : Int) * cubeSum 2 φ) := by nlinarith
          _ = (2 ^ n : Int) * (16 * cubeSum 2 φ) := by ring
      exact lt_of_mul_lt_mul_left hlt_mul (by positivity)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h2_to_k := cubeSum_two_pow_le_cubeSum m n φ
  have hpow_strict : ((2 ^ n : Int) ^ 3) ^ (2 ^ m) < (16 * cubeSum 2 φ) ^ (2 ^ m) :=
    pow_lt_pow_left₀ h2_strict (by positivity) (Nat.ne_of_gt Nat.one_le_two_pow)
  have h16 : (16 : Int) ^ (2 ^ m) = (2 ^ (2 ^ (m + 2)) : Int) := by
    have h4 : (16 : Int) = 2 ^ 4 := by norm_num
    rw [h4, ← pow_mul, show 4 * 2 ^ m = 2 ^ (m + 2) by rw [pow_add]; ring]
  have hexp : 3 * 2 ^ m - (m + 3) + (m + 3) = 3 * 2 ^ m := by
    have h1 := succ_le_two_pow m
    omega
  have hNpos : (0 : Int) < (2 ^ n : Int) ^ (3 * 2 ^ m - (m + 3)) := by positivity
  have hchain : (2 ^ n : Int) ^ (3 * 2 ^ m - (m + 3)) * (2 ^ n : Int) ^ (m + 3) <
      (2 ^ n : Int) ^ (3 * 2 ^ m - (m + 3)) * ((2 ^ (2 ^ (m + 2)) : Int) * cubeSum (m + 2) φ) := by
    calc
      (2 ^ n : Int) ^ (3 * 2 ^ m - (m + 3)) * (2 ^ n : Int) ^ (m + 3)
        = (2 ^ n : Int) ^ (3 * 2 ^ m) := by rw [← pow_add, hexp]
      _ = ((2 ^ n : Int) ^ 3) ^ (2 ^ m) := by rw [pow_mul (2 ^ n : Int) 3 (2 ^ m)]
      _ < (16 * cubeSum 2 φ) ^ (2 ^ m) := hpow_strict
      _ = (2 ^ (2 ^ (m + 2)) : Int) * (cubeSum 2 φ) ^ (2 ^ m) := by rw [mul_pow, h16]
      _ ≤ (2 ^ (2 ^ (m + 2)) : Int) *
            ((2 ^ n : Int) ^ (3 * 2 ^ m - (m + 3)) * cubeSum (m + 2) φ) :=
          mul_le_mul_of_nonneg_left h2_to_k (by positivity)
      _ = (2 ^ n : Int) ^ (3 * 2 ^ m - (m + 3)) *
            ((2 ^ (2 ^ (m + 2)) : Int) * cubeSum (m + 2) φ) := by ring
  have hstrict : (2 ^ n : Int) ^ (m + 3) < (2 ^ (2 ^ (m + 2)) : Int) * cubeSum (m + 2) φ :=
    lt_of_mul_lt_mul_left hchain (le_of_lt hNpos)
  simp only [gowersRawThresholdFn, decide_eq_false_iff_not, not_le]
  rw [show m + 2 + 1 = m + 3 by omega, ← hcs_eq]
  exact hstrict

/-- **Inclusive `N / 4` Robust Rejection (`k ≥ 2`):**
For every `k ≥ 2`, EVERY Boolean function `f` within Hamming distance `≤ N / 4`
(`4 · hammingDistF2 f g ≤ 2 ^ n`) of some degree-`< k` function `g` fails
`gowersRawThresholdFn k n`. -/
theorem gowersRawThresholdFn_false_of_le_quarter {k : Nat} (hk : 2 ≤ k) {n : Nat}
    (f g : F2Vec n → Bool) (hdeg : (polyOfF2Fn g).degree < k)
    (hdist : 4 * hammingDistF2 f g ≤ 2 ^ n) :
    gowersRawThresholdFn k n f = false := by
  refine gowersRawThresholdFn_false_of_two_mul_abs_corr_ge hk f g hdeg ?_
  rw [corrF2_eq_sub_two_mul_hammingDist]
  have hd : (4 : Int) * (hammingDistF2 f g : Int) ≤ (2 ^ n : Int) := by exact_mod_cast hdist
  have hpos : 0 ≤ (2 ^ n : Int) - 2 * (hammingDistF2 f g : Int) := by omega
  rw [abs_of_nonneg hpos]
  omega

/-- **Robust Usefulness (`RobustUsefulAgainstDegLt`):**
From some slice threshold `n₀` onward, `P` rejects every `2^n`-bit truth table `T` whose
Hamming distance to some polynomial in `RM(k - 1, n)` satisfies `dist · den ≤ num · 2^n`. -/
def RobustUsefulAgainstDegLt (P : TruthTableProperty) (k num den : Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n →
    (∃ p : RMPoly (k - 1) n, hammingDistF2 (tableToF2Fn n T) p.evalFn * den ≤ num * 2 ^ n) →
      P n T = false

/-- **Unconditional `N / 4`-Robust Usefulness of `akklrGowersProp k` (`k ≥ 2`):**
For every `k ≥ 2`, `akklrGowersProp k` is `N / 4`-robustly useful against `RM(k - 1, n)` from
slice `n₀(k) = 2^k + k + 1` onward. -/
theorem akklrGowersProp_robustUseful {k : Nat} (hk : 2 ≤ k) :
    RobustUsefulAgainstDegLt (akklrGowersProp k) k 1 4 := by
  refine ⟨akklrThresholdN0 k, fun n hn T _ ⟨p, hp⟩ => ?_⟩
  rw [akklrGowersProp_eq_raw_of_le hn]
  simp only [gowersRawProp]
  refine gowersRawThresholdFn_false_of_le_quarter hk (tableToF2Fn n T) p.evalFn ?_ (by omega)
  rw [polyOfF2Fn_rmPoly]
  have hle := p.degree_le
  omega

/-- Exact word-level Hamming distance between two truth tables `T, U : Word`. -/
def hammingDistWord (T U : Word) : Nat :=
  (List.zipWith bne T U).count true

private theorem wordPos_getElem_self :
    ∀ (ws : List Word), ws.Nodup → ∀ (i : Nat) (hi : i < ws.length),
      wordPos ws (ws[i]'hi) = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: tl, hnd, 0, _ => by simp [wordPos]
  | a :: tl, hnd, j + 1, hi => by
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have hne : tl[j]'hj ≠ a := fun h => ha (h ▸ List.getElem_mem hj)
      simp only [List.getElem_cons_succ, wordPos, hne, ↓reduceIte]
      exact congrArg Nat.succ (wordPos_getElem_self tl htl j hj)

private theorem wordPos_lt_length_of_mem :
    ∀ (ws : List Word) (z : Word), z ∈ ws → wordPos ws z < ws.length
  | [], _, h => absurd h (by simp)
  | a :: tl, z, h => by
      simp only [List.mem_cons] at h
      simp only [wordPos, List.length_cons]
      by_cases heq : z = a
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        exact Nat.succ_lt_succ (wordPos_lt_length_of_mem tl z (h.resolve_left heq))

private theorem wordIndex_lt_two_pow {n : Nat} {w : Word} (hw : w.length = n) :
    wordIndex n w < 2 ^ n := by
  have hmem : w ∈ wordsOfLen n := (mem_wordsOfLen_iff n w).mpr hw
  have hlt := wordPos_lt_length_of_mem (wordsOfLen n) w hmem
  unfold wordIndex
  rwa [wordsOfLen_length] at hlt

private noncomputable def f2VecEquivFin (n : Nat) : Fin (2 ^ n) ≃ F2Vec n where
  toFun i := wordToF2Vec n ((wordsOfLen n).getD i.val [])
  invFun x := ⟨wordIndex n (f2VecToWord x), wordIndex_lt_two_pow (f2VecToWord_length x)⟩
  left_inv i := by
    let ws := wordsOfLen n
    have hi : i.val < ws.length := by simp [ws]
    have hget : ws.getD i.val [] = ws[i.val]'hi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hlen : (ws[i.val]'hi).length = n :=
      (mem_wordsOfLen_iff n _).mp (List.getElem_mem hi)
    ext
    dsimp only
    rw [show (wordsOfLen n).getD i.val [] = ws[i.val]'hi from hget,
      f2VecToWord_wordToF2Vec hlen]
    exact wordPos_getElem_self ws (wordsOfLen_nodup n) i.val hi
  right_inv x := by
    dsimp only
    have hmem : f2VecToWord x ∈ wordsOfLen n :=
      (mem_wordsOfLen_iff n _).mpr (f2VecToWord_length x)
    have hget : ∀ (ws : List Word) (z : Word), z ∈ ws →
        ws.getD (wordPos ws z) [] = z := by
      intro ws z hz
      induction ws with
      | nil => cases hz
      | cons a tl ih =>
          by_cases heq : z = a
          · subst heq; simp [wordPos]
          · have htl := (List.mem_cons.mp hz).resolve_left heq
            have hpos : wordPos (a :: tl) z = wordPos tl z + 1 := by
              simp only [wordPos, heq, ↓reduceIte]
            rw [hpos, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
              ← List.getD_eq_getElem?_getD]
            exact ih htl
    have hget_eq : (wordsOfLen n).getD (wordIndex n (f2VecToWord x)) [] = f2VecToWord x :=
      hget (wordsOfLen n) (f2VecToWord x) hmem
    rw [hget_eq, wordToF2Vec_f2VecToWord]

private theorem tableToF2Fn_f2VecEquivFin {n : Nat} {T : Word} (hT : T.length = 2 ^ n)
    (i : Fin (2 ^ n)) :
    tableToF2Fn n T (f2VecEquivFin n i) = T[i.val]'(by omega) := by
  let ws := wordsOfLen n
  have hi : i.val < ws.length := by simp [ws]
  have hget : ws.getD i.val [] = ws[i.val]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hlen : (ws[i.val]'hi).length = n :=
    (mem_wordsOfLen_iff n _).mp (List.getElem_mem hi)
  have hpos : wordIndex n (ws[i.val]'hi) = i.val :=
    wordPos_getElem_self ws (wordsOfLen_nodup n) i.val hi
  simp only [tableToF2Fn, f2VecEquivFin, Equiv.coe_fn_mk,
    show (wordsOfLen n).getD i.val [] = ws[i.val]'hi from hget,
    f2VecToWord_wordToF2Vec hlen, evalTable, hlen, ↓reduceIte, hpos,
    PNP.OracleCircuit.lookup, List.getElem?_eq_getElem (by omega : i.val < T.length),
    Option.getD_some]

/-- Word-level Hamming distance agrees with `hammingDistF2` on `2^n`-bit truth tables. -/
theorem hammingDistWord_eq_hammingDistF2 {n : Nat} {T U : Word}
    (hT : T.length = 2 ^ n) (hU : U.length = 2 ^ n) :
    hammingDistWord T U = hammingDistF2 (tableToF2Fn n T) (tableToF2Fn n U) := by
  have hzip_len : (List.zipWith bne T U).length = 2 ^ n := by
    simp [hT, hU]
  have hcount : hammingDistWord T U =
      (Finset.univ.filter (fun i : Fin (2 ^ n) =>
        (T[i.val]'(by omega)) != (U[i.val]'(by omega)))).card := by
    unfold hammingDistWord
    rw [List.count_eq_length_filter]
    have hzip_eq : List.zipWith bne T U =
        (List.finRange (2 ^ n)).map (fun i : Fin (2 ^ n) =>
          (T[i.val]'(by omega)) != (U[i.val]'(by omega))) := by
      refine List.ext_getElem (by simp [hzip_len]) fun i hi1 hi2 => ?_
      simp
    rw [hzip_eq, List.filter_map]
    have hfilt_len : (((List.finRange (2 ^ n)).filter (fun i : Fin (2 ^ n) =>
        ((fun i : Fin (2 ^ n) => (T[i.val]'(by omega)) != (U[i.val]'(by omega))) i == true))).map
        (fun i : Fin (2 ^ n) => (T[i.val]'(by omega)) != (U[i.val]'(by omega)))).length =
        (Finset.univ.filter (fun i : Fin (2 ^ n) =>
          (T[i.val]'(by omega)) != (U[i.val]'(by omega)))).card := by
      rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1
      ext i
      simp
    simpa [Function.comp_def] using hfilt_len
  rw [hcount]
  unfold hammingDistF2
  let e := f2VecEquivFin n
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [tableToF2Fn_f2VecEquivFin hT i, tableToF2Fn_f2VecEquivFin hU i]
    simpa [bne] using hi.2
  · intro i₁ _ i₂ _ heq
    exact e.injective heq
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hx' : tableToF2Fn n T (e (e.symm x)) ≠ tableToF2Fn n U (e (e.symm x)) := by
      simpa [e.apply_symm_apply] using hx.2
    rw [tableToF2Fn_f2VecEquivFin hT, tableToF2Fn_f2VecEquivFin hU] at hx'
    simpa [bne] using hx'

/-- Word-level `N / 4`-robust usefulness of `akklrGowersProp k` (`k ≥ 2`). -/
theorem akklrGowersProp_robustUseful_word {k : Nat} (hk : 2 ≤ k) :
    ∀ n ≥ akklrThresholdN0 k, ∀ T : Word, T.length = 2 ^ n →
      (∃ p : RMPoly (k - 1) n, hammingDistWord T (f2FnToTable n p.evalFn) * 4 ≤ 2 ^ n) →
        akklrGowersProp k n T = false := by
  intro n hn T hT ⟨p, hp⟩
  rw [hammingDistWord_eq_hammingDistF2 hT (f2FnToTable_length n p.evalFn),
    tableToF2Fn_f2FnToTable] at hp
  rw [akklrGowersProp_eq_raw_of_le hn]
  simp only [gowersRawProp]
  refine gowersRawThresholdFn_false_of_le_quarter hk (tableToF2Fn n T) p.evalFn ?_ (by omega)
  rw [polyOfF2Fn_rmPoly]
  have hle := p.degree_le
  omega

/-! ## Section 3: Unconditional `InBM_P` Constructivity of `akklrGowersProp k` -/

private theorem testBit_eq_decide_div_mod (x : Nat) :
    ∀ i : Nat, x.testBit i = decide (x / 2 ^ i % 2 = 1)
  | 0 => by simp [Nat.testBit_zero]
  | i + 1 => by
      rw [Nat.testBit_succ, testBit_eq_decide_div_mod (x / 2) i, Nat.pow_succ',
        ← Nat.div_div_eq_div_mul]

private theorem wordIndex_cons {n : Nat} (b : Bool) {w : Word} (hw : w.length = n) :
    wordIndex (n + 1) (b :: w) = (if b then 2 ^ n else 0) + wordIndex n w := by
  have h := PNP.CGW89FourCycleQuasirandomCore.wordIndex_append (m₁ := 1) (m₂ := n)
    (x := [b]) (y := w) rfl hw
  rw [show 1 + n = n + 1 by omega] at h
  change wordIndex (n + 1) (b :: w) = wordIndex 1 [b] * 2 ^ n + wordIndex n w at h
  rw [h]
  cases b
  · have h0 : wordIndex 1 [false] = 0 := by decide
    rw [h0]; simp
  · have h1 : wordIndex 1 [true] = 1 := by decide
    rw [h1]; simp

private theorem f2VecToWord_succ {n : Nat} (x : F2Vec (n + 1)) :
    f2VecToWord x = zmod2ToBool (x 0) :: f2VecToWord (x ∘ Fin.succ) := by
  simp only [f2VecToWord, List.ofFn_succ, Function.comp_apply]

private theorem testBit_shift_add {n : Nat} (b : Bool) {r : Nat} (hr : r < 2 ^ n) (i : Nat) :
    ((if b then 2 ^ n else 0) + r).testBit i =
      if i < n then r.testBit i else if i = n then b else false := by
  have hval : (if b then 2 ^ n else 0) + r < 2 ^ (n + 1) := by
    rw [Nat.pow_succ]; cases b <;> simp <;> omega
  by_cases hil : i < n
  · simp only [hil, ↓reduceIte, testBit_eq_decide_div_mod]
    have hpow : 2 ^ i ∣ 2 ^ n := Nat.pow_dvd_pow 2 (Nat.le_of_lt hil)
    obtain ⟨q, hq⟩ := hpow
    have hq_even : 2 ∣ q := by
      have h2n : 2 ^ n = 2 ^ i * (2 * 2 ^ (n - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]
        congr 1; omega
      rw [h2n] at hq
      have hpos : 0 < 2 ^ i := Nat.one_le_two_pow
      have hqeq : q = 2 * 2 ^ (n - i - 1) := Nat.mul_left_cancel hpos hq.symm
      exact ⟨2 ^ (n - i - 1), hqeq⟩
    obtain ⟨m, hm⟩ := hq_even
    cases b
    · simp
    · simp only [↓reduceIte]
      have hadd : (2 ^ n + r) / 2 ^ i = 2 * m + r / 2 ^ i := by
        rw [hq, hm, ← Nat.mul_assoc, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc, Nat.add_comm,
          Nat.mul_left_comm 2 (2 ^ i) m,
          Nat.add_mul_div_left _ _ Nat.one_le_two_pow]
        omega
      rw [hadd, Nat.add_comm, Nat.add_mul_mod_self_left]
  · by_cases hieq : i = n
    · subst hieq
      simp only [Nat.lt_irrefl, ↓reduceIte, testBit_eq_decide_div_mod]
      cases b
      · simp [Nat.div_eq_of_lt hr]
      · simp only [↓reduceIte]
        have hdiv : (2 ^ i + r) / 2 ^ i = 1 := by
          rw [Nat.add_comm, Nat.add_div_right _ Nat.one_le_two_pow, Nat.div_eq_of_lt hr]
        rw [hdiv]
        decide
    · have hgt : n + 1 ≤ i := by omega
      have hpow : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
      have hlt : (if b then 2 ^ n else 0) + r < 2 ^ i := lt_of_lt_of_le hval hpow
      simp only [hil, hieq, ↓reduceIte, testBit_eq_decide_div_mod, Nat.div_eq_of_lt hlt]
      decide

private theorem wordIndex_f2VecToWord_add :
    ∀ {n : Nat} (x y : F2Vec n),
      wordIndex n (f2VecToWord (x + y)) =
        wordIndex n (f2VecToWord x) ^^^ wordIndex n (f2VecToWord y)
  | 0, x, y => by
      have h0 : f2VecToWord (x + y) = [] := by simp [f2VecToWord]
      have hx : f2VecToWord x = [] := by simp [f2VecToWord]
      have hy : f2VecToWord y = [] := by simp [f2VecToWord]
      rw [h0, hx, hy]
      decide
  | n + 1, x, y => by
      rw [f2VecToWord_succ, f2VecToWord_succ, f2VecToWord_succ]
      have hadd : (x + y) ∘ Fin.succ = (x ∘ Fin.succ) + (y ∘ Fin.succ) := rfl
      have hadd0 : zmod2ToBool ((x + y) 0) = xor (zmod2ToBool (x 0)) (zmod2ToBool (y 0)) := by
        simp [zmod2ToBool_add]
      rw [hadd0, hadd, wordIndex_cons _ (f2VecToWord_length _),
        wordIndex_cons _ (f2VecToWord_length _), wordIndex_cons _ (f2VecToWord_length _),
        wordIndex_f2VecToWord_add (x ∘ Fin.succ) (y ∘ Fin.succ)]
      have hrx : wordIndex n (f2VecToWord (x ∘ Fin.succ)) < 2 ^ n :=
        wordIndex_lt_two_pow (f2VecToWord_length _)
      have hry : wordIndex n (f2VecToWord (y ∘ Fin.succ)) < 2 ^ n :=
        wordIndex_lt_two_pow (f2VecToWord_length _)
      have hrxor : (wordIndex n (f2VecToWord (x ∘ Fin.succ)) ^^^
          wordIndex n (f2VecToWord (y ∘ Fin.succ))) < 2 ^ n :=
        Nat.xor_lt_two_pow hrx hry
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_xor, testBit_shift_add _ hrxor, testBit_shift_add _ hrx,
        testBit_shift_add _ hry]
      by_cases hil : i < n
      · simp [hil, Nat.testBit_xor]
      · by_cases hieq : i = n
        · subst hieq
          simp only [Nat.lt_irrefl, ↓reduceIte]
        · simp [hil, hieq]

private theorem sum_range_xor_eq :
    ∀ (n a b : Nat), a < 2 ^ n → b < 2 ^ n →
      (∑ i ∈ Finset.range n, if a / 2 ^ i % 2 = b / 2 ^ i % 2 then 0 else 2 ^ i) = a ^^^ b
  | 0, a, b, ha, hb => by
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; simp
  | n + 1, a, b, ha, hb => by
      rw [Finset.sum_range_succ']
      have ha2 : a / 2 < 2 ^ n := by rw [Nat.pow_succ] at ha; omega
      have hb2 : b / 2 < 2 ^ n := by rw [Nat.pow_succ] at hb; omega
      have htail : (∑ i ∈ Finset.range n,
          if a / 2 ^ (i + 1) % 2 = b / 2 ^ (i + 1) % 2 then 0 else 2 ^ (i + 1)) =
          2 * ∑ i ∈ Finset.range n,
            if (a / 2) / 2 ^ i % 2 = (b / 2) / 2 ^ i % 2 then 0 else 2 ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        split_ifs <;> ring
      rw [htail, sum_range_xor_eq n (a / 2) (b / 2) ha2 hb2, Nat.pow_zero, Nat.div_one, Nat.div_one]
      refine Nat.eq_of_testBit_eq fun i => ?_
      have h0 : 2 * ((a / 2) ^^^ (b / 2)) + (if a % 2 = b % 2 then 0 else 1) =
          (if a % 2 = b % 2 then 0 else 1) + 2 * ((a / 2) ^^^ (b / 2)) := Nat.add_comm _ _
      rw [h0]
      cases i with
      | zero =>
          simp only [Nat.testBit_zero]
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
            simp [ha, hb] <;> omega
      | succ j =>
          simp only [Nat.testBit_succ]
          have hdiv : ((if a % 2 = b % 2 then 0 else 1) + 2 * ((a / 2) ^^^ (b / 2))) / 2 =
              (a / 2) ^^^ (b / 2) := by
            split_ifs <;> omega
          rw [hdiv, Nat.testBit_xor]
          have hax : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
            rw [← Nat.shiftRight_eq_div_pow (m := a) (n := 1),
              ← Nat.shiftRight_eq_div_pow (m := b) (n := 1),
              ← Nat.shiftRight_eq_div_pow (m := a ^^^ b) (n := 1)]
            exact Nat.shiftRight_xor_distrib
          rw [hax, Nat.testBit_xor]

private theorem tableExp_two_pow (n : Nat) (T : Word) (hT : T.length = 2 ^ n) :
    tableExp T = n := by
  rw [tableExp, hT, ← bitLen_pred_eq_log2, bitLen_two_pow, Nat.add_sub_cancel]

/-- Pointwise Boolean `xor` bit combinator on `0/1` values in `PV₁`. -/
def xorBitF {m : Nat} (a b : PV1Func false m) : PV1Func false m :=
  iteFn (eqF a b) (.zero m) (constF 1)

/-- Evaluation of `xorBitF` on `bitNat` values. -/
theorem eval_xorBitF {m : Nat} (a b : PV1Func false m) (xs : Fin m → Nat)
    {ba bb : Bool} (ha : evalPV1Pure a xs = bitNat ba) (hb : evalPV1Pure b xs = bitNat bb) :
    evalPV1Pure (xorBitF a b) xs = bitNat (xor ba bb) := by
  simp only [xorBitF, evalPV1Pure_iteFn, eval_eqF, evalPV1Pure_zero, eval_constF, ha, hb]
  cases ba <;> cases bb <;> decide

/-- Bitwise `xor` of two `n`-bit indices `a, b < N` inside `PV₁`. -/
def xorVecF {m : Nat} (Z a b : PV1Func false m) : PV1Func false m :=
  sumF Z (nF Z)
    (iteFn (leF (succF (.proj 0)) (liftF (nF Z)))
      (iteFn (eqF (bitAtF (liftF a) (.proj 0)) (bitAtF (liftF b) (.proj 0)))
        (.zero (m + 1)) (pow2F (liftF Z) (.proj 0)))
      (.zero (m + 1)))
    (NF Z)

/-- Evaluation of `xorVecF` when `Z` encodes a `2^n`-bit truth table and `a, b < 2^n`. -/
theorem eval_xorVecF {m : Nat} {Z a b : PV1Func false m} {xs : Fin m → Nat}
    {n : Nat} {T : Word} (hZ : evalPV1Pure Z xs = encodeWordNZ T) (hT : T.length = 2 ^ n)
    (ha : evalPV1Pure a xs < 2 ^ n) (hb : evalPV1Pure b xs < 2 ^ n) :
    evalPV1Pure (xorVecF Z a b) xs = (evalPV1Pure a xs) ^^^ (evalPV1Pure b xs) := by
  have hK : evalPV1Pure (nF Z) xs ≤ bitLen (evalPV1Pure Z xs) := by
    rw [eval_nF hZ, hZ, bitLen_encodeWordNZ, tableExp_two_pow n T hT, hT]
    exact Nat.le_trans (Nat.lt_two_pow_self.le) (Nat.le_succ _)
  have hS : ∀ i : Nat,
      evalPV1Pure (iteFn (leF (succF (.proj 0)) (liftF (nF Z)))
        (iteFn (eqF (bitAtF (liftF a) (.proj 0)) (bitAtF (liftF b) (.proj 0)))
          (.zero (m + 1)) (pow2F (liftF Z) (.proj 0)))
        (.zero (m + 1))) (consEnv i xs) ≤ evalPV1Pure (NF Z) xs := by
    intro i
    simp only [evalPV1Pure_iteFn, eval_leF, eval_succF, eval_liftF, evalPV1Pure_proj, consEnv_zero,
      eval_nF hZ, tableExp_two_pow n T hT, eval_eqF, eval_bitAtF, evalPV1Pure_zero, eval_pow2F,
      hZ, bitLen_encodeWordNZ, eval_NF hZ, hT]
    by_cases hi : i + 1 ≤ n
    · simp only [hi, ↓reduceIte]
      by_cases hab : evalPV1Pure a xs / 2 ^ i % 2 = evalPV1Pure b xs / 2 ^ i % 2
      · simp [hab]
      · simp only [hab, ↓reduceIte, Nat.one_ne_zero]
        have hle : min i (2 ^ n + 1) ≤ n := le_trans (min_le_left _ _) (by omega)
        exact Nat.pow_le_pow_right (by decide) hle
    · have hni : ¬(i + 1 ≤ n) := hi
      simp [hni]
  rw [xorVecF, eval_sumF Z (nF Z) _ (NF Z) xs hK hS, eval_nF hZ, tableExp_two_pow n T hT]
  have hterm : (∑ i ∈ Finset.range n,
      evalPV1Pure (iteFn (leF (succF (.proj 0)) (liftF (nF Z)))
        (iteFn (eqF (bitAtF (liftF a) (.proj 0)) (bitAtF (liftF b) (.proj 0)))
          (.zero (m + 1)) (pow2F (liftF Z) (.proj 0)))
        (.zero (m + 1))) (consEnv i xs)) =
      ∑ i ∈ Finset.range n,
        if evalPV1Pure a xs / 2 ^ i % 2 = evalPV1Pure b xs / 2 ^ i % 2 then 0 else 2 ^ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hmin : min i (T.length + 1) = i := min_eq_left (by
      rw [hT]; exact le_trans (Nat.le_of_lt hin) (le_trans Nat.lt_two_pow_self.le (Nat.le_succ _)))
    have hi1 : i + 1 ≤ n := hin
    simp only [evalPV1Pure_iteFn, eval_leF, eval_succF, eval_liftF, evalPV1Pure_proj, consEnv_zero,
      eval_nF hZ, tableExp_two_pow n T hT, hi1, ↓reduceIte, eval_eqF, eval_bitAtF,
      evalPV1Pure_zero, eval_pow2F, hZ, bitLen_encodeWordNZ, hmin]
    by_cases hab : evalPV1Pure a xs / 2 ^ i % 2 = evalPV1Pure b xs / 2 ^ i % 2
    · simp [hab]
    · simp [hab]
  rw [hterm]
  exact sum_range_xor_eq n _ _ ha hb

/-- Iterated `k`-fold directional Boolean derivative `(Δ_{h₀} ⋯ Δ_{h_{k-1}} T)(x)` compiled
to `PV₁`. -/
def cornerParityF : (k : Nat) → {m : Nat} →
    PV1Func false m → PV1Func false m → (Fin k → PV1Func false m) → PV1Func false m
  | 0, _, Z, x, _ => entF Z x
  | k + 1, _, Z, x, hs =>
      xorBitF
        (cornerParityF k Z x (hs ∘ Fin.succ))
        (cornerParityF k Z (xorVecF Z x (hs 0)) (hs ∘ Fin.succ))

/-- Exact correctness of `cornerParityF`: computes `bitNat (iterDerivBool hv (tableToF2Fn n T) xv)`. -/
theorem eval_cornerParityF :
    ∀ (k : Nat) {m : Nat} (Z x : PV1Func false m) (hs : Fin k → PV1Func false m)
      (xs : Fin m → Nat) {n : Nat} {T : Word},
      evalPV1Pure Z xs = encodeWordNZ T →
      T.length = 2 ^ n →
      ∀ (xv : F2Vec n) (hv : Fin k → F2Vec n),
        evalPV1Pure x xs = wordIndex n (f2VecToWord xv) →
        (∀ j : Fin k, evalPV1Pure (hs j) xs = wordIndex n (f2VecToWord (hv j))) →
        evalPV1Pure (cornerParityF k Z x hs) xs = bitNat (iterDerivBool hv (tableToF2Fn n T) xv)
  | 0, _, Z, x, _, xs, n, T, _hZ, _hT, xv, _, _hx, _hhs => by
      simp only [cornerParityF, eval_entF _hZ, _hx, iterDerivBool]
      congr 1
      have hlen : (f2VecToWord xv).length = n := f2VecToWord_length xv
      simp only [tableToF2Fn, evalTable, hlen, ↓reduceIte, PNP.OracleCircuit.lookup]
      rfl
  | k + 1, _, Z, x, hs, xs, n, T, hZ, hT, xv, hv, hx, hhs => by
      have ih1 := eval_cornerParityF k Z x (hs ∘ Fin.succ) xs hZ hT xv (hv ∘ Fin.succ) hx
        (fun j => hhs j.succ)
      have hx_lt : evalPV1Pure x xs < 2 ^ n := by
        rw [hx]; exact wordIndex_lt_two_pow (f2VecToWord_length xv)
      have hh0_lt : evalPV1Pure (hs 0) xs < 2 ^ n := by
        rw [hhs 0]; exact wordIndex_lt_two_pow (f2VecToWord_length (hv 0))
      have hxor_x : evalPV1Pure (xorVecF Z x (hs 0)) xs =
          wordIndex n (f2VecToWord (xv + hv 0)) := by
        rw [eval_xorVecF hZ hT hx_lt hh0_lt, hx, hhs 0, ← wordIndex_f2VecToWord_add]
      have ih2 := eval_cornerParityF k Z (xorVecF Z x (hs 0)) (hs ∘ Fin.succ) xs hZ hT
        (xv + hv 0) (hv ∘ Fin.succ) hxor_x (fun j => hhs j.succ)
      simp only [cornerParityF, iterDerivBool, dirDerivBool]
      rw [eval_xorBitF _ _ xs ih1 ih2, Bool.xor_comm]

/-- Indicator `1` when `cubeProd (tableToF2Fn n T) xv hv = 1`, else `0`. -/
def cubeProdPosF (k : Nat) {m : Nat} (Z x : PV1Func false m)
    (hs : Fin k → PV1Func false m) : PV1Func false m :=
  eqF (cornerParityF k Z x hs) (.zero m)

/-- Evaluation of `cubeProdPosF`. -/
theorem eval_cubeProdPosF (k : Nat) {m : Nat} (Z x : PV1Func false m)
    (hs : Fin k → PV1Func false m) (xs : Fin m → Nat) {n : Nat} {T : Word}
    (hZ : evalPV1Pure Z xs = encodeWordNZ T) (hT : T.length = 2 ^ n)
    (xv : F2Vec n) (hv : Fin k → F2Vec n)
    (hx : evalPV1Pure x xs = wordIndex n (f2VecToWord xv))
    (hhs : ∀ j : Fin k, evalPV1Pure (hs j) xs = wordIndex n (f2VecToWord (hv j))) :
    evalPV1Pure (cubeProdPosF k Z x hs) xs =
      if cubeProd (tableToF2Fn n T) xv hv = 1 then 1 else 0 := by
  rw [cubeProdPosF, eval_eqF, evalPV1Pure_zero,
    eval_cornerParityF k Z x hs xs hZ hT xv hv hx hhs, cubeProd_eq_sgn_iterDeriv]
  cases iterDerivBool hv (tableToF2Fn n T) xv <;> decide

/-- `PV₁` term computing `|Z_table|^d = N^d`. -/
def powNF : (d : Nat) → {m : Nat} → PV1Func false m → PV1Func false m
  | 0, _, _ => constF 1
  | d + 1, _, Z => mulF (NF Z) (powNF d Z)

/-- Evaluation of `powNF`. -/
@[simp] theorem eval_powNF :
    ∀ (d : Nat) {m : Nat} (Z : PV1Func false m) (xs : Fin m → Nat) {T : Word},
      evalPV1Pure Z xs = encodeWordNZ T →
      evalPV1Pure (powNF d Z) xs = T.length ^ d
  | 0, _, _, _, _, _ => by simp [powNF]
  | d + 1, _, Z, xs, T, hZ => by
      simp only [powNF, eval_mulF, eval_NF hZ, eval_powNF d Z xs hZ, pow_succ']

/-- `r`-fold nested sum over `range (T.length)` wrapping `body : PV1Func false (r + 1)` with
per-step bound `N^d`. -/
def sumNLoops : (r d : Nat) → PV1Func false (r + 1) → PV1Func false 1
  | 0, _, body => body
  | r + 1, d, body =>
      sumNLoops r (d + 1) (sumF (.proj ⟨r, Nat.lt_succ_self r⟩)
        (NF (.proj ⟨r, Nat.lt_succ_self r⟩)) body (powNF d (.proj ⟨r, Nat.lt_succ_self r⟩)))

private theorem consEnv_last {m : Nat} (v : Nat) (xs : Fin (m + 1) → Nat) :
    consEnv v xs ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = xs ⟨m, Nat.lt_succ_self m⟩ := rfl

private theorem eval_sumNLoops_general (T : Word) :
    ∀ (r d : Nat) (body : PV1Func false (r + 1)),
      (∀ (ys : Fin (r + 1) → Nat),
        ys ⟨r, Nat.lt_succ_self r⟩ = encodeWordNZ T →
        evalPV1Pure body ys ≤ T.length ^ d) →
      ∀ (ys : Fin 1 → Nat), ys 0 = encodeWordNZ T →
        evalPV1Pure (sumNLoops r d body) ys =
          (∑ idx : Fin r → Fin T.length, evalPV1Pure body
            (fun j => if hj : j.val < r then (idx ⟨j.val, hj⟩).val else encodeWordNZ T)) := by
  intro r
  induction r with
  | zero =>
      intro d body _ ys hys
      simp only [sumNLoops, Fintype.sum_unique]
      congr 1
      ext j
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      exact hys
  | succ r ih =>
      intro d body hbd ys hys
      let stepBody : PV1Func false (r + 1) :=
        sumF (.proj ⟨r, Nat.lt_succ_self r⟩) (NF (.proj ⟨r, Nat.lt_succ_self r⟩)) body
          (powNF d (.proj ⟨r, Nat.lt_succ_self r⟩))
      have hstep_eval : ∀ (zs : Fin (r + 1) → Nat),
          zs ⟨r, Nat.lt_succ_self r⟩ = encodeWordNZ T →
          evalPV1Pure stepBody zs =
            ∑ i ∈ Finset.range T.length, evalPV1Pure body (consEnv i zs) := by
        intro zs hzs
        have hzs' : evalPV1Pure (.proj ⟨r, Nat.lt_succ_self r⟩) zs = encodeWordNZ T := hzs
        have hK : evalPV1Pure (NF (.proj ⟨r, Nat.lt_succ_self r⟩)) zs ≤
            bitLen (evalPV1Pure (.proj ⟨r, Nat.lt_succ_self r⟩) zs) := by
          rw [eval_NF hzs', hzs', bitLen_encodeWordNZ]
          exact Nat.le_succ _
        have hS : ∀ i, evalPV1Pure body (consEnv i zs) ≤
            evalPV1Pure (powNF d (.proj ⟨r, Nat.lt_succ_self r⟩)) zs := by
          intro i
          rw [eval_powNF d (.proj ⟨r, Nat.lt_succ_self r⟩) zs hzs']
          exact hbd (consEnv i zs) hzs
        dsimp only [stepBody]
        rw [eval_sumF _ _ _ _ zs hK hS, eval_NF hzs']
      have hstep_bd : ∀ (zs : Fin (r + 1) → Nat),
          zs ⟨r, Nat.lt_succ_self r⟩ = encodeWordNZ T →
          evalPV1Pure stepBody zs ≤ T.length ^ (d + 1) := by
        intro zs hzs
        rw [hstep_eval zs hzs]
        calc
          ∑ i ∈ Finset.range T.length, evalPV1Pure body (consEnv i zs)
            ≤ ∑ _i ∈ Finset.range T.length, T.length ^ d :=
              Finset.sum_le_sum fun i _ => hbd (consEnv i zs) hzs
          _ = T.length ^ (d + 1) := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ']
      have hrec := ih (d + 1) stepBody hstep_bd ys hys
      change evalPV1Pure (sumNLoops r (d + 1) stepBody) ys = _
      rw [hrec]
      have hterm : ∀ idx : Fin r → Fin T.length,
          evalPV1Pure stepBody
            (fun j => if hj : j.val < r then (idx ⟨j.val, hj⟩).val else encodeWordNZ T) =
          ∑ i : Fin T.length, evalPV1Pure body
            (consEnv i.val
              (fun j => if hj : j.val < r then (idx ⟨j.val, hj⟩).val else encodeWordNZ T)) := by
        intro idx
        have hzs : (fun j : Fin (r + 1) =>
            if hj : j.val < r then (idx ⟨j.val, hj⟩).val else encodeWordNZ T)
            ⟨r, Nat.lt_succ_self r⟩ = encodeWordNZ T := by
          simp
        rw [hstep_eval _ hzs, ← Fin.sum_univ_eq_sum_range]
      simp_rw [hterm]
      let e : (Fin (r + 1) → Fin T.length) ≃ Fin T.length × (Fin r → Fin T.length) :=
        { toFun := fun f => (f 0, f ∘ Fin.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by ext j; refine Fin.cases rfl (fun _ => rfl) j
          right_inv := fun ⟨_, _⟩ => by ext <;> simp }
      symm
      rw [Fintype.sum_equiv e _ (fun p => evalPV1Pure body
          (fun j => if hj : j.val < r + 1 then
            (Fin.cons (α := fun _ => Fin T.length) p.1 p.2 ⟨j.val, hj⟩).val else encodeWordNZ T))
        (fun f => by
          congr 2
          ext j
          split_ifs with hj
          · exact congrArg Fin.val (congrFun (e.symm_apply_apply f) ⟨j.val, hj⟩).symm
          · rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      ext j
      refine Fin.cases (by simp) (fun j' => ?_) j
      by_cases hj' : j'.val < r
      · have hj1 : j'.succ.val < r + 1 := by simp [hj']
        simp only [consEnv_succ, hj', hj1, ↓reduceDIte]
        have hsucc : (⟨j'.succ.val, hj1⟩ : Fin (r + 1)) = (⟨j'.val, hj'⟩ : Fin r).succ := rfl
        rw [hsucc, Fin.cons_succ]
      · simp [hj']

/-- Exact count of cube tuples `(x, h)` with `cubeProd (tableToF2Fn n T) x h = 1`. -/
def cubePosCount (k n : Nat) (f : F2Vec n → Bool) : Nat :=
  (Finset.univ.filter (fun p : F2Vec n × (Fin k → F2Vec n) => cubeProd f p.1 p.2 = 1)).card

/-- Exact relation between `cubeSum k f` and `cubePosCount k n f`:
`cubeSum k f = 2 · cubePosCount k n f - (2^n)^(k+1)`. -/
theorem cubeSum_eq_two_mul_posCount_sub (k n : Nat) (f : F2Vec n → Bool) :
    cubeSum k f = 2 * (cubePosCount k n f : Int) - (2 ^ n : Int) ^ (k + 1) := by
  let pos := Finset.univ.filter (fun p : F2Vec n × (Fin k → F2Vec n) => cubeProd f p.1 p.2 = 1)
  let neg := Finset.univ.filter (fun p : F2Vec n × (Fin k → F2Vec n) => cubeProd f p.1 p.2 ≠ 1)
  have hpart : pos.card + neg.card = (2 ^ n) ^ (k + 1) := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ p : F2Vec n × (Fin k → F2Vec n),
        (if cubeProd f p.1 p.2 = 1 then 1 else 0) + (if cubeProd f p.1 p.2 ≠ 1 then 1 else 0) = 1 := by
      intro p; by_cases hp : cubeProd f p.1 p.2 = 1 <;> simp [hp]
    simp_rw [h1]
    simp [pow_succ, mul_comm]
  have hsum : cubeSum k f = (pos.card : Int) - (neg.card : Int) := by
    unfold cubeSum
    rw [← Fintype.sum_prod_type (f := fun p : F2Vec n × (Fin k → F2Vec n) => cubeProd f p.1 p.2)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : F2Vec n × (Fin k → F2Vec n) => cubeProd f p.1 p.2 = 1)]
    have hp : (∑ p ∈ pos, cubeProd f p.1 p.2) = (pos.card : Int) := by
      have h1 : ∀ p ∈ pos, cubeProd f p.1 p.2 = 1 := fun p hp => (Finset.mem_filter.mp hp).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hn : (∑ p ∈ neg, cubeProd f p.1 p.2) = -(neg.card : Int) := by
      have hm1 : ∀ p ∈ neg, cubeProd f p.1 p.2 = -1 := by
        intro p hp
        have hne : cubeProd f p.1 p.2 ≠ 1 := (Finset.mem_filter.mp hp).2
        have hsq := cubeProd_mul_self f p.1 p.2
        have h2 : cubeProd f p.1 p.2 = 1 ∨ cubeProd f p.1 p.2 = -1 := by
          have : (cubeProd f p.1 p.2 - 1) * (cubeProd f p.1 p.2 + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> omega
        exact h2.resolve_left hne
      rw [Finset.sum_congr rfl hm1, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    change (∑ p ∈ pos, cubeProd f p.1 p.2) + (∑ p ∈ neg, cubeProd f p.1 p.2) = _
    rw [hp, hn]
    ring
  rw [hsum]
  change (pos.card : Int) - (neg.card : Int) = 2 * (pos.card : Int) - (2 ^ n : Int) ^ (k + 1)
  have hpart_int : (pos.card : Int) + (neg.card : Int) = (2 ^ n : Int) ^ (k + 1) := by
    exact_mod_cast hpart
  omega

/-- Cobham `PV₁` program computing `cubePosCount k n (tableToF2Fn n T)` from `encodeWordNZ T`. -/
def cubePosCountF (k : Nat) : PV1Func false 1 :=
  sumNLoops (k + 1) 0
    (cubeProdPosF k
      (.proj ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
      (.proj ⟨k, by omega⟩)
      (fun j => .proj ⟨j.val, by omega⟩))

/-- `cubePosCountF k` computes `cubePosCount k n (tableToF2Fn n T)` on every `2^n`-bit truth table. -/
theorem eval_cubePosCountF (k n : Nat) (T : Word) (hT : T.length = 2 ^ n) :
    evalPV1Pure (cubePosCountF k) (fun _ => encodeWordNZ T) = cubePosCount k n (tableToF2Fn n T) := by
  let body := cubeProdPosF k
    (.proj ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
    (.proj ⟨k, by omega⟩)
    (fun j => .proj ⟨j.val, by omega⟩)
  have hbd : ∀ (ys : Fin (k + 2) → Nat), ys ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = encodeWordNZ T →
      evalPV1Pure body ys ≤ T.length ^ 0 := by
    intro ys _
    simp only [body, cubeProdPosF, eval_eqF, Nat.pow_zero]
    split_ifs <;> decide
  have hev := eval_sumNLoops_general T (k + 1) 0 body hbd (fun _ => encodeWordNZ T) rfl
  change evalPV1Pure (sumNLoops (k + 1) 0 body) (fun _ => encodeWordNZ T) = _
  rw [hev]
  let eFin : Fin T.length ≃ F2Vec n :=
    (Fin.castOrderIso hT).toEquiv.trans (f2VecEquivFin n)
  let e : (Fin (k + 1) → Fin T.length) ≃ F2Vec n × (Fin k → F2Vec n) :=
    { toFun := fun idx => (eFin (idx ⟨k, Nat.lt_succ_self k⟩), fun j => eFin (idx ⟨j.val, by omega⟩))
      invFun := fun p r =>
        if hr : r.val < k then eFin.symm (p.2 ⟨r.val, hr⟩) else eFin.symm p.1
      left_inv := fun idx => by
        ext r
        by_cases hr : r.val < k
        · simp only [hr, ↓reduceDIte, Equiv.symm_apply_apply]
        · have hreq : r = ⟨k, Nat.lt_succ_self k⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp r.isLt) (Nat.le_of_not_lt hr))
          subst hreq
          simp
      right_inv := fun ⟨xv, hv⟩ => by
        ext
        · simp
        · rename_i j
          simp }
  rw [Fintype.sum_equiv e _
    (fun p => if cubeProd (tableToF2Fn n T) p.1 p.2 = 1 then 1 else 0)
    (fun idx => by
      let ys : Fin (k + 2) → Nat :=
        fun j => if hj : j.val < k + 1 then (idx ⟨j.val, hj⟩).val else encodeWordNZ T
      have hZ : evalPV1Pure (.proj ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) ys = encodeWordNZ T := by
        simp only [evalPV1Pure_proj, ys, lt_self_iff_false, ↓reduceDIte]
      have hx : evalPV1Pure (.proj ⟨k, by omega⟩) ys =
          wordIndex n (f2VecToWord (e idx).1) := by
        have hk1 : k < k + 1 := Nat.lt_succ_self k
        change ys ⟨k, by omega⟩ = wordIndex n (f2VecToWord (eFin (idx ⟨k, hk1⟩)))
        simp only [ys, hk1, ↓reduceDIte, eFin, Equiv.trans_apply]
        change (idx ⟨k, hk1⟩).val =
          ((f2VecEquivFin n).symm (f2VecEquivFin n ⟨(idx ⟨k, hk1⟩).val, _⟩)).val
        rw [Equiv.symm_apply_apply]
      have hhs : ∀ j : Fin k,
          evalPV1Pure (.proj ⟨j.val, by omega⟩) ys =
            wordIndex n (f2VecToWord ((e idx).2 j)) := by
        intro j
        have hj1 : j.val < k + 1 := by omega
        change ys ⟨j.val, by omega⟩ = wordIndex n (f2VecToWord (eFin (idx ⟨j.val, by omega⟩)))
        simp only [ys, hj1, ↓reduceDIte, eFin, Equiv.trans_apply]
        change (idx ⟨j.val, hj1⟩).val =
          ((f2VecEquivFin n).symm (f2VecEquivFin n ⟨(idx ⟨j.val, hj1⟩).val, _⟩)).val
        rw [Equiv.symm_apply_apply]
      exact eval_cubeProdPosF k _ _ _ ys hZ hT (e idx).1 (e idx).2 hx hhs)]
  unfold cubePosCount
  rw [Finset.card_filter]

/-- Exact `Nat` word-level decider for `akklrGowersProp k`:
`n < n₀(k) ∨ 2^(2^k + 1) · posCount ≤ (2^(2^k) + 1) · N^(k+1)`, where `n = tableExp T`. -/
def akklrDecide (k : Nat) (T : Word) : Bool :=
  decide (tableExp T < akklrThresholdN0 k) ||
    decide (2 ^ (2 ^ k + 1) * cubePosCount k (tableExp T) (tableToF2Fn (tableExp T) T) ≤
      (2 ^ (2 ^ k) + 1) * T.length ^ (k + 1))

/-- On any `2^n`-bit truth table `T`, `akklrDecide k T` agrees identically with `akklrGowersProp k n T`. -/
theorem akklrDecide_eq_akklrGowersProp {k n : Nat} {T : Word} (hT : T.length = 2 ^ n) :
    akklrDecide k T = akklrGowersProp k n T := by
  have hlog : tableExp T = n := tableExp_two_pow n T hT
  unfold akklrDecide akklrGowersProp gowersRawProp gowersRawThresholdFn
  rw [hlog, hT]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [cubeSum_eq_two_mul_posCount_sub]
  have hpos_int : (2 ^ (2 ^ k) : Int) *
      (2 * (cubePosCount k n (tableToF2Fn n T) : Int) - (2 ^ n : Int) ^ (k + 1)) ≤
      (2 ^ n : Int) ^ (k + 1) ↔
      (2 ^ (2 ^ k + 1) : Int) * (cubePosCount k n (tableToF2Fn n T) : Int) ≤
        ((2 ^ (2 ^ k) + 1 : Int)) * (2 ^ n : Int) ^ (k + 1) := by
    rw [pow_succ' (2 : Int) (2 ^ k)]
    constructor <;> intro h <;> nlinarith
  rw [hpos_int]
  constructor
  · intro h
    have h1 : ((2 ^ (2 ^ k + 1) * cubePosCount k n (tableToF2Fn n T) : Nat) : Int) ≤
        (((2 ^ (2 ^ k) + 1) * (2 ^ n) ^ (k + 1) : Nat) : Int) := by
      exact_mod_cast h
    push_cast at h1
    exact h1
  · intro h
    have h1 : ((2 ^ (2 ^ k + 1) * cubePosCount k n (tableToF2Fn n T) : Nat) : Int) ≤
        (((2 ^ (2 ^ k) + 1) * (2 ^ n) ^ (k + 1) : Nat) : Int) := by
      push_cast
      exact h
    exact_mod_cast h1

/-- **The `AKKLR` `U^k` decider** `z ↦ encodeWordNZ [akklrDecide k T]` in pure Cobham `PV₁`. -/
def akklrDecider (k : Nat) : PV1Func false 1 :=
  addF (constF 2)
    (iteFn (leF (succF (nF (.proj 0))) (constF (akklrThresholdN0 k)))
      (constF 1)
      (leF
        (mulF (constF (2 ^ (2 ^ k + 1))) (cubePosCountF k))
        (mulF (constF (2 ^ (2 ^ k) + 1)) (powNF (k + 1) (.proj 0)))))

/-- `akklrDecider k` outputs the exact sentinel encoding `encodeWordNZ [akklrDecide k T]` on every
`2^n`-bit truth table `T`. -/
theorem eval_akklrDecider (k n : Nat) (T : Word) (hT : T.length = 2 ^ n) :
    evalPV1Pure (akklrDecider k) (fun _ => encodeWordNZ T) = encodeWordNZ [akklrDecide k T] := by
  have hZ : evalPV1Pure (.proj 0 : PV1Func false 1) (fun _ => encodeWordNZ T) = encodeWordNZ T := rfl
  have hlog : tableExp T = n := tableExp_two_pow n T hT
  simp only [akklrDecider, eval_addF, eval_constF, evalPV1Pure_iteFn, eval_leF, eval_succF,
    eval_nF hZ, eval_mulF, eval_cubePosCountF k n T hT, eval_powNF (k + 1) (.proj 0) _ hZ]
  rw [encodeWordNZ_cons]
  unfold akklrDecide
  rw [hlog]
  by_cases hn : n < akklrThresholdN0 k
  · have hle : n + 1 ≤ akklrThresholdN0 k := hn
    simp only [hn, hle, ↓reduceIte, decide_true, Bool.true_or, bitNat]
    rfl
  · have hnle : ¬(n + 1 ≤ akklrThresholdN0 k) := by omega
    simp only [hn, hnle, ↓reduceIte, decide_false, Bool.false_or]
    by_cases htest : 2 ^ (2 ^ k + 1) * cubePosCount k n (tableToF2Fn n T) ≤
        (2 ^ (2 ^ k) + 1) * T.length ^ (k + 1)
    · simp only [htest, ↓reduceIte, decide_true, bitNat]; rfl
    · simp only [htest, ↓reduceIte, decide_false, bitNat]; rfl

/-- Total word-level `BinaryMachine` decider extracted from `akklrDecider k`: agrees with
`akklrDecide k` and `akklrGowersProp k n` on every `2^n`-bit truth table `T`. -/
def akklrRawWordDecide (k : Nat) (T : Word) : Bool :=
  decide (evalPV1Pure (akklrDecider k) (fun _ => encodeWordNZ T) = 3)

private theorem eval_akklrDecider_eq_encode (k : Nat) (T : Word) :
    evalPV1Pure (akklrDecider k) (fun _ => encodeWordNZ T) = encodeWordNZ [akklrRawWordDecide k T] := by
  have hite : evalPV1Pure (akklrDecider k) (fun _ => encodeWordNZ T) = 2 ∨
      evalPV1Pure (akklrDecider k) (fun _ => encodeWordNZ T) = 3 := by
    simp only [akklrDecider, eval_addF, eval_constF, evalPV1Pure_iteFn, eval_leF]
    split_ifs <;> simp
  unfold akklrRawWordDecide
  rcases hite with h2 | h3
  · rw [h2]; decide
  · rw [h3]; decide

/-- On any `2^n`-bit truth table `T`, `akklrRawWordDecide k T = akklrGowersProp k n T`. -/
theorem akklrRawWordDecide_eq_akklrGowersProp {k n : Nat} {T : Word} (hT : T.length = 2 ^ n) :
    akklrRawWordDecide k T = akklrGowersProp k n T := by
  have h1 : encodeWordNZ [akklrRawWordDecide k T] = encodeWordNZ [akklrDecide k T] := by
    rw [← eval_akklrDecider_eq_encode k T, eval_akklrDecider k n T hT]
  have hdec : [akklrRawWordDecide k T] = [akklrDecide k T] := by
    have := congrArg decodeWordNZ h1
    simpa [decodeWordNZ_encodeWordNZ] using this
  have hbit : akklrRawWordDecide k T = akklrDecide k T := (List.cons.inj hdec).1
  exact hbit.trans (akklrDecide_eq_akklrGowersProp hT)

/-- **`InBM_P (akklrRawWordDecide k)`:**
For every fixed `k : Nat`, `akklrRawWordDecide k` is decided in deterministic polynomial time
by a physical clocked `BinaryMachine`. -/
theorem akklrRawWordDecide_inBM_P (k : Nat) :
    PNP.SecondOrderBoundedArith.InBM_P (akklrRawWordDecide k) :=
  (PNP.SecondOrderBoundedArith.bmPolyTimeFn_singleton_iff_inBM_P (akklrRawWordDecide k)).mp
    ((pv1_wordNZ_to_bmPolyTimeFn (akklrDecider k)).of_eq fun w => by
      rw [eval_akklrDecider_eq_encode, decodeWordNZ_encodeWordNZ])

/-- **`ConstructiveProperty (akklrGowersProp k)` (Unconditional):**
For every fixed `k : Nat`, `akklrGowersProp k` satisfies Razborov–Rudich constructivity in the
physical clocked `BinaryMachine` model. -/
theorem akklrGowersProp_constructive (k : Nat) :
    ConstructiveProperty (akklrGowersProp k) := by
  obtain ⟨p_dist, c_d, k_d, hp⟩ :=
    PNP.VTC0AndVNC1KPTWitnessing.inBM_P_to_constructiveProperty (akklrRawWordDecide_inBM_P k)
  refine ⟨p_dist, c_d, k_d, fun n T hT => ?_⟩
  rw [← akklrRawWordDecide_eq_akklrGowersProp hT]
  exact hp n T hT

end PNP.GowersCorrelationRobustnessCore
