/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SpectralIndependenceCore
import Mathlib.Tactic.FinCases

/-!
# Backward Monotone Grand Coupling & Exact Unbiasedness (`Propp–Wilson '96/'98`)

This module formalizes backward Coupling From The Past (`CFTP`) for finite-state Markov chains
and contrasts exact finite-time coalescence against impatient truncation bias, naive forward
coupling, and contractive metric approximations:

1. **Random-Map Coupling, Backward Reuse, & Distributional Equivalence (`Section 1`):**
   - Defines `RandomMapChain S U` with transition map `f : S → U → S`, innovation law
     `μ : RatDist U`, induced Markov kernel `inducedKernel C`, and backward composition `bwdEval`
     alongside forward composition `fwdEval`.
   - Proves suffix-composition freezing (`bwdEval_coalesced_extend`, `bwdEval_coalesced_of_block`),
     exact distributional equivalence with `markovRun` (`mapDist_bwdEval_eq_markovRun`), and
     exponential decay of non-coalescence probability across independent blocks
     (`probEvent_not_coalesced_pow_le`).
2. **Monotone Grand Coupling, Sandwiching, & Unbounded Unbiasedness (`Section 2`):**
   - Defines `IsMonotoneStep` on a bounded partial order `(S, ≤, bot, top)`, proving monotonicity
     preservation (`bwdEval_monotone`), extremal sandwiching (`bwdEval_sandwich`), and the
     two-point coalescence criterion (`coalesced_iff_extremal`).
   - Proves exact sub-distribution domination (`cftpSubdist_le_stationary`), residual L1 identity
     (`sum_sub_cftpSubdist_eq_not_coalesced`), conditional truncation bound
     (`tvDist_cftpCondDist_le`), unbounded-doubling exact convergence to `π`
     (`proppWilson_unbounded_cftp_exact`), and stationary uniqueness
     (`coalesce_implies_unique_stationary`).
3. **Exact `T = 2` Patience-Bias Counterexample & Forward Non-Freezing (`Section 3`):**
   - Exhibits an explicit `3`-state reversible monotone chain `patienceChain` (`π = [3/8, 3/8, 1/4]`)
     where aborting CFTP at `T = 2` (`Pr[C_2] = 1/2`) produces conditional distribution
     `[1/2, 1/6, 1/3]` with exact bias `tvDist = 5/24 > 0` (`patienceChain_T2_abort_tv_bias`).
   - Contrasts forward coupling (`fwdEval_coalesce_not_frozen`), proving that forward coalescence
     does not freeze subsequent states whereas backward coalescence freezes permanently.
4. **Refutation of Letac `ρ`-Contraction as Finite-Time Exact CFTP (`Section 4`):**
   - Proves general Lipschitz diameter contraction (`letac_contraction_diameter_le`) and proves
     that injective `ρ`-contractions never coalesce in any finite time
     (`letac_injective_no_finite_coalescence`).
   - Exhibits the binary `ρ = 1/2` affine contraction (`letacBinary_t10_nonzero`: exact diameter
     `2^{-10} = 1/1024 > 0` at `T = 10` and dyadic support missing `1/3`) and ternary `ρ = 1/3`
     contraction (`3^{-10} = 1/59049 > 0`).

## Verified Literature

- James Gary Propp and David Bruce Wilson (1996), *Exact sampling with coupled Markov chains and
  applications to statistical mechanics*, *Random Structures & Algorithms* 9(1-2):223–252,
  `doi:10.1002/(SICI)1098-2418(199608/09)9:1/2<223::AID-RSA14>3.0.CO;2-O`.
- James Gary Propp and David Bruce Wilson (1998), *How to Get a Perfectly Random Sample from a
  Generic Markov Chain and Generate a Random Spanning Tree of a Directed Graph*, *Journal of
  Algorithms* 27(2):170–217, `doi:10.1006/jagm.1997.0917`.
- Persi Diaconis and David Freedman (1999), *Iterated Random Functions*, *SIAM Review* 41(1):45–76,
  `doi:10.1137/S0036144598338446`.

## Prior-Art Credits & Deductions

- Strictly credits and distinguishes prior Lean 4 probability and sampling formalizations:
  * `https://github.com/mt0-svg/stochastic-bco`
    (commit `335d433e3803b4c2ec13723bfc883fa99d482209`, `BcoDim/Stage/Item5/Cftp.lean`):
    formalizes Letac `ρ`-contraction (`Diaconis–Freedman '99`) invariant laws without finite-time
    exact coalescence or backward monotone grand coupling.
  * `https://github.com/cslib-community/cslib-frontier`
    (commit `c61e3ea199cbfc9b9c0d4aaaaabf1f500c510029`,
    `CslibFrontier/Computability/Complexity/Classes/FPAUS/ExactSampler.lean`):
    formalizes `#P` `JVV86` prefix conditional sampling from exact witness counts.
  * `https://github.com/google-deepmind/formal-papers`
    (commit `d081ab71d92aad862e8210b75907fd7dde874dd7`):
    `PaperLib/Probability/MarkovProcess/StrongStationaryTime.lean` and
    `PaperLib/Probability/Queueing/StationaryLindley.lean` (Diaconis–Fill strong stationary times
    and stationary Lindley processes).
  * `https://github.com/nikhgarg/EconCSLib`
    (commit `194edcc95df74806a39b961d10dedddc6e730cce`,
    `AppliedModelingLib/Queueing/Lindley/RemotePastCausalUniqueness.lean`):
    remote-past Lindley workload uniqueness under negative drift.
-/

set_option autoImplicit false

namespace PNP.ProppWilsonMonotoneCFTPCore

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.SpectralIndependenceCore

/-! ## Section 1: Finite Random-Map Systems & Backward Coupling Infrastructure -/

section RandomMapInfrastructure

/-- Finite random-map representation of a Markov chain on state space `S` driven by
innovations `U` distributed according to `μ : RatDist U`. -/
structure RandomMapChain (S U : Type) [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] where
  -- One-step deterministic transition update `(x, u) ↦ f x u`.
  f : S → U → S
  -- Innovation distribution `μ` on `U`.
  μ : RatDist U

/-- Markov transition kernel induced by pushing `C.μ` forward through `C.f x`. -/
def RandomMapChain.inducedKernel {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (x : S) : RatDist S :=
  mapDist (fun u => C.f x u) C.μ

/-- Explicit point mass of `RandomMapChain.inducedKernel C x` at target state `y`. -/
@[simp] theorem inducedKernel_apply {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (x y : S) :
    (C.inducedKernel x).p y = ∑ u : U, if C.f x u = y then C.μ.p u else 0 := rfl

/-- `markovStep` preserves extensional equality and commutes with iterating `markovRun`. -/
theorem markovRun_succ_left {α : Type} [Fintype α] (K : α → RatDist α) :
    ∀ (t : Nat) (ν : RatDist α), markovRun K (t + 1) ν = markovRun K t (markovStep K ν)
  | 0, _ => rfl
  | t + 1, ν => by
      change markovStep K (markovRun K (t + 1) ν) = markovStep K (markovRun K t (markovStep K ν))
      rw [markovRun_succ_left K t ν]

/-- Every stationary distribution `π` is invariant under arbitrary `t`-step runs `markovRun K t`. -/
theorem isStationary_markovRun {α : Type} [Fintype α] {K : α → RatDist α} {π : RatDist α}
    (hstat : IsStationary K π) : ∀ t : Nat, markovRun K t π = π
  | 0 => rfl
  | t + 1 => by
      change markovStep K (markovRun K t π) = π
      rw [isStationary_markovRun hstat t]
      exact hstat

/-- `markovStep K (diracDist x)` equals `K x` identically. -/
@[simp] theorem markovStep_diracDist {α : Type} [Fintype α] [DecidableEq α]
    (K : α → RatDist α) (x : α) : markovStep K (diracDist x) = K x := by
  ext y
  simp only [markovStep_apply, diracDist]
  have h : ∀ z : α, (if z = x then (1 : ℚ) else 0) * (K z).p y =
      if z = x then (K z).p y else 0 := fun z => by split_ifs <;> ring
  simp_rw [h, Finset.sum_ite_eq']
  simp

/-- `markovStep` distributes over `mixDist` on the left. -/
theorem markovStep_mixDist {ι α : Type} [Fintype ι] [Fintype α]
    (w : RatDist ι) (D : ι → RatDist α) (K : α → RatDist α) :
    markovStep K (mixDist w D) = mixDist w (fun i => markovStep K (D i)) := by
  ext y
  simp only [markovStep_apply, mixDist_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- `markovRun` distributes over `mixDist` on the initial distribution. -/
theorem markovRun_mixDist {ι α : Type} [Fintype ι] [Fintype α]
    (K : α → RatDist α) :
    ∀ (t : Nat) (w : RatDist ι) (D : ι → RatDist α),
      markovRun K t (mixDist w D) = mixDist w (fun i => markovRun K t (D i))
  | 0, _, _ => rfl
  | t + 1, w, D => by
      change markovStep K (markovRun K t (mixDist w D)) =
        mixDist w (fun i => markovStep K (markovRun K t (D i)))
      rw [markovRun_mixDist K t w D, markovStep_mixDist]

/-- Backward CFTP composition of `T` steps `us : Fin T → U`: `us (Fin.last ...)` acts at the
oldest time `-T` and `us 0` acts at the final step `-1 → 0`. -/
def bwdEval {S U : Type} (f : S → U → S) : ∀ T : Nat, (Fin T → U) → S → S
  | 0, _, s => s
  | T + 1, us, s => bwdEval f T (fun i => us i.castSucc) (f s (us (Fin.last T)))

/-- Forward composition of `T` steps `us : Fin T → U`: `us 0` acts first at time `0 → 1` and
`us (Fin.last ...)` acts last at time `T - 1 → T`. -/
def fwdEval {S U : Type} (f : S → U → S) : ∀ T : Nat, (Fin T → U) → S → S
  | 0, _, s => s
  | T + 1, us, s => f (fwdEval f T (fun i => us i.castSucc) s) (us (Fin.last T))

/-- Equivalence splitting `Fin (T + 1) → U` into the recent prefix `Fin T → U` and the
oldest innovation `U` at index `Fin.last T`. -/
private def finSuccEquiv (U : Type) (T : Nat) : (Fin (T + 1) → U) ≃ (Fin T → U) × U where
  toFun us := (fun i => us i.castSucc, us (Fin.last T))
  invFun p i := if h : i.val < T then p.1 ⟨i.val, h⟩ else p.2
  left_inv us := by
    funext i
    dsimp only
    by_cases h : i.val < T
    · simp [h]
    · have hlt := i.isLt
      have hi : i = Fin.last T := Fin.ext (by simp [Fin.val_last]; omega)
      subst hi
      simp
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · dsimp only
      simp
    · dsimp only
      simp

/-- Equivalence splitting `Fin (T₁ + T₂) → U` into recent prefix `Fin T₁ → U` and deeper tail
`Fin T₂ → U`. -/
private def finAddEquiv (U : Type) (T₁ T₂ : Nat) :
    (Fin (T₁ + T₂) → U) ≃ (Fin T₁ → U) × (Fin T₂ → U) where
  toFun us := (fun i => us (Fin.castAdd T₂ i), fun j => us (Fin.natAdd T₁ j))
  invFun p k := if h : k.val < T₁ then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - T₁, by omega⟩
  left_inv us := by
    funext k
    dsimp only
    by_cases h : k.val < T₁
    · simp [h]
    · have hk : Fin.natAdd T₁ ⟨k.val - T₁, by omega⟩ = k := Fin.ext (by simp; omega)
      simp [h, hk]
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · dsimp only
      simp
    · dsimp only
      simp

/-- `bwdEval` over `T₁ + T₂` steps factors as `bwdEval T₁` applied to `bwdEval T₂` on the
deeper tail. -/
theorem bwdEval_add {S U : Type} (f : S → U → S) (T₁ : Nat) :
    ∀ (T₂ : Nat) (us : Fin (T₁ + T₂) → U) (s : S),
      bwdEval f (T₁ + T₂) us s =
        bwdEval f T₁ (fun i => us (Fin.castAdd T₂ i))
          (bwdEval f T₂ (fun j => us (Fin.natAdd T₁ j)) s)
  | 0, _, _ => rfl
  | T₂ + 1, us, s => by
      change bwdEval f (T₁ + T₂) (fun i => us i.castSucc) (f s (us (Fin.last (T₁ + T₂)))) =
        bwdEval f T₁ (fun i => us (Fin.castAdd (T₂ + 1) i))
          (bwdEval f T₂ (fun j => us (Fin.natAdd T₁ j.castSucc))
            (f s (us (Fin.natAdd T₁ (Fin.last T₂)))))
      have hstep := bwdEval_add f T₁ T₂ (fun i => us i.castSucc)
        (f s (us (Fin.last (T₁ + T₂))))
      have hcast : (fun i : Fin T₁ => us (Fin.castSucc (Fin.castAdd T₂ i))) =
          fun i => us (Fin.castAdd (T₂ + 1) i) := rfl
      have hnat : (fun j : Fin T₂ => us (Fin.castSucc (Fin.natAdd T₁ j))) =
          fun j => us (Fin.natAdd T₁ j.castSucc) := by
        funext j; congr 1
      have hlast : Fin.last (T₁ + T₂) = Fin.natAdd T₁ (Fin.last T₂) := by
        apply Fin.ext; simp
      rw [hstep, hcast, hnat, hlast]

/-- Boolean coalescence predicate checking that all initial states collapse to one value under
`bwdEval f T us`. -/
def coalesced {S U : Type} [Fintype S] [DecidableEq S] (f : S → U → S) (T : Nat)
    (us : Fin T → U) : Bool :=
  decide (∀ x y : S, bwdEval f T us x = bwdEval f T us y)

/-- Characterization of `coalesced f T us = true`. -/
theorem coalesced_iff {S U : Type} [Fintype S] [DecidableEq S] {f : S → U → S} {T : Nat}
    {us : Fin T → U} :
    coalesced f T us = true ↔ ∀ x y : S, bwdEval f T us x = bwdEval f T us y := by
  unfold coalesced
  exact decide_eq_true_iff

/-- Canonical output of `bwdEval f T us` evaluated from a fixed reference state `x₀`. -/
def cftpOut {S U : Type} (f : S → U → S) (T : Nat) (us : Fin T → U) (x₀ : S) : S :=
  bwdEval f T us x₀

/-- **Backward Suffix-Freezing Property:** once the recent `T₁`-prefix coalesces, extending the
window backward to `T₁ + T₂` leaves the output completely unchanged and preserves coalescence. -/
theorem bwdEval_coalesced_extend {S U : Type} [Fintype S] [DecidableEq S]
    (f : S → U → S) (T₁ T₂ : Nat) (us : Fin (T₁ + T₂) → U) (x₀ : S)
    (hcoal : coalesced f T₁ (fun i => us (Fin.castAdd T₂ i)) = true) :
    coalesced f (T₁ + T₂) us = true ∧
      ∀ s : S, bwdEval f (T₁ + T₂) us s = cftpOut f T₁ (fun i => us (Fin.castAdd T₂ i)) x₀ := by
  have hall := coalesced_iff.mp hcoal
  have hev : ∀ s : S,
      bwdEval f (T₁ + T₂) us s = cftpOut f T₁ (fun i => us (Fin.castAdd T₂ i)) x₀ := fun s => by
    rw [bwdEval_add]
    exact hall _ x₀
  refine ⟨coalesced_iff.mpr fun x y => ?_, hev⟩
  rw [hev x, hev y]

/-- If the recent prefix block `T₁` coalesces, the full `T₁ + T₂` map also coalesces. -/
theorem coalesced_of_prefix {S U : Type} [Fintype S] [DecidableEq S]
    (f : S → U → S) (T₁ T₂ : Nat) (us : Fin (T₁ + T₂) → U)
    (hcoal : coalesced f T₁ (fun i => us (Fin.castAdd T₂ i)) = true) :
    coalesced f (T₁ + T₂) us = true := by
  have hall := coalesced_iff.mp hcoal
  refine coalesced_iff.mpr fun x y => ?_
  rw [bwdEval_add, bwdEval_add]
  exact hall _ _

/-- If the deeper tail block `T₂` coalesces on its own, the full `T₁ + T₂` map also coalesces. -/
theorem coalesced_of_tail {S U : Type} [Fintype S] [DecidableEq S]
    (f : S → U → S) (T₁ T₂ : Nat) (us : Fin (T₁ + T₂) → U)
    (hcoal : coalesced f T₂ (fun j => us (Fin.natAdd T₁ j)) = true) :
    coalesced f (T₁ + T₂) us = true := by
  have hall := coalesced_iff.mp hcoal
  refine coalesced_iff.mpr fun x y => ?_
  rw [bwdEval_add, bwdEval_add]
  rw [hall x y]

/-- Factorization of `(iidDist μ (T + 1)).p` along `finSuccEquiv`. -/
private theorem iidDist_succ_factor {U : Type} [Fintype U] (μ : RatDist U) (T : Nat)
    (us : Fin (T + 1) → U) :
    (iidDist μ (T + 1)).p us =
      (iidDist μ T).p (finSuccEquiv U T us).1 * μ.p (finSuccEquiv U T us).2 := by
  simp only [iidDist_apply, finSuccEquiv, Equiv.coe_fn_mk]
  exact Fin.prod_univ_castSucc (fun i => μ.p (us i))

/-- Factorization of `(iidDist μ (T₁ + T₂)).p` along `finAddEquiv`. -/
private theorem iidDist_add_factor {U : Type} [Fintype U] (μ : RatDist U) (T₁ T₂ : Nat)
    (us : Fin (T₁ + T₂) → U) :
    (iidDist μ (T₁ + T₂)).p us =
      (iidDist μ T₁).p (finAddEquiv U T₁ T₂ us).1 *
        (iidDist μ T₂).p (finAddEquiv U T₁ T₂ us).2 := by
  simp only [iidDist_apply, finAddEquiv, Equiv.coe_fn_mk]
  exact Fin.prod_univ_add (fun k => μ.p (us k))

/-- **Exact Distributional Equivalence (`mapDist_bwdEval_eq_markovRun`):**
For every deterministic backward horizon `T` and initial state `s`, the law of `bwdEval C.f T us s`
under `iidDist C.μ T` equals `markovRun C.inducedKernel T (diracDist s)`. -/
theorem mapDist_bwdEval_eq_markovRun {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) :
    ∀ (T : Nat) (s : S),
      mapDist (fun us => bwdEval C.f T us s) (iidDist C.μ T) =
        markovRun C.inducedKernel T (diracDist s)
  | 0, s => by
      ext y
      simp only [mapDist, bwdEval, iidDist_apply, markovRun, diracDist]
      have heq : (∑ a : Fin 0 → U, if s = y then ∏ i : Fin 0, C.μ.p (a i) else 0) =
          if y = s then 1 else 0 := by
        have h1 : ∀ a : Fin 0 → U, ∏ i : Fin 0, C.μ.p (a i) = 1 := fun _ => Finset.prod_empty
        simp_rw [h1]
        by_cases h : s = y
        · subst h; simp
        · simp [h, Ne.symm h]
      exact heq
  | T + 1, s => by
      ext y
      rw [markovRun_succ_left, markovStep_diracDist]
      have hmap_eq :
          (mapDist (fun us => bwdEval C.f (T + 1) us s) (iidDist C.μ (T + 1))).p y =
            ∑ p : (Fin T → U) × U,
              if bwdEval C.f T p.1 (C.f s p.2) = y then (iidDist C.μ T).p p.1 * C.μ.p p.2
              else 0 := by
        unfold mapDist
        dsimp only
        rw [← Equiv.sum_comp (finSuccEquiv U T).symm]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hp : (finSuccEquiv U T ((finSuccEquiv U T).symm p)) = p :=
          (finSuccEquiv U T).apply_symm_apply p
        have hfac := iidDist_succ_factor C.μ T ((finSuccEquiv U T).symm p)
        rw [hp] at hfac
        have h1 : (fun i => (finSuccEquiv U T).symm p i.castSucc) = p.1 := by
          funext i
          have := congrArg Prod.fst hp
          exact congrFun this i
        have h2 : (finSuccEquiv U T).symm p (Fin.last T) = p.2 :=
          congrArg Prod.snd hp
        change (if bwdEval C.f T (fun i => (finSuccEquiv U T).symm p i.castSucc)
              (C.f s ((finSuccEquiv U T).symm p (Fin.last T))) = y
            then (iidDist C.μ (T + 1)).p ((finSuccEquiv U T).symm p) else 0) = _
        rw [h1, h2, hfac]
      rw [hmap_eq, Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ u : U,
          (∑ xs : Fin T → U,
            if bwdEval C.f T xs (C.f s u) = y then (iidDist C.μ T).p xs * C.μ.p u else 0) =
            C.μ.p u * (markovRun C.inducedKernel T (diracDist (C.f s u))).p y := fun u => by
        rw [← mapDist_bwdEval_eq_markovRun C T (C.f s u)]
        unfold mapDist
        dsimp only
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xs _ => ?_
        split_ifs <;> ring
      simp_rw [hinner]
      have hrhs :
          (markovRun C.inducedKernel T (C.inducedKernel s)).p y =
            ∑ u : U, C.μ.p u * (markovRun C.inducedKernel T (diracDist (C.f s u))).p y := by
        have hker : C.inducedKernel s = mixDist C.μ (fun u => diracDist (C.f s u)) := by
          ext z
          simp only [inducedKernel_apply, mixDist_apply, diracDist]
          refine Finset.sum_congr rfl fun u _ => by
            by_cases hfu : C.f s u = z
            · simp [hfu]
            · simp [hfu, Ne.symm hfu]
        rw [hker, markovRun_mixDist, mixDist_apply]
      exact hrhs.symm

/-- **Independent Block Non-Coalescence Product Bound (`probEvent_not_coalesced_add_le`):**
Failure to coalesce over `T₁ + T₂` steps is bounded by the product of failure probabilities over
the `T₁`-prefix and `T₂`-tail. -/
theorem probEvent_not_coalesced_add_le {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (T₁ T₂ : Nat) :
    probEvent (iidDist C.μ (T₁ + T₂)) (fun us => !coalesced C.f (T₁ + T₂) us) ≤
      probEvent (iidDist C.μ T₁) (fun us => !coalesced C.f T₁ us) *
        probEvent (iidDist C.μ T₂) (fun us => !coalesced C.f T₂ us) := by
  have h1 :
      probEvent (iidDist C.μ (T₁ + T₂)) (fun us => !coalesced C.f (T₁ + T₂) us) ≤
        ∑ p : (Fin T₁ → U) × (Fin T₂ → U),
          if (!coalesced C.f T₁ p.1 && !coalesced C.f T₂ p.2) = true then
            (iidDist C.μ T₁).p p.1 * (iidDist C.μ T₂).p p.2
          else 0 := by
    unfold probEvent
    rw [← Equiv.sum_comp (finAddEquiv U T₁ T₂).symm]
    refine Finset.sum_le_sum fun p _ => ?_
    have hp := (finAddEquiv U T₁ T₂).apply_symm_apply p
    have hfac := iidDist_add_factor C.μ T₁ T₂ ((finAddEquiv U T₁ T₂).symm p)
    rw [hp] at hfac
    have hp1 : (fun i => (finAddEquiv U T₁ T₂).symm p (Fin.castAdd T₂ i)) = p.1 := by
      funext i; exact congrFun (congrArg Prod.fst hp) i
    have hp2 : (fun j => (finAddEquiv U T₁ T₂).symm p (Fin.natAdd T₁ j)) = p.2 := by
      funext j; exact congrFun (congrArg Prod.snd hp) j
    by_cases hnot : (!coalesced C.f (T₁ + T₂) ((finAddEquiv U T₁ T₂).symm p)) = true
    · have hnc : coalesced C.f (T₁ + T₂) ((finAddEquiv U T₁ T₂).symm p) = false := by
        simpa using hnot
      have hnc1 : coalesced C.f T₁ p.1 = false := by
        by_contra hc1
        have htrue : coalesced C.f T₁ p.1 = true := Bool.eq_true_of_not_eq_false hc1
        rw [← hp1] at htrue
        have hext := coalesced_of_prefix C.f T₁ T₂ _ htrue
        have : (false : Bool) = true := hnc ▸ hext
        exact Bool.false_ne_true this
      have hnc2 : coalesced C.f T₂ p.2 = false := by
        by_contra hc2
        have htrue : coalesced C.f T₂ p.2 = true := Bool.eq_true_of_not_eq_false hc2
        rw [← hp2] at htrue
        have hext := coalesced_of_tail C.f T₁ T₂ _ htrue
        have : (false : Bool) = true := hnc ▸ hext
        exact Bool.false_ne_true this
      simp only [hnot, hnc1, hnc2, Bool.not_false, Bool.and_self, ↓reduceIte, hfac, le_refl]
    · have hf : (!coalesced C.f (T₁ + T₂) ((finAddEquiv U T₁ T₂).symm p)) = false :=
        Bool.eq_false_iff.mpr hnot
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact mul_nonneg ((iidDist C.μ T₁).nonneg _) ((iidDist C.μ T₂).nonneg _)
      · exact le_rfl
  have hprod :
      (∑ p : (Fin T₁ → U) × (Fin T₂ → U),
        if (!coalesced C.f T₁ p.1 && !coalesced C.f T₂ p.2) = true then
          (iidDist C.μ T₁).p p.1 * (iidDist C.μ T₂).p p.2
        else 0) =
        probEvent (iidDist C.μ T₁) (fun us => !coalesced C.f T₁ us) *
          probEvent (iidDist C.μ T₂) (fun us => !coalesced C.f T₂ us) := by
    rw [Fintype.sum_prod_type]
    unfold probEvent
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    cases hca : !coalesced C.f T₁ a <;> cases hcb : !coalesced C.f T₂ b <;> simp [hca, hcb]
  exact h1.trans_eq hprod

/-- **Geometric Decay of Non-Coalescence (`probEvent_not_coalesced_pow_le`):**
If a `T₀`-block fails to coalesce with probability `q`, then `k * T₀` steps fail to coalesce
with probability at most `q ^ k`. -/
theorem probEvent_not_coalesced_pow_le {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (T₀ : Nat) :
    ∀ k : Nat,
      probEvent (iidDist C.μ (k * T₀)) (fun us => !coalesced C.f (k * T₀) us) ≤
        (probEvent (iidDist C.μ T₀) (fun us => !coalesced C.f T₀ us)) ^ k
  | 0 => by
      simp only [pow_zero]
      exact probEvent_le_one _ _
  | k + 1 => by
      have hm : (k + 1) * T₀ = k * T₀ + T₀ := Nat.succ_mul k T₀
      rw [hm, pow_succ]
      calc
        probEvent (iidDist C.μ (k * T₀ + T₀)) (fun us => !coalesced C.f (k * T₀ + T₀) us)
            ≤ probEvent (iidDist C.μ (k * T₀)) (fun us => !coalesced C.f (k * T₀) us) *
                probEvent (iidDist C.μ T₀) (fun us => !coalesced C.f T₀ us) :=
              probEvent_not_coalesced_add_le C (k * T₀) T₀
        _ ≤ (probEvent (iidDist C.μ T₀) (fun us => !coalesced C.f T₀ us)) ^ k *
              probEvent (iidDist C.μ T₀) (fun us => !coalesced C.f T₀ us) :=
            mul_le_mul_of_nonneg_right (probEvent_not_coalesced_pow_le C T₀ k)
              (probEvent_nonneg _ _)

end RandomMapInfrastructure

/-! ## Section 2: Monotone Grand Coupling, Sandwiching, & Unbounded Unbiasedness -/

section MonotoneGrandCoupling

/-- Step-level monotonicity predicate for `f : S → U → S` on a partial order `(S, ≤)`. -/
def IsMonotoneStep {S U : Type} [PartialOrder S] (f : S → U → S) : Prop :=
  ∀ u : U, Monotone (fun x : S => f x u)

/-- Backward evaluation `bwdEval f T us` preserves order whenever every step map is monotone. -/
theorem bwdEval_monotone {S U : Type} [PartialOrder S] {f : S → U → S}
    (hmono : IsMonotoneStep f) : ∀ (T : Nat) (us : Fin T → U), Monotone (bwdEval f T us)
  | 0, _, _, _, hxy => hxy
  | T + 1, us, _x, _y, hxy =>
      bwdEval_monotone hmono T (fun i => us i.castSucc) (hmono (us (Fin.last T)) hxy)

/-- **Monotone Coalescent Sandwiching (`bwdEval_sandwich`):**
If `bot ≤ s ≤ top` for all `s : S`, then `bwdEval f T us bot ≤ bwdEval f T us s ≤ bwdEval f T us top`. -/
theorem bwdEval_sandwich {S U : Type} [PartialOrder S] {f : S → U → S}
    (hmono : IsMonotoneStep f) {bot top : S}
    (hbot : ∀ s : S, bot ≤ s) (htop : ∀ s : S, s ≤ top)
    (T : Nat) (us : Fin T → U) (s : S) :
    bwdEval f T us bot ≤ bwdEval f T us s ∧ bwdEval f T us s ≤ bwdEval f T us top :=
  ⟨bwdEval_monotone hmono T us (hbot s), bwdEval_monotone hmono T us (htop s)⟩

/-- **Two-Point Extremal Coalescence Criterion (`coalesced_iff_extremal`):**
In a monotone bounded chain, verifying coalescence across all `|S|` states is equivalent to
checking only the two extremal trajectories from `bot` and `top`. -/
theorem coalesced_iff_extremal {S U : Type} [Fintype S] [DecidableEq S] [PartialOrder S]
    {f : S → U → S} (hmono : IsMonotoneStep f) {bot top : S}
    (hbot : ∀ s : S, bot ≤ s) (htop : ∀ s : S, s ≤ top)
    (T : Nat) (us : Fin T → U) :
    coalesced f T us = true ↔ bwdEval f T us bot = bwdEval f T us top := by
  rw [coalesced_iff]
  constructor
  · intro hall
    exact hall bot top
  · intro heq x y
    have hx := bwdEval_sandwich hmono hbot htop T us x
    have hy := bwdEval_sandwich hmono hbot htop T us y
    have hcx : bwdEval f T us x = bwdEval f T us bot :=
      le_antisymm (hx.2.trans_eq heq.symm) hx.1
    have hcy : bwdEval f T us y = bwdEval f T us bot :=
      le_antisymm (hy.2.trans_eq heq.symm) hy.1
    exact hcx.trans hcy.symm

/-- A single witness word `w : Fin T₀ → U` of positive probability under `iidDist C.μ T₀` whose
extremal trajectories coincide certifies strictly positive coalescence probability. -/
theorem monotone_coalesce_pos_of_witness {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [PartialOrder S]
    (C : RandomMapChain S U) (hmono : IsMonotoneStep C.f) {bot top : S}
    (hbot : ∀ s : S, bot ≤ s) (htop : ∀ s : S, s ≤ top)
    (T₀ : Nat) (w : Fin T₀ → U)
    (hw_pos : 0 < (iidDist C.μ T₀).p w)
    (hw_eq : bwdEval C.f T₀ w bot = bwdEval C.f T₀ w top) :
    0 < probEvent (iidDist C.μ T₀) (coalesced C.f T₀) := by
  have hcoal : coalesced C.f T₀ w = true :=
    (coalesced_iff_extremal hmono hbot htop T₀ w).mpr hw_eq
  have hle : (if coalesced C.f T₀ w = true then (iidDist C.μ T₀).p w else 0) ≤
      ∑ us : Fin T₀ → U, if coalesced C.f T₀ us = true then (iidDist C.μ T₀).p us else 0 :=
    Finset.single_le_sum (f := fun us : Fin T₀ → U =>
      if coalesced C.f T₀ us = true then (iidDist C.μ T₀).p us else 0)
      (fun us _ => by
        by_cases hc : coalesced C.f T₀ us = true
        · simp only [hc, ↓reduceIte]
          exact (iidDist C.μ T₀).nonneg us
        · simp [hc])
      (Finset.mem_univ w)
  simp only [hcoal, ↓reduceIte] at hle
  exact lt_of_lt_of_le hw_pos hle

/-- Sub-distribution of coalesced CFTP outputs at horizon `T` (mass `Pr[C_T ∧ cftpOut = y]`). -/
def cftpSubdist {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (C : RandomMapChain S U) (T : Nat) (x₀ y : S) : ℚ :=
  ∑ us : Fin T → U,
    if coalesced C.f T us = true ∧ cftpOut C.f T us x₀ = y then (iidDist C.μ T).p us else 0

/-- `cftpSubdist` is independent of the choice of reference state `x₀`. -/
theorem cftpSubdist_indep {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (C : RandomMapChain S U) (T : Nat) (x₀ x₁ y : S) :
    cftpSubdist C T x₀ y = cftpSubdist C T x₁ y := by
  unfold cftpSubdist cftpOut
  refine Finset.sum_congr rfl fun us _ => ?_
  by_cases hc : coalesced C.f T us = true
  · have heq := coalesced_iff.mp hc x₀ x₁
    simp [hc, heq]
  · simp [hc]

/-- `cftpSubdist` is always nonnegative. -/
theorem cftpSubdist_nonneg {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (C : RandomMapChain S U) (T : Nat) (x₀ y : S) :
    0 ≤ cftpSubdist C T x₀ y :=
  Finset.sum_nonneg fun us _ => by split_ifs <;> [exact (iidDist C.μ T).nonneg _; exact le_rfl]

/-- Total mass of `cftpSubdist C T x₀` across all states equals `Pr[coalesced C.f T]`. -/
theorem sum_cftpSubdist_eq_probEvent_coalesced {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (T : Nat) (x₀ : S) :
    ∑ y : S, cftpSubdist C T x₀ y = probEvent (iidDist C.μ T) (coalesced C.f T) := by
  unfold cftpSubdist probEvent
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun us _ => ?_
  by_cases hc : coalesced C.f T us = true
  · simp [hc]
  · simp [hc]

/-- Pointwise stationary decomposition: `π(y) = cftpSubdist(y) + ∑ x, π(x) Pr[¬ C_T ∧ bwdEval x = y]`. -/
theorem stationary_eq_cftpSubdist_add_nonCoal {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) {π : RatDist S}
    (hstat : IsStationary C.inducedKernel π) (T : Nat) (x₀ y : S) :
    π.p y = cftpSubdist C T x₀ y +
      ∑ x : S, π.p x *
        (∑ us : Fin T → U,
          if coalesced C.f T us = false ∧ bwdEval C.f T us x = y then
            (iidDist C.μ T).p us
          else 0) := by
  have hrun : (markovRun C.inducedKernel T π).p y = π.p y := by
    rw [isStationary_markovRun hstat T]
  have hmix : markovRun C.inducedKernel T π =
      mixDist π (fun x => markovRun C.inducedKernel T (diracDist x)) := by
    have hpi : π = mixDist π (fun x => diracDist x) := by
      ext z
      simp only [mixDist_apply, diracDist]
      have h : ∀ x : S, π.p x * (if z = x then (1 : ℚ) else 0) = if z = x then π.p x else 0 :=
        fun x => by by_cases hx : z = x <;> simp [hx]
      simp_rw [h]
      exact (Fintype.sum_ite_eq z (fun x => π.p x)).symm
    conv_lhs => rw [hpi, markovRun_mixDist]
  have hpi_y : π.p y =
      ∑ x : S, π.p x * (∑ us : Fin T → U, if bwdEval C.f T us x = y then (iidDist C.μ T).p us else 0) := by
    rw [← hrun, hmix, mixDist_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mapDist_bwdEval_eq_markovRun C T x]
    rfl
  rw [hpi_y]
  have hsplit : ∀ x : S,
      (∑ us : Fin T → U, if bwdEval C.f T us x = y then (iidDist C.μ T).p us else 0) =
        cftpSubdist C T x₀ y +
          (∑ us : Fin T → U,
            if coalesced C.f T us = false ∧ bwdEval C.f T us x = y then
              (iidDist C.μ T).p us
            else 0) := fun x => by
    rw [cftpSubdist_indep C T x₀ x y]
    unfold cftpSubdist cftpOut
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun us _ => ?_
    cases hc : coalesced C.f T us <;> by_cases he : bwdEval C.f T us x = y <;> simp [he]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, π.sum_one, one_mul]

/-- **Stationary Domination Bound (`cftpSubdist_le_stationary`):**
At EVERY finite horizon `T`, the unnormalized coalesced CFTP sub-distribution never exceeds
the stationary probability `π.p y` at any state `y`. -/
theorem cftpSubdist_le_stationary {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) {π : RatDist S}
    (hstat : IsStationary C.inducedKernel π) (T : Nat) (x₀ y : S) :
    cftpSubdist C T x₀ y ≤ π.p y := by
  have heq := stationary_eq_cftpSubdist_add_nonCoal C hstat T x₀ y
  have hnn : 0 ≤ ∑ x : S, π.p x *
      (∑ us : Fin T → U,
        if coalesced C.f T us = false ∧ bwdEval C.f T us x = y then (iidDist C.μ T).p us else 0) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x)
      (Finset.sum_nonneg fun us _ => by split_ifs <;> [exact (iidDist C.μ T).nonneg _; exact le_rfl])
  linarith

/-- **Residual L1 Mass Identity (`sum_sub_cftpSubdist_eq_not_coalesced`):**
`∑ y, |π.p y - cftpSubdist C T x₀ y| = Pr[! coalesced C.f T]`. -/
theorem sum_sub_cftpSubdist_eq_not_coalesced {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) {π : RatDist S}
    (hstat : IsStationary C.inducedKernel π) (T : Nat) (x₀ : S) :
    ∑ y : S, |π.p y - cftpSubdist C T x₀ y| =
      probEvent (iidDist C.μ T) (fun us => !coalesced C.f T us) := by
  have h1 : ∑ y : S, |π.p y - cftpSubdist C T x₀ y| = ∑ y : S, (π.p y - cftpSubdist C T x₀ y) :=
    Finset.sum_congr rfl fun y _ => abs_of_nonneg (sub_nonneg.mpr (cftpSubdist_le_stationary C hstat T x₀ y))
  rw [h1, Finset.sum_sub_distrib, π.sum_one, sum_cftpSubdist_eq_probEvent_coalesced, probEvent_compl]

/-- **Horizon Monotonicity of `cftpSubdist` (`cftpSubdist_mono_horizon`):**
Adding deeper backward history (`T₁ → T₁ + T₂`) monotonically increases `cftpSubdist` toward `π`. -/
theorem cftpSubdist_mono_horizon {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (T₁ T₂ : Nat) (x₀ y : S) :
    cftpSubdist C T₁ x₀ y ≤ cftpSubdist C (T₁ + T₂) x₀ y := by
  have hsum :
      cftpSubdist C T₁ x₀ y =
        ∑ p : (Fin T₁ → U) × (Fin T₂ → U),
          if coalesced C.f T₁ p.1 = true ∧ cftpOut C.f T₁ p.1 x₀ = y then
            (iidDist C.μ T₁).p p.1 * (iidDist C.μ T₂).p p.2
          else 0 := by
    rw [Fintype.sum_prod_type]
    unfold cftpSubdist
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    by_cases h : coalesced C.f T₁ u₁ = true ∧ cftpOut C.f T₁ u₁ x₀ = y
    · simp only [h.1, h.2, and_self, ↓reduceIte]
      rw [← Finset.mul_sum, (iidDist C.μ T₂).sum_one, mul_one]
    · simp [h]
  rw [hsum]
  unfold cftpSubdist
  rw [← Equiv.sum_comp (finAddEquiv U T₁ T₂).symm]
  refine Finset.sum_le_sum fun p _ => ?_
  have hp := (finAddEquiv U T₁ T₂).apply_symm_apply p
  have hfac := iidDist_add_factor C.μ T₁ T₂ ((finAddEquiv U T₁ T₂).symm p)
  rw [hp] at hfac
  have hp1 : (fun i => (finAddEquiv U T₁ T₂).symm p (Fin.castAdd T₂ i)) = p.1 := by
    funext i; exact congrFun (congrArg Prod.fst hp) i
  by_cases h1 : coalesced C.f T₁ p.1 = true ∧ cftpOut C.f T₁ p.1 x₀ = y
  · have hc1 : coalesced C.f T₁ (fun i => (finAddEquiv U T₁ T₂).symm p (Fin.castAdd T₂ i)) = true := by
      rw [hp1]; exact h1.1
    obtain ⟨hc_ext, hout_ext⟩ := bwdEval_coalesced_extend C.f T₁ T₂ _ x₀ hc1
    have hout : cftpOut C.f (T₁ + T₂) ((finAddEquiv U T₁ T₂).symm p) x₀ = y := by
      change bwdEval C.f (T₁ + T₂) _ x₀ = y
      rw [hout_ext x₀, hp1]
      exact h1.2
    simp only [h1, hc_ext, hout, and_self, ↓reduceIte, hfac, le_refl]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact (iidDist C.μ (T₁ + T₂)).nonneg _
    · exact le_rfl

/-- Conditional distribution of Propp–Wilson CFTP aborted/truncated at finite horizon `T`,
defined whenever `0 < Pr[coalesced C.f T]`. -/
def cftpCondDist {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (C : RandomMapChain S U) (T : Nat) (x₀ : S)
    (hpos : 0 < probEvent (iidDist C.μ T) (coalesced C.f T)) : RatDist S where
  p y := cftpSubdist C T x₀ y / probEvent (iidDist C.μ T) (coalesced C.f T)
  nonneg y := div_nonneg (cftpSubdist_nonneg C T x₀ y) (le_of_lt hpos)
  sum_one := by
    rw [← Finset.sum_div, sum_cftpSubdist_eq_probEvent_coalesced]
    exact div_self (ne_of_gt hpos)

/-- Point mass of `cftpCondDist C T x₀ hpos`. -/
@[simp] theorem cftpCondDist_apply {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (T : Nat) (x₀ : S)
    (hpos : 0 < probEvent (iidDist C.μ T) (coalesced C.f T)) (y : S) :
    (cftpCondDist C T x₀ hpos).p y =
      cftpSubdist C T x₀ y / probEvent (iidDist C.μ T) (coalesced C.f T) := rfl

/-- **Conditional Truncation TV-Error Bound (`tvDist_cftpCondDist_le`):**
For any horizon `T` with `p_T = Pr[C_T] > 0`, the conditional bias satisfies
`tvDist (cftpCondDist C T x₀ hpos) π ≤ 1 - p_T = Pr[¬ C_T]`. -/
theorem tvDist_cftpCondDist_le {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) {π : RatDist S}
    (hstat : IsStationary C.inducedKernel π) (T : Nat) (x₀ : S)
    (hpos : 0 < probEvent (iidDist C.μ T) (coalesced C.f T)) :
    tvDist (cftpCondDist C T x₀ hpos) π ≤
      1 - probEvent (iidDist C.μ T) (coalesced C.f T) := by
  set pC := probEvent (iidDist C.μ T) (coalesced C.f T)
  have hpt : (cftpCondDist C T x₀ hpos).p = fun y => cftpSubdist C T x₀ y / pC := rfl
  have hl1 : l1Dist (cftpCondDist C T x₀ hpos) π ≤ 2 * (1 - pC) := by
    unfold l1Dist
    have htri : ∀ y : S, |(cftpCondDist C T x₀ hpos).p y - π.p y| ≤
        (π.p y - cftpSubdist C T x₀ y) + (1 / pC - 1) * cftpSubdist C T x₀ y := fun y => by
      have hdom := cftpSubdist_le_stationary C hstat T x₀ y
      have hnn := cftpSubdist_nonneg C T x₀ y
      have hpC_le : pC ≤ 1 := probEvent_le_one _ _
      have hcoef : 0 ≤ 1 / pC - 1 := sub_nonneg.mpr ((one_le_div hpos).mpr hpC_le)
      have hrew : (cftpCondDist C T x₀ hpos).p y - π.p y =
          (1 / pC - 1) * cftpSubdist C T x₀ y - (π.p y - cftpSubdist C T x₀ y) := by
        rw [hpt]; field_simp [ne_of_gt hpos]; ring
      rw [hrew]
      have h1 := abs_sub ((1 / pC - 1) * cftpSubdist C T x₀ y) (π.p y - cftpSubdist C T x₀ y)
      rw [abs_of_nonneg (mul_nonneg hcoef hnn), abs_of_nonneg (sub_nonneg.mpr hdom)] at h1
      linarith
    calc
      ∑ y : S, |(cftpCondDist C T x₀ hpos).p y - π.p y|
          ≤ ∑ y : S, ((π.p y - cftpSubdist C T x₀ y) + (1 / pC - 1) * cftpSubdist C T x₀ y) :=
            Finset.sum_le_sum fun y _ => htri y
      _ = (∑ y : S, (π.p y - cftpSubdist C T x₀ y)) +
            (1 / pC - 1) * (∑ y : S, cftpSubdist C T x₀ y) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 - pC) + (1 / pC - 1) * pC := by
          rw [Finset.sum_sub_distrib, π.sum_one, sum_cftpSubdist_eq_probEvent_coalesced]
      _ = 2 * (1 - pC) := by field_simp [ne_of_gt hpos]; ring
  unfold tvDist
  linarith

/-- **Propp–Wilson Unbounded Exactness Theorem (`proppWilson_unbounded_cftp_exact`):**
If `δ = Pr[C_{T₀}] > 0`, then at multiples `k * T₀` of the doubling/block horizon:
1. Non-coalescence decays geometrically: `Pr[¬ C_{k T₀}] ≤ (1 - δ)^k`;
2. `0 ≤ π(y) - cftpSubdist(k T₀, y)` and total L1 defect is at most `(1 - δ)^k`;
3. Conditional truncated bias `tvDist (cftpCondDist (k T₀)) π ≤ (1 - δ)^k`. -/
theorem proppWilson_unbounded_cftp_exact {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) {π : RatDist S}
    (hstat : IsStationary C.inducedKernel π) (T₀ : Nat) (x₀ : S)
    (hpos : 0 < probEvent (iidDist C.μ T₀) (coalesced C.f T₀)) :
    let δ := probEvent (iidDist C.μ T₀) (coalesced C.f T₀)
    ∀ k : Nat, 1 ≤ k →
      probEvent (iidDist C.μ (k * T₀)) (fun us => !coalesced C.f (k * T₀) us) ≤ (1 - δ) ^ k ∧
      (∑ y : S, |π.p y - cftpSubdist C (k * T₀) x₀ y| ≤ (1 - δ) ^ k) ∧
      ∃ hpk : 0 < probEvent (iidDist C.μ (k * T₀)) (coalesced C.f (k * T₀)),
        tvDist (cftpCondDist C (k * T₀) x₀ hpk) π ≤ (1 - δ) ^ k := by
  intro δ k hk
  have hnc_eq : probEvent (iidDist C.μ T₀) (fun us => !coalesced C.f T₀ us) = 1 - δ :=
    probEvent_compl _ _
  have hpow := probEvent_not_coalesced_pow_le C T₀ k
  rw [hnc_eq] at hpow
  have hl1 := sum_sub_cftpSubdist_eq_not_coalesced C hstat (k * T₀) x₀
  have hpk : 0 < probEvent (iidDist C.μ (k * T₀)) (coalesced C.f (k * T₀)) := by
    have hδ_le : δ ≤ 1 := probEvent_le_one _ _
    have hcomp := probEvent_compl (iidDist C.μ (k * T₀)) (coalesced C.f (k * T₀))
    have hlt1 : (1 - δ) ^ k < 1 := by
      have h1d0 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le
      have h1d1 : 1 - δ < 1 := sub_lt_self 1 hpos
      exact pow_lt_one₀ h1d0 h1d1 (Nat.ne_of_gt hk)
    linarith
  have htv := tvDist_cftpCondDist_le C hstat (k * T₀) x₀ hpk
  have hcomp := probEvent_compl (iidDist C.μ (k * T₀)) (coalesced C.f (k * T₀))
  refine ⟨hpow, hl1.le.trans hpow, hpk, ?_⟩
  linarith

/-- Elementary rational geometric decay: if `0 ≤ x < 1` and `0 < ε`, then `∃ k ≥ 1, x^k ≤ ε`. -/
theorem rat_pow_eventually_le {x ε : ℚ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hε : 0 < ε) :
    ∃ k : Nat, 1 ≤ k ∧ x ^ k ≤ ε := by
  by_cases hz : x = 0
  · exact ⟨1, le_rfl, by subst hz; simp [le_of_lt hε]⟩
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hz)
    let r : ℚ := (1 - x) / x
    have hr_pos : 0 < r := div_pos (sub_pos.mpr hx1) hx_pos
    have hbern : ∀ n : Nat, 1 + (n : ℚ) * r ≤ (1 + r) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          have hrn : 0 ≤ (n : ℚ) * r ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg r)
          nlinarith
    have h1rx : (1 + r) * x = 1 := by
      dsimp only [r]
      field_simp [ne_of_gt hx_pos]
      ring
    let k : Nat := max 1 (1 / (ε * r)).ceil.toNat
    have hk_ge : 1 ≤ k := le_max_left 1 _
    have hk_real : 1 / (ε * r) ≤ (k : ℚ) := by
      have hc : 1 / (ε * r) ≤ ((1 / (ε * r)).ceil : ℚ) := Rat.le_ceil
      have hto : ((1 / (ε * r)).ceil : ℚ) ≤ ((1 / (ε * r)).ceil.toNat : ℚ) := by
        exact_mod_cast Int.self_le_toNat _
      have hm : ((1 / (ε * r)).ceil.toNat : ℚ) ≤ (k : ℚ) := by
        exact_mod_cast le_max_right 1 (1 / (ε * r)).ceil.toNat
      exact hc.trans (hto.trans hm)
    have hkr : 1 / ε ≤ (k : ℚ) * r := by
      rw [div_le_iff₀ hε]
      have h1 : 1 ≤ (k : ℚ) * (ε * r) := (div_le_iff₀ (mul_pos hε hr_pos)).mp hk_real
      linarith
    have h1kr_pos : 0 < 1 + (k : ℚ) * r := by positivity
    have hmul1 : (1 + (k : ℚ) * r) * x ^ k ≤ 1 := by
      calc
        (1 + (k : ℚ) * r) * x ^ k ≤ (1 + r) ^ k * x ^ k :=
          mul_le_mul_of_nonneg_right (hbern k) (pow_nonneg hx0 k)
        _ = ((1 + r) * x) ^ k := (mul_pow _ _ k).symm
        _ = 1 := by rw [h1rx, one_pow]
    have hxle : x ^ k ≤ 1 / (1 + (k : ℚ) * r) := (le_div_iff₀ h1kr_pos).mpr (by linarith)
    have hinv : 1 / (1 + (k : ℚ) * r) ≤ ε := by
      rw [div_le_iff₀ h1kr_pos]
      have hkr' : 1 ≤ (k : ℚ) * r * ε := (div_le_iff₀ hε).mp hkr
      linarith
    exact ⟨k, hk_ge, hxle.trans hinv⟩

/-- **Unique Stationarity from Finite-Time Coalescence (`coalesce_implies_unique_stationary`):**
Any Markov chain admitting a backward random-map coupling with positive coalescence probability at
some finite horizon `T₀` has at most one stationary distribution. -/
theorem coalesce_implies_unique_stationary {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Nonempty S] (C : RandomMapChain S U) (T₀ : Nat)
    (hpos : 0 < probEvent (iidDist C.μ T₀) (coalesced C.f T₀))
    {pi1 pi2 : RatDist S} (h1 : IsStationary C.inducedKernel pi1)
    (h2 : IsStationary C.inducedKernel pi2) : pi1 = pi2 := by
  classical
  let x₀ : S := Classical.arbitrary S
  set δ := probEvent (iidDist C.μ T₀) (coalesced C.f T₀)
  have hδ1 : δ ≤ 1 := probEvent_le_one _ _
  have hbound : ∀ k : Nat, 1 ≤ k → tvDist pi1 pi2 ≤ 2 * (1 - δ) ^ k := fun k hk => by
    obtain ⟨_, _, hpk, htv1⟩ := proppWilson_unbounded_cftp_exact C h1 T₀ x₀ hpos k hk
    obtain ⟨_, _, _, htv2⟩ := proppWilson_unbounded_cftp_exact C h2 T₀ x₀ hpos k hk
    have htri := tvDist_triangle pi1 (cftpCondDist C (k * T₀) x₀ hpk) pi2
    rw [tvDist_symm pi1 (cftpCondDist C (k * T₀) x₀ hpk)] at htri
    have htv2' : tvDist (cftpCondDist C (k * T₀) x₀ hpk) pi2 ≤ (1 - δ) ^ k := htv2
    linarith
  have htv0 : tvDist pi1 pi2 = 0 := by
    by_contra hne
    have hgt : 0 < tvDist pi1 pi2 := lt_of_le_of_ne (tvDist_nonneg _ _) (Ne.symm hne)
    have h1d0 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    have h1d1 : 1 - δ < 1 := sub_lt_self 1 hpos
    obtain ⟨k, hk1, hk_le⟩ := rat_pow_eventually_le h1d0 h1d1 (div_pos hgt (by norm_num : (0 : ℚ) < 4))
    have hb := hbound k hk1
    linarith
  exact (tvDist_eq_zero_iff pi1 pi2).mp htv0

end MonotoneGrandCoupling

/-! ## Section 3: Exact `T = 2` Patience-Bias Counterexample (`TV_bias = 5/24`) & Forward Contrast -/

section PatienceBiasCounterexample

/-- Monotone step function on `Fin 3` (`0 < 1 < 2`) realizing `patienceChain`:
- `u = 0` (`prob 1/2`): `(0, 0, 1)`
- `u = 1` (`prob 1/3`): `(1, 2, 2)`
- `u = 2` (`prob 1/6`): `(1, 1, 2)`. -/
def patienceStep (x u : Fin 3) : Fin 3 :=
  match u.1, x.1 with
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, _ => 1
  | 1, 0 => 1
  | 1, 1 => 2
  | 1, _ => 2
  | _, 0 => 1
  | _, 1 => 1
  | _, _ => 2

/-- Innovation law `(1/2, 1/3, 1/6)` on `Fin 3` for the `T = 2` patience-bias chain. -/
def patienceMu : RatDist (Fin 3) where
  p u := match u.1 with | 0 => 1 / 2 | 1 => 1 / 3 | _ => 1 / 6
  nonneg u := by fin_cases u <;> norm_num
  sum_one := by rw [Fin.sum_univ_three]; norm_num

/-- Complete `3`-state reversible monotone `RandomMapChain` exhibiting `T = 2` abort bias `5/24`. -/
def patienceChain : RandomMapChain (Fin 3) (Fin 3) where
  f := patienceStep
  μ := patienceMu

/-- Exact stationary distribution `π = [3/8, 3/8, 1/4]` of `patienceChain`. -/
def patiencePi : RatDist (Fin 3) where
  p x := match x.1 with | 0 => 3 / 8 | 1 => 3 / 8 | _ => 1 / 4
  nonneg x := by fin_cases x <;> norm_num
  sum_one := by rw [Fin.sum_univ_three]; norm_num

/-- Every point mass of `patiencePi` is strictly positive (`> 0`). -/
theorem patiencePi_pos (x : Fin 3) : 0 < patiencePi.p x := by
  fin_cases x <;> norm_num [patiencePi]

/-- Every innovation map `patienceStep · u` is monotone on `Fin 3`. -/
theorem patienceChain_monotone : IsMonotoneStep patienceChain.f := by
  intro u x y hxy
  fin_cases u <;> fin_cases x <;> fin_cases y <;> simp_all [patienceChain, patienceStep]

/-- `patienceChain.inducedKernel` is reversible with respect to `patiencePi`. -/
theorem patienceChain_reversible : IsReversible patienceChain.inducedKernel patiencePi := by
  intro x y
  fin_cases x <;> fin_cases y <;>
    simp [patienceChain, RandomMapChain.inducedKernel, mapDist, patienceStep, patienceMu,
      patiencePi, Fin.sum_univ_three] <;> norm_num

/-- `patiencePi` is stationary for `patienceChain.inducedKernel`. -/
theorem patienceChain_stationary : IsStationary patienceChain.inducedKernel patiencePi :=
  reversible_implies_stationary patienceChain_reversible

/-- Exact `2`-step coalescence probability of `patienceChain` is `1/2 > 0`. -/
theorem patienceChain_T2_coal_prob :
    probEvent (iidDist patienceChain.μ 2) (coalesced patienceChain.f 2) = 1 / 2 := by
  have hsum : ∀ g : (Fin 2 → Fin 3) → ℚ,
      ∑ us : Fin 2 → Fin 3, g us =
        ∑ a : Fin 3, ∑ b : Fin 3, g (fun i => if i = 0 then a else b) := fun g => by
    let e : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨a, b⟩ => rfl
        right_inv := fun f => by funext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rfl
  unfold probEvent
  rw [hsum]
  simp only [Fin.sum_univ_three, iidDist_apply, Fin.prod_univ_two, patienceChain, patienceMu]
  have h00 : coalesced patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 0) = true := by decide
  have h01 : coalesced patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 1) = false := by decide
  have h02 : coalesced patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 2) = false := by decide
  have h10 : coalesced patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 0) = false := by decide
  have h11 : coalesced patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 1) = true := by decide
  have h12 : coalesced patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 2) = true := by decide
  have h20 : coalesced patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 0) = true := by decide
  have h21 : coalesced patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 1) = false := by decide
  have h22 : coalesced patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 2) = false := by decide
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, ↓reduceIte, Bool.false_eq_true]
  norm_num

/-- Exact conditional distribution `[1/2, 1/6, 1/3]` when aborting `patienceChain` at `T = 2`. -/
def patienceAbortDist : RatDist (Fin 3) :=
  cftpCondDist patienceChain 2 0 (by rw [patienceChain_T2_coal_prob]; norm_num)

/-- **Exact Patience-Bias Counterexample (`patienceChain_T2_abort_tv_bias`):**
Truncating/aborting Propp–Wilson CFTP on `patienceChain` at `T = 2` (despite `Pr[C_2] = 1/2`
and exact monotonicity/reversibility) shifts the conditional distribution from
`π = [3/8, 3/8, 1/4]` to `[1/2, 1/6, 1/3]`, incurring exact bias `tvDist = 5/24 > 0`. -/
theorem patienceChain_T2_abort_tv_bias :
    patienceAbortDist.p 0 = 1 / 2 ∧
    patienceAbortDist.p 1 = 1 / 6 ∧
    patienceAbortDist.p 2 = 1 / 3 ∧
    tvDist patienceAbortDist patiencePi = 5 / 24 ∧
    (0 : ℚ) < tvDist patienceAbortDist patiencePi := by
  have hsum : ∀ g : (Fin 2 → Fin 3) → ℚ,
      ∑ us : Fin 2 → Fin 3, g us =
        ∑ a : Fin 3, ∑ b : Fin 3, g (fun i => if i = 0 then a else b) := fun g => by
    let e : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨a, b⟩ => rfl
        right_inv := fun f => by funext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rfl
  have hp0 : patienceAbortDist.p 0 = 1 / 2 := by
    change cftpSubdist patienceChain 2 0 0 /
        probEvent (iidDist patienceChain.μ 2) (coalesced patienceChain.f 2) = 1 / 2
    rw [patienceChain_T2_coal_prob]
    unfold cftpSubdist cftpOut
    rw [hsum]
    simp only [Fin.sum_univ_three, iidDist_apply, Fin.prod_univ_two, patienceChain, patienceMu]
    have e00 : (coalesced patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 0) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 0) 0 = 0) := by decide
    have e01 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 1) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 1) 0 = 0) := by decide
    have e02 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 2) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 2) 0 = 0) := by decide
    have e10 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 0) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 0) 0 = 0) := by decide
    have e11 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 1) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 1) 0 = 0) := by decide
    have e12 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 2) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 2) 0 = 0) := by decide
    have e20 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 0) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 0) 0 = 0) := by decide
    have e21 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 1) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 1) 0 = 0) := by decide
    have e22 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 2) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 2) 0 = 0) := by decide
    simp only [e00, e01, e02, e10, e11, e12, e20, e21, e22, ↓reduceIte]
    norm_num
  have hp1 : patienceAbortDist.p 1 = 1 / 6 := by
    change cftpSubdist patienceChain 2 0 1 /
        probEvent (iidDist patienceChain.μ 2) (coalesced patienceChain.f 2) = 1 / 6
    rw [patienceChain_T2_coal_prob]
    unfold cftpSubdist cftpOut
    rw [hsum]
    simp only [Fin.sum_univ_three, iidDist_apply, Fin.prod_univ_two, patienceChain, patienceMu]
    have e00 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 0) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 0) 0 = 1) := by decide
    have e01 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 1) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 1) 0 = 1) := by decide
    have e02 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 2) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 2) 0 = 1) := by decide
    have e10 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 0) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 0) 0 = 1) := by decide
    have e11 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 1) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 1) 0 = 1) := by decide
    have e12 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 2) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 2) 0 = 1) := by decide
    have e20 : (coalesced patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 0) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 0) 0 = 1) := by decide
    have e21 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 1) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 1) 0 = 1) := by decide
    have e22 : ¬ (coalesced patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 2) = true ∧
        bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 2) 0 = 1) := by decide
    simp only [e00, e01, e02, e10, e11, e12, e20, e21, e22, ↓reduceIte]
    norm_num
  have hp2 : patienceAbortDist.p 2 = 1 / 3 := by
    have hsum1 : patienceAbortDist.p 0 + patienceAbortDist.p 1 + patienceAbortDist.p 2 = 1 := by
      have hs := patienceAbortDist.sum_one
      rw [Fin.sum_univ_three] at hs
      linarith
    linarith
  have htv : tvDist patienceAbortDist patiencePi = 5 / 24 := by
    unfold tvDist l1Dist
    rw [Fin.sum_univ_three, hp0, hp1, hp2]
    simp only [patiencePi]
    norm_num
  refine ⟨hp0, hp1, hp2, htv, by rw [htv]; norm_num⟩

/-- **Forward-vs-Backward Freezing Contrast (`fwdEval_coalesce_not_frozen`):**
On the `2`-state constant-map chain (`f x b = b`), forward coupling (`fwdEval`) coalesces at
`T = 1` (`0 ↦ false, 1 ↦ false`) yet jumps away at `T = 2` (`fwdEval f u 2 x = true ≠ false`),
whereas backward CFTP (`bwdEval`) freezes permanently once coalesced at `T = 1`. -/
theorem fwdEval_coalesce_not_frozen :
    let f : Bool → Bool → Bool := fun _ b => b
    let u : Fin 2 → Bool := fun i => if i = 0 then false else true
    (∀ x y : Bool, fwdEval f 1 (fun i => u i.castSucc) x =
        fwdEval f 1 (fun i => u i.castSucc) y) ∧
    (∀ x : Bool, fwdEval f 2 u x ≠ fwdEval f 1 (fun i => u i.castSucc) x) ∧
    (∀ x : Bool, bwdEval f 2 u x = bwdEval f 1 (fun i => u i.castSucc) x) := by
  decide

end PatienceBiasCounterexample

/-! ## Section 4: Rigorous Contrast & Debunk of Letac `ρ`-Contraction (`Diaconis–Freedman '99`) -/

section LetacContractionContrast

/-- **Letac / Diaconis–Freedman '99 Exponential Diameter Bound (`letac_contraction_diameter_le`):**
For any `ρ`-Lipschitz family of maps `f : ℚ → U → ℚ` (`0 ≤ ρ`), `T` backward iterates shrink
pairwise state distance by at most `ρ ^ T`. -/
theorem letac_contraction_diameter_le {U : Type} {f : ℚ → U → ℚ} {ρ : ℚ} (hρ : 0 ≤ ρ)
    (hlip : ∀ u x y, |f x u - f y u| ≤ ρ * |x - y|) :
    ∀ (T : Nat) (us : Fin T → U) (x y : ℚ),
      |bwdEval f T us x - bwdEval f T us y| ≤ ρ ^ T * |x - y|
  | 0, _, _x, _y => by simp [bwdEval]
  | T + 1, us, x, y => by
      change |bwdEval f T (fun i => us i.castSucc) (f x (us (Fin.last T))) -
        bwdEval f T (fun i => us i.castSucc) (f y (us (Fin.last T)))| ≤ _
      calc
        |bwdEval f T (fun i => us i.castSucc) (f x (us (Fin.last T))) -
            bwdEval f T (fun i => us i.castSucc) (f y (us (Fin.last T)))|
            ≤ ρ ^ T * |f x (us (Fin.last T)) - f y (us (Fin.last T))| :=
              letac_contraction_diameter_le hρ hlip T _ _ _
        _ ≤ ρ ^ T * (ρ * |x - y|) :=
            mul_le_mul_of_nonneg_left (hlip _ x y) (pow_nonneg hρ T)
        _ = ρ ^ (T + 1) * |x - y| := by rw [pow_succ]; ring

/-- **No Finite-Time Exact Coalescence for Injective Contractions
(`letac_injective_no_finite_coalescence`):**
Whenever every step map `x ↦ f x u` is injective, distinct initial states NEVER coalesce at any
finite backward horizon `T` for any seed realization `us`. -/
theorem letac_injective_no_finite_coalescence {S U : Type} {f : S → U → S}
    (hinj : ∀ u : U, Function.Injective (fun x => f x u)) :
    ∀ (T : Nat) (us : Fin T → U) {x y : S}, x ≠ y → bwdEval f T us x ≠ bwdEval f T us y
  | 0, _, _, _, hne => hne
  | T + 1, us, _x, _y, hne =>
      letac_injective_no_finite_coalescence hinj T (fun i => us i.castSucc)
        (fun heq => hne (hinj (us (Fin.last T)) heq))

/-- Canonical binary Letac `1/2`-contraction `x ↦ x / 2 + b / 2` (`Diaconis–Freedman '99`). -/
def letacBinaryStep (x : ℚ) (b : Bool) : ℚ :=
  x / 2 + if b then 1 / 2 else 0

/-- Canonical ternary Letac `1/3`-contraction `x ↦ x / 3 + u / 3`. -/
def letacTernaryStep (x : ℚ) (u : Fin 3) : ℚ :=
  x / 3 + (u.1 : ℚ) / 3

/-- Every step of `letacBinaryStep` is `(1/2)`-Lipschitz and strictly injective. -/
theorem letacBinaryStep_contraction_and_inj :
    (∀ b x y, |letacBinaryStep x b - letacBinaryStep y b| = (1 / 2 : ℚ) * |x - y|) ∧
    (∀ b, Function.Injective (fun x => letacBinaryStep x b)) := by
  constructor
  · intro b x y
    unfold letacBinaryStep
    have heq : (x / 2 + (if b then (1 / 2 : ℚ) else 0)) -
        (y / 2 + (if b then (1 / 2 : ℚ) else 0)) = (1 / 2 : ℚ) * (x - y) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)]
  · intro b x y hxy
    unfold letacBinaryStep at hxy
    linarith

/-- Exact affine linearity of `letacBinaryStep` iterates. -/
private theorem letacBinary_affine :
    ∀ (T : Nat) (us : Fin T → Bool) (z : ℚ),
      bwdEval letacBinaryStep T us z =
        (1 / 2 : ℚ) ^ T * z + bwdEval letacBinaryStep T us 0
  | 0, _, z => by simp [bwdEval]
  | T + 1, us, z => by
      have h1 := letacBinary_affine T (fun i => us i.castSucc) (letacBinaryStep z (us (Fin.last T)))
      have h0 := letacBinary_affine T (fun i => us i.castSucc) (letacBinaryStep 0 (us (Fin.last T)))
      change bwdEval letacBinaryStep T (fun i => us i.castSucc)
          (letacBinaryStep z (us (Fin.last T))) =
        (1 / 2 : ℚ) ^ (T + 1) * z +
          bwdEval letacBinaryStep T (fun i => us i.castSucc)
            (letacBinaryStep 0 (us (Fin.last T)))
      rw [h1, h0]
      unfold letacBinaryStep
      rw [pow_succ]
      ring

/-- Exact affine linearity of `letacTernaryStep` iterates. -/
private theorem letacTernary_affine :
    ∀ (T : Nat) (us : Fin T → Fin 3) (z : ℚ),
      bwdEval letacTernaryStep T us z =
        (1 / 3 : ℚ) ^ T * z + bwdEval letacTernaryStep T us 0
  | 0, _, z => by simp [bwdEval]
  | T + 1, us, z => by
      have h1 := letacTernary_affine T (fun i => us i.castSucc) (letacTernaryStep z (us (Fin.last T)))
      have h0 := letacTernary_affine T (fun i => us i.castSucc) (letacTernaryStep 0 (us (Fin.last T)))
      change bwdEval letacTernaryStep T (fun i => us i.castSucc)
          (letacTernaryStep z (us (Fin.last T))) =
        (1 / 3 : ℚ) ^ (T + 1) * z +
          bwdEval letacTernaryStep T (fun i => us i.castSucc)
            (letacTernaryStep 0 (us (Fin.last T)))
      rw [h1, h0]
      unfold letacTernaryStep
      rw [pow_succ]
      ring

/-- **Exact Diameter Without Finite-Time Coalescence (`letacBinary_t10_nonzero`):**
For `letacBinaryStep`:
1. Every `T` and every `us` satisfies `|bwdEval T us x - bwdEval T us y| = (1 / 2)^T * |x - y|`;
2. At `T = 10`, the diameter equals `2^{-10} = 1 / 1024 > 0` across ALL trajectories;
3. For every `T` and `us`, `2^T * bwdEval T us 0` is an integer, so `bwdEval T us 0 ≠ 1 / 3`;
4. Similarly, `letacTernaryStep` at `T = 10` leaves diameter `3^{-10} = 1 / 59049 > 0`. -/
theorem letacBinary_t10_nonzero :
    (∀ (T : Nat) (us : Fin T → Bool) (x y : ℚ),
      |bwdEval letacBinaryStep T us x - bwdEval letacBinaryStep T us y| =
        (1 / 2 : ℚ) ^ T * |x - y|) ∧
    (∀ us : Fin 10 → Bool,
      |bwdEval letacBinaryStep 10 us 1 - bwdEval letacBinaryStep 10 us 0| = 1 / 1024 ∧
      (0 : ℚ) < |bwdEval letacBinaryStep 10 us 1 - bwdEval letacBinaryStep 10 us 0| ∧
      bwdEval letacBinaryStep 10 us 1 ≠ bwdEval letacBinaryStep 10 us 0) ∧
    (∀ (T : Nat) (us : Fin T → Bool), ∃ k : Nat, (k : ℚ) = (2 : ℚ) ^ T * bwdEval letacBinaryStep T us 0) ∧
    (∀ (T : Nat) (us : Fin T → Bool), bwdEval letacBinaryStep T us 0 ≠ (1 / 3 : ℚ)) ∧
    (∀ us : Fin 10 → Fin 3,
      |bwdEval letacTernaryStep 10 us 1 - bwdEval letacTernaryStep 10 us 0| = 1 / 59049 ∧
      (0 : ℚ) < |bwdEval letacTernaryStep 10 us 1 - bwdEval letacTernaryStep 10 us 0|) := by
  have hbin : ∀ (T : Nat) (us : Fin T → Bool) (x y : ℚ),
      |bwdEval letacBinaryStep T us x - bwdEval letacBinaryStep T us y| =
        (1 / 2 : ℚ) ^ T * |x - y| := fun T us x y => by
    rw [letacBinary_affine T us x, letacBinary_affine T us y]
    have heq : ((1 / 2 : ℚ) ^ T * x + bwdEval letacBinaryStep T us 0) -
        ((1 / 2 : ℚ) ^ T * y + bwdEval letacBinaryStep T us 0) = (1 / 2 : ℚ) ^ T * (x - y) := by ring
    rw [heq, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) T)]
  have hdyadic : ∀ (T : Nat) (us : Fin T → Bool),
      ∃ k : Nat, (k : ℚ) = (2 : ℚ) ^ T * bwdEval letacBinaryStep T us 0 := by
    intro T
    induction T with
    | zero => intro us; exact ⟨0, by simp [bwdEval]⟩
    | succ T ih =>
        intro us
        obtain ⟨k, hk⟩ := ih (fun i => us i.castSucc)
        change ∃ m : Nat, (m : ℚ) = (2 : ℚ) ^ (T + 1) *
            bwdEval letacBinaryStep T (fun i => us i.castSucc) (letacBinaryStep 0 (us (Fin.last T)))
        rw [letacBinary_affine T (fun i => us i.castSucc) (letacBinaryStep 0 (us (Fin.last T)))]
        by_cases hb : us (Fin.last T) = true
        · refine ⟨1 + 2 * k, ?_⟩
          have h0 : letacBinaryStep 0 (us (Fin.last T)) = 1 / 2 := by simp [letacBinaryStep, hb]
          have hpow : (1 / 2 : ℚ) ^ T * (2 : ℚ) ^ T = 1 := by rw [← mul_pow]; norm_num
          have hmul : (2 : ℚ) ^ (T + 1) *
              ((1 / 2 : ℚ) ^ T * (1 / 2) + bwdEval letacBinaryStep T (fun i => us i.castSucc) 0) =
              ((1 / 2 : ℚ) ^ T * (2 : ℚ) ^ T) +
                2 * ((2 : ℚ) ^ T * bwdEval letacBinaryStep T (fun i => us i.castSucc) 0) := by
            rw [pow_succ]; ring
          rw [h0, hmul, hpow, ← hk]
          push_cast; ring
        · refine ⟨2 * k, ?_⟩
          have hbf : us (Fin.last T) = false := Bool.eq_false_iff.mpr hb
          have h0 : letacBinaryStep 0 (us (Fin.last T)) = 0 := by simp [letacBinaryStep, hbf]
          rw [h0, Nat.cast_mul, hk, pow_succ]
          push_cast
          ring
  have hnot_third : ∀ (T : Nat) (us : Fin T → Bool),
      bwdEval letacBinaryStep T us 0 ≠ (1 / 3 : ℚ) := by
    intro T us heq
    obtain ⟨k, hk⟩ := hdyadic T us
    rw [heq] at hk
    have hnat : 3 * k = 2 ^ T := by
      have hq : ((3 * k : Nat) : ℚ) = ((2 ^ T : Nat) : ℚ) := by push_cast; linarith
      exact Nat.cast_injective hq
    have hmod : (3 * k) % 3 = 0 := by omega
    rw [hnat] at hmod
    have hpow : 2 ^ T % 3 ≠ 0 := by
      have hndvd : ¬ (3 ∣ 2 ^ T) := by
        intro hdvd
        have hp : Nat.Prime 3 := by decide
        exact absurd (hp.dvd_of_dvd_pow hdvd) (by decide)
      exact fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    exact hpow hmod
  have ht10_bin : ∀ us : Fin 10 → Bool,
      |bwdEval letacBinaryStep 10 us 1 - bwdEval letacBinaryStep 10 us 0| = 1 / 1024 ∧
      (0 : ℚ) < |bwdEval letacBinaryStep 10 us 1 - bwdEval letacBinaryStep 10 us 0| ∧
      bwdEval letacBinaryStep 10 us 1 ≠ bwdEval letacBinaryStep 10 us 0 := by
    intro us
    have hd : |bwdEval letacBinaryStep 10 us 1 - bwdEval letacBinaryStep 10 us 0| = 1 / 1024 := by
      rw [hbin 10 us 1 0]
      norm_num
    refine ⟨hd, by rw [hd]; norm_num, ?_⟩
    intro heq
    rw [heq, sub_self, abs_zero] at hd
    norm_num at hd
  have ht10_ter : ∀ us : Fin 10 → Fin 3,
      |bwdEval letacTernaryStep 10 us 1 - bwdEval letacTernaryStep 10 us 0| = 1 / 59049 ∧
      (0 : ℚ) < |bwdEval letacTernaryStep 10 us 1 - bwdEval letacTernaryStep 10 us 0| := by
    intro us
    have hd : |bwdEval letacTernaryStep 10 us 1 - bwdEval letacTernaryStep 10 us 0| = 1 / 59049 := by
      have h1 := letacTernary_affine 10 us 1
      rw [h1]
      have heq : ((1 / 3 : ℚ) ^ 10 * 1 + bwdEval letacTernaryStep 10 us 0) -
          bwdEval letacTernaryStep 10 us 0 = (1 / 3 : ℚ) ^ 10 := by ring
      rw [heq, abs_of_nonneg (pow_nonneg (by norm_num) 10)]
      norm_num
    exact ⟨hd, by rw [hd]; norm_num⟩
  exact ⟨hbin, ht10_bin, hdyadic, hnot_third, ht10_ter⟩

end LetacContractionContrast

end PNP.ProppWilsonMonotoneCFTPCore
