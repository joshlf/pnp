/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ForrelationQuantumQueryCore
import PNP.RazTalAC0FourierTailCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.WeightedPRGPseudodistCore
import PNP.BRRY14RegularAndKNP11PermROBPPRGCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.UnorderedROBPFourierGrowthCore

/-!
# Regular ROBP First-Level Fourier Bounds, Local Monotonization, and Bounded-Width Growth (`LPV '22`)

This module formalizes Section 2 (Lemma 18, Claim 19, Theorem 20) and the structural model
separations of Chin Ho Lee, Edward Pyne, and Salil Vadhan, *Fourier Growth of Regular Branching
Programs*, *APPROX/RANDOM 2022*, LIPIcs Vol. 245, pp. 2:1–2:21
(`doi:10.4230/LIPIcs.APPROX/RANDOM.2022.2`, ECCC TR22-034):

1. **Regular vs. State-Permutation ROBP Separation (`Section 1`):**
   - Bridges `NisanZuckermanBlockSourcePRG.ROBP`, `BRRY14RegularAndKNP11PermROBPPRGCore.IsRegularROBP`
     (uniform in-degree `= 2`), `WeightedPRGPseudodistCore.StatePermROBP`, and
     `GMRTV12PseudorandomRestrictCore.PermROBP` (arbitrary input-variable order).
   - Defines `IsStatePermROBP` (every `(layer, bit)` induces a bijection on `Fin W`) and
     `UnorderedStatePermROBP`, proving that state-permutation ROBPs are regular and closed under
     partial input restrictions (`robpRestrict`), while recording exact prefix/suffix subprograms
     `robpPrefix` (`B_{→v}`) and `robpSuffix` (`B_{v→}`) with layer-wise factorization.
2. **Exact `(T, T_+, T_-)` Parity Decomposition & Lemma 18 (`Section 2`):**
   - Proves the exact regularity counting identity `2 s = 2 |T| + |T₁|` at the final layer and
     derives the width-independent first-level bound `L_{1, 1}(B) ≤ s · Pr[B(U_n) = 0]`
     (`lpv22_lemma18_width_independent`) by induction on `n`, together with the dual width-dependent
     bound `L_{1, 1}(B) ≤ Pr[B(U_n) = 1] · (w - 1)` (`lpv22_lemma18_width_dependent`).
3. **Local Monotonization, Claim 19, and Theorem 20 (`Section 3`):**
   - Constructs `localMonotonize M`, proves it preserves `IsRegularROBP`, accepting-state count,
     all prefix reaching probabilities `μ(B_{→v})`, and all suffix acceptance probabilities
     `μ(B_{v→})`, while forcing every first-level suffix Fourier coefficient to equal its absolute
     value `|B̂_{v→}({0})| ≥ 0`.
   - Proves the exact maximum-coordinate Fourier factorization (`robp_fourierCoeff_insert_max`),
     Claim 19 (`lpv22_claim19_level_reduction`), and Theorem 20
     (`lpv22_theorem20_bounded_width_fourier`):
     `L_{1, k}(B) ≤ Pr[B(U_n) = 1] · (w - 1)^k` for every regular ROBP of width `w` and all `k`.
4. **Exact `AND_{w-1}` Sharpness & Structural Counterexamples (`Section 4`):**
   - Constructs the width-`w` permutation ROBP `andPermROBP w` computing `AND_{w-1}` and proves
     `L_{1, k}(AND_{w-1}) = Pr[AND_{w-1} = 1] · C(w - 1, k)`.
   - Proves three structural counterexamples: (a) non-regular `OR_n` violates Lemma 18 for all
     `n ≥ 2` (`n · 2^{-n} > 1 · 2^{-n}`); (b) `localMonotonize` preserves `IsRegularROBP` while
     breaking `IsStatePermROBP`; (c) partial restriction `robpRestrict` preserves `IsStatePermROBP`
     while breaking `IsRegularROBP`.
5. **Disjoint Composition (`BIJLSV '21` Thm. 31 / `LPV '22` Thm. 25) & Generalized Group Products (`Section 5`):**
   - Defines `biasRestrictPMF`, `partialDeriv`, and `disjointComp`, proving the exact random-restriction
     derivative identity `biasRestrict_expect_fourierCoeff` and disjoint-composition Fourier identity
     (`bijlsv21_lemma34_disjoint_fourierCoeff`).
   - Proves Theorem 25 (`bijlsv21_theorem31_disjoint_composition`) and defines generalized group products
     `GenGroupProduct` (Definition 15) together with Corollary 16
     (`lpv22_corollary16_group_product_fourier`): `L_{1, K}(P) ≤ Pr[P(U_n) = 1] · (ℓ · |G|)^K`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LPV22RegularROBPFirstLevelCore

open scoped BigOperators Classical
open Finset PNP.ForrelationQuantumQueryCore PNP.RazTalAC0FourierTailCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.WeightedPRGPseudodistCore
open PNP.BRRY14RegularAndKNP11PermROBPPRGCore
open PNP.GMRTV12PseudorandomRestrictCore (PermROBP)
open PNP.UnorderedROBPFourierGrowthCore

/-! ## Section 1: Regular vs. State-Permutation ROBPs & Prefix/Suffix Factorization -/

section ROBPModelsAndFactorization

/-- Number of accepting states in the final layer of `M : ROBP W n`. -/
def robpAcceptCount {W n : Nat} (M : ROBP W n) : Nat :=
  (Finset.univ.filter fun s : Fin W => M.acc s = true).card

/-- `{0, 1}`-valued real evaluation `boolToReal (robpEval M x)` of `M : ROBP W n`. -/
def robpEvalReal {W n : Nat} (M : ROBP W n) (x : Fin n → Bool) : ℝ :=
  boolToReal (robpEval M x)

/-- Uniform acceptance probability `μ(M) = 𝔼_{U_n}[M(x)]` of `M : ROBP W n`. -/
noncomputable def robpProbReal {W n : Nat} (M : ROBP W n) : ℝ :=
  uniformExpect (robpEvalReal M)

/-- Pointwise nonnegativity of `boolToReal`. -/
theorem boolToReal_nonneg (b : Bool) : (0 : ℝ) ≤ boolToReal b := by
  cases b <;> norm_num [boolToReal]

/-- Pointwise upper bound `boolToReal b ≤ 1`. -/
theorem boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> norm_num [boolToReal]

/-- `robpProbReal M` is nonnegative. -/
theorem robpProbReal_nonneg {W n : Nat} (M : ROBP W n) : 0 ≤ robpProbReal M := by
  unfold robpProbReal
  have h0 : uniformExpect (fun _ : Fin n → Bool => (0 : ℝ)) = 0 := uniformExpect_const 0
  rw [← h0]
  exact uniformExpect_mono fun x => boolToReal_nonneg _

/-- `robpProbReal M` is at most `1`. -/
theorem robpProbReal_le_one {W n : Nat} (M : ROBP W n) : robpProbReal M ≤ 1 := by
  unfold robpProbReal
  have h1 : uniformExpect (fun _ : Fin n → Bool => (1 : ℝ)) = 1 := uniformExpect_const 1
  rw [← h1]
  exact uniformExpect_mono fun x => boolToReal_le_one _

/-- Replace the accepting predicate of `M : ROBP W n` with `acc' : Fin W → Bool`. -/
def robpWithAcc {W n : Nat} (M : ROBP W n) (acc' : Fin W → Bool) : ROBP W n where
  start := M.start
  step := M.step
  acc := acc'

/-- Replacing the accepting predicate preserves `robpRunFrom`. -/
theorem robpRunFrom_robpWithAcc {W n : Nat} (M : ROBP W n) (acc' : Fin W → Bool)
    (s : Fin W) (k m : Nat) (hm : k + m ≤ n) (bits : Fin m → Bool) :
    robpRunFrom (robpWithAcc M acc') s k m hm bits = robpRunFrom M s k m hm bits := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [robpRunFrom]
      rw [ih (by omega)]
      rfl

/-- Replacing the accepting predicate preserves `IsRegularROBP`. -/
theorem isRegularROBP_robpWithAcc {W n : Nat} {M : ROBP W n} (hreg : IsRegularROBP M)
    (acc' : Fin W → Bool) : IsRegularROBP (robpWithAcc M acc') :=
  hreg

/-- State-transition-permutation ROBP predicate: for every layer `i` and input bit `b`, the state
transition `u ↦ M.step i u b` is a bijection on `Fin W` (distinct from variable-order `PermROBP`). -/
def IsStatePermROBP {W n : Nat} (M : ROBP W n) : Prop :=
  ∀ (i : Fin n) (b : Bool), Function.Bijective (fun u : Fin W => M.step i u b)

/-- Replacing the accepting predicate preserves `IsStatePermROBP`. -/
theorem isStatePermROBP_robpWithAcc {W n : Nat} {M : ROBP W n} (hp : IsStatePermROBP M)
    (acc' : Fin W → Bool) : IsStatePermROBP (robpWithAcc M acc') :=
  hp

/-- Every state-permutation ROBP is a regular ROBP (`robpInDegree M i v = 2`). -/
theorem isStatePermROBP_implies_isRegularROBP {W n : Nat} {M : ROBP W n}
    (hp : IsStatePermROBP M) : IsRegularROBP M := by
  intro i v
  unfold robpInDegree
  have hcard : ∀ b : Bool, (Finset.univ.filter fun u : Fin W => M.step i u b = v).card = 1 := by
    intro b
    obtain ⟨u₀, hu₀⟩ := (hp i b).2 v
    have hfilt : (Finset.univ.filter fun u : Fin W => M.step i u b = v) = {u₀} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => (hp i b).1 (h.trans hu₀.symm), fun h => h ▸ hu₀⟩
    rw [hfilt, Finset.card_singleton]
  rw [hcard false, hcard true]

/-- Every single-accept-state `StatePermROBP` satisfies `IsStatePermROBP`. -/
theorem statePermROBP_isStatePermROBP {W n : Nat} (P : StatePermROBP W n) :
    IsStatePermROBP P.toROBP :=
  fun i b => (P.stepPerm i b).bijective

/-- Every `StatePermROBP` has `robpAcceptCount P.toROBP = 1`. -/
theorem statePermROBP_acceptCount_eq_one {W n : Nat} (P : StatePermROBP W n) :
    robpAcceptCount P.toROBP = 1 :=
  P.acceptSet_card_eq_one

/-- Partial restriction `robpRestrict M ρ` strictly preserves `IsStatePermROBP` (unlike general
regular ROBPs, where fixing a bit can break uniform in-degree `= 2`). -/
theorem isStatePermROBP_robpRestrict {W n : Nat} {M : ROBP W n} (hp : IsStatePermROBP M)
    (ρ : Fin n → Option Bool) : IsStatePermROBP (robpRestrict M ρ) := by
  intro i b
  simpa [robpRestrict] using hp i ((ρ i).getD b)

/-- Unordered state-transition-permutation ROBP of width `W` and length `n`: combines an arbitrary
variable permutation `order : Equiv.Perm (Fin n)` with a layered `ROBP W n` satisfying
`IsStatePermROBP` (allowing arbitrary accept-state count `s`). -/
structure UnorderedStatePermROBP (W n : Nat) where
  -- Order in which input coordinates are read.
  order : Equiv.Perm (Fin n)
  -- Underlying layered ROBP of width `W` and length `n`.
  prog : ROBP W n
  -- Proof that every `(layer, bit)` transition is a bijection on `Fin W`.
  isPerm : IsStatePermROBP prog

/-- Forgetful conversion from `UnorderedStatePermROBP` to `PermROBP`. -/
def UnorderedStatePermROBP.toPermROBP {W n : Nat} (P : UnorderedStatePermROBP W n) :
    PermROBP W n where
  order := P.order
  prog := P.prog

/-- Evaluate an `UnorderedStatePermROBP` on `x : Fin n → Bool`. -/
def UnorderedStatePermROBP.eval {W n : Nat} (P : UnorderedStatePermROBP W n)
    (x : Fin n → Bool) : Bool :=
  P.toPermROBP.eval x

/-- `{0, 1}`-valued real evaluation of an `UnorderedStatePermROBP`. -/
def UnorderedStatePermROBP.evalReal {W n : Nat} (P : UnorderedStatePermROBP W n)
    (x : Fin n → Bool) : ℝ :=
  boolToReal (P.eval x)

/-- Number of accept states of an `UnorderedStatePermROBP`. -/
def UnorderedStatePermROBP.acceptCount {W n : Nat} (P : UnorderedStatePermROBP W n) : Nat :=
  robpAcceptCount P.prog

/-- Partial restriction of an `UnorderedStatePermROBP`, preserving width `W`, length `n`,
`IsStatePermROBP`, and `acceptCount`. -/
def UnorderedStatePermROBP.restrict {W n : Nat} (P : UnorderedStatePermROBP W n)
    (ρ : Fin n → Option Bool) : UnorderedStatePermROBP W n where
  order := P.order
  prog := robpRestrict P.prog (fun i => ρ (P.order i))
  isPerm := isStatePermROBP_robpRestrict P.isPerm (fun i => ρ (P.order i))

/-- Exact evaluation semantics of `UnorderedStatePermROBP.restrict`. -/
theorem UnorderedStatePermROBP.eval_restrict {W n : Nat} (P : UnorderedStatePermROBP W n)
    (ρ : Fin n → Option Bool) (y : Fin n → Bool) :
    (P.restrict ρ).eval y = P.eval (completeAssign ρ y) :=
  permROBPRestrict_eval P.toPermROBP ρ y

/-- Exact real-valued restriction semantics of `UnorderedStatePermROBP.restrict`. -/
theorem UnorderedStatePermROBP.evalReal_restrict {W n : Nat} (P : UnorderedStatePermROBP W n)
    (ρ : Fin n → Option Bool) :
    (P.restrict ρ).evalReal = restrictFn P.evalReal ρ := by
  funext y
  simp only [UnorderedStatePermROBP.evalReal, restrictFn, UnorderedStatePermROBP.eval_restrict]

/-- `UnorderedStatePermROBP.restrict` preserves the accepting-state count. -/
theorem UnorderedStatePermROBP.acceptCount_restrict {W n : Nat} (P : UnorderedStatePermROBP W n)
    (ρ : Fin n → Option Bool) :
    (P.restrict ρ).acceptCount = P.acceptCount := rfl

/-- Embed a single-accept-state `StatePermROBP` together with an arbitrary variable order into
`UnorderedStatePermROBP`. -/
def StatePermROBP.toUnordered {W n : Nat} (P : StatePermROBP W n)
    (order : Equiv.Perm (Fin n)) : UnorderedStatePermROBP W n where
  order := order
  prog := P.toROBP
  isPerm := statePermROBP_isStatePermROBP P

/-- Prefix subprogram `B_{→v}` of length `t ≤ n` accepting iff layer `t` reaches state `v`. -/
def robpPrefix {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n) (v : Fin W) : ROBP W t where
  start := M.start
  step := fun i u b => M.step ⟨i.1, by omega⟩ u b
  acc := fun s => decide (s = v)

/-- Suffix subprogram `B_{v→}` of length `n - t` starting at layer `t` in state `v`. -/
def robpSuffix {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n) (v : Fin W) :
    ROBP W (n - t) where
  start := v
  step := fun i u b => M.step ⟨t + i.1, by omega⟩ u b
  acc := M.acc

/-- Reaching probability `μ(B_{→v})` of state `v` at layer `t ≤ n` under uniform inputs. -/
noncomputable def robpReachProb {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n) (v : Fin W) :
    ℝ :=
  robpProbReal (robpPrefix M t ht v)

/-- Suffix acceptance probability `μ(B_{v→})` from state `v` at layer `t ≤ n` under uniform inputs. -/
noncomputable def robpSuffixProb {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n) (v : Fin W) :
    ℝ :=
  robpProbReal (robpSuffix M t ht v)

/-- Prefix subprograms of regular ROBPs are regular. -/
theorem isRegularROBP_robpPrefix {W n : Nat} {M : ROBP W n} (hreg : IsRegularROBP M)
    (t : Nat) (ht : t ≤ n) (v : Fin W) : IsRegularROBP (robpPrefix M t ht v) :=
  fun i u => hreg ⟨i.1, by omega⟩ u

/-- Suffix subprograms of regular ROBPs are regular. -/
theorem isRegularROBP_robpSuffix {W n : Nat} {M : ROBP W n} (hreg : IsRegularROBP M)
    (t : Nat) (ht : t ≤ n) (v : Fin W) : IsRegularROBP (robpSuffix M t ht v) :=
  fun i u => hreg ⟨t + i.1, by omega⟩ u

/-- Running `robpPrefix M t ht v` from `0` for `m ≤ t` steps matches running `M` from `0`. -/
theorem robpRunFrom_robpPrefix {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n) (v : Fin W)
    (s : Fin W) (m : Nat) (hm : 0 + m ≤ t) (bits : Fin m → Bool) :
    robpRunFrom (robpPrefix M t ht v) s 0 m hm bits =
      robpRunFrom M s 0 m (by omega) bits := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [robpRunFrom]
      rw [ih (by omega)]
      rfl

/-- Running `robpSuffix M t ht v` from `0` for `m ≤ n - t` steps matches running `M` from `t`. -/
theorem robpRunFrom_robpSuffix {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n) (v : Fin W)
    (s : Fin W) (m : Nat) (hm : 0 + m ≤ n - t) (bits : Fin m → Bool) :
    robpRunFrom (robpSuffix M t ht v) s 0 m hm bits =
      robpRunFrom M s t m (by omega) bits := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [robpRunFrom]
      rw [ih (by omega)]
      dsimp only [robpSuffix]
      congr 1
      exact Fin.ext (by dsimp only; omega)

/-- Exact evaluation of `robpPrefix M t ht v`. -/
theorem robpEval_robpPrefix {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n) (v : Fin W)
    (x : Fin t → Bool) :
    robpEval (robpPrefix M t ht v) x = decide (robpRunFrom M M.start 0 t (by omega) x = v) := by
  unfold robpEval
  rw [robpRunFrom_robpPrefix]
  rfl

/-- Exact evaluation of `robpSuffix M t ht v`. -/
theorem robpEval_robpSuffix {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n) (v : Fin W)
    (y : Fin (n - t) → Bool) :
    robpEval (robpSuffix M t ht v) y = M.acc (robpRunFrom M v t (n - t) (by omega) y) := by
  unfold robpEval
  rw [robpRunFrom_robpSuffix]
  rfl

/-- Equivalence splitting `Fin n → Bool` at cut `t ≤ n` into prefix `Fin t → Bool` and suffix
`Fin (n - t) → Bool`. -/
def splitAtEquiv (n t : Nat) (ht : t ≤ n) :
    (Fin n → Bool) ≃ (Fin t → Bool) × (Fin (n - t) → Bool) where
  toFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨t + j.1, by omega⟩)
  invFun := fun p i =>
    if h : i.1 < t then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - t, by omega⟩
  left_inv := fun x => by
    funext i
    by_cases h : i.1 < t
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv := fun ⟨p₁, p₂⟩ => by
    apply Prod.ext
    · funext i; simp [i.isLt]
    · funext j
      have hnot : ¬ (t + j.1 < t) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega

/-- Running `M` over all `n` bits factors cleanly at any layer `t ≤ n`. -/
theorem robpRunFrom_splitAt {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n) (x : Fin n → Bool) :
    robpRunFrom M M.start 0 n (by omega) x =
      robpRunFrom M (robpRunFrom M M.start 0 t (by omega) (fun i => x ⟨i.1, by omega⟩))
        t (n - t) (by omega) (fun j => x ⟨t + j.1, by omega⟩) := by
  have hcast : ∀ (m : Nat) (hm : m = n),
      robpRunFrom M M.start 0 m (by omega) (fun i => x ⟨i.1, by omega⟩) =
        robpRunFrom M M.start 0 n (by omega) x := by
    intro m hm; subst hm; rfl
  rw [← hcast (t + (n - t)) (by omega)]
  have hadd := robpRunFrom_add M M.start 0 t (n - t) (by omega) (fun i => x ⟨i.1, by omega⟩)
  rw [hadd]
  have h0t : 0 + t = t := Nat.zero_add t
  have hstep : ∀ (s : Fin W) (a b : Nat) (hab : a = b) (ha : a + (n - t) ≤ n)
      (hb : b + (n - t) ≤ n) (bits₁ bits₂ : Fin (n - t) → Bool), (∀ j, bits₁ j = bits₂ j) →
      robpRunFrom M s a (n - t) ha bits₁ = robpRunFrom M s b (n - t) hb bits₂ := by
    intro s a b hab ha hb bits₁ bits₂ hbits
    subst hab
    congr 1
    exact funext hbits
  exact hstep _ (0 + t) t h0t (by omega) (by omega) _ _ fun j => by
    dsimp [splitAddBits]

/-- Pointwise layer-`t` factorization of `robpEvalReal M x`. -/
theorem robpEvalReal_layer_split {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n)
    (x : Fin n → Bool) :
    robpEvalReal M x =
      ∑ v : Fin W,
        robpEvalReal (robpPrefix M t ht v) (fun i => x ⟨i.1, by omega⟩) *
        robpEvalReal (robpSuffix M t ht v) (fun j => x ⟨t + j.1, by omega⟩) := by
  set v₀ := robpRunFrom M M.start 0 t (by omega) (fun i => x ⟨i.1, by omega⟩) with hv₀
  rw [Finset.sum_eq_single v₀]
  · unfold robpEvalReal
    rw [robpEval_robpPrefix, robpEval_robpSuffix, ← hv₀]
    simp only [decide_true, boolToReal, ↓reduceIte, one_mul]
    unfold robpEval
    rw [robpRunFrom_splitAt M t ht x, ← hv₀]
  · intro v _ hv
    unfold robpEvalReal
    rw [robpEval_robpPrefix, ← hv₀]
    have hne : v₀ ≠ v := hv.symm
    simp [hne, boolToReal]
  · intro hmem; exact absurd (Finset.mem_univ v₀) hmem

/-- Product expectation identity under `splitAtEquiv`: `𝔼_{x}[f(x_{<t}) * g(x_{≥t})] = 𝔼[f] * 𝔼[g]`. -/
theorem uniformExpect_splitAt_mul (n t : Nat) (ht : t ≤ n)
    (f : (Fin t → Bool) → ℝ) (g : (Fin (n - t) → Bool) → ℝ) :
    uniformExpect (fun x : Fin n → Bool =>
        f (fun i => x ⟨i.1, by omega⟩) * g (fun j => x ⟨t + j.1, by omega⟩)) =
      uniformExpect f * uniformExpect g := by
  unfold uniformExpect
  have hsum :
      (∑ x : Fin n → Bool,
          f (fun i => x ⟨i.1, by omega⟩) * g (fun j => x ⟨t + j.1, by omega⟩)) =
        (∑ y : Fin t → Bool, f y) * (∑ z : Fin (n - t) → Bool, g z) := by
    rw [Fintype.sum_equiv (splitAtEquiv n t ht)
      (fun x => f (fun i => x ⟨i.1, by omega⟩) * g (fun j => x ⟨t + j.1, by omega⟩))
      (fun p => f p.1 * g p.2) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsum]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) =
      (Fintype.card (Fin t → Bool) : ℝ) * (Fintype.card (Fin (n - t) → Bool) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [← pow_add, Nat.add_sub_of_le ht]
  rw [hcard, mul_inv]
  ring

/-- Acceptance probability `robpProbReal M` factors at any layer `t ≤ n` as
`∑_v μ(B_{→v}) · μ(B_{v→})`. -/
theorem robpProbReal_layer_split {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n) :
    robpProbReal M = ∑ v : Fin W, robpReachProb M t ht v * robpSuffixProb M t ht v := by
  unfold robpProbReal robpReachProb robpSuffixProb
  have hfun : robpEvalReal M = fun x =>
      ∑ v : Fin W,
        robpEvalReal (robpPrefix M t ht v) (fun i => x ⟨i.1, by omega⟩) *
        robpEvalReal (robpSuffix M t ht v) (fun j => x ⟨t + j.1, by omega⟩) :=
    funext fun x => robpEvalReal_layer_split M t ht x
  rw [hfun]
  unfold uniformExpect
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  change uniformExpect (fun x : Fin n → Bool =>
      robpEvalReal (robpPrefix M t ht v) (fun i => x ⟨i.1, by omega⟩) *
      robpEvalReal (robpSuffix M t ht v) (fun j => x ⟨t + j.1, by omega⟩)) =
    uniformExpect (robpEvalReal (robpPrefix M t ht v)) *
    uniformExpect (robpEvalReal (robpSuffix M t ht v))
  exact uniformExpect_splitAt_mul n t ht _ _

/-- At every layer `t ≤ n`, reaching probabilities sum to `1`. -/
theorem sum_robpReachProb_eq_one {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n) :
    ∑ v : Fin W, robpReachProb M t ht v = 1 := by
  unfold robpReachProb robpProbReal uniformExpect
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ x : Fin t → Bool,
      ∑ v : Fin W, robpEvalReal (robpPrefix M t ht v) x = 1 := by
    intro x
    set v₀ := robpRunFrom M M.start 0 t (by omega) x
    rw [Finset.sum_eq_single v₀]
    · simp [robpEvalReal, robpEval_robpPrefix, v₀, boolToReal]
    · intro v _ hv
      have hne : v₀ ≠ v := hv.symm
      simp [robpEvalReal, robpEval_robpPrefix, v₀, hne, boolToReal]
    · intro hm; exact absurd (Finset.mem_univ v₀) hm
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : (Fintype.card (Fin t → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hpos]

/-- Pointwise decomposition of `robpEvalReal M` as the sum of accepting final-layer prefix
indicators `∑_{v ∈ S} B_{→v}`. -/
theorem robpEvalReal_eq_sum_accept_prefix {W n : Nat} (M : ROBP W n) (x : Fin n → Bool) :
    robpEvalReal M x =
      ∑ v ∈ Finset.univ.filter (fun s : Fin W => M.acc s = true),
        robpEvalReal (robpPrefix M n le_rfl v) x := by
  set v₀ := robpRunFrom M M.start 0 n (by omega) x with hv₀
  by_cases hacc : M.acc v₀ = true
  · rw [Finset.sum_eq_single v₀]
    · unfold robpEvalReal
      rw [robpEval_robpPrefix, ← hv₀]
      unfold robpEval
      rw [← hv₀, hacc]
      simp [boolToReal]
    · intro v _ hv
      have hne : v₀ ≠ v := hv.symm
      unfold robpEvalReal
      rw [robpEval_robpPrefix, ← hv₀]
      simp [hne, boolToReal]
    · intro hm
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hacc⟩) hm
  · have hfalse : M.acc v₀ = false := Bool.eq_false_iff.mpr hacc
    have hzero : ∀ v ∈ Finset.univ.filter (fun s : Fin W => M.acc s = true),
        robpEvalReal (robpPrefix M n le_rfl v) x = 0 := by
      intro v hv
      have hvv : M.acc v = true := (Finset.mem_filter.mp hv).2
      have hne : v₀ ≠ v := fun heq => by rw [heq, hvv] at hfalse; cases hfalse
      unfold robpEvalReal
      rw [robpEval_robpPrefix, ← hv₀]
      simp [hne, boolToReal]
    rw [Finset.sum_eq_zero hzero]
    unfold robpEvalReal robpEval
    rw [← hv₀, hfalse]
    rfl

/-- One-step suffix probability recurrence:
`μ(B_{u→}) = (μ(B_{step(i, u, false)→}) + μ(B_{step(i, u, true)→})) / 2`. -/
theorem robpSuffixProb_step {W n : Nat} (M : ROBP W n) (i : Fin n) (u : Fin W) :
    robpSuffixProb M i.1 (Nat.le_of_lt i.isLt) u =
      (robpSuffixProb M (i.1 + 1) i.isLt (M.step i u false) +
       robpSuffixProb M (i.1 + 1) i.isLt (M.step i u true)) / 2 := by
  unfold robpSuffixProb robpProbReal
  let m : Nat := n - (i.1 + 1)
  have hm_eq : n - i.1 = 1 + m := by omega
  let e : (Fin (n - i.1) → Bool) ≃ Bool × (Fin m → Bool) :=
    { toFun := fun y => (y ⟨0, by omega⟩, fun j => y ⟨1 + j.1, by omega⟩)
      invFun := fun p j => if h : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩
      left_inv := fun y => by
        funext j
        by_cases h : j.1 = 0
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext h.symm
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨b, z⟩ => by
        apply Prod.ext
        · simp
        · funext j; simp }
  have hstep_run : ∀ (y : Fin (n - i.1) → Bool),
      robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) u) y =
        robpEvalReal (robpSuffix M (i.1 + 1) i.isLt (M.step i u (y ⟨0, by omega⟩)))
          (fun j => y ⟨1 + j.1, by omega⟩) := by
    intro y
    unfold robpEvalReal
    rw [robpEval_robpSuffix, robpEval_robpSuffix]
    congr 2
    have h1 : ∀ (k : Nat) (hk : k = n - i.1) (bits : Fin k → Bool),
        robpRunFrom M u i.1 k (by omega) bits =
          robpRunFrom M u i.1 (n - i.1) (by omega) (fun j => bits ⟨j.1, by omega⟩) := by
      intro k hk bits; subst hk; rfl
    rw [← h1 (1 + m) hm_eq.symm (fun j => y ⟨j.1, by omega⟩)]
    rw [robpRunFrom_add M u i.1 1 m (by omega)]
    have h1step : robpRunFrom M u i.1 1 (by omega)
        (splitAddBits (a := 1) (b := m) (fun j => y ⟨j.1, by omega⟩)).1 =
        M.step i u (y ⟨0, by omega⟩) := by
      dsimp only [robpRunFrom, splitAddBits]
      have hfin : (⟨i.1 + 0, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_zero i.1)
      rw [hfin]
    rw [h1step]
    rfl
  unfold uniformExpect
  have hsum :
      (∑ y : Fin (n - i.1) → Bool, robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) u) y) =
      (∑ z : Fin m → Bool, robpEvalReal (robpSuffix M (i.1 + 1) i.isLt (M.step i u false)) z) +
      (∑ z : Fin m → Bool, robpEvalReal (robpSuffix M (i.1 + 1) i.isLt (M.step i u true)) z) := by
    rw [Fintype.sum_equiv e
      (fun y => robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) u) y)
      (fun p => robpEvalReal (robpSuffix M (i.1 + 1) i.isLt (M.step i u p.1)) p.2)
      (fun y => hstep_run y)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rw [hsum]
  have hcard : (Fintype.card (Fin (n - i.1) → Bool) : ℝ) =
      2 * (Fintype.card (Fin m → Bool) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [hm_eq, pow_add, pow_one]
  rw [hcard]
  have hm_pos : (Fintype.card (Fin m → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hm_pos]
  ring

/-- Exact formula for the first-level Fourier coefficient of a suffix subprogram `B_{u→}` at its
initial coordinate `0`: `(μ(B_{step(i, u, false)→}) - μ(B_{step(i, u, true)→})) / 2`. -/
theorem robpSuffix_level1_coeff_eq {W n : Nat} (M : ROBP W n) (i : Fin n) (u : Fin W) :
    fourierCoeff (robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) u)) {⟨0, by omega⟩} =
      (robpSuffixProb M (i.1 + 1) i.isLt (M.step i u false) -
       robpSuffixProb M (i.1 + 1) i.isLt (M.step i u true)) / 2 := by
  unfold fourierCoeff robpSuffixProb robpProbReal
  let m : Nat := n - (i.1 + 1)
  have hm_eq : n - i.1 = 1 + m := by omega
  let e : (Fin (n - i.1) → Bool) ≃ Bool × (Fin m → Bool) :=
    { toFun := fun y => (y ⟨0, by omega⟩, fun j => y ⟨1 + j.1, by omega⟩)
      invFun := fun p j => if h : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩
      left_inv := fun y => by
        funext j
        by_cases h : j.1 = 0
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext h.symm
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨b, z⟩ => by
        apply Prod.ext
        · simp
        · funext j; simp }
  have hstep_run : ∀ (y : Fin (n - i.1) → Bool),
      robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) u) y *
          fourierChar ({⟨0, by omega⟩} : Finset (Fin (n - i.1))) y =
        robpEvalReal (robpSuffix M (i.1 + 1) i.isLt (M.step i u (y ⟨0, by omega⟩)))
          (fun j => y ⟨1 + j.1, by omega⟩) * boolSign (y ⟨0, by omega⟩) := by
    intro y
    simp only [fourierChar, Finset.prod_singleton]
    congr 1
    unfold robpEvalReal
    rw [robpEval_robpSuffix, robpEval_robpSuffix]
    congr 2
    have h1 : ∀ (k : Nat) (hk : k = n - i.1) (bits : Fin k → Bool),
        robpRunFrom M u i.1 k (by omega) bits =
          robpRunFrom M u i.1 (n - i.1) (by omega) (fun j => bits ⟨j.1, by omega⟩) := by
      intro k hk bits; subst hk; rfl
    rw [← h1 (1 + m) hm_eq.symm (fun j => y ⟨j.1, by omega⟩)]
    rw [robpRunFrom_add M u i.1 1 m (by omega)]
    have h1step : robpRunFrom M u i.1 1 (by omega)
        (splitAddBits (a := 1) (b := m) (fun j => y ⟨j.1, by omega⟩)).1 =
        M.step i u (y ⟨0, by omega⟩) := by
      dsimp only [robpRunFrom, splitAddBits]
      have hfin : (⟨i.1 + 0, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_zero i.1)
      rw [hfin]
    rw [h1step]
    rfl
  unfold uniformExpect
  have hsum :
      (∑ y : Fin (n - i.1) → Bool,
        robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) u) y *
          fourierChar ({⟨0, by omega⟩} : Finset (Fin (n - i.1))) y) =
      (∑ z : Fin m → Bool, robpEvalReal (robpSuffix M (i.1 + 1) i.isLt (M.step i u false)) z) -
      (∑ z : Fin m → Bool, robpEvalReal (robpSuffix M (i.1 + 1) i.isLt (M.step i u true)) z) := by
    rw [Fintype.sum_equiv e
      (fun y => robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) u) y *
        fourierChar ({⟨0, by omega⟩} : Finset (Fin (n - i.1))) y)
      (fun p => robpEvalReal (robpSuffix M (i.1 + 1) i.isLt (M.step i u p.1)) p.2 * boolSign p.1)
      (fun y => hstep_run y)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [boolSign]
    ring
  rw [hsum]
  have hcard : (Fintype.card (Fin (n - i.1) → Bool) : ℝ) =
      2 * (Fintype.card (Fin m → Bool) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [hm_eq, pow_add, pow_one]
  rw [hcard]
  have hm_pos : (Fintype.card (Fin m → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hm_pos]
  ring

/-- One-step reaching probability recurrence:
`μ(B_{→v at i+1}) = (∑_{u : step i u false = v} μ(B_{→u at i}) + ∑_{u : step i u true = v} μ(B_{→u at i})) / 2`. -/
theorem robpReachProb_step {W n : Nat} (M : ROBP W n) (i : Fin n) (v : Fin W) :
    robpReachProb M (i.1 + 1) i.isLt v =
      (∑ u : Fin W, robpReachProb M i.1 (Nat.le_of_lt i.isLt) u *
        ((if M.step i u false = v then (1 : ℝ) else 0) +
         (if M.step i u true = v then (1 : ℝ) else 0))) / 2 := by
  unfold robpReachProb robpProbReal
  let e : (Fin (i.1 + 1) → Bool) ≃ (Fin i.1 → Bool) × Bool :=
    { toFun := fun x => (fun j => x ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, x ⟨i.1, Nat.lt_succ_self i.1⟩)
      invFun := fun p j => if h : j.1 < i.1 then p.1 ⟨j.1, h⟩ else p.2
      left_inv := fun x => by
        funext j
        by_cases h : j.1 < i.1
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨y, b⟩ => by
        apply Prod.ext
        · funext j; simp [j.isLt]
        · simp }
  have hpoint : ∀ x : Fin (i.1 + 1) → Bool,
      robpEvalReal (robpPrefix M (i.1 + 1) i.isLt v) x =
        ∑ u : Fin W, robpEvalReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) u)
            (fun j => x ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) *
          (if M.step i u (x ⟨i.1, Nat.lt_succ_self i.1⟩) = v then (1 : ℝ) else 0) := by
    intro x
    set u₀ := robpRunFrom M M.start 0 i.1 (by omega) (fun j => x ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩)
      with hu₀
    rw [Finset.sum_eq_single u₀]
    · unfold robpEvalReal
      rw [robpEval_robpPrefix, robpEval_robpPrefix, ← hu₀]
      simp only [decide_true, boolToReal, ↓reduceIte, one_mul]
      have hstep_eq : robpRunFrom M M.start 0 (i.1 + 1) (by omega) x =
          M.step i u₀ (x ⟨i.1, Nat.lt_succ_self i.1⟩) := by
        dsimp only [robpRunFrom]
        rw [← hu₀]
        have hidx : (⟨0 + i.1, by omega⟩ : Fin n) = i := Fin.ext (Nat.zero_add i.1)
        rw [hidx]
      rw [hstep_eq]
      by_cases h : M.step i u₀ (x ⟨i.1, Nat.lt_succ_self i.1⟩) = v <;> simp [h]
    · intro u _ hu
      have hne : u₀ ≠ u := hu.symm
      unfold robpEvalReal
      rw [robpEval_robpPrefix, ← hu₀]
      simp [hne, boolToReal]
    · intro hm; exact absurd (Finset.mem_univ u₀) hm
  unfold uniformExpect
  have hsum :
      (∑ x : Fin (i.1 + 1) → Bool, robpEvalReal (robpPrefix M (i.1 + 1) i.isLt v) x) =
      ∑ u : Fin W, (∑ y : Fin i.1 → Bool,
          robpEvalReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) u) y) *
        ((if M.step i u false = v then (1 : ℝ) else 0) +
         (if M.step i u true = v then (1 : ℝ) else 0)) := by
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_equiv e
      (fun x => robpEvalReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) u)
          (fun j => x ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) *
        (if M.step i u (x ⟨i.1, Nat.lt_succ_self i.1⟩) = v then (1 : ℝ) else 0))
      (fun p => robpEvalReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) u) p.1 *
        (if M.step i u p.2 = v then (1 : ℝ) else 0))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool, ← mul_add]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsum]
  have hcard : (Fintype.card (Fin (i.1 + 1) → Bool) : ℝ) =
      2 * (Fintype.card (Fin i.1 → Bool) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [pow_succ']
  rw [hcard, Finset.sum_div]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hi_pos : (Fintype.card (Fin i.1 → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hi_pos]

end ROBPModelsAndFactorization

/-! ## Section 2: Exact `(T, T_+, T_-)` Parity Decomposition & Lemma 18 (`L_{1, 1}` Bounds) -/

section Lemma18

/-- Exact level-1 `L₁` norm expression as a sum over singletons `i : Fin n`. -/
theorem fourierL1Level_one_eq_sum {n : Nat} (f : (Fin n → Bool) → ℝ) :
    fourierL1Level f 1 = ∑ i : Fin n, |fourierCoeff f {i}| := by
  unfold fourierL1Level
  refine (Finset.sum_bij (fun (i : Fin n) _ => ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_).symm
  · intro i _
    simp
  · intro i₁ _ i₂ _ h
    exact Finset.singleton_injective h
  · intro S hS
    have hcard : S.card = 1 := (Finset.mem_filter.mp hS).2
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro _ _; rfl

/-- Linearity of `fourierCoeff` under addition. -/
theorem fourierCoeff_add {α : Type} [Fintype α] [DecidableEq α] (f g : (α → Bool) → ℝ)
    (S : Finset α) :
    fourierCoeff (fun x => f x + g x) S = fourierCoeff f S + fourierCoeff g S := by
  unfold fourierCoeff uniformExpect
  simp_rw [add_mul, Finset.sum_add_distrib, mul_add]

/-- Linearity of `fourierCoeff` under subtraction. -/
theorem fourierCoeff_sub {α : Type} [Fintype α] [DecidableEq α] (f g : (α → Bool) → ℝ)
    (S : Finset α) :
    fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
  unfold fourierCoeff uniformExpect
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `fourierCoeff`. -/
theorem fourierCoeff_const_mul {α : Type} [Fintype α] [DecidableEq α] (c : ℝ)
    (f : (α → Bool) → ℝ) (S : Finset α) :
    fourierCoeff (fun x => c * f x) S = c * fourierCoeff f S := by
  unfold fourierCoeff uniformExpect
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

/-- Every non-empty Fourier coefficient of a constant function vanishes. -/
theorem fourierCoeff_const_eq_zero {α : Type} [Fintype α] [DecidableEq α] (c : ℝ)
    {S : Finset α} (hS : S ≠ ∅) :
    fourierCoeff (fun _ : α → Bool => c) S = 0 := by
  unfold fourierCoeff
  have hrew : (fun x : α → Bool => c * fourierChar S x) = fun x => c * fourierChar S x := rfl
  unfold uniformExpect
  rw [← Finset.mul_sum]
  have h0 := uniformExpect_fourierChar S
  rw [ite_eq_right hS] at h0
  unfold uniformExpect at h0
  have hpos : (Fintype.card (α → Bool) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsum0 : ∑ x : α → Bool, fourierChar S x = 0 :=
    (mul_eq_zero.mp h0).resolve_left hpos
  rw [hsum0, mul_zero, mul_zero]

/-- For every `k ≥ 1`, `L_{1, k}(1 - f) = L_{1, k}(f)`. -/
theorem fourierL1Level_one_sub {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ)
    {k : Nat} (hk : 1 ≤ k) :
    fourierL1Level (fun x => 1 - f x) k = fourierL1Level f k := by
  unfold fourierL1Level
  refine Finset.sum_congr rfl fun S hS => ?_
  have hcard : S.card = k := (Finset.mem_filter.mp hS).2
  have hne : S ≠ ∅ := by
    intro hempty; subst hempty; simp at hcard; omega
  rw [fourierCoeff_sub, fourierCoeff_const_eq_zero 1 hne, zero_sub, abs_neg]

/-- Triangle inequality for `fourierL1Level` over a finite sum of functions. -/
theorem fourierL1Level_sum_le {α ι : Type} [Fintype α] [DecidableEq α] (s : Finset ι)
    (F : ι → (α → Bool) → ℝ) (k : Nat) :
    fourierL1Level (fun x => ∑ i ∈ s, F i x) k ≤ ∑ i ∈ s, fourierL1Level (F i) k := by
  unfold fourierL1Level
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun S _ => ?_
  have hcoeff : fourierCoeff (fun x => ∑ i ∈ s, F i x) S = ∑ i ∈ s, fourierCoeff (F i) S := by
    unfold fourierCoeff uniformExpect
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hcoeff]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Triangle inequality for `fourierL1Level (f + g) k`. -/
theorem fourierL1Level_add_le {α : Type} [Fintype α] [DecidableEq α] (f g : (α → Bool) → ℝ)
    (k : Nat) :
    fourierL1Level (fun x => f x + g x) k ≤ fourierL1Level f k + fourierL1Level g k := by
  unfold fourierL1Level
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [fourierCoeff_add]
  exact abs_add_le _ _

/-- **Regularity Final-Layer Parity Counting Identity (`regular_robp_parity_count_eq`):**
For any regular ROBP `M : ROBP W (n + 1)` with accept set `S = {v | M.acc v = true}`, partition
layer-`n` states into:
- `T`: both `false` and `true` edges land in `S`;
- `T_f`: only `false`-edge lands in `S`;
- `T_t`: only `true`-edge lands in `S`;
- `T₁ = T_f ∪ T_t`.
Then `2 * |S| = 2 * |T| + |T₁|`. In particular `|T₁|` is even. -/
theorem regular_robp_parity_count_eq {W n : Nat} (M : ROBP W (n + 1)) (hreg : IsRegularROBP M) :
    let last : Fin (n + 1) := Fin.last n
    let T := Finset.univ.filter fun u : Fin W =>
      M.acc (M.step last u false) = true ∧ M.acc (M.step last u true) = true
    let T₁ := Finset.univ.filter fun u : Fin W =>
      M.acc (M.step last u false) ≠ M.acc (M.step last u true)
    2 * robpAcceptCount M = 2 * T.card + T₁.card := by
  intro last T T₁
  let S := Finset.univ.filter fun v : Fin W => M.acc v = true
  have hLHS : 2 * S.card =
      ∑ v ∈ S, ((Finset.univ.filter fun u : Fin W => M.step last u false = v).card +
                (Finset.univ.filter fun u : Fin W => M.step last u true = v).card) := by
    have hconst : ∀ v ∈ S,
        (Finset.univ.filter fun u : Fin W => M.step last u false = v).card +
        (Finset.univ.filter fun u : Fin W => M.step last u true = v).card = 2 :=
      fun v _ => hreg last v
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcount : ∀ b : Bool,
      (∑ v ∈ S, (Finset.univ.filter fun u : Fin W => M.step last u b = v).card) =
        (Finset.univ.filter fun u : Fin W => M.acc (M.step last u b) = true).card := by
    intro b
    have h1 : ∀ v : Fin W, (Finset.univ.filter fun u : Fin W => M.step last u b = v).card =
        ∑ u : Fin W, if M.step last u b = v then 1 else 0 := fun v => by simp [Finset.sum_boole]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ u : Fin W,
        (∑ v ∈ S, if M.step last u b = v then (1 : Nat) else 0) =
          if M.acc (M.step last u b) = true then 1 else 0 := by
      intro u
      by_cases hmem : M.step last u b ∈ S
      · rw [Finset.sum_eq_single (M.step last u b)]
        · simp [(Finset.mem_filter.mp hmem).2]
        · intro v _ hv; simp [hv.symm]
        · intro hm; exact absurd hmem hm
      · have hnot : M.acc (M.step last u b) ≠ true := fun ht =>
          hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        rw [ite_eq_right hnot]
        exact Finset.sum_eq_zero fun v hv =>
          ite_eq_right (fun heq : M.step last u b = v => hmem (heq ▸ hv))
    simp_rw [h2, Finset.sum_boole, Nat.cast_id]
  rw [Finset.sum_add_distrib, hcount false, hcount true] at hLHS
  have hpoint :
      (Finset.univ.filter fun u : Fin W => M.acc (M.step last u false) = true).card +
      (Finset.univ.filter fun u : Fin W => M.acc (M.step last u true) = true).card =
      2 * T.card + T₁.card := by
    have hcard_sum : ∀ p : Fin W → Prop, [DecidablePred p] →
        (Finset.univ.filter p).card = ∑ u : Fin W, if p u then 1 else 0 := by
      intro p _; simp [Finset.sum_boole]
    rw [hcard_sum, hcard_sum, hcard_sum, hcard_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases M.acc (M.step last u false) <;> cases M.acc (M.step last u true) <;> decide
  exact hLHS.trans hpoint

/-- **Lemma 18 (Part 1 — Width-Independent First-Level Bound, `LPV '22`):**
Every regular ROBP `M : ROBP W n` with `s = robpAcceptCount M` accepting states satisfies
`L_{1, 1}(M) ≤ s · Pr[M(U_n) = 0]`, completely independent of the width `W`. -/
theorem lpv22_lemma18_width_independent {W n : Nat} (M : ROBP W n) (hreg : IsRegularROBP M) :
    fourierL1Level (robpEvalReal M) 1 ≤ (robpAcceptCount M : ℝ) * (1 - robpProbReal M) := by
  induction n with
  | zero =>
      rw [fourierL1Level_one_eq_sum]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (robpProbReal_le_one M))
  | succ n ih =>
      let last : Fin (n + 1) := Fin.last n
      let pT : Fin W → Bool := fun u => M.acc (M.step last u false) && M.acc (M.step last u true)
      let pTf : Fin W → Bool := fun u => M.acc (M.step last u false) && !M.acc (M.step last u true)
      let pTt : Fin W → Bool := fun u => !M.acc (M.step last u false) && M.acc (M.step last u true)
      let pT1 : Fin W → Bool := fun u => M.acc (M.step last u false) != M.acc (M.step last u true)
      let pT01 : Fin W → Bool := fun u => M.acc (M.step last u false) || M.acc (M.step last u true)
      let Mpref : ROBP W n :=
        { start := M.start
          step := fun i u b => M.step i.castSucc u b
          acc := pT }
      have hreg_pref : IsRegularROBP Mpref := fun i v => hreg i.castSucc v
      let g : ROBP W n := robpWithAcc Mpref pT
      let gf : ROBP W n := robpWithAcc Mpref pTf
      let gt : ROBP W n := robpWithAcc Mpref pTt
      let g1 : ROBP W n := robpWithAcc Mpref pT1
      let g01 : ROBP W n := robpWithAcc Mpref pT01
      -- Equivalence splitting `Fin (n + 1) → Bool` into `(Fin n → Bool) × Bool`.
      let e : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
        { toFun := fun x => (fun i => x i.castSucc, x last)
          invFun := fun p i => if h : i.1 < n then p.1 ⟨i.1, h⟩ else p.2
          left_inv := fun x => by
            funext i
            by_cases h : i.1 < n
            · simp [h]
            · simp only [h, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp [last]; omega)
          right_inv := fun ⟨y, b⟩ => by
            apply Prod.ext
            · funext i; simp [i.isLt]
            · simp [last] }
      -- Exact one-step run agreement for `Mpref`.
      have hrun_pref : ∀ (y : Fin n → Bool),
          robpRunFrom Mpref Mpref.start 0 n (by omega) y =
            robpRunFrom M M.start 0 n (by omega) y := by
        intro y
        have haux : ∀ (m : Nat) (hm : 0 + m ≤ n) (bits : Fin m → Bool),
            robpRunFrom Mpref M.start 0 m hm bits = robpRunFrom M M.start 0 m (by omega) bits := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
              intro hm bits
              dsimp only [robpRunFrom]
              rw [ihm (by omega)]
              rfl
        exact haux n (by omega) y
      -- Pointwise decomposition of `M(y, b)`.
      have hdecomp : ∀ (y : Fin n → Bool) (b : Bool),
          robpEvalReal M (e.symm (y, b)) =
            robpEvalReal g y +
              ((1 + boolSign b) / 2) * robpEvalReal gf y +
              ((1 - boolSign b) / 2) * robpEvalReal gt y := by
        intro y b
        unfold robpEvalReal robpEval
        have hstep_full :
            robpRunFrom M M.start 0 (n + 1) (by omega) (e.symm (y, b)) =
              M.step last (robpRunFrom Mpref Mpref.start 0 n (by omega) y) b := by
          dsimp only [robpRunFrom]
          have hidx : (⟨0 + n, by omega⟩ : Fin (n + 1)) = last := Fin.ext (Nat.zero_add n)
          have hlastb : e.symm (y, b) ⟨n, Nat.lt_succ_self n⟩ = b := by simp [e]
          have hinit : (fun i : Fin n => e.symm (y, b) ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) = y := by
            funext i; simp [e, i.isLt]
          rw [hidx, hlastb, hinit, hrun_pref]
        rw [hstep_full]
        dsimp only [g, gf, gt]
        rw [robpRunFrom_robpWithAcc, robpRunFrom_robpWithAcc, robpRunFrom_robpWithAcc]
        set u := robpRunFrom Mpref Mpref.start 0 n (by omega) y
        change boolToReal (M.acc (M.step last u b)) =
          boolToReal (pT u) + ((1 + boolSign b) / 2) * boolToReal (pTf u) +
            ((1 - boolSign b) / 2) * boolToReal (pTt u)
        dsimp only [pT, pTf, pTt]
        cases b <;> cases M.acc (M.step last u false) <;> cases M.acc (M.step last u true) <;>
          norm_num [boolToReal, boolSign]
      -- Pointwise identities `g1 = gf + gt` and `g01 = g + g1`.
      have hg1_eq : ∀ y, robpEvalReal g1 y = robpEvalReal gf y + robpEvalReal gt y := by
        intro y
        unfold robpEvalReal robpEval
        dsimp only [g1, gf, gt]
        rw [robpRunFrom_robpWithAcc, robpRunFrom_robpWithAcc, robpRunFrom_robpWithAcc]
        set u := robpRunFrom Mpref Mpref.start 0 n (by omega) y
        change boolToReal (pT1 u) = boolToReal (pTf u) + boolToReal (pTt u)
        dsimp only [pT1, pTf, pTt]
        cases M.acc (M.step last u false) <;> cases M.acc (M.step last u true) <;>
          norm_num [boolToReal]
      have hg01_eq : ∀ y, robpEvalReal g01 y = robpEvalReal g y + robpEvalReal g1 y := by
        intro y
        unfold robpEvalReal robpEval
        dsimp only [g01, g, g1]
        rw [robpRunFrom_robpWithAcc, robpRunFrom_robpWithAcc, robpRunFrom_robpWithAcc]
        set u := robpRunFrom Mpref Mpref.start 0 n (by omega) y
        change boolToReal (pT01 u) = boolToReal (pT u) + boolToReal (pT1 u)
        dsimp only [pT01, pT, pT1]
        cases M.acc (M.step last u false) <;> cases M.acc (M.step last u true) <;>
          norm_num [boolToReal]
      -- Cardinality of `g01` accept set equals `|T| + |T₁|`.
      have hcard_g01 : robpAcceptCount g01 = robpAcceptCount g + robpAcceptCount g1 := by
        unfold robpAcceptCount
        have hdisj : Disjoint
            (Finset.univ.filter fun s : Fin W => g.acc s = true)
            (Finset.univ.filter fun s : Fin W => g1.acc s = true) := by
          rw [Finset.disjoint_filter]
          intro u _ h1 h2
          dsimp only [g, g1, robpWithAcc, pT, pT1] at h1 h2
          cases ha : M.acc (M.step last u false) <;> cases hb : M.acc (M.step last u true) <;>
            simp [ha, hb] at h1 h2
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        dsimp only [g01, g, g1, robpWithAcc, pT01, pT, pT1]
        cases M.acc (M.step last u false) <;> cases M.acc (M.step last u true) <;> decide
      -- Expectation identity `μ(M) = μ(g) + μ(g1) / 2`.
      have hcard_eq : (Fintype.card (Fin (n + 1) → Bool) : ℝ) =
          2 * (Fintype.card (Fin n → Bool) : ℝ) := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast; rw [pow_succ']
      have hcard_n_ne : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hprob_g1 : robpProbReal g1 = robpProbReal gf + robpProbReal gt := by
        unfold robpProbReal uniformExpect
        simp_rw [hg1_eq, Finset.sum_add_distrib, mul_add]
      have hprob_g01 : robpProbReal g01 = robpProbReal g + robpProbReal g1 := by
        unfold robpProbReal uniformExpect
        simp_rw [hg01_eq, Finset.sum_add_distrib, mul_add]
      have hprob_M : robpProbReal M = robpProbReal g + robpProbReal g1 / 2 := by
        unfold robpProbReal uniformExpect
        rw [← Fintype.sum_equiv e.symm
          (fun p => robpEvalReal M (e.symm p))
          (fun x => robpEvalReal M x) (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        have hinner : ∀ y : Fin n → Bool,
            ∑ b : Bool, robpEvalReal M (e.symm (y, b)) =
              2 * robpEvalReal g y + robpEvalReal g1 y := by
          intro y
          rw [Fintype.sum_bool, hdecomp, hdecomp, hg1_eq]
          norm_num [boolSign]
          ring
        simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hcard_eq]
        field_simp [hcard_n_ne]
      -- Fourier coefficient for `i < n`: `2 B̂({i.castSucc}) = ĝ({i}) + ĝ₀₁({i})`.
      have hcoeff_cast : ∀ i : Fin n,
          2 * fourierCoeff (robpEvalReal M) {i.castSucc} =
            fourierCoeff (robpEvalReal g) {i} + fourierCoeff (robpEvalReal g01) {i} := by
        intro i
        have hsum_eq :
            (∑ x : Fin (n + 1) → Bool, robpEvalReal M x * fourierChar ({i.castSucc} : Finset _) x) =
            ∑ y : Fin n → Bool, (robpEvalReal g y + robpEvalReal g01 y) * fourierChar ({i} : Finset _) y := by
          rw [← Fintype.sum_equiv e.symm
            (fun p => robpEvalReal M (e.symm p) * fourierChar ({i.castSucc} : Finset _) (e.symm p))
            (fun x => robpEvalReal M x * fourierChar ({i.castSucc} : Finset _) x) (fun _ => rfl)]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Fintype.sum_bool, hdecomp, hdecomp, hg01_eq, hg1_eq]
          have hchi : ∀ b : Bool,
              fourierChar ({i.castSucc} : Finset _) (e.symm (y, b)) =
                fourierChar ({i} : Finset _) y := by
            intro b
            simp [fourierChar, e, i.isLt]
          rw [hchi true, hchi false]
          norm_num [boolSign]
          ring
        unfold fourierCoeff uniformExpect
        rw [hsum_eq, hcard_eq]
        simp_rw [add_mul, Finset.sum_add_distrib]
        field_simp [hcard_n_ne]
      -- Fourier coefficient for `last`: `2 B̂({last}) = μ(gf) - μ(gt)`.
      have hcoeff_last :
          2 * fourierCoeff (robpEvalReal M) {last} = robpProbReal gf - robpProbReal gt := by
        have hsum_eq :
            (∑ x : Fin (n + 1) → Bool, robpEvalReal M x * fourierChar ({last} : Finset _) x) =
            (∑ y : Fin n → Bool, robpEvalReal gf y) - (∑ y : Fin n → Bool, robpEvalReal gt y) := by
          rw [← Fintype.sum_equiv e.symm
            (fun p => robpEvalReal M (e.symm p) * fourierChar ({last} : Finset _) (e.symm p))
            (fun x => robpEvalReal M x * fourierChar ({last} : Finset _) x) (fun _ => rfl)]
          rw [Fintype.sum_prod_type]
          have hinner : ∀ y : Fin n → Bool,
              ∑ b : Bool, robpEvalReal M (e.symm (y, b)) * fourierChar ({last} : Finset _) (e.symm (y, b)) =
                robpEvalReal gf y - robpEvalReal gt y := by
            intro y
            have hchi : ∀ b : Bool,
                fourierChar ({last} : Finset _) (e.symm (y, b)) = boolSign b := by
              intro b
              simp [fourierChar, e, last]
            rw [Fintype.sum_bool, hchi true, hchi false, hdecomp, hdecomp]
            norm_num [boolSign]
            ring
          simp_rw [hinner, Finset.sum_sub_distrib]
        unfold fourierCoeff robpProbReal uniformExpect
        rw [hsum_eq, hcard_eq]
        field_simp [hcard_n_ne]
      -- `2 |B̂({last})| ≤ μ(g1)`.
      have hlast_bound : 2 * |fourierCoeff (robpEvalReal M) {last}| ≤ robpProbReal g1 := by
        have h1 : 2 * |fourierCoeff (robpEvalReal M) {last}| =
            |2 * fourierCoeff (robpEvalReal M) {last}| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h1, hcoeff_last, hprob_g1]
        have hgf0 : 0 ≤ robpProbReal gf := robpProbReal_nonneg gf
        have hgt0 : 0 ≤ robpProbReal gt := robpProbReal_nonneg gt
        rw [abs_le]
        constructor <;> linarith
      -- Combine into `2 * L_{1,1}(M) ≤ L_{1,1}(g) + L_{1,1}(g01) + μ(g1)`.
      have h2L1 : 2 * fourierL1Level (robpEvalReal M) 1 ≤
          fourierL1Level (robpEvalReal g) 1 + fourierL1Level (robpEvalReal g01) 1 +
            robpProbReal g1 := by
        rw [fourierL1Level_one_eq_sum, fourierL1Level_one_eq_sum, fourierL1Level_one_eq_sum,
          Fin.sum_univ_castSucc, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hinit_le :
            ∑ i : Fin n, 2 * |fourierCoeff (robpEvalReal M) {i.castSucc}| ≤
              ∑ i : Fin n, (|fourierCoeff (robpEvalReal g) {i}| +
                |fourierCoeff (robpEvalReal g01) {i}|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have habs : 2 * |fourierCoeff (robpEvalReal M) {i.castSucc}| =
              |2 * fourierCoeff (robpEvalReal M) {i.castSucc}| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          rw [habs, hcoeff_cast i]
          exact abs_add_le _ _
        linarith
      -- Apply IH to `g` and `g01`.
      have hih_g := ih g (isRegularROBP_robpWithAcc hreg_pref pT)
      have hih_g01 := ih g01 (isRegularROBP_robpWithAcc hreg_pref pT01)
      -- Regularity parity identity `2 * s = 2 * |T| + |T₁|`.
      have hparity : 2 * robpAcceptCount M = 2 * robpAcceptCount g + robpAcceptCount g1 := by
        have hp := regular_robp_parity_count_eq M hreg
        have hg_eq : robpAcceptCount g =
            (Finset.univ.filter fun u : Fin W =>
              M.acc (M.step last u false) = true ∧ M.acc (M.step last u true) = true).card := by
          unfold robpAcceptCount
          congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [g, robpWithAcc, pT]
          simp [Bool.and_eq_true]
        have hg1_eq_c : robpAcceptCount g1 =
            (Finset.univ.filter fun u : Fin W =>
              M.acc (M.step last u false) ≠ M.acc (M.step last u true)).card := by
          unfold robpAcceptCount
          congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [g1, robpWithAcc, pT1]
          cases M.acc (M.step last u false) <;> cases M.acc (M.step last u true) <;> decide
        rw [hg_eq, hg1_eq_c]
        exact hp
      -- Key parity inequality: `2 * μ(g1) ≤ |T₁| * μ(g1)` (since `|T₁| = 0` or `|T₁| ≥ 2`).
      have hg1_parity : 2 * robpProbReal g1 ≤ (robpAcceptCount g1 : ℝ) * robpProbReal g1 := by
        by_cases hzero : robpAcceptCount g1 = 0
        · have hprob0 : robpProbReal g1 = 0 := by
            unfold robpProbReal uniformExpect
            have hall : ∀ y : Fin n → Bool, robpEvalReal g1 y = 0 := by
              intro y
              unfold robpEvalReal robpEval
              have haccf : g1.acc (robpRunFrom g1 g1.start 0 n (by omega) y) = false := by
                by_contra hne
                have htr : g1.acc (robpRunFrom g1 g1.start 0 n (by omega) y) = true :=
                  Bool.eq_true_of_not_eq_false hne
                have hpos : 0 < robpAcceptCount g1 := Finset.card_pos.mpr
                  ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩⟩
                omega
              simp [haccf, boolToReal]
            simp [hall]
          rw [hprob0, mul_zero, mul_zero]
        · have hge2 : 2 ≤ robpAcceptCount g1 := by omega
          have hge2_r : (2 : ℝ) ≤ (robpAcceptCount g1 : ℝ) := by exact_mod_cast hge2
          exact mul_le_mul_of_nonneg_right hge2_r (robpProbReal_nonneg g1)
      have hparity_r : (2 : ℝ) * (robpAcceptCount M : ℝ) =
          2 * (robpAcceptCount g : ℝ) + (robpAcceptCount g1 : ℝ) := by
        exact_mod_cast hparity
      have hcard_g01_r : (robpAcceptCount g01 : ℝ) =
          (robpAcceptCount g : ℝ) + (robpAcceptCount g1 : ℝ) := by
        exact_mod_cast hcard_g01
      have h2le : 2 * fourierL1Level (robpEvalReal M) 1 ≤
          2 * ((robpAcceptCount M : ℝ) * (1 - robpProbReal M)) := by
        calc
          2 * fourierL1Level (robpEvalReal M) 1
            ≤ (robpAcceptCount g : ℝ) * (1 - robpProbReal g) +
              (robpAcceptCount g01 : ℝ) * (1 - robpProbReal g01) + robpProbReal g1 := by linarith
          _ = (2 * (robpAcceptCount g : ℝ) + (robpAcceptCount g1 : ℝ)) * (1 - robpProbReal g) -
              ((robpAcceptCount g : ℝ) * robpProbReal g1 +
               ((robpAcceptCount g1 : ℝ) * robpProbReal g1 - robpProbReal g1)) := by
              rw [hcard_g01_r, hprob_g01]; ring
          _ ≤ (2 * (robpAcceptCount g : ℝ) + (robpAcceptCount g1 : ℝ)) * (1 - robpProbReal g) -
              ((robpAcceptCount g : ℝ) * robpProbReal g1 +
               (robpAcceptCount g1 : ℝ) * robpProbReal g1 / 2) := by linarith
          _ = 2 * ((robpAcceptCount M : ℝ) * (1 - robpProbReal M)) := by
              rw [hprob_M]; linear_combination -(1 - robpProbReal g - robpProbReal g1 / 2) * hparity_r
      linarith

/-- **Lemma 18 (Part 2 — Width-Dependent First-Level Bound, `LPV '22`):**
Every regular ROBP `M : ROBP W n` satisfies `L_{1, 1}(M) ≤ Pr[M(U_n) = 1] · (W - 1)`. -/
theorem lpv22_lemma18_width_dependent {W n : Nat} (M : ROBP W n) (hreg : IsRegularROBP M) :
    fourierL1Level (robpEvalReal M) 1 ≤ robpProbReal M * ((W - 1 : Nat) : ℝ) := by
  have hW : 1 ≤ W := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt)
  let S := Finset.univ.filter fun v : Fin W => M.acc v = true
  have hfun : robpEvalReal M = fun x => ∑ v ∈ S, robpEvalReal (robpPrefix M n le_rfl v) x :=
    funext fun x => robpEvalReal_eq_sum_accept_prefix M x
  have hprob : robpProbReal M = ∑ v ∈ S, robpProbReal (robpPrefix M n le_rfl v) := by
    unfold robpProbReal uniformExpect
    simp_rw [hfun]
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hfun, hprob, Finset.sum_mul]
  refine le_trans (fourierL1Level_sum_le S (fun v => robpEvalReal (robpPrefix M n le_rfl v)) 1) ?_
  refine Finset.sum_le_sum fun v _ => ?_
  let Mcomp : ROBP W n := robpWithAcc (robpPrefix M n le_rfl v) (fun s => !decide (s = v))
  have hcomp_eval : robpEvalReal Mcomp = fun x => 1 - robpEvalReal (robpPrefix M n le_rfl v) x := by
    funext x
    unfold robpEvalReal
    rw [robpEval_robpPrefix]
    unfold robpEval
    dsimp only [Mcomp]
    rw [robpRunFrom_robpWithAcc, robpRunFrom_robpPrefix]
    have hst : (robpWithAcc (robpPrefix M n le_rfl v) (fun s => !decide (s = v))).start = M.start := rfl
    rw [hst]
    dsimp only [robpWithAcc]
    by_cases h : robpRunFrom M M.start 0 n (by omega) x = v <;> simp [h, boolToReal]
  have hcomp_prob : 1 - robpProbReal Mcomp = robpProbReal (robpPrefix M n le_rfl v) := by
    unfold robpProbReal
    rw [hcomp_eval]
    unfold uniformExpect
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpos : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hpos]
    ring
  have hcomp_card : robpAcceptCount Mcomp = W - 1 := by
    unfold robpAcceptCount Mcomp robpWithAcc
    dsimp only
    have hfilt : (Finset.univ.filter fun s : Fin W => (!decide (s = v)) = true) =
        Finset.univ.erase v := by
      ext s; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hL1_eq : fourierL1Level (robpEvalReal (robpPrefix M n le_rfl v)) 1 =
      fourierL1Level (robpEvalReal Mcomp) 1 := by
    rw [hcomp_eval, fourierL1Level_one_sub _ (le_refl 1)]
  rw [hL1_eq, ← hcomp_prob, mul_comm]
  have hbound := lpv22_lemma18_width_independent Mcomp
    (isRegularROBP_robpWithAcc (isRegularROBP_robpPrefix hreg n le_rfl v) _)
  simpa only [hcomp_card] using hbound

/-- **Lemma 18 (Combined Dual Bound, `LPV '22`):**
Every regular ROBP `M : ROBP W n` with `s = robpAcceptCount M` accepting states satisfies
`L_{1, 1}(M) ≤ min (s · (1 - μ(M))) (μ(M) · (W - 1))`. -/
theorem lpv22_lemma18_first_level_bound {W n : Nat} (M : ROBP W n) (hreg : IsRegularROBP M) :
    fourierL1Level (robpEvalReal M) 1 ≤
      min ((robpAcceptCount M : ℝ) * (1 - robpProbReal M))
          (robpProbReal M * ((W - 1 : Nat) : ℝ)) :=
  le_min (lpv22_lemma18_width_independent M hreg) (lpv22_lemma18_width_dependent M hreg)

/-- Unordered Lemma 18 for any arbitrary-variable-order regular `PermROBP`. -/
theorem lpv22_lemma18_unordered {W n : Nat} (B : PermROBP W n) (hreg : IsRegularROBP B.prog) :
    fourierL1Level (fun x => boolToReal (B.eval x)) 1 ≤
      min ((robpAcceptCount B.prog : ℝ) * (1 - robpProbReal B.prog))
          (robpProbReal B.prog * ((W - 1 : Nat) : ℝ)) := by
  rw [permROBP_fourierL1Level_eq B 1]
  exact lpv22_lemma18_first_level_bound B.prog hreg

end Lemma18

/-! ## Section 3: Local Monotonization, Claim 19, and Theorem 20 -/

section LocalMonotonizationAndTheorem20

/-- Local monotonization `B'` of `M : ROBP W n` (`LPV '22` §2): at every layer `i` and state `u`,
swap the outgoing `false`- and `true`-edges whenever
`μ(M_{step(i, u, false)→}) < μ(M_{step(i, u, true)→})`, forcing every first-level suffix Fourier
coefficient `(B'_{u→})^({0})` to be nonnegative and equal to `|M̂_{u→}({0})|`. -/
noncomputable def localMonotonize {W n : Nat} (M : ROBP W n) : ROBP W n where
  start := M.start
  step := fun i u b =>
    if robpSuffixProb M (i.1 + 1) i.isLt (M.step i u false) <
        robpSuffixProb M (i.1 + 1) i.isLt (M.step i u true)
    then M.step i u (!b)
    else M.step i u b
  acc := M.acc

/-- Local monotonization preserves `robpAcceptCount`. -/
theorem localMonotonize_acceptCount_eq {W n : Nat} (M : ROBP W n) :
    robpAcceptCount (localMonotonize M) = robpAcceptCount M := rfl

/-- At every layer `i`, state `u`, and target `v`, swapping outgoing edge labels preserves the
number of bits `b ∈ {false, true}` transitioning from `u` to `v`. -/
private theorem localMonotonize_edge_pair_sum {W n : Nat} (M : ROBP W n) (i : Fin n)
    (u v : Fin W) :
    ((if (localMonotonize M).step i u false = v then (1 : ℝ) else 0) +
     (if (localMonotonize M).step i u true = v then (1 : ℝ) else 0)) =
    ((if M.step i u false = v then (1 : ℝ) else 0) +
     (if M.step i u true = v then (1 : ℝ) else 0)) := by
  dsimp only [localMonotonize]
  by_cases h : robpSuffixProb M (i.1 + 1) i.isLt (M.step i u false) <
      robpSuffixProb M (i.1 + 1) i.isLt (M.step i u true)
  · simp [h, add_comm]
  · simp [h]

/-- Local monotonization preserves `IsRegularROBP` (every layer's underlying directed multigraph is
identical). -/
theorem localMonotonize_isRegularROBP {W n : Nat} (M : ROBP W n) (hreg : IsRegularROBP M) :
    IsRegularROBP (localMonotonize M) := by
  intro i v
  have hreal : ((robpInDegree (localMonotonize M) i v : Nat) : ℝ) =
      ((robpInDegree M i v : Nat) : ℝ) := by
    unfold robpInDegree
    push_cast
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => localMonotonize_edge_pair_sum M i u v
  have hnat : robpInDegree (localMonotonize M) i v = robpInDegree M i v := by
    exact_mod_cast hreal
  rw [hnat, hreg i v]

/-- Local monotonization preserves every suffix acceptance probability `μ(B'_{v→}) = μ(B_{v→})`. -/
theorem localMonotonize_suffixProb_eq {W n : Nat} (M : ROBP W n) :
    ∀ (d : Nat) (_hd : d ≤ n) (v : Fin W),
      robpSuffixProb (localMonotonize M) (n - d) (Nat.sub_le n d) v =
        robpSuffixProb M (n - d) (Nat.sub_le n d) v := by
  intro d
  induction d with
  | zero =>
      intro _ v
      unfold robpSuffixProb robpProbReal robpEvalReal uniformExpect
      simp_rw [robpEval_robpSuffix]
      have hfun : ∀ (N : ROBP W n) (m : Nat) (hm : m = 0) (hle : n - 0 + m ≤ n) (x : Fin m → Bool),
          robpRunFrom N v (n - 0) m hle x = v := by
        intro N m hm hle x; subst hm; rfl
      simp_rw [hfun _ (n - (n - 0)) (by omega)]
      rfl
  | succ d ih =>
      intro _hd v
      let i : Fin n := ⟨n - (d + 1), by omega⟩
      have hi1 : i.1 + 1 = n - d := by dsimp [i]; omega
      rw [robpSuffixProb_step (localMonotonize M) i v, robpSuffixProb_step M i v]
      have hcast : ∀ (t₁ t₂ : Nat) (ht : t₁ = t₂) (h1 : t₁ ≤ n) (N : ROBP W n) (w : Fin W),
          robpSuffixProb N t₁ h1 w = robpSuffixProb N t₂ (ht ▸ h1) w := by
        intro t₁ t₂ ht h1 N w; subst ht; rfl
      rw [hcast (i.1 + 1) (n - d) hi1 i.isLt (localMonotonize M),
        hcast (i.1 + 1) (n - d) hi1 i.isLt (localMonotonize M),
        hcast (i.1 + 1) (n - d) hi1 i.isLt M,
        hcast (i.1 + 1) (n - d) hi1 i.isLt M]
      rw [ih (by omega), ih (by omega)]
      dsimp only [localMonotonize]
      split_ifs <;> simp [add_comm]

/-- Layer-indexed wrapper for `localMonotonize_suffixProb_eq`. -/
theorem localMonotonize_suffixProb_eq' {W n : Nat} (M : ROBP W n) (t : Nat) (ht : t ≤ n)
    (v : Fin W) :
    robpSuffixProb (localMonotonize M) t ht v = robpSuffixProb M t ht v := by
  have hcast : ∀ (t₁ t₂ : Nat) (heq : t₁ = t₂) (h1 : t₁ ≤ n) (N : ROBP W n),
      robpSuffixProb N t₁ h1 v = robpSuffixProb N t₂ (heq ▸ h1) v := by
    intro t₁ t₂ heq h1 N; subst heq; rfl
  have h := localMonotonize_suffixProb_eq M (n - t) (Nat.sub_le n t) v
  rw [hcast (n - (n - t)) t (by omega) _ (localMonotonize M),
    hcast (n - (n - t)) t (by omega) _ M] at h
  exact h

/-- Local monotonization preserves every reaching probability `μ(B'_{→v}) = μ(B_{→v})`. -/
theorem localMonotonize_reachProb_eq {W n : Nat} (M : ROBP W n) :
    ∀ (t : Nat) (ht : t ≤ n) (v : Fin W),
      robpReachProb (localMonotonize M) t ht v = robpReachProb M t ht v := by
  intro t
  induction t with
  | zero =>
      intro _ v
      unfold robpReachProb robpProbReal robpEvalReal robpEval robpPrefix uniformExpect
      simp only [robpRunFrom, localMonotonize]
      rfl
  | succ t ih =>
      intro ht v
      let i : Fin n := ⟨t, by omega⟩
      rw [robpReachProb_step (localMonotonize M) i v, robpReachProb_step M i v]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ih (by omega) u, localMonotonize_edge_pair_sum M i u v]

/-- Local monotonization preserves the overall uniform acceptance probability `μ(B') = μ(B)`. -/
theorem localMonotonize_prob_eq {W n : Nat} (M : ROBP W n) :
    robpProbReal (localMonotonize M) = robpProbReal M := by
  have h0 : ∀ (N : ROBP W n), robpProbReal N = robpSuffixProb N 0 (Nat.zero_le n) N.start := by
    intro N
    unfold robpSuffixProb robpProbReal robpEvalReal
    congr 1
    funext x
    rw [robpEval_robpSuffix]
    rfl
  rw [h0 (localMonotonize M), h0 M]
  exact localMonotonize_suffixProb_eq' M 0 (Nat.zero_le n) M.start

/-- Every first-level suffix Fourier coefficient of `localMonotonize M` equals the absolute value
of the corresponding suffix Fourier coefficient of `M`. -/
theorem localMonotonize_suffix_level1_eq_abs {W n : Nat} (M : ROBP W n) (i : Fin n) (u : Fin W) :
    fourierCoeff (robpEvalReal (robpSuffix (localMonotonize M) i.1 (Nat.le_of_lt i.isLt) u))
        {⟨0, by omega⟩} =
      |fourierCoeff (robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) u)) {⟨0, by omega⟩}| := by
  rw [robpSuffix_level1_coeff_eq (localMonotonize M) i u, robpSuffix_level1_coeff_eq M i u]
  rw [localMonotonize_suffixProb_eq', localMonotonize_suffixProb_eq']
  dsimp only [localMonotonize]
  split_ifs with hlt
  · simp only [Bool.not_false, Bool.not_true]
    rw [abs_of_neg (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith)]

/-- Every first-level suffix Fourier coefficient of `localMonotonize M` is nonnegative. -/
theorem localMonotonize_suffix_level1_nonneg {W n : Nat} (M : ROBP W n) (i : Fin n) (u : Fin W) :
    0 ≤ fourierCoeff (robpEvalReal (robpSuffix (localMonotonize M) i.1 (Nat.le_of_lt i.isLt) u))
        {⟨0, by omega⟩} := by
  rw [localMonotonize_suffix_level1_eq_abs]
  exact abs_nonneg _

/-- Order-preserving embedding `Fin t ↪ Fin n` for `t ≤ n`. -/
def finPrefixEmb {n t : Nat} (ht : t ≤ n) : Fin t ↪ Fin n where
  toFun := fun j => ⟨j.1, by omega⟩
  inj' := fun a b h => Fin.ext (by simpa using congrArg Fin.val h)

/-- **Exact Maximum-Coordinate Fourier Factorization (`robp_fourierCoeff_insert_max`):**
For any layer `i : Fin n` and subset `S ⊆ Fin i.1` of strictly earlier coordinates,
`B̂(S ∪ {i}) = ∑_{v : Fin W} B̂_{→v}(S) · B̂_{v→}({0})`. -/
theorem robp_fourierCoeff_insert_max {W n : Nat} (M : ROBP W n) (i : Fin n)
    (S : Finset (Fin i.1)) :
    fourierCoeff (robpEvalReal M) (insert i (S.map (finPrefixEmb (Nat.le_of_lt i.isLt)))) =
      ∑ v : Fin W,
        fourierCoeff (robpEvalReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) v)) S *
        fourierCoeff (robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) v)) {⟨0, by omega⟩} := by
  have hi_not_mem : i ∉ S.map (finPrefixEmb (Nat.le_of_lt i.isLt)) := by
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
    have hval : j.1 = i.1 := congrArg Fin.val hj
    have hjlt : j.1 < i.1 := j.isLt
    omega
  have hchar : ∀ x : Fin n → Bool,
      fourierChar (insert i (S.map (finPrefixEmb (Nat.le_of_lt i.isLt)))) x =
        fourierChar S (fun j => x ⟨j.1, by omega⟩) *
        fourierChar ({⟨0, by omega⟩} : Finset (Fin (n - i.1))) (fun j => x ⟨i.1 + j.1, by omega⟩) := by
    intro x
    unfold fourierChar
    rw [Finset.prod_insert hi_not_mem, Finset.prod_map, Finset.prod_singleton, mul_comm]
    congr 1
  unfold fourierCoeff
  have hfun : (fun x : Fin n → Bool =>
      robpEvalReal M x * fourierChar (insert i (S.map (finPrefixEmb (Nat.le_of_lt i.isLt)))) x) =
      fun x => ∑ v : Fin W,
        (robpEvalReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) v) (fun j => x ⟨j.1, by omega⟩) *
          fourierChar S (fun j => x ⟨j.1, by omega⟩)) *
        (robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) v) (fun j => x ⟨i.1 + j.1, by omega⟩) *
          fourierChar ({⟨0, by omega⟩} : Finset (Fin (n - i.1))) (fun j => x ⟨i.1 + j.1, by omega⟩)) := by
    funext x
    rw [robpEvalReal_layer_split M i.1 (Nat.le_of_lt i.isLt) x, hchar x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hfun]
  unfold uniformExpect
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact uniformExpect_splitAt_mul n i.1 (Nat.le_of_lt i.isLt)
    (fun y => robpEvalReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) v) y * fourierChar S y)
    (fun z => robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) v) z *
      fourierChar ({⟨0, by omega⟩} : Finset (Fin (n - i.1))) z)

/-- First-level Fourier coefficient factorization:
`B̂({i}) = ∑_{v : Fin W} μ(B_{→v}) · B̂_{v→}({0})`. -/
theorem robp_level1_eq_sum_reach_mul_suffix {W n : Nat} (M : ROBP W n) (i : Fin n) :
    fourierCoeff (robpEvalReal M) {i} =
      ∑ v : Fin W,
        robpReachProb M i.1 (Nat.le_of_lt i.isLt) v *
        fourierCoeff (robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) v)) {⟨0, by omega⟩} := by
  have h := robp_fourierCoeff_insert_max M i ∅
  simp only [Finset.map_empty, fourierCoeff_empty] at h
  exact h

/-- For `localMonotonize M`, every first-level Fourier coefficient is nonnegative, so
`L_{1, 1}(B') = ∑_i B̂'({i}) = ∑_i ∑_v μ(B'_{→v}) · B̂'_{v→}({0})`. -/
theorem localMonotonize_fourierL1Level_one_eq {W n : Nat} (M : ROBP W n) :
    fourierL1Level (robpEvalReal (localMonotonize M)) 1 =
      ∑ i : Fin n, ∑ v : Fin W,
        robpReachProb (localMonotonize M) i.1 (Nat.le_of_lt i.isLt) v *
        fourierCoeff (robpEvalReal (robpSuffix (localMonotonize M) i.1 (Nat.le_of_lt i.isLt) v))
          {⟨0, by omega⟩} := by
  rw [fourierL1Level_one_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [robp_level1_eq_sum_reach_mul_suffix (localMonotonize M) i]
  exact abs_of_nonneg (Finset.sum_nonneg fun v _ =>
    mul_nonneg (robpProbReal_nonneg _) (localMonotonize_suffix_level1_nonneg M i v))

/-- **Claim 19 (`lpv22_claim19_level_reduction`, `CHRT '18` / `LPV '22`):**
For every `ROBP W n` `M` and every level `k : Nat`,
`L_{1, k + 1}(M) ≤ ∑_{i : Fin n} ∑_{v : Fin W} L_{1, k}(M_{→v}) · (B'_{v→})^({0})`,
where `B' = localMonotonize M`. -/
theorem lpv22_claim19_level_reduction {W n : Nat} (M : ROBP W n) (k : Nat) :
    fourierL1Level (robpEvalReal M) (k + 1) ≤
      ∑ i : Fin n, ∑ v : Fin W,
        fourierL1Level (robpEvalReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) v)) k *
        fourierCoeff (robpEvalReal (robpSuffix (localMonotonize M) i.1 (Nat.le_of_lt i.isLt) v))
          {⟨0, by omega⟩} := by
  -- Partition `(k + 1)`-subsets `T ⊆ Fin n` by their maximum element `i = T.max'`.
  let emb (i : Fin n) (S : Finset (Fin i.1)) : Finset (Fin n) :=
    insert i (S.map (finPrefixEmb (Nat.le_of_lt i.isLt)))
  let dom (i : Fin n) : Finset (Finset (Fin i.1)) :=
    (Finset.univ : Finset (Finset (Fin i.1))).filter fun S => S.card = k
  let fiber (i : Fin n) : Finset (Finset (Fin n)) := (dom i).image (emb i)
  have hi_not : ∀ (i : Fin n) (S : Finset (Fin i.1)),
      i ∉ S.map (finPrefixEmb (Nat.le_of_lt i.isLt)) := by
    intro i S hm
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm
    have hval : j.1 = i.1 := congrArg Fin.val hj
    have hjlt : j.1 < i.1 := j.isLt
    omega
  have hmax : ∀ (i : Fin n) (S : Finset (Fin i.1)),
      (emb i S).max' (Finset.insert_nonempty _ _) = i := by
    intro i S
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hmem
      · exact le_rfl
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hmem
        exact le_of_lt j.isLt
    · exact Finset.le_max' _ i (Finset.mem_insert_self _ _)
  have hinj : ∀ (i : Fin n) (S₁ S₂ : Finset (Fin i.1)), emb i S₁ = emb i S₂ → S₁ = S₂ := by
    intro i S₁ S₂ heq
    have hmap : S₁.map (finPrefixEmb (Nat.le_of_lt i.isLt)) =
        S₂.map (finPrefixEmb (Nat.le_of_lt i.isLt)) := by
      have h := congrArg (fun A => A.erase i) heq
      simpa [emb, Finset.erase_insert (hi_not i S₁), Finset.erase_insert (hi_not i S₂)] using h
    exact Finset.map_injective _ hmap
  have hunion :
      (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k + 1) =
        (Finset.univ : Finset (Fin n)).biUnion fiber := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber, dom,
      Finset.mem_image]
    constructor
    · intro hcard
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let i := T.max' hne
      let S : Finset (Fin i.1) := Finset.univ.filter fun j => (⟨j.1, by omega⟩ : Fin n) ∈ T
      have hmap_eq : emb i S = T := by
        ext x
        simp only [emb, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, finPrefixEmb, Function.Embedding.coeFn_mk, S]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact Finset.max'_mem T hne
          · exact hj
        · intro hx
          have hle : x ≤ i := Finset.le_max' T x hx
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨x.1, hlt⟩, hx, rfl⟩
      have hScard : S.card = k := by
        have h1 := congrArg Finset.card hmap_eq
        simp only [emb, Finset.card_insert_of_notMem (hi_not i S), Finset.card_map, hcard] at h1
        omega
      exact ⟨i, S, hScard, hmap_eq⟩
    · rintro ⟨i, S, hScard, rfl⟩
      simp only [emb, Finset.card_insert_of_notMem (hi_not i S), Finset.card_map, hScard]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) fiber := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨S₁, _, rfl⟩ := Finset.mem_image.mp hT1
    obtain ⟨S₂, _, hEq⟩ := Finset.mem_image.mp hT2
    have h1 := hmax i₁ S₁
    have h2 := hmax i₂ S₂
    have heq_max : (emb i₁ S₁).max' (Finset.insert_nonempty _ _) =
        (emb i₂ S₂).max' (Finset.insert_nonempty _ _) := by
      congr 1
      exact hEq.symm
    exact hne (h1.symm.trans (heq_max.trans h2))
  have hpart :
      fourierL1Level (robpEvalReal M) (k + 1) =
        ∑ i : Fin n, ∑ S ∈ dom i, |fourierCoeff (robpEvalReal M) (emb i S)| := by
    unfold fourierL1Level
    rw [hunion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_image (fun S₁ _ S₂ _ h => hinj i S₁ S₂ h)
  rw [hpart]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    ∑ S ∈ dom i, |fourierCoeff (robpEvalReal M) (emb i S)|
      ≤ ∑ S ∈ dom i,
          ∑ v : Fin W,
            |fourierCoeff (robpEvalReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) v)) S| *
            |fourierCoeff (robpEvalReal (robpSuffix M i.1 (Nat.le_of_lt i.isLt) v))
              {⟨0, by omega⟩}| := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [robp_fourierCoeff_insert_max M i S]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine Finset.sum_le_sum fun v _ => by rw [abs_mul]
    _ = ∑ v : Fin W,
          fourierL1Level (robpEvalReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) v)) k *
          fourierCoeff (robpEvalReal (robpSuffix (localMonotonize M) i.1 (Nat.le_of_lt i.isLt) v))
            {⟨0, by omega⟩} := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_mul, ← localMonotonize_suffix_level1_eq_abs M i v]
        rfl

/-- **Theorem 20 (`lpv22_theorem20_bounded_width_fourier`, `LPV '22`):**
For every regular ROBP `M : ROBP W n` of width `W` and every level `k : Nat`,
`L_{1, k}(M) ≤ Pr[M(U_n) = 1] · (W - 1)^k`. -/
theorem lpv22_theorem20_bounded_width_fourier {W n : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    (k : Nat) :
    fourierL1Level (robpEvalReal M) k ≤ robpProbReal M * ((W - 1 : Nat) : ℝ) ^ k := by
  induction k generalizing n with
  | zero =>
      unfold fourierL1Level
      have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 0) = {∅} := by
        ext S; simp [Finset.card_eq_zero]
      rw [hfilt, Finset.sum_singleton, fourierCoeff_empty, pow_zero, mul_one]
      exact le_of_eq (abs_of_nonneg (robpProbReal_nonneg M))
  | succ k ih =>
      have hclaim := lpv22_claim19_level_reduction M k
      have hstep :
          (∑ i : Fin n, ∑ v : Fin W,
              fourierL1Level (robpEvalReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) v)) k *
              fourierCoeff (robpEvalReal (robpSuffix (localMonotonize M) i.1 (Nat.le_of_lt i.isLt) v))
                {⟨0, by omega⟩}) ≤
          ((W - 1 : Nat) : ℝ) ^ k * fourierL1Level (robpEvalReal (localMonotonize M)) 1 := by
        rw [localMonotonize_fourierL1Level_one_eq M, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        have hih := ih (robpPrefix M i.1 (Nat.le_of_lt i.isLt) v)
          (isRegularROBP_robpPrefix hreg i.1 (Nat.le_of_lt i.isLt) v)
        have hreach : robpProbReal (robpPrefix M i.1 (Nat.le_of_lt i.isLt) v) =
            robpReachProb (localMonotonize M) i.1 (Nat.le_of_lt i.isLt) v :=
          (localMonotonize_reachProb_eq M i.1 (Nat.le_of_lt i.isLt) v).symm
        have hnonneg := localMonotonize_suffix_level1_nonneg M i v
        have hmul := mul_le_mul_of_nonneg_right hih hnonneg
        rw [hreach] at hmul
        linarith
      have hL1 := lpv22_lemma18_width_dependent (localMonotonize M)
        (localMonotonize_isRegularROBP M hreg)
      rw [localMonotonize_prob_eq M] at hL1
      have hpow0 : (0 : ℝ) ≤ ((W - 1 : Nat) : ℝ) ^ k := by positivity
      calc
        fourierL1Level (robpEvalReal M) (k + 1)
          ≤ ((W - 1 : Nat) : ℝ) ^ k * fourierL1Level (robpEvalReal (localMonotonize M)) 1 :=
            le_trans hclaim hstep
        _ ≤ ((W - 1 : Nat) : ℝ) ^ k * (robpProbReal M * ((W - 1 : Nat) : ℝ)) :=
            mul_le_mul_of_nonneg_left hL1 hpow0
        _ = robpProbReal M * ((W - 1 : Nat) : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Unordered Theorem 20 for any arbitrary-variable-order regular `PermROBP`. -/
theorem lpv22_theorem20_unordered {W n : Nat} (B : PermROBP W n) (hreg : IsRegularROBP B.prog)
    (k : Nat) :
    fourierL1Level (fun x => boolToReal (B.eval x)) k ≤
      robpProbReal B.prog * ((W - 1 : Nat) : ℝ) ^ k := by
  rw [permROBP_fourierL1Level_eq B k]
  exact lpv22_theorem20_bounded_width_fourier B.prog hreg k

/-- Theorem 20 specialized to `UnorderedStatePermROBP`. -/
theorem lpv22_theorem20_unordered_statePerm {W n : Nat} (P : UnorderedStatePermROBP W n)
    (k : Nat) :
    fourierL1Level P.evalReal k ≤ robpProbReal P.prog * ((W - 1 : Nat) : ℝ) ^ k :=
  lpv22_theorem20_unordered P.toPermROBP (isStatePermROBP_implies_isRegularROBP P.isPerm) k

end LocalMonotonizationAndTheorem20

/-! ## Section 4: Sharpness (`AND_{w-1}`) & Structural Counterexamples -/

section SharpnessAndCounterexamples

/-- Width-`w` (`w ≥ 1`) state-permutation ROBP of length `w - 1` computing `AND_{w-1}`:
starts at `0`, holds state on `true`, advances `+1 (mod w)` on `false`, and accepts iff final
state is `0`. -/
def andPermROBP (w : Nat) (hw : 1 ≤ w) : ROBP w (w - 1) where
  start := ⟨0, by omega⟩
  step := fun _ u b => if b then u else ⟨(u.1 + 1) % w, Nat.mod_lt _ (by omega)⟩
  acc := fun u => decide (u.1 = 0)

/-- `andPermROBP w hw` is a state-permutation ROBP (hence also regular). -/
theorem andPermROBP_isStatePermROBP (w : Nat) (hw : 1 ≤ w) :
    IsStatePermROBP (andPermROBP w hw) := by
  intro _ b
  cases b with
  | true =>
      dsimp [andPermROBP]
      exact Function.bijective_id
  | false =>
      dsimp [andPermROBP]
      refine ⟨fun u₁ u₂ h => ?_, fun v => ?_⟩
      · have hval : (u₁.1 + 1) % w = (u₂.1 + 1) % w := congrArg Fin.val h
        apply Fin.ext
        by_cases h1 : u₁.1 + 1 < w <;> by_cases h2 : u₂.1 + 1 < w
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
        · have heq2 : u₂.1 + 1 = w := by omega
          rw [Nat.mod_eq_of_lt h1, heq2, Nat.mod_self] at hval; omega
        · have heq1 : u₁.1 + 1 = w := by omega
          rw [heq1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
        · omega
      · refine ⟨⟨(v.1 + w - 1) % w, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
        dsimp only
        by_cases hv : v.1 = 0
        · rw [hv, zero_add, Nat.mod_eq_of_lt (by omega : w - 1 < w)]
          have : w - 1 + 1 = w := by omega
          rw [this, Nat.mod_self]
        · have hlt : v.1 - 1 < w := by omega
          have hmod : (v.1 + w - 1) % w = v.1 - 1 := by
            have : v.1 + w - 1 = (v.1 - 1) + w := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          rw [hmod]
          have : v.1 - 1 + 1 = v.1 := by omega
          rw [this, Nat.mod_eq_of_lt v.isLt]

/-- `andPermROBP w hw` is a regular ROBP. -/
theorem andPermROBP_isRegularROBP (w : Nat) (hw : 1 ≤ w) :
    IsRegularROBP (andPermROBP w hw) :=
  isStatePermROBP_implies_isRegularROBP (andPermROBP_isStatePermROBP w hw)

/-- `andPermROBP w hw` has exactly `1` accept state (`state 0`). -/
theorem andPermROBP_acceptCount (w : Nat) (hw : 1 ≤ w) :
    robpAcceptCount (andPermROBP w hw) = 1 := by
  unfold robpAcceptCount andPermROBP
  have hfilt : (Finset.univ.filter fun s : Fin w => decide (s.1 = 0) = true) =
      {⟨0, by omega⟩} := by
    ext s; simp [Fin.ext_iff]
  rw [hfilt, Finset.card_singleton]

/-- Exact state invariant of `andPermROBP w hw`: after `m ≤ w - 1` steps, the state value equals
the number of `false` bits read so far. -/
private theorem andPermROBP_run_val (w : Nat) (hw : 1 ≤ w) :
    ∀ (m : Nat) (hm : 0 + m ≤ w - 1) (bits : Fin m → Bool),
      (robpRunFrom (andPermROBP w hw) ⟨0, by omega⟩ 0 m hm bits).1 =
        (Finset.univ.filter fun i : Fin m => bits i = false).card := by
  intro m
  induction m with
  | zero =>
      intro _ _; simp [robpRunFrom]
  | succ m ih =>
      intro hm bits
      have hih := ih (by omega) (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
      have hcard_le : (Finset.univ.filter fun i : Fin m =>
          bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ = false).card ≤ m := by
        calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
          _ = m := by simp
      have hsplit : (Finset.univ.filter fun i : Fin (m + 1) => bits i = false).card =
          (Finset.univ.filter fun i : Fin m =>
              bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ = false).card +
          (if bits ⟨m, Nat.lt_succ_self m⟩ = false then 1 else 0) := by
        simp only [Finset.card_filter, Fin.sum_univ_castSucc]
        rfl
      rw [hsplit]
      set r := robpRunFrom (andPermROBP w hw) ⟨0, by omega⟩ 0 m (by omega)
        (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) with hr
      have hstep_val : robpRunFrom (andPermROBP w hw) ⟨0, by omega⟩ 0 (m + 1) hm bits =
          (andPermROBP w hw).step ⟨0 + m, by omega⟩ r (bits ⟨m, Nat.lt_succ_self m⟩) := rfl
      rw [hstep_val]
      cases hb : bits ⟨m, Nat.lt_succ_self m⟩
      · dsimp only [andPermROBP]
        simp only [Bool.false_eq_true, ↓reduceIte, hih]
        exact Nat.mod_eq_of_lt (by omega)
      · dsimp only [andPermROBP]
        simp only [↓reduceIte, Bool.true_eq_false, add_zero, hih]

/-- `andPermROBP w hw` computes exact conjunction `∀ i, x i = true`. -/
theorem andPermROBP_eval (w : Nat) (hw : 1 ≤ w) (x : Fin (w - 1) → Bool) :
    robpEval (andPermROBP w hw) x = decide (x = fun _ => true) := by
  unfold robpEval
  change decide ((robpRunFrom (andPermROBP w hw) ⟨0, by omega⟩ 0 (w - 1) (by omega) x).1 = 0) = _
  rw [andPermROBP_run_val w hw (w - 1) (by omega) x]
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext fun i => Bool.eq_true_of_not_eq_false (@h i),
    fun h => fun i => by simp [h]⟩

/-- Exact uniform acceptance probability `2^{-(w - 1)}` of `andPermROBP w hw`. -/
theorem andPermROBP_probReal (w : Nat) (hw : 1 ≤ w) :
    robpProbReal (andPermROBP w hw) = ((2 : ℝ) ^ (w - 1))⁻¹ := by
  unfold robpProbReal robpEvalReal uniformExpect
  have hsum : ∑ x : Fin (w - 1) → Bool, boolToReal (robpEval (andPermROBP w hw) x) = 1 := by
    rw [Finset.sum_eq_single (fun _ : Fin (w - 1) => true)]
    · rw [andPermROBP_eval]; simp [boolToReal]
    · intro x _ hx; rw [andPermROBP_eval]; simp [hx, boolToReal]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum, mul_one]
  simp [Fintype.card_fun]

/-- **Sharpness of Theorem 20 & Lemma 18 on `AND_{w-1}` (`andPermROBP_fourierL1Level_eq`):**
For every `w ≥ 1` and every `k : Nat`,
`L_{1, k}(andPermROBP w) = Pr[AND_{w-1} = 1] · C(w - 1, k)`.
In particular, at `k = 1`, `L_{1, 1}(andPermROBP w) = Pr[AND_{w-1} = 1] · (w - 1)` achieves exact
equality in Theorem 20 and Lemma 18. -/
theorem andPermROBP_fourierL1Level_eq (w : Nat) (hw : 1 ≤ w) (k : Nat) :
    fourierL1Level (robpEvalReal (andPermROBP w hw)) k =
      robpProbReal (andPermROBP w hw) * ((w - 1).choose k : ℝ) := by
  unfold fourierL1Level
  have hcoeff : ∀ S : Finset (Fin (w - 1)),
      |fourierCoeff (robpEvalReal (andPermROBP w hw)) S| = ((2 : ℝ) ^ (w - 1))⁻¹ := by
    intro S
    unfold fourierCoeff robpEvalReal uniformExpect
    have hsum : (∑ x : Fin (w - 1) → Bool,
        boolToReal (robpEval (andPermROBP w hw) x) * fourierChar S x) =
        fourierChar S (fun _ => true) := by
      rw [Finset.sum_eq_single (fun _ : Fin (w - 1) => true)]
      · rw [andPermROBP_eval]; simp [boolToReal]
      · intro x _ hx; rw [andPermROBP_eval]; simp [hx, boolToReal]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum, abs_mul, abs_fourierChar, mul_one]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    exact abs_of_nonneg (by positivity)
  rw [Finset.sum_congr rfl (fun S _ => hcoeff S), Finset.sum_const, nsmul_eq_mul,
    andPermROBP_probReal w hw, mul_comm]
  congr 1
  have hcard : ((Finset.univ : Finset (Finset (Fin (w - 1)))).filter (fun S => S.card = k)).card =
      (w - 1).choose k := by
    have huniv : (Finset.univ : Finset (Finset (Fin (w - 1)))) =
        (Finset.univ : Finset (Fin (w - 1))).powerset := by
      ext S; simp
    rw [huniv, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  exact_mod_cast hcard

/-- Width-`2` non-regular ROBP computing `OR_n` with `1` accept state (`state 1` absorbs both bits,
giving in-degree `3 ≠ 2`). -/
def orNonRegROBP (n : Nat) : ROBP 2 n where
  start := ⟨0, by decide⟩
  step := fun _ u b => if u.1 = 1 ∨ b = true then ⟨1, by decide⟩ else ⟨0, by decide⟩
  acc := fun u => decide (u.1 = 1)

/-- `orNonRegROBP n` violates `IsRegularROBP` for every `n ≥ 1` (state `1` has in-degree `3`). -/
theorem orNonRegROBP_not_isRegularROBP {n : Nat} (hn : 1 ≤ n) :
    ¬ IsRegularROBP (orNonRegROBP n) := by
  intro hreg
  have h := hreg ⟨0, hn⟩ ⟨1, by decide⟩
  have h3 : robpInDegree (orNonRegROBP n) ⟨0, hn⟩ ⟨1, by decide⟩ = 3 := by
    unfold robpInDegree
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [orNonRegROBP]
  omega

/-- `orNonRegROBP n` has exactly `1` accept state. -/
theorem orNonRegROBP_acceptCount (n : Nat) : robpAcceptCount (orNonRegROBP n) = 1 := by
  unfold robpAcceptCount
  rw [Finset.card_filter, Fin.sum_univ_two]
  dsimp [orNonRegROBP]

/-- `orNonRegROBP n` evaluates to `false` iff all input bits are `false`. -/
theorem orNonRegROBP_eval (n : Nat) (x : Fin n → Bool) :
    robpEval (orNonRegROBP n) x = !decide (x = fun _ => false) := by
  have hrun : ∀ (m : Nat) (hm : 0 + m ≤ n) (bits : Fin m → Bool),
      (robpRunFrom (orNonRegROBP n) ⟨0, by decide⟩ 0 m hm bits).1 = 0 ↔
        bits = fun _ => false := by
    intro m
    induction m with
    | zero =>
        intro _ bits
        simp only [robpRunFrom, true_iff]
        funext i; exact Fin.elim0 i
    | succ m ih =>
        intro hm bits
        have hih := ih (by omega) (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
        set u := robpRunFrom (orNonRegROBP n) ⟨0, by decide⟩ 0 m (by omega)
          (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) with hu
        have hstep_eq : robpRunFrom (orNonRegROBP n) ⟨0, by decide⟩ 0 (m + 1) hm bits =
            (orNonRegROBP n).step ⟨0 + m, by omega⟩ u (bits ⟨m, Nat.lt_succ_self m⟩) := rfl
        rw [hstep_eq]
        dsimp only [orNonRegROBP]
        constructor
        · intro h0
          by_cases h : u.1 = 1 ∨ bits ⟨m, Nat.lt_succ_self m⟩ = true
          · simp [h] at h0
          · push Not at h
            have hu0 : u.1 = 0 := by have := u.isLt; omega
            have hinit := hih.mp hu0
            funext i
            by_cases hi : i.1 < m
            · exact congrFun hinit ⟨i.1, hi⟩
            · have hi_lt : i.1 < m + 1 := i.isLt
              have hi_eq : i.1 = m := by omega
              have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi_eq
              rw [heq]; exact Bool.eq_false_iff.mpr h.2
        · intro hall
          have hinit : (fun i : Fin m => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) = fun _ => false := by
            funext i; exact congrFun hall ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
          have hu0 : u.1 = 0 := hih.mpr hinit
          have hlast : bits ⟨m, Nat.lt_succ_self m⟩ = false :=
            congrFun hall ⟨m, Nat.lt_succ_self m⟩
          simp [hu0, hlast]
  unfold robpEval
  have h0 := hrun n (by omega) x
  set u := robpRunFrom (orNonRegROBP n) ⟨0, by decide⟩ 0 n (by omega) x with hu
  change decide (u.1 = 1) = !decide (x = fun _ => false)
  by_cases hx : x = fun _ => false
  · have hu0 : u.1 = 0 := h0.mpr hx
    simp [hu0, hx]
  · have hu0 : u.1 ≠ 0 := fun h => hx (h0.mp h)
    have hu1 : u.1 = 1 := by have := u.isLt; omega
    simp [hu1, hx]

/-- **Regularity Necessity Counterexample (`orNonRegROBP_violates_lemma18`):**
Without `IsRegularROBP`, width-`2` `OR_n` (`s = 1`) has `Pr[OR_n = 0] = 2^{-n}` yet
`L_{1, 1}(OR_n) = n · 2^{-n} > s · Pr[OR_n = 0]` for every `n ≥ 2`. -/
theorem orNonRegROBP_violates_lemma18 {n : Nat} (hn : 2 ≤ n) :
    (robpAcceptCount (orNonRegROBP n) : ℝ) * (1 - robpProbReal (orNonRegROBP n)) <
      fourierL1Level (robpEvalReal (orNonRegROBP n)) 1 := by
  have h1sub : (fun x : Fin n → Bool => 1 - robpEvalReal (orNonRegROBP n) x) =
      fun x => if x = fun _ => false then (1 : ℝ) else 0 := by
    funext x
    unfold robpEvalReal
    rw [orNonRegROBP_eval]
    by_cases hx : x = fun _ => false <;> simp [hx, boolToReal]
  have hrej : 1 - robpProbReal (orNonRegROBP n) = ((2 : ℝ) ^ n)⁻¹ := by
    have havg : uniformExpect (fun x : Fin n → Bool => 1 - robpEvalReal (orNonRegROBP n) x) =
        1 - robpProbReal (orNonRegROBP n) := by
      unfold robpProbReal uniformExpect
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hpos : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hpos]
    rw [← havg, h1sub]
    unfold uniformExpect
    rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · simp [Fintype.card_fun]
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hL1 : fourierL1Level (robpEvalReal (orNonRegROBP n)) 1 = (n : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    rw [← fourierL1Level_one_sub _ (le_refl 1), h1sub, fourierL1Level_one_eq_sum]
    have hterm : ∀ i : Fin n,
        |fourierCoeff (fun x : Fin n → Bool => if x = fun _ => false then (1 : ℝ) else 0) {i}| =
          ((2 : ℝ) ^ n)⁻¹ := by
      intro i
      unfold fourierCoeff uniformExpect
      rw [Finset.sum_eq_single (fun _ : Fin n => false)]
      · simp only [↓reduceIte, one_mul, fourierChar, Finset.prod_singleton, boolSign,
          Bool.false_eq_true, mul_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Nat.cast_pow, Nat.cast_ofNat]
        exact abs_of_nonneg (by positivity)
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [orNonRegROBP_acceptCount, hrej, hL1]
  push_cast
  have h2pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  have hn_r : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  nlinarith

/-- Minimal width-`2`, length-`1` state-permutation ROBP whose `localMonotonize` preserves
`IsRegularROBP` while breaking `IsStatePermROBP` (and whose subsequent partial restriction breaks
`IsRegularROBP`). -/
def monotonizeBreaksPermROBP : ROBP 2 1 where
  start := ⟨0, by decide⟩
  step := fun _ u b => if b then ⟨1 - u.1, by omega⟩ else u
  acc := fun u => decide (u.1 = 0)

/-- `monotonizeBreaksPermROBP` is a valid state-permutation ROBP. -/
theorem monotonizeBreaksPermROBP_isStatePermROBP :
    IsStatePermROBP monotonizeBreaksPermROBP := by
  intro _ b
  cases b with
  | false =>
      dsimp [monotonizeBreaksPermROBP]
      exact Function.bijective_id
  | true =>
      dsimp [monotonizeBreaksPermROBP]
      refine ⟨fun u₁ u₂ h => ?_, fun v => ⟨⟨1 - v.1, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
      have hv := congrArg Fin.val h
      exact Fin.ext (by dsimp at hv; omega)

/-- **Local Monotonization Breaks `IsStatePermROBP` (`localMonotonize_breaks_statePerm`):**
`localMonotonize monotonizeBreaksPermROBP` remains `IsRegularROBP`, yet collides on `b = false`
(`u = 0` and `u = 1` both map to `0`), violating `IsStatePermROBP`. This explains why Theorem 20's
induction must operate on the broader class of regular ROBPs even to bound permutation ROBPs. -/
theorem localMonotonize_breaks_statePerm :
    IsRegularROBP (localMonotonize monotonizeBreaksPermROBP) ∧
    ¬ IsStatePermROBP (localMonotonize monotonizeBreaksPermROBP) := by
  refine ⟨localMonotonize_isRegularROBP _
    (isStatePermROBP_implies_isRegularROBP monotonizeBreaksPermROBP_isStatePermROBP), ?_⟩
  intro hp
  have hsuf0 : robpSuffixProb monotonizeBreaksPermROBP 1 (by decide) ⟨0, by decide⟩ = 1 := by
    unfold robpSuffixProb robpProbReal robpEvalReal robpEval robpSuffix uniformExpect
    simp [robpRunFrom, monotonizeBreaksPermROBP, boolToReal]
  have hsuf1 : robpSuffixProb monotonizeBreaksPermROBP 1 (by decide) ⟨1, by decide⟩ = 0 := by
    unfold robpSuffixProb robpProbReal robpEvalReal robpEval robpSuffix uniformExpect
    simp [robpRunFrom, monotonizeBreaksPermROBP, boolToReal]
  have hstep0 : (localMonotonize monotonizeBreaksPermROBP).step ⟨0, by decide⟩ ⟨0, by decide⟩ false =
      ⟨0, by decide⟩ := by
    dsimp only [localMonotonize]
    have h0f : monotonizeBreaksPermROBP.step ⟨0, by decide⟩ ⟨0, by decide⟩ false = ⟨0, by decide⟩ := rfl
    have h0t : monotonizeBreaksPermROBP.step ⟨0, by decide⟩ ⟨0, by decide⟩ true = ⟨1, by decide⟩ := rfl
    rw [h0f, h0t, hsuf0, hsuf1]
    simp
  have hstep1 : (localMonotonize monotonizeBreaksPermROBP).step ⟨0, by decide⟩ ⟨1, by decide⟩ false =
      ⟨0, by decide⟩ := by
    dsimp only [localMonotonize]
    have h1f : monotonizeBreaksPermROBP.step ⟨0, by decide⟩ ⟨1, by decide⟩ false = ⟨1, by decide⟩ := rfl
    have h1t : monotonizeBreaksPermROBP.step ⟨0, by decide⟩ ⟨1, by decide⟩ true = ⟨0, by decide⟩ := rfl
    rw [h1f, h1t, hsuf0, hsuf1]
    simp only [Bool.not_false, zero_lt_one, ↓reduceIte]
    exact h1t
  have hinj := (hp ⟨0, by decide⟩ false).1 (hstep0.trans hstep1.symm)
  have hval := congrArg Fin.val hinj
  norm_num at hval

/-- **Partial Restriction Breaks `IsRegularROBP` (`robpRestrict_breaks_isRegularROBP`):**
Fixing the input bit of the regular ROBP `localMonotonize monotonizeBreaksPermROBP` to `false`
yields a non-regular ROBP (state `0` acquires in-degree `4`), contrasting with
`isStatePermROBP_robpRestrict`. -/
theorem robpRestrict_breaks_isRegularROBP :
    IsRegularROBP (localMonotonize monotonizeBreaksPermROBP) ∧
    ¬ IsRegularROBP (robpRestrict (localMonotonize monotonizeBreaksPermROBP) (fun _ => some false)) := by
  refine ⟨localMonotonize_breaks_statePerm.1, ?_⟩
  intro hreg
  have hsuf0 : robpSuffixProb monotonizeBreaksPermROBP 1 (by decide) ⟨0, by decide⟩ = 1 := by
    unfold robpSuffixProb robpProbReal robpEvalReal robpEval robpSuffix uniformExpect
    simp [robpRunFrom, monotonizeBreaksPermROBP, boolToReal]
  have hsuf1 : robpSuffixProb monotonizeBreaksPermROBP 1 (by decide) ⟨1, by decide⟩ = 0 := by
    unfold robpSuffixProb robpProbReal robpEvalReal robpEval robpSuffix uniformExpect
    simp [robpRunFrom, monotonizeBreaksPermROBP, boolToReal]
  have hstep0 : (localMonotonize monotonizeBreaksPermROBP).step ⟨0, by decide⟩ ⟨0, by decide⟩ false =
      ⟨0, by decide⟩ := by
    dsimp only [localMonotonize]
    have h0f : monotonizeBreaksPermROBP.step ⟨0, by decide⟩ ⟨0, by decide⟩ false = ⟨0, by decide⟩ := rfl
    have h0t : monotonizeBreaksPermROBP.step ⟨0, by decide⟩ ⟨0, by decide⟩ true = ⟨1, by decide⟩ := rfl
    rw [h0f, h0t, hsuf0, hsuf1]; simp
  have hstep1 : (localMonotonize monotonizeBreaksPermROBP).step ⟨0, by decide⟩ ⟨1, by decide⟩ false =
      ⟨0, by decide⟩ := by
    dsimp only [localMonotonize]
    have h1f : monotonizeBreaksPermROBP.step ⟨0, by decide⟩ ⟨1, by decide⟩ false = ⟨1, by decide⟩ := rfl
    have h1t : monotonizeBreaksPermROBP.step ⟨0, by decide⟩ ⟨1, by decide⟩ true = ⟨0, by decide⟩ := rfl
    rw [h1f, h1t, hsuf0, hsuf1]
    simp only [Bool.not_false, zero_lt_one, ↓reduceIte]
    exact h1t
  have hdeg := hreg ⟨0, by decide⟩ ⟨0, by decide⟩
  unfold robpInDegree robpRestrict at hdeg
  dsimp only [Option.getD] at hdeg
  have hall : ∀ u : Fin 2,
      (localMonotonize monotonizeBreaksPermROBP).step ⟨0, by decide⟩ u false = ⟨0, by decide⟩ := by
    intro u; fin_cases u
    · exact hstep0
    · exact hstep1
  have hfilt : (Finset.univ.filter fun u : Fin 2 =>
      (localMonotonize monotonizeBreaksPermROBP).step ⟨0, by decide⟩ u false = ⟨0, by decide⟩) =
      Finset.univ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hall u
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hdeg
  omega

/-- Concrete `decide` witness certifying `andPermROBP 4`, `orNonRegROBP 3`, and
`monotonizeBreaksPermROBP` evaluations. -/
theorem lpv22_first_level_concrete_decide_witness :
    robpEval (andPermROBP 4 (by decide)) (fun _ => true) = true ∧
    robpEval (andPermROBP 4 (by decide)) (fun i => decide (i.1 ≠ 0)) = false ∧
    robpEval (orNonRegROBP 3) (fun _ => false) = false ∧
    robpEval (orNonRegROBP 3) (fun i => decide (i.1 = 2)) = true ∧
    robpInDegree (orNonRegROBP 3) ⟨0, by decide⟩ ⟨1, by decide⟩ = 3 ∧
    robpEval monotonizeBreaksPermROBP (fun _ => false) = true ∧
    robpEval monotonizeBreaksPermROBP (fun _ => true) = false := by
  decide

end SharpnessAndCounterexamples

/-! ## Section 5: Biased Restrictions, Disjoint Composition (`Thm. 25`), & Group Products (`Def. 15`, `Cor. 16`) -/

section DisjointCompositionAndGroupProducts

attribute [local instance 2000] Fintype.decidablePiFintype

/-- Single-coordinate weight of the biased random restriction `R_β` at bias `b ∈ [-1, 1]`:
leaves coordinate free (`none`) with probability `1 - |b|`, fixes it to `false` (`+1`) with
probability `max b 0`, and fixes it to `true` (`-1`) with probability `max (-b) 0`. -/
noncomputable def biasCoordWeight (b : ℝ) : Option Bool → ℝ
  | none => 1 - |b|
  | some false => if 0 ≤ b then b else 0
  | some true => if 0 ≤ b then 0 else -b

/-- Product PMF of the biased random restriction `R_β` on `α → Option Bool`. -/
noncomputable def biasRestrictPMF {α : Type} [Fintype α] (β : α → ℝ) (ρ : α → Option Bool) : ℝ :=
  ∏ i : α, biasCoordWeight (β i) (ρ i)

/-- Single-coordinate nonnegativity of `biasCoordWeight b` when `|b| ≤ 1`. -/
theorem biasCoordWeight_nonneg {b : ℝ} (hb : |b| ≤ 1) (o : Option Bool) :
    0 ≤ biasCoordWeight b o := by
  cases o with
  | none => simp only [biasCoordWeight]; linarith
  | some c =>
      cases c with
      | false =>
          simp only [biasCoordWeight]
          split_ifs with h <;> linarith
      | true =>
          simp only [biasCoordWeight]
          split_ifs with h <;> linarith

/-- Nonnegativity of `biasRestrictPMF β ρ` whenever `∀ i, |β i| ≤ 1`. -/
theorem biasRestrictPMF_nonneg {α : Type} [Fintype α] {β : α → ℝ} (hβ : ∀ i, |β i| ≤ 1)
    (ρ : α → Option Bool) : 0 ≤ biasRestrictPMF β ρ :=
  Finset.prod_nonneg fun i _ => biasCoordWeight_nonneg (hβ i) (ρ i)

/-- Single-coordinate normalization of `biasCoordWeight b`. -/
theorem sum_biasCoordWeight (b : ℝ) : ∑ o : Option Bool, biasCoordWeight b o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [biasCoordWeight]
  by_cases h : 0 ≤ b
  · simp only [h, ↓reduceIte, abs_of_nonneg h]; ring
  · simp only [h, ↓reduceIte, abs_of_neg (not_le.mp h)]; ring

/-- `biasRestrictPMF β` sums to `1` over all partial restrictions `ρ : α → Option Bool`. -/
theorem sum_biasRestrictPMF {α : Type} [Fintype α] [DecidableEq α] (β : α → ℝ) :
    ∑ ρ : α → Option Bool, biasRestrictPMF β ρ = 1 := by
  unfold biasRestrictPMF
  rw [← Fintype.prod_sum (fun i o => biasCoordWeight (β i) o)]
  exact Finset.prod_eq_one fun i _ => sum_biasCoordWeight (β i)

/-- Single-coordinate fixed-value expectation under `biasCoordWeight b` equals `b`. -/
theorem sum_biasCoordWeight_sign (b : ℝ) :
    ∑ o : Option Bool,
        biasCoordWeight b o * (match o with | none => (0 : ℝ) | some c => boolSign c) = b := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [biasCoordWeight, boolSign, Bool.false_eq_true, ↓reduceIte]
  by_cases h : 0 ≤ b
  · simp only [h, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte]; ring

/-- Single-coordinate free-indicator expectation under `biasCoordWeight b` equals `1 - |b|`. -/
theorem sum_biasCoordWeight_free (b : ℝ) :
    ∑ o : Option Bool,
        biasCoordWeight b o * (match o with | none => (1 : ℝ) | some _ => 0) = 1 - |b| := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [biasCoordWeight]; ring

/-- Exact Fourier coefficient of a restricted function `restrictFn f ρ` at `J : Finset α`:
`fourierCoeff (restrictFn f ρ) J = ∑_{T ⊇ J} f̂(T) · 1[∀ i ∈ J, ρ i = none] · ∏_{j ∈ T \ J} val(ρ j)`. -/
theorem fourierCoeff_restrictFn {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → ℝ) (ρ : α → Option Bool) (J : Finset α) :
    fourierCoeff (restrictFn f ρ) J =
      ∑ T : Finset α,
        if J ⊆ T then
          fourierCoeff f T *
            (∏ i ∈ J, match ρ i with | none => (1 : ℝ) | some _ => 0) *
            (∏ j ∈ T \ J, match ρ j with | none => (0 : ℝ) | some c => boolSign c)
        else 0 := by
  have hchar : ∀ T : Finset α,
      uniformExpect (fun y : α → Bool => fourierChar T (completeAssign ρ y) * fourierChar J y) =
        if J ⊆ T then
          (∏ i ∈ J, match ρ i with | none => (1 : ℝ) | some _ => 0) *
          (∏ j ∈ T \ J, match ρ j with | none => (0 : ℝ) | some c => boolSign c)
        else 0 := by
    intro T
    unfold uniformExpect fourierChar completeAssign
    have hcard : (Fintype.card (α → Bool) : ℝ) = ∏ _i : α, (2 : ℝ) := by
      simp [Fintype.card_fun]
    rw [hcard, ← Finset.prod_inv_distrib]
    have hprod : ∀ y : α → Bool,
        (∏ i ∈ T, boolSign ((ρ i).getD (y i))) * (∏ i ∈ J, boolSign (y i)) =
          ∏ i : α,
            (if i ∈ T then boolSign ((ρ i).getD (y i)) else 1) *
            (if i ∈ J then boolSign (y i) else 1) := by
      intro y
      rw [Finset.prod_mul_distrib]
      congr 1
      · rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun i b =>
      (if i ∈ T then boolSign ((ρ i).getD b) else 1) * (if i ∈ J then boolSign b else 1))]
    rw [← Finset.prod_mul_distrib]
    have hcoord : ∀ i : α,
        (2 : ℝ)⁻¹ * (∑ b : Bool,
          (if i ∈ T then boolSign ((ρ i).getD b) else 1) * (if i ∈ J then boolSign b else 1)) =
        if i ∈ J then
          if i ∈ T then (match ρ i with | none => (1 : ℝ) | some _ => 0) else 0
        else
          if i ∈ T then (match ρ i with | none => (0 : ℝ) | some c => boolSign c) else 1 := by
      intro i
      rw [Fintype.sum_bool]
      by_cases hiJ : i ∈ J <;> by_cases hiT : i ∈ T <;> cases hρ : ρ i with
      | none => simp [hiJ, hiT, hρ, boolSign]; try ring
      | some c => cases c <;> (simp [hiJ, hiT, hρ, boolSign]; try ring)
    simp_rw [hcoord]
    by_cases hJT : J ⊆ T
    · simp only [hJT, ↓reduceIte]
      have hsplit : (∏ i : α,
          if i ∈ J then
            if i ∈ T then (match ρ i with | none => (1 : ℝ) | some _ => 0) else 0
          else
            if i ∈ T then (match ρ i with | none => (0 : ℝ) | some c => boolSign c) else 1) =
          (∏ i ∈ J, match ρ i with | none => (1 : ℝ) | some _ => 0) *
          (∏ j ∈ T \ J, match ρ j with | none => (0 : ℝ) | some c => boolSign c) := by
        rw [← Finset.prod_mul_prod_compl J]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => by simp [hi, hJT hi]
        · have hsub : T \ J ⊆ Jᶜ := fun j hj => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
          rw [← Finset.prod_subset hsub]
          · refine Finset.prod_congr rfl fun j hj => by
              simp [(Finset.mem_sdiff.mp hj).2, (Finset.mem_sdiff.mp hj).1]
          · intro j hj hjnot
            have hnotJ : j ∉ J := Finset.mem_compl.mp hj
            have hnotT : j ∉ T := fun hT => hjnot (Finset.mem_sdiff.mpr ⟨hT, hnotJ⟩)
            simp [hnotJ, hnotT]
      exact hsplit
    · simp only [hJT, ↓reduceIte]
      obtain ⟨i₀, hi₀J, hi₀T⟩ : ∃ i₀ ∈ J, i₀ ∉ T := Finset.not_subset.mp hJT
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀J, hi₀T]
  change uniformExpect (fun y => restrictFn f ρ y * fourierChar J y) = _
  unfold restrictFn
  have hexp : ∀ y : α → Bool,
      f (completeAssign ρ y) * fourierChar J y =
        ∑ T : Finset α, fourierCoeff f T * (fourierChar T (completeAssign ρ y) * fourierChar J y) := by
    intro y
    conv_lhs => rw [← fourier_inversion f (completeAssign ρ y)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by ring
  unfold uniformExpect
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum]
  have hT := hchar T
  unfold uniformExpect at hT
  have hrew : (Fintype.card (α → Bool) : ℝ)⁻¹ *
      (fourierCoeff f T * ∑ y : α → Bool, fourierChar T (completeAssign ρ y) * fourierChar J y) =
      fourierCoeff f T *
        ((Fintype.card (α → Bool) : ℝ)⁻¹ *
          ∑ y : α → Bool, fourierChar T (completeAssign ρ y) * fourierChar J y) := by ring
  rw [hrew, hT]
  split_ifs <;> ring

/-- **Partial Derivative of the Multilinear Extension (`partialDeriv`):**
`∂_J f(β) = ∑_{T ⊇ J} f̂(T) · ∏_{j ∈ T \ J} β_j`. -/
noncomputable def partialDeriv {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → ℝ) (β : α → ℝ) (J : Finset α) : ℝ :=
  ∑ T : Finset α, if J ⊆ T then fourierCoeff f T * ∏ j ∈ T \ J, β j else 0

/-- **Division-Free Biased-Restriction Derivative Identity (`biasRestrict_expect_fourierCoeff`):**
For EVERY `f : (α → Bool) → ℝ`, EVERY `β : α → ℝ`, and EVERY `J : Finset α`,
`∑_ρ biasRestrictPMF β ρ · fourierCoeff (restrictFn f ρ) J = (∏ i ∈ J, (1 - |β i|)) · ∂_J f(β)`.
Avoids dividing by `1 - |β i|`, so it holds unconditionally even when `|β i| = 1`. -/
theorem biasRestrict_expect_fourierCoeff {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → ℝ) (β : α → ℝ) (J : Finset α) :
    (∑ ρ : α → Option Bool, biasRestrictPMF β ρ * fourierCoeff (restrictFn f ρ) J) =
      (∏ i ∈ J, (1 - |β i|)) * partialDeriv f β J := by
  simp_rw [fourierCoeff_restrictFn, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold partialDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hJT : J ⊆ T
  · simp only [hJT, ↓reduceIte]
    have hfactor : ∀ ρ : α → Option Bool,
        biasRestrictPMF β ρ *
          (fourierCoeff f T *
            (∏ i ∈ J, match ρ i with | none => (1 : ℝ) | some _ => 0) *
            (∏ j ∈ T \ J, match ρ j with | none => (0 : ℝ) | some c => boolSign c)) =
        fourierCoeff f T *
          ∏ i : α, biasCoordWeight (β i) (ρ i) *
            (if i ∈ J then (match ρ i with | none => (1 : ℝ) | some _ => 0)
             else if i ∈ T \ J then (match ρ i with | none => (0 : ℝ) | some c => boolSign c)
             else 1) := by
      intro ρ
      have hprod_split :
          (∏ i : α,
            if i ∈ J then (match ρ i with | none => (1 : ℝ) | some _ => 0)
            else if i ∈ T \ J then (match ρ i with | none => (0 : ℝ) | some c => boolSign c)
            else 1) =
          (∏ i ∈ J, match ρ i with | none => (1 : ℝ) | some _ => 0) *
          (∏ j ∈ T \ J, match ρ j with | none => (0 : ℝ) | some c => boolSign c) := by
        rw [← Finset.prod_mul_prod_compl J]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => by simp [hi]
        · have hsub : T \ J ⊆ Jᶜ := fun j hj => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
          rw [← Finset.prod_subset hsub]
          · refine Finset.prod_congr rfl fun j hj => by
              simp [(Finset.mem_sdiff.mp hj).2, hj]
          · intro j hj hjnot
            have hnotJ : j ∉ J := Finset.mem_compl.mp hj
            simp [hnotJ, hjnot]
      unfold biasRestrictPMF
      rw [Finset.prod_mul_distrib, hprod_split]; ring
    simp_rw [hfactor, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun i o => biasCoordWeight (β i) o *
      (if i ∈ J then (match o with | none => (1 : ℝ) | some _ => 0)
       else if i ∈ T \ J then (match o with | none => (0 : ℝ) | some c => boolSign c)
       else 1))]
    have hinner : ∀ i : α,
        (∑ o : Option Bool, biasCoordWeight (β i) o *
          (if i ∈ J then (match o with | none => (1 : ℝ) | some _ => 0)
           else if i ∈ T \ J then (match o with | none => (0 : ℝ) | some c => boolSign c)
           else 1)) =
        if i ∈ J then (1 - |β i|) else if i ∈ T \ J then β i else 1 := by
      intro i
      by_cases hiJ : i ∈ J
      · simp only [hiJ, ↓reduceIte]; exact sum_biasCoordWeight_free (β i)
      · by_cases hiT : i ∈ T \ J
        · simp only [hiJ, hiT, ↓reduceIte]; exact sum_biasCoordWeight_sign (β i)
        · simp only [hiJ, hiT, ↓reduceIte, mul_one]; exact sum_biasCoordWeight (β i)
    simp_rw [hinner]
    have hprod_eval :
        (∏ i : α, if i ∈ J then (1 - |β i|) else if i ∈ T \ J then β i else 1) =
        (∏ i ∈ J, (1 - |β i|)) * (∏ j ∈ T \ J, β j) := by
      rw [← Finset.prod_mul_prod_compl J]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [hi]
      · have hsub : T \ J ⊆ Jᶜ := fun j hj => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
        rw [← Finset.prod_subset hsub]
        · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_sdiff.mp hj).2, hj]
        · intro j hj hjnot; simp [Finset.mem_compl.mp hj, hjnot]
    rw [hprod_eval]; ring
  · simp [hJT]

/-- Disjoint block composition `h(x_1, ..., x_m) = f(g_1(x_1), ..., g_m(x_m))` on `Fin m × Fin ℓ`. -/
def disjointComp {m ℓ : Nat} (f : (Fin m → Bool) → ℝ)
    (g : Fin m → (Fin ℓ → Bool) → Bool) (x : Fin m × Fin ℓ → Bool) : ℝ :=
  f (fun i => g i (fun j => x (i, j)))

/-- Block support `S|_f = {i ∈ Fin m | ∃ j, (i, j) ∈ S}` of a subset `S ⊆ Fin m × Fin ℓ`. -/
def blockSupport {m ℓ : Nat} (S : Finset (Fin m × Fin ℓ)) : Finset (Fin m) :=
  S.image Prod.fst

/-- Block slice `S|_i = {j ∈ Fin ℓ | (i, j) ∈ S}` of a subset `S ⊆ Fin m × Fin ℓ`. -/
def blockSlice {m ℓ : Nat} (S : Finset (Fin m × Fin ℓ)) (i : Fin m) : Finset (Fin ℓ) :=
  (S.filter fun p => p.1 = i).image Prod.snd

private theorem mem_blockSlice_iff {m ℓ : Nat} (S : Finset (Fin m × Fin ℓ)) (i : Fin m) (j : Fin ℓ) :
    j ∈ blockSlice S i ↔ (i, j) ∈ S := by
  unfold blockSlice; simp

private theorem blockSlice_eq_empty_iff {m ℓ : Nat} (S : Finset (Fin m × Fin ℓ)) (i : Fin m) :
    blockSlice S i = ∅ ↔ i ∉ blockSupport S := by
  rw [Finset.eq_empty_iff_forall_notMem]
  unfold blockSupport
  simp [mem_blockSlice_iff]

private theorem card_eq_sum_blockSlice {m ℓ : Nat} (S : Finset (Fin m × Fin ℓ)) :
    S.card = ∑ i ∈ blockSupport S, (blockSlice S i).card := by
  have h1 : S = (blockSupport S).biUnion fun i => (blockSlice S i).map
      ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      mem_blockSlice_iff, blockSupport, Finset.mem_image]
    constructor
    · intro h; exact ⟨i, ⟨(i, j), h, rfl⟩, j, h, rfl⟩
    · rintro ⟨i', _, j', hj', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hj'
  conv_lhs => rw [h1]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => Finset.card_map _
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- **Lemma 34 (`bijlsv21_lemma34_disjoint_fourierCoeff`, `BIJLSV '21`):**
For every `S ⊆ Fin m × Fin ℓ`,
`ĥ(S) = (∏ i ∈ S|_f, ĝ_i(S|_i)) · ∂_{S|_f} f(β)` where `β_i = 𝔼[boolSign ∘ g_i]`. -/
theorem bijlsv21_lemma34_disjoint_fourierCoeff {m ℓ : Nat} (f : (Fin m → Bool) → ℝ)
    (g : Fin m → (Fin ℓ → Bool) → Bool) (S : Finset (Fin m × Fin ℓ)) :
    fourierCoeff (disjointComp f g) S =
      (∏ i ∈ blockSupport S, fourierCoeff (fun y => boolSign (g i y)) (blockSlice S i)) *
        partialDeriv f (fun i => uniformExpect fun y => boolSign (g i y)) (blockSupport S) := by
  let β : Fin m → ℝ := fun i => uniformExpect fun y => boolSign (g i y)
  have hchar_split : ∀ x : Fin m × Fin ℓ → Bool,
      fourierChar S x = ∏ i : Fin m, fourierChar (blockSlice S i) (fun j => x (i, j)) := by
    intro x; unfold fourierChar
    have hS : S = Finset.univ.biUnion fun i : Fin m => (blockSlice S i).map
        ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, mem_blockSlice_iff]
      constructor
      · intro h; exact ⟨i, j, h, rfl⟩
      · rintro ⟨_, _, h, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h
    conv_lhs => rw [hS]
    rw [Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_map]; rfl
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hterm : ∀ T : Finset (Fin m),
      uniformExpect (fun x : Fin m × Fin ℓ → Bool =>
          (∏ i ∈ T, boolSign (g i (fun j => x (i, j)))) * fourierChar S x) =
        if blockSupport S ⊆ T then
          (∏ i ∈ blockSupport S, fourierCoeff (fun y => boolSign (g i y)) (blockSlice S i)) *
          (∏ j ∈ T \ blockSupport S, β j)
        else 0 := by
    intro T
    have hcur : uniformExpect (fun x : Fin m × Fin ℓ → Bool =>
          (∏ i ∈ T, boolSign (g i (fun j => x (i, j)))) * fourierChar S x) =
        (∏ i : Fin m, uniformExpect (fun y : Fin ℓ → Bool =>
          (if i ∈ T then boolSign (g i y) else 1) * fourierChar (blockSlice S i) y)) := by
      unfold uniformExpect
      have hcard : (Fintype.card (Fin m × Fin ℓ → Bool) : ℝ) =
          ∏ _i : Fin m, (Fintype.card (Fin ℓ → Bool) : ℝ) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool]
        norm_cast; rw [Nat.mul_comm, pow_mul]
      rw [hcard, ← Finset.prod_inv_distrib, Finset.prod_mul_distrib]
      congr 1
      dsimp only
      rw [Fintype.prod_sum]
      refine Fintype.sum_equiv (Equiv.curry (Fin m) (Fin ℓ) Bool) _ _ fun x => ?_
      have hmulT : (∏ i ∈ T, boolSign (g i (fun j => x (i, j)))) =
          ∏ i : Fin m, if i ∈ T then boolSign (g i (fun j => x (i, j))) else 1 := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hchar_split x, hmulT, ← Finset.prod_mul_distrib]
      rfl
    rw [hcur]
    have hcoord : ∀ i : Fin m,
        uniformExpect (fun y : Fin ℓ → Bool =>
          (if i ∈ T then boolSign (g i y) else 1) * fourierChar (blockSlice S i) y) =
        if i ∈ blockSupport S then
          if i ∈ T then fourierCoeff (fun y => boolSign (g i y)) (blockSlice S i) else 0
        else
          if i ∈ T then β i else 1 := by
      intro i
      by_cases hiS : i ∈ blockSupport S
      · simp only [hiS, ↓reduceIte]
        by_cases hiT : i ∈ T
        · simp only [hiT, ↓reduceIte]; rfl
        · simp only [hiT, ↓reduceIte, one_mul]
          have hne : blockSlice S i ≠ ∅ := mt (blockSlice_eq_empty_iff S i).mp (not_not.mpr hiS)
          simp [uniformExpect_fourierChar, hne]
      · simp only [hiS, ↓reduceIte]
        have hemp : blockSlice S i = ∅ := (blockSlice_eq_empty_iff S i).mpr hiS
        rw [hemp]
        have hch : ∀ y : Fin ℓ → Bool, fourierChar (∅ : Finset (Fin ℓ)) y = 1 := fun _ => by
          unfold fourierChar; simp
        simp_rw [hch, mul_one]
        by_cases hiT : i ∈ T
        · simp only [hiT, ↓reduceIte]; rfl
        · simp only [hiT, ↓reduceIte]; exact uniformExpect_const 1
    simp_rw [hcoord]
    by_cases hST : blockSupport S ⊆ T
    · simp only [hST, ↓reduceIte]
      rw [← Finset.prod_mul_prod_compl (blockSupport S)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [hi, hST hi]
      · have hsub : T \ blockSupport S ⊆ (blockSupport S)ᶜ :=
          fun j hj => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
        rw [← Finset.prod_subset hsub]
        · refine Finset.prod_congr rfl fun j hj => by
            simp [(Finset.mem_sdiff.mp hj).2, (Finset.mem_sdiff.mp hj).1]
        · intro j hj hjnot
          have hnotS : j ∉ blockSupport S := Finset.mem_compl.mp hj
          have hnotT : j ∉ T := fun hT => hjnot (Finset.mem_sdiff.mpr ⟨hT, hnotS⟩)
          simp [hnotS, hnotT]
    · simp only [hST, ↓reduceIte]
      obtain ⟨i₀, hi₀S, hi₀T⟩ := Finset.not_subset.mp hST
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀S, hi₀T])
  change uniformExpect (fun x => disjointComp f g x * fourierChar S x) = _
  have hexp : ∀ x : Fin m × Fin ℓ → Bool,
      disjointComp f g x * fourierChar S x =
        ∑ T : Finset (Fin m), fourierCoeff f T *
          ((∏ i ∈ T, boolSign (g i (fun j => x (i, j)))) * fourierChar S x) := by
    intro x
    unfold disjointComp
    conv_lhs => rw [← fourier_inversion f (fun i => g i (fun j => x (i, j)))]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by unfold fourierChar; ring
  unfold uniformExpect
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  unfold partialDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum]
  have hT := hterm T
  unfold uniformExpect at hT
  have hrew : (Fintype.card (Fin m × Fin ℓ → Bool) : ℝ)⁻¹ *
      (fourierCoeff f T * ∑ x : Fin m × Fin ℓ → Bool,
        (∏ i ∈ T, boolSign (g i (fun j => x (i, j)))) * fourierChar S x) =
      fourierCoeff f T *
        ((Fintype.card (Fin m × Fin ℓ → Bool) : ℝ)⁻¹ * ∑ x : Fin m × Fin ℓ → Bool,
          (∏ i ∈ T, boolSign (g i (fun j => x (i, j)))) * fourierChar S x) := by ring
  rw [hrew, hT]
  dsimp only [β]
  unfold uniformExpect
  split_ifs <;> ring

private theorem card_pos_compositions_fin {k K : Nat} (hk : 1 ≤ k) (hK : k ≤ K) :
    (Finset.univ.filter fun w : Fin k → Fin (K + 1) =>
      (∀ i, 1 ≤ (w i).1) ∧ ∑ i : Fin k, (w i).1 = K).card = (K - 1).choose (k - 1) := by
  induction k generalizing K with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have huniq : (Finset.univ.filter fun w : Fin 1 → Fin (K + 1) =>
          (∀ i, 1 ≤ (w i).1) ∧ ∑ i : Fin 1, (w i).1 = K) = {fun _ => ⟨K, by omega⟩} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.sum_univ_one]
        constructor
        · rintro ⟨_, hsum⟩; funext i; fin_cases i; exact Fin.ext hsum
        · rintro rfl; exact ⟨fun _ => by omega, rfl⟩
      rw [huniq, Finset.card_singleton]; simp
    | succ k' =>
      -- Partition by `r = (w 0).1 ∈ {1, ..., K - (k' + 1)}`.
      let S_all := Finset.univ.filter fun w : Fin (k' + 2) → Fin (K + 1) =>
        (∀ i, 1 ≤ (w i).1) ∧ ∑ i : Fin (k' + 2), (w i).1 = K
      let S_r (r : Nat) := S_all.filter fun w => (w 0).1 = r
      have hpart : S_all = (Finset.Icc 1 (K - (k' + 1))).biUnion S_r := by
        ext w; simp only [Finset.mem_biUnion, Finset.mem_Icc, S_r, Finset.mem_filter]
        constructor
        · intro hw
          have hge1 := (Finset.mem_filter.mp hw).2.1
          have hsum := (Finset.mem_filter.mp hw).2.2
          rw [Fin.sum_univ_succ] at hsum
          have htail : k' + 1 ≤ ∑ i : Fin (k' + 1), (w i.succ).1 := by
            calc k' + 1 = ∑ _i : Fin (k' + 1), 1 := by simp
              _ ≤ ∑ i : Fin (k' + 1), (w i.succ).1 := Finset.sum_le_sum fun i _ => hge1 i.succ
          exact ⟨(w 0).1, ⟨hge1 0, by omega⟩, hw, rfl⟩
        · rintro ⟨_, _, hw, _⟩; exact hw
      have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (K - (k' + 1)) : Set Nat) S_r := by
        intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hSr_card : ∀ r ∈ Finset.Icc 1 (K - (k' + 1)),
          (S_r r).card = (K - r - 1).choose k' := by
        intro r hr
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hrhi⟩
        have hbij : (S_r r).card =
            (Finset.univ.filter fun u : Fin (k' + 1) → Fin (K - r + 1) =>
              (∀ i, 1 ≤ (u i).1) ∧ ∑ i : Fin (k' + 1), (u i).1 = K - r).card := by
          refine Finset.card_bij
            (fun w hw => fun i : Fin (k' + 1) =>
              ⟨(w i.succ).1, by
                have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2
                have hr0 := (Finset.mem_filter.mp hw).2
                rw [Fin.sum_univ_succ, hr0] at hsum
                have hle := Finset.single_le_sum (f := fun j : Fin (k' + 1) => (w j.succ).1)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                omega⟩) ?_ ?_ ?_
          · intro w hw
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
            have hr0 := (Finset.mem_filter.mp hw).2
            rw [Fin.sum_univ_succ, hr0] at h1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun i => h1.1 i.succ, by omega⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            have hr1' := (Finset.mem_filter.mp hw₁).2
            have hr2' := (Finset.mem_filter.mp hw₂).2
            funext i
            refine Fin.cases (Fin.ext (hr1'.trans hr2'.symm)) (fun j => ?_) i
            have hj := congrArg Fin.val (congrFun heq j)
            exact Fin.ext hj
          · intro u hu
            rcases (Finset.mem_filter.mp hu).2 with ⟨hu1, husum⟩
            let w : Fin (k' + 2) → Fin (K + 1) :=
              Fin.cons ⟨r, by omega⟩ (fun i => ⟨(u i).1, by have := (u i).isLt; omega⟩)
            refine ⟨w, ?_, ?_⟩
            · simp only [S_r, S_all, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨⟨fun i => Fin.cases hr1 (fun j => hu1 j) i, ?_⟩, rfl⟩
              rw [Fin.sum_univ_succ]; simp only [w, Fin.cons_zero, Fin.cons_succ]; omega
            · funext j; exact Fin.ext rfl
        rw [hbij, ih (by omega) (by omega)]; simp
      change S_all.card = (K - 1).choose (k' + 1)
      rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun r hr => hSr_card r hr]
      -- Hockey-stick sum: `∑_{r=1}^{K-(k'+1)} (K - r - 1).choose k' = (K - 1).choose (k' + 1)`.
      have hhockey : ∀ N : Nat, ∑ j ∈ Finset.range N, j.choose k' = N.choose (k' + 1) := by
        intro N; induction N with
        | zero => simp
        | succ N ihN => rw [Finset.sum_range_succ, ihN, Nat.choose_succ_succ, Nat.add_comm]
      have hbij_sum : ∑ r ∈ Finset.Icc 1 (K - (k' + 1)), (K - r - 1).choose k' =
          ∑ j ∈ Finset.range (K - 1), j.choose k' := by
        have hsub : ∑ r ∈ Finset.Icc 1 (K - (k' + 1)), (K - r - 1).choose k' =
            ∑ j ∈ Finset.Ico k' (K - 1), j.choose k' := by
          refine Finset.sum_bij (fun r _ => K - r - 1) ?_ ?_ ?_ ?_
          · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro r₁ hr₁ r₂ hr₂ heq
            rcases Finset.mem_Icc.mp hr₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hr₂ with ⟨_, _⟩; omega
          · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
            exact ⟨K - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        have hsplit : Finset.range (K - 1) = Finset.range k' ∪ Finset.Ico k' (K - 1) := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj2 : Disjoint (Finset.range k') (Finset.Ico k' (K - 1)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
        have hzero : ∑ j ∈ Finset.range k', j.choose k' = 0 :=
          Finset.sum_eq_zero fun j hj => Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)
        rw [hsub, hsplit, Finset.sum_union hdisj2, hzero, Nat.zero_add]
      rw [hbij_sum, hhockey]

/-- **Theorem 25 (`bijlsv21_theorem31_disjoint_composition`, `BIJLSV '21` Thm. 31 / `LPV '22` Thm. 25):**
If outer function `f` is closed under restrictions with `L_{1, k}(f|_ρ) ≤ 𝔼[f|_ρ] · a_out · b_out^k`
and each inner Boolean function `g_i` satisfies
`L_{1, w}(boolSign ∘ g_i) ≤ (1 - |𝔼[boolSign ∘ g_i]|) · a_in · b_in^w`, then for every `K ≥ 1`,
`L_{1, K}(f ∘ g) ≤ 𝔼[f ∘ g] · a_out · b_in^K · (a_in · b_out) · (1 + a_in · b_out)^{K - 1}`. -/
theorem bijlsv21_theorem31_disjoint_composition {m ℓ K : Nat} (hK : 1 ≤ K)
    (f : (Fin m → Bool) → ℝ) (g : Fin m → (Fin ℓ → Bool) → Bool)
    {aOut bOut aIn bIn : ℝ} (_haOut : 0 ≤ aOut) (_hbOut : 0 ≤ bOut) (haIn : 0 ≤ aIn) (hbIn : 0 ≤ bIn)
    (_hf_nonneg : ∀ ρ : Fin m → Option Bool, 0 ≤ uniformExpect (restrictFn f ρ))
    (hf_l1 : ∀ (ρ : Fin m → Option Bool) (k : Nat), 1 ≤ k → k ≤ K →
      fourierL1Level (restrictFn f ρ) k ≤ uniformExpect (restrictFn f ρ) * aOut * bOut ^ k)
    (hg_l1 : ∀ (i : Fin m) (w : Nat), 1 ≤ w → w ≤ K →
      fourierL1Level (fun y => boolSign (g i y)) w ≤
        (1 - |uniformExpect fun y => boolSign (g i y)|) * aIn * bIn ^ w) :
    fourierL1Level (disjointComp f g) K ≤
      uniformExpect (disjointComp f g) * aOut * bIn ^ K * (aIn * bOut) * (1 + aIn * bOut) ^ (K - 1) := by
  let γ (i : Fin m) (y : Fin ℓ → Bool) : ℝ := boolSign (g i y)
  let β (i : Fin m) : ℝ := uniformExpect (γ i)
  have hβ_le : ∀ i : Fin m, |β i| ≤ 1 := fun i => by
    unfold β γ uniformExpect
    have h1 : |∑ y : Fin ℓ → Bool, boolSign (g i y)| ≤ ∑ _y : Fin ℓ → Bool, (1 : ℝ) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => by
        cases g i y <;> norm_num [boolSign])
    rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
    have hpos : (0 : ℝ) < (Fintype.card (Fin ℓ → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    rw [inv_mul_le_iff₀ hpos, mul_one]; exact h1
  let γTilde (i : Fin m) (T : Finset (Fin ℓ)) : ℝ :=
    if |β i| = 1 then 0 else fourierCoeff (γ i) T / (1 - |β i|)
  have hγ_factor : ∀ (i : Fin m) (T : Finset (Fin ℓ)), 1 ≤ T.card → T.card ≤ K →
      fourierCoeff (γ i) T = (1 - |β i|) * γTilde i T := by
    intro i T hT1 hTK
    dsimp only [γTilde]
    by_cases h1 : |β i| = 1
    · simp only [h1, ↓reduceIte, sub_self, mul_zero]
      have hl1 := hg_l1 i T.card hT1 hTK
      simp only [show |uniformExpect fun y => boolSign (g i y)| = 1 from h1, sub_self, zero_mul] at hl1
      have hsingle : |fourierCoeff (γ i) T| ≤ fourierL1Level (γ i) T.card := by
        unfold fourierL1Level
        exact Finset.single_le_sum (f := fun U : Finset (Fin ℓ) => |fourierCoeff (γ i) U|)
          (fun _ _ => abs_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ T, rfl⟩)
      exact abs_eq_zero.mp (le_antisymm (le_trans hsingle hl1) (abs_nonneg _))
    · simp only [h1, ↓reduceIte]
      have hne : 1 - |β i| ≠ 0 := fun h0 => h1 (by linarith)
      exact (mul_div_cancel₀ _ hne).symm
  have hγTilde_sum : ∀ (i : Fin m) (w : Nat), 1 ≤ w → w ≤ K →
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin ℓ) => T.card = w), |γTilde i T| ≤ aIn * bIn ^ w := by
    intro i w hw1 hwK
    by_cases h1 : |β i| = 1
    · have hz : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin ℓ) => T.card = w), |γTilde i T| = 0 :=
        fun T _ => by simp [γTilde, h1]
      rw [Finset.sum_eq_zero hz]; positivity
    · have hpos : 0 < 1 - |β i| := lt_of_le_of_ne (by linarith [hβ_le i]) (Ne.symm (by
        intro he; apply h1; linarith))
      have hrew : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin ℓ) => T.card = w),
          |γTilde i T| = |fourierCoeff (γ i) T| / (1 - |β i|) := fun T _ => by
        simp only [γTilde, h1, ↓reduceIte, abs_div, abs_of_pos hpos]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_div, div_le_iff₀ hpos]
      have hl1 := hg_l1 i w hw1 hwK
      unfold fourierL1Level at hl1
      linarith
  have hmean_eq : uniformExpect (disjointComp f g) =
      ∑ ρ : Fin m → Option Bool, biasRestrictPMF β ρ * uniformExpect (restrictFn f ρ) := by
    have h1 := bijlsv21_lemma34_disjoint_fourierCoeff f g ∅
    have hsupp0 : blockSupport (∅ : Finset (Fin m × Fin ℓ)) = ∅ := rfl
    have hcoeff0 : ∀ {α : Type} [Fintype α] [DecidableEq α] (F : (α → Bool) → ℝ),
        fourierCoeff F ∅ = uniformExpect F := fun F => by
      unfold fourierCoeff fourierChar; simp
    rw [hcoeff0, hsupp0, Finset.prod_empty, one_mul] at h1
    have h2 := biasRestrict_expect_fourierCoeff f β ∅
    simp only [Finset.prod_empty, one_mul, hcoeff0] at h2
    exact h1.trans h2.symm
  -- Rewrite every level-`K` coefficient `|ĥ(S)|` using `γTilde` and `biasRestrict_expect_fourierCoeff`.
  have hcoeff_eq : ∀ S : Finset (Fin m × Fin ℓ), S.card = K →
      |fourierCoeff (disjointComp f g) S| ≤
        (∏ i ∈ blockSupport S, |γTilde i (blockSlice S i)|) *
          ∑ ρ : Fin m → Option Bool, biasRestrictPMF β ρ * |fourierCoeff (restrictFn f ρ) (blockSupport S)| := by
    intro S hSK
    rw [bijlsv21_lemma34_disjoint_fourierCoeff]
    have hprod_eq : (∏ i ∈ blockSupport S, fourierCoeff (γ i) (blockSlice S i)) =
        (∏ i ∈ blockSupport S, (1 - |β i|)) * (∏ i ∈ blockSupport S, γTilde i (blockSlice S i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : blockSlice S i ≠ ∅ := mt (blockSlice_eq_empty_iff S i).mp (not_not.mpr hi)
      have hge1 : 1 ≤ (blockSlice S i).card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hleK : (blockSlice S i).card ≤ K := by
        rw [← hSK, card_eq_sum_blockSlice]
        exact Finset.single_le_sum (f := fun j => (blockSlice S j).card) (fun _ _ => Nat.zero_le _) hi
      exact hγ_factor i (blockSlice S i) hge1 hleK
    have hmul : (∏ i ∈ blockSupport S, fourierCoeff (γ i) (blockSlice S i)) *
          partialDeriv f β (blockSupport S) =
        (∏ i ∈ blockSupport S, γTilde i (blockSlice S i)) *
          ∑ ρ : Fin m → Option Bool, biasRestrictPMF β ρ * fourierCoeff (restrictFn f ρ) (blockSupport S) := by
      rw [hprod_eq]
      have hreord :
          (∏ i ∈ blockSupport S, (1 - |β i|)) * (∏ i ∈ blockSupport S, γTilde i (blockSlice S i)) *
            partialDeriv f β (blockSupport S) =
          (∏ i ∈ blockSupport S, γTilde i (blockSlice S i)) *
            ((∏ i ∈ blockSupport S, (1 - |β i|)) * partialDeriv f β (blockSupport S)) := by ring
      rw [hreord, ← biasRestrict_expect_fourierCoeff]
    rw [hmul, abs_mul, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
    rw [abs_mul, abs_of_nonneg (biasRestrictPMF_nonneg hβ_le ρ)]
  -- Group `S` with `|S| = K` by `J = blockSupport S` (with `1 ≤ |J| ≤ K`).
  have hgroup : fourierL1Level (disjointComp f g) K ≤
      ∑ k ∈ Finset.Icc 1 K,
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin m) => J.card = k),
          (∑ ρ : Fin m → Option Bool, biasRestrictPMF β ρ * |fourierCoeff (restrictFn f ρ) J|) *
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m × Fin ℓ) => S.card = K ∧ blockSupport S = J),
              ∏ i ∈ J, |γTilde i (blockSlice S i)| := by
    unfold fourierL1Level
    have hpart : (Finset.univ.filter fun S : Finset (Fin m × Fin ℓ) => S.card = K) =
        (Finset.Icc 1 K).biUnion fun k =>
          (Finset.univ.filter fun J : Finset (Fin m) => J.card = k).biUnion fun J =>
            Finset.univ.filter fun S : Finset (Fin m × Fin ℓ) => S.card = K ∧ blockSupport S = J := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · intro hSK
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hJ1 : 1 ≤ (blockSupport S).card := Finset.card_pos.mpr (hne.image Prod.fst)
        have hJK : (blockSupport S).card ≤ K := by
          rw [← hSK]; exact Finset.card_image_le
        exact ⟨(blockSupport S).card, ⟨hJ1, hJK⟩, blockSupport S, rfl, hSK, rfl⟩
      · rintro ⟨_, _, _, _, hSK, _⟩; exact hSK
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_le_sum fun J _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S hS => ?_
        rcases (Finset.mem_filter.mp hS).2 with ⟨hSK, rfl⟩
        rw [mul_comm]; exact hcoeff_eq S hSK
      · intro J₁ _ J₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro S h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    · intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro S h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨J₁, rfl, _, rfl⟩; rcases h2 with ⟨J₂, rfl, _, heq⟩
      exact hne (congrArg Finset.card heq)
  -- Bound the inner `S`-sum for each fixed `J` of size `k ∈ [1, K]` by `(K-1).choose (k-1) * aIn^k * bIn^K`.
  have hinner_J : ∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkK : k ≤ K) (J : Finset (Fin m)) (hJk : J.card = k),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m × Fin ℓ) => S.card = K ∧ blockSupport S = J),
          ∏ i ∈ J, |γTilde i (blockSlice S i)|) ≤
        ((K - 1).choose (k - 1) : ℝ) * aIn ^ k * bIn ^ K := by
    intro k hk1 hkK J hJk
    let eJ : Fin k ≃ J := (Fintype.equivFinOfCardEq (by simp [hJk])).symm
    let Wset := Finset.univ.filter fun w : Fin k → Fin (K + 1) =>
      (∀ t, 1 ≤ (w t).1) ∧ ∑ t : Fin k, (w t).1 = K
    have hpartS : (Finset.univ.filter fun S : Finset (Fin m × Fin ℓ) => S.card = K ∧ blockSupport S = J) =
        Wset.biUnion fun w => Finset.univ.filter fun S : Finset (Fin m × Fin ℓ) =>
          blockSupport S = J ∧ ∀ t : Fin k, (blockSlice S (eJ t).1).card = (w t).1 := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Wset]
      constructor
      · rintro ⟨hSK, hSJ⟩
        let w : Fin k → Fin (K + 1) := fun t => ⟨(blockSlice S (eJ t).1).card, by
          have hle : (blockSlice S (eJ t).1).card ≤ S.card := by
            rw [card_eq_sum_blockSlice]
            exact Finset.single_le_sum (f := fun i => (blockSlice S i).card)
              (fun _ _ => Nat.zero_le _) (by rw [hSJ]; exact (eJ t).2)
          omega⟩
        refine ⟨w, ⟨fun t => ?_, ?_⟩, hSJ, fun _ => rfl⟩
        · have hi : (eJ t).1 ∈ blockSupport S := by rw [hSJ]; exact (eJ t).2
          exact Finset.one_le_card.mpr
            (Finset.nonempty_iff_ne_empty.mpr (mt (blockSlice_eq_empty_iff S _).mp (not_not.mpr hi)))
        · dsimp only [w]
          calc ∑ t : Fin k, (blockSlice S (eJ t).1).card
              = ∑ x : J, (blockSlice S x.1).card := Fintype.sum_equiv eJ _ _ fun _ => rfl
            _ = ∑ i ∈ J, (blockSlice S i).card := Finset.sum_coe_sort J (fun i => (blockSlice S i).card)
            _ = S.card := by rw [← hSJ, card_eq_sum_blockSlice]
            _ = K := hSK
      · rintro ⟨w, ⟨_, hsum⟩, hSJ, hcards⟩
        refine ⟨?_, hSJ⟩
        rw [card_eq_sum_blockSlice, hSJ]
        calc ∑ i ∈ J, (blockSlice S i).card
            = ∑ x : J, (blockSlice S x.1).card := (Finset.sum_coe_sort J (fun i => (blockSlice S i).card)).symm
          _ = ∑ t : Fin k, (blockSlice S (eJ t).1).card := (Fintype.sum_equiv eJ _ _ fun _ => rfl).symm
          _ = ∑ t : Fin k, (w t).1 := Finset.sum_congr rfl fun t _ => hcards t
          _ = K := hsum
    have hdisjW : Set.PairwiseDisjoint (Wset : Set (Fin k → Fin (K + 1))) (fun w =>
        Finset.univ.filter fun S : Finset (Fin m × Fin ℓ) =>
          blockSupport S = J ∧ ∀ t : Fin k, (blockSlice S (eJ t).1).card = (w t).1) := by
      intro w₁ _ w₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro S h1 h2
      apply hne; funext t
      exact Fin.ext (((Finset.mem_filter.mp h1).2.2 t).symm.trans ((Finset.mem_filter.mp h2).2.2 t))
    rw [hpartS, Finset.sum_biUnion hdisjW]
    have hper_w : ∀ w ∈ Wset,
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m × Fin ℓ) =>
            blockSupport S = J ∧ ∀ t : Fin k, (blockSlice S (eJ t).1).card = (w t).1),
            ∏ i ∈ J, |γTilde i (blockSlice S i)|) ≤ aIn ^ k * bIn ^ K := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hw1, hwsum⟩
      -- Biject `S` with tuples `T : Fin k → Finset (Fin ℓ)` where `(T t).card = (w t).1`.
      let Tuples := Fintype.piFinset fun t : Fin k =>
        Finset.univ.filter fun U : Finset (Fin ℓ) => U.card = (w t).1
      have hsum_eq : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m × Fin ℓ) =>
            blockSupport S = J ∧ ∀ t : Fin k, (blockSlice S (eJ t).1).card = (w t).1),
            ∏ i ∈ J, |γTilde i (blockSlice S i)|) =
          ∑ T ∈ Tuples, ∏ t : Fin k, |γTilde (eJ t).1 (T t)| := by
        refine Finset.sum_bij (fun S _ => fun t : Fin k => blockSlice S (eJ t).1) ?_ ?_ ?_ ?_
        · intro S hS; rw [Fintype.mem_piFinset]; intro t
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2 t⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1 := (Finset.mem_filter.mp hS₁).2.1
          have h2 := (Finset.mem_filter.mp hS₂).2.1
          ext ⟨i, j⟩
          by_cases hi : i ∈ J
          · let t := eJ.symm ⟨i, hi⟩
            have hit : (eJ t).1 = i := congrArg Subtype.val (eJ.apply_symm_apply ⟨i, hi⟩)
            rw [← mem_blockSlice_iff, ← mem_blockSlice_iff, ← hit]
            exact Eq.to_iff (congrArg (j ∈ ·) (congrFun heq t))
          · have hnot1 : (i, j) ∉ S₁ := fun hm => hi (h1 ▸ Finset.mem_image.mpr ⟨(i, j), hm, rfl⟩)
            have hnot2 : (i, j) ∉ S₂ := fun hm => hi (h2 ▸ Finset.mem_image.mpr ⟨(i, j), hm, rfl⟩)
            simp [hnot1, hnot2]
        · intro T hT
          let S : Finset (Fin m × Fin ℓ) := Finset.univ.biUnion fun t : Fin k =>
            (T t).map ⟨fun j => ((eJ t).1, j), fun _ _ h => (Prod.mk.inj h).2⟩
          have hslice : ∀ t : Fin k, blockSlice S (eJ t).1 = T t := by
            intro t; ext j; simp only [mem_blockSlice_iff, S, Finset.mem_biUnion, Finset.mem_univ,
              true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨t', j', hj', heq⟩
              rcases Prod.mk.inj heq with ⟨h1, rfl⟩
              have ht' : t' = t := eJ.injective (Subtype.ext h1)
              subst ht'; exact hj'
            · intro hj; exact ⟨t, j, hj, rfl⟩
          have hsupp : blockSupport S = J := by
            ext i; simp only [blockSupport, Finset.mem_image, S, Finset.mem_biUnion, Finset.mem_univ,
              true_and, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists]
            constructor
            · rintro ⟨a, b, ⟨t, _, _, heq⟩, rfl⟩
              rcases Prod.mk.inj heq with ⟨h1, _⟩
              rw [← h1]; exact (eJ t).2
            · intro hi
              let t := eJ.symm ⟨i, hi⟩
              have hcard_t := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hT t)).2
              obtain ⟨j, hj⟩ := Finset.card_pos.mp (by have := hw1 t; omega : 0 < (T t).card)
              exact ⟨i, j, ⟨t, j, hj, Prod.ext (congrArg Subtype.val (eJ.apply_symm_apply ⟨i, hi⟩)) rfl⟩, rfl⟩
          refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp, fun t => ?_⟩, funext hslice⟩
          rw [hslice t]; exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hT t)).2
        · intro S _
          calc ∏ i ∈ J, |γTilde i (blockSlice S i)|
              = ∏ x : J, |γTilde x.1 (blockSlice S x.1)| :=
                  (Finset.prod_coe_sort J (fun i => |γTilde i (blockSlice S i)|)).symm
            _ = ∏ t : Fin k, |γTilde (eJ t).1 (blockSlice S (eJ t).1)| :=
                (Fintype.prod_equiv eJ _ _ fun _ => rfl).symm
      rw [hsum_eq]
      have hps : (∑ T ∈ Tuples, ∏ t : Fin k, |γTilde (eJ t).1 (T t)|) =
          ∏ t : Fin k, ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin ℓ) => U.card = (w t).1),
            |γTilde (eJ t).1 U| := by
        dsimp only [Tuples]
        convert (Finset.prod_univ_sum (t := fun t : Fin k =>
          Finset.univ.filter fun U : Finset (Fin ℓ) => U.card = (w t).1)
          (f := fun t U => |γTilde (eJ t).1 U|)).symm
      rw [hps]
      calc ∏ t : Fin k, ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin ℓ) => U.card = (w t).1),
              |γTilde (eJ t).1 U|
          ≤ ∏ t : Fin k, (aIn * bIn ^ (w t).1) := by
            gcongr with t _
            have hleK : (w t).1 ≤ K := Nat.le_of_lt_succ (w t).isLt
            exact hγTilde_sum (eJ t).1 (w t).1 (hw1 t) hleK
        _ = (∏ _t : Fin k, aIn) * (∏ t : Fin k, bIn ^ (w t).1) := Finset.prod_mul_distrib
        _ = aIn ^ k * bIn ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum, hwsum]
    calc ∑ w ∈ Wset, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m × Fin ℓ) =>
            blockSupport S = J ∧ ∀ t : Fin k, (blockSlice S (eJ t).1).card = (w t).1),
            ∏ i ∈ J, |γTilde i (blockSlice S i)|
        ≤ ∑ _w ∈ Wset, (aIn ^ k * bIn ^ K) := Finset.sum_le_sum hper_w
      _ = (Wset.card : ℝ) * (aIn ^ k * bIn ^ K) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((K - 1).choose (k - 1) : ℝ) * aIn ^ k * bIn ^ K := by
            rw [card_pos_compositions_fin hk1 hkK]; ring
  -- Combine `hgroup`, `hinner_J`, `hf_l1`, and the binomial theorem `add_pow`!
  have hstep1 : fourierL1Level (disjointComp f g) K ≤
      ∑ k ∈ Finset.Icc 1 K,
        (((K - 1).choose (k - 1) : ℝ) * aIn ^ k * bIn ^ K) *
          (uniformExpect (disjointComp f g) * aOut * bOut ^ k) := by
    refine le_trans hgroup (Finset.sum_le_sum fun k hk => ?_)
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
    have hsum_J : (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin m) => J.card = k),
          (∑ ρ : Fin m → Option Bool, biasRestrictPMF β ρ * |fourierCoeff (restrictFn f ρ) J|) *
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m × Fin ℓ) => S.card = K ∧ blockSupport S = J),
              ∏ i ∈ J, |γTilde i (blockSlice S i)|) ≤
        (((K - 1).choose (k - 1) : ℝ) * aIn ^ k * bIn ^ K) *
          ∑ ρ : Fin m → Option Bool, biasRestrictPMF β ρ * fourierL1Level (restrictFn f ρ) k := by
      have h1 : ∀ J ∈ Finset.univ.filter (fun J : Finset (Fin m) => J.card = k),
          (∑ ρ : Fin m → Option Bool, biasRestrictPMF β ρ * |fourierCoeff (restrictFn f ρ) J|) *
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m × Fin ℓ) => S.card = K ∧ blockSupport S = J),
              ∏ i ∈ J, |γTilde i (blockSlice S i)|) ≤
          (∑ ρ : Fin m → Option Bool, biasRestrictPMF β ρ * |fourierCoeff (restrictFn f ρ) J|) *
            (((K - 1).choose (k - 1) : ℝ) * aIn ^ k * bIn ^ K) := by
        intro J hJ
        refine mul_le_mul_of_nonneg_left (hinner_J k hk1 hkK J (Finset.mem_filter.mp hJ).2) ?_
        exact Finset.sum_nonneg fun ρ _ => mul_nonneg (biasRestrictPMF_nonneg hβ_le ρ) (abs_nonneg _)
      refine le_trans (Finset.sum_le_sum h1) ?_
      rw [← Finset.sum_mul, mul_comm]
      refine le_of_eq (congrArg _ ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.mul_sum]; rfl
    refine le_trans hsum_J (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ ρ : Fin m → Option Bool, biasRestrictPMF β ρ * fourierL1Level (restrictFn f ρ) k
        ≤ ∑ ρ : Fin m → Option Bool,
            biasRestrictPMF β ρ * (uniformExpect (restrictFn f ρ) * aOut * bOut ^ k) :=
          Finset.sum_le_sum fun ρ _ =>
            mul_le_mul_of_nonneg_left (hf_l1 ρ k hk1 hkK) (biasRestrictPMF_nonneg hβ_le ρ)
      _ = (∑ ρ : Fin m → Option Bool, biasRestrictPMF β ρ * uniformExpect (restrictFn f ρ)) *
            aOut * bOut ^ k := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ _ => by ring
      _ = uniformExpect (disjointComp f g) * aOut * bOut ^ k := by rw [hmean_eq]
  have hbinom : (∑ k ∈ Finset.Icc 1 K,
        (((K - 1).choose (k - 1) : ℝ) * aIn ^ k * bIn ^ K) *
          (uniformExpect (disjointComp f g) * aOut * bOut ^ k)) =
      uniformExpect (disjointComp f g) * aOut * bIn ^ K * (aIn * bOut) * (1 + aIn * bOut) ^ (K - 1) := by
    have hshift : (∑ k ∈ Finset.Icc 1 K,
          (((K - 1).choose (k - 1) : ℝ) * aIn ^ k * bIn ^ K) *
            (uniformExpect (disjointComp f g) * aOut * bOut ^ k)) =
        uniformExpect (disjointComp f g) * aOut * bIn ^ K * (aIn * bOut) *
          ∑ j ∈ Finset.range K, (aIn * bOut) ^ j * (1 : ℝ) ^ (K - 1 - j) * ((K - 1).choose j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        rcases Finset.mem_Icc.mp hk₁ with ⟨h1, _⟩; rcases Finset.mem_Icc.mp hk₂ with ⟨h2, _⟩; omega
      · intro j hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, _⟩
        have ha : aIn ^ k = aIn * aIn ^ (k - 1) := by
          rw [← pow_succ', show (k - 1) + 1 = k by omega]
        have hb : bOut ^ k = bOut * bOut ^ (k - 1) := by
          rw [← pow_succ', show (k - 1) + 1 = k by omega]
        rw [ha, hb, one_pow, mul_pow]; ring
    have hadd := add_pow (aIn * bOut) (1 : ℝ) (K - 1)
    rw [show K - 1 + 1 = K by omega] at hadd
    rw [hshift, ← hadd, add_comm (aIn * bOut) 1]
  exact le_trans hstep1 (le_of_eq hbinom)

/-- Every `ℓ`-bit Boolean function `g` satisfies the `BIJLSV '21` level-`w` inner bound
`L_{1, w}(boolSign ∘ g) ≤ (1 - |𝔼[boolSign ∘ g]|) · ℓ ^ w` for every `w ≥ 1`. -/
theorem bool_fn_fourierL1Level_le_bias_pow {ℓ w : Nat} (hw : 1 ≤ w) (g : (Fin ℓ → Bool) → Bool) :
    fourierL1Level (fun y => boolSign (g y)) w ≤
      (1 - |uniformExpect fun y => boolSign (g y)|) * (ℓ : ℝ) ^ w := by
  let p : ℝ := uniformExpect fun y => boolToReal (g y)
  have hmean : (uniformExpect fun y => boolSign (g y)) = 1 - 2 * p := by
    unfold p uniformExpect
    have hpt : ∀ y : Fin ℓ → Bool, boolSign (g y) = 1 - 2 * boolToReal (g y) := fun y => by
      cases g y <;> norm_num [boolSign, boolToReal]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc : (Fintype.card (Fin ℓ → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hc]
  have h1m : 1 - |uniformExpect fun y => boolSign (g y)| = 2 * min p (1 - p) := by
    rw [hmean]
    by_cases hp : p ≤ 1 / 2
    · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring
    · rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  have hcoeff : ∀ T : Finset (Fin ℓ), T.card = w →
      |fourierCoeff (fun y => boolSign (g y)) T| ≤ 2 * min p (1 - p) := by
    intro T hTw
    have hne : T ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
    have h0 : uniformExpect (fourierChar T) = 0 := by simp [uniformExpect_fourierChar, hne]
    have hpt1 : ∀ y : Fin ℓ → Bool,
        boolSign (g y) * fourierChar T y = fourierChar T y - 2 * (boolToReal (g y) * fourierChar T y) := fun y => by
      cases g y <;> (simp only [boolSign, boolToReal, Bool.false_eq_true, ↓reduceIte]; ring)
    have hpt2 : ∀ y : Fin ℓ → Bool,
        boolSign (g y) * fourierChar T y =
          -fourierChar T y + 2 * ((1 - boolToReal (g y)) * fourierChar T y) := fun y => by
      cases g y <;> (simp only [boolSign, boolToReal, Bool.false_eq_true, ↓reduceIte]; ring)
    have hc1 : fourierCoeff (fun y => boolSign (g y)) T =
        -2 * uniformExpect (fun y => boolToReal (g y) * fourierChar T y) := by
      unfold fourierCoeff uniformExpect
      simp_rw [hpt1, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
      unfold uniformExpect at h0; rw [h0]; ring
    have hc2 : fourierCoeff (fun y => boolSign (g y)) T =
        2 * uniformExpect (fun y => (1 - boolToReal (g y)) * fourierChar T y) := by
      unfold fourierCoeff uniformExpect
      simp_rw [hpt2, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_add, mul_neg]
      unfold uniformExpect at h0; rw [h0]; ring
    have hb1 : |fourierCoeff (fun y => boolSign (g y)) T| ≤ 2 * p := by
      rw [hc1, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      unfold p uniformExpect
      rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul, abs_fourierChar, mul_one, abs_of_nonneg (by cases g y <;> norm_num [boolToReal])]
    have hb2 : |fourierCoeff (fun y => boolSign (g y)) T| ≤ 2 * (1 - p) := by
      rw [hc2, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h1mp : 1 - p = uniformExpect fun y => 1 - boolToReal (g y) := by
        unfold p uniformExpect
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have hc : (Fintype.card (Fin ℓ → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        field_simp [hc]
      rw [h1mp]; unfold uniformExpect
      rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul, abs_fourierChar, mul_one, abs_of_nonneg (by cases g y <;> norm_num [boolToReal])]
    rw [mul_min_of_nonneg _ _ (by norm_num)]; exact le_min hb1 hb2
  have hcard : (Finset.univ.filter fun T : Finset (Fin ℓ) => T.card = w).card ≤ ℓ ^ w := by
    have hch : (Finset.univ.filter fun T : Finset (Fin ℓ) => T.card = w).card = ℓ.choose w := by
      rw [show (Finset.univ.filter fun T : Finset (Fin ℓ) => T.card = w) = Finset.powersetCard w Finset.univ by
        ext T; simp [Finset.mem_powersetCard], Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hch]
    have hfact := Nat.descFactorial_eq_factorial_mul_choose ℓ w
    have hdesc : ℓ.descFactorial w ≤ ℓ ^ w := Nat.descFactorial_le_pow ℓ w
    have hpos : 1 ≤ w.factorial := Nat.factorial_pos w
    nlinarith
  rw [h1m]
  unfold fourierL1Level
  calc ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin ℓ) => T.card = w), |fourierCoeff (fun y => boolSign (g y)) T|
      ≤ ∑ _T ∈ Finset.univ.filter (fun T : Finset (Fin ℓ) => T.card = w), (2 * min p (1 - p)) :=
        Finset.sum_le_sum fun T hT => hcoeff T (Finset.mem_filter.mp hT).2
    _ = ((Finset.univ.filter fun T : Finset (Fin ℓ) => T.card = w).card : ℝ) * (2 * min p (1 - p)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((ℓ ^ w : Nat) : ℝ) * (2 * min p (1 - p)) := by
        have hp0 : 0 ≤ p := by
          unfold p uniformExpect
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun y _ => by cases g y <;> norm_num [boolToReal])
        have hp1 : p ≤ 1 := by
          unfold p uniformExpect
          have hsum : ∑ y : Fin ℓ → Bool, boolToReal (g y) ≤ ∑ _y : Fin ℓ → Bool, (1 : ℝ) :=
            Finset.sum_le_sum fun y _ => by cases g y <;> norm_num [boolToReal]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
          have hc : (0 : ℝ) < (Fintype.card (Fin ℓ → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
          rw [inv_mul_le_iff₀ hc, mul_one]; exact hsum
        have hmin : 0 ≤ min p (1 - p) := le_min hp0 (by linarith)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
    _ = (2 * min p (1 - p)) * (ℓ : ℝ) ^ w := by push_cast; ring

/-- **Definition 15 (`GenGroupProduct`, `LPV '22`):**
An `(m, ℓ, G)`-generalized group product on `n` input bits consists of `m` pairwise-disjoint input
blocks of size at most `ℓ` (`blockIdx : Fin m → Fin ℓ → Option (Fin n)` with injective `some`
slots), block Boolean functions `inner : Fin m → (Fin ℓ → Bool) → Bool`, group elements
`elem : Fin m → G`, and an accepting subset `acceptSet : Finset G`. -/
structure GenGroupProduct (G : Type) [Group G] [Fintype G] [DecidableEq G] (m ℓ n : Nat) where
  -- Disjoint input-coordinate slots (`none` denotes an unused padding slot when block size `< ℓ`).
  blockIdx : Fin m → Fin ℓ → Option (Fin n)
  -- Disjointness / injectivity of active input slots across all `m` blocks.
  slot_inj : ∀ i₁ j₁ i₂ j₂ v, blockIdx i₁ j₁ = some v → blockIdx i₂ j₂ = some v → i₁ = i₂ ∧ j₁ = j₂
  -- Arbitrary Boolean block function `f_i` on block `i`.
  inner : Fin m → (Fin ℓ → Bool) → Bool
  -- Group element `g_i ∈ G` multiplied when `f_i = true`.
  elem : Fin m → G
  -- Accepting subset `S ⊆ G`.
  acceptSet : Finset G

/-- Boolean evaluation `f(x) = 1[∏_{i=1}^m g_i^{f_i(x_{I_i})} ∈ S]` of a generalized group product. -/
def GenGroupProduct.eval {G : Type} [Group G] [Fintype G] [DecidableEq G] {m ℓ n : Nat}
    (P : GenGroupProduct G m ℓ n) (x : Fin n → Bool) : Bool :=
  let prod : G := (List.finRange m).foldl (fun acc i =>
    let b := P.inner i (fun j => match P.blockIdx i j with | none => false | some v => x v)
    if b then acc * P.elem i else acc) 1
  decide (prod ∈ P.acceptSet)

/-- Real `{0, 1}`-valued evaluation of a generalized group product. -/
noncomputable def GenGroupProduct.evalReal {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {m ℓ n : Nat} (P : GenGroupProduct G m ℓ n) (x : Fin n → Bool) : ℝ :=
  boolToReal (P.eval x)

/-- Generalized group products are closed under arbitrary partial input restrictions `ρ : Fin n → Option Bool`. -/
def GenGroupProduct.restrict {G : Type} [Group G] [Fintype G] [DecidableEq G] {m ℓ n : Nat}
    (P : GenGroupProduct G m ℓ n) (ρ : Fin n → Option Bool) : GenGroupProduct G m ℓ n where
  blockIdx := P.blockIdx
  slot_inj := P.slot_inj
  inner := fun i y => P.inner i (fun j => match P.blockIdx i j with | none => false | some v => (ρ v).getD (y j))
  elem := P.elem
  acceptSet := P.acceptSet

private theorem list_foldl_eq_of_fn_eq {α β : Type} {f g : α → β → α}
    (h : ∀ a b, f a b = g a b) (init : α) (l : List β) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, h, ih]

/-- Restriction commutes exactly with `GenGroupProduct.evalReal`. -/
theorem GenGroupProduct.evalReal_restrict {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {m ℓ n : Nat} (P : GenGroupProduct G m ℓ n) (ρ : Fin n → Option Bool) :
    (P.restrict ρ).evalReal = restrictFn P.evalReal ρ := by
  funext x
  unfold GenGroupProduct.evalReal GenGroupProduct.eval GenGroupProduct.restrict restrictFn completeAssign
  have hfold :
      (List.finRange m).foldl (fun acc i =>
        let b := P.inner i (fun j => match P.blockIdx i j with
          | none => false
          | some v => (ρ v).getD (match P.blockIdx i j with | none => false | some v => x v))
        if b then acc * P.elem i else acc) 1 =
      (List.finRange m).foldl (fun acc i =>
        let b := P.inner i (fun j => match P.blockIdx i j with | none => false | some v => (ρ v).getD (x v))
        if b then acc * P.elem i else acc) 1 := by
    refine list_foldl_eq_of_fn_eq (fun acc i => ?_) 1 (List.finRange m)
    have harg : (fun j => match P.blockIdx i j with
        | none => false | some v => (ρ v).getD (match P.blockIdx i j with | none => false | some v => x v)) =
        (fun j => match P.blockIdx i j with | none => false | some v => (ρ v).getD (x v)) := by
      funext j; cases P.blockIdx i j <;> rfl
    have hinner : P.inner i (fun j => match P.blockIdx i j with
        | none => false | some v => (ρ v).getD (match P.blockIdx i j with | none => false | some v => x v)) =
        P.inner i (fun j => match P.blockIdx i j with | none => false | some v => (ρ v).getD (x v)) :=
      congrArg (P.inner i) harg
    dsimp only; rw [hinner]
  dsimp only; rw [hfold]

/-- Right-multiplication width-`|G|` state-permutation ROBP computing `1[∏_i g_i^{b_i} ∈ S]`. -/
noncomputable def groupMulROBP (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : Nat)
    (elem : Fin m → G) (acceptSet : Finset G) : ROBP (Fintype.card G) m :=
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  { start := e 1
    step := fun i u b => e (if b then e.symm u * elem i else e.symm u)
    acc := fun u => decide (e.symm u ∈ acceptSet) }

/-- `groupMulROBP` is a state-permutation ROBP (`IsStatePermROBP`). -/
theorem groupMulROBP_isStatePermROBP (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : Nat)
    (elem : Fin m → G) (acceptSet : Finset G) :
    IsStatePermROBP (groupMulROBP G m elem acceptSet) := by
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  intro i b
  cases b
  · constructor
    · intro u₁ u₂ h; dsimp only [groupMulROBP] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply] at h; exact h
    · intro v; exact ⟨v, by dsimp only [groupMulROBP]; simp⟩
  · constructor
    · intro u₁ u₂ h; dsimp only [groupMulROBP] at h
      have h1 := e.injective h
      have h2 := mul_right_cancel h1
      exact e.symm.injective h2
    · intro v
      refine ⟨e (e.symm v * (elem i)⁻¹), ?_⟩
      dsimp only [groupMulROBP, e]
      simp [mul_assoc]

private theorem groupMulROBP_eval (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : Nat)
    (elem : Fin m → G) (acceptSet : Finset G) (y : Fin m → Bool) :
    robpEval (groupMulROBP G m elem acceptSet) y =
      decide ((List.finRange m).foldl (fun acc i => if y i then acc * elem i else acc) 1 ∈ acceptSet) := by
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  have htake : ∀ (t : Nat) (ht : t < m),
      (List.finRange m).take (t + 1) = (List.finRange m).take t ++ [⟨t, ht⟩] := by
    intro t ht
    refine List.ext_getElem (by simp [Nat.min_eq_left (by omega : t + 1 ≤ m),
      Nat.min_eq_left (by omega : t ≤ m)]) fun i hi1 hi2 => ?_
    rw [List.getElem_take, List.getElem_finRange]
    by_cases hlt : i < t
    · rw [List.getElem_append_left (by simp [Nat.min_eq_left (by omega : t ≤ m)]; omega),
        List.getElem_take, List.getElem_finRange]
    · have hit : i = t := by simp [Nat.min_eq_left (by omega : t + 1 ≤ m)] at hi1; omega
      rw [List.getElem_append_right (by simp [Nat.min_eq_left (by omega : t ≤ m)]; omega)]
      simp [Nat.min_eq_left (by omega : t ≤ m), hit]
  have hrun : ∀ (t : Nat) (ht : 0 + t ≤ m),
      robpRunFrom (groupMulROBP G m elem acceptSet) (e 1) 0 t ht (fun i => y ⟨i.1, by omega⟩) =
        e (((List.finRange m).take t).foldl (fun acc i => if y i then acc * elem i else acc) 1) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      dsimp only [robpRunFrom]
      rw [ih (by omega), htake t (by omega), List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [groupMulROBP, e]
      have hidx : (⟨0 + t, by omega⟩ : Fin m) = ⟨t, by omega⟩ := Fin.ext (Nat.zero_add t)
      rw [hidx]; simp
  unfold robpEval
  have h0 := hrun m (by omega)
  have htake_all : (List.finRange m).take m = List.finRange m := List.take_of_length_le (by simp)
  rw [htake_all] at h0
  have hfun : (fun i : Fin m => y ⟨i.1, i.isLt⟩) = y := rfl
  rw [hfun] at h0
  change (groupMulROBP G m elem acceptSet).acc
    (robpRunFrom (groupMulROBP G m elem acceptSet) (e 1) 0 m (by omega) y) = _
  rw [h0]; dsimp only [groupMulROBP, e]; simp

/-- **Corollary 16 (`lpv22_corollary16_group_product_fourier`, `LPV '22`):**
Every `(m, ℓ, G)`-generalized group product `P` on `n` bits satisfies
`L_{1, K}(P) ≤ Pr[P(U_n) = 1] · (ℓ · |G|) ^ K` for every `K : Nat`. -/
theorem lpv22_corollary16_group_product_fourier {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {m ℓ n : Nat} (P : GenGroupProduct G m ℓ n) (K : Nat) :
    fourierL1Level P.evalReal K ≤ uniformExpect P.evalReal * ((ℓ * Fintype.card G : Nat) : ℝ) ^ K := by
  cases K with
  | zero =>
    unfold fourierL1Level
    have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => S.card = 0) = {∅} := by
      ext S; simp
    rw [hfilt, Finset.sum_singleton, pow_zero, mul_one]
    have h0 : fourierCoeff P.evalReal ∅ = uniformExpect P.evalReal := by
      unfold fourierCoeff fourierChar; simp
    rw [h0, abs_of_nonneg (by
      unfold uniformExpect; exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun x _ => by unfold GenGroupProduct.evalReal; cases P.eval x <;> norm_num [boolToReal]))]
  | succ K' =>
    let K := K' + 1
    let M := groupMulROBP G m P.elem P.acceptSet
    let F : (Fin m → Bool) → ℝ := robpEvalReal M
    let gPad (i : Fin m) (y : Fin ℓ → Bool) : Bool :=
      P.inner i (fun j => if (P.blockIdx i j).isSome then y j else false)
    let hComp : (Fin m × Fin ℓ → Bool) → ℝ := disjointComp F gPad
    -- Factor `P.evalReal` through `hComp` by mapping active coordinates `P.blockIdx i j = some v`.
    let active : Finset (Fin n) := Finset.univ.biUnion fun p : Fin m × Fin ℓ =>
      match P.blockIdx p.1 p.2 with | none => ∅ | some v => {v}
    let lift (S : Finset (Fin n)) : Finset (Fin m × Fin ℓ) :=
      Finset.univ.filter fun p => ∃ v ∈ S, P.blockIdx p.1 p.2 = some v
    have hcoeff_bridge : ∀ S : Finset (Fin n),
        fourierCoeff P.evalReal S =
          if S ⊆ active then fourierCoeff hComp (lift S) else 0 := by
      intro S
      -- Split `x : Fin n → Bool` vs `z : Fin m × Fin ℓ → Bool`: coordinates outside `active` are dummy.
      by_cases hSact : S ⊆ active
      · simp only [hSact, ↓reduceIte]
        -- Construct an embedding from active slots to `Fin n` and average out unused slots.
        let slotUsed (p : Fin m × Fin ℓ) : Bool := (P.blockIdx p.1 p.2).isSome
        have hprod_eval : ∀ x : Fin n → Bool,
            P.evalReal x = hComp (fun p => match P.blockIdx p.1 p.2 with | none => false | some v => x v) := by
          intro x; unfold GenGroupProduct.evalReal hComp disjointComp F robpEvalReal
          congr 1; rw [groupMulROBP_eval]; unfold GenGroupProduct.eval; dsimp only [gPad]
          have hfold :
              (List.finRange m).foldl (fun acc i =>
                if P.inner i (fun j => match P.blockIdx i j with | none => false | some v => x v) then
                  acc * P.elem i
                else acc) 1 =
              (List.finRange m).foldl (fun acc i =>
                if P.inner i (fun j => if (P.blockIdx i j).isSome then
                    (match P.blockIdx i j with | none => false | some v => x v) else false) then
                  acc * P.elem i
                else acc) 1 := by
            refine list_foldl_eq_of_fn_eq (fun acc i => ?_) 1 (List.finRange m)
            have harg : (fun j => match P.blockIdx i j with | none => false | some v => x v) =
                (fun j => if (P.blockIdx i j).isSome then
                  (match P.blockIdx i j with | none => false | some v => x v) else false) := by
              funext j; cases P.blockIdx i j <;> rfl
            have hinner := congrArg (P.inner i) harg
            rw [hinner]
          rw [hfold]
        have hch_eq : ∀ x : Fin n → Bool,
            fourierChar S x =
              fourierChar (lift S) (fun p => match P.blockIdx p.1 p.2 with | none => false | some v => x v) := by
          intro x; unfold fourierChar
          symm
          refine Finset.prod_bij (fun p hp => (P.blockIdx p.1 p.2).get (by
            rcases (Finset.mem_filter.mp hp).2 with ⟨v, _, hv⟩; simp [hv])) ?_ ?_ ?_ ?_
          · intro p hp; rcases (Finset.mem_filter.mp hp).2 with ⟨v, hvS, hv⟩
            simpa [hv] using hvS
          · intro p₁ hp₁ p₂ hp₂ heq
            rcases (Finset.mem_filter.mp hp₁).2 with ⟨v₁, _, hv₁⟩
            rcases (Finset.mem_filter.mp hp₂).2 with ⟨v₂, _, hv₂⟩
            simp only [hv₁, hv₂, Option.get_some] at heq; subst heq
            rcases P.slot_inj p₁.1 p₁.2 p₂.1 p₂.2 v₁ hv₁ hv₂ with ⟨h1, h2⟩
            exact Prod.ext h1 h2
          · intro v hvS
            have hvact := hSact hvS
            simp only [active, Finset.mem_biUnion, Finset.mem_univ, true_and] at hvact
            rcases hvact with ⟨p, hp⟩
            cases hb : P.blockIdx p.1 p.2 with
            | none => rw [hb] at hp; simp at hp
            | some v' =>
              rw [hb, Finset.mem_singleton] at hp; subst hp
              exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, v, hvS, hb⟩, by simp [hb]⟩
          · intro p hp; rcases (Finset.mem_filter.mp hp).2 with ⟨v, _, hv⟩; simp [hv]
        -- Average `hComp z * fourierChar (lift S) z` over inactive slots `z p` (`slotUsed p = false`),
        -- on which neither `hComp z` nor `fourierChar (lift S) z` depends!
        have hindep_comp : ∀ z₁ z₂ : Fin m × Fin ℓ → Bool,
            (∀ p, (P.blockIdx p.1 p.2).isSome = true → z₁ p = z₂ p) → hComp z₁ = hComp z₂ := by
          intro z₁ z₂ heq; unfold hComp disjointComp gPad; congr 1; funext i; congr 1; funext j
          by_cases hs : (P.blockIdx i j).isSome = true
          · simp [hs, heq (i, j) hs]
          · simp [hs]
        have hindep_char : ∀ z₁ z₂ : Fin m × Fin ℓ → Bool,
            (∀ p, (P.blockIdx p.1 p.2).isSome = true → z₁ p = z₂ p) →
            fourierChar (lift S) z₁ = fourierChar (lift S) z₂ := by
          intro z₁ z₂ heq; unfold fourierChar
          refine Finset.prod_congr rfl fun p hp => ?_
          rcases (Finset.mem_filter.mp hp).2 with ⟨v, _, hv⟩
          rw [heq p (by simp [hv])]
        -- Define the bijection between active coords `active` and active slots `activeSlots`.
        let activeSlots : Finset (Fin m × Fin ℓ) := Finset.univ.filter fun p => (P.blockIdx p.1 p.2).isSome
        have hactEx : ∀ v : active, ∃ p : Fin m × Fin ℓ, P.blockIdx p.1 p.2 = some v.1 := by
          intro v
          have hv := v.2; simp only [active, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
          rcases hv with ⟨p, hp⟩
          cases hb : P.blockIdx p.1 p.2 with
          | none => rw [hb] at hp; simp at hp
          | some v' => rw [hb, Finset.mem_singleton] at hp; subst hp; exact ⟨p, hb⟩
        let eAct : activeSlots ≃ active :=
          { toFun := fun p => ⟨(P.blockIdx p.1.1 p.1.2).get (Finset.mem_filter.mp p.2).2, by
              have hsome := (Finset.mem_filter.mp p.2).2
              rcases Option.isSome_iff_exists.mp hsome with ⟨v, hv⟩
              simp only [hv, Option.get_some, active, Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨p.1, by simp [hv]⟩⟩
            invFun := fun v =>
              ⟨Classical.choose (hactEx v), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simp [Classical.choose_spec (hactEx v)]⟩⟩
            left_inv := fun p => by
              ext1
              dsimp only
              have hspec := Classical.choose_spec (hactEx ⟨(P.blockIdx p.1.1 p.1.2).get
                (Finset.mem_filter.mp p.2).2, by
                  have hsome := (Finset.mem_filter.mp p.2).2
                  rcases Option.isSome_iff_exists.mp hsome with ⟨v, hv⟩
                  simp only [hv, Option.get_some, active, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  exact ⟨p.1, by simp [hv]⟩⟩)
              have hp_eq : P.blockIdx p.1.1 p.1.2 =
                  some ((P.blockIdx p.1.1 p.1.2).get (Finset.mem_filter.mp p.2).2) :=
                (Option.some_get _).symm
              rcases P.slot_inj _ _ _ _ _ hspec hp_eq with ⟨h1, h2⟩
              exact Prod.ext h1 h2
            right_inv := fun v => by
              ext1; dsimp only
              have hspec := Classical.choose_spec (hactEx v)
              simp only [hspec, Option.get_some] }
        -- Both expectations equal the uniform average over `active → Bool`!
        let fAct (a : active → Bool) : ℝ :=
          let z : Fin m × Fin ℓ → Bool := fun p =>
            if h : p ∈ activeSlots then a (eAct ⟨p, h⟩) else false
          hComp z * fourierChar (lift S) z
        have hL : fourierCoeff P.evalReal S = uniformExpect fAct := by
          unfold fourierCoeff uniformExpect
          let eSplit : (Fin n → Bool) ≃ ((active → Bool) × ({v : Fin n // v ∉ active} → Bool)) :=
            { toFun := fun x => (fun v => x v.1, fun v => x v.1)
              invFun := fun p v => if h : v ∈ active then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
              left_inv := fun x => by funext v; by_cases h : v ∈ active <;> simp [h]
              right_inv := fun ⟨a, b⟩ => by ext v <;> simp [v.2] }
          rw [Fintype.sum_equiv eSplit _ (fun q => fAct q.1) (fun x => by
            rw [hprod_eval x, hch_eq x]
            dsimp only [fAct, eSplit, Equiv.coe_fn_mk]
            have hagree : ∀ p, (P.blockIdx p.1 p.2).isSome = true →
                (match P.blockIdx p.1 p.2 with | none => false | some v => x v) =
                (if h : p ∈ activeSlots then x (eAct ⟨p, h⟩).1 else false) := by
              intro p hp
              have hmem : p ∈ activeSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
              rcases Option.isSome_iff_exists.mp hp with ⟨v, hv⟩
              simp only [hmem, ↓reduceDIte, eAct, Equiv.coe_fn_mk, hv, Option.get_some]
            rw [hindep_comp _ _ hagree, hindep_char _ _ hagree])]
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : (Fintype.card (Fin n → Bool) : ℝ) =
              (Fintype.card (active → Bool) : ℝ) * (Fintype.card ({v : Fin n // v ∉ active} → Bool) : ℝ) := by
            exact_mod_cast (Fintype.card_congr eSplit).trans (Fintype.card_prod _ _)
          have hpos2 : (Fintype.card ({v : Fin n // v ∉ active} → Bool) : ℝ) ≠ 0 := by
            exact_mod_cast Fintype.card_ne_zero
          rw [hcard, ← Finset.mul_sum]
          field_simp [hpos2]
        have hR : fourierCoeff hComp (lift S) = uniformExpect fAct := by
          unfold fourierCoeff uniformExpect
          let eSplit : (Fin m × Fin ℓ → Bool) ≃ ((active → Bool) × ({p : Fin m × Fin ℓ // p ∉ activeSlots} → Bool)) :=
            { toFun := fun z => (fun v => z (eAct.symm v).1, fun p => z p.1)
              invFun := fun q p => if h : p ∈ activeSlots then q.1 (eAct ⟨p, h⟩) else q.2 ⟨p, h⟩
              left_inv := fun z => by
                funext p; by_cases h : p ∈ activeSlots
                · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
                · simp only [h, ↓reduceDIte]
              right_inv := fun ⟨a, b⟩ => by
                ext v
                · simp [(eAct.symm v).2]
                · simp [v.2] }
          rw [Fintype.sum_equiv eSplit _ (fun q => fAct q.1) (fun z => by
            dsimp only [fAct, eSplit, Equiv.coe_fn_mk]
            have hagree : ∀ p, (P.blockIdx p.1 p.2).isSome = true →
                z p = (if h : p ∈ activeSlots then z (eAct.symm (eAct ⟨p, h⟩)).1 else false) := by
              intro p hp
              have hmem : p ∈ activeSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
              simp [hmem]
            rw [hindep_comp _ _ hagree, hindep_char _ _ hagree])]
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : (Fintype.card (Fin m × Fin ℓ → Bool) : ℝ) =
              (Fintype.card (active → Bool) : ℝ) *
                (Fintype.card ({p : Fin m × Fin ℓ // p ∉ activeSlots} → Bool) : ℝ) := by
            exact_mod_cast (Fintype.card_congr eSplit).trans (Fintype.card_prod _ _)
          have hpos2 : (Fintype.card ({p : Fin m × Fin ℓ // p ∉ activeSlots} → Bool) : ℝ) ≠ 0 := by
            exact_mod_cast Fintype.card_ne_zero
          rw [hcard, ← Finset.mul_sum]
          field_simp [hpos2]
        exact hL.trans hR.symm
      · simp only [hSact, ↓reduceIte]
        obtain ⟨v₀, hv₀S, hv₀not⟩ := Finset.not_subset.mp hSact
        have hindep_v0 : ∀ x : Fin n → Bool, P.evalReal (Function.update x v₀ (!x v₀)) = P.evalReal x := by
          intro x; unfold GenGroupProduct.evalReal GenGroupProduct.eval
          have hfold :
              (List.finRange m).foldl (fun acc i =>
                let b := P.inner i (fun j => match P.blockIdx i j with
                  | none => false | some v => Function.update x v₀ (!x v₀) v)
                if b then acc * P.elem i else acc) 1 =
              (List.finRange m).foldl (fun acc i =>
                let b := P.inner i (fun j => match P.blockIdx i j with | none => false | some v => x v)
                if b then acc * P.elem i else acc) 1 := by
            refine list_foldl_eq_of_fn_eq (fun acc i => ?_) 1 (List.finRange m)
            have harg : (fun j => match P.blockIdx i j with
                  | none => false | some v => Function.update x v₀ (!x v₀) v) =
                (fun j => match P.blockIdx i j with | none => false | some v => x v) := by
              funext j; cases hb : P.blockIdx i j with
              | none => rfl
              | some v =>
                have hne : v ≠ v₀ := fun he => hv₀not (by
                  subst he; simp only [active, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  exact ⟨(i, j), by simp [hb]⟩)
                simp [Function.update_of_ne hne]
            have hinner := congrArg (P.inner i) harg
            dsimp only; rw [hinner]
          rw [hfold]
        have hch_flip : ∀ x : Fin n → Bool,
            fourierChar S (Function.update x v₀ (!x v₀)) = -fourierChar S x := by
          intro x; unfold fourierChar
          rw [← Finset.mul_prod_erase _ _ hv₀S, ← Finset.mul_prod_erase _ _ hv₀S]
          have hrest : ∏ v ∈ S.erase v₀, boolSign (Function.update x v₀ (!x v₀) v) =
              ∏ v ∈ S.erase v₀, boolSign (x v) :=
            Finset.prod_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
          rw [hrest, Function.update_self]
          cases x v₀ <;> norm_num [boolSign]
        have hsum_neg : (∑ x : Fin n → Bool, P.evalReal x * fourierChar S x) =
            -(∑ x : Fin n → Bool, P.evalReal x * fourierChar S x) := by
          let eFlip : (Fin n → Bool) ≃ (Fin n → Bool) :=
            { toFun := fun x => Function.update x v₀ (!x v₀)
              invFun := fun x => Function.update x v₀ (!x v₀)
              left_inv := fun x => by funext v; by_cases h : v = v₀ <;> simp [h]
              right_inv := fun x => by funext v; by_cases h : v = v₀ <;> simp [h] }
          conv_lhs => rw [← Fintype.sum_equiv eFlip _ _ fun x => rfl]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [eFlip, Equiv.coe_fn_mk]; rw [hindep_v0 x, hch_flip x]; ring
        unfold fourierCoeff uniformExpect
        have hsum0 : (∑ x : Fin n → Bool, P.evalReal x * fourierChar S x) = 0 := by linarith
        rw [hsum0, mul_zero]
    have hmean_bridge : uniformExpect P.evalReal = uniformExpect hComp := by
      have h0 := hcoeff_bridge ∅
      have hsub0 : (∅ : Finset (Fin n)) ⊆ active := Finset.empty_subset _
      have hlift0 : lift (∅ : Finset (Fin n)) = ∅ := by ext p; simp [lift]
      simp only [hsub0, ↓reduceIte, hlift0] at h0
      have hc0 : ∀ {α : Type} [Fintype α] [DecidableEq α] (g : (α → Bool) → ℝ),
          fourierCoeff g ∅ = uniformExpect g := fun g => by unfold fourierCoeff fourierChar; simp
      rwa [hc0, hc0] at h0
    have hl1_le : fourierL1Level P.evalReal K ≤ fourierL1Level hComp K := by
      unfold fourierL1Level
      have hrew : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = K), |fourierCoeff P.evalReal S|) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = K ∧ S ⊆ active),
            |fourierCoeff hComp (lift S)| := by
        rw [← Finset.sum_filter_add_sum_filter_not (p := fun S : Finset (Fin n) => S ⊆ active)]
        have hzero : ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => S.card = K).filter
            (fun S => ¬S ⊆ active), |fourierCoeff P.evalReal S| = 0 :=
          Finset.sum_eq_zero fun S hS => by
            rw [hcoeff_bridge S]; simp [(Finset.mem_filter.mp hS).2]
        rw [hzero, add_zero, Finset.filter_filter]
        refine Finset.sum_congr rfl fun S hS => by rw [hcoeff_bridge S]; simp [(Finset.mem_filter.mp hS).2.2]
      rw [hrew]
      -- Map `S ↦ lift S` injectively into `{T : Finset (Fin m × Fin ℓ) | T.card = K}`.
      have hcard_lift : ∀ S : Finset (Fin n), S ⊆ active → (lift S).card = S.card := by
        intro S hSact
        refine Finset.card_bij (fun p hp => (P.blockIdx p.1 p.2).get (by
          rcases (Finset.mem_filter.mp hp).2 with ⟨v, _, hv⟩; simp [hv])) ?_ ?_ ?_
        · intro p hp; rcases (Finset.mem_filter.mp hp).2 with ⟨v, hvS, hv⟩; simpa [hv] using hvS
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases (Finset.mem_filter.mp hp₁).2 with ⟨v₁, _, hv₁⟩
          rcases (Finset.mem_filter.mp hp₂).2 with ⟨v₂, _, hv₂⟩
          simp only [hv₁, hv₂, Option.get_some] at heq; subst heq
          rcases P.slot_inj p₁.1 p₁.2 p₂.1 p₂.2 v₁ hv₁ hv₂ with ⟨h1, h2⟩
          exact Prod.ext h1 h2
        · intro v hvS
          have hvact := hSact hvS
          simp only [active, Finset.mem_biUnion, Finset.mem_univ, true_and] at hvact
          rcases hvact with ⟨p, hp⟩
          cases hb : P.blockIdx p.1 p.2 with
          | none => rw [hb] at hp; simp at hp
          | some v' =>
            rw [hb, Finset.mem_singleton] at hp; subst hp
            exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, v, hvS, hb⟩, by simp [hb]⟩
      have hinj : Set.InjOn lift (Finset.univ.filter fun S : Finset (Fin n) => S.card = K ∧ S ⊆ active) := by
        have hsub : ∀ {A B : Finset (Fin n)}, A ⊆ active → lift A = lift B → A ⊆ B := by
          intro A B hA heq v hv
          have hvact := hA hv
          simp only [active, Finset.mem_biUnion, Finset.mem_univ, true_and] at hvact
          rcases hvact with ⟨p, hp⟩
          cases hb : P.blockIdx p.1 p.2 with
          | none => rw [hb] at hp; simp at hp
          | some v' =>
            rw [hb, Finset.mem_singleton] at hp; subst hp
            have hmem : p ∈ lift B := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, v, hv, hb⟩
            rcases (Finset.mem_filter.mp hmem).2 with ⟨v₂, hv₂, hb₂⟩
            rw [hb] at hb₂; injection hb₂ with hv_eq; rwa [hv_eq]
        intro S₁ hS₁ S₂ hS₂ heq
        exact Finset.Subset.antisymm (hsub (Finset.mem_filter.mp hS₁).2.2 heq)
          (hsub (Finset.mem_filter.mp hS₂).2.2 heq.symm)
      rw [← Finset.sum_image (f := fun T => |fourierCoeff hComp T|) (g := lift) (by
        intro S₁ hS₁ S₂ hS₂ h; exact hinj hS₁ hS₂ h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) (fun _ _ _ => abs_nonneg _)
      rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcard_lift S (Finset.mem_filter.mp hS).2.2).trans
        (Finset.mem_filter.mp hS).2.1⟩
    -- Apply `bijlsv21_theorem31_disjoint_composition` to `F` (width-`|G|` perm ROBP) and `gPad` (`ℓ`-bit)!
    have hcomp := bijlsv21_theorem31_disjoint_composition (K := K) (by omega) F gPad
      (aOut := 1) (bOut := ((Fintype.card G - 1 : Nat) : ℝ)) (aIn := 1) (bIn := (ℓ : ℝ))
      (by norm_num) (Nat.cast_nonneg _) (by norm_num) (Nat.cast_nonneg _)
      (fun ρ => by
        have hres : restrictFn F ρ = robpEvalReal (robpRestrict M ρ) := by
          funext y; unfold restrictFn F robpEvalReal; rw [robpEval_restrict]
        rw [hres]; exact robpProbReal_nonneg _)
      (fun ρ k _ _ => by
        have hres : restrictFn F ρ = robpEvalReal (robpRestrict M ρ) := by
          funext y; unfold restrictFn F robpEvalReal; rw [robpEval_restrict]
        rw [hres, mul_one]
        exact lpv22_theorem20_bounded_width_fourier (robpRestrict M ρ)
          (isStatePermROBP_implies_isRegularROBP
            (isStatePermROBP_robpRestrict (groupMulROBP_isStatePermROBP G m P.elem P.acceptSet) ρ)) k)
      (fun i w hw1 _ => by
        rw [mul_one]; exact bool_fn_fourierL1Level_le_bias_pow hw1 (gPad i))
    have hG_pos : 1 ≤ Fintype.card G := Fintype.card_pos
    have h1G : (1 : ℝ) + 1 * ((Fintype.card G - 1 : Nat) : ℝ) = (Fintype.card G : ℝ) := by
      rw [one_mul, Nat.cast_sub hG_pos, Nat.cast_one]; ring
    have hGm1 : ((Fintype.card G - 1 : Nat) : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast Nat.sub_le (Fintype.card G) 1
    have hmean0 : 0 ≤ uniformExpect P.evalReal := by
      unfold uniformExpect
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by
        unfold GenGroupProduct.evalReal; cases P.eval x <;> norm_num [boolToReal])
    refine le_trans hl1_le (le_trans hcomp ?_)
    rw [← hmean_bridge, h1G, mul_one, one_mul, Nat.cast_mul, mul_pow]
    have hpowG : ((Fintype.card G - 1 : Nat) : ℝ) * (Fintype.card G : ℝ) ^ (K - 1) ≤
        (Fintype.card G : ℝ) ^ K := by
      have hK_eq : K = (K - 1) + 1 := by omega
      conv_rhs => rw [hK_eq, pow_succ']
      exact mul_le_mul_of_nonneg_right hGm1 (by positivity)
    calc uniformExpect P.evalReal * (ℓ : ℝ) ^ K * ((Fintype.card G - 1 : Nat) : ℝ) *
            (Fintype.card G : ℝ) ^ (K - 1)
        = (uniformExpect P.evalReal * (ℓ : ℝ) ^ K) *
            (((Fintype.card G - 1 : Nat) : ℝ) * (Fintype.card G : ℝ) ^ (K - 1)) := by ring
      _ ≤ (uniformExpect P.evalReal * (ℓ : ℝ) ^ K) * (Fintype.card G : ℝ) ^ K :=
            mul_le_mul_of_nonneg_left hpowG (mul_nonneg hmean0 (by positivity))
      _ = uniformExpect P.evalReal * ((ℓ : ℝ) ^ K * (Fintype.card G : ℝ) ^ K) := by ring

end DisjointCompositionAndGroupProducts

end PNP.LPV22RegularROBPFirstLevelCore
