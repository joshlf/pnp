/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FL93PublicCoinInteractiveCore
import PNP.FL93IPToAlternatingSimCore

/-!
# Reingold–Rothblum–Rothblum (2016) Constant-Round Doubly-Efficient Interactive Proofs

This module formalizes the mathematical core of constant-round doubly-efficient interactive proof
composition and bounded-space delegation from:
- Omer Reingold, Guy N. Rothblum, & Ron D. Rothblum, *Constant-Round Interactive Proofs for
  Delegating Computation*, *STOC 2016* (`doi:10.1145/2897518.2897652`) and *SIAM J. Comput.*
  (`doi:10.1137/16M1096773`) — showing that every language in `DTIME(T) ∩ DSPACE(S)`
  (`S ≤ n^σ`) admits an `O(1)`-round public-coin interactive proof with `poly(T)` prover and
  `Õ(n) + poly(S) · T^δ` verifier via interactive-proof composition and PCIPs;
- Lijie Chen, Ethan Hong, Yael Tauman Kalai, & Chenyang Xi (*2026*, `ECCC:TR26-102` Rev #1) —
  doubly-efficient interactive proofs for `DSPACE(poly) ∩ DTIME(n^{O(log n)})` with `poly(T)` prover
  and `poly(n)` verifier.

Prior art credited: `https://github.com/cslib-community/cslib-frontier` (`Interactive/GKR/*`,
`SanthanamWilliams.lean`), building atop `PNP.FL93PublicCoinInteractiveCore` and
`PNP.FL93IPToAlternatingSimCore`.

## Main Components

1. **Bounded-Space Time-Block Composition (`SpaceTimeMachine`, `CompTree`):**
   Models deterministic `S`-space `T`-step transition systems (`Fin cfgCard` with
   `cfgCard ≤ 2 ^ spaceBits`), proves exact `b`-ary time-block splitting (`runSteps_mul_chain`),
   and establishes completeness and soundness of `b`-ary composition trees (`compTree_valid_iff_runSteps`).
2. **Lagrange Curve Reduction & Batch Linear Combinations (`curveMap`, `curveLDEPoly`,
   `batchLinComb`):**
   Constructs degree-`≤ k - 1` coordinate curves over `(ZMod p)^m` interpolating `k` arbitrary
   evaluation points (`curveMap_eval_node`), lifts low-degree extensions along curves
   (`curveLDEPoly_eval`, `curveLDEPoly_natDegree_le`), and proves Schwartz–Zippel soundness for
   random linear combinations (`batchLinComb_zero_card_le`).
3. **Constant-Round Multi-Level Protocol (`rrrCurveBlockPred`, `rrrCompVerifier`):**
   Embeds `d`-level interactive composition (`d = ⌈1/δ⌉` constant) with constant-dimension `m`
   large-alphabet `sumCheckPred` blocks and `curveMap` folding directly into
   `PNP.FL93PublicCoinInteractiveCore.PublicCoinVerifier`. Proves exact completeness `= 1`,
   unconditional union-bound soundness `≤ d * (m * d_sc + d_curve) / p`, and Bertrand prime
   selection (`exists_rrr_prime`) ensuring soundness `≤ 1 / 3` in `O(1)` rounds.
4. **Honest Scaling Guards & Concrete `decide` Witness:**
   Proves the strict round improvement over `GKR` `Ω(d · log S)` (`rrr_beats_gkr_rounds`), the
   mandatory `S ≤ n^σ` verifier-time guard (`rrr_space_threshold_guard`), the `CHKX '26`
   `DTIME(n^{O(log n)}) ∩ DSPACE(poly)` advantage over fixed-`δ` `RRR '16`
   (`chkx26_beats_fixed_delta_rrr`), and a choice-free `decide` witness over `ZMod 23`
   (`rrr_concrete_witness_decide`).
-/

set_option autoImplicit false

namespace PNP.RRRConstantRoundSpaceIPCore

open PNP.FL93PublicCoinInteractiveCore
open PNP.FL93IPToAlternatingSimCore

/-! ## Section 1: Bounded-Space Time-Block Decomposition (`SpaceTimeMachine` & `CompTree`) -/

/-- Deterministic bounded-space computation machine with configuration space `Fin cfgCard`
(`cfgCard ≤ 2 ^ spaceBits`) and deterministic single-step transition `step`. -/
structure SpaceTimeMachine (cfgCard : Nat) where
  -- Configuration space is nonempty.
  cfgCard_pos : 0 < cfgCard
  -- Deterministic single-step configuration transition function.
  step : Fin cfgCard → Fin cfgCard
  -- Initial configuration on the input.
  startCfg : Fin cfgCard
  -- Halting acceptance predicate on configurations.
  acceptCfg : Fin cfgCard → Bool
  -- Total step budget `T`.
  timeBound : Nat
  -- Space bound `S` in bits satisfying `cfgCard ≤ 2 ^ S`.
  spaceBits : Nat
  -- Proof that configurations fit in `spaceBits` bits.
  card_le : cfgCard ≤ 2 ^ spaceBits

/-- Execute `t` deterministic steps of `M` starting from configuration `c`. -/
def SpaceTimeMachine.runSteps {cfgCard : Nat} (M : SpaceTimeMachine cfgCard) :
    Nat → Fin cfgCard → Fin cfgCard
  | 0, c => c
  | t + 1, c => M.step (M.runSteps t c)

/-- Acceptance semantics of `M`: `acceptCfg` evaluated after `M.timeBound` steps. -/
def SpaceTimeMachine.accepts {cfgCard : Nat} (M : SpaceTimeMachine cfgCard) : Bool :=
  M.acceptCfg (M.runSteps M.timeBound M.startCfg)

/-- Base-case unfolding of `runSteps` at `0` steps. -/
@[simp]
theorem SpaceTimeMachine.runSteps_zero {cfgCard : Nat} (M : SpaceTimeMachine cfgCard)
    (c : Fin cfgCard) :
    M.runSteps 0 c = c := rfl

/-- Step unfolding of `runSteps` at `t + 1` steps. -/
@[simp]
theorem SpaceTimeMachine.runSteps_succ {cfgCard : Nat} (M : SpaceTimeMachine cfgCard)
    (t : Nat) (c : Fin cfgCard) :
    M.runSteps (t + 1) c = M.step (M.runSteps t c) := rfl

/-- Semigroup additivity of deterministic configuration transitions: `t₁ + t₂` steps decompose
sequentially into `t₁` steps followed by `t₂` steps. -/
theorem SpaceTimeMachine.runSteps_add {cfgCard : Nat} (M : SpaceTimeMachine cfgCard) :
    ∀ (t₁ t₂ : Nat) (c : Fin cfgCard),
      M.runSteps (t₁ + t₂) c = M.runSteps t₂ (M.runSteps t₁ c)
  | t₁, 0, c => by simp
  | t₁, t₂ + 1, c => by
      rw [← Nat.add_assoc, SpaceTimeMachine.runSteps_succ,
        SpaceTimeMachine.runSteps_add M t₁ t₂ c, SpaceTimeMachine.runSteps_succ]

/-- Exact `b`-block chain decomposition: `runSteps (b * q) c₀ = c_end` holds if and only if
there exist `b - 1` intermediate boundary configurations `seq 1, ..., seq (b - 1)` linking
`c₀` to `c_end` by `q`-step sub-computations. -/
theorem SpaceTimeMachine.runSteps_mul_chain {cfgCard : Nat} (M : SpaceTimeMachine cfgCard)
    (b q : Nat) (c₀ c_end : Fin cfgCard) :
    M.runSteps (b * q) c₀ = c_end ↔
      ∃ seq : Fin (b + 1) → Fin cfgCard,
        seq 0 = c₀ ∧
        seq ⟨b, Nat.lt_succ_self b⟩ = c_end ∧
        ∀ j : Fin b, M.runSteps q (seq j.castSucc) = seq j.succ := by
  constructor
  · intro hrun
    refine ⟨fun i => M.runSteps (i.val * q) c₀, by simp, ?_, fun j => ?_⟩
    · simpa using hrun
    · simp only [Fin.val_succ, Nat.succ_mul]
      exact M.runSteps_add (j.val * q) q c₀ |>.symm
  · rintro ⟨seq, h0, hend, hlink⟩
    have hprefix : ∀ k : Nat, (hk : k ≤ b) →
        M.runSteps (k * q) c₀ = seq ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k
      induction k with
      | zero =>
          intro hk
          simp only [Nat.zero_mul, SpaceTimeMachine.runSteps_zero]
          exact h0.symm
      | succ k ih =>
          intro hk
          have hkle : k ≤ b := Nat.le_of_succ_le hk
          have hklt : k < b := hk
          rw [Nat.succ_mul, M.runSteps_add, ih hkle]
          have hstep := hlink ⟨k, hklt⟩
          simpa [Fin.castSucc_mk, Fin.succ_mk] using hstep
    rw [hprefix b (le_refl b)]
    exact hend

/-- Recursive `b`-ary composition tree witness of depth `d` proving that configuration `startCfg`
reaches `endCfg` in `b ^ d * leafSteps` transitions. -/
inductive CompTree (cfgCard b : Nat) : Nat → Type where
  -- Leaf computation segment covering `leafSteps` direct deterministic steps.
  | leaf (startCfg endCfg : Fin cfgCard) : CompTree cfgCard b 0
  -- Internal `b`-way split gluing `b` sub-trees along shared boundary configurations.
  | node {d : Nat} (children : Fin b → CompTree cfgCard b d) : CompTree cfgCard b (d + 1)

/-- Start configuration of a `b`-ary composition tree (requires `0 < b`). -/
def CompTree.start {cfgCard b : Nat} (hb : 0 < b) :
    {d : Nat} → CompTree cfgCard b d → Fin cfgCard
  | 0, .leaf s _ => s
  | _ + 1, .node ch => (ch ⟨0, hb⟩).start hb

/-- End configuration of a `b`-ary composition tree (requires `0 < b`). -/
def CompTree.finish {cfgCard b : Nat} (hb : 0 < b) :
    {d : Nat} → CompTree cfgCard b d → Fin cfgCard
  | 0, .leaf _ e => e
  | _ + 1, .node ch => (ch ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩).finish hb

/-- Local validity of a `CompTree` relative to `M` and leaf budget `leafSteps`: leaves match
`M.runSteps leafSteps`, and adjacent children share identical boundary configurations. -/
def CompTree.Valid {cfgCard b : Nat} (M : SpaceTimeMachine cfgCard) (leafSteps : Nat)
    (hb : 0 < b) : {d : Nat} → CompTree cfgCard b d → Prop
  | 0, .leaf s e => M.runSteps leafSteps s = e
  | _ + 1, .node ch =>
      (∀ j : Fin b, (ch j).Valid M leafSteps hb) ∧
      ∀ (j : Nat) (hj : j + 1 < b),
        (ch ⟨j, Nat.lt_of_succ_lt hj⟩).finish hb = (ch ⟨j + 1, hj⟩).start hb

/-- Every locally valid depth-`d` `b`-ary `CompTree` certifies exact reachability in
`b ^ d * leafSteps` steps. -/
theorem compTree_valid_implies_runSteps {cfgCard b : Nat} (M : SpaceTimeMachine cfgCard)
    (leafSteps : Nat) (hb : 0 < b) :
    ∀ {d : Nat} (T : CompTree cfgCard b d),
      T.Valid M leafSteps hb →
      M.runSteps (b ^ d * leafSteps) (T.start hb) = T.finish hb
  | 0, .leaf s e, hval => by
      simpa [CompTree.start, CompTree.finish, CompTree.Valid] using hval
  | d + 1, .node ch, ⟨hch, hglue⟩ => by
      have hpow : b ^ (d + 1) * leafSteps = b * (b ^ d * leafSteps) := by
        rw [pow_succ', Nat.mul_assoc]
      rw [hpow]
      refine (M.runSteps_mul_chain b (b ^ d * leafSteps)
        ((CompTree.node ch).start hb) ((CompTree.node ch).finish hb)).mpr ?_
      refine ⟨fun i =>
        if hi : i.val < b then (ch ⟨i.val, hi⟩).start hb
        else (ch ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩).finish hb, ?_, ?_, fun j => ?_⟩
      · simp [CompTree.start, hb]
      · simp [CompTree.finish]
      · have hjlt : j.val < b := j.isLt
        have hjcast : j.castSucc.val < b := hjlt
        simp only [Fin.val_succ, hjcast, ↓reduceDIte]
        have hrec := compTree_valid_implies_runSteps M leafSteps hb (ch ⟨j.val, hjlt⟩)
          (hch ⟨j.val, hjlt⟩)
        change M.runSteps (b ^ d * leafSteps) (CompTree.start hb (ch ⟨j.castSucc.val, hjcast⟩)) = _
        have hstartEq : CompTree.start hb (ch ⟨j.castSucc.val, hjcast⟩) =
            CompTree.start hb (ch ⟨j.val, hjlt⟩) := rfl
        rw [hstartEq, hrec]
        by_cases hsucc : j.val + 1 < b
        · simp only [hsucc, ↓reduceDIte]
          exact hglue j.val hsucc
        · have heq : j.val = b - 1 := by omega
          have hfin : (⟨j.val, hjlt⟩ : Fin b) = ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ :=
            Fin.ext heq
          simp only [hsucc, ↓reduceDIte, hfin]

/-- Canonical deterministic builder constructing a valid depth-`d` `CompTree` from any initial
configuration `c₀`. -/
def buildCompTree {cfgCard b : Nat} (M : SpaceTimeMachine cfgCard) (leafSteps : Nat) :
    (d : Nat) → Fin cfgCard → CompTree cfgCard b d
  | 0, c₀ => .leaf c₀ (M.runSteps leafSteps c₀)
  | d + 1, c₀ =>
      .node (fun j => buildCompTree M leafSteps d (M.runSteps (j.val * (b ^ d * leafSteps)) c₀))

/-- `buildCompTree` always starts at `c₀`. -/
theorem buildCompTree_start {cfgCard b : Nat} (M : SpaceTimeMachine cfgCard) (leafSteps : Nat)
    (hb : 0 < b) :
    ∀ (d : Nat) (c₀ : Fin cfgCard), (buildCompTree (b := b) M leafSteps d c₀).start hb = c₀
  | 0, _ => rfl
  | d + 1, c₀ => by
      simp [buildCompTree, CompTree.start, buildCompTree_start M leafSteps hb d]

/-- `buildCompTree` always finishes at `M.runSteps (b ^ d * leafSteps) c₀`. -/
theorem buildCompTree_finish {cfgCard b : Nat} (M : SpaceTimeMachine cfgCard) (leafSteps : Nat)
    (hb : 0 < b) :
    ∀ (d : Nat) (c₀ : Fin cfgCard),
      (buildCompTree (b := b) M leafSteps d c₀).finish hb =
        M.runSteps (b ^ d * leafSteps) c₀
  | 0, c₀ => by simp [buildCompTree, CompTree.finish]
  | d + 1, c₀ => by
      change (buildCompTree (b := b) M leafSteps d
        (M.runSteps ((b - 1) * (b ^ d * leafSteps)) c₀)).finish hb = _
      rw [buildCompTree_finish M leafSteps hb d]
      rw [← M.runSteps_add]
      have hexp : (b - 1) * (b ^ d * leafSteps) + b ^ d * leafSteps = b ^ (d + 1) * leafSteps := by
        have hsub : (b - 1) + 1 = b := Nat.sub_add_cancel hb
        calc
          (b - 1) * (b ^ d * leafSteps) + b ^ d * leafSteps
              = ((b - 1) + 1) * (b ^ d * leafSteps) := by ring
          _ = b * (b ^ d * leafSteps) := by rw [hsub]
          _ = b ^ (d + 1) * leafSteps := by rw [pow_succ', Nat.mul_assoc]
      rw [hexp]

/-- Every `CompTree` built by `buildCompTree` satisfies `CompTree.Valid`. -/
theorem buildCompTree_valid {cfgCard b : Nat} (M : SpaceTimeMachine cfgCard) (leafSteps : Nat)
    (hb : 0 < b) :
    ∀ (d : Nat) (c₀ : Fin cfgCard), (buildCompTree (b := b) M leafSteps d c₀).Valid M leafSteps hb
  | 0, _ => rfl
  | d + 1, c₀ => by
      refine ⟨fun j => buildCompTree_valid M leafSteps hb d _, fun j hj => ?_⟩
      dsimp only [buildCompTree]
      rw [buildCompTree_finish M leafSteps hb d, buildCompTree_start M leafSteps hb d]
      rw [← M.runSteps_add]
      have heq : j * (b ^ d * leafSteps) + b ^ d * leafSteps = (j + 1) * (b ^ d * leafSteps) := by
        ring
      rw [heq]

/-! ## Section 2: Lagrange Curve Interpolation and Batch Linear Combinations (`ZMod p`) -/

/-- Degree-`≤ k - 1` Lagrange curve `γ : ZMod p → (Fin m → ZMod p)` passing through the `k`
points `pts 0, ..., pts (k - 1)` at field elements `0, ..., k - 1 ∈ ZMod p`. -/
noncomputable def curveMap (p k : Nat) {m : Nat} (pts : Fin k → (Fin m → ZMod p))
    (τ : ZMod p) : Fin m → ZMod p :=
  fun i => ∑ j : Fin k, (lagrange1 p k j).eval τ * pts j i

/-- When `p` is prime and `k ≤ p`, `curveMap p k pts` passes exactly through `pts j` at node
`(j.val : ZMod p)`. -/
theorem curveMap_eval_node {p k m : Nat} [Fact (Nat.Prime p)] (hkp : k ≤ p)
    (pts : Fin k → (Fin m → ZMod p)) (j : Fin k) :
    curveMap p k pts (j.val : ZMod p) = pts j := by
  funext i
  unfold curveMap
  have hterm : ∀ r : Fin k,
      (lagrange1 p k r).eval (j.val : ZMod p) * pts r i =
        if r = j then pts j i else 0 := by
    intro r
    by_cases hr : r = j
    · subst hr
      rw [lagrange1_eval_self hkp r, one_mul]
      simp
    · rw [lagrange1_eval_ne r j (Ne.symm hr), zero_mul]
      simp [hr]
  simp_rw [hterm]
  simp

/-- Coordinate `i` of `curveMap` expressed explicitly as a univariate polynomial in `(ZMod p)[X]`. -/
noncomputable def curveCoordPoly (p k : Nat) {m : Nat} (pts : Fin k → (Fin m → ZMod p))
    (i : Fin m) : Polynomial (ZMod p) :=
  ∑ j : Fin k, Polynomial.C (pts j i) * lagrange1 p k j

/-- Evaluation identity: `(curveCoordPoly p k pts i).eval τ = curveMap p k pts τ i`. -/
theorem curveCoordPoly_eval (p k : Nat) {m : Nat} (pts : Fin k → (Fin m → ZMod p))
    (i : Fin m) (τ : ZMod p) :
    (curveCoordPoly p k pts i).eval τ = curveMap p k pts τ i := by
  unfold curveCoordPoly curveMap
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-- Degree bound for each coordinate polynomial of `curveMap`: at most `k - 1`. -/
theorem curveCoordPoly_natDegree_le (p k : Nat) {m : Nat} (pts : Fin k → (Fin m → ZMod p))
    (i : Fin m) :
    (curveCoordPoly p k pts i).natDegree ≤ k - 1 := by
  unfold curveCoordPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (lagrange1_natDegree_le p k j)

/-- Univariate composition `lde p B f ∘ curveMap p k pts` as an explicit polynomial of degree
at most `(k - 1) * m * (B - 1)`. -/
noncomputable def curveLDEPoly (p B k : Nat) {m : Nat} (f : (Fin m → Fin B) → ZMod p)
    (pts : Fin k → (Fin m → ZMod p)) : Polynomial (ZMod p) :=
  ∑ u : Fin m → Fin B,
    Polynomial.C (f u) * ∏ i : Fin m, (lagrange1 p B (u i)).comp (curveCoordPoly p k pts i)

/-- Evaluation identity: `(curveLDEPoly p B k f pts).eval τ = lde p B f (curveMap p k pts τ)`. -/
theorem curveLDEPoly_eval (p B k : Nat) {m : Nat} (f : (Fin m → Fin B) → ZMod p)
    (pts : Fin k → (Fin m → ZMod p)) (τ : ZMod p) :
    (curveLDEPoly p B k f pts).eval τ = lde p B f (curveMap p k pts τ) := by
  unfold curveLDEPoly lde lagrangeGrid
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_comp, curveCoordPoly_eval]

/-- Node agreement: at `τ = (j.val : ZMod p)`, `curveLDEPoly` recovers `lde p B f (pts j)`. -/
theorem curveLDEPoly_eval_node {p B k m : Nat} [Fact (Nat.Prime p)] (hkp : k ≤ p)
    (f : (Fin m → Fin B) → ZMod p) (pts : Fin k → (Fin m → ZMod p)) (j : Fin k) :
    (curveLDEPoly p B k f pts).eval (j.val : ZMod p) = lde p B f (pts j) := by
  rw [curveLDEPoly_eval, curveMap_eval_node hkp]

/-- Degree bound for `curveLDEPoly`: at most `(k - 1) * m * (B - 1)`, independent of total circuit
or grid depth. -/
theorem curveLDEPoly_natDegree_le (p B k : Nat) {m : Nat} (f : (Fin m → Fin B) → ZMod p)
    (pts : Fin k → (Fin m → ZMod p)) :
    (curveLDEPoly p B k f pts).natDegree ≤ (k - 1) * m * (B - 1) := by
  unfold curveLDEPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  calc
    (∏ i : Fin m, (lagrange1 p B (u i)).comp (curveCoordPoly p k pts i)).natDegree
        ≤ ∑ i : Fin m, ((lagrange1 p B (u i)).comp (curveCoordPoly p k pts i)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin m, (B - 1) * (k - 1) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ((lagrange1 p B (u i)).comp (curveCoordPoly p k pts i)).natDegree
            ≤ (lagrange1 p B (u i)).natDegree * (curveCoordPoly p k pts i).natDegree :=
          Polynomial.natDegree_comp_le
        _ ≤ (B - 1) * (k - 1) :=
          Nat.mul_le_mul (lagrange1_natDegree_le p B (u i)) (curveCoordPoly_natDegree_le p k pts i)
    _ = m * ((B - 1) * (k - 1)) := by simp
    _ = (k - 1) * m * (B - 1) := by ring

/-- Random linear combination of a `k`-tuple `v : Fin k → ZMod p` at challenge `α : ZMod p`:
`∑ j : Fin k, v j * α ^ j.val`. -/
def batchLinComb {p k : Nat} (v : Fin k → ZMod p) (α : ZMod p) : ZMod p :=
  ∑ j : Fin k, v j * α ^ j.val

/-- Univariate difference polynomial for random linear combination batching. -/
noncomputable def batchDiffPoly {p k : Nat} (u v : Fin k → ZMod p) : Polynomial (ZMod p) :=
  ∑ j : Fin k, Polynomial.C (u j - v j) * Polynomial.X ^ j.val

/-- Distinct vectors `u ≠ v : Fin k → ZMod p` agree under `batchLinComb · α` on at most `k - 1`
challenges `α ∈ ZMod p` over any prime field `ZMod p`. -/
theorem batchLinComb_zero_card_le {p k : Nat} [Fact (Nat.Prime p)]
    {u v : Fin k → ZMod p} (hne : u ≠ v) :
    (Finset.univ.filter (fun α : ZMod p => batchLinComb u α = batchLinComb v α)).card ≤ k - 1 := by
  have hex : ∃ j₀ : Fin k, u j₀ ≠ v j₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
  have hPne : batchDiffPoly u v ≠ 0 := by
    intro h0
    have hcoeff : (batchDiffPoly u v).coeff j₀.val = 0 := by rw [h0]; simp
    unfold batchDiffPoly at hcoeff
    rw [Polynomial.finsetSum_coeff] at hcoeff
    have hterm : ∀ j : Fin k,
        (Polynomial.C (u j - v j) * (Polynomial.X : Polynomial (ZMod p)) ^ j.val).coeff j₀.val =
          if j = j₀ then u j₀ - v j₀ else 0 := by
      intro j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hj : j = j₀
      · subst hj; simp
      · have hneVal : j₀.val ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [hj, hneVal]
    simp_rw [hterm] at hcoeff
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
    exact hj₀ (sub_eq_zero.mp hcoeff)
  have hPdeg : (batchDiffPoly u v).natDegree ≤ k - 1 := by
    unfold batchDiffPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_X_pow_le j.val) ?_
    have := j.isLt
    omega
  have hsub :
      Finset.univ.filter (fun α : ZMod p => batchLinComb u α = batchLinComb v α) ⊆
        (batchDiffPoly u v).roots.toFinset := by
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    unfold batchDiffPoly
    rw [Polynomial.eval_finsetSum]
    have hdiff : (∑ j : Fin k, (Polynomial.C (u j - v j) * Polynomial.X ^ j.val).eval α) =
        batchLinComb u α - batchLinComb v α := by
      unfold batchLinComb
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [hdiff, hα, sub_self]
  calc
    (Finset.univ.filter (fun α : ZMod p => batchLinComb u α = batchLinComb v α)).card
        ≤ (batchDiffPoly u v).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (batchDiffPoly u v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (batchDiffPoly u v).natDegree := Polynomial.card_roots' _
    _ ≤ k - 1 := hPdeg

/-! ## Section 3: Constant-Round Multi-Level `RRR '16` Delegation Protocol -/

/-- Abstract `d`-level recursive arithmetic delegation system (`RRR '16` style):
at each composition level `ℓ`, evaluating the LDE of `valAt (ℓ + 1)` at `pt` reduces
deterministically via `combine ℓ pt` to `b` sub-claims of `lde p B (valAt ℓ)` at
`childPts ℓ pt 0, ..., childPts ℓ pt (b - 1)`, which `curveMap` then folds into a single
evaluation claim at level `ℓ` in `1` public-coin round! -/
structure RRRCurveSystem (p B b m depth : Nat) where
  -- Branching factor `b` is at most prime modulus `p`.
  b_le_p : b ≤ p
  -- Evaluation table at each recursive level `0..depth`.
  valAt : Nat → (Fin m → Fin B) → ZMod p
  -- Maps a parent point at level `ℓ + 1` to `b` child evaluation points at level `ℓ`.
  childPts : Nat → (Fin m → ZMod p) → Fin b → (Fin m → ZMod p)
  -- Local algebraic consistency combiner checking `b` child claims against the parent claim.
  combine : Nat → (Fin m → ZMod p) → (Fin b → ZMod p) → ZMod p
  -- Soundness/completeness invariant: parent LDE equals `combine` applied to child LDEs.
  consistent : ∀ (ℓ : Nat) (pt : Fin m → ZMod p),
    lde p B (valAt (ℓ + 1)) pt = combine ℓ pt (fun j => lde p B (valAt ℓ) (childPts ℓ pt j))

/-- Maximum univariate polynomial degree used in a `b`-branch `m`-dimensional `RRRCurveSystem`
over grid radix `B`: `(b - 1) * m * (B - 1)`. -/
def rrrCurveDeg (b m B : Nat) : Nat := (b - 1) * m * (B - 1)

/-- `1`-round curve-folding step verifier over `ZMod p`: prover sends a degree-`≤ rrrCurveDeg b m B`
polynomial `g` whose values at `0, ..., b - 1` combine via `S.combine ℓ pt` to `claim`, verifier
samples one random field element `α` and forwards `(curveMap p b (S.childPts ℓ pt) α, g.eval α)`
to the level-`ℓ` continuation. -/
noncomputable def rrrCurveStepPred {p B b m depth : Nat} [NeZero p]
    (S : RRRCurveSystem p B b m depth) (ℓ : Nat)
    (cont : (Fin m → ZMod p) → ZMod p →
      (Fin ℓ → Fin (p ^ (rrrCurveDeg b m B + 1))) → (Fin ℓ → Fin p) → Bool)
    (pt : Fin m → ZMod p) (claim : ZMod p) :
    (Fin (ℓ + 1) → Fin (p ^ (rrrCurveDeg b m B + 1))) → (Fin (ℓ + 1) → Fin p) → Bool :=
  fun ms cs =>
    let g := decodePoly p (rrrCurveDeg b m B) (ms 0)
    let α := coinToZMod (cs 0)
    if g.natDegree ≤ rrrCurveDeg b m B ∧
       S.combine ℓ pt (fun j => g.eval (j.val : ZMod p)) = claim then
      cont (curveMap p b (S.childPts ℓ pt) α) (g.eval α)
        (fun i => ms i.succ) (fun i => cs i.succ)
    else
      false

/-- Recursive `ℓ`-round `RRR '16` constant-round delegation predicate for `S : RRRCurveSystem`.
At `ℓ = 0`, the verifier evaluates the base LDE directly in `poly(S) · T^δ` leaf time. -/
noncomputable def rrrCompPred {p B b m depth : Nat} [NeZero p]
    (S : RRRCurveSystem p B b m depth) :
    (ℓ : Nat) → (Fin m → ZMod p) → ZMod p →
    (Fin ℓ → Fin (p ^ (rrrCurveDeg b m B + 1))) → (Fin ℓ → Fin p) → Bool
  | 0, pt, claim => fun _ _ => decide (lde p B (S.valAt 0) pt = claim)
  | ℓ + 1, pt, claim => rrrCurveStepPred S ℓ (rrrCompPred S ℓ) pt claim

/-- Exact completeness (`= 1`) of `rrrCompPred` at every composition depth `ℓ`. -/
theorem rrrCompPred_completeness {p B b m depth : Nat} [Fact (Nat.Prime p)]
    (S : RRRCurveSystem p B b m depth) :
    ∀ (ℓ : Nat) (pt : Fin m → ZMod p),
      bellmanVal (p ^ (rrrCurveDeg b m B + 1)) p
        (Nat.pow_pos (Fact.out : Nat.Prime p).pos) ℓ
        (rrrCompPred S ℓ pt (lde p B (S.valAt ℓ) pt)) = 1
  | 0, pt => by
      simp only [rrrCompPred, decide_true]
      exact bellmanVal_const_true _ p (Nat.pow_pos (Fact.out : Nat.Prime p).pos)
        (Fact.out : Nat.Prime p).pos 0
  | ℓ + 1, pt => by
      have hp : 0 < p := (Fact.out : Nat.Prime p).pos
      have hM : 0 < p ^ (rrrCurveDeg b m B + 1) := Nat.pow_pos hp
      let gHonest := curveLDEPoly p B b (S.valAt ℓ) (S.childPts ℓ pt)
      have hdeg : gHonest.natDegree ≤ rrrCurveDeg b m B :=
        curveLDEPoly_natDegree_le p B b _ _
      have hdec : decodePoly p (rrrCurveDeg b m B) (encodePoly p (rrrCurveDeg b m B) gHonest) =
          gHonest :=
        decodePoly_encodePoly p (rrrCurveDeg b m B) gHonest hdeg
      have hcomb : S.combine ℓ pt (fun j => gHonest.eval (j.val : ZMod p)) =
          lde p B (S.valAt (ℓ + 1)) pt := by
        have hnode : (fun j : Fin b => gHonest.eval (j.val : ZMod p)) =
            (fun j : Fin b => lde p B (S.valAt ℓ) (S.childPts ℓ pt j)) := by
          funext j
          exact curveLDEPoly_eval_node S.b_le_p _ _ j
        rw [hnode, ← S.consistent ℓ pt]
      apply le_antisymm (bellmanVal_le_one _ _ hM hp _ _)
      refine le_bellmanVal_succ_of_msg _ p hM hp ℓ _ (encodePoly p (rrrCurveDeg b m B) gHonest) 1 ?_
      have hterm : ∀ c₀ : Fin p,
          bellmanVal (p ^ (rrrCurveDeg b m B + 1)) p hM ℓ
            (fun ms cs => rrrCompPred S (ℓ + 1) pt (lde p B (S.valAt (ℓ + 1)) pt)
              (Fin.cons (encodePoly p (rrrCurveDeg b m B) gHonest) ms) (Fin.cons c₀ cs)) = 1 := by
        intro c₀
        have hEq :
            (fun ms cs => rrrCompPred S (ℓ + 1) pt (lde p B (S.valAt (ℓ + 1)) pt)
              (Fin.cons (encodePoly p (rrrCurveDeg b m B) gHonest) ms) (Fin.cons c₀ cs)) =
            rrrCompPred S ℓ (curveMap p b (S.childPts ℓ pt) (coinToZMod c₀))
              (gHonest.eval (coinToZMod c₀)) := by
          funext ms cs
          dsimp only [rrrCompPred, rrrCurveStepPred]
          simp only [Fin.cons_zero, Fin.cons_succ, hdec, hdeg, hcomb, and_self, ↓reduceIte]
        rw [hEq]
        have hev : gHonest.eval (coinToZMod c₀) =
            lde p B (S.valAt ℓ) (curveMap p b (S.childPts ℓ pt) (coinToZMod c₀)) :=
          curveLDEPoly_eval p B b _ _ _
        rw [hev]
        exact rrrCompPred_completeness S ℓ _
      simp_rw [hterm]
      have hpq : (p : ℚ) ≠ 0 := by positivity
      simp [hpq]

/-- Unconditional Schwartz–Zippel soundness of `rrrCompPred`: any false claim at level `ℓ` is
accepted with probability at most `(ℓ * rrrCurveDeg b m B : ℚ) / p` across all adaptive provers. -/
theorem rrrCompPred_soundness {p B b m depth : Nat} [Fact (Nat.Prime p)]
    (S : RRRCurveSystem p B b m depth) :
    ∀ (ℓ : Nat) (pt : Fin m → ZMod p) (claim : ZMod p),
      claim ≠ lde p B (S.valAt ℓ) pt →
      bellmanVal (p ^ (rrrCurveDeg b m B + 1)) p
        (Nat.pow_pos (Fact.out : Nat.Prime p).pos) ℓ
        (rrrCompPred S ℓ pt claim) ≤
          ((ℓ * rrrCurveDeg b m B : Nat) : ℚ) / (p : ℚ)
  | 0, pt, claim, hne => by
      have hfalse : decide (lde p B (S.valAt 0) pt = claim) = false := by
        simp [hne.symm]
      simp only [rrrCompPred, hfalse]
      rw [bellmanVal_const_false]
      simp
  | ℓ + 1, pt, claim, hne => by
      have hp : 0 < p := (Fact.out : Nat.Prime p).pos
      have hM : 0 < p ^ (rrrCurveDeg b m B + 1) := Nat.pow_pos hp
      have hpq : (0 : ℚ) < (p : ℚ) := by positivity
      apply bellmanVal_succ_le _ p hM hp ℓ
      intro m₀
      let g := decodePoly p (rrrCurveDeg b m B) m₀
      let trueG := curveLDEPoly p B b (S.valAt ℓ) (S.childPts ℓ pt)
      have htrueDeg : trueG.natDegree ≤ rrrCurveDeg b m B :=
        curveLDEPoly_natDegree_le p B b _ _
      by_cases hchk : g.natDegree ≤ rrrCurveDeg b m B ∧
          S.combine ℓ pt (fun j => g.eval (j.val : ZMod p)) = claim
      · have hgNe : g ≠ trueG := by
          intro hEq
          apply hne
          rw [← hchk.2, hEq, S.consistent ℓ pt]
          congr 1
          funext j
          exact curveLDEPoly_eval_node S.b_le_p _ _ j
        let bad : Finset (ZMod p) :=
          Finset.univ.filter (fun α : ZMod p => g.eval α = trueG.eval α)
        have hbadCard : bad.card ≤ rrrCurveDeg b m B :=
          card_eval_eq_le_degree hgNe hchk.1 htrueDeg
        let tailBound : ℚ := ((ℓ * rrrCurveDeg b m B : Nat) : ℚ) / (p : ℚ)
        have hpoint : ∀ c₀ : Fin p,
            bellmanVal (p ^ (rrrCurveDeg b m B + 1)) p hM ℓ
              (fun ms cs => rrrCompPred S (ℓ + 1) pt claim (Fin.cons m₀ ms) (Fin.cons c₀ cs)) ≤
            (if coinToZMod c₀ ∈ bad then (1 : ℚ) else 0) + tailBound := by
          intro c₀
          have hEq :
              (fun ms cs => rrrCompPred S (ℓ + 1) pt claim (Fin.cons m₀ ms) (Fin.cons c₀ cs)) =
              rrrCompPred S ℓ (curveMap p b (S.childPts ℓ pt) (coinToZMod c₀))
                (g.eval (coinToZMod c₀)) := by
            funext ms cs
            dsimp only [rrrCompPred, rrrCurveStepPred]
            simp only [Fin.cons_zero, Fin.cons_succ]
            change (if g.natDegree ≤ rrrCurveDeg b m B ∧
                S.combine ℓ pt (fun j => g.eval (j.val : ZMod p)) = claim
              then rrrCompPred S ℓ (curveMap p b (S.childPts ℓ pt) (coinToZMod c₀))
                (g.eval (coinToZMod c₀)) ms cs
              else false) = _
            exact ite_eq_left_of_eq_true _ _ (eq_true hchk)
          rw [hEq]
          by_cases hmem : coinToZMod c₀ ∈ bad
          · simp only [hmem, ↓reduceIte]
            have h1 := bellmanVal_le_one (p ^ (rrrCurveDeg b m B + 1)) p hM hp ℓ
              (rrrCompPred S ℓ (curveMap p b (S.childPts ℓ pt) (coinToZMod c₀))
                (g.eval (coinToZMod c₀)))
            have htail : 0 ≤ tailBound := by unfold tailBound; positivity
            linarith
          · simp only [hmem, ↓reduceIte, zero_add]
            have hneChild : g.eval (coinToZMod c₀) ≠
                lde p B (S.valAt ℓ) (curveMap p b (S.childPts ℓ pt) (coinToZMod c₀)) := by
              intro heq
              apply hmem
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [heq]
              exact (curveLDEPoly_eval p B b _ _ _).symm
            exact rrrCompPred_soundness S ℓ _ _ hneChild
        have hsumLe :
            (∑ c₀ : Fin p,
              bellmanVal (p ^ (rrrCurveDeg b m B + 1)) p hM ℓ
                (fun ms cs => rrrCompPred S (ℓ + 1) pt claim
                  (Fin.cons m₀ ms) (Fin.cons c₀ cs))) ≤
            (rrrCurveDeg b m B : ℚ) + (p : ℚ) * tailBound := by
          calc
            _ ≤ ∑ c₀ : Fin p, ((if coinToZMod c₀ ∈ bad then (1 : ℚ) else 0) + tailBound) :=
              Finset.sum_le_sum (fun c₀ _ => hpoint c₀)
            _ = (∑ c₀ : Fin p, if coinToZMod c₀ ∈ bad then (1 : ℚ) else 0) + (p : ℚ) * tailBound := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
            _ = (bad.card : ℚ) + (p : ℚ) * tailBound := by
              congr 1
              change (∑ c₀ : Fin p, if coinEquivZMod p c₀ ∈ bad then (1 : ℚ) else 0) = (bad.card : ℚ)
              rw [Equiv.sum_comp (coinEquivZMod p) (fun α : ZMod p => if α ∈ bad then (1 : ℚ) else 0)]
              simp
            _ ≤ (rrrCurveDeg b m B : ℚ) + (p : ℚ) * tailBound := by
              have hbq : (bad.card : ℚ) ≤ (rrrCurveDeg b m B : ℚ) := by exact_mod_cast hbadCard
              linarith
        calc
          (∑ c₀ : Fin p,
            bellmanVal (p ^ (rrrCurveDeg b m B + 1)) p hM ℓ
              (fun ms cs => rrrCompPred S (ℓ + 1) pt claim
                (Fin.cons m₀ ms) (Fin.cons c₀ cs))) / (p : ℚ)
              ≤ ((rrrCurveDeg b m B : ℚ) + (p : ℚ) * tailBound) / (p : ℚ) :=
            div_le_div_of_nonneg_right hsumLe (le_of_lt hpq)
          _ = (rrrCurveDeg b m B : ℚ) / (p : ℚ) + tailBound := by
            rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hpq)]
          _ = (((ℓ + 1) * rrrCurveDeg b m B : Nat) : ℚ) / (p : ℚ) := by
            unfold tailBound
            rw [Nat.succ_mul, Nat.cast_add, add_div]
            ring
      · have hzero : ∀ c₀ : Fin p,
            bellmanVal (p ^ (rrrCurveDeg b m B + 1)) p hM ℓ
              (fun ms cs => rrrCompPred S (ℓ + 1) pt claim (Fin.cons m₀ ms) (Fin.cons c₀ cs)) = 0 := by
          intro c₀
          have hEq :
              (fun ms cs => rrrCompPred S (ℓ + 1) pt claim (Fin.cons m₀ ms) (Fin.cons c₀ cs)) =
              (fun _ _ => false) := by
            funext ms cs
            dsimp only [rrrCompPred, rrrCurveStepPred]
            simp only [Fin.cons_zero]
            change (if g.natDegree ≤ rrrCurveDeg b m B ∧
                S.combine ℓ pt (fun j => g.eval (j.val : ZMod p)) = claim
              then _ else false) = false
            simp only [hchk, ↓reduceIte]
          rw [hEq, bellmanVal_const_false]
        simp_rw [hzero]
        simp only [Finset.sum_const_zero, zero_div]
        positivity

/-- Declared verifier time budget for `rrrCompVerifier`: `depth` curve-folding steps of degree
`rrrCurveDeg b m B` plus leaf LDE evaluation over `B^m`. -/
def rrrVerifierTime (depth b m B p : Nat) : Nat :=
  (depth + 1) * (b + 1) * (rrrCurveDeg b m B + 1) * (B ^ m + 1) * (Nat.clog 2 p + 1)

/-- Declared verifier workspace budget (in bits) for `rrrCompVerifier`: stores `O(m)` field
elements of `⌈log₂ p⌉ + 1` bits plus the constant level counter. -/
def rrrVerifierSpace (depth m p : Nat) : Nat :=
  (3 * m + 4) * (Nat.clog 2 p + 1) + Nat.clog 2 (depth + 1)

/-- Concrete constant-round `PublicCoinVerifier` for any `RRRCurveSystem p B b m depth`: uses
exactly `depth` interactive rounds regardless of grid size `B ^ m` or simulated time `T`. -/
noncomputable def rrrCompVerifier {p B b m depth : Nat} [Fact (Nat.Prime p)]
    (S : RRRCurveSystem p B b m depth) (rootPt : Fin m → ZMod p) (targetClaim : ZMod p) :
    PublicCoinVerifier where
  rounds := depth
  msgCard := p ^ (rrrCurveDeg b m B + 1)
  coinCard := p
  msgCard_pos := Nat.pow_pos (Fact.out : Nat.Prime p).pos
  coinCard_pos := (Fact.out : Nat.Prime p).pos
  timeBound := rrrVerifierTime depth b m B p
  spaceBound := rrrVerifierSpace depth m p
  decideTranscript := rrrCompPred S depth rootPt targetClaim

/-- **Constant-Round `RRR` Completeness (`= 1`) and Soundness (`≤ depth * rrrCurveDeg / p`):**
When `lde p B (S.valAt depth) rootPt = targetClaim`, `optProverProb = 1` in `depth` rounds;
when `lde p B (S.valAt depth) rootPt ≠ targetClaim`, `optProverProb ≤ depth * rrrCurveDeg / p`
(at most `1 / 3` whenever `3 * depth * rrrCurveDeg b m B < p`). -/
theorem rrrCompVerifier_completeness_and_soundness {p B b m depth : Nat} [Fact (Nat.Prime p)]
    (S : RRRCurveSystem p B b m depth) (rootPt : Fin m → ZMod p) (targetClaim : ZMod p) :
    (rrrCompVerifier S rootPt targetClaim).rounds = depth ∧
    (lde p B (S.valAt depth) rootPt = targetClaim →
      optProverProb (rrrCompVerifier S rootPt targetClaim) = 1) ∧
    (lde p B (S.valAt depth) rootPt ≠ targetClaim →
      optProverProb (rrrCompVerifier S rootPt targetClaim) ≤
        ((depth * rrrCurveDeg b m B : Nat) : ℚ) / (p : ℚ)) ∧
    (3 * depth * rrrCurveDeg b m B < p →
      lde p B (S.valAt depth) rootPt ≠ targetClaim →
      optProverProb (rrrCompVerifier S rootPt targetClaim) ≤ 1 / 3) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro hacc
    unfold optProverProb rrrCompVerifier
    simp only
    rw [← hacc]
    exact rrrCompPred_completeness S depth rootPt
  · intro hrej
    unfold optProverProb rrrCompVerifier
    simp only
    exact rrrCompPred_soundness S depth rootPt targetClaim hrej.symm
  · intro hpBound hrej
    refine le_trans (by
      unfold optProverProb rrrCompVerifier
      simp only
      exact rrrCompPred_soundness S depth rootPt targetClaim hrej.symm) ?_
    have hp : (0 : ℚ) < (p : ℚ) := by have := (Fact.out : Nat.Prime p).pos; positivity
    rw [div_le_div_iff₀ hp (by norm_num)]
    have hnat : 3 * (depth * rrrCurveDeg b m B) ≤ p := by
      have hmul : 3 * (depth * rrrCurveDeg b m B) = 3 * depth * rrrCurveDeg b m B := by ring
      omega
    have hq : (3 : ℚ) * ((depth * rrrCurveDeg b m B : Nat) : ℚ) ≤ (p : ℚ) := by
      exact_mod_cast hnat
    linarith

/-- Partition of unity for 1D Lagrange basis polynomials over `ZMod p` (`1 ≤ B ≤ p`):
`∑ a : Fin B, lagrange1 p B a = 1` as polynomials of degree `< B`. -/
theorem sum_lagrange1_eq_one {p B : Nat} [Fact (Nat.Prime p)] (hB : 0 < B) (hBp : B ≤ p) :
    (∑ a : Fin B, lagrange1 p B a) = 1 := by
  let S : Polynomial (ZMod p) := ∑ a : Fin B, lagrange1 p B a
  by_contra hne
  have hSdeg : S.natDegree ≤ B - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => lagrange1_natDegree_le p B a
  have h1deg : (1 : Polynomial (ZMod p)).natDegree ≤ B - 1 := by simp
  have hcard : (Finset.univ.filter
      (fun α : ZMod p => S.eval α = (1 : Polynomial (ZMod p)).eval α)).card ≤ B - 1 :=
    card_eval_eq_le_degree hne hSdeg h1deg
  let emb : Fin B ↪ ZMod p :=
    { toFun := fun a : Fin B => (a.val : ZMod p)
      inj' := fun a b hab => by
        by_contra hneab
        exact natCast_ne_zmod_of_fin_ne hBp hneab hab }
  have hall : Finset.univ.map emb ⊆
      Finset.univ.filter (fun α : ZMod p => S.eval α = (1 : Polynomial (ZMod p)).eval α) := by
    intro α hα
    rw [Finset.mem_map] at hα
    obtain ⟨a, _, rfl⟩ := hα
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hemb : emb a = (a.val : ZMod p) := rfl
    rw [hemb]
    simp only [S, Polynomial.eval_finsetSum, Polynomial.eval_one]
    have hterm : ∀ r : Fin B, (lagrange1 p B r).eval (a.val : ZMod p) =
        if r = a then 1 else 0 := by
      intro r
      by_cases hra : r = a
      · subst hra; simp [lagrange1_eval_self hBp r]
      · simp [hra, lagrange1_eval_ne r a (Ne.symm hra)]
    simp_rw [hterm]
    simp
  have hle := Finset.card_le_card hall
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Overriding the coordinate `idx` of a point `w : Fin m → Fin B` summed over `j : Fin B` gives a
low-degree extension identity valid at EVERY off-grid point `pt : Fin m → ZMod p`:
`lde p B (fun w => ∑ j : Fin B, h (Function.update w idx j)) pt =
  ∑ j : Fin B, lde p B h (Function.update pt idx (j.val : ZMod p))`. -/
theorem lde_sum_update_eq {p B m : Nat} [Fact (Nat.Prime p)] (hB : 0 < B) (hBp : B ≤ p)
    (h : (Fin m → Fin B) → ZMod p) (idx : Fin m) (pt : Fin m → ZMod p) :
    lde p B (fun w => ∑ j : Fin B, h (Function.update w idx j)) pt =
      ∑ j : Fin B, lde p B h (Function.update pt idx (j.val : ZMod p)) := by
  unfold lde lagrangeGrid
  have hLsum : (∑ a : Fin B, (lagrange1 p B a).eval (pt idx)) = 1 := by
    have h1 := congrArg (Polynomial.eval (pt idx)) (sum_lagrange1_eq_one hB hBp)
    simpa [Polynomial.eval_finsetSum] using h1
  have hprod_split : ∀ (q : Fin m → ZMod p) (w : Fin m → Fin B),
      (∏ i : Fin m, (lagrange1 p B (w i)).eval (q i)) =
      (lagrange1 p B (w idx)).eval (q idx) *
        ∏ i ∈ Finset.univ.erase idx, (lagrange1 p B (w i)).eval (q i) :=
    fun q w => (Finset.mul_prod_erase Finset.univ
      (fun i => (lagrange1 p B (w i)).eval (q i)) (Finset.mem_univ idx)).symm
  have hupdate_eval : ∀ (j : Fin B) (w : Fin m → Fin B),
      (∏ i : Fin m, (lagrange1 p B (w i)).eval (Function.update pt idx (j.val : ZMod p) i)) =
      (if w idx = j then 1 else 0) *
        ∏ i ∈ Finset.univ.erase idx, (lagrange1 p B (w i)).eval (pt i) := by
    intro j w
    rw [hprod_split]
    simp only [Function.update_self]
    congr 1
    · by_cases hw : w idx = j
      · subst hw; simp [lagrange1_eval_self hBp (w idx)]
      · simp [hw, lagrange1_eval_ne (w idx) j (Ne.symm hw)]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
      simp [Function.update, hne]
  have hrhs :
      (∑ j : Fin B, ∑ w : Fin m → Fin B,
        (∏ i : Fin m, (lagrange1 p B (w i)).eval (Function.update pt idx (j.val : ZMod p) i)) *
          h w) =
      ∑ j : Fin B, ∑ w : Fin m → Fin B,
        (if w idx = j then 1 else 0) *
          ((∏ i ∈ Finset.univ.erase idx, (lagrange1 p B (w i)).eval (pt i)) * h w) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => ?_
    rw [hupdate_eval j w, mul_assoc]
  rw [hrhs]
  have hswap :
      (∑ j : Fin B, ∑ w : Fin m → Fin B,
        (if w idx = j then 1 else 0) *
          ((∏ i ∈ Finset.univ.erase idx, (lagrange1 p B (w i)).eval (pt i)) * h w)) =
      ∑ w : Fin m → Fin B,
        (∏ i ∈ Finset.univ.erase idx, (lagrange1 p B (w i)).eval (pt i)) * h w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hsingle : ∀ j : Fin B,
        (if w idx = j then (1 : ZMod p) else 0) *
          ((∏ i ∈ Finset.univ.erase idx, (lagrange1 p B (w i)).eval (pt i)) * h w) =
        if j = w idx then
          (∏ i ∈ Finset.univ.erase idx, (lagrange1 p B (w i)).eval (pt i)) * h w
        else 0 := by
      intro j
      by_cases hj : j = w idx
      · subst hj; simp
      · have hwj : w idx ≠ j := Ne.symm hj
        simp [hj, hwj]
    simp_rw [hsingle]
    simp
  rw [hswap]
  have hsplitGrid : ∀ (f' : (Fin m → Fin B) → ZMod p),
      (∑ w : Fin m → Fin B, (∏ i : Fin m, (lagrange1 p B (w i)).eval (pt i)) * f' w) =
      ∑ a : Fin B, (lagrange1 p B a).eval (pt idx) *
        ∑ v : {k : Fin m // k ≠ idx} → Fin B,
          (∏ k : {k : Fin m // k ≠ idx}, (lagrange1 p B (v k)).eval (pt k.1)) *
            f' (fun i => if h : i = idx then a else v ⟨i, h⟩) := by
    intro f'
    let e : (Fin m → Fin B) ≃ Fin B × ({k : Fin m // k ≠ idx} → Fin B) :=
      { toFun := fun w => (w idx, fun k => w k.1)
        invFun := fun p' i => if h : i = idx then p'.1 else p'.2 ⟨i, h⟩
        left_inv := fun w => by
          funext i
          by_cases h : i = idx
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨a, v⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk]) }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [e, Equiv.coe_fn_symm_mk]
    rw [hprod_split pt]
    simp only [↓reduceDIte]
    have hprodEq :
        (∏ i ∈ Finset.univ.erase idx,
          (lagrange1 p B (if h : i = idx then a else v ⟨i, h⟩)).eval (pt i)) =
        ∏ k : {k : Fin m // k ≠ idx}, (lagrange1 p B (v k)).eval (pt k.1) := by
      refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun k _ => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
        (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
    rw [hprodEq]
    ring
  have hlhs := hsplitGrid (fun w => ∑ j : Fin B, h (Function.update w idx j))
  have hindep : ∀ (a : Fin B) (v : {k : Fin m // k ≠ idx} → Fin B),
      (∑ j : Fin B, h (Function.update (fun i => if h' : i = idx then a else v ⟨i, h'⟩) idx j)) =
      ∑ j : Fin B, h (fun i => if h' : i = idx then j else v ⟨i, h'⟩) := by
    intro a v
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext i
    by_cases h' : i = idx
    · subst h'; simp
    · simp [Function.update, h']
  rw [hlhs]
  have hlhs2 :
      (∑ a : Fin B, (lagrange1 p B a).eval (pt idx) *
        ∑ v : {k : Fin m // k ≠ idx} → Fin B,
          (∏ k : {k : Fin m // k ≠ idx}, (lagrange1 p B (v k)).eval (pt k.1)) *
            ∑ j : Fin B, h (Function.update (fun i => if h' : i = idx then a else v ⟨i, h'⟩) idx j)) =
      (∑ a : Fin B, (lagrange1 p B a).eval (pt idx)) *
        (∑ v : {k : Fin m // k ≠ idx} → Fin B,
          (∏ k : {k : Fin m // k ≠ idx}, (lagrange1 p B (v k)).eval (pt k.1)) *
            ∑ j : Fin B, h (fun i => if h' : i = idx then j else v ⟨i, h'⟩)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hindep a v]
  rw [hlhs2, hLsum, one_mul]
  have hswap2 :
      (∑ v : {k : Fin m // k ≠ idx} → Fin B,
        (∏ k : {k : Fin m // k ≠ idx}, (lagrange1 p B (v k)).eval (pt k.1)) *
          ∑ j : Fin B, h (fun i => if h' : i = idx then j else v ⟨i, h'⟩)) =
      ∑ j : Fin B, ∑ v : {k : Fin m // k ≠ idx} → Fin B,
        (∏ k : {k : Fin m // k ≠ idx}, (lagrange1 p B (v k)).eval (pt k.1)) *
          h (fun i => if h' : i = idx then j else v ⟨i, h'⟩) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap2]
  have hback :
      (∑ j : Fin B, ∑ v : {k : Fin m // k ≠ idx} → Fin B,
        (∏ k : {k : Fin m // k ≠ idx}, (lagrange1 p B (v k)).eval (pt k.1)) *
          h (fun i => if h' : i = idx then j else v ⟨i, h'⟩)) =
      ∑ w : Fin m → Fin B,
        (∏ i ∈ Finset.univ.erase idx, (lagrange1 p B (w i)).eval (pt i)) * h w := by
    let e : (Fin m → Fin B) ≃ Fin B × ({k : Fin m // k ≠ idx} → Fin B) :=
      { toFun := fun w => (w idx, fun k => w k.1)
        invFun := fun p' i => if h : i = idx then p'.1 else p'.2 ⟨i, h⟩
        left_inv := fun w => by
          funext i
          by_cases h : i = idx
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨a, v⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk]) }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
    dsimp only [e, Equiv.coe_fn_symm_mk]
    have hprodEq :
        (∏ i ∈ Finset.univ.erase idx,
          (lagrange1 p B (if h : i = idx then j else v ⟨i, h⟩)).eval (pt i)) =
        ∏ k : {k : Fin m // k ≠ idx}, (lagrange1 p B (v k)).eval (pt k.1) := by
      refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun k _ => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
        (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
    rw [hprodEq]
  exact hback

/-- Recursive level values for the concrete `B ^ depth`-leaf `RRRCurveSystem` summing `leafVal`
across a constant-depth `depth` tree of branching factor `B` (`T = B ^ depth`). -/
def treeSumValAt {p B depth : Nat} (leafVal : (Fin depth → Fin B) → ZMod p) :
    Nat → (Fin depth → Fin B) → ZMod p
  | 0, u => leafVal u
  | ℓ + 1, u =>
      if hℓ : ℓ < depth then
        ∑ j : Fin B, treeSumValAt leafVal ℓ (Function.update u ⟨ℓ, hℓ⟩ j)
      else
        treeSumValAt leafVal ℓ u

/-- At level `depth`, `treeSumValAt` equals the global `B ^ depth`-leaf sum regardless of `u`. -/
theorem treeSumValAt_top {p B depth : Nat} (leafVal : (Fin depth → Fin B) → ZMod p) :
    ∀ (k : Nat), k ≤ depth → ∀ (u v : Fin depth → Fin B),
      (∀ i : Fin depth, k ≤ i.val → u i = v i) →
      treeSumValAt leafVal k u = treeSumValAt leafVal k v
  | 0, _, u, v, huv => by
      have heq : u = v := funext fun i => huv i (Nat.zero_le _)
      subst heq
      rfl
  | k + 1, hk, u, v, huv => by
      have hlt : k < depth := hk
      simp only [treeSumValAt, hlt, ↓reduceDIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      apply treeSumValAt_top leafVal k (Nat.le_of_lt hlt)
      intro i hi
      by_cases hik : i.val = k
      · have hieq : i = ⟨k, hlt⟩ := Fin.ext hik
        subst hieq
        simp
      · have hge : k + 1 ≤ i.val := by omega
        simp [Function.update, show i ≠ ⟨k, hlt⟩ from fun h => hik (congrArg Fin.val h), huv i hge]

/-- Explicit `B ^ depth`-leaf constant-round `RRRCurveSystem` instance witnessing `treeSumValAt`:
verifies any `B ^ depth`-sized sum over `(Fin depth → Fin B)` in `depth` rounds (`O(1)` when
`depth` is constant and `B = T^{1/depth}`). -/
noncomputable def bAryTreeSumSystem {p B depth : Nat} [Fact (Nat.Prime p)]
    (hB : 0 < B) (hBp : B ≤ p) (leafVal : (Fin depth → Fin B) → ZMod p) :
    RRRCurveSystem p B B depth depth where
  b_le_p := hBp
  valAt := treeSumValAt leafVal
  childPts := fun ℓ pt j =>
    if hℓ : ℓ < depth then Function.update pt ⟨ℓ, hℓ⟩ (j.val : ZMod p)
    else pt
  combine := fun ℓ _ vals =>
    if _hℓ : ℓ < depth then ∑ j : Fin B, vals j else vals ⟨0, hB⟩
  consistent := fun ℓ pt => by
    by_cases hℓ : ℓ < depth
    · simp only [treeSumValAt, hℓ, ↓reduceDIte]
      exact lde_sum_update_eq hB hBp (treeSumValAt leafVal ℓ) ⟨ℓ, hℓ⟩ pt
    · simp only [treeSumValAt, hℓ, ↓reduceDIte]

/-- Explicit `B ^ depth`-leaf sum verification via `bAryTreeSumSystem`: proves that summing
`leafVal` over all `B ^ depth` leaves admits an exact `depth`-round (`O(1)`) interactive proof
with completeness `= 1` and soundness `≤ depth * rrrCurveDeg B depth B / p`. -/
theorem bAryTreeSumSystem_eval_grid {p B depth : Nat} [Fact (Nat.Prime p)]
    (hB : 0 < B) (hBp : B ≤ p) (leafVal : (Fin depth → Fin B) → ZMod p)
    (u : Fin depth → Fin B) :
    (lde p B ((bAryTreeSumSystem hB hBp leafVal).valAt depth) (gridEmbed u) =
      treeSumValAt leafVal depth u) ∧
    (optProverProb (rrrCompVerifier (bAryTreeSumSystem hB hBp leafVal) (gridEmbed u)
      (treeSumValAt leafVal depth u)) = 1) ∧
    (∀ badClaim : ZMod p, badClaim ≠ treeSumValAt leafVal depth u →
      optProverProb (rrrCompVerifier (bAryTreeSumSystem hB hBp leafVal) (gridEmbed u) badClaim) ≤
        ((depth * rrrCurveDeg B depth B : Nat) : ℚ) / (p : ℚ)) := by
  have hl : lde p B ((bAryTreeSumSystem hB hBp leafVal).valAt depth) (gridEmbed u) =
      treeSumValAt leafVal depth u :=
    lde_eval_grid hBp (treeSumValAt leafVal depth) u
  have hcs := rrrCompVerifier_completeness_and_soundness (bAryTreeSumSystem hB hBp leafVal)
    (gridEmbed u) (treeSumValAt leafVal depth u)
  refine ⟨hl, hcs.2.1 hl, fun badClaim hne => ?_⟩
  have hcsBad := rrrCompVerifier_completeness_and_soundness (bAryTreeSumSystem hB hBp leafVal)
    (gridEmbed u) badClaim
  exact hcsBad.2.2.1 (hl.symm ▸ hne.symm)

/-- Bertrand prime selection for `RRR '16`: for all parameters `(depth, b, m, B)`, there exists a
prime `p ≥ max b B` with `3 * depth * rrrCurveDeg b m B < p` and `p ≤ 2 * max 2 ...`. -/
theorem exists_rrr_prime (depth b m B : Nat) :
    ∃ p : Nat, Nat.Prime p ∧
      b ≤ p ∧
      B ≤ p ∧
      3 * depth * rrrCurveDeg b m B < p ∧
      p ≤ 2 * max 2 (max (max b B) (3 * depth * rrrCurveDeg b m B)) := by
  let N := max 2 (max (max b B) (3 * depth * rrrCurveDeg b m B))
  have hNne : N ≠ 0 := by dsimp [N]; omega
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul N hNne
  refine ⟨p, hp, ?_, ?_, ?_, hle⟩
  · have hb : b ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
    omega
  · have hB : B ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
    omega
  · have hd : 3 * depth * rrrCurveDeg b m B ≤ N :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    omega

/-- Constant-round `PublicCoinIP_Perfect` embedding of any family of `RRRCurveSystem`s with
uniform constant composition depth `depth`: round complexity is strictly `depth` (`O(1)`),
independent of input length `n`, space `S(n)`, and time `T(n)`. -/
theorem rrr_constant_round_ip_perfect {L : BoolLang} {depth : Nat}
    (b m B : Nat → Nat)
    (sys : (n : Nat) → (Fin n → Bool) → (p : Nat) → [Fact (Nat.Prime p)] →
      RRRCurveSystem p (B n) (b n) (m n) depth)
    (rootPt : (n : Nat) → (Fin n → Bool) → (p : Nat) → Fin (m n) → ZMod p)
    (hSoundComplete : ∀ (n : Nat) (x : Fin n → Bool) (p : Nat) [Fact (Nat.Prime p)],
      lde p (B n) ((sys n x p).valAt depth) (rootPt n x p) = 1 ↔ L n x) :
    ∃ (p : Nat → Nat) (T_ip S_ip : Nat → Nat),
      (∀ n, Nat.Prime (p n) ∧
        3 * depth * rrrCurveDeg (b n) (m n) (B n) < p n ∧
        p n ≤ 2 * max 2 (max (max (b n) (B n)) (3 * depth * rrrCurveDeg (b n) (m n) (B n)))) ∧
      InPublicCoinIP_Perfect L T_ip S_ip (fun _ => depth) := by
  choose p hpPrime hpb hpB hpDeg hpUb using
    fun n => exists_rrr_prime depth (b n) (m n) (B n)
  let T_ip : Nat → Nat := fun n => rrrVerifierTime depth (b n) (m n) (B n) (p n)
  let S_ip : Nat → Nat := fun n => rrrVerifierSpace depth (m n) (p n)
  refine ⟨p, T_ip, S_ip, fun n => ⟨hpPrime n, hpDeg n, hpUb n⟩, ?_⟩
  let Vfam : PublicCoinIPFamily T_ip S_ip (fun _ => depth) :=
    { verifier := fun n x =>
        letI : Fact (Nat.Prime (p n)) := ⟨hpPrime n⟩
        rrrCompVerifier (sys n x (p n)) (rootPt n x (p n)) 1
      time_le := fun _ _ => le_rfl
      space_le := fun _ _ => le_rfl
      rounds_le := fun _ _ => le_rfl }
  refine ⟨Vfam, ?_, ?_⟩
  · intro n x hx
    have : Fact (Nat.Prime (p n)) := ⟨hpPrime n⟩
    have h1 := (hSoundComplete n x (p n)).mpr hx
    have hopt := (rrrCompVerifier_completeness_and_soundness (sys n x (p n))
      (rootPt n x (p n)) 1).2.1 h1
    change optProverProb (rrrCompVerifier (sys n x (p n)) (rootPt n x (p n)) 1) = 1 at hopt
    exact le_of_eq hopt.symm
  · intro n x hnx
    have : Fact (Nat.Prime (p n)) := ⟨hpPrime n⟩
    have hne : lde (p n) (B n) ((sys n x (p n)).valAt depth) (rootPt n x (p n)) ≠ 1 := by
      intro h1
      exact hnx ((hSoundComplete n x (p n)).mp h1)
    exact (rrrCompVerifier_completeness_and_soundness (sys n x (p n))
      (rootPt n x (p n)) 1).2.2.2 (hpDeg n) hne

/-! ## Section 4: `GKR` Round Comparison, `RRR` Space Guard, `CHKX '26` Regime & Witness -/

/-- Baseline `GKR` interactive proof round count `d · ⌈log₂ S⌉` for depth `d` and width `S`. -/
def gkrRounds (d S : Nat) : Nat := d * Nat.clog 2 S

/-- `RRR '16` composition round count `depth` (constant in circuit depth `d` and width `S`). -/
def rrrRounds (depth : Nat) : Nat := depth

/-- **`GKR` `Ω(d log S)` vs. `RRR '16` `O(1)` Round Separation (`rrr_beats_gkr_rounds`):**
For every fixed constant `RRR` round depth `depth`, once `GKR` depth `d` and space `S ≥ 2` satisfy
`depth < d * Nat.clog 2 S` (for instance `d = depth + 1`, `S ≥ 2`), `RRR '16` strictly beats `GKR`
in round complexity. -/
theorem rrr_beats_gkr_rounds (depth d S : Nat) (hS : 2 ≤ S) (hd : depth < d) :
    rrrRounds depth < gkrRounds d S := by
  have hclog : 1 ≤ Nat.clog 2 S := by
    by_contra h0
    have hz : Nat.clog 2 S = 0 := by omega
    have hle := Nat.le_pow_clog Nat.one_lt_two S
    rw [hz, pow_zero] at hle
    omega
  unfold rrrRounds gkrRounds
  calc
    depth < d := hd
    _ = d * 1 := (Nat.mul_one d).symm
    _ ≤ d * Nat.clog 2 S := Nat.mul_le_mul_left d hclog

/-- Verifier runtime envelope `Õ(n) + poly(S) · T^δ` for `RRR '16` parameterized by input size
`n`, space `S`, polynomial degree `k`, and time-fraction parameter `T_delta = T^δ`. -/
def rrrVerifierBudget (n S T_delta k : Nat) : Nat :=
  (n + 2) * (Nat.clog 2 (n + 2) + 1) + S ^ k * T_delta

/-- **`RRR '16` Mandatory `S ≤ n^σ` Space Guard (`rrr_space_threshold_guard`):**
1. When `S ≤ n^σ` (`S ^ k * T_delta ≤ n`), the `RRR '16` verifier remains `Õ(n)`.
2. Conversely, if space reaches `T^{1/k}` (i.e. `T ≤ S ^ k`) with `1 ≤ T_delta`, the `poly(S) · T^δ`
   verifier budget is at least `T`, losing sublinearity in `T`. Thus `RRR '16`'s sublinear-in-`T` /
   `Õ(n)` verifier guarantee genuinely requires `S ≤ n^σ` (`σ < 1`). -/
theorem rrr_space_threshold_guard (n S T T_delta k : Nat) :
    (S ^ k * T_delta ≤ n + 2 →
      rrrVerifierBudget n S T_delta k ≤ (n + 2) * (Nat.clog 2 (n + 2) + 2)) ∧
    (T ≤ S ^ k → 1 ≤ T_delta →
      T ≤ rrrVerifierBudget n S T_delta k) := by
  constructor
  · intro hsub
    unfold rrrVerifierBudget
    have hmul : (n + 2) * (Nat.clog 2 (n + 2) + 1) + (n + 2) =
        (n + 2) * (Nat.clog 2 (n + 2) + 2) := by ring
    omega
  · intro hS hTd
    unfold rrrVerifierBudget
    have h1 : S ^ k ≤ S ^ k * T_delta := Nat.le_mul_of_pos_right _ hTd
    omega

/-- Parameter specification for Chen–Hong–Kalai–Xi (`CHKX '26`, `ECCC:TR26-102` Rev #1):
simultaneous `DSPACE((n + 2)^a) ∩ DTIME((n + 2)^{c · logLen n})` admits a doubly-efficient
interactive proof with `poly(T)` prover and `poly(n)` verifier `(n + 2)^v`. -/
structure CHKX26RegimeSpec where
  -- Polynomial space exponent `a` (`S(n) ≤ (n + 2)^a`).
  spaceExp : Nat
  -- Quasipolynomial time coefficient `c` (`T(n) ≤ (n + 2)^{c * logLen n}`).
  timeLogCoeff : Nat
  -- Verifier polynomial exponent `v` (`verifierTime(n) ≤ (n + 2)^v`).
  verifierExp : Nat
  -- Prover polynomial exponent `pExp` (`proverTime(n) ≤ T(n)^pExp`).
  proverExp : Nat
  -- Nontrivial quasipolynomial time coefficient.
  hc_pos : 1 ≤ timeLogCoeff

/-- **`CHKX '26` Quasipolynomial-Time Polynomial-Space Advantage (`chkx26_beats_fixed_delta_rrr`):**
In the `DSPACE(poly) ∩ DTIME(n^{O(log n)})` regime (`T(n) = (n + 2)^{c · logLen n}`), any
fixed-`δ` (`δ = δ_num / δ_den > 0`) `RRR '16` verifier incurs `T(n)^δ = (n + 2)^{c · δ · logLen n}`,
which eventually strictly exceeds every fixed polynomial `(n + 2)^v` (`CHKX '26` verifier budget)! -/
theorem chkx26_beats_fixed_delta_rrr (R : CHKX26RegimeSpec) (δ_num δ_den : Nat)
    (hnum : 1 ≤ δ_num) (hden : 1 ≤ δ_den) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      (n + 2) ^ R.verifierExp <
        (n + 2) ^ (R.timeLogCoeff * δ_num * (Nat.clog 2 (n + 2) + 1) / δ_den) := by
  let E := R.verifierExp * δ_den + δ_den
  refine ⟨2 ^ E, fun n hn => ?_⟩
  have hlog : E ≤ Nat.clog 2 (n + 2) := by
    refine le_trans ?_ (Nat.clog_mono_right 2 (show 2 ^ E ≤ n + 2 by omega))
    rw [Nat.clog_pow 2 E Nat.one_lt_two]
  have hmul : R.verifierExp * δ_den + δ_den ≤ R.timeLogCoeff * δ_num * (Nat.clog 2 (n + 2) + 1) := by
    have hcoeff : 1 ≤ R.timeLogCoeff * δ_num := Nat.mul_pos R.hc_pos hnum
    have h1 : E ≤ 1 * (Nat.clog 2 (n + 2) + 1) := by omega
    have h2 : 1 * (Nat.clog 2 (n + 2) + 1) ≤ R.timeLogCoeff * δ_num * (Nat.clog 2 (n + 2) + 1) :=
      Nat.mul_le_mul_right _ hcoeff
    exact le_trans h1 h2
  have hexpLt : R.verifierExp < R.timeLogCoeff * δ_num * (Nat.clog 2 (n + 2) + 1) / δ_den := by
    rw [Nat.lt_div_iff_mul_lt hden]
    have hre : (R.verifierExp + 1) * δ_den = R.verifierExp * δ_den + δ_den := by ring
    omega
  exact Nat.pow_lt_pow_right (by omega) hexpLt

/-- Computable curve evaluation helper on `ZMod 23` for `b = 2` points `pt₀, pt₁` along parameter
`τ`: `pt₀ * (1 - τ) + pt₁ * τ`, matching `curveMap 23 2`. -/
def rrrLineZMod23 (pt₀ pt₁ τ : ZMod 23) : ZMod 23 :=
  pt₀ * (1 - τ) + pt₁ * τ

/-- **Choice-Free `decide` Witness (`rrr_concrete_witness_decide`):**
Kernel-checks without `Classical.choice` (`[propext, Quot.sound]`):
1. Concrete `RRR` parameters `(depth = 2, b = 2, m = 2, B = 2)` give `rrrCurveDeg 2 2 2 = 2`
   and `rrrRounds 2 = 2 < gkrRounds 10 1024 = 100`.
2. Prime `p = 23` satisfies the soundness threshold `3 * 2 * 2 = 12 < 23`.
3. Sublinear `S = 4, T_delta = 3, k = 2, n = 100` passes the `RRR` space guard (`4^2 * 3 = 48 ≤ 102`),
   whereas `S = 100, T = 1000` violates sublinearity (`1000 ≤ rrrVerifierBudget`).
4. Concrete `ZMod 23` curve polynomial `g(τ) = (5 * (1 - τ) + 11 * τ)^2` interpolates `(0 ↦ 25 ≡ 2)`
   and `(1 ↦ 121 ≡ 6)` mod `23`, while distinct degree-`2` polynomial `h(τ) = g(τ) + 3 * τ * (τ - 1)`
   agrees with `g` at **exactly `2` points** `{0, 1}` out of `23` (`2 / 23 < 1 / 3`). -/
theorem rrr_concrete_witness_decide :
    rrrCurveDeg 2 2 2 = 2 ∧
    rrrRounds 2 = 2 ∧
    gkrRounds 10 1024 = 100 ∧
    rrrRounds 2 < gkrRounds 10 1024 ∧
    3 * 2 * rrrCurveDeg 2 2 2 < 23 ∧
    4 ^ 2 * 3 ≤ 102 ∧
    rrrVerifierBudget 100 4 3 2 ≤ 102 * (Nat.clog 2 102 + 2) ∧
    1000 ≤ rrrVerifierBudget 100 100 1 2 ∧
    (rrrLineZMod23 5 11 0) ^ 2 = 2 ∧
    (rrrLineZMod23 5 11 1) ^ 2 = 6 ∧
    ((List.finRange 23).filter fun i : Fin 23 =>
      let τ : ZMod 23 := (i.val : ZMod 23)
      decide ((rrrLineZMod23 5 11 τ) ^ 2 + 3 * τ * (τ - 1) = (rrrLineZMod23 5 11 τ) ^ 2)).length =
      2 := by
  decide

/-- Companion `Finset (ZMod 23)` cardinality witness matching `rrr_concrete_witness_decide`. -/
theorem rrr_concrete_curve_finset_card :
    ((Finset.univ : Finset (ZMod 23)).filter fun τ : ZMod 23 =>
      (rrrLineZMod23 5 11 τ) ^ 2 + 3 * τ * (τ - 1) = (rrrLineZMod23 5 11 τ) ^ 2).card = 2 := by
  decide

end PNP.RRRConstantRoundSpaceIPCore
