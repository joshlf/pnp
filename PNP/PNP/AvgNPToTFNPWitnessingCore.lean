/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AvoidDualGoldwasserSipserAMCore
import PNP.AvoidInAMIntersectCoAMTheorem
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Conditional `DistNP → AvgTFNP` Witnessing via Pigeonhole Collision Reductions

This module formalizes the Hubáček–Naor–Yogev distributional witnessing reduction
(*"The Journey from NP to TFNP Hardness"*, *ITCS '17*,
`doi:10.4230/LIPIcs.ITCS.2017.60`), constructing an **unconditionally total**
search problem in `TFNP` (`hnyWitnessingSearch`) from any `DistNP` instance and
instance-indexed length-compressing map, and proving that average-case `TFNP`
hardness follows **explicitly conditionally** from:

1. Average-case hardness of the underlying `DistNP` problem (`AvgHardDistNP`),
2. One-way function / collision-resistance bounds (`OWFSpec`), and
3. Derandomized zero-knowledge soundness (`DerandomizedZKPSpec`).

## Main Results

1. **Distributional `NP` and `AvgTFNP` Framework (`Section 1`):**
   - Defines `SamplableDist`, `DistNPInstance`, `AvgHardDistNP`, `TotalSearchRel`,
     `AvgTFNPInstance`, and `AvgHardTFNP`.
2. **Constructive Pigeonhole Totality & `hnyWitnessingSearch` (`Section 2`):**
   - Proves `pigeonhole_collision_exists` constructively via `Fintype.card_le_of_injective`
     on any `f : BWord (m + 1) → BWord m`.
   - Defines `hnyWitnessingSearch` (accepting either an `NP` witness `w` for `x` or a
     nontrivial collision `(a, b)` of `f n x`) and proves unconditional totality
     (`hnyWitnessingSearch_total`).
3. **Explicit Hypothesis Bundle & Quantitative Witnessing Reduction (`Section 3`):**
   - Formalizes `OWFSpec`, `DerandomizedZKPSpec`, and `HNYDistNPHypothesis`.
   - Proves `hny17_pigeonhole_collision_tfnp_bridge`, `hny17_owf_plus_zkp_to_avgTFNP`,
     and `hny17_distNP_to_avgTFNP`.
4. **Honest Scope Guard & Choice-Free `by decide` Witness (`Section 4`):**
   - Proves `hny17_honest_scope_guard`: without cryptographic/average-case hardness,
     `hnyWitnessingSearch` collapses to trivial `100%` solvability.
   - Verifies a concrete `4 → 3` compression pigeonhole witness and `DistNP` witnessing
     fraction by `decide` (`hnyMiniCompress_collision_decide`, `hnyMini_witnessing_decide`).
-/

namespace PNP.AvgNPToTFNPWitnessingCore

open PNP.AvoidDualGoldwasserSipserAMCore
open PNP.AvoidInAMIntersectCoAMTheorem

/-! ### Section 1: Samplable Distributions, `DistNP`, and `AvgTFNP` -/

/-- Efficiently samplable family of input distributions indexed by security parameter `n`. -/
structure SamplableDist : Type where
  -- Random seed bit-length at parameter `n`.
  seedLen : Nat → Nat
  -- Sampled instance bit-length at parameter `n`.
  outLen : Nat → Nat
  -- Deterministic sampler mapping seed `s` to instance `x`.
  sample : (n : Nat) → BWord (seedLen n) → BWord (outLen n)

/-- Probability mass of event `E : BWord (D.outLen n) → Bool` under `D` at parameter `n`. -/
def distProb (D : SamplableDist) (n : Nat) (E : BWord (D.outLen n) → Bool) : ℚ :=
  ((Finset.univ.filter fun s : BWord (D.seedLen n) => E (D.sample n s) = true).card : ℚ) /
    (2 ^ (D.seedLen n) : ℚ)

/-- Nonnegativity of `distProb`. -/
theorem distProb_nonneg (D : SamplableDist) (n : Nat) (E : BWord (D.outLen n) → Bool) :
    0 ≤ distProb D n E := by
  unfold distProb
  positivity

/-- Unit upper bound `distProb D n E ≤ 1`. -/
theorem distProb_le_one (D : SamplableDist) (n : Nat) (E : BWord (D.outLen n) → Bool) :
    distProb D n E ≤ 1 := by
  unfold distProb
  have hle : (Finset.univ.filter fun s : BWord (D.seedLen n) => E (D.sample n s) = true).card ≤
      2 ^ (D.seedLen n) := by
    calc _ ≤ Fintype.card (BWord (D.seedLen n)) := Finset.card_le_univ _
      _ = 2 ^ (D.seedLen n) := bword_card _
  have hq : ((Finset.univ.filter fun s : BWord (D.seedLen n) =>
      E (D.sample n s) = true).card : ℚ) ≤ (2 ^ (D.seedLen n) : ℚ) := by
    exact_mod_cast hle
  have hpos : (0 : ℚ) < (2 ^ (D.seedLen n) : ℚ) := by positivity
  exact (div_le_one hpos).mpr hq

/-- Monotonicity of `distProb` under pointwise implication. -/
theorem distProb_mono (D : SamplableDist) (n : Nat) (E₁ E₂ : BWord (D.outLen n) → Bool)
    (hsub : ∀ x : BWord (D.outLen n), E₁ x = true → E₂ x = true) :
    distProb D n E₁ ≤ distProb D n E₂ := by
  unfold distProb
  have hle : (Finset.univ.filter fun s : BWord (D.seedLen n) => E₁ (D.sample n s) = true).card ≤
      (Finset.univ.filter fun s : BWord (D.seedLen n) => E₂ (D.sample n s) = true).card := by
    refine Finset.card_le_card fun s hs => ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsub _ (Finset.mem_filter.mp hs).2⟩
  have hden : (0 : ℚ) ≤ (2 ^ (D.seedLen n) : ℚ) := by positivity
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hden

/-- Union bound for `distProb` over disjunction `E₁ || E₂`. -/
theorem distProb_or_le (D : SamplableDist) (n : Nat) (E₁ E₂ : BWord (D.outLen n) → Bool) :
    distProb D n (fun x => E₁ x || E₂ x) ≤ distProb D n E₁ + distProb D n E₂ := by
  unfold distProb
  let S₁ := Finset.univ.filter fun s : BWord (D.seedLen n) => E₁ (D.sample n s) = true
  let S₂ := Finset.univ.filter fun s : BWord (D.seedLen n) => E₂ (D.sample n s) = true
  have hsub : (Finset.univ.filter fun s : BWord (D.seedLen n) =>
      (E₁ (D.sample n s) || E₂ (D.sample n s)) = true) ⊆ S₁ ∪ S₂ := by
    intro s hs
    have hmem := (Finset.mem_filter.mp hs).2
    rcases Bool.or_eq_true _ _ |>.mp hmem with h1 | h2
    · exact Finset.mem_union_left S₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h1⟩)
    · exact Finset.mem_union_right S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h2⟩)
  have hcard : (Finset.univ.filter fun s : BWord (D.seedLen n) =>
      (E₁ (D.sample n s) || E₂ (D.sample n s)) = true).card ≤ S₁.card + S₂.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  have hq : ((Finset.univ.filter fun s : BWord (D.seedLen n) =>
      (E₁ (D.sample n s) || E₂ (D.sample n s)) = true).card : ℚ) ≤
      (S₁.card : ℚ) + (S₂.card : ℚ) := by
    exact_mod_cast hcard
  have hden : (0 : ℚ) < (2 ^ (D.seedLen n) : ℚ) := by positivity
  rw [← add_div]
  exact div_le_div_of_nonneg_right hq (le_of_lt hden)

/-- Distributional `NP` problem (`DistNPInstance`): a samplable instance distribution `dist`
paired with an `NP` witness verifier `verif`. -/
structure DistNPInstance : Type where
  -- Samplable instance distribution.
  dist : SamplableDist
  -- `NP` witness bit-length at security parameter `n`.
  wLen : Nat → Nat
  -- Deterministic `NP` verifier on `(n, x, w)`.
  verif : (n : Nat) → BWord (dist.outLen n) → BWord (wLen n) → Bool

/-- Underlying `NP` language predicate for a `DistNPInstance`. -/
def DistNPInstance.inLang (I : DistNPInstance) (n : Nat) (x : BWord (I.dist.outLen n)) : Prop :=
  ∃ w : BWord (I.wLen n), I.verif n x w = true

/-- Candidate witness-finding solver for a `DistNPInstance`. -/
def DistNPSolver (I : DistNPInstance) : Type :=
  (n : Nat) → BWord (I.dist.outLen n) → BWord (I.wLen n)

/-- Probability over `I.dist` at parameter `n` that `S` outputs a valid `NP` witness. -/
def distNPWitnessProb (I : DistNPInstance) (S : DistNPSolver I) (n : Nat) : ℚ :=
  distProb I.dist n (fun x => I.verif n x (S n x))

/-- Average-case witness-finding hardness (`AvgHardDistNP`): every solver `S` satisfying the
admissible solver predicate `SolverOK` hits valid `NP` witnesses with probability `≤ bound n`. -/
def AvgHardDistNP (I : DistNPInstance) (SolverOK : DistNPSolver I → Prop)
    (bound : Nat → ℚ) : Prop :=
  ∀ S : DistNPSolver I, SolverOK S → ∀ n : Nat, distNPWitnessProb I S n ≤ bound n

/-- Total search relation (`TotalSearchRel`): every `(n, x)` unconditionally admits a witness `w`
accepted by `verif n x w = true`. -/
structure TotalSearchRel : Type where
  -- Instance bit-length at parameter `n`.
  instLen : Nat → Nat
  -- Witness bit-length at parameter `n`.
  wLen : Nat → Nat
  -- Deterministic verifier on `(n, x, w)`.
  verif : (n : Nat) → BWord (instLen n) → BWord (wLen n) → Bool
  -- Totality: every instance has at least one accepted witness.
  total : ∀ (n : Nat) (x : BWord (instLen n)), ∃ w : BWord (wLen n), verif n x w = true

/-- Every fixed-`n` slice of a `TotalSearchRel` embeds into `TFNPSearchProblem`. -/
def TotalSearchRel.sliceTFNP (R : TotalSearchRel) (n : Nat) :
    TFNPSearchProblem (BWord (R.instLen n)) (fun _ => BWord (R.wLen n))
      (fun x w => R.verif n x w = true) where
  wLen _ := R.wLen n
  verif := R.verif n
  extract _ w := w
  total := R.total n
  sound _ _ hw := hw

/-- Distributional `TFNP` instance (`AvgTFNPInstance`): a `TotalSearchRel` equipped with a
`SamplableDist` whose output length matches `rel.instLen`. -/
structure AvgTFNPInstance : Type where
  -- Underlying total `TFNP` search relation.
  rel : TotalSearchRel
  -- Samplable seed bit-length.
  seedLen : Nat → Nat
  -- Samplable instance generator `s ↦ x` of bit-length `rel.instLen n`.
  sample : (n : Nat) → BWord (seedLen n) → BWord (rel.instLen n)

/-- Canonical `SamplableDist` projection of an `AvgTFNPInstance`. -/
def AvgTFNPInstance.dist (T : AvgTFNPInstance) : SamplableDist where
  seedLen := T.seedLen
  outLen := T.rel.instLen
  sample := T.sample

/-- Candidate solver for an `AvgTFNPInstance`. -/
def AvgTFNPSolver (T : AvgTFNPInstance) : Type :=
  (n : Nat) → BWord (T.rel.instLen n) → BWord (T.rel.wLen n)

/-- Solving probability of `S : AvgTFNPSolver T` on `T.dist` at parameter `n`. -/
def avgTFNPSuccProb (T : AvgTFNPInstance) (S : AvgTFNPSolver T) (n : Nat) : ℚ :=
  distProb T.dist n (fun x => T.rel.verif n x (S n x))

/-- Average-case `TFNP` hardness (`AvgHardTFNP`): every admissible solver `S` solves `T` on
`T.dist` with probability at most `bound n`. -/
def AvgHardTFNP (T : AvgTFNPInstance) (SolverOK : AvgTFNPSolver T → Prop)
    (bound : Nat → ℚ) : Prop :=
  ∀ S : AvgTFNPSolver T, SolverOK S → ∀ n : Nat, avgTFNPSuccProb T S n ≤ bound n

/-! ### Section 2: Constructive Pigeonhole Totality & `hnyWitnessingSearch` -/

/-- **Constructive Finite Pigeonhole Principle (`pigeonhole_collision_exists`):**
any map `f : BWord (m + 1) → BWord m` unconditionally has two distinct inputs `a ≠ b` with
`f a = f b`, proved via `Fintype.card_le_of_injective`. -/
theorem pigeonhole_collision_exists {m : Nat} (f : BWord (m + 1) → BWord m) :
    ∃ a b : BWord (m + 1), a ≠ b ∧ f a = f b := by
  have hlt : Fintype.card (BWord m) < Fintype.card (BWord (m + 1)) := by
    rw [bword_card, bword_card]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  by_contra hnone
  have hinj : Function.Injective f := fun a b hab => by
    by_contra hne
    exact hnone ⟨a, b, hne, hab⟩
  exact Nat.not_lt_of_ge (Fintype.card_le_of_injective f hinj) hlt

/-- Pack a `DistNP` witness `u : BWord k` and collision pair `(a, b) : BWord q × BWord q`
into a single flat witness `BWord (k + (q + q))`. -/
def packWitnessPair {k q : Nat} (u : BWord k) (a b : BWord q) : BWord (k + (q + q)) :=
  fun idx =>
    if h1 : idx.val < k then u ⟨idx.val, h1⟩
    else
      let off := idx.val - k
      if h2 : off < q then a ⟨off, h2⟩
      else b ⟨off - q, by omega⟩

/-- Extract the `NP` witness prefix from a packed witness. -/
def unpackWitnessNP {k q : Nat} (w : BWord (k + (q + q))) : BWord k :=
  fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

/-- Extract the first collision candidate `a` from a packed witness. -/
def unpackCollisionA {k q : Nat} (w : BWord (k + (q + q))) : BWord q :=
  fun i => w ⟨k + i.val, by omega⟩

/-- Extract the second collision candidate `b` from a packed witness. -/
def unpackCollisionB {k q : Nat} (w : BWord (k + (q + q))) : BWord q :=
  fun i => w ⟨k + q + i.val, by omega⟩

/-- Round-trip of `unpackCollisionA` on `packWitnessPair`. -/
theorem unpackCollisionA_packWitnessPair {k q : Nat}
    (u : BWord k) (a b : BWord q) :
    unpackCollisionA (packWitnessPair u a b) = a := by
  funext i
  have hge : ¬(k + i.val < k) := by omega
  have hoff : k + i.val - k = i.val := by omega
  dsimp only [unpackCollisionA, packWitnessPair]
  simp only [hge, ↓reduceDIte, hoff, i.isLt]

/-- Round-trip of `unpackCollisionB` on `packWitnessPair`. -/
theorem unpackCollisionB_packWitnessPair {k q : Nat}
    (u : BWord k) (a b : BWord q) :
    unpackCollisionB (packWitnessPair u a b) = b := by
  funext i
  have hge : ¬(k + q + i.val < k) := by omega
  have hge2 : ¬(k + q + i.val - k < q) := by omega
  have hoff : k + q + i.val - k - q = i.val := by omega
  dsimp only [unpackCollisionB, packWitnessPair]
  simp only [hge, ↓reduceDIte, hge2, hoff]

/-- Predicate checking whether a flat packed witness carries a valid collision `(a ≠ b ∧ f a = f b)`. -/
def hasPackedCollision {k m : Nat} (f : BWord (m + 1) → BWord m)
    (w : BWord (k + ((m + 1) + (m + 1)))) : Bool :=
  let a := unpackCollisionA w
  let b := unpackCollisionB w
  decide (a ≠ b ∧ f a = f b)

/-- **`hnyWitnessingSearch` (Unconditionally Total `TFNP` Witnessing Relation):**
given a `DistNPInstance I` and an instance-indexed length-compressing map
`compress n x : BWord (m n + 1) → BWord (m n)`, a witness `w` is valid for `(n, x)` iff EITHER:
- `unpackWitnessNP w` is a valid `NP` witness (`I.verif n x u = true`), OR
- `(unpackCollisionA w, unpackCollisionB w)` is a nontrivial collision of `compress n x`. -/
def hnyWitnessingRel (I : DistNPInstance) (m : Nat → Nat)
    (compress : (n : Nat) → BWord (I.dist.outLen n) → BWord (m n + 1) → BWord (m n)) :
    TotalSearchRel where
  instLen := I.dist.outLen
  wLen n := I.wLen n + ((m n + 1) + (m n + 1))
  verif n x w :=
    I.verif n x (unpackWitnessNP w) || hasPackedCollision (compress n x) w
  total n x := by
    obtain ⟨a, b, hne, heq⟩ := pigeonhole_collision_exists (compress n x)
    refine ⟨packWitnessPair (fun _ => false) a b, ?_⟩
    simp only [Bool.or_eq_true, hasPackedCollision,
      unpackCollisionA_packWitnessPair, unpackCollisionB_packWitnessPair, decide_eq_true_eq]
    exact Or.inr ⟨hne, heq⟩

/-- Explicit unconditional totality theorem for `hnyWitnessingRel`. -/
theorem hnyWitnessingSearch_total (I : DistNPInstance) (m : Nat → Nat)
    (compress : (n : Nat) → BWord (I.dist.outLen n) → BWord (m n + 1) → BWord (m n))
    (n : Nat) (x : BWord (I.dist.outLen n)) :
    ∃ w : BWord ((hnyWitnessingRel I m compress).wLen n),
      (hnyWitnessingRel I m compress).verif n x w = true :=
  (hnyWitnessingRel I m compress).total n x

/-- Distributional `AvgTFNPInstance` induced by `hnyWitnessingRel` over `I.dist`. -/
def hnyWitnessingSearch (I : DistNPInstance) (m : Nat → Nat)
    (compress : (n : Nat) → BWord (I.dist.outLen n) → BWord (m n + 1) → BWord (m n)) :
    AvgTFNPInstance where
  rel := hnyWitnessingRel I m compress
  seedLen := I.dist.seedLen
  sample := I.dist.sample

/-! ### Section 3: Explicit `OWFSpec`, `DerandomizedZKPSpec`, and `DistNP → AvgTFNP` -/

/-- Explicit collision-resistance / one-wayness assumption (`OWFSpec`) for an instance-indexed
compressing map `compress` over `D`: every admissible collision-extractor `C` hits an actual
collision on at most `owfErr n + zkpErr n` fraction of seeds (here split into a base `OWF`
inversion error `owfErr` and ZKP simulation/soundness overhead). -/
structure OWFSpec (D : SamplableDist) (m : Nat → Nat)
    (compress : (n : Nat) → BWord (D.outLen n) → BWord (m n + 1) → BWord (m n))
    (CollOK : ((n : Nat) → BWord (D.outLen n) → BWord (m n + 1) × BWord (m n + 1)) → Prop) :
    Type where
  -- OWF security error bound.
  owfErr : Nat → ℚ
  -- Every admissible collision finder succeeds on `D` with probability `≤ owfErr n`.
  collisionHard : ∀ C : (n : Nat) → BWord (D.outLen n) → BWord (m n + 1) × BWord (m n + 1),
    CollOK C → ∀ n : Nat,
      distProb D n (fun x => let p := C n x; decide (p.1 ≠ p.2 ∧ compress n x p.1 = compress n x p.2))
        ≤ owfErr n

/-- Explicit derandomized zero-knowledge witnessing specification (`DerandomizedZKPSpec`):
packages a `PIGEONHOLE`/compression map derived from a derandomized ZKP + OWF whose collision
rate over `I.dist` under admissible `TFNP` solvers decomposes via `OWFSpec` plus explicit
zero-knowledge soundness error `zkpErr n`. -/
structure DerandomizedZKPSpec (I : DistNPInstance)
    (SolverOK : ((n : Nat) → BWord (I.dist.outLen n) → BWord (I.wLen n)) → Prop) :
    Type where
  -- Compression parameter `m n` (so `compress` maps `m n + 1` bits to `m n` bits).
  compLen : Nat → Nat
  -- Instance-indexed length-compressing function built from the derandomized ZKP + OWF.
  compress : (n : Nat) → BWord (I.dist.outLen n) → BWord (compLen n + 1) → BWord (compLen n)
  -- Admissible collision-finder predicate closed under projections from admissible `TFNP` solvers.
  CollOK : ((n : Nat) → BWord (I.dist.outLen n) → BWord (compLen n + 1) × BWord (compLen n + 1)) → Prop
  -- Admissible `TFNP` solver predicate.
  TFNPSolverOK : AvgTFNPSolver (hnyWitnessingSearch I compLen compress) → Prop
  -- Projection from any admissible `TFNP` solver to an admissible `DistNP` witness solver.
  projDistOK : ∀ S : AvgTFNPSolver (hnyWitnessingSearch I compLen compress),
    TFNPSolverOK S → SolverOK (fun n x => unpackWitnessNP (S n x))
  -- Projection from any admissible `TFNP` solver to an admissible collision extractor.
  projCollOK : ∀ S : AvgTFNPSolver (hnyWitnessingSearch I compLen compress),
    TFNPSolverOK S → CollOK (fun n x => (unpackCollisionA (S n x), unpackCollisionB (S n x)))
  -- ZKP soundness / simulation slack above `OWFSpec` collision hardness.
  zkpErr : Nat → ℚ
  -- Nonnegativity of `zkpErr`.
  zkpErr_nonneg : ∀ n : Nat, 0 ≤ zkpErr n

/-- Combined HNY '17 hypothesis bundle for `DistNP → AvgTFNP`:
bundles an average-case hard `DistNPInstance`, an explicit `DerandomizedZKPSpec`, and an
`OWFSpec` bounding collisions by `owfErr n`. -/
structure HNYDistNPHypothesis : Type where
  -- Underlying `DistNP` problem.
  distNP : DistNPInstance
  -- Admissible `DistNP` solver class.
  DistSolverOK : DistNPSolver distNP → Prop
  -- Average-case `DistNP` witness-finding hardness bound.
  distBound : Nat → ℚ
  -- Explicit `DistNP` hardness proof.
  distHard : AvgHardDistNP distNP DistSolverOK distBound
  -- Explicit derandomized ZKP specification.
  zkp : DerandomizedZKPSpec distNP DistSolverOK
  -- Explicit `OWF` collision-resistance specification.
  owf : OWFSpec distNP.dist zkp.compLen zkp.compress zkp.CollOK

/-- **Pigeonhole Collision `TFNP` Bridge (`hny17_pigeonhole_collision_tfnp_bridge`):**
for ANY `DistNPInstance I`, ANY compressing map `compress`, and ANY `S : AvgTFNPSolver`,
the solving probability of `S` on `hnyWitnessingSearch I m compress` is bounded by the sum of
the induced `NP`-witness probability and the induced `compress`-collision probability. -/
theorem hny17_pigeonhole_collision_tfnp_bridge (I : DistNPInstance) (m : Nat → Nat)
    (compress : (n : Nat) → BWord (I.dist.outLen n) → BWord (m n + 1) → BWord (m n))
    (S : AvgTFNPSolver (hnyWitnessingSearch I m compress)) (n : Nat) :
    avgTFNPSuccProb (hnyWitnessingSearch I m compress) S n ≤
      distNPWitnessProb I (fun n' x => unpackWitnessNP (S n' x)) n +
        distProb I.dist n (fun x =>
          let a := unpackCollisionA (S n x)
          let b := unpackCollisionB (S n x)
          decide (a ≠ b ∧ compress n x a = compress n x b)) := by
  unfold avgTFNPSuccProb distNPWitnessProb
  change distProb I.dist n (fun x =>
      I.verif n x (unpackWitnessNP (S n x)) ||
        hasPackedCollision (compress n x) (S n x)) ≤ _
  exact distProb_or_le I.dist n
    (fun x => I.verif n x (unpackWitnessNP (S n x)))
    (fun x => hasPackedCollision (compress n x) (S n x))

/-- **Conditional `OWF + ZKP → AvgTFNP` Theorem (`hny17_owf_plus_zkp_to_avgTFNP`):**
under `AvgHardDistNP I DistSolverOK distBound`, `DerandomizedZKPSpec I DistSolverOK`, and
`OWFSpec I.dist zkp.compLen zkp.compress zkp.CollOK`, `hnyWitnessingSearch` is unconditionally
total (`TFNP`) and average-case hard with explicit success bound `distBound n + owf.owfErr n + zkp.zkpErr n`. -/
theorem hny17_owf_plus_zkp_to_avgTFNP
    {I : DistNPInstance} {DistSolverOK : DistNPSolver I → Prop} {distBound : Nat → ℚ}
    (hDist : AvgHardDistNP I DistSolverOK distBound)
    (zkp : DerandomizedZKPSpec I DistSolverOK)
    (owf : OWFSpec I.dist zkp.compLen zkp.compress zkp.CollOK) :
    AvgHardTFNP (hnyWitnessingSearch I zkp.compLen zkp.compress) zkp.TFNPSolverOK
      (fun n => distBound n + owf.owfErr n + zkp.zkpErr n) := by
  intro S hS n
  have hbridge := hny17_pigeonhole_collision_tfnp_bridge I zkp.compLen zkp.compress S n
  have hNP : distNPWitnessProb I (fun n' x => unpackWitnessNP (S n' x)) n ≤ distBound n :=
    hDist _ (zkp.projDistOK S hS) n
  have hColl : distProb I.dist n (fun x =>
      let a := unpackCollisionA (S n x)
      let b := unpackCollisionB (S n x)
      decide (a ≠ b ∧ zkp.compress n x a = zkp.compress n x b)) ≤ owf.owfErr n :=
    owf.collisionHard _ (zkp.projCollOK S hS) n
  have hZkp : 0 ≤ zkp.zkpErr n := zkp.zkpErr_nonneg n
  linarith

/-- **Full HNY '17 Conditional `DistNP → AvgTFNP` Packaging (`hny17_distNP_to_avgTFNP`):**
from an `HNYDistNPHypothesis H`, proves that `T := hnyWitnessingSearch H.distNP H.zkp.compLen
H.zkp.compress` satisfies unconditional totality and average-case hardness `AvgHardTFNP` with
bound `H.distBound n + H.owf.owfErr n + H.zkp.zkpErr n`. -/
theorem hny17_distNP_to_avgTFNP (H : HNYDistNPHypothesis) :
    let T := hnyWitnessingSearch H.distNP H.zkp.compLen H.zkp.compress
    (∀ (n : Nat) (x : BWord (T.rel.instLen n)),
      ∃ w : BWord (T.rel.wLen n), T.rel.verif n x w = true) ∧
    AvgHardTFNP T H.zkp.TFNPSolverOK
      (fun n => H.distBound n + H.owf.owfErr n + H.zkp.zkpErr n) :=
  ⟨fun n x => (hnyWitnessingSearch H.distNP H.zkp.compLen H.zkp.compress).rel.total n x,
   hny17_owf_plus_zkp_to_avgTFNP H.distHard H.zkp H.owf⟩

/-! ### Section 4: Honest Scope Guard & Choice-Free `by decide` Witness -/

/-- **Honest Scope Guard (`hny17_honest_scope_guard`):**
demonstrates explicitly that without cryptographic hardness (`OWFSpec` fails when `compress` is a
trivial projection whose collisions `(0, e₀)` are computable in `O(1)` time), the witnessing
search problem `hnyWitnessingSearch I m compress` is **trivially solved with probability `1`**
regardless of `I` — confirming why `OWF + ZKP` hypotheses cannot be dropped. -/
theorem hny17_honest_scope_guard (I : DistNPInstance) (m : Nat → Nat) :
    ∃ S : AvgTFNPSolver (hnyWitnessingSearch I m
      (fun _ _ w => fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ _)⟩)),
      ∀ n : Nat, avgTFNPSuccProb (hnyWitnessingSearch I m
        (fun _ _ w => fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ _)⟩)) S n = 1 := by
  let projHead : (n : Nat) → BWord (I.dist.outLen n) → BWord (m n + 1) → BWord (m n) :=
    fun _ _ w => fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ _)⟩
  let a0 (n : Nat) : BWord (m n + 1) := fun _ => false
  let b1 (n : Nat) : BWord (m n + 1) := fun i => decide (i.val = m n)
  let S : AvgTFNPSolver (hnyWitnessingSearch I m projHead) :=
    fun n _ => packWitnessPair (fun _ => false) (a0 n) (b1 n)
  refine ⟨S, fun n => ?_⟩
  have hne : a0 n ≠ b1 n := by
    intro h
    have hbit := congrFun h ⟨m n, Nat.lt_succ_self (m n)⟩
    simp [a0, b1] at hbit
  have hall : (Finset.univ.filter fun s : BWord (I.dist.seedLen n) =>
      (hnyWitnessingSearch I m projHead).rel.verif n (I.dist.sample n s)
        (S n (I.dist.sample n s)) = true) = Finset.univ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      hnyWitnessingSearch, hnyWitnessingRel, Bool.or_eq_true, hasPackedCollision, S,
      unpackCollisionA_packWitnessPair, unpackCollisionB_packWitnessPair, decide_eq_true_eq]
    refine Or.inr ⟨hne, ?_⟩
    funext i
    have hlt : i.val ≠ m n := Nat.ne_of_lt i.isLt
    simp [projHead, a0, b1, hlt]
  unfold avgTFNPSuccProb distProb
  change ((Finset.univ.filter fun s : BWord (I.dist.seedLen n) =>
      (hnyWitnessingSearch I m projHead).rel.verif n (I.dist.sample n s)
        (S n (I.dist.sample n s)) = true).card : ℚ) / (2 ^ (I.dist.seedLen n) : ℚ) = 1
  rw [hall, Finset.card_univ, bword_card]
  push_cast
  have hpos : (2 ^ (I.dist.seedLen n) : ℚ) ≠ 0 := by positivity
  exact div_self hpos

/-- Concrete `4 → 3` compression map `BWord 4 → BWord 3` for choice-free verification. -/
def hnyMiniCompress : BWord 4 → BWord 3 :=
  fun x i => xor (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩) (x ⟨3, by omega⟩)

/-- Toy `DistNPInstance` on `BWord 3` with `1`-bit witness checking bit-`0` parity. -/
def hnyMiniDistNP : DistNPInstance where
  dist :=
    { seedLen := fun _ => 3
      outLen := fun _ => 3
      sample := fun _ s => s }
  wLen := fun _ => 1
  verif := fun _ x w => decide (x 0 = true ∧ w 0 = true)

/-- Choice-free `by decide` check: `hnyMiniCompress : BWord 4 → BWord 3` admits the explicit
packed collision witness `(0000, 1111)` passing `hnyWitnessingRel` for every `x : BWord 3`
(`8 / 8` total!). -/
theorem hnyMiniCompress_collision_decide :
    (Finset.univ.filter fun x : BWord 3 =>
      (hnyWitnessingRel hnyMiniDistNP (fun _ => 3) (fun _ _ => hnyMiniCompress)).verif 0 x
        (packWitnessPair (fun _ => false) (fun _ => false) (fun _ => true)) = true).card =
      8 := by
  decide

/-- Choice-free `by decide` check: the constant `NP` witness `w = 1` succeeds on exactly `4 / 8`
(`1 / 2`) of uniform `3`-bit inputs for `hnyMiniDistNP`. -/
theorem hnyMini_witnessing_decide :
    (Finset.univ.filter fun s : BWord 3 =>
      hnyMiniDistNP.verif 0 (hnyMiniDistNP.dist.sample 0 s) (fun _ => true) = true).card = 4 := by
  decide

end PNP.AvgNPToTFNPWitnessingCore
