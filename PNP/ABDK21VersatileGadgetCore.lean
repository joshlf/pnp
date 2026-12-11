/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.GoosPitassiCBSLiftingEngine
import PNP.RandomizedQueryAndCommCore

/-!
# ABDK21 Versatile Gadget `VER`, Universal Family `G_k`, & Inline `Lemma 11`

This module formalizes Section 3.1 (`Lemmas 10, 11, 12`) of Anurag Anshu, Shalev Ben-David, and
Srijita Kundu, *"On Query-To-Communication Lifting for Adversary Bounds"*, 36th Computational
Complexity Conference (*CCC 2021*), LIPIcs Vol. 200, Art. 30, pp. 30:1–30:39,
`https://doi.org/10.4230/LIPIcs.CCC.2021.30` (preprint `https://arxiv.org/abs/2012.03415`):

1. **The `4 × 4` Versatile Gadget `VER` (`Section 1`):**
   - Defines `ver4 : Fin 4 → Fin 4 → Bool` by `(x + y) mod 4 ∈ {2, 3}`, proving equivalence with
     `GoosPitassiCBSLiftingEngine.ver`, flippability `flipA4` (`x ↦ (x + 2) mod 4`), the exact
     `8`-element automorphism group `Aut(VER) ≤ Perm (Fin 4) × Perm (Fin 4)` acting transitively
     with `1`-element stabilizers on both `ver4⁻¹(false)` and `ver4⁻¹(true)`, and explicit
     `AND₂` (`{0, 1} × {0, 1}`) and `OR₂` (`{1, 2} × {1, 2}`) sub-function embeddings.
2. **General `VersatileGadget`, `Lemma 10`, & `Lemma 12` (`Section 2`):**
   - Defines `VersatileGadget X Y` with uniform fiber distributions `unifFiber`, proves the
     zero-communication shared-randomness sampler **`Lemma 10`** (`abdk21_lemma10_zero_comm_sampler`)
     generating `unifProdFiber G s` (on `0`-inputs) and `unifProdFiber G ŝ` (on `1`-inputs), and
     proves **`Lemma 12`** (`abdk21_lemma12_universal_family`): `G_k = Parity_k ∘ VER` is an
     infinite universal family of versatile gadgets embedding `IP_k` and every finite Boolean matrix.
3. **Inline Zero-Black-Box `Lemma 11` (`Section 3`):**
   - Proves the Hellinger triangle inequality (`hellinger_triangle_ineq`) from Cauchy–Schwarz and
     combines `Dinur23HellingerAndMissingElementCore` (`prop3_hellinger_le_mutualInfo2`,
     `prop4_hellinger_ge_of_out`, `prop5_hellinger_cut_and_paste`) with Cauchy–Schwarz over public
     randomness (`PubCoinProtocol 2 (Fin 4)`) to prove **`Lemma 11`** (`abdk21_lemma11_ver4`)
     without external black-boxes: every `δ`-error public-coin protocol for `ver4` has
     `IC(Π, μ₀), IC(Π, μ₁) ≥ (1 / 8) * (1 - 2 * √δ)` (`≥ 1 / 16` at `δ = 1 / 16`).
4. **Finite Conditional Mutual Information Calculus (`Section 4`, `condMI`):**
   - Defines `condMI` over finite projections on `ProbDist Ω`, proving fiber-sum characterization,
     symmetry, relabeling invariance (`condMI_congr_iff`), pushforward invariance, chain rule,
     conditional independence criteria (`condMI_prodProbDist_eq_zero`,
     `condMI_jointProbDist_eq_zero`), monotonicity (`condMI_add_cond`, `condMI_drop_cond`), and
     left data-processing inequality (`condMI_dpi_left`).
5. **Protocol Compilation & `k`-Fold Repetition Subadditivity (`Section 5`):**
   - Compiles `DetCommProtocol` trees (`cost ≤ C`) into `2 * C`-bit alternating
     `PrivCoinProtocol 2` (`detToPrivCoin`, `detDecode`), lifts `k`-fold independent repetitions
     to `repeatPubCoin`, proves `repeatPubCoin_evalOut_prob`, and proves information cost
     subadditivity `repeatPubCoin_pubInfoCost2_le`.
-/

namespace PNP.ABDK21VersatileGadgetCore

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.IK10MomentMethodChernoffCore (ProbDist probEvent probEvent_nonneg expect
  unifProbDist diracProbDist mapProbDist)
open PNP.KLNRSLDPtoSQEquivalenceCore (bindProbDist prodProbDist iidProbDist)
open PNP.BassilySmithShuffleSeparationCore (prodSeqProbDist)
open PNP.Dinur23HellingerAndMissingElementCore (fstMarginal sndMarginal swapProbDist jointProbDist
  condFst entropy2 entropy2_bits_le mutualInfo2 condMutualInfo2 mutualInfo2_nonneg mutualInfo2_swap
  mutualInfo2_le_entropy2_snd condMutualInfo2_nonneg hellingerSq hellinger hellingerSq_nonneg
  hellingerSq_symm hellingerSq_eq_one_sub hellinger_sq hellinger_symm binaryMixtureJoint
  prop3_hellinger_le_mutualInfo2 prop4_hellinger_ge_of_out PrivCoinProtocol PrivProtocolWithOut
  prop5_hellinger_cut_and_paste PubCoinProtocol mapProbDist_equiv_p mapProbDist_unif_equiv
  sum_mapProbDist_mul prodSeqProbDist_p_eq prodSeqProbDist_const_eq_iid probEvent_add_compl
  probEvent_mapProbDist privCoinProtocol_rect le_sndMarginal le_fstMarginal)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)

/-! ## Section 1: The `4 × 4` Versatile Gadget `VER`, `Aut(VER)`, & `AND₂`/`OR₂` Embeddings -/

section Ver4

/-- The `4 × 4` versatile gadget `VER : Fin 4 → Fin 4 → Bool` (`(x + y) mod 4 ∈ {2, 3}`). -/
def ver4 (x y : Fin 4) : Bool :=
  decide (2 ≤ (x.val + y.val) % 4)

/-- `ver4` agrees with `GoosPitassiCBSLiftingEngine.ver` under the natural `Fin 4 → ZMod 4` cast. -/
theorem ver4_eq_gp_ver (x y : Fin 4) :
    ver4 x y = PNP.GoosPitassiCBSLiftingEngine.ver (x.val : ZMod 4) (y.val : ZMod 4) := by
  revert x y
  decide

/-- Alice's local flipping operation on `Fin 4`: `x ↦ (x + 2) mod 4`. -/
def flipA4 (x : Fin 4) : Fin 4 :=
  ⟨(x.val + 2) % 4, Nat.mod_lt _ (by decide)⟩

/-- `flipA4` negates `ver4` unconditionally without Bob knowing or acting. -/
theorem ver4_flipA (x y : Fin 4) : ver4 (flipA4 x) y = !ver4 x y := by
  revert x y
  decide

/-- `flipA4` is an involution on `Fin 4`. -/
theorem flipA4_invol (x : Fin 4) : flipA4 (flipA4 x) = x := by
  revert x
  decide

/-- Alice's random self-reduction permutation `σ_A(b, u)(x) = ((1 - 2b)x + u) mod 4`. -/
def rsrA4 (s : Bool × Fin 4) (x : Fin 4) : Fin 4 :=
  if s.1 then ⟨(4 - x.val + s.2.val) % 4, Nat.mod_lt _ (by decide)⟩
  else ⟨(x.val + s.2.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Bob's random self-reduction permutation `σ_B(b, u)(y) = ((1 - 2b)y - u + b) mod 4`. -/
def rsrB4 (s : Bool × Fin 4) (y : Fin 4) : Fin 4 :=
  if s.1 then ⟨(4 - y.val + (4 - s.2.val) + 1) % 4, Nat.mod_lt _ (by decide)⟩
  else ⟨(y.val + (4 - s.2.val)) % 4, Nat.mod_lt _ (by decide)⟩

/-- Inverse of `rsrA4 s` on `Fin 4`. -/
def rsrA4Inv (s : Bool × Fin 4) (x : Fin 4) : Fin 4 :=
  if s.1 then ⟨(4 - x.val + s.2.val) % 4, Nat.mod_lt _ (by decide)⟩
  else ⟨(x.val + (4 - s.2.val)) % 4, Nat.mod_lt _ (by decide)⟩

/-- Inverse of `rsrB4 s` on `Fin 4`. -/
def rsrB4Inv (s : Bool × Fin 4) (y : Fin 4) : Fin 4 :=
  if s.1 then ⟨(4 - y.val + (4 - s.2.val) + 1) % 4, Nat.mod_lt _ (by decide)⟩
  else ⟨(y.val + s.2.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- `rsrA4 s` as a permutation in `Equiv.Perm (Fin 4)`. -/
def rsrPermA4 (s : Bool × Fin 4) : Equiv.Perm (Fin 4) where
  toFun := rsrA4 s
  invFun := rsrA4Inv s
  left_inv := by intro x; revert s x; decide
  right_inv := by intro x; revert s x; decide

/-- `rsrB4 s` as a permutation in `Equiv.Perm (Fin 4)`. -/
def rsrPermB4 (s : Bool × Fin 4) : Equiv.Perm (Fin 4) where
  toFun := rsrB4 s
  invFun := rsrB4Inv s
  left_inv := by intro y; revert s y; decide
  right_inv := by intro y; revert s y; decide

/-- Every automorphism seed `s : Bool × Fin 4` preserves `ver4` (`Aut(VER)` action). -/
theorem ver4_rsr (s : Bool × Fin 4) (x y : Fin 4) :
    ver4 (rsrA4 s x) (rsrB4 s y) = ver4 x y := by
  revert s x y
  decide

/-- Exact transitive `1`-element orbit stabilizer on both `ver4⁻¹(false)` and `ver4⁻¹(true)`:
every target pair `(x', y')` with `ver4 x' y' = ver4 x y` is hit by a unique seed `s`. -/
theorem rsr4_exists_unique (x y x' y' : Fin 4) (h : ver4 x' y' = ver4 x y) :
    ∃ s : Bool × Fin 4, (rsrA4 s x = x' ∧ rsrB4 s y = y') ∧
      ∀ s' : Bool × Fin 4, rsrA4 s' x = x' → rsrB4 s' y = y' → s' = s := by
  revert x y x' y' h
  decide

/-- The map `s ↦ (rsrPermA4 s, rsrPermB4 s)` embeds `Bool × Fin 4` injectively into
`Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)`. -/
theorem rsr4_seed_injective :
    Function.Injective (fun s : Bool × Fin 4 => (rsrPermA4 s, rsrPermB4 s)) := by
  intro s₁ s₂ h
  have h0 : rsrA4 s₁ 0 = rsrA4 s₂ 0 := congrArg (fun p => p.1 0) h
  have h1 : rsrA4 s₁ 1 = rsrA4 s₂ 1 := congrArg (fun p => p.1 1) h
  revert s₁ s₂ h0 h1
  decide

/-- The `8`-element `Aut(VER)` family is closed under composition in
`Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)`. -/
theorem autVER_comp_closed (s₁ s₂ : Bool × Fin 4) :
    ∃ s₃ : Bool × Fin 4,
      rsrPermA4 s₁ * rsrPermA4 s₂ = rsrPermA4 s₃ ∧
      rsrPermB4 s₁ * rsrPermB4 s₂ = rsrPermB4 s₃ := by
  have h : ∃ s₃ : Bool × Fin 4,
      (∀ x : Fin 4, rsrA4 s₁ (rsrA4 s₂ x) = rsrA4 s₃ x) ∧
      (∀ y : Fin 4, rsrB4 s₁ (rsrB4 s₂ y) = rsrB4 s₃ y) := by
    revert s₁ s₂
    decide
  obtain ⟨s₃, hA, hB⟩ := h
  exact ⟨s₃, Equiv.ext hA, Equiv.ext hB⟩

/-- Exactly `8` input pairs evaluate `ver4` to `false`, and `8` evaluate `ver4` to `true`. -/
theorem ver4_fiber_card (b : Bool) :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 => ver4 p.1 p.2 = b).card = 8 := by
  cases b <;> decide

/-- `AND₂` embedding inside `ver4` on `{0, 1} × {0, 1}`: `a ↦ a.toNat`, `b ↦ b.toNat`. -/
def andEmbed4 (b : Bool) : Fin 4 :=
  if b then 1 else 0

/-- `ver4` restricts to `AND₂` on `{0, 1} × {0, 1}`. -/
theorem ver4_andEmbed (a b : Bool) : ver4 (andEmbed4 a) (andEmbed4 b) = (a && b) := by
  cases a <;> cases b <;> decide

/-- `OR₂` embedding inside `ver4` on `{1, 2} × {1, 2}` (`false ↦ 2`, `true ↦ 1`). -/
def orEmbed4 (b : Bool) : Fin 4 :=
  if b then 1 else 2

/-- `ver4` restricts to `OR₂` on `{1, 2} × {1, 2}`. -/
theorem ver4_orEmbed (a b : Bool) : ver4 (orEmbed4 a) (orEmbed4 b) = (a || b) := by
  cases a <;> cases b <;> decide

end Ver4

/-! ## Section 2: General `VersatileGadget`, `Lemma 10`, & `Lemma 12` -/

section VersatileAndLemmas10And12

/-- Uniform probability distribution over the `b`-fiber `G⁻¹(b)` inside `X × Y`, given a
nonempty witness of `G⁻¹(b)`. -/
noncomputable def unifFiber {X Y : Type} [Fintype X] [Fintype Y]
    (G : X → Y → Bool) (b : Bool)
    (hne : (Finset.univ.filter fun p : X × Y => G p.1 p.2 = b).Nonempty) :
    ProbDist (X × Y) := by
  classical
  let fib := Finset.univ.filter fun p : X × Y => G p.1 p.2 = b
  have hpos : (0 : ℝ) < (fib.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  exact
    { p := fun p => if G p.1 p.2 = b then (fib.card : ℝ)⁻¹ else 0
      nonneg := fun p => by split_ifs <;> positivity
      sum_one := by
        rw [← Finset.sum_filter]
        change ∑ _p ∈ fib, (fib.card : ℝ)⁻¹ = 1
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne'] }

/-- Explicit fiber probability mass under `unifFiber`. -/
theorem unifFiber_p {X Y : Type} [Fintype X] [Fintype Y]
    (G : X → Y → Bool) (b : Bool)
    (hne : (Finset.univ.filter fun p : X × Y => G p.1 p.2 = b).Nonempty) (p : X × Y) :
    (unifFiber G b hne).p p =
      if G p.1 p.2 = b then
        ((Finset.univ.filter fun q : X × Y => G q.1 q.2 = b).card : ℝ)⁻¹
      else 0 := by
  classical
  rfl

/-- Product distribution `μ_s = μ_{s₁} ⊗ ... ⊗ μ_{s_m}` over `(Fin m → X) × (Fin m → Y)` where
each coordinate `(X_i, Y_i)` is independently uniform in `G⁻¹(s_i)`. -/
noncomputable def unifProdFiber {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (G : X → Y → Bool)
    (hne : ∀ b : Bool, (Finset.univ.filter fun p : X × Y => G p.1 p.2 = b).Nonempty)
    {m : Nat} (s : Assignment m) : ProbDist ((Fin m → X) × (Fin m → Y)) :=
  mapProbDist (fun ps : Fin m → X × Y => (fun i => (ps i).1, fun i => (ps i).2))
    (prodSeqProbDist (X × Y) m fun i => unifFiber G (s i) (hne (s i)))

/-- Equivalence between `Fin m → X × Y` and `(Fin m → X) × (Fin m → Y)`. -/
def piProdEquiv (X Y : Type) (m : Nat) : (Fin m → X × Y) ≃ (Fin m → X) × (Fin m → Y) where
  toFun ps := (fun i => (ps i).1, fun i => (ps i).2)
  invFun xy i := (xy.1 i, xy.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit point mass of `unifProdFiber G hne s`. -/
theorem unifProdFiber_p {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (G : X → Y → Bool)
    (hne : ∀ b : Bool, (Finset.univ.filter fun p : X × Y => G p.1 p.2 = b).Nonempty)
    {m : Nat} (s : Assignment m) (x : Fin m → X) (y : Fin m → Y) :
    (unifProdFiber G hne s).p (x, y) = ∏ i : Fin m, (unifFiber G (s i) (hne (s i))).p (x i, y i) := by
  unfold unifProdFiber
  change (mapProbDist (piProdEquiv X Y m) _).p (x, y) = _
  rw [mapProbDist_equiv_p (piProdEquiv X Y m), prodSeqProbDist_p_eq]
  rfl

/-- A **versatile communication gadget** (`ABDK21` Section 3.1): finite nonempty domains `X, Y`,
Boolean function `G : X → Y → Bool`, Alice-side flip `flipA`, bijection-valued random
self-reduction `(rsrA, rsrB)` over a finite seed distribution `seedDist` producing the exact
uniform distribution on `G⁻¹(G x y)`, and embedded `AND₂` / `OR₂` subfunctions. -/
structure VersatileGadget (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] where
  -- Underlying communication gadget.
  G : X → Y → Bool
  -- Nonempty fibers `G⁻¹(false)` and `G⁻¹(true)`.
  fiberNonempty : ∀ b : Bool, (Finset.univ.filter fun p : X × Y => G p.1 p.2 = b).Nonempty
  -- Alice-side local flipping involution / map negating `G`.
  flipA : X → X
  -- Flipping `x` negates `G x y` for every `y`.
  G_flipA : ∀ x y, G (flipA x) y = !G x y
  -- `flipA` is a bijection on `X`.
  flipA_bij : Function.Bijective flipA
  -- Shared seed space for random self-reduction.
  Seed : Type
  -- Fintype witness for `Seed`.
  [seedFintype : Fintype Seed]
  -- Nonemptiness witness for `Seed`.
  [seedNonempty : Nonempty Seed]
  -- Shared seed distribution.
  seedDist : ProbDist Seed
  -- Alice's random self-reduction permutation per seed.
  rsrA : Seed → X → X
  -- Bob's random self-reduction permutation per seed.
  rsrB : Seed → Y → Y
  -- Every seed induces a bijection on `X`.
  rsrA_bij : ∀ s, Function.Bijective (rsrA s)
  -- Every seed induces a bijection on `Y`.
  rsrB_bij : ∀ s, Function.Bijective (rsrB s)
  -- Random self-reduction preserves `G`.
  G_rsr : ∀ s x y, G (rsrA s x) (rsrB s y) = G x y
  -- Random self-reduction samples `G⁻¹(G x y)` uniformly for every `(x, y)`.
  rsr_uniform : ∀ x y,
    mapProbDist (fun s => (rsrA s x, rsrB s y)) seedDist =
      unifFiber G (G x y) (fiberNonempty (G x y))
  -- `AND₂` embedding maps.
  andA : Bool → X
  andB : Bool → Y
  -- `G` restricts to `AND₂`.
  G_and : ∀ a b : Bool, G (andA a) (andB b) = (a && b)
  -- `OR₂` embedding maps.
  orA : Bool → X
  orB : Bool → Y
  -- `G` restricts to `OR₂`.
  G_or : ∀ a b : Bool, G (orA a) (orB b) = (a || b)

attribute [instance] VersatileGadget.seedFintype VersatileGadget.seedNonempty

/-- Both `ver4⁻¹(false)` and `ver4⁻¹(true)` are nonempty. -/
theorem ver4_fiber_nonempty (b : Bool) :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 => ver4 p.1 p.2 = b).Nonempty := by
  have hc : (Finset.univ.filter fun p : Fin 4 × Fin 4 => ver4 p.1 p.2 = b).card = 8 :=
    ver4_fiber_card b
  exact Finset.card_pos.mp (by omega)

/-- `ver4` packaged as a `VersatileGadget (Fin 4) (Fin 4)`. -/
noncomputable def ver4Gadget : VersatileGadget (Fin 4) (Fin 4) where
  G := ver4
  fiberNonempty := ver4_fiber_nonempty
  flipA := flipA4
  G_flipA := ver4_flipA
  flipA_bij := by
    refine ⟨fun x₁ x₂ h => ?_, fun x => ⟨flipA4 x, flipA4_invol x⟩⟩
    calc x₁ = flipA4 (flipA4 x₁) := (flipA4_invol x₁).symm
      _ = flipA4 (flipA4 x₂) := congrArg flipA4 h
      _ = x₂ := flipA4_invol x₂
  Seed := Bool × Fin 4
  seedDist := unifProbDist (Bool × Fin 4)
  rsrA := rsrA4
  rsrB := rsrB4
  rsrA_bij s := (rsrPermA4 s).bijective
  rsrB_bij s := (rsrPermB4 s).bijective
  G_rsr := ver4_rsr
  rsr_uniform x y := by
    ext ⟨x', y'⟩
    rw [unifFiber_p]
    unfold mapProbDist unifProbDist
    dsimp only
    by_cases h : ver4 x' y' = ver4 x y
    · simp only [h, ↓reduceIte, ver4_fiber_card]
      obtain ⟨s₀, ⟨hs₀A, hs₀B⟩, huniq⟩ := rsr4_exists_unique x y x' y' h
      rw [Finset.sum_eq_single s₀]
      · simp [hs₀A, hs₀B]
      · intro s _ hne
        have hns : ¬ (rsrA4 s x = x' ∧ rsrB4 s y = y') := fun hs => hne (huniq s hs.1 hs.2)
        have hnp : (rsrA4 s x, rsrB4 s y) ≠ (x', y') := fun hp =>
          hns ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
        simp [hnp]
      · intro hm; exact absurd (Finset.mem_univ s₀) hm
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hne : (rsrA4 s x, rsrB4 s y) ≠ (x', y') := fun hp => by
        have hv := ver4_rsr s x y
        have h1 : rsrA4 s x = x' := congrArg Prod.fst hp
        have h2 : rsrB4 s y = y' := congrArg Prod.snd hp
        rw [h1, h2] at hv
        exact h hv
      simp [hne]
  andA := andEmbed4
  andB := andEmbed4
  G_and := ver4_andEmbed
  orA := orEmbed4
  orB := orEmbed4
  G_or := ver4_orEmbed

/-- Alice's zero-communication `Lemma 10` map for `s : Assignment m`: apply `rsrA (r_i)` and flip
at coordinates where `s i = true`. -/
def lemma10A {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (V : VersatileGadget X Y)
    {m : Nat} (s : Assignment m) (a : X) (r : Fin m → V.Seed) : Fin m → X :=
  fun i => if s i then V.flipA (V.rsrA (r i) a) else V.rsrA (r i) a

/-- Bob's zero-communication `Lemma 10` map: apply `rsrB (r_i)` at every coordinate `i`. -/
def lemma10B {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (V : VersatileGadget X Y)
    (m : Nat) (b : Y) (r : Fin m → V.Seed) : Fin m → Y :=
  fun i => V.rsrB (r i) b

/-- Single-coordinate `Lemma 10` distribution identity: flipping Alice's output preserves uniform
distributions over complementary fibers. -/
theorem map_flipA_unifFiber {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (V : VersatileGadget X Y) (b : Bool) :
    mapProbDist (fun p : X × Y => (V.flipA p.1, p.2))
      (unifFiber V.G b (V.fiberNonempty b)) =
      unifFiber V.G (!b) (V.fiberNonempty (!b)) := by
  let e : X × Y ≃ X × Y :=
    { toFun := fun p => (V.flipA p.1, p.2)
      invFun := fun p => (Function.surjInv V.flipA_bij.2 p.1, p.2)
      left_inv := fun ⟨x, y⟩ => Prod.ext
        (V.flipA_bij.1 (Function.surjInv_eq V.flipA_bij.2 (V.flipA x))) rfl
      right_inv := fun ⟨x, y⟩ => Prod.ext (Function.surjInv_eq V.flipA_bij.2 x) rfl }
  have he_iff : ∀ p : X × Y, V.G (e.symm p).1 (e.symm p).2 = b ↔ V.G p.1 p.2 = !b := by
    intro ⟨x, y⟩
    have hx : V.flipA (Function.surjInv V.flipA_bij.2 x) = x := Function.surjInv_eq V.flipA_bij.2 x
    have hG := V.G_flipA (Function.surjInv V.flipA_bij.2 x) y
    rw [hx] at hG
    cases hb : b <;> cases hxy : V.G (e.symm (x, y)).1 (e.symm (x, y)).2 <;>
      simp_all [e]
  have hcard : (Finset.univ.filter fun p : X × Y => V.G p.1 p.2 = b).card =
      (Finset.univ.filter fun p : X × Y => V.G p.1 p.2 = !b).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp [e, V.G_flipA, hp]
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he_iff q).mpr hq⟩,
        e.apply_symm_apply q⟩
  ext p
  change (mapProbDist e (unifFiber V.G b (V.fiberNonempty b))).p p =
    (unifFiber V.G (!b) (V.fiberNonempty (!b))).p p
  rw [mapProbDist_equiv_p e, unifFiber_p, unifFiber_p, hcard]
  simp only [he_iff p]

/-- **`Lemma 10` (`abdk21_lemma10_zero_comm_sampler`):** using shared randomness
`r ∼ V.seedDist^{⊗ m}` with **zero communication**, Alice and Bob map `(a, b)` to
`((lemma10A V s a r), (lemma10B V m b r))` distributed uniformly over `G⁻¹(s)` when `G a b = false`,
and uniformly over `G⁻¹(s ⊕ 1^m)` when `G a b = true`. -/
theorem abdk21_lemma10_zero_comm_sampler {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (V : VersatileGadget X Y) {m : Nat} (s : Assignment m) (a : X) (b : Y) :
    mapProbDist (fun r : Fin m → V.Seed => (lemma10A V s a r, lemma10B V m b r))
      (iidProbDist V.Seed m V.seedDist) =
      unifProdFiber V.G V.fiberNonempty
        (fun i => if V.G a b then !s i else s i) := by
  have hcomp_map : ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ]
      [DecidableEq β] [DecidableEq γ] (g : β → γ) (f : α → β) (D : ProbDist α),
      mapProbDist (g ∘ f) D = mapProbDist g (mapProbDist f D) := by
    intro α β γ _ _ _ _ _ g f D
    ext c
    unfold mapProbDist
    dsimp only [Function.comp_apply]
    calc ∑ a : α, (if g (f a) = c then D.p a else 0)
        = ∑ a : α, ∑ b : β, (if f a = b then (if g b = c then D.p a else 0) else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp
      _ = ∑ b : β, ∑ a : α, (if f a = b then (if g b = c then D.p a else 0) else 0) :=
            Finset.sum_comm
      _ = ∑ b : β, (if g b = c then ∑ a : α, (if f a = b then D.p a else 0) else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : g b = c <;> simp [hb]
  have hsingle : ∀ i : Fin m,
      mapProbDist (fun r_i : V.Seed =>
        (if s i then V.flipA (V.rsrA r_i a) else V.rsrA r_i a, V.rsrB r_i b)) V.seedDist =
      unifFiber V.G (if V.G a b then !s i else s i)
        (V.fiberNonempty (if V.G a b then !s i else s i)) := by
    intro i
    by_cases hsi : s i
    · simp only [hsi, ↓reduceIte]
      have hcomp : (fun r_i : V.Seed => (V.flipA (V.rsrA r_i a), V.rsrB r_i b)) =
          (fun p : X × Y => (V.flipA p.1, p.2)) ∘
            (fun r_i : V.Seed => (V.rsrA r_i a, V.rsrB r_i b)) :=
        rfl
      rw [hcomp, hcomp_map V.Seed (X × Y) (X × Y) _ _ V.seedDist,
        V.rsr_uniform a b, map_flipA_unifFiber V (V.G a b)]
      cases V.G a b <;> rfl
    · simp only [hsi, Bool.false_eq_true, ↓reduceIte]
      rw [V.rsr_uniform a b]
      cases V.G a b <;> rfl
  rw [← prodSeqProbDist_const_eq_iid V.seedDist m]
  let coordMap : ∀ (i : Fin m), V.Seed → X × Y := fun i r_i =>
    (if s i then V.flipA (V.rsrA r_i a) else V.rsrA r_i a, V.rsrB r_i b)
  have hprod_eq : ∀ (k : Nat) (cm : Fin k → V.Seed → X × Y),
      mapProbDist (fun r : Fin k → V.Seed => fun i => cm i (r i))
        (prodSeqProbDist V.Seed k (fun _ => V.seedDist)) =
        prodSeqProbDist (X × Y) k (fun i => mapProbDist (cm i) V.seedDist) := by
    intro k
    induction k with
    | zero =>
        intro cm
        ext ps
        unfold mapProbDist
        dsimp only
        have hsub : Subsingleton (Fin 0 → X × Y) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
        have hsubS : Subsingleton (Fin 0 → V.Seed) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
        let r0 : Fin 0 → V.Seed := fun i => Fin.elim0 i
        rw [Finset.sum_eq_single r0]
        · have heq : (fun i => cm i (r0 i)) = ps := funext fun i => Fin.elim0 i
          simp [heq, prodSeqProbDist_p_eq]
        · intro r _ hne; exact absurd (Subsingleton.elim r r0) hne
        · intro hm; exact absurd (Finset.mem_univ r0) hm
    | succ k ih =>
        intro cm
        let eS : (Fin (k + 1) → V.Seed) ≃ V.Seed × (Fin k → V.Seed) :=
          { toFun := fun f => (f 0, fun i => f i.succ)
            invFun := fun p => Fin.cases p.1 p.2
            left_inv := fun f => funext fun i => by cases i using Fin.cases <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        ext ps
        unfold mapProbDist
        dsimp only
        rw [prodSeqProbDist_p_eq]
        rw [← Fintype.sum_equiv eS.symm (fun p : V.Seed × (Fin k → V.Seed) =>
            if (fun i => cm i (eS.symm p i)) = ps then
              (prodSeqProbDist V.Seed (k + 1) (fun _ => V.seedDist)).p (eS.symm p) else 0)
          _ (fun _ => rfl), Fintype.sum_prod_type]
        have hhead : ∀ (r₀ : V.Seed) (rt : Fin k → V.Seed),
            ((fun i => cm i (eS.symm (r₀, rt) i)) = ps) ↔
              (cm 0 r₀ = ps 0 ∧ (fun i => cm i.succ (rt i)) = (fun i => ps i.succ)) := by
          intro r₀ rt
          constructor
          · intro h
            exact ⟨by simpa [eS] using congrFun h 0, funext fun i => by
              simpa [eS] using congrFun h i.succ⟩
          · rintro ⟨h0, ht⟩
            funext i
            cases i using Fin.cases with
            | zero => simpa [eS] using h0
            | succ i => simpa [eS] using congrFun ht i
        have hih_s := congrFun (congrArg ProbDist.p (ih (fun i => cm i.succ))) (fun i => ps i.succ)
        unfold mapProbDist at hih_s
        rw [prodSeqProbDist_p_eq] at hih_s
        calc ∑ r₀ : V.Seed, ∑ rt : Fin k → V.Seed,
              (if (fun i => cm i (eS.symm (r₀, rt) i)) = ps then
                (prodSeqProbDist V.Seed (k + 1) (fun _ => V.seedDist)).p (eS.symm (r₀, rt)) else 0)
            = ∑ r₀ : V.Seed, ∑ rt : Fin k → V.Seed,
                (if cm 0 r₀ = ps 0 then V.seedDist.p r₀ else 0) *
                  (if (fun i => cm i.succ (rt i)) = (fun i => ps i.succ) then
                    (prodSeqProbDist V.Seed k (fun _ => V.seedDist)).p rt else 0) := by
              refine Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun rt _ => ?_
              have hp_split :
                  (prodSeqProbDist V.Seed (k + 1) (fun _ => V.seedDist)).p (eS.symm (r₀, rt)) =
                    V.seedDist.p r₀ * (prodSeqProbDist V.Seed k (fun _ => V.seedDist)).p rt := by
                rw [prodSeqProbDist_p_eq, prodSeqProbDist_p_eq, Fin.prod_univ_succ]
                simp [eS]
              rw [hp_split]
              by_cases hfull : (fun i => cm i (eS.symm (r₀, rt) i)) = ps
              · obtain ⟨h0, ht⟩ := (hhead r₀ rt).mp hfull
                simp [hfull, h0, ht]
              · have hnot : ¬(cm 0 r₀ = ps 0 ∧ (fun i => cm i.succ (rt i)) = fun i => ps i.succ) :=
                  fun hc => hfull ((hhead r₀ rt).mpr hc)
                by_cases h0 : cm 0 r₀ = ps 0
                · have ht : ¬((fun i => cm i.succ (rt i)) = fun i => ps i.succ) :=
                    fun ht' => hnot ⟨h0, ht'⟩
                  simp [hfull, h0, ht]
                · simp [hfull, h0]
          _ = (∑ r₀ : V.Seed, if cm 0 r₀ = ps 0 then V.seedDist.p r₀ else 0) *
                (∑ rt : Fin k → V.Seed,
                  if (fun i => cm i.succ (rt i)) = (fun i => ps i.succ) then
                    (prodSeqProbDist V.Seed k (fun _ => V.seedDist)).p rt else 0) := by
              rw [Finset.sum_mul_sum]
          _ = (mapProbDist (cm 0) V.seedDist).p (ps 0) *
                ∏ i : Fin k, (mapProbDist (cm i.succ) V.seedDist).p (ps i.succ) := by
              refine congrArg₂ (· * ·) rfl ?_
              simpa [mapProbDist, prodSeqProbDist_p_eq] using hih_s
          _ = ∏ i : Fin (k + 1), (mapProbDist (cm i) V.seedDist).p (ps i) := by
              symm
              rw [Fin.prod_univ_succ]
  unfold unifProdFiber
  have hmap : (fun r : Fin m → V.Seed => (lemma10A V s a r, lemma10B V m b r)) =
      (piProdEquiv X Y m) ∘ (fun r : Fin m → V.Seed => fun i => coordMap i (r i)) := rfl
  rw [hmap, hcomp_map (Fin m → V.Seed) (Fin m → X × Y) ((Fin m → X) × (Fin m → Y)) _ _
      (prodSeqProbDist V.Seed m (fun _ => V.seedDist)),
    hprod_eq m coordMap]
  congr 2
  funext i
  exact hsingle i

/-- `k`-fold parity composition `G_k = Parity_k ∘ VER` (`ABDK21` Lemma 12). -/
def parityVer (k : Nat) (x y : Fin k → Fin 4) : Bool :=
  Fin.foldl k (fun acc i => xor acc (ver4 (x i) (y i))) false

/-- Boolean parity of a bit vector `v : Fin k → Bool`. -/
def boolParity (k : Nat) (v : Fin k → Bool) : Bool :=
  Fin.foldl k (fun acc i => xor acc (v i)) false

-- Folding `xor` over `Fin.foldl k` with initial accumulator `b`.
private theorem fin_foldl_xor_init (k : Nat) (v : Fin k → Bool) (b : Bool) :
    Fin.foldl k (fun acc i => xor acc (v i)) b = xor b (boolParity k v) := by
  induction k generalizing b with
  | zero => simp [boolParity]
  | succ k ih =>
      unfold boolParity
      rw [Fin.foldl_succ, Fin.foldl_succ, ih (fun i => v i.succ) (xor b (v 0)),
        ih (fun i => v i.succ) (xor false (v 0))]
      cases b <;> cases v 0 <;> simp

-- `boolParity` of the all-false vector is `false`.
private theorem boolParity_const_false (k : Nat) :
    boolParity k (fun _ => false) = false := by
  induction k with
  | zero => simp [boolParity]
  | succ k ih =>
      unfold boolParity
      rw [Fin.foldl_succ, fin_foldl_xor_init k]
      simpa using ih

-- `boolParity` flips when a single coordinate `j` is negated.
private theorem boolParity_update_not {k : Nat} (v : Fin k → Bool) (j : Fin k) :
    boolParity k (Function.update v j (!v j)) = !boolParity k v := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
      unfold boolParity
      rw [Fin.foldl_succ, Fin.foldl_succ]
      rw [fin_foldl_xor_init k (fun i => Function.update v j (!v j) i.succ),
        fin_foldl_xor_init k (fun i => v i.succ)]
      cases j using Fin.cases with
      | zero =>
          have htail : (fun i : Fin k => Function.update v 0 (!v 0) i.succ) = fun i => v i.succ := by
            funext i; simp [Function.update]
          rw [htail]
          simp only [Function.update_self]
          cases v 0 <;> cases boolParity k (fun i => v i.succ) <;> rfl
      | succ j =>
          have h0 : Function.update v j.succ (!v j.succ) 0 = v 0 := by
            exact Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have htail : (fun i : Fin k => Function.update v j.succ (!v j.succ) i.succ) =
              Function.update (fun i => v i.succ) j (!v j.succ) := by
            funext i; simp [Function.update, Fin.ext_iff]
          rw [h0, htail]
          have hrec := ih (fun i => v i.succ) j
          rw [hrec]
          cases v 0 <;> cases boolParity k (fun i => v i.succ) <;> rfl

-- `boolParity` of a single-coordinate update of the all-false vector equals `u`.
private theorem boolParity_update_single (k : Nat) (j : Fin k) (u : Bool) :
    boolParity k (Function.update (fun _ : Fin k => false) j u) = u := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
      unfold boolParity
      rw [Fin.foldl_succ, fin_foldl_xor_init k]
      cases j using Fin.cases with
      | zero =>
          have hz : (fun i : Fin k => Function.update (fun _ => false) 0 u i.succ) =
              fun _ => false := by funext i; simp [Function.update]
          rw [hz, boolParity_const_false]
          simp
      | succ j =>
          have h0 : Function.update (fun _ => false) j.succ u 0 = false := by
            exact Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have htail : (fun i : Fin k => Function.update (fun _ => false) j.succ u i.succ) =
              Function.update (fun _ => false) j u := by
            funext i; simp [Function.update, Fin.ext_iff]
          rw [h0, htail, ih j]
          cases u <;> rfl

-- `boolParity` is additive over bitwise `xor`.
private theorem boolParity_xor (k : Nat) (u v : Fin k → Bool) :
    boolParity k (fun i => xor (u i) (v i)) = xor (boolParity k u) (boolParity k v) := by
  induction k with
  | zero => simp [boolParity]
  | succ k ih =>
      unfold boolParity
      rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ]
      rw [fin_foldl_xor_init k, fin_foldl_xor_init k, fin_foldl_xor_init k]
      have hrec := ih (fun i => u i.succ) (fun i => v i.succ)
      rw [hrec]
      cases h1 : u 0 <;> cases h2 : v 0 <;>
        cases boolParity k (fun i => u i.succ) <;> cases boolParity k (fun i => v i.succ) <;>
        simp [h1, h2]

/-- `parityVer k x y` equals `boolParity k (fun i => ver4 (x i) (y i))`. -/
theorem parityVer_eq_boolParity (k : Nat) (x y : Fin k → Fin 4) :
    parityVer k x y = boolParity k (fun i => ver4 (x i) (y i)) :=
  rfl

/-- Flipping coordinate `0` (`hk : 1 ≤ k`) negates `parityVer k`. -/
def flipAParityVer (k : Nat) (hk : 1 ≤ k) (x : Fin k → Fin 4) : Fin k → Fin 4 :=
  fun i => if i = ⟨0, hk⟩ then flipA4 (x i) else x i

/-- `flipAParityVer` negates `parityVer`. -/
theorem parityVer_flipA {k : Nat} (hk : 1 ≤ k) (x y : Fin k → Fin 4) :
    parityVer k (flipAParityVer k hk x) y = !parityVer k x y := by
  have hup : (fun i => ver4 (flipAParityVer k hk x i) (y i)) =
      Function.update (fun i => ver4 (x i) (y i)) ⟨0, hk⟩ (!ver4 (x ⟨0, hk⟩) (y ⟨0, hk⟩)) := by
    funext i
    by_cases hi : i = ⟨0, hk⟩
    · subst hi; simp [flipAParityVer, ver4_flipA]
    · simp [flipAParityVer, hi]
  rw [parityVer_eq_boolParity, hup, boolParity_update_not, ← parityVer_eq_boolParity]

/-- `flipAParityVer` is an involution. -/
theorem flipAParityVer_invol {k : Nat} (hk : 1 ≤ k) (x : Fin k → Fin 4) :
    flipAParityVer k hk (flipAParityVer k hk x) = x := by
  funext i
  by_cases hi : i = ⟨0, hk⟩
  · subst hi; simp [flipAParityVer, flipA4_invol]
  · simp [flipAParityVer, hi]

/-- Even-parity bit-mask subtype `{ mask : Fin k → Bool // boolParity k mask = false }`. -/
abbrev EvenMask (k : Nat) := { mask : Fin k → Bool // boolParity k mask = false }

/-- `EvenMask k` is nonempty (the all-zero mask has even parity). -/
instance (k : Nat) : Nonempty (EvenMask k) :=
  ⟨⟨fun _ => false, by
    induction k with
    | zero => simp [boolParity]
    | succ k ih =>
        unfold boolParity
        rw [Fin.foldl_succ, fin_foldl_xor_init k]
        simpa using ih⟩⟩

/-- Every `b : Bool` is attained by `parityVer k` (`1 ≤ k`). -/
theorem parityVer_fiberNonempty {k : Nat} (hk : 1 ≤ k) (b : Bool) :
    (Finset.univ.filter fun p : (Fin k → Fin 4) × (Fin k → Fin 4) =>
      parityVer k p.1 p.2 = b).Nonempty := by
  let x0 : Fin k → Fin 4 := fun _ => 0
  let y0 : Fin k → Fin 4 := fun _ => 0
  have hp_all : ∀ n : Nat, parityVer n (fun _ => 0) (fun _ => 0) = false := by
    intro n
    induction n with
    | zero => simp [parityVer]
    | succ n ih =>
        unfold parityVer
        rw [Fin.foldl_succ, fin_foldl_xor_init n]
        have h0 : ver4 0 0 = false := by decide
        rw [h0, Bool.false_xor]
        simpa [parityVer, boolParity] using ih
  have hp0 : parityVer k x0 y0 = false := hp_all k
  cases b
  · exact ⟨(x0, y0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩⟩
  · exact ⟨(flipAParityVer k hk x0, y0), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [parityVer_flipA, hp0]; rfl⟩⟩

/-- Shared-seed random self-reduction for `G_k = Parity_k ∘ VER`. -/
def rsrAParityVer (k : Nat) (s : EvenMask k × (Fin k → Bool × Fin 4))
    (x : Fin k → Fin 4) : Fin k → Fin 4 :=
  fun i => let xi := rsrA4 (s.2 i) (x i); if s.1.1 i then flipA4 xi else xi

/-- Bob's half of the `G_k` random self-reduction. -/
def rsrBParityVer (k : Nat) (s : EvenMask k × (Fin k → Bool × Fin 4))
    (y : Fin k → Fin 4) : Fin k → Fin 4 :=
  fun i => rsrB4 (s.2 i) (y i)

/-- `parityVer` is invariant under `(rsrAParityVer, rsrBParityVer)`. -/
theorem parityVer_rsr (k : Nat) (s : EvenMask k × (Fin k → Bool × Fin 4))
    (x y : Fin k → Fin 4) :
    parityVer k (rsrAParityVer k s x) (rsrBParityVer k s y) = parityVer k x y := by
  have hvec : (fun i => ver4 (rsrAParityVer k s x i) (rsrBParityVer k s y i)) =
      fun i => xor (s.1.1 i) (ver4 (x i) (y i)) := by
    funext i
    dsimp only [rsrAParityVer, rsrBParityVer]
    by_cases hm : s.1.1 i
    · simp only [hm, ↓reduceIte, ver4_flipA, ver4_rsr]
      cases ver4 (x i) (y i) <;> rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, ver4_rsr]
      cases ver4 (x i) (y i) <;> rfl
  rw [parityVer_eq_boolParity, hvec, boolParity_xor, s.1.2]
  simp [parityVer_eq_boolParity]

/-- `parityVer k` (`1 ≤ k`) is a `VersatileGadget`, with `IP_k` embedded inside it. -/
noncomputable def parityVerGadget (k : Nat) (hk : 1 ≤ k) :
    VersatileGadget (Fin k → Fin 4) (Fin k → Fin 4) where
  G := parityVer k
  fiberNonempty := parityVer_fiberNonempty hk
  flipA := flipAParityVer k hk
  G_flipA := parityVer_flipA hk
  flipA_bij := by
    refine ⟨fun x₁ x₂ h => ?_, fun x => ⟨flipAParityVer k hk x, flipAParityVer_invol hk x⟩⟩
    calc x₁ = flipAParityVer k hk (flipAParityVer k hk x₁) := (flipAParityVer_invol hk x₁).symm
      _ = flipAParityVer k hk (flipAParityVer k hk x₂) := congrArg (flipAParityVer k hk) h
      _ = x₂ := flipAParityVer_invol hk x₂
  Seed := EvenMask k × (Fin k → Bool × Fin 4)
  seedDist := unifProbDist (EvenMask k × (Fin k → Bool × Fin 4))
  rsrA := rsrAParityVer k
  rsrB := rsrBParityVer k
  rsrA_bij s := by
    refine ⟨fun x₁ x₂ h => funext fun i => ?_, fun x' => ?_⟩
    · have hi := congrFun h i
      dsimp only [rsrAParityVer] at hi
      by_cases hm : s.1.1 i
      · simp only [hm, ↓reduceIte] at hi
        exact (rsrPermA4 (s.2 i)).injective (ver4Gadget.flipA_bij.1 hi)
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hi
        exact (rsrPermA4 (s.2 i)).injective hi
    · refine ⟨fun i => (rsrPermA4 (s.2 i)).symm (if s.1.1 i then flipA4 (x' i) else x' i),
        funext fun i => ?_⟩
      dsimp only [rsrAParityVer]
      by_cases hm : s.1.1 i
      · simp only [hm, ↓reduceIte]
        have hp := (rsrPermA4 (s.2 i)).apply_symm_apply (flipA4 (x' i))
        change rsrA4 (s.2 i) ((rsrPermA4 (s.2 i)).symm (flipA4 (x' i))) = flipA4 (x' i) at hp
        rw [hp, flipA4_invol]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact (rsrPermA4 (s.2 i)).apply_symm_apply (x' i)
  rsrB_bij s := by
    refine ⟨fun y₁ y₂ h => funext fun i => (rsrPermB4 (s.2 i)).injective (congrFun h i),
      fun y' => ⟨fun i => (rsrPermB4 (s.2 i)).symm (y' i),
        funext fun i => (rsrPermB4 (s.2 i)).apply_symm_apply (y' i)⟩⟩
  G_rsr := parityVer_rsr k
  rsr_uniform x y := by
    classical
    let Fib := { p : (Fin k → Fin 4) × (Fin k → Fin 4) // parityVer k p.1 p.2 = parityVer k x y }
    let toFib : (EvenMask k × (Fin k → Bool × Fin 4)) → Fib := fun s =>
      ⟨(rsrAParityVer k s x, rsrBParityVer k s y), parityVer_rsr k s x y⟩
    have hbij : Function.Bijective toFib := by
      constructor
      · intro s₁ s₂ h
        have hp := Subtype.ext_iff.mp h
        have hA := congrArg Prod.fst hp
        have hB := congrArg Prod.snd hp
        have hmask : s₁.1 = s₂.1 := by
          ext i
          have h1 := congrArg (fun u => ver4 u (rsrBParityVer k s₁ y i)) (congrFun hA i)
          have h2 : ver4 (rsrAParityVer k s₁ x i) (rsrBParityVer k s₁ y i) =
              xor (s₁.1.1 i) (ver4 (x i) (y i)) := by
            dsimp only [rsrAParityVer, rsrBParityVer]
            by_cases hm : s₁.1.1 i
            · simp only [hm, ↓reduceIte, ver4_flipA, ver4_rsr]
              cases ver4 (x i) (y i) <;> rfl
            · simp only [hm, Bool.false_eq_true, ↓reduceIte, ver4_rsr]
              cases ver4 (x i) (y i) <;> rfl
          have h3 : ver4 (rsrAParityVer k s₂ x i) (rsrBParityVer k s₂ y i) =
              xor (s₂.1.1 i) (ver4 (x i) (y i)) := by
            dsimp only [rsrAParityVer, rsrBParityVer]
            by_cases hm : s₂.1.1 i
            · simp only [hm, ↓reduceIte, ver4_flipA, ver4_rsr]
              cases ver4 (x i) (y i) <;> rfl
            · simp only [hm, Bool.false_eq_true, ↓reduceIte, ver4_rsr]
              cases ver4 (x i) (y i) <;> rfl
          dsimp only [toFib] at h1
          have hB_i : rsrBParityVer k s₁ y i = rsrBParityVer k s₂ y i := congrFun hB i
          rw [h2] at h1
          rw [hB_i, h3] at h1
          cases h_1 : s₁.1.1 i <;> cases h_2 : s₂.1.1 i <;> cases h_v : ver4 (x i) (y i) <;>
            simp [h_1, h_2, h_v] at h1 ⊢
        have hs2 : s₁.2 = s₂.2 := by
          funext i
          have hA_i := congrFun hA i
          have hB_i := congrFun hB i
          dsimp only [toFib, rsrAParityVer, rsrBParityVer] at hA_i hB_i
          have hm_i : s₁.1.1 i = s₂.1.1 i := congrFun (congrArg Subtype.val hmask) i
          rw [hm_i] at hA_i
          have hA_raw : rsrA4 (s₁.2 i) (x i) = rsrA4 (s₂.2 i) (x i) := by
            by_cases hm : s₂.1.1 i
            · simp only [hm, ↓reduceIte] at hA_i
              exact ver4Gadget.flipA_bij.1 hA_i
            · simpa [hm] using hA_i
          have hv : ver4 (rsrA4 (s₁.2 i) (x i)) (rsrB4 (s₁.2 i) (y i)) = ver4 (x i) (y i) :=
            ver4_rsr (s₁.2 i) (x i) (y i)
          obtain ⟨_, _, huniq⟩ := rsr4_exists_unique (x i) (y i)
            (rsrA4 (s₁.2 i) (x i)) (rsrB4 (s₁.2 i) (y i)) hv
          exact (huniq (s₁.2 i) rfl rfl).trans (huniq (s₂.2 i) hA_raw.symm hB_i.symm).symm
        exact Prod.ext hmask hs2
      · rintro ⟨⟨x', y'⟩, hxy'⟩
        let maskVec : Fin k → Bool := fun i => xor (ver4 (x' i) (y' i)) (ver4 (x i) (y i))
        have hmask_even : boolParity k maskVec = false := by
          rw [show maskVec = fun i => xor (ver4 (x' i) (y' i)) (ver4 (x i) (y i)) from rfl,
            boolParity_xor, ← parityVer_eq_boolParity, ← parityVer_eq_boolParity, hxy']
          cases parityVer k x y <;> rfl
        have hstep : ∀ i : Fin k, ∃ s_i : Bool × Fin 4,
            (if maskVec i then flipA4 (rsrA4 s_i (x i)) else rsrA4 s_i (x i)) = x' i ∧
            rsrB4 s_i (y i) = y' i := by
          intro i
          let targetA : Fin 4 := if maskVec i then flipA4 (x' i) else x' i
          have hv : ver4 targetA (y' i) = ver4 (x i) (y i) := by
            dsimp only [targetA, maskVec]
            by_cases h1 : ver4 (x' i) (y' i) = true <;>
              by_cases h2 : ver4 (x i) (y i) = true <;>
              simp [h1, h2, ver4_flipA]
          obtain ⟨s_i, ⟨hA, hB⟩, _⟩ := rsr4_exists_unique (x i) (y i) targetA (y' i) hv
          refine ⟨s_i, ?_, hB⟩
          by_cases hm : maskVec i
          · simp only [hm, ↓reduceIte]
            dsimp only [targetA] at hA
            simp only [hm, ↓reduceIte] at hA
            rw [hA, flipA4_invol]
          · simpa [hm, targetA] using hA
        choose sVec hsVec using hstep
        refine ⟨(⟨maskVec, hmask_even⟩, sVec),
          Subtype.ext (Prod.ext (funext fun i => (hsVec i).1) (funext fun i => (hsVec i).2))⟩
    have hcard : Fintype.card (EvenMask k × (Fin k → Bool × Fin 4)) =
        (Finset.univ.filter fun p : (Fin k → Fin 4) × (Fin k → Fin 4) =>
          parityVer k p.1 p.2 = parityVer k x y).card := by
      have hc := Fintype.card_of_bijective hbij
      rw [Fintype.card_subtype] at hc
      exact hc
    ext p
    rw [unifFiber_p]
    unfold mapProbDist unifProbDist
    dsimp only
    by_cases hp : parityVer k p.1 p.2 = parityVer k x y
    · simp only [hp, ↓reduceIte]
      let fp : Fib := ⟨p, hp⟩
      obtain ⟨s₀, hs₀⟩ := hbij.2 fp
      have hs₀_eq : (rsrAParityVer k s₀ x, rsrBParityVer k s₀ y) = p :=
        Subtype.ext_iff.mp hs₀
      rw [Finset.sum_eq_single s₀]
      · simp only [hs₀_eq, ↓reduceIte, hcard]
      · intro s _ hne
        have hnp : (rsrAParityVer k s x, rsrBParityVer k s y) ≠ p := fun h =>
          hne (hbij.1 (Subtype.ext (h.trans hs₀_eq.symm)))
        simp [hnp]
      · intro hm; exact absurd (Finset.mem_univ s₀) hm
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hne : (rsrAParityVer k s x, rsrBParityVer k s y) ≠ p := fun h => by
        have hv := parityVer_rsr k s x y
        have h1 : rsrAParityVer k s x = p.1 := congrArg Prod.fst h
        have h2 : rsrBParityVer k s y = p.2 := congrArg Prod.snd h
        rw [h1, h2] at hv
        exact hp hv
      simp [hne]
  andA b i := if i = ⟨0, hk⟩ then andEmbed4 b else 0
  andB b i := if i = ⟨0, hk⟩ then andEmbed4 b else 0
  G_and a b := by
    have hvec : (fun i : Fin k => ver4 (if i = ⟨0, hk⟩ then andEmbed4 a else 0)
        (if i = ⟨0, hk⟩ then andEmbed4 b else 0)) =
        Function.update (fun _ : Fin k => false) ⟨0, hk⟩ (a && b) := by
      funext i
      by_cases hi : i = ⟨0, hk⟩
      · subst hi; simp [ver4_andEmbed]
      · simp [hi]; decide
    rw [parityVer_eq_boolParity, hvec, boolParity_update_single k ⟨0, hk⟩ (a && b)]
  orA b i := if i = ⟨0, hk⟩ then orEmbed4 b else 0
  orB b i := if i = ⟨0, hk⟩ then orEmbed4 b else 0
  G_or a b := by
    have hvec : (fun i : Fin k => ver4 (if i = ⟨0, hk⟩ then orEmbed4 a else 0)
        (if i = ⟨0, hk⟩ then orEmbed4 b else 0)) =
        Function.update (fun _ : Fin k => false) ⟨0, hk⟩ (a || b) := by
      funext i
      by_cases hi : i = ⟨0, hk⟩
      · subst hi; simp [ver4_orEmbed]
      · simp [hi]; decide
    rw [parityVer_eq_boolParity, hvec, boolParity_update_single k ⟨0, hk⟩ (a || b)]

/-- `k`-bit inner product `IP_k(x, y) = ⨁_{i=0}^{k-1} (x_i ∧ y_i)`. -/
def ipFn (k : Nat) (x y : Assignment k) : Bool :=
  boolParity k (fun i => x i && y i)

/-- Every finite Boolean matrix `F : X → Y → Bool` embeds as a sub-function of
`parityVer (max 1 (Fintype.card X))`. -/
theorem abdk21_lemma12_universal_family (k : Nat) (hk : 1 ≤ k) :
    ((parityVerGadget k hk).G = parityVer k ∧
     ∀ x y : Assignment k,
       parityVer k (fun i => andEmbed4 (x i)) (fun i => andEmbed4 (y i)) = ipFn k x y) ∧
    (∀ {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → Bool),
      let m := max 1 (Fintype.card X)
      ∃ (eA : X → Fin m → Fin 4) (eB : Y → Fin m → Fin 4),
        ∀ x y, parityVer m (eA x) (eB y) = F x y) := by
  refine ⟨⟨rfl, fun x y => ?_⟩, fun {X Y} _ _ F => ?_⟩
  · have hvec : (fun i : Fin k => ver4 (andEmbed4 (x i)) (andEmbed4 (y i))) =
        fun i => x i && y i := funext fun i => ver4_andEmbed (x i) (y i)
    rw [parityVer_eq_boolParity, hvec]
    rfl
  · classical
    let m := max 1 (Fintype.card X)
    let eqX := Fintype.equivFin X
    refine ⟨fun x i => if h : i.val < Fintype.card X then andEmbed4 (decide (eqX x = ⟨i.val, h⟩))
        else andEmbed4 false,
      fun y i => if h : i.val < Fintype.card X then andEmbed4 (F (eqX.symm ⟨i.val, h⟩) y)
        else andEmbed4 false,
      fun x y => ?_⟩
    have hvec : (fun i : Fin m =>
        ver4 (if h : i.val < Fintype.card X then andEmbed4 (decide (eqX x = ⟨i.val, h⟩))
              else andEmbed4 false)
             (if h : i.val < Fintype.card X then andEmbed4 (F (eqX.symm ⟨i.val, h⟩) y)
              else andEmbed4 false)) =
        Function.update (fun _ : Fin m => false) ⟨(eqX x).val, lt_of_lt_of_le (eqX x).isLt
          (le_max_right _ _)⟩ (F x y) := by
      funext i
      by_cases hi : i.val < Fintype.card X
      · simp only [hi, ↓reduceDIte, ver4_andEmbed]
        by_cases heq : i.val = (eqX x).val
        · have hi_fin : i = ⟨(eqX x).val, lt_of_lt_of_le (eqX x).isLt (le_max_right _ _)⟩ :=
            Fin.ext heq
          have hx_fin : (⟨i.val, hi⟩ : Fin (Fintype.card X)) = eqX x := Fin.ext heq
          have h1 : decide (eqX x = ⟨i.val, hi⟩) = true := by simp [hx_fin]
          have h2 : eqX.symm ⟨i.val, hi⟩ = x := by rw [hx_fin, eqX.symm_apply_apply]
          rw [h1, h2, Bool.true_and, hi_fin, Function.update_self]
        · have hi_ne : i ≠ ⟨(eqX x).val, lt_of_lt_of_le (eqX x).isLt (le_max_right _ _)⟩ :=
            fun h => heq (congrArg Fin.val h)
          have hne_fin : eqX x ≠ ⟨i.val, hi⟩ := fun h => heq (congrArg Fin.val h).symm
          simp [hi_ne, hne_fin]
      · have hi_ne : i ≠ ⟨(eqX x).val, lt_of_lt_of_le (eqX x).isLt (le_max_right _ _)⟩ := by
          intro h
          have hv := congrArg Fin.val h
          exact hi (hv ▸ (eqX x).isLt)
        simp only [hi, ↓reduceDIte, ver4_andEmbed]
        rw [Function.update_of_ne hi_ne]
        rfl
    rw [parityVer_eq_boolParity, hvec, boolParity_update_single m _ (F x y)]

end VersatileAndLemmas10And12

/-! ## Section 3: Hellinger Triangle Inequality & Inline `0`-Black-Box `Lemma 11` -/

section InlineLemma11

/-- **Hellinger Triangle Inequality (`hellinger_triangle_ineq`):**
for any finite distributions `P, Q, R : ProbDist Ω`,
`h(P, R) ≤ h(P, Q) + h(Q, R)`. -/
theorem hellinger_triangle_ineq {Ω : Type*} [Fintype Ω] (P Q R : ProbDist Ω) :
    hellinger P R ≤ hellinger P Q + hellinger Q R := by
  have hsq : hellingerSq P R ≤ (hellinger P Q + hellinger Q R) ^ 2 := by
    let u : Ω → ℝ := fun ω => Real.sqrt (P.p ω) - Real.sqrt (Q.p ω)
    let v : Ω → ℝ := fun ω => Real.sqrt (Q.p ω) - Real.sqrt (R.p ω)
    have hsum_u : ∑ ω : Ω, u ω ^ 2 = 2 * hellingerSq P Q := by
      unfold hellingerSq; ring
    have hsum_v : ∑ ω : Ω, v ω ^ 2 = 2 * hellingerSq Q R := by
      unfold hellingerSq; ring
    have hsum_uv : ∑ ω : Ω, (u ω + v ω) ^ 2 = 2 * hellingerSq P R := by
      have huv : ∀ ω : Ω, u ω + v ω = Real.sqrt (P.p ω) - Real.sqrt (R.p ω) := fun ω => by
        dsimp only [u, v]; ring
      simp_rw [huv]
      unfold hellingerSq; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω) u v
    have hcs_sqrt : ∑ ω : Ω, u ω * v ω ≤
        2 * (hellinger P Q * hellinger Q R) := by
      have hprod : (∑ ω : Ω, u ω * v ω) ^ 2 ≤ (2 * (hellinger P Q * hellinger Q R)) ^ 2 := by
        rw [hsum_u, hsum_v] at hcs
        rw [mul_pow, mul_pow, hellinger_sq, hellinger_sq]
        linarith
      have hnn : 0 ≤ 2 * (hellinger P Q * hellinger Q R) :=
        mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      nlinarith [sq_nonneg (∑ ω : Ω, u ω * v ω)]
    have hexp : ∑ ω : Ω, (u ω + v ω) ^ 2 =
        ∑ ω : Ω, u ω ^ 2 + 2 * ∑ ω : Ω, u ω * v ω + ∑ ω : Ω, v ω ^ 2 := by
      simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_uv, hsum_u, hsum_v] at hexp
    have h2 : 2 * hellingerSq P R ≤ 2 * (hellinger P Q + hellinger Q R) ^ 2 := by
      rw [add_sq, hellinger_sq, hellinger_sq]
      linarith
    linarith
  have hnn : 0 ≤ hellinger P Q + hellinger Q R :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨hnn, hsq⟩

/-- Two-party distribution on `(α × α) × Fin P.C → Bool` induced by `(X, Y) ∼ μ` and transcript
`τ ∼ P.transcriptDist ![X, Y]`. -/
noncomputable def twoPartyJoint {α : Type*} [Fintype α] (P : PrivCoinProtocol 2 α)
    (μ : ProbDist (α × α)) : ProbDist ((α × α) × (Fin P.C → Bool)) :=
  jointProbDist μ (fun xy => P.transcriptDist ![xy.1, xy.2])

/-- Base-2 mutual information `I(X : Π | Y)_μ` for a 2-party private-coin protocol `P` under `μ`. -/
noncomputable def privInfoXGivenY {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (P : PrivCoinProtocol 2 α) (μ : ProbDist (α × α)) : ℝ :=
  condMutualInfo2 (mapProbDist (fun xyτ : (α × α) × (Fin P.C → Bool) =>
    ((xyτ.1.1, xyτ.2), xyτ.1.2)) (twoPartyJoint P μ))

/-- Base-2 mutual information `I(Y : Π | X)_μ` for a 2-party private-coin protocol `P` under `μ`. -/
noncomputable def privInfoYGivenX {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (P : PrivCoinProtocol 2 α) (μ : ProbDist (α × α)) : ℝ :=
  condMutualInfo2 (mapProbDist (fun xyτ : (α × α) × (Fin P.C → Bool) =>
    ((xyτ.1.2, xyτ.2), xyτ.1.1)) (twoPartyJoint P μ))

/-- Two-party private-coin information cost `IC(P, μ) = I(X : Π | Y)_μ + I(Y : Π | X)_μ`. -/
noncomputable def privInfoCost2 {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (P : PrivCoinProtocol 2 α) (μ : ProbDist (α × α)) : ℝ :=
  privInfoXGivenY P μ + privInfoYGivenX P μ

/-- Two-party public-coin information cost `IC(P, μ) = E_{r ∼ P.pubDist}[IC(P_r, μ)]`. -/
noncomputable def pubInfoCost2 {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (P : PubCoinProtocol 2 α) (μ : ProbDist (α × α)) : ℝ :=
  ∑ r : P.PubCoin, P.pubDist.p r * privInfoCost2 (P.fixPub r).prot μ

/-- Worst-case error of `P : PubCoinProtocol 2 (Fin 4)` against `ver4`. -/
def pubComputesVer4 (P : PubCoinProtocol 2 (Fin 4)) (δ : ℝ) : Prop :=
  ∀ x y : Fin 4,
    ∑ r : P.PubCoin, P.pubDist.p r *
      probEvent ((P.fixPub r).evalOutDist ![x, y]) (fun b => b ≠ ver4 x y) ≤ δ

-- Generic conditional mutual information lower bound from a 2-point uniform fiber at `b₀`.
private theorem condMutualInfo2_ge_pair_hellinger
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β] [Nonempty γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : ProbDist (α × β)) (T : α → β → ProbDist γ)
    (b₀ : β) (a₀ a₁ : α) (hne : a₀ ≠ a₁) (w : ℝ)
    (hw0 : μ.p (a₀, b₀) = w) (hw1 : μ.p (a₁, b₀) = w)
    (hother : ∀ a : α, a ≠ a₀ → a ≠ a₁ → μ.p (a, b₀) = 0) :
    (2 * w) * hellingerSq (T a₀ b₀) (T a₁ b₀) ≤
      condMutualInfo2 (mapProbDist (fun abτ : (α × β) × γ => ((abτ.1.1, abτ.2), abτ.1.2))
        (jointProbDist μ (fun ab => T ab.1 ab.2))) := by
  let J := mapProbDist (fun abτ : (α × β) × γ => ((abτ.1.1, abτ.2), abτ.1.2))
    (jointProbDist μ (fun ab => T ab.1 ab.2))
  change (2 * w) * hellingerSq (T a₀ b₀) (T a₁ b₀) ≤ condMutualInfo2 J
  unfold condMutualInfo2
  have hsingle : (sndMarginal J).p b₀ * mutualInfo2 (condFst J b₀) ≤
      ∑ c : β, (sndMarginal J).p c * mutualInfo2 (condFst J c) :=
    Finset.single_le_sum (fun c _ => mul_nonneg ((sndMarginal J).nonneg c) (mutualInfo2_nonneg _))
      (Finset.mem_univ b₀)
  refine le_trans ?_ hsingle
  have hJp : ∀ a c, J.p ((a, c), b₀) = μ.p (a, b₀) * (T a b₀).p c := by
    intro a c
    unfold J mapProbDist jointProbDist
    dsimp only
    rw [Finset.sum_eq_single ((a, b₀), c)]
    · simp
    · intro ⟨⟨a', b'⟩, c'⟩ _ hne'
      have hnot : ((a', c'), b') ≠ ((a, c), b₀) := by
        intro hc
        have hfst := congrArg Prod.fst hc
        have ha : a' = a := congrArg Prod.fst hfst
        have hc' : c' = c := congrArg Prod.snd hfst
        have hb : b' = b₀ := congrArg Prod.snd hc
        subst ha; subst hc'; subst hb
        exact hne' rfl
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hJb0 : (sndMarginal J).p b₀ = 2 * w := by
    unfold sndMarginal
    dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [hJp]
    have hsum : ∑ a : α, ∑ c : γ, μ.p (a, b₀) * (T a b₀).p c = ∑ a : α, μ.p (a, b₀) :=
      Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, (T a b₀).sum_one, mul_one]
    rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀),
      ← Finset.add_sum_erase (Finset.univ.erase a₀) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a₁⟩)]
    have hrest : ∑ a ∈ (Finset.univ.erase a₀).erase a₁, μ.p (a, b₀) = 0 :=
      Finset.sum_eq_zero fun a ha =>
        hother a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Finset.mem_erase.mp ha).1
    rw [hw0, hw1, hrest]; ring
  have hw_nn : 0 ≤ w := hw0 ▸ μ.nonneg (a₀, b₀)
  rcases hw_nn.eq_or_lt with h0 | hw_pos
  · rw [← h0, mul_zero, zero_mul]
    exact mul_nonneg ((sndMarginal J).nonneg b₀) (mutualInfo2_nonneg _)
  · have hb0_pos : 0 < (sndMarginal J).p b₀ := by rw [hJb0]; linarith
    let g : Bool × γ → α × γ := fun bc => (if bc.1 then a₁ else a₀, bc.2)
    let M := binaryMixtureJoint (T a₀ b₀) (T a₁ b₀)
    have hcond_eq : condFst J b₀ = mapProbDist g M := by
      ext ⟨a, c⟩
      simp only [condFst, hb0_pos, ↓reduceDIte]
      rw [hJb0, hJp]
      unfold mapProbDist M binaryMixtureJoint
      dsimp only
      by_cases ha0 : a = a₀
      · subst ha0
        rw [Finset.sum_eq_single (false, c)]
        · simp only [g, Bool.false_eq_true, ↓reduceIte, hw0]
          field_simp [hw_pos.ne']
        · intro ⟨b, c'⟩ _ hne_b
          by_cases hb : b
          · simp [g, hb, hne.symm]
          · have hc : c' ≠ c := fun h => hne_b (Prod.ext (by simp [hb]) h)
            simp [g, hb, hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · by_cases ha1 : a = a₁
        · subst ha1
          rw [Finset.sum_eq_single (true, c)]
          · simp only [g, ↓reduceIte, hw1]
            field_simp [hw_pos.ne']
          · intro ⟨b, c'⟩ _ hne_b
            by_cases hb : b
            · have hc : c' ≠ c := fun h => hne_b (Prod.ext (by simp [hb]) h)
              simp [g, hb, hc]
            · simp [g, hb, hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hz : μ.p (a, b₀) = 0 := hother a ha0 ha1
          rw [hz, zero_mul, zero_div]
          symm
          refine Finset.sum_eq_zero fun ⟨b, c'⟩ _ => ?_
          by_cases hb : b <;> simp [g, hb, Ne.symm ha0, Ne.symm ha1]
    have hMI_eq : mutualInfo2 (condFst J b₀) = mutualInfo2 M := by
      have hg_inj : Function.Injective g := by
        intro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only [g] at h1 h2
        have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
        exact Prod.ext hb h2
      have hgp : ∀ b c, (mapProbDist g M).p (if b then a₁ else a₀, c) = M.p (b, c) := fun b c => by
        unfold mapProbDist
        dsimp only
        rw [Finset.sum_eq_single (b, c)]
        · simp [g]
        · intro bc _ hne'
          have : g bc ≠ (if b then a₁ else a₀, c) := fun h => hne' (hg_inj h)
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hp_zero : ∀ a c, a ≠ a₀ → a ≠ a₁ → (mapProbDist g M).p (a, c) = 0 := fun a c h0 h1 => by
        unfold mapProbDist
        dsimp only
        refine Finset.sum_eq_zero fun ⟨b, c'⟩ _ => ?_
        by_cases hb : b <;> simp [g, hb, Ne.symm h0, Ne.symm h1]
      have hfst_g : ∀ b, (fstMarginal (mapProbDist g M)).p (if b then a₁ else a₀) =
          (fstMarginal M).p b := fun b => by
        unfold fstMarginal
        dsimp only
        exact Finset.sum_congr rfl fun c _ => hgp b c
      have hsnd_g : ∀ c, (sndMarginal (mapProbDist g M)).p c = (sndMarginal M).p c := fun c => by
        unfold sndMarginal
        dsimp only
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀),
          ← Finset.add_sum_erase (Finset.univ.erase a₀) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a₁⟩)]
        have hz : ∑ a ∈ (Finset.univ.erase a₀).erase a₁, (mapProbDist g M).p (a, c) = 0 :=
          Finset.sum_eq_zero fun a ha =>
            hp_zero a c (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Finset.mem_erase.mp ha).1
        rw [hz, add_zero, Fintype.sum_bool]
        have hf := hgp false c
        have ht := hgp true c
        simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
        rw [hf, ht, add_comm]
      unfold mutualInfo2
      rw [hcond_eq]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀),
        ← Finset.add_sum_erase (Finset.univ.erase a₀) _
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a₁⟩)]
      have hrest_mi : ∑ a ∈ (Finset.univ.erase a₀).erase a₁, ∑ c : γ,
          (mapProbDist g M).p (a, c) * Real.logb 2 ((mapProbDist g M).p (a, c) /
            ((fstMarginal (mapProbDist g M)).p a * (sndMarginal (mapProbDist g M)).p c)) = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun c _ => by
          have ha1 := Finset.mem_erase.mp ha
          have ha0 := Finset.mem_erase.mp ha1.2
          rw [hp_zero a c ha0.1 ha1.1, zero_mul]
      rw [hrest_mi, add_zero, Fintype.sum_bool]
      have h0_sum : ∑ c : γ,
          (mapProbDist g M).p (a₀, c) * Real.logb 2 ((mapProbDist g M).p (a₀, c) /
            ((fstMarginal (mapProbDist g M)).p a₀ * (sndMarginal (mapProbDist g M)).p c)) =
          ∑ c : γ, M.p (false, c) * Real.logb 2 (M.p (false, c) /
            ((fstMarginal M).p false * (sndMarginal M).p c)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hpf := hgp false c
        have hff := hfst_g false
        simp only [Bool.false_eq_true, ↓reduceIte] at hpf hff
        rw [hpf, hff, hsnd_g c]
      have h1_sum : ∑ c : γ,
          (mapProbDist g M).p (a₁, c) * Real.logb 2 ((mapProbDist g M).p (a₁, c) /
            ((fstMarginal (mapProbDist g M)).p a₁ * (sndMarginal (mapProbDist g M)).p c)) =
          ∑ c : γ, M.p (true, c) * Real.logb 2 (M.p (true, c) /
            ((fstMarginal M).p true * (sndMarginal M).p c)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hpt := hgp true c
        have hft := hfst_g true
        simp only [↓reduceIte] at hpt hft
        rw [hpt, hft, hsnd_g c]
      rw [h0_sum, h1_sum, add_comm]
    have h3 := prop3_hellinger_le_mutualInfo2 (T a₀ b₀) (T a₁ b₀)
    rw [← hMI_eq] at h3
    rw [hJb0]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)

-- `privInfoXGivenY` pair lower bound.
private theorem privInfoXGivenY_ge_pair {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (P : PrivCoinProtocol 2 α) (μ : ProbDist (α × α)) (y₀ x₀ x₁ : α) (hne : x₀ ≠ x₁) (w : ℝ)
    (hw0 : μ.p (x₀, y₀) = w) (hw1 : μ.p (x₁, y₀) = w)
    (hother : ∀ x : α, x ≠ x₀ → x ≠ x₁ → μ.p (x, y₀) = 0) :
    (2 * w) * hellingerSq (P.transcriptDist ![x₀, y₀]) (P.transcriptDist ![x₁, y₀]) ≤
      privInfoXGivenY P μ :=
  condMutualInfo2_ge_pair_hellinger μ (fun x y => P.transcriptDist ![x, y])
    y₀ x₀ x₁ hne w hw0 hw1 hother

-- Symmetric `privInfoYGivenX` pair lower bound via `swapProbDist μ`.
private theorem privInfoYGivenX_ge_pair {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (P : PrivCoinProtocol 2 α) (μ : ProbDist (α × α)) (x₀ y₀ y₁ : α) (hne : y₀ ≠ y₁) (w : ℝ)
    (hw0 : μ.p (x₀, y₀) = w) (hw1 : μ.p (x₀, y₁) = w)
    (hother : ∀ y : α, y ≠ y₀ → y ≠ y₁ → μ.p (x₀, y) = 0) :
    (2 * w) * hellingerSq (P.transcriptDist ![x₀, y₀]) (P.transcriptDist ![x₀, y₁]) ≤
      privInfoYGivenX P μ := by
  have hbase := condMutualInfo2_ge_pair_hellinger (swapProbDist μ)
    (fun y x => P.transcriptDist ![x, y]) x₀ y₀ y₁ hne w hw0 hw1 hother
  have hmap : mapProbDist (fun abτ : (α × α) × (Fin P.C → Bool) => ((abτ.1.1, abτ.2), abτ.1.2))
      (jointProbDist (swapProbDist μ) (fun yx => P.transcriptDist ![yx.2, yx.1])) =
      mapProbDist (fun xyτ : (α × α) × (Fin P.C → Bool) => ((xyτ.1.2, xyτ.2), xyτ.1.1))
        (twoPartyJoint P μ) := by
    let e : ((α × α) × (Fin P.C → Bool)) ≃ ((α × α) × (Fin P.C → Bool)) :=
      { toFun := fun p => ((p.1.2, p.1.1), p.2)
        invFun := fun p => ((p.1.2, p.1.1), p.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    ext ⟨⟨y, τ⟩, x⟩
    unfold mapProbDist twoPartyJoint jointProbDist swapProbDist
    dsimp only
    rw [← Fintype.sum_equiv e (fun abτ : (α × α) × (Fin P.C → Bool) =>
      if ((abτ.1.1, abτ.2), abτ.1.2) = ((y, τ), x) then
        μ.p (abτ.1.2, abτ.1.1) * (P.transcriptDist ![abτ.1.2, abτ.1.1]).p abτ.2 else 0)
      (fun xyτ : (α × α) × (Fin P.C → Bool) =>
      if ((xyτ.1.2, xyτ.2), xyτ.1.1) = ((y, τ), x) then
        μ.p xyτ.1 * (P.transcriptDist ![xyτ.1.1, xyτ.1.2]).p xyτ.2 else 0)]
    intro ⟨⟨a, b⟩, τ'⟩
    simp [e]
  unfold privInfoYGivenX
  simpa [hmap] using hbase

/-- Private-coin `Lemma 11` lower bound for `ver4` on `unifFiber ver4 false` (`(0,0)` vs `(1,1)`)
and `unifFiber ver4 true` (`(1,1)` vs `(2,2)`). -/
theorem abdk21_lemma11_priv (P : PrivProtocolWithOut 2 (Fin 4)) :
    let μ₀ := unifFiber ver4 false (ver4_fiber_nonempty false)
    let μ₁ := unifFiber ver4 true (ver4_fiber_nonempty true)
    let δ₀₀ := probEvent (P.evalOutDist ![0, 0]) (fun b => b ≠ false)
    let δ₁₁ := probEvent (P.evalOutDist ![1, 1]) (fun b => b ≠ true)
    let δ₂₂ := probEvent (P.evalOutDist ![2, 2]) (fun b => b ≠ false)
    ((1 / 8 : ℝ) * (1 - Real.sqrt (2 * (δ₀₀ + δ₁₁))) ≤ privInfoCost2 P.prot μ₀) ∧
    ((1 / 8 : ℝ) * (1 - Real.sqrt (2 * (δ₁₁ + δ₂₂))) ≤ privInfoCost2 P.prot μ₁) := by
  intro μ₀ μ₁ δ₀₀ δ₁₁ δ₂₂
  have hcombine : ∀ (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d)
      (P₀ P₁ P₂ P₃ : ProbDist (Fin P.prot.C → Bool))
      (hP₀ : P₀ = P.prot.transcriptDist ![a, c])
      (hP₁ : P₁ = P.prot.transcriptDist ![b, c])
      (hP₂ : P₂ = P.prot.transcriptDist ![a, d])
      (hP₃ : P₃ = P.prot.transcriptDist ![b, d])
      (μ : ProbDist (Fin 4 × Fin 4))
      (hw00 : μ.p (a, c) = 1 / 8) (hw10 : μ.p (b, c) = 1 / 8)
      (hw01 : μ.p (a, d) = 1 / 8)
      (hoX : ∀ x : Fin 4, x ≠ a → x ≠ b → μ.p (x, c) = 0)
      (hoY : ∀ y : Fin 4, y ≠ c → y ≠ d → μ.p (a, y) = 0),
      (1 / 8 : ℝ) * hellingerSq P₀ P₃ ≤ privInfoCost2 P.prot μ := by
    intro a b c d hab hcd P₀ P₁ P₂ P₃ hP₀ hP₁ hP₂ hP₃ μ hw00 hw10 hw01 hoX hoY
    have hX := privInfoXGivenY_ge_pair P.prot μ c a b hab (1 / 8) hw00 hw10 hoX
    have hY := privInfoYGivenX_ge_pair P.prot μ a c d hcd (1 / 8) hw00 hw01 hoY
    have hsum_info : (1 / 4 : ℝ) * (hellingerSq P₀ P₁ + hellingerSq P₀ P₂) ≤
        privInfoCost2 P.prot μ := by
      unfold privInfoCost2
      rw [hP₀, hP₁, hP₂]
      linarith
    have hcs : (hellinger P₀ P₁ + hellinger P₀ P₂) ^ 2 ≤
        2 * (hellingerSq P₀ P₁ + hellingerSq P₀ P₂) := by
      have hsq : 0 ≤ (hellinger P₀ P₁ - hellinger P₀ P₂) ^ 2 := sq_nonneg _
      rw [← hellinger_sq P₀ P₁, ← hellinger_sq P₀ P₂]
      linarith
    have htri : hellinger P₁ P₂ ≤ hellinger P₀ P₁ + hellinger P₀ P₂ := by
      have ht := hellinger_triangle_ineq P₁ P₀ P₂
      rwa [hellinger_symm P₁ P₀] at ht
    have hcp : hellingerSq P₁ P₂ = hellingerSq P₀ P₃ := by
      rw [hP₀, hP₁, hP₂, hP₃]
      exact (prop5_hellinger_cut_and_paste P.prot ![b, c] ![a, d] ![a, c] ![b, d] fun i => by
        fin_cases i
        · right; exact ⟨rfl, rfl⟩
        · left; exact ⟨rfl, rfl⟩).1
    have hsq_le : hellingerSq P₀ P₃ ≤ 2 * (hellingerSq P₀ P₁ + hellingerSq P₀ P₂) := by
      rw [← hcp, ← hellinger_sq P₁ P₂]
      have hnn12 : 0 ≤ hellinger P₁ P₂ := Real.sqrt_nonneg _
      have hsq_tri := pow_le_pow_left₀ hnn12 htri 2
      linarith
    linarith
  constructor
  · have hμ₀ : ∀ x y, μ₀.p (x, y) = if ver4 x y = false then (1 / 8 : ℝ) else 0 := fun x y => by
      dsimp only [μ₀]; rw [unifFiber_p, ver4_fiber_card false]; norm_num
    have hge := hcombine 0 1 0 1 (by decide) (by decide)
      (P.prot.transcriptDist ![0, 0]) (P.prot.transcriptDist ![1, 0])
      (P.prot.transcriptDist ![0, 1]) (P.prot.transcriptDist ![1, 1])
      rfl rfl rfl rfl μ₀
      (by have hv : ver4 0 0 = false := by decide
          rw [hμ₀, hv]; simp)
      (by have hv : ver4 1 0 = false := by decide
          rw [hμ₀, hv]; simp)
      (by have hv : ver4 0 1 = false := by decide
          rw [hμ₀, hv]; simp)
      (fun x h0 h1 => by
        have hv : ver4 x 0 = true := by revert x h0 h1; decide
        rw [hμ₀, hv]; simp)
      (fun y h0 h1 => by
        have hv : ver4 0 y = true := by revert y h0 h1; decide
        rw [hμ₀, hv]; simp)
    have h0_prob : 1 - δ₀₀ ≤ probEvent (P.evalOutDist ![0, 0]) (fun b => b = false) := by
      have hc := probEvent_add_compl (P.evalOutDist ![0, 0]) (fun b => b = false)
      change _ + δ₀₀ = 1 at hc
      linarith
    have h1_prob : probEvent (P.evalOutDist ![1, 1]) (fun b => b = false) ≤ δ₁₁ := by
      have hc := probEvent_add_compl (P.evalOutDist ![1, 1]) (fun b => b = true)
      have heq : probEvent (P.evalOutDist ![1, 1]) (fun b => ¬ (b = true)) =
          probEvent (P.evalOutDist ![1, 1]) (fun b => b = false) := by
        unfold probEvent; refine Finset.sum_congr rfl fun b _ => by cases b <;> simp
      change _ + δ₁₁ = 1 at hc
      linarith [heq]
    have h4 := prop4_hellinger_ge_of_out (P.prot.transcriptDist ![0, 0])
      (P.prot.transcriptDist ![1, 1]) P.out false
      (probEvent_nonneg _ _) (probEvent_nonneg _ _) h0_prob h1_prob
    exact le_trans (mul_le_mul_of_nonneg_left h4 (by norm_num)) hge
  · have hμ₁ : ∀ x y, μ₁.p (x, y) = if ver4 x y = true then (1 / 8 : ℝ) else 0 := fun x y => by
      dsimp only [μ₁]; rw [unifFiber_p, ver4_fiber_card true]; norm_num
    have hge := hcombine 1 2 1 2 (by decide) (by decide)
      (P.prot.transcriptDist ![1, 1]) (P.prot.transcriptDist ![2, 1])
      (P.prot.transcriptDist ![1, 2]) (P.prot.transcriptDist ![2, 2])
      rfl rfl rfl rfl μ₁
      (by have hv : ver4 1 1 = true := by decide
          rw [hμ₁, hv]; simp)
      (by have hv : ver4 2 1 = true := by decide
          rw [hμ₁, hv]; simp)
      (by have hv : ver4 1 2 = true := by decide
          rw [hμ₁, hv]; simp)
      (fun x h0 h1 => by
        have hv : ver4 x 1 = false := by revert x h0 h1; decide
        rw [hμ₁, hv]; simp)
      (fun y h0 h1 => by
        have hv : ver4 1 y = false := by revert y h0 h1; decide
        rw [hμ₁, hv]; simp)
    have h1_prob : 1 - δ₁₁ ≤ probEvent (P.evalOutDist ![1, 1]) (fun b => b = true) := by
      have hc := probEvent_add_compl (P.evalOutDist ![1, 1]) (fun b => b = true)
      change _ + δ₁₁ = 1 at hc
      linarith
    have h2_prob : probEvent (P.evalOutDist ![2, 2]) (fun b => b = true) ≤ δ₂₂ := by
      have hc := probEvent_add_compl (P.evalOutDist ![2, 2]) (fun b => b = false)
      have heq : probEvent (P.evalOutDist ![2, 2]) (fun b => ¬ (b = false)) =
          probEvent (P.evalOutDist ![2, 2]) (fun b => b = true) := by
        unfold probEvent; refine Finset.sum_congr rfl fun b _ => by cases b <;> simp
      change _ + δ₂₂ = 1 at hc
      linarith [heq]
    have h4 := prop4_hellinger_ge_of_out (P.prot.transcriptDist ![1, 1])
      (P.prot.transcriptDist ![2, 2]) P.out true
      (probEvent_nonneg _ _) (probEvent_nonneg _ _) h1_prob h2_prob
    exact le_trans (mul_le_mul_of_nonneg_left h4 (by norm_num)) hge

/-- **`Lemma 11` (`abdk21_lemma11_ver4` — Zero-Black-Box via `Dinur23` + Cauchy–Schwarz):**
every public-coin protocol `P : PubCoinProtocol 2 (Fin 4)` solving `ver4` with worst-case error
at most `δ ≥ 0` satisfies `IC(P, μ₀) ≥ (1 / 8) * (1 - 2 * √δ)` and
`IC(P, μ₁) ≥ (1 / 8) * (1 - 2 * √δ)`, where `μ₀, μ₁` are uniform over `ver4⁻¹(false), ver4⁻¹(true)`.
In particular, at `δ = 1 / 16`, both information costs are at least `1 / 16`. -/
theorem abdk21_lemma11_ver4 (P : PubCoinProtocol 2 (Fin 4)) {δ : ℝ} (_hδ0 : 0 ≤ δ)
    (hP : pubComputesVer4 P δ) :
    let μ₀ := unifFiber ver4 false (ver4_fiber_nonempty false)
    let μ₁ := unifFiber ver4 true (ver4_fiber_nonempty true)
    (1 / 8 : ℝ) * (1 - 2 * Real.sqrt δ) ≤ pubInfoCost2 P μ₀ ∧
    (1 / 8 : ℝ) * (1 - 2 * Real.sqrt δ) ≤ pubInfoCost2 P μ₁ := by
  intro μ₀ μ₁
  have hjensen : ∀ (Z : P.PubCoin → ℝ), (∀ r, 0 ≤ Z r) →
      ∑ r : P.PubCoin, P.pubDist.p r * Real.sqrt (Z r) ≤
        Real.sqrt (∑ r : P.PubCoin, P.pubDist.p r * Z r) := by
    intro Z hZ
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset P.PubCoin)
      (fun r => Real.sqrt (P.pubDist.p r))
      (fun r => Real.sqrt (P.pubDist.p r) * Real.sqrt (Z r))
    have hL : ∑ r : P.PubCoin, Real.sqrt (P.pubDist.p r) *
        (Real.sqrt (P.pubDist.p r) * Real.sqrt (Z r)) =
        ∑ r : P.PubCoin, P.pubDist.p r * Real.sqrt (Z r) :=
      Finset.sum_congr rfl fun r _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (P.pubDist.nonneg r)]
    have hR1 : ∑ r : P.PubCoin, Real.sqrt (P.pubDist.p r) ^ 2 = 1 := by
      have hs : ∑ r : P.PubCoin, Real.sqrt (P.pubDist.p r) ^ 2 = ∑ r : P.PubCoin, P.pubDist.p r :=
        Finset.sum_congr rfl fun r _ => Real.sq_sqrt (P.pubDist.nonneg r)
      rw [hs, P.pubDist.sum_one]
    have hR2 : ∑ r : P.PubCoin, (Real.sqrt (P.pubDist.p r) * Real.sqrt (Z r)) ^ 2 =
        ∑ r : P.PubCoin, P.pubDist.p r * Z r :=
      Finset.sum_congr rfl fun r _ => by
        rw [mul_pow, Real.sq_sqrt (P.pubDist.nonneg r), Real.sq_sqrt (hZ r)]
    rw [hL, hR1, one_mul, hR2] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have he_ver00 : ver4 0 0 = false := by decide
  have he_ver11 : ver4 1 1 = true := by decide
  have he_ver22 : ver4 2 2 = false := by decide
  have havg00 : ∑ r : P.PubCoin, P.pubDist.p r *
      probEvent ((P.fixPub r).evalOutDist ![0, 0]) (fun b => b ≠ false) ≤ δ := by
    simpa [he_ver00] using hP 0 0
  have havg11 : ∑ r : P.PubCoin, P.pubDist.p r *
      probEvent ((P.fixPub r).evalOutDist ![1, 1]) (fun b => b ≠ true) ≤ δ := by
    simpa [he_ver11] using hP 1 1
  have havg22 : ∑ r : P.PubCoin, P.pubDist.p r *
      probEvent ((P.fixPub r).evalOutDist ![2, 2]) (fun b => b ≠ false) ≤ δ := by
    simpa [he_ver22] using hP 2 2
  constructor
  · let Z : P.PubCoin → ℝ := fun r =>
      2 * (probEvent ((P.fixPub r).evalOutDist ![0, 0]) (fun b => b ≠ false) +
           probEvent ((P.fixPub r).evalOutDist ![1, 1]) (fun b => b ≠ true))
    have hZ_nn : ∀ r, 0 ≤ Z r := fun r =>
      mul_nonneg (by norm_num) (add_nonneg (probEvent_nonneg _ _) (probEvent_nonneg _ _))
    have hEZ : ∑ r : P.PubCoin, P.pubDist.p r * Z r ≤ 4 * δ := by
      have hexp : ∑ r : P.PubCoin, P.pubDist.p r * Z r =
          2 * (∑ r : P.PubCoin, P.pubDist.p r *
            probEvent ((P.fixPub r).evalOutDist ![0, 0]) (fun b => b ≠ false)) +
          2 * (∑ r : P.PubCoin, P.pubDist.p r *
            probEvent ((P.fixPub r).evalOutDist ![1, 1]) (fun b => b ≠ true)) := by
        simp only [Z, mul_add, Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hexp]
      linarith
    have hsqrt_le : ∑ r : P.PubCoin, P.pubDist.p r * Real.sqrt (Z r) ≤ 2 * Real.sqrt δ := by
      have h1 := hjensen Z hZ_nn
      have h2 : Real.sqrt (∑ r : P.PubCoin, P.pubDist.p r * Z r) ≤ Real.sqrt (4 * δ) :=
        Real.sqrt_le_sqrt hEZ
      have h3 : Real.sqrt (4 * δ) = 2 * Real.sqrt δ := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith
    have hpoint : ∑ r : P.PubCoin, P.pubDist.p r * ((1 / 8 : ℝ) * (1 - Real.sqrt (Z r))) ≤
        pubInfoCost2 P μ₀ := by
      unfold pubInfoCost2
      refine Finset.sum_le_sum fun r _ => ?_
      exact mul_le_mul_of_nonneg_left (abdk21_lemma11_priv (P.fixPub r)).1 (P.pubDist.nonneg r)
    have hrew : ∑ r : P.PubCoin, P.pubDist.p r * ((1 / 8 : ℝ) * (1 - Real.sqrt (Z r))) =
        (1 / 8 : ℝ) * (1 - ∑ r : P.PubCoin, P.pubDist.p r * Real.sqrt (Z r)) := by
      have h1 : ∑ r : P.PubCoin, P.pubDist.p r * ((1 / 8 : ℝ) * (1 - Real.sqrt (Z r))) =
          (1 / 8 : ℝ) * ∑ r : P.PubCoin, (P.pubDist.p r - P.pubDist.p r * Real.sqrt (Z r)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [h1, Finset.sum_sub_distrib, P.pubDist.sum_one]
    rw [hrew] at hpoint
    linarith
  · let Z : P.PubCoin → ℝ := fun r =>
      2 * (probEvent ((P.fixPub r).evalOutDist ![1, 1]) (fun b => b ≠ true) +
           probEvent ((P.fixPub r).evalOutDist ![2, 2]) (fun b => b ≠ false))
    have hZ_nn : ∀ r, 0 ≤ Z r := fun r =>
      mul_nonneg (by norm_num) (add_nonneg (probEvent_nonneg _ _) (probEvent_nonneg _ _))
    have hEZ : ∑ r : P.PubCoin, P.pubDist.p r * Z r ≤ 4 * δ := by
      have hexp : ∑ r : P.PubCoin, P.pubDist.p r * Z r =
          2 * (∑ r : P.PubCoin, P.pubDist.p r *
            probEvent ((P.fixPub r).evalOutDist ![1, 1]) (fun b => b ≠ true)) +
          2 * (∑ r : P.PubCoin, P.pubDist.p r *
            probEvent ((P.fixPub r).evalOutDist ![2, 2]) (fun b => b ≠ false)) := by
        simp only [Z, mul_add, Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hexp]
      linarith
    have hsqrt_le : ∑ r : P.PubCoin, P.pubDist.p r * Real.sqrt (Z r) ≤ 2 * Real.sqrt δ := by
      have h1 := hjensen Z hZ_nn
      have h2 : Real.sqrt (∑ r : P.PubCoin, P.pubDist.p r * Z r) ≤ Real.sqrt (4 * δ) :=
        Real.sqrt_le_sqrt hEZ
      have h3 : Real.sqrt (4 * δ) = 2 * Real.sqrt δ := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith
    have hpoint : ∑ r : P.PubCoin, P.pubDist.p r * ((1 / 8 : ℝ) * (1 - Real.sqrt (Z r))) ≤
        pubInfoCost2 P μ₁ := by
      unfold pubInfoCost2
      refine Finset.sum_le_sum fun r _ => ?_
      exact mul_le_mul_of_nonneg_left (abdk21_lemma11_priv (P.fixPub r)).2 (P.pubDist.nonneg r)
    have hrew : ∑ r : P.PubCoin, P.pubDist.p r * ((1 / 8 : ℝ) * (1 - Real.sqrt (Z r))) =
        (1 / 8 : ℝ) * (1 - ∑ r : P.PubCoin, P.pubDist.p r * Real.sqrt (Z r)) := by
      have h1 : ∑ r : P.PubCoin, P.pubDist.p r * ((1 / 8 : ℝ) * (1 - Real.sqrt (Z r))) =
          (1 / 8 : ℝ) * ∑ r : P.PubCoin, (P.pubDist.p r - P.pubDist.p r * Real.sqrt (Z r)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [h1, Finset.sum_sub_distrib, P.pubDist.sum_one]
    rw [hrew] at hpoint
    linarith

/-- Specialization of `Lemma 11` at `δ = 1 / 16`: any public-coin protocol solving `ver4` with
worst-case error at most `1 / 16` has `IC(P, μ₀) ≥ 1 / 16` and `IC(P, μ₁) ≥ 1 / 16`. -/
theorem abdk21_lemma11_ver4_at_sixteenth (P : PubCoinProtocol 2 (Fin 4))
    (hP : pubComputesVer4 P (1 / 16)) :
    let μ₀ := unifFiber ver4 false (ver4_fiber_nonempty false)
    let μ₁ := unifFiber ver4 true (ver4_fiber_nonempty true)
    (1 / 16 : ℝ) ≤ pubInfoCost2 P μ₀ ∧ (1 / 16 : ℝ) ≤ pubInfoCost2 P μ₁ := by
  have h11 := abdk21_lemma11_ver4 P (by norm_num : (0 : ℝ) ≤ 1 / 16) hP
  have hsq : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq] at h11
  constructor <;> linarith [h11.1, h11.2]

end InlineLemma11


/-! ## Section 4: Finite Conditional Mutual Information Calculus (`condMI`) -/

section CondMICalculus

/-- Base-2 conditional mutual information `I(fA : fC | fB)_D` induced by finite projections on
`D : ProbDist Ω`. -/
noncomputable def condMI {Ω A C B : Type*} [Fintype Ω] [Fintype A] [Fintype C] [Fintype B]
    [Nonempty A] [Nonempty C] [Nonempty B] [DecidableEq A] [DecidableEq C] [DecidableEq B]
    (D : ProbDist Ω) (fA : Ω → A) (fC : Ω → C) (fB : Ω → B) : ℝ :=
  condMutualInfo2 (mapProbDist (fun ω => ((fA ω, fC ω), fB ω)) D)

/-- Nonnegativity of `condMI`: `0 ≤ I(fA : fC | fB)_D`. -/
theorem condMI_nonneg {Ω A C B : Type*} [Fintype Ω] [Fintype A] [Fintype C] [Fintype B]
    [Nonempty A] [Nonempty C] [Nonempty B] [DecidableEq A] [DecidableEq C] [DecidableEq B]
    (D : ProbDist Ω) (fA : Ω → A) (fC : Ω → C) (fB : Ω → B) :
    0 ≤ condMI D fA fC fB :=
  condMutualInfo2_nonneg _

/-- Entropy upper bound `I(fA : fC | fB)_D ≤ C` when `fC : Ω → Fin C → Bool`. -/
theorem condMI_bits_le {Ω A B : Type*} {C : Nat} [Fintype Ω] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    (D : ProbDist Ω) (fA : Ω → A) (fC : Ω → Fin C → Bool) (fB : Ω → B) :
    condMI D fA fC fB ≤ (C : ℝ) := by
  unfold condMI condMutualInfo2
  let J := mapProbDist (fun ω => ((fA ω, fC ω), fB ω)) D
  change ∑ b : B, (sndMarginal J).p b * mutualInfo2 (condFst J b) ≤ (C : ℝ)
  calc ∑ b : B, (sndMarginal J).p b * mutualInfo2 (condFst J b)
      ≤ ∑ b : B, (sndMarginal J).p b * (C : ℝ) := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ((sndMarginal J).nonneg b)
        exact le_trans (mutualInfo2_le_entropy2_snd _) (entropy2_bits_le _)
    _ = (C : ℝ) := by rw [← Finset.sum_mul, (sndMarginal J).sum_one, one_mul]

/-- Exact finite-sample sum formula for `condMI`:
`I(fA : fC | fB)_D = ∑ ω, D.p ω * log₂(P(A,C,B) * P(B) / (P(A,B) * P(C,B)))`. -/
theorem condMI_eq_fiberSum {Ω A C B : Type*} [Fintype Ω] [Fintype A] [Fintype C] [Fintype B]
    [Nonempty A] [Nonempty C] [Nonempty B] [DecidableEq A] [DecidableEq C] [DecidableEq B]
    (D : ProbDist Ω) (fA : Ω → A) (fC : Ω → C) (fB : Ω → B) :
    condMI D fA fC fB =
      ∑ ω : Ω, D.p ω * Real.logb 2
        (probEvent D (fun ω' => fA ω' = fA ω ∧ fC ω' = fC ω ∧ fB ω' = fB ω) *
          probEvent D (fun ω' => fB ω' = fB ω) /
          (probEvent D (fun ω' => fA ω' = fA ω ∧ fB ω' = fB ω) *
           probEvent D (fun ω' => fC ω' = fC ω ∧ fB ω' = fB ω))) := by
  classical
  let J := mapProbDist (fun ω => ((fA ω, fC ω), fB ω)) D
  have hJp : ∀ a c b, J.p ((a, c), b) =
      probEvent D (fun ω => fA ω = a ∧ fC ω = c ∧ fB ω = b) := fun a c b => by
    unfold J mapProbDist probEvent
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp [Prod.ext_iff, and_assoc]
  have hBp : ∀ b, (sndMarginal J).p b = probEvent D (fun ω => fB ω = b) := fun b => by
    unfold sndMarginal probEvent
    dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [hJp, probEvent]
    have h1 : ∀ a c, ∑ ω : Ω, (if fA ω = a ∧ fC ω = c ∧ fB ω = b then D.p ω else 0) =
        ∑ ω : Ω, if fA ω = a then (if fC ω = c then (if fB ω = b then D.p ω else 0) else 0) else 0 :=
      fun a c => Finset.sum_congr rfl fun ω _ => by
        by_cases ha : fA ω = a <;> by_cases hc : fC ω = c <;> by_cases hb : fB ω = b <;>
          simp [ha, hc, hb]
    simp_rw [h1]
    calc ∑ a : A, ∑ c : C, ∑ ω : Ω,
          (if fA ω = a then (if fC ω = c then (if fB ω = b then D.p ω else 0) else 0) else 0)
        = ∑ a : A, ∑ ω : Ω, ∑ c : C,
            (if fA ω = a then (if fC ω = c then (if fB ω = b then D.p ω else 0) else 0) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : A, ∑ ω : Ω, (if fA ω = a then (if fB ω = b then D.p ω else 0) else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ω _ => ?_
          by_cases ha : fA ω = a <;> simp [ha]
      _ = ∑ ω : Ω, ∑ a : A, (if fA ω = a then (if fB ω = b then D.p ω else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ ω : Ω, if fB ω = b then D.p ω else 0 :=
          Finset.sum_congr rfl fun ω _ => by simp
  have hABp : ∀ a b, ∑ c : C, J.p ((a, c), b) =
      probEvent D (fun ω => fA ω = a ∧ fB ω = b) := fun a b => by
    simp_rw [hJp, probEvent]
    calc ∑ c : C, ∑ ω : Ω, (if fA ω = a ∧ fC ω = c ∧ fB ω = b then D.p ω else 0)
        = ∑ ω : Ω, ∑ c : C, (if fC ω = c then (if fA ω = a ∧ fB ω = b then D.p ω else 0) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun c _ => ?_
          by_cases ha : fA ω = a <;> by_cases hc : fC ω = c <;> by_cases hb : fB ω = b <;>
            simp [ha, hc, hb]
      _ = ∑ ω : Ω, if fA ω = a ∧ fB ω = b then D.p ω else 0 :=
          Finset.sum_congr rfl fun ω _ => by simp
  have hCBp : ∀ c b, ∑ a : A, J.p ((a, c), b) =
      probEvent D (fun ω => fC ω = c ∧ fB ω = b) := fun c b => by
    simp_rw [hJp, probEvent]
    calc ∑ a : A, ∑ ω : Ω, (if fA ω = a ∧ fC ω = c ∧ fB ω = b then D.p ω else 0)
        = ∑ ω : Ω, ∑ a : A, (if fA ω = a then (if fC ω = c ∧ fB ω = b then D.p ω else 0) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : fA ω = a <;> by_cases hc : fC ω = c <;> by_cases hb : fB ω = b <;>
            simp [ha, hc, hb]
      _ = ∑ ω : Ω, if fC ω = c ∧ fB ω = b then D.p ω else 0 :=
          Finset.sum_congr rfl fun ω _ => by simp
  have htriple : condMI D fA fC fB =
      ∑ b : B, ∑ a : A, ∑ c : C,
        probEvent D (fun ω => fA ω = a ∧ fC ω = c ∧ fB ω = b) * Real.logb 2
          (probEvent D (fun ω => fA ω = a ∧ fC ω = c ∧ fB ω = b) *
            probEvent D (fun ω => fB ω = b) /
            (probEvent D (fun ω => fA ω = a ∧ fB ω = b) *
             probEvent D (fun ω => fC ω = c ∧ fB ω = b))) := by
    unfold condMI condMutualInfo2
    change ∑ b : B, (sndMarginal J).p b * mutualInfo2 (condFst J b) = _
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases ((sndMarginal J).nonneg b).eq_or_lt with h0 | hbpos
    · have hJz : ∀ a c, J.p ((a, c), b) = 0 := fun a c =>
        le_antisymm (h0 ▸ le_sndMarginal J (a, c) b) (J.nonneg _)
      simp only [← h0, zero_mul]
      symm
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
      rw [← hJp a c b, hJz a c, zero_mul]
    · unfold mutualInfo2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hfst_b : (fstMarginal (condFst J b)).p a =
          probEvent D (fun ω => fA ω = a ∧ fB ω = b) / (sndMarginal J).p b := by
        change ∑ c' : C, (condFst J b).p (a, c') = _
        simp only [condFst, hbpos, ↓reduceDIte]
        rw [← Finset.sum_div, hABp a b]
      have hsnd_b : (sndMarginal (condFst J b)).p c =
          probEvent D (fun ω => fC ω = c ∧ fB ω = b) / (sndMarginal J).p b := by
        change ∑ a' : A, (condFst J b).p (a', c) = _
        simp only [condFst, hbpos, ↓reduceDIte]
        rw [← Finset.sum_div, hCBp c b]
      rw [hfst_b, hsnd_b]
      simp only [condFst, hbpos, ↓reduceDIte]
      rw [hJp a c b, hBp b]
      have hB_pos : 0 < probEvent D (fun ω => fB ω = b) := hBp b ▸ hbpos
      rcases (J.nonneg ((a, c), b)).eq_or_lt with hz | hjpos
      · rw [hJp a c b] at hz
        simp [← hz]
      · have hAB_pos : 0 < probEvent D (fun ω => fA ω = a ∧ fB ω = b) := by
          rw [← hABp a b]
          exact lt_of_lt_of_le (hJp a c b ▸ hjpos)
            (Finset.single_le_sum (fun _ _ => J.nonneg _) (Finset.mem_univ c))
        have hCB_pos : 0 < probEvent D (fun ω => fC ω = c ∧ fB ω = b) := by
          rw [← hCBp c b]
          exact lt_of_lt_of_le (hJp a c b ▸ hjpos)
            (Finset.single_le_sum (fun _ _ => J.nonneg _) (Finset.mem_univ a))
        have harg : (probEvent D (fun ω => fA ω = a ∧ fC ω = c ∧ fB ω = b) /
              probEvent D (fun ω => fB ω = b)) /
            ((probEvent D (fun ω => fA ω = a ∧ fB ω = b) / probEvent D (fun ω => fB ω = b)) *
             (probEvent D (fun ω => fC ω = c ∧ fB ω = b) / probEvent D (fun ω => fB ω = b))) =
            probEvent D (fun ω => fA ω = a ∧ fC ω = c ∧ fB ω = b) *
              probEvent D (fun ω => fB ω = b) /
            (probEvent D (fun ω => fA ω = a ∧ fB ω = b) *
             probEvent D (fun ω => fC ω = c ∧ fB ω = b)) := by
          field_simp [hB_pos.ne', hAB_pos.ne', hCB_pos.ne']
        rw [harg]
        field_simp [hB_pos.ne']
  rw [htriple]
  let G : A → C → B → ℝ := fun a c b => Real.logb 2
    (probEvent D (fun ω => fA ω = a ∧ fC ω = c ∧ fB ω = b) *
      probEvent D (fun ω => fB ω = b) /
      (probEvent D (fun ω => fA ω = a ∧ fB ω = b) *
       probEvent D (fun ω => fC ω = c ∧ fB ω = b)))
  have hcol : ∀ a c b,
      probEvent D (fun ω => fA ω = a ∧ fC ω = c ∧ fB ω = b) * G a c b =
        ∑ ω : Ω, if fA ω = a then
          (if fC ω = c then (if fB ω = b then D.p ω * G (fA ω) (fC ω) (fB ω) else 0) else 0)
        else 0 := by
    intro a c b
    unfold probEvent
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases ha : fA ω = a <;> by_cases hc : fC ω = c <;> by_cases hb : fB ω = b <;>
      simp [ha, hc, hb]
  simp_rw [show ∀ b a c, probEvent D (fun ω => fA ω = a ∧ fC ω = c ∧ fB ω = b) * Real.logb 2
      (probEvent D (fun ω => fA ω = a ∧ fC ω = c ∧ fB ω = b) * probEvent D (fun ω => fB ω = b) /
        (probEvent D (fun ω => fA ω = a ∧ fB ω = b) * probEvent D (fun ω => fC ω = c ∧ fB ω = b))) =
      probEvent D (fun ω => fA ω = a ∧ fC ω = c ∧ fB ω = b) * G a c b from fun _ _ _ => rfl, hcol]
  calc ∑ b : B, ∑ a : A, ∑ c : C, ∑ ω : Ω,
        (if fA ω = a then
          (if fC ω = c then (if fB ω = b then D.p ω * G (fA ω) (fC ω) (fB ω) else 0) else 0)
        else 0)
      = ∑ b : B, ∑ a : A, ∑ ω : Ω, ∑ c : C,
          (if fA ω = a then
            (if fC ω = c then (if fB ω = b then D.p ω * G (fA ω) (fC ω) (fB ω) else 0) else 0)
          else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b : B, ∑ a : A, ∑ ω : Ω,
          (if fA ω = a then (if fB ω = b then D.p ω * G (fA ω) (fC ω) (fB ω) else 0) else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun ω _ => by by_cases ha : fA ω = a <;> simp [ha]
    _ = ∑ b : B, ∑ ω : Ω, ∑ a : A,
          (if fA ω = a then (if fB ω = b then D.p ω * G (fA ω) (fC ω) (fB ω) else 0) else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b : B, ∑ ω : Ω, (if fB ω = b then D.p ω * G (fA ω) (fC ω) (fB ω) else 0) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ω _ => by simp
    _ = ∑ ω : Ω, ∑ b : B, (if fB ω = b then D.p ω * G (fA ω) (fC ω) (fB ω) else 0) :=
        Finset.sum_comm
    _ = ∑ ω : Ω, D.p ω * G (fA ω) (fC ω) (fB ω) :=
        Finset.sum_congr rfl fun ω _ => by simp

/-- Symmetry of `condMI`: `I(fA : fC | fB)_D = I(fC : fA | fB)_D`. -/
theorem condMI_swap {Ω A C B : Type*} [Fintype Ω] [Fintype A] [Fintype C] [Fintype B]
    [Nonempty A] [Nonempty C] [Nonempty B] [DecidableEq A] [DecidableEq C] [DecidableEq B]
    (D : ProbDist Ω) (fA : Ω → A) (fC : Ω → C) (fB : Ω → B) :
    condMI D fA fC fB = condMI D fC fA fB := by
  rw [condMI_eq_fiberSum, condMI_eq_fiberSum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h1 : probEvent D (fun ω' => fA ω' = fA ω ∧ fC ω' = fC ω ∧ fB ω' = fB ω) =
      probEvent D (fun ω' => fC ω' = fC ω ∧ fA ω' = fA ω ∧ fB ω' = fB ω) := by
    unfold probEvent; refine Finset.sum_congr rfl fun ω' _ => by
      by_cases hA : fA ω' = fA ω <;> by_cases hC : fC ω' = fC ω <;> by_cases hB : fB ω' = fB ω <;>
        simp [hA, hC, hB]
  rw [h1, mul_comm (probEvent D (fun ω' => fA ω' = fA ω ∧ fB ω' = fB ω))]

/-- **Relabeling invariance of `condMI` (`condMI_congr_iff`):**
any projections inducing the same equivalence relations on the support of `D` have equal `condMI`. -/
theorem condMI_congr_iff {Ω A₁ A₂ C₁ C₂ B₁ B₂ : Type*}
    [Fintype Ω] [Fintype A₁] [Fintype A₂] [Fintype C₁] [Fintype C₂] [Fintype B₁] [Fintype B₂]
    [Nonempty A₁] [Nonempty A₂] [Nonempty C₁] [Nonempty C₂] [Nonempty B₁] [Nonempty B₂]
    [DecidableEq A₁] [DecidableEq A₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq B₁] [DecidableEq B₂]
    (D : ProbDist Ω)
    (fA₁ : Ω → A₁) (fA₂ : Ω → A₂)
    (fC₁ : Ω → C₁) (fC₂ : Ω → C₂)
    (fB₁ : Ω → B₁) (fB₂ : Ω → B₂)
    (hA : ∀ ω₁ ω₂, 0 < D.p ω₁ → 0 < D.p ω₂ → (fA₁ ω₁ = fA₁ ω₂ ↔ fA₂ ω₁ = fA₂ ω₂))
    (hC : ∀ ω₁ ω₂, 0 < D.p ω₁ → 0 < D.p ω₂ → (fC₁ ω₁ = fC₁ ω₂ ↔ fC₂ ω₁ = fC₂ ω₂))
    (hB : ∀ ω₁ ω₂, 0 < D.p ω₁ → 0 < D.p ω₂ → (fB₁ ω₁ = fB₁ ω₂ ↔ fB₂ ω₁ = fB₂ ω₂)) :
    condMI D fA₁ fC₁ fB₁ = condMI D fA₂ fC₂ fB₂ := by
  classical
  rw [condMI_eq_fiberSum, condMI_eq_fiberSum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (D.nonneg ω).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hev : ∀ (P₁ P₂ : Ω → Prop) [DecidablePred P₁] [DecidablePred P₂],
        (∀ ω', 0 < D.p ω' → (P₁ ω' ↔ P₂ ω')) → probEvent D P₁ = probEvent D P₂ := by
      intro P₁ P₂ _ _ hP
      unfold probEvent
      refine Finset.sum_congr rfl fun ω' _ => ?_
      rcases (D.nonneg ω').eq_or_lt with h0' | hpos'
      · simp [← h0']
      · simp [hP ω' hpos']
    have h1 : probEvent D (fun ω' => fA₁ ω' = fA₁ ω ∧ fC₁ ω' = fC₁ ω ∧ fB₁ ω' = fB₁ ω) =
        probEvent D (fun ω' => fA₂ ω' = fA₂ ω ∧ fC₂ ω' = fC₂ ω ∧ fB₂ ω' = fB₂ ω) :=
      hev _ _ fun ω' hpos' => by
        rw [hA ω' ω hpos' hpos, hC ω' ω hpos' hpos, hB ω' ω hpos' hpos]
    have h2 : probEvent D (fun ω' => fB₁ ω' = fB₁ ω) =
        probEvent D (fun ω' => fB₂ ω' = fB₂ ω) :=
      hev _ _ fun ω' hpos' => hB ω' ω hpos' hpos
    have h3 : probEvent D (fun ω' => fA₁ ω' = fA₁ ω ∧ fB₁ ω' = fB₁ ω) =
        probEvent D (fun ω' => fA₂ ω' = fA₂ ω ∧ fB₂ ω' = fB₂ ω) :=
      hev _ _ fun ω' hpos' => by rw [hA ω' ω hpos' hpos, hB ω' ω hpos' hpos]
    have h4 : probEvent D (fun ω' => fC₁ ω' = fC₁ ω ∧ fB₁ ω' = fB₁ ω) =
        probEvent D (fun ω' => fC₂ ω' = fC₂ ω ∧ fB₂ ω' = fB₂ ω) :=
      hev _ _ fun ω' hpos' => by rw [hC ω' ω hpos' hpos, hB ω' ω hpos' hpos]
    rw [h1, h2, h3, h4]

/-- Pushforward invariance of `condMI`: `condMI (mapProbDist π D) fA fC fB = condMI D (fA ∘ π) (fC ∘ π) (fB ∘ π)`. -/
theorem condMI_mapProbDist {Ω Ω' A C B : Type*}
    [Fintype Ω] [Fintype Ω'] [Fintype A] [Fintype C] [Fintype B]
    [Nonempty A] [Nonempty C] [Nonempty B] [DecidableEq Ω'] [DecidableEq A] [DecidableEq C] [DecidableEq B]
    (π : Ω → Ω') (D : ProbDist Ω) (fA : Ω' → A) (fC : Ω' → C) (fB : Ω' → B) :
    condMI (mapProbDist π D) fA fC fB = condMI D (fA ∘ π) (fC ∘ π) (fB ∘ π) := by
  classical
  rw [condMI_eq_fiberSum, condMI_eq_fiberSum]
  unfold mapProbDist
  dsimp only
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hs : ∀ (P : Ω' → Prop) [DecidablePred P],
      probEvent (mapProbDist π D) P = probEvent D (fun ω' => P (π ω')) := fun P _ => by
    unfold probEvent mapProbDist
    dsimp only
    calc ∑ ω' : Ω', (if P ω' then ∑ x : Ω, if π x = ω' then D.p x else 0 else 0)
        = ∑ ω' : Ω', ∑ x : Ω, (if π x = ω' then (if P ω' then D.p x else 0) else 0) := by
          refine Finset.sum_congr rfl fun ω' _ => ?_
          by_cases hP : P ω' <;> simp [hP]
      _ = ∑ x : Ω, ∑ ω' : Ω', (if π x = ω' then (if P ω' then D.p x else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ x : Ω, if P (π x) then D.p x else 0 :=
          Finset.sum_congr rfl fun x _ => by simp
  calc ∑ ω' : Ω', (if π ω = ω' then D.p ω * Real.logb 2
        (probEvent (mapProbDist π D) (fun z => fA z = fA ω' ∧ fC z = fC ω' ∧ fB z = fB ω') *
          probEvent (mapProbDist π D) (fun z => fB z = fB ω') /
          (probEvent (mapProbDist π D) (fun z => fA z = fA ω' ∧ fB z = fB ω') *
           probEvent (mapProbDist π D) (fun z => fC z = fC ω' ∧ fB z = fB ω'))) else 0)
      = D.p ω * Real.logb 2
          (probEvent (mapProbDist π D) (fun z => fA z = fA (π ω) ∧ fC z = fC (π ω) ∧ fB z = fB (π ω)) *
            probEvent (mapProbDist π D) (fun z => fB z = fB (π ω)) /
            (probEvent (mapProbDist π D) (fun z => fA z = fA (π ω) ∧ fB z = fB (π ω)) *
             probEvent (mapProbDist π D) (fun z => fC z = fC (π ω) ∧ fB z = fB (π ω)))) := by
          simp
    _ = D.p ω * Real.logb 2
          (probEvent D (fun x => (fA ∘ π) x = (fA ∘ π) ω ∧ (fC ∘ π) x = (fC ∘ π) ω ∧
            (fB ∘ π) x = (fB ∘ π) ω) *
            probEvent D (fun x => (fB ∘ π) x = (fB ∘ π) ω) /
            (probEvent D (fun x => (fA ∘ π) x = (fA ∘ π) ω ∧ (fB ∘ π) x = (fB ∘ π) ω) *
             probEvent D (fun x => (fC ∘ π) x = (fC ∘ π) ω ∧ (fB ∘ π) x = (fB ∘ π) ω))) := by
          rw [hs (fun z => fA z = fA (π ω) ∧ fC z = fC (π ω) ∧ fB z = fB (π ω)),
            hs (fun z => fB z = fB (π ω)),
            hs (fun z => fA z = fA (π ω) ∧ fB z = fB (π ω)),
            hs (fun z => fC z = fC (π ω) ∧ fB z = fB (π ω))]
          rfl

/-- **Chain Rule for `condMI` (`condMI_chainRule`):**
`I((fA₁, fA₂) : fC | fB)_D = I(fA₁ : fC | fB)_D + I(fA₂ : fC | (fA₁, fB))_D`. -/
theorem condMI_chainRule {Ω A₁ A₂ C B : Type*}
    [Fintype Ω] [Fintype A₁] [Fintype A₂] [Fintype C] [Fintype B]
    [Nonempty A₁] [Nonempty A₂] [Nonempty C] [Nonempty B]
    [DecidableEq A₁] [DecidableEq A₂] [DecidableEq C] [DecidableEq B]
    (D : ProbDist Ω) (fA₁ : Ω → A₁) (fA₂ : Ω → A₂) (fC : Ω → C) (fB : Ω → B) :
    condMI D (fun ω => (fA₁ ω, fA₂ ω)) fC fB =
      condMI D fA₁ fC fB + condMI D fA₂ fC (fun ω => (fA₁ ω, fB ω)) := by
  classical
  rw [condMI_eq_fiberSum, condMI_eq_fiberSum, condMI_eq_fiberSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (D.nonneg ω).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hpos_ev : ∀ P : Ω → Prop, [DecidablePred P] → P ω → 0 < probEvent D P := fun P _ hP => by
      have hle : (if P ω then D.p ω else 0) ≤ ∑ ω' : Ω, (if P ω' then D.p ω' else 0) :=
        Finset.single_le_sum (f := fun ω' => if P ω' then D.p ω' else 0)
          (fun ω' _ => by by_cases h : P ω' <;> simp [h, D.nonneg]) (Finset.mem_univ ω)
      split_ifs at hle
      exact lt_of_lt_of_le hpos hle
    have h12cb : probEvent D (fun ω' => (fA₁ ω', fA₂ ω') = (fA₁ ω, fA₂ ω) ∧ fC ω' = fC ω ∧ fB ω' = fB ω) =
        probEvent D (fun ω' => fA₂ ω' = fA₂ ω ∧ fC ω' = fC ω ∧ (fA₁ ω', fB ω') = (fA₁ ω, fB ω)) := by
      unfold probEvent; refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases h1 : fA₁ ω' = fA₁ ω <;> by_cases h2 : fA₂ ω' = fA₂ ω <;>
        by_cases hc : fC ω' = fC ω <;> by_cases hb : fB ω' = fB ω <;>
        simp [h1, h2, hc, hb]
    have h12b : probEvent D (fun ω' => (fA₁ ω', fA₂ ω') = (fA₁ ω, fA₂ ω) ∧ fB ω' = fB ω) =
        probEvent D (fun ω' => fA₂ ω' = fA₂ ω ∧ (fA₁ ω', fB ω') = (fA₁ ω, fB ω)) := by
      unfold probEvent; refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases h1 : fA₁ ω' = fA₁ ω <;> by_cases h2 : fA₂ ω' = fA₂ ω <;>
        by_cases hb : fB ω' = fB ω <;> simp [h1, h2, hb]
    have h1b : probEvent D (fun ω' => fA₁ ω' = fA₁ ω ∧ fB ω' = fB ω) =
        probEvent D (fun ω' => (fA₁ ω', fB ω') = (fA₁ ω, fB ω)) := by
      unfold probEvent; refine Finset.sum_congr rfl fun ω' _ => ?_
      simp [Prod.ext_iff]
    have hc1b : probEvent D (fun ω' => fC ω' = fC ω ∧ (fA₁ ω', fB ω') = (fA₁ ω, fB ω)) =
        probEvent D (fun ω' => fA₁ ω' = fA₁ ω ∧ fC ω' = fC ω ∧ fB ω' = fB ω) := by
      unfold probEvent; refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases h1 : fA₁ ω' = fA₁ ω <;> by_cases hc : fC ω' = fC ω <;>
        by_cases hb : fB ω' = fB ω <;> simp [h1, hc, hb]
    have p_b_pos : 0 < probEvent D (fun ω' => fB ω' = fB ω) := hpos_ev _ rfl
    have p_cb_pos : 0 < probEvent D (fun ω' => fC ω' = fC ω ∧ fB ω' = fB ω) := hpos_ev _ ⟨rfl, rfl⟩
    have p_1b_pos : 0 < probEvent D (fun ω' => fA₁ ω' = fA₁ ω ∧ fB ω' = fB ω) := hpos_ev _ ⟨rfl, rfl⟩
    have p_1cb_pos : 0 < probEvent D (fun ω' => fA₁ ω' = fA₁ ω ∧ fC ω' = fC ω ∧ fB ω' = fB ω) :=
      hpos_ev _ ⟨rfl, rfl, rfl⟩
    have p_12cb_pos : 0 < probEvent D (fun ω' => (fA₁ ω', fA₂ ω') = (fA₁ ω, fA₂ ω) ∧ fC ω' = fC ω ∧ fB ω' = fB ω) :=
      hpos_ev _ ⟨rfl, rfl, rfl⟩
    have p_12b_pos : 0 < probEvent D (fun ω' => (fA₁ ω', fA₂ ω') = (fA₁ ω, fA₂ ω) ∧ fB ω' = fB ω) :=
      hpos_ev _ ⟨rfl, rfl⟩
    rw [← mul_add]
    congr 1
    rw [← h12cb, ← h12b, ← h1b, hc1b]
    rw [← Real.logb_mul
      (div_pos (mul_pos p_1cb_pos p_b_pos) (mul_pos p_1b_pos p_cb_pos)).ne'
      (div_pos (mul_pos p_12cb_pos p_1b_pos) (mul_pos p_12b_pos p_1cb_pos)).ne']
    congr 1
    field_simp [p_b_pos.ne', p_cb_pos.ne', p_1b_pos.ne', p_1cb_pos.ne', p_12cb_pos.ne', p_12b_pos.ne']

/-- Conditional mutual information vanishes whenever conditional probabilities factorize pointwise. -/
theorem condMI_eq_zero_of_prod {Ω A C B : Type*} [Fintype Ω] [Fintype A] [Fintype C] [Fintype B]
    [Nonempty A] [Nonempty C] [Nonempty B] [DecidableEq A] [DecidableEq C] [DecidableEq B]
    (D : ProbDist Ω) (fA : Ω → A) (fC : Ω → C) (fB : Ω → B)
    (hfac : ∀ ω : Ω, 0 < D.p ω →
      probEvent D (fun ω' => fA ω' = fA ω ∧ fC ω' = fC ω ∧ fB ω' = fB ω) *
        probEvent D (fun ω' => fB ω' = fB ω) =
      probEvent D (fun ω' => fA ω' = fA ω ∧ fB ω' = fB ω) *
        probEvent D (fun ω' => fC ω' = fC ω ∧ fB ω' = fB ω)) :
    condMI D fA fC fB = 0 := by
  classical
  rw [condMI_eq_fiberSum]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rcases (D.nonneg ω).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hpos_ev : ∀ P : Ω → Prop, [DecidablePred P] → P ω → 0 < probEvent D P := fun P _ hP => by
      have hle : (if P ω then D.p ω else 0) ≤ ∑ ω' : Ω, (if P ω' then D.p ω' else 0) :=
        Finset.single_le_sum (f := fun ω' => if P ω' then D.p ω' else 0)
          (fun ω' _ => by by_cases h : P ω' <;> simp [h, D.nonneg]) (Finset.mem_univ ω)
      split_ifs at hle
      exact lt_of_lt_of_le hpos hle
    have p_ab_pos : 0 < probEvent D (fun ω' => fA ω' = fA ω ∧ fB ω' = fB ω) := hpos_ev _ ⟨rfl, rfl⟩
    have p_cb_pos : 0 < probEvent D (fun ω' => fC ω' = fC ω ∧ fB ω' = fB ω) := hpos_ev _ ⟨rfl, rfl⟩
    rw [hfac ω hpos, div_self (mul_pos p_ab_pos p_cb_pos).ne', Real.logb_one, mul_zero]

/-- Product-distribution conditional independence: under `prodProbDist D₁ D₂`, projections of
`p.1` and `p.2` are conditionally independent given any product projection `(fK₁ p.1, fK₂ p.2)`. -/
theorem condMI_prodProbDist_eq_zero {Ω₁ Ω₂ A C K₁ K₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype A] [Fintype C] [Fintype K₁] [Fintype K₂]
    [Nonempty A] [Nonempty C] [Nonempty K₁] [Nonempty K₂]
    [DecidableEq A] [DecidableEq C] [DecidableEq K₁] [DecidableEq K₂]
    (D₁ : ProbDist Ω₁) (D₂ : ProbDist Ω₂)
    (fA : Ω₁ → A) (fC : Ω₂ → C) (fK₁ : Ω₁ → K₁) (fK₂ : Ω₂ → K₂) :
    condMI (prodProbDist D₁ D₂) (fun p => fA p.1) (fun p => fC p.2)
      (fun p => (fK₁ p.1, fK₂ p.2)) = 0 := by
  classical
  refine condMI_eq_zero_of_prod _ _ _ _ fun ⟨ω₁, ω₂⟩ _ => ?_
  have hprod_ev : ∀ (P₁ : Ω₁ → Prop) (P₂ : Ω₂ → Prop) [DecidablePred P₁] [DecidablePred P₂],
      probEvent (prodProbDist D₁ D₂) (fun p => P₁ p.1 ∧ P₂ p.2) =
        probEvent D₁ P₁ * probEvent D₂ P₂ := by
    intro P₁ P₂ _ _
    unfold probEvent prodProbDist
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Ω₁, ∑ y : Ω₂, (if P₁ x ∧ P₂ y then D₁.p x * D₂.p y else 0) =
        (if P₁ x then D₁.p x else 0) * ∑ y : Ω₂, (if P₂ y then D₂.p y else 0) := fun x => by
      by_cases hx : P₁ x
      · simp only [hx, true_and, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by by_cases hy : P₂ y <;> simp [hy]
      · simp [hx]
    simp_rw [h1, ← Finset.sum_mul]
  have e1 : probEvent (prodProbDist D₁ D₂)
      (fun p => fA p.1 = fA ω₁ ∧ fC p.2 = fC ω₂ ∧ (fK₁ p.1, fK₂ p.2) = (fK₁ ω₁, fK₂ ω₂)) =
      probEvent D₁ (fun x => fA x = fA ω₁ ∧ fK₁ x = fK₁ ω₁) *
      probEvent D₂ (fun y => fC y = fC ω₂ ∧ fK₂ y = fK₂ ω₂) := by
    rw [← hprod_ev]
    unfold probEvent
    refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
    by_cases ha : fA x = fA ω₁ <;> by_cases hc : fC y = fC ω₂ <;>
      by_cases hk1 : fK₁ x = fK₁ ω₁ <;> by_cases hk2 : fK₂ y = fK₂ ω₂ <;>
      simp [ha, hc, hk1, hk2]
  have e2 : probEvent (prodProbDist D₁ D₂) (fun p => (fK₁ p.1, fK₂ p.2) = (fK₁ ω₁, fK₂ ω₂)) =
      probEvent D₁ (fun x => fK₁ x = fK₁ ω₁) * probEvent D₂ (fun y => fK₂ y = fK₂ ω₂) := by
    rw [← hprod_ev]
    unfold probEvent
    refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
    simp [Prod.ext_iff]
  have e3 : probEvent (prodProbDist D₁ D₂) (fun p => fA p.1 = fA ω₁ ∧ (fK₁ p.1, fK₂ p.2) = (fK₁ ω₁, fK₂ ω₂)) =
      probEvent D₁ (fun x => fA x = fA ω₁ ∧ fK₁ x = fK₁ ω₁) * probEvent D₂ (fun y => fK₂ y = fK₂ ω₂) := by
    rw [← hprod_ev]
    unfold probEvent
    refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
    simp [Prod.ext_iff, and_assoc]
  have e4 : probEvent (prodProbDist D₁ D₂) (fun p => fC p.2 = fC ω₂ ∧ (fK₁ p.1, fK₂ p.2) = (fK₁ ω₁, fK₂ ω₂)) =
      probEvent D₁ (fun x => fK₁ x = fK₁ ω₁) * probEvent D₂ (fun y => fC y = fC ω₂ ∧ fK₂ y = fK₂ ω₂) := by
    rw [← hprod_ev]
    unfold probEvent
    refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
    by_cases hc : fC y = fC ω₂ <;> by_cases hk1 : fK₁ x = fK₁ ω₁ <;> by_cases hk2 : fK₂ y = fK₂ ω₂ <;>
      simp [hc, hk1, hk2]
  rw [e1, e2, e3, e4]
  ring

/-- `jointProbDist` conditional independence: if the conditional kernel depends on the base `Ω₁`
only through `fK : Ω₁ → K`, then `fA p.1` and `g (fK p.1) p.2` are conditionally independent given `fK p.1`. -/
theorem condMI_jointProbDist_eq_zero {Ω₁ Ω₂ A C K : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype A] [Fintype C] [Fintype K]
    [Nonempty A] [Nonempty C] [Nonempty K] [DecidableEq A] [DecidableEq C] [DecidableEq K]
    (D₁ : ProbDist Ω₁) (fK : Ω₁ → K) (kern : K → ProbDist Ω₂)
    (fA : Ω₁ → A) (g : K → Ω₂ → C) :
    condMI (jointProbDist D₁ (fun x => kern (fK x)))
      (fun p => fA p.1) (fun p => g (fK p.1) p.2) (fun p => fK p.1) = 0 := by
  classical
  refine condMI_eq_zero_of_prod _ _ _ _ fun ⟨ω₁, ω₂⟩ _ => ?_
  let Dtot := jointProbDist D₁ (fun x => kern (fK x))
  have hJ : ∀ (P₁ : Ω₁ → Prop) (P₂ : Ω₂ → Prop) [DecidablePred P₁] [DecidablePred P₂],
      probEvent Dtot (fun p => P₁ p.1 ∧ fK p.1 = fK ω₁ ∧ P₂ p.2) =
        probEvent D₁ (fun x => P₁ x ∧ fK x = fK ω₁) * probEvent (kern (fK ω₁)) P₂ := by
    intro P₁ P₂ _ _
    unfold probEvent Dtot jointProbDist
    rw [Fintype.sum_prod_type]
    calc ∑ x : Ω₁, ∑ y : Ω₂, (if P₁ x ∧ fK x = fK ω₁ ∧ P₂ y then D₁.p x * (kern (fK x)).p y else 0)
        = ∑ x : Ω₁, (if P₁ x ∧ fK x = fK ω₁ then D₁.p x else 0) *
            ∑ y : Ω₂, (if P₂ y then (kern (fK ω₁)).p y else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : P₁ x ∧ fK x = fK ω₁
          · simp only [hx, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by by_cases hy : P₂ y <;> simp [hy]
          · simp only [hx, ↓reduceIte, zero_mul]
            refine Finset.sum_eq_zero fun y _ => ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hx
      _ = _ := by rw [← Finset.sum_mul]
  have e1 : probEvent Dtot
      (fun p => fA p.1 = fA ω₁ ∧ g (fK p.1) p.2 = g (fK ω₁) ω₂ ∧ fK p.1 = fK ω₁) =
      probEvent D₁ (fun x => fA x = fA ω₁ ∧ fK x = fK ω₁) *
      probEvent (kern (fK ω₁)) (fun y => g (fK ω₁) y = g (fK ω₁) ω₂) := by
    rw [← hJ (fun x => fA x = fA ω₁) (fun y => g (fK ω₁) y = g (fK ω₁) ω₂)]
    unfold probEvent
    refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
    by_cases h1 : fA x = fA ω₁ <;> by_cases hk : fK x = fK ω₁ <;> simp [h1, hk]
  have hk_true : probEvent (kern (fK ω₁)) (fun _ => True) = 1 := by
    simp [probEvent, (kern (fK ω₁)).sum_one]
  have e2 : probEvent Dtot (fun p => fK p.1 = fK ω₁) =
      probEvent D₁ (fun x => fK x = fK ω₁) := by
    have h1 : probEvent Dtot (fun p => fK p.1 = fK ω₁) =
        probEvent Dtot (fun p => True ∧ fK p.1 = fK ω₁ ∧ True) := by
      unfold probEvent; refine Finset.sum_congr rfl fun _ _ => by simp
    have h2 : probEvent D₁ (fun x => True ∧ fK x = fK ω₁) =
        probEvent D₁ (fun x => fK x = fK ω₁) := by
      unfold probEvent; refine Finset.sum_congr rfl fun _ _ => by simp
    have hJ2 := hJ (fun _ => True) (fun _ => True)
    rw [h1, show probEvent Dtot (fun p => True ∧ fK p.1 = fK ω₁ ∧ True) =
        probEvent D₁ (fun x => True ∧ fK x = fK ω₁) * probEvent (kern (fK ω₁)) (fun _ => True)
      by simpa [probEvent] using hJ2, hk_true, mul_one, h2]
  have e3 : probEvent Dtot (fun p => fA p.1 = fA ω₁ ∧ fK p.1 = fK ω₁) =
      probEvent D₁ (fun x => fA x = fA ω₁ ∧ fK x = fK ω₁) := by
    have h1 : probEvent Dtot (fun p => fA p.1 = fA ω₁ ∧ fK p.1 = fK ω₁) =
        probEvent Dtot (fun p => fA p.1 = fA ω₁ ∧ fK p.1 = fK ω₁ ∧ True) := by
      unfold probEvent; refine Finset.sum_congr rfl fun _ _ => by simp
    have hJ3 := hJ (fun x => fA x = fA ω₁) (fun _ => True)
    rw [h1, show probEvent Dtot (fun p => fA p.1 = fA ω₁ ∧ fK p.1 = fK ω₁ ∧ True) =
        probEvent D₁ (fun x => fA x = fA ω₁ ∧ fK x = fK ω₁) * probEvent (kern (fK ω₁)) (fun _ => True)
      by simpa [probEvent] using hJ3, hk_true, mul_one]
  have e4 : probEvent Dtot (fun p => g (fK p.1) p.2 = g (fK ω₁) ω₂ ∧ fK p.1 = fK ω₁) =
      probEvent D₁ (fun x => fK x = fK ω₁) *
      probEvent (kern (fK ω₁)) (fun y => g (fK ω₁) y = g (fK ω₁) ω₂) := by
    have h1 : probEvent Dtot (fun p => g (fK p.1) p.2 = g (fK ω₁) ω₂ ∧ fK p.1 = fK ω₁) =
        probEvent Dtot (fun p => True ∧ fK p.1 = fK ω₁ ∧ g (fK ω₁) p.2 = g (fK ω₁) ω₂) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => by
        by_cases hk : fK x = fK ω₁ <;> simp [hk]
    have h2 : probEvent D₁ (fun x => True ∧ fK x = fK ω₁) =
        probEvent D₁ (fun x => fK x = fK ω₁) := by
      unfold probEvent; refine Finset.sum_congr rfl fun _ _ => by simp
    have hJ4 := hJ (fun _ => True) (fun y => g (fK ω₁) y = g (fK ω₁) ω₂)
    rw [h1, show probEvent Dtot (fun p => True ∧ fK p.1 = fK ω₁ ∧ g (fK ω₁) p.2 = g (fK ω₁) ω₂) =
        probEvent D₁ (fun x => True ∧ fK x = fK ω₁) *
          probEvent (kern (fK ω₁)) (fun y => g (fK ω₁) y = g (fK ω₁) ω₂)
      by simpa [probEvent] using hJ4, h2]
  rw [e1, e2, e3, e4]
  ring

/-- Conditioning variable addition monotonicity: if `fA ⊥ fW | fB`, then
`I(fA : fC | fB)_D ≤ I(fA : fC | (fB, fW))_D`. -/
theorem condMI_add_cond {Ω A C B W : Type*}
    [Fintype Ω] [Fintype A] [Fintype C] [Fintype B] [Fintype W]
    [Nonempty A] [Nonempty C] [Nonempty B] [Nonempty W]
    [DecidableEq A] [DecidableEq C] [DecidableEq B] [DecidableEq W]
    (D : ProbDist Ω) (fA : Ω → A) (fC : Ω → C) (fB : Ω → B) (fW : Ω → W)
    (hind : condMI D fA fW fB = 0) :
    condMI D fA fC fB ≤ condMI D fA fC (fun ω => (fB ω, fW ω)) := by
  have hL : condMI D fA (fun ω => (fW ω, fC ω)) fB =
      condMI D fA fW fB + condMI D fA fC (fun ω => (fW ω, fB ω)) := by
    rw [condMI_swap D fA (fun ω => (fW ω, fC ω)) fB,
      condMI_chainRule D fW fC fA fB,
      condMI_swap D fW fA fB,
      condMI_swap D fC fA (fun ω => (fW ω, fB ω))]
  have hR : condMI D fA (fun ω => (fW ω, fC ω)) fB =
      condMI D fA fC fB + condMI D fA fW (fun ω => (fC ω, fB ω)) := by
    rw [condMI_swap D fA (fun ω => (fW ω, fC ω)) fB,
      condMI_congr_iff D (fun ω => (fW ω, fC ω)) (fun ω => (fC ω, fW ω)) fA fA fB fB
        (fun _ _ _ _ => by simp [Prod.ext_iff, and_comm]) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl),
      condMI_chainRule D fC fW fA fB,
      condMI_swap D fC fA fB,
      condMI_swap D fW fA (fun ω => (fC ω, fB ω))]
  have hcongr : condMI D fA fC (fun ω => (fW ω, fB ω)) =
      condMI D fA fC (fun ω => (fB ω, fW ω)) :=
    condMI_congr_iff D fA fA fC fC _ _ (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ => by simp [Prod.ext_iff, and_comm])
  have hnn : 0 ≤ condMI D fA fW (fun ω => (fC ω, fB ω)) := condMI_nonneg _ _ _ _
  linarith [hL, hR, hind, hcongr, hnn]

/-- Conditioning variable dropping monotonicity: if `fC ⊥ fW | (fA, fB)`, then
`I(fA : fC | (fB, fW))_D ≤ I(fA : fC | fB)_D`. -/
theorem condMI_drop_cond {Ω A C B W : Type*}
    [Fintype Ω] [Fintype A] [Fintype C] [Fintype B] [Fintype W]
    [Nonempty A] [Nonempty C] [Nonempty B] [Nonempty W]
    [DecidableEq A] [DecidableEq C] [DecidableEq B] [DecidableEq W]
    (D : ProbDist Ω) (fA : Ω → A) (fC : Ω → C) (fB : Ω → B) (fW : Ω → W)
    (hind : condMI D fC fW (fun ω => (fA ω, fB ω)) = 0) :
    condMI D fA fC (fun ω => (fB ω, fW ω)) ≤ condMI D fA fC fB := by
  have h1 := condMI_chainRule D fW fA fC fB
  have h2 : condMI D (fun ω => (fW ω, fA ω)) fC fB = condMI D (fun ω => (fA ω, fW ω)) fC fB :=
    condMI_congr_iff D _ _ fC fC fB fB
      (fun _ _ _ _ => by simp [Prod.ext_iff, and_comm]) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
  have h3 := condMI_chainRule D fA fW fC fB
  have hcongr1 : condMI D fA fC (fun ω => (fW ω, fB ω)) =
      condMI D fA fC (fun ω => (fB ω, fW ω)) :=
    condMI_congr_iff D fA fA fC fC _ _ (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ => by simp [Prod.ext_iff, and_comm])
  have hcongr2 : condMI D fW fC (fun ω => (fA ω, fB ω)) =
      condMI D fC fW (fun ω => (fA ω, fB ω)) := condMI_swap _ _ _ _
  have hnn : 0 ≤ condMI D fW fC fB := condMI_nonneg _ _ _ _
  linarith [h1, h2, h3, hind, hcongr1, hcongr2, hnn]

/-- Data processing inequality on the left: if `fA' ⊥ fC | (fA, fB)`, then
`I(fA' : fC | fB)_D ≤ I(fA : fC | fB)_D`. -/
theorem condMI_dpi_left {Ω A A' C B : Type*}
    [Fintype Ω] [Fintype A] [Fintype A'] [Fintype C] [Fintype B]
    [Nonempty A] [Nonempty A'] [Nonempty C] [Nonempty B]
    [DecidableEq A] [DecidableEq A'] [DecidableEq C] [DecidableEq B]
    (D : ProbDist Ω) (fA' : Ω → A') (fA : Ω → A) (fC : Ω → C) (fB : Ω → B)
    (hind : condMI D fA' fC (fun ω => (fA ω, fB ω)) = 0) :
    condMI D fA' fC fB ≤ condMI D fA fC fB := by
  have h1 := condMI_chainRule D fA' fA fC fB
  have h2 : condMI D (fun ω => (fA' ω, fA ω)) fC fB = condMI D (fun ω => (fA ω, fA' ω)) fC fB :=
    condMI_congr_iff D _ _ fC fC fB fB
      (fun _ _ _ _ => by simp [Prod.ext_iff, and_comm]) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
  have h3 := condMI_chainRule D fA fA' fC fB
  have hnn : 0 ≤ condMI D fA fC (fun ω => (fA' ω, fB ω)) := condMI_nonneg _ _ _ _
  linarith [h1, h2, h3, hind, hnn]

end CondMICalculus


/-! ## Section 5: Protocol Compilation & Repeated Information Subadditivity -/

section ProtocolCompilation

/-- Canonical bijection `Fin a × Fin b ≃ Fin (a * b)` when `0 < b`. -/
def mulFinEquiv {a b : Nat} (hb : 0 < b) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.1 * b + p.2.1, by
    have h1 : p.1.1 + 1 ≤ a := p.1.isLt
    have h2 : p.2.1 < b := p.2.isLt
    calc p.1.1 * b + p.2.1 < p.1.1 * b + b := Nat.add_lt_add_left h2 _
      _ = (p.1.1 + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b h1⟩
  invFun idx :=
    (⟨idx.1 / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm a b))⟩,
     ⟨idx.1 % b, Nat.mod_lt _ hb⟩)
  left_inv p := by
    have h1 : (p.1.1 * b + p.2.1) / b = p.1.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]
    have h2 : (p.1.1 * b + p.2.1) % b = p.2.1 := by
      rw [Nat.mul_comm p.1.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  right_inv idx := Fin.ext (by simpa [mul_comm] using Nat.div_add_mod idx.1 b)

/-- Join `t` block transcripts `Fin t → Fin C → Bool` into `Fin (t * C) → Bool` (`0 < C`). -/
def joinTranscript {t C : Nat} (hC : 0 < C) (ts : Fin t → Fin C → Bool) : Fin (t * C) → Bool :=
  fun idx => let gc := (mulFinEquiv hC).symm idx; ts gc.1 gc.2

/-- Slice `Fin (t * C) → Bool` into `t` block transcripts `Fin t → Fin C → Bool` (`0 < C`). -/
def sliceTranscript {t C : Nat} (hC : 0 < C) (τ : Fin (t * C) → Bool) : Fin t → Fin C → Bool :=
  fun g c => τ (mulFinEquiv hC (g, c))

/-- `joinTranscript` and `sliceTranscript` form an equivalence `(Fin t → Fin C → Bool) ≃ (Fin (t * C) → Bool)`. -/
def joinSliceEquiv {t C : Nat} (hC : 0 < C) :
    (Fin t → Fin C → Bool) ≃ (Fin (t * C) → Bool) where
  toFun := joinTranscript hC
  invFun := sliceTranscript hC
  left_inv ts := funext fun g => funext fun c => by simp [sliceTranscript, joinTranscript]
  right_inv τ := funext fun idx => by simp [joinTranscript, sliceTranscript]

/-- Current protocol subtree reached after `t` pairs of alternating bits. -/
def nodeAtPrefix {α O : Type} (π : DetCommProtocol α α O) :
    (t : Nat) → (Fin (2 * t) → Bool) → DetCommProtocol α α O
  | 0, _ => π
  | t + 1, prev =>
      match nodeAtPrefix π t (fun j => prev ⟨j.1, by omega⟩) with
      | .leaf o => .leaf o
      | .alice _ l r => if prev ⟨2 * t, by omega⟩ then r else l
      | .bob _ l r => if prev ⟨2 * t + 1, by omega⟩ then r else l

/-- Default leaf extraction along the left spine of a deterministic protocol tree. -/
def detLeafDefault {α O : Type} : DetCommProtocol α α O → O
  | .leaf o => o
  | .alice _ l _ => detLeafDefault l
  | .bob _ l _ => detLeafDefault l

/-- Decode output from a `2 * C`-bit alternating transcript without needing party inputs. -/
def detDecode {α O : Type} (π : DetCommProtocol α α O) (C : Nat) (τ : Fin (2 * C) → Bool) : O :=
  detLeafDefault (nodeAtPrefix π C τ)

/-- Compile a `DetCommProtocol α α O` into a fixed-length `2 * C`-bit alternating private-coin
protocol (`PrivCoin _ = Unit`, Alice owns even bits, Bob owns odd bits). -/
noncomputable def detToPrivCoin {α O : Type} (π : DetCommProtocol α α O) (C : Nat) : PrivCoinProtocol 2 α where
  C := 2 * C
  PrivCoin _ := Unit
  coinDist _ := diracProbDist ()
  owner idx := if idx.1 % 2 = 0 then 0 else 1
  step idx a _ prev :=
    let t := idx.1 / 2
    let prev2t : Fin (2 * t) → Bool := fun j => prev ⟨j.1, by
      have hi := idx.isLt; have hj := j.isLt; omega⟩
    if _ : idx.1 % 2 = 0 then
      match nodeAtPrefix π t prev2t with
      | .alice f _ _ => f a
      | _ => false
    else
      match nodeAtPrefix π t prev2t with
      | .bob g _ _ => g a
      | _ => false

-- Exact prefix invariance of `PrivCoinProtocol.evalPrefix`.
private theorem evalPrefix_lt_eq {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x : Fin k → α) (r : ∀ i, prot.PrivCoin i) :
    ∀ (m₁ m₂ : Nat) (hm₁ : m₁ ≤ prot.C) (hm₂ : m₂ ≤ prot.C) (j : Nat)
      (hj₁ : j < m₁) (hj₂ : j < m₂),
      prot.evalPrefix x r m₁ hm₁ ⟨j, hj₁⟩ = prot.evalPrefix x r m₂ hm₂ ⟨j, hj₂⟩
  | 0, _, _, _, j, hj₁, _ => absurd hj₁ (Nat.not_lt_zero j)
  | m₁ + 1, m₂, hm₁, hm₂, j, hj₁, hj₂ => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj₁) with hlt | heq
      · simp only [PrivCoinProtocol.evalPrefix, Fin.snoc, hlt, ↓reduceDIte]
        exact evalPrefix_lt_eq prot x r m₁ m₂ (Nat.le_of_succ_le hm₁) hm₂ j hlt hj₂
      · subst heq
        induction m₂ with
        | zero => exact absurd hj₂ (Nat.not_lt_zero j)
        | succ m₂ ih =>
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj₂) with hlt2 | heq2
            · simp only [PrivCoinProtocol.evalPrefix, Fin.snoc, hlt2, ↓reduceDIte]
              exact ih (Nat.le_of_succ_le hm₂) hlt2
            · have hm_eq : j = m₂ := heq2
              subst hm_eq
              simp only [PrivCoinProtocol.evalPrefix, Fin.snoc, Nat.lt_irrefl, ↓reduceDIte, cast_eq]

-- Each transcript bit of `evalRun` satisfies `prot.step` on the true prefix of `evalRun`.
private theorem privCoin_evalRun_step {k : Nat} {α : Type*} (prot : PrivCoinProtocol k α)
    (x : Fin k → α) (r : ∀ i, prot.PrivCoin i) (idx : Fin prot.C) :
    prot.evalRun x r idx =
      prot.step idx (x (prot.owner idx)) (r (prot.owner idx))
        (fun j => prot.evalRun x r ⟨j.1, j.isLt.trans idx.isLt⟩) := by
  have h1 := evalPrefix_lt_eq prot x r prot.C (idx.1 + 1) le_rfl idx.isLt idx.1 idx.isLt
    (Nat.lt_succ_self idx.1)
  unfold PrivCoinProtocol.evalRun
  rw [h1]
  simp only [PrivCoinProtocol.evalPrefix, Fin.snoc, Nat.lt_irrefl, ↓reduceDIte, cast_eq]
  congr 1
  funext ⟨j, hj⟩
  exact (evalPrefix_lt_eq prot x r prot.C idx.1 le_rfl (Nat.le_of_lt idx.isLt) j
    (hj.trans idx.isLt) hj).symm

-- Prefix stability: once `nodeAtPrefix π t ...` reaches `.leaf o`, it stays `.leaf o` for all `t' ≥ t`.
private theorem nodeAtPrefix_leaf_mono {α O : Type} (π : DetCommProtocol α α O)
    (τ : Nat → Bool) :
    ∀ (t d : Nat) (o : O),
      nodeAtPrefix π t (fun j => τ j.1) = .leaf o →
      nodeAtPrefix π (t + d) (fun j => τ j.1) = .leaf o
  | t, 0, o, h => h
  | t, d + 1, o, h => by
      have ih := nodeAtPrefix_leaf_mono π τ t d o h
      change nodeAtPrefix π (t + d + 1) (fun j => τ j.1) = .leaf o
      simp only [nodeAtPrefix]
      have heq : (fun j : Fin (2 * (t + d)) => τ (⟨j.1, by omega⟩ : Fin (2 * (t + d + 1))).1) =
          fun j => τ j.1 := rfl
      rw [heq, ih]

-- Transition evaluation for `detToPrivCoin` at even (Alice) indices.
private theorem detToPrivCoin_step_even {α O : Type} (π : DetCommProtocol α α O) (C : Nat)
    (idx : Fin (2 * C)) (he : idx.1 % 2 = 0) (a : α) (r : Unit)
    (prev : Fin idx.1 → Bool) :
    (detToPrivCoin π C).step idx a r prev =
      match nodeAtPrefix π (idx.1 / 2)
          (fun j => prev ⟨j.1, by have := idx.isLt; have := j.isLt; omega⟩) with
      | .alice f _ _ => f a
      | _ => false := by
  simp [detToPrivCoin, he]

-- Transition evaluation for `detToPrivCoin` at odd (Bob) indices.
private theorem detToPrivCoin_step_odd {α O : Type} (π : DetCommProtocol α α O) (C : Nat)
    (idx : Fin (2 * C)) (ho : idx.1 % 2 ≠ 0) (a : α) (r : Unit)
    (prev : Fin idx.1 → Bool) :
    (detToPrivCoin π C).step idx a r prev =
      match nodeAtPrefix π (idx.1 / 2)
          (fun j => prev ⟨j.1, by have := idx.isLt; have := j.isLt; omega⟩) with
      | .bob g _ _ => g a
      | _ => false := by
  simp [detToPrivCoin, ho]

/-- **Exact simulation correctness (`detToPrivCoin_eval_eq`):**
decoding the `2 * C`-bit alternating transcript of `detToPrivCoin π C` on `(a, b)` recovers
`π.eval a b` identically whenever `π.ccCost ≤ C`. -/
theorem detToPrivCoin_eval_eq {α O : Type} (π : DetCommProtocol α α O) (C : Nat)
    (hC : π.ccCost ≤ C) (a b : α) :
    detDecode π C ((detToPrivCoin π C).evalRun ![a, b] (fun _ => ())) = π.eval a b := by
  let prot := detToPrivCoin π C
  let τ : Fin (2 * C) → Bool := prot.evalRun ![a, b] (fun _ => ())
  let τExt : Nat → Bool := fun j => if h : j < 2 * C then τ ⟨j, h⟩ else false
  have hτ_prefix : ∀ (t : Nat) (ht : t ≤ C),
      (fun j : Fin (2 * t) => τ ⟨j.1, by omega⟩) = fun j : Fin (2 * t) => τExt j.1 := fun t ht => by
    funext ⟨j, hj⟩
    have hjc : j < 2 * C := by omega
    simp [τExt, hjc]
  have hstep_run : ∀ (t : Nat) (ht : 2 * t + 1 < 2 * C),
      let cur := nodeAtPrefix π t (fun j => τExt j.1)
      (match cur with
       | .alice f _ _ => τExt (2 * t) = f a
       | .bob g _ _ => τExt (2 * t + 1) = g b
       | _ => True) := by
    intro t ht
    let idx0 : Fin (2 * C) := ⟨2 * t, by omega⟩
    let idx1 : Fin (2 * C) := ⟨2 * t + 1, ht⟩
    have hrun0 := privCoin_evalRun_step prot ![a, b] (fun _ => ()) idx0
    have hrun1 := privCoin_evalRun_step prot ![a, b] (fun _ => ()) idx1
    have hown0 : prot.owner idx0 = 0 := by simp [prot, detToPrivCoin, idx0]
    have hown1 : prot.owner idx1 = 1 := by simp [prot, detToPrivCoin, idx1]
    have hmod0 : idx0.1 % 2 = 0 := by simp [idx0]
    have hmod1 : idx1.1 % 2 ≠ 0 := by simp [idx1]
    have hdiv0 : idx0.1 / 2 = t := by dsimp [idx0]; omega
    have hdiv1 : idx1.1 / 2 = t := by dsimp [idx1]; omega
    rw [hown0] at hrun0
    rw [hown1] at hrun1
    change τ idx0 = (detToPrivCoin π C).step idx0 a () _ at hrun0
    change τ idx1 = (detToPrivCoin π C).step idx1 b () _ at hrun1
    rw [detToPrivCoin_step_even π C idx0 hmod0] at hrun0
    rw [detToPrivCoin_step_odd π C idx1 hmod1] at hrun1
    have hpre0 : (fun j : Fin (2 * (idx0.1 / 2)) =>
        τ ⟨j.1, by have hlim : idx0.1 / 2 ≤ t := hdiv0.le; have := j.isLt; omega⟩) =
        fun j : Fin (2 * (idx0.1 / 2)) => τExt j.1 := by
      funext ⟨j, hj⟩
      have hlim : idx0.1 / 2 ≤ t := hdiv0.le
      have hjc : j < 2 * C := by omega
      simp [τExt, hjc]
    have hpre1 : (fun j : Fin (2 * (idx1.1 / 2)) =>
        τ ⟨j.1, by have hlim : idx1.1 / 2 ≤ t := hdiv1.le; have := j.isLt; omega⟩) =
        fun j : Fin (2 * (idx1.1 / 2)) => τExt j.1 := by
      funext ⟨j, hj⟩
      have hlim : idx1.1 / 2 ≤ t := hdiv1.le
      have hjc : j < 2 * C := by omega
      simp [τExt, hjc]
    have hnode0 : nodeAtPrefix π (idx0.1 / 2) (fun j => τExt j.1) =
        nodeAtPrefix π t (fun j => τExt j.1) := by rw [hdiv0]
    have hnode1 : nodeAtPrefix π (idx1.1 / 2) (fun j => τExt j.1) =
        nodeAtPrefix π t (fun j => τExt j.1) := by rw [hdiv1]
    have hrun0' : τ idx0 =
        match nodeAtPrefix π t (fun j => τExt j.1) with
        | .alice f _ _ => f a
        | _ => false := by
      dsimp only at hrun0
      change τ idx0 =
        match nodeAtPrefix π (idx0.1 / 2)
            (fun j => τ ⟨j.1, by have := idx0.isLt; have := j.isLt; omega⟩) with
        | .alice f _ _ => f a
        | _ => false at hrun0
      rw [hpre0, hnode0] at hrun0
      exact hrun0
    have hrun1' : τ idx1 =
        match nodeAtPrefix π t (fun j => τExt j.1) with
        | .bob g _ _ => g b
        | _ => false := by
      dsimp only at hrun1
      change τ idx1 =
        match nodeAtPrefix π (idx1.1 / 2)
            (fun j => τ ⟨j.1, by have := idx1.isLt; have := j.isLt; omega⟩) with
        | .bob g _ _ => g b
        | _ => false at hrun1
      rw [hpre1, hnode1] at hrun1
      exact hrun1
    have hτe0 : τExt (2 * t) = τ idx0 := by
      simp [τExt, show 2 * t < 2 * C by omega, idx0]
    have hτe1 : τExt (2 * t + 1) = τ idx1 := by
      simp [τExt, ht, idx1]
    rw [hτe0, hτe1]
    cases hcur_node : nodeAtPrefix π t (fun j => τExt j.1) with
    | leaf o => trivial
    | alice f l r =>
        have hp : τ idx0 = f a := by rw [hrun0', hcur_node]
        exact hp
    | bob g l r =>
        have hp : τ idx1 = g b := by rw [hrun1', hcur_node]
        exact hp
  have hind : ∀ (π₀ : DetCommProtocol α α O) (t : Nat), t + π₀.ccCost ≤ C →
      nodeAtPrefix π t (fun j => τExt j.1) = π₀ →
      nodeAtPrefix π (t + π₀.ccCost) (fun j => τExt j.1) = .leaf (π₀.eval a b) := by
    intro π₀
    induction π₀ with
    | leaf o =>
        intro t _ hcur
        simpa [DetCommProtocol.ccCost, DetCommProtocol.eval] using hcur
    | alice f l r ihL ihR =>
        intro t ht hcur
        have ht1 : 2 * t + 1 < 2 * C := by simp only [DetCommProtocol.ccCost] at ht; omega
        have hs := hstep_run t ht1
        rw [hcur] at hs
        have hnext : nodeAtPrefix π (t + 1) (fun j => τExt j.1) =
            if f a then r else l := by
          simp only [nodeAtPrefix]
          have hpre : (fun j : Fin (2 * t) => τExt (⟨j.1, by omega⟩ : Fin (2 * (t + 1))).1) =
              fun j => τExt j.1 := rfl
          simp only [hcur, hs]
        by_cases hfa : f a
        · simp only [hfa, ↓reduceIte] at hnext
          have hr_le : (t + 1) + r.ccCost ≤ C := by
            simp only [DetCommProtocol.ccCost] at ht; omega
          have hreach := ihR (t + 1) hr_le hnext
          have hdiff : t + (DetCommProtocol.alice f l r).ccCost =
              ((t + 1) + r.ccCost) + ((DetCommProtocol.alice f l r).ccCost - 1 - r.ccCost) := by
            simp only [DetCommProtocol.ccCost]; omega
          rw [hdiff]
          have hmono := nodeAtPrefix_leaf_mono π τExt ((t + 1) + r.ccCost)
            ((DetCommProtocol.alice f l r).ccCost - 1 - r.ccCost) (r.eval a b) hreach
          simpa [DetCommProtocol.eval, hfa] using hmono
        · simp only [hfa, Bool.false_eq_true, ↓reduceIte] at hnext
          have hl_le : (t + 1) + l.ccCost ≤ C := by
            simp only [DetCommProtocol.ccCost] at ht; omega
          have hreach := ihL (t + 1) hl_le hnext
          have hdiff : t + (DetCommProtocol.alice f l r).ccCost =
              ((t + 1) + l.ccCost) + ((DetCommProtocol.alice f l r).ccCost - 1 - l.ccCost) := by
            simp only [DetCommProtocol.ccCost]; omega
          rw [hdiff]
          have hmono := nodeAtPrefix_leaf_mono π τExt ((t + 1) + l.ccCost)
            ((DetCommProtocol.alice f l r).ccCost - 1 - l.ccCost) (l.eval a b) hreach
          simpa [DetCommProtocol.eval, hfa] using hmono
    | bob g l r ihL ihR =>
        intro t ht hcur
        have ht1 : 2 * t + 1 < 2 * C := by simp only [DetCommProtocol.ccCost] at ht; omega
        have hs := hstep_run t ht1
        rw [hcur] at hs
        have hnext : nodeAtPrefix π (t + 1) (fun j => τExt j.1) =
            if g b then r else l := by
          simp only [nodeAtPrefix]
          have hpre : (fun j : Fin (2 * t) => τExt (⟨j.1, by omega⟩ : Fin (2 * (t + 1))).1) =
              fun j => τExt j.1 := rfl
          simp only [hcur, hs]
        by_cases hgb : g b
        · simp only [hgb, ↓reduceIte] at hnext
          have hr_le : (t + 1) + r.ccCost ≤ C := by
            simp only [DetCommProtocol.ccCost] at ht; omega
          have hreach := ihR (t + 1) hr_le hnext
          have hdiff : t + (DetCommProtocol.bob g l r).ccCost =
              ((t + 1) + r.ccCost) + ((DetCommProtocol.bob g l r).ccCost - 1 - r.ccCost) := by
            simp only [DetCommProtocol.ccCost]; omega
          rw [hdiff]
          have hmono := nodeAtPrefix_leaf_mono π τExt ((t + 1) + r.ccCost)
            ((DetCommProtocol.bob g l r).ccCost - 1 - r.ccCost) (r.eval a b) hreach
          simpa [DetCommProtocol.eval, hgb] using hmono
        · simp only [hgb, Bool.false_eq_true, ↓reduceIte] at hnext
          have hl_le : (t + 1) + l.ccCost ≤ C := by
            simp only [DetCommProtocol.ccCost] at ht; omega
          have hreach := ihL (t + 1) hl_le hnext
          have hdiff : t + (DetCommProtocol.bob g l r).ccCost =
              ((t + 1) + l.ccCost) + ((DetCommProtocol.bob g l r).ccCost - 1 - l.ccCost) := by
            simp only [DetCommProtocol.ccCost]; omega
          rw [hdiff]
          have hmono := nodeAtPrefix_leaf_mono π τExt ((t + 1) + l.ccCost)
            ((DetCommProtocol.bob g l r).ccCost - 1 - l.ccCost) (l.eval a b) hreach
          simpa [DetCommProtocol.eval, hgb] using hmono
  have hfin := hind π 0 (by omega) rfl
  have hC_eq : C = (0 + π.ccCost) + (C - π.ccCost) := by omega
  have hleaf := nodeAtPrefix_leaf_mono π τExt (0 + π.ccCost) (C - π.ccCost) (π.eval a b) hfin
  rw [← hC_eq] at hleaf
  unfold detDecode
  have hτ_all : τ = fun j : Fin (2 * C) => τExt j.1 := hτ_prefix C le_rfl
  change detLeafDefault (nodeAtPrefix π C τ) = π.eval a b
  rw [hτ_all, hleaf]
  rfl

/-- `detToPrivCoin` transcript distribution is a point mass on `evalRun ![a, b] (fun _ => ())`. -/
theorem detToPrivCoin_transcriptDist {α O : Type} (π : DetCommProtocol α α O) (C : Nat)
    (a b : α) :
    (detToPrivCoin π C).transcriptDist ![a, b] =
      diracProbDist ((detToPrivCoin π C).evalRun ![a, b] (fun _ => ())) := by
  classical
  let r0 : ∀ i : Fin 2, (detToPrivCoin π C).PrivCoin i := fun _ => ()
  have : ∀ i : Fin 2, Subsingleton ((detToPrivCoin π C).PrivCoin i) :=
    fun _ => inferInstanceAs (Subsingleton Unit)
  have : Subsingleton (∀ i : Fin 2, (detToPrivCoin π C).PrivCoin i) :=
    ⟨fun r₁ r₂ => funext fun _ => Subsingleton.elim _ _⟩
  ext τ
  change (PrivCoinProtocol.transcriptDist (detToPrivCoin π C) ![a, b]).p τ =
    (diracProbDist ((detToPrivCoin π C).evalRun ![a, b] r0)).p τ
  unfold PrivCoinProtocol.transcriptDist mapProbDist diracProbDist
  dsimp only
  rw [Finset.sum_eq_single r0]
  · have hpi1 : (Dinur23HellingerAndMissingElementCore.piProbDist
        (detToPrivCoin π C).PrivCoin (detToPrivCoin π C).coinDist).p r0 = 1 :=
      Dinur23HellingerAndMissingElementCore.probDist_subsingleton_p_eq_one _ _
    rw [hpi1]
    split_ifs <;> simp_all [eq_comm]
  · intro r _ hne; exact absurd (Subsingleton.elim r r0) hne
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Coordinate marginal of `iidProbDist α k D` at index `g : Fin k` equals `D`. -/
theorem sum_iidProbDist_coord {α : Type*} [Fintype α] (D : ProbDist α)
    (k : Nat) (g : Fin k) (f : α → ℝ) :
    ∑ r : Fin k → α, (iidProbDist α k D).p r * f (r g) = ∑ a : α, D.p a * f a := by
  induction k with
  | zero => exact Fin.elim0 g
  | succ k ih =>
      let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
        { toFun := fun r => (r 0, fun i => r i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun r => funext fun i => by cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Fintype.sum_equiv e.symm (fun p : α × (Fin k → α) =>
          (iidProbDist α (k + 1) D).p (e.symm p) * f (e.symm p g)) _ (fun _ => rfl),
        Fintype.sum_prod_type]
      cases g using Fin.cases with
      | zero =>
          simp only [e, iidProbDist, Equiv.coe_fn_symm_mk, Fin.cases_zero]
          calc ∑ a : α, ∑ rt : Fin k → α, (D.p a * (iidProbDist α k D).p rt) * f a
              = ∑ a : α, (D.p a * f a) * ∑ rt : Fin k → α, (iidProbDist α k D).p rt := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun rt _ => by ring
            _ = ∑ a : α, D.p a * f a := by
                refine Finset.sum_congr rfl fun a _ => by rw [(iidProbDist α k D).sum_one, mul_one]
      | succ g =>
          simp only [e, iidProbDist, Equiv.coe_fn_symm_mk, Fin.cases_succ]
          calc ∑ a : α, ∑ rt : Fin k → α, (D.p a * (iidProbDist α k D).p rt) * f (rt g)
              = (∑ a : α, D.p a) * ∑ rt : Fin k → α, (iidProbDist α k D).p rt * f (rt g) := by
                rw [Finset.sum_mul_sum]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun rt _ => by ring
            _ = ∑ a : α, D.p a * f a := by rw [D.sum_one, one_mul, ih g]

/-- `k`-fold independent repetition of `P : PubCoinProtocol 2 α` (`hC : 0 < P.C`) outputting
`decide (thresh ≤ #{ g : Fin k | P_g outputs true })`. -/
@[reducible] noncomputable def repeatPubCoin {α : Type*} (P : PubCoinProtocol 2 α) (hC : 0 < P.C)
    (k thresh : Nat) : PubCoinProtocol 2 α where
  C := k * P.C
  PubCoin := Fin k → P.PubCoin
  pubDist := iidProbDist P.PubCoin k P.pubDist
  PrivCoin i := Fin k → P.PrivCoin i
  coinDist i := iidProbDist (P.PrivCoin i) k (P.coinDist i)
  owner idx := P.owner ((mulFinEquiv hC).symm idx).2
  step r_vec idx x_p priv_vec pre :=
    let gc := (mulFinEquiv hC).symm idx
    let g := gc.1
    let c := gc.2
    let subPre : Fin c.1 → Bool := fun j => pre ⟨g.1 * P.C + j.1, by
      have hj := j.isLt; have hc := c.isLt; have hi := idx.isLt
      have hmul : g.1 * P.C + c.1 = idx.1 := congrArg Fin.val ((mulFinEquiv hC).right_inv idx)
      omega⟩
    P.step (r_vec g) c x_p (priv_vec g) subPre
  out r_vec τ :=
    let agg : (Fin k → Bool) → Bool := fun bs =>
      decide (thresh ≤ (Finset.univ.filter fun g : Fin k => bs g = true).card)
    mapProbDist agg (prodSeqProbDist Bool k fun g => P.out (r_vec g) (sliceTranscript hC τ g))

-- Transcript distribution factorization for `repeatPubCoin`.
private theorem repeatPubCoin_transcriptDist_eq {α : Type*} {P : PubCoinProtocol 2 α}
    (hC : 0 < P.C) (k thresh : Nat) (r_vec : Fin k → P.PubCoin) (x : Fin 2 → α)
    (τ : Fin (k * P.C) → Bool) :
    (((repeatPubCoin P hC k thresh).fixPub r_vec).prot.transcriptDist x).p τ =
      ∏ g : Fin k, ((P.fixPub (r_vec g)).prot.transcriptDist x).p (sliceTranscript hC τ g) := by
  have hstep_congr : ∀ {r_g₁ r_g₂ : P.PubCoin} (_ : r_g₁ = r_g₂) {c₁ c₂ : Fin P.C} (_ : c₁ = c₂)
      {x₁ x₂ : α} (_ : x₁ = x₂)
      {rp₁ : P.PrivCoin (P.owner c₁)} {rp₂ : P.PrivCoin (P.owner c₂)} (_ : HEq rp₁ rp₂)
      {pre₁ : Fin c₁.1 → Bool} {pre₂ : Fin c₂.1 → Bool}
      (_ : ∀ m (hm₁ : m < c₁.1) (hm₂ : m < c₂.1), pre₁ ⟨m, hm₁⟩ = pre₂ ⟨m, hm₂⟩),
      P.step r_g₁ c₁ x₁ rp₁ pre₁ = P.step r_g₂ c₂ x₂ rp₂ pre₂ := by
    intro rg1 rg2 hrg c1 c2 hc x1 x2 hx rp1 rp2 hrp pre1 pre2 hpre
    subst hrg; subst hc; subst hx; cases eq_of_heq hrp; congr 1; funext ⟨m, hm⟩; exact hpre m hm hm
  have hL_rect := privCoinProtocol_rect ((repeatPubCoin P hC k thresh).fixPub r_vec).prot x τ
  have hR_rect : ∀ g : Fin k,
      ((P.fixPub (r_vec g)).prot.transcriptDist x).p (sliceTranscript hC τ g) =
        ∏ i : Fin 2, (P.fixPub (r_vec g)).prot.partyProb i (x i) (sliceTranscript hC τ g) :=
    fun g => privCoinProtocol_rect (P.fixPub (r_vec g)).prot x (sliceTranscript hC τ g)
  have heq_rec_symm : ∀ {ι : Type} {f : ι → Type} {a b : ι} (h : b = a) (v : f a),
      HEq (h ▸ v) v := fun h v => by subst h; rfl
  have heq_rec_pi : ∀ {i₁ i₂ : Fin 2} (h : i₂ = i₁) (f : Fin k → P.PrivCoin i₁) (g : Fin k),
      HEq ((h ▸ f) g) (f g) := fun h f g => by subst h; rfl
  have hprob_eq : ∀ i : Fin 2,
      (((repeatPubCoin P hC k thresh).fixPub r_vec).prot.partyProb i (x i) τ) =
        ∏ g : Fin k, ((P.fixPub (r_vec g)).prot.partyProb i (x i) (sliceTranscript hC τ g)) := fun i => by
    classical
    have hag_iff : ∀ r_p : Fin k → P.PrivCoin i,
        ((repeatPubCoin P hC k thresh).fixPub r_vec).prot.agrees i (x i) r_p τ ↔
          ∀ g : Fin k, (P.fixPub (r_vec g)).prot.agrees i (x i) (r_p g)
            (sliceTranscript hC τ g) := fun r_p => by
      constructor
      · intro hagg g (c : Fin P.C) hc
        change (P.fixPub (r_vec g)).prot.owner c = i at hc
        dsimp only [PubCoinProtocol.fixPub] at hc ⊢
        let idx := mulFinEquiv hC (g, c)
        have hidx_inv : (mulFinEquiv hC).symm idx = (g, c) := (mulFinEquiv hC).left_inv (g, c)
        have hown : ((repeatPubCoin P hC k thresh).fixPub r_vec).prot.owner idx = i := by
          dsimp only [PubCoinProtocol.fixPub, repeatPubCoin]; rw [hidx_inv]; exact hc
        have hst := hagg idx hown
        dsimp only [PubCoinProtocol.fixPub, repeatPubCoin] at hst
        have hτ : τ idx = sliceTranscript hC τ g c := rfl
        calc sliceTranscript hC τ g c = τ idx := hτ.symm
          _ = P.step (r_vec ((mulFinEquiv hC).symm idx).1) ((mulFinEquiv hC).symm idx).2
                (x i) _ _ := hst
          _ = P.step (r_vec g) c (x i) (hc ▸ r_p g)
                (fun j => sliceTranscript hC τ g ⟨j.1, j.isLt.trans c.isLt⟩) := by
              refine hstep_congr (congrArg r_vec (congrArg Prod.fst hidx_inv))
                (congrArg Prod.snd hidx_inv) rfl ?_ ?_
              · have hg_eq : ((mulFinEquiv hC).symm idx).1 = g := congrArg Prod.fst hidx_inv
                have h1 := heq_rec_pi hown r_p ((mulFinEquiv hC).symm idx).1
                have h2 : HEq (r_p ((mulFinEquiv hC).symm idx).1) (r_p g) := by
                  rw [hg_eq]
                exact HEq.trans h1 (HEq.trans h2 (heq_rec_symm hc (r_p g)).symm)
              · intro m _ _
                dsimp only [sliceTranscript]
                have hadd : ((mulFinEquiv hC).symm idx).1.1 * P.C + m = g.1 * P.C + m := by
                  rw [hidx_inv]
                exact congrArg τ (Fin.ext hadd)
      · intro hagg idx hown
        let gc := (mulFinEquiv hC).symm idx
        have hown_gc : P.owner gc.2 = i := hown
        have haggc := hagg gc.1 gc.2 hown_gc
        dsimp only [PubCoinProtocol.fixPub] at haggc
        have hτ : τ idx = sliceTranscript hC τ gc.1 gc.2 := by
          have hid : idx = mulFinEquiv hC gc := ((mulFinEquiv hC).right_inv idx).symm
          calc τ idx = τ (mulFinEquiv hC gc) := congrArg τ hid
            _ = sliceTranscript hC τ gc.1 gc.2 := rfl
        calc τ idx = sliceTranscript hC τ gc.1 gc.2 := hτ
          _ = P.step (r_vec gc.1) gc.2 (x i) (hown_gc ▸ r_p gc.1)
                (fun j => sliceTranscript hC τ gc.1 ⟨j.1, j.isLt.trans gc.2.isLt⟩) := haggc
          _ = ((repeatPubCoin P hC k thresh).fixPub r_vec).prot.step idx (x i) (hown ▸ r_p)
                (fun j => τ ⟨j.1, j.isLt.trans idx.isLt⟩) := by
              dsimp only [PubCoinProtocol.fixPub, repeatPubCoin]
              refine hstep_congr rfl rfl rfl ?_ fun _ _ _ => rfl
              exact HEq.trans (heq_rec_symm hown_gc (r_p gc.1)) (heq_rec_pi hown r_p _).symm
    have hcd : ∀ r_p : Fin k → P.PrivCoin i,
        (((repeatPubCoin P hC k thresh).fixPub r_vec).prot.coinDist i).p r_p =
          ∏ g : Fin k, (P.coinDist i).p (r_p g) := fun r_p => by
      change (iidProbDist (P.PrivCoin i) k (P.coinDist i)).p r_p = _
      rw [← prodSeqProbDist_const_eq_iid, prodSeqProbDist_p_eq]
    have hlhs : Dinur23HellingerAndMissingElementCore.PrivCoinProtocol.partyProb
          ((repeatPubCoin P hC k thresh).fixPub r_vec).prot i (x i) τ =
        ∑ r_p : Fin k → P.PrivCoin i, ∏ g : Fin k,
          (if (P.fixPub (r_vec g)).prot.agrees i (x i) (r_p g) (sliceTranscript hC τ g) then
            (P.coinDist i).p (r_p g) else 0) := by
      unfold Dinur23HellingerAndMissingElementCore.PrivCoinProtocol.partyProb probEvent
      refine Finset.sum_congr rfl fun r_p _ => ?_
      rw [hcd r_p]
      by_cases ha : ((repeatPubCoin P hC k thresh).fixPub r_vec).prot.agrees i (x i) r_p τ
      · have hAll := (hag_iff r_p).mp ha
        split_ifs with h'
        · exact Finset.prod_congr rfl fun g _ => by simp [hAll g]
        · exact absurd ha h'
      · have hNot : ¬ ∀ g, (P.fixPub (r_vec g)).prot.agrees i (x i) (r_p g) (sliceTranscript hC τ g) :=
          fun hg => ha ((hag_iff r_p).mpr hg)
        push Not at hNot
        obtain ⟨g0, hg0⟩ := hNot
        split_ifs with h'
        · exact absurd h' ha
        · symm
          exact Finset.prod_eq_zero (Finset.mem_univ g0) (by simp [hg0])
    have hrhs : (∏ g : Fin k, (P.fixPub (r_vec g)).prot.partyProb i (x i) (sliceTranscript hC τ g)) =
        ∑ r_p : Fin k → P.PrivCoin i, ∏ g : Fin k,
          (if (P.fixPub (r_vec g)).prot.agrees i (x i) (r_p g) (sliceTranscript hC τ g) then
            (P.coinDist i).p (r_p g) else 0) := by
      unfold Dinur23HellingerAndMissingElementCore.PrivCoinProtocol.partyProb probEvent
      exact Fintype.prod_sum fun g r =>
        if (P.fixPub (r_vec g)).prot.agrees i (x i) r (sliceTranscript hC τ g) then
          (P.coinDist i).p r else 0
    exact hlhs.trans hrhs.symm
  have hprodL := Fin.prod_univ_two fun i : Fin 2 =>
    ((repeatPubCoin P hC k thresh).fixPub r_vec).prot.partyProb i (x i) τ
  have hprodR : (∏ g : Fin k, ((P.fixPub (r_vec g)).prot.transcriptDist x).p (sliceTranscript hC τ g)) =
      (∏ g : Fin k, (P.fixPub (r_vec g)).prot.partyProb 0 (x 0) (sliceTranscript hC τ g)) *
      (∏ g : Fin k, (P.fixPub (r_vec g)).prot.partyProb 1 (x 1) (sliceTranscript hC τ g)) := by
    calc (∏ g : Fin k, ((P.fixPub (r_vec g)).prot.transcriptDist x).p (sliceTranscript hC τ g))
        = ∏ g : Fin k, ∏ i : Fin 2, (P.fixPub (r_vec g)).prot.partyProb i (x i) (sliceTranscript hC τ g) :=
            Finset.prod_congr rfl fun g _ => hR_rect g
      _ = ∏ g : Fin k, ((P.fixPub (r_vec g)).prot.partyProb 0 (x 0) (sliceTranscript hC τ g) *
            (P.fixPub (r_vec g)).prot.partyProb 1 (x 1) (sliceTranscript hC τ g)) :=
            Finset.prod_congr rfl fun g _ => Fin.prod_univ_two _
      _ = _ := Finset.prod_mul_distrib
  calc (((repeatPubCoin P hC k thresh).fixPub r_vec).prot.transcriptDist x).p τ
      = ∏ i : Fin 2, ((repeatPubCoin P hC k thresh).fixPub r_vec).prot.partyProb i (x i) τ := hL_rect
    _ = ((repeatPubCoin P hC k thresh).fixPub r_vec).prot.partyProb 0 (x 0) τ *
        ((repeatPubCoin P hC k thresh).fixPub r_vec).prot.partyProb 1 (x 1) τ := hprodL
    _ = (∏ g : Fin k, (P.fixPub (r_vec g)).prot.partyProb 0 (x 0) (sliceTranscript hC τ g)) *
        (∏ g : Fin k, (P.fixPub (r_vec g)).prot.partyProb 1 (x 1) (sliceTranscript hC τ g)) := by
        rw [hprob_eq 0, hprob_eq 1]
    _ = ∏ g : Fin k, ((P.fixPub (r_vec g)).prot.transcriptDist x).p (sliceTranscript hC τ g) := hprodR.symm

-- Pointwise factorization of marginal from `prodSeqProbDist` at a single coordinate `g`.
private theorem sum_prodSeqProbDist_coord_eq {β : Type*} [Fintype β] [DecidableEq β]
    (k : Nat) (Ds : Fin k → ProbDist β) (g : Fin k) (b₀ : β) :
    ∑ ts : Fin k → β, (if ts g = b₀ then ∏ j : Fin k, (Ds j).p (ts j) else 0) = (Ds g).p b₀ := by
  let e : (Fin k → β) ≃ β × ({j : Fin k // j ≠ g} → β) :=
    { toFun := fun ts => (ts g, fun j => ts j.1)
      invFun := fun p j => if h : j = g then p.1 else p.2 ⟨j, h⟩
      left_inv := fun ts => funext fun j => by
        by_cases h : j = g
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨x, r⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
  rw [← Fintype.sum_equiv e.symm (fun p : β × ({j : Fin k // j ≠ g} → β) =>
      if (e.symm p) g = b₀ then ∏ j : Fin k, (Ds j).p ((e.symm p) j) else 0) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  have hg_eval : ∀ (x : β) (r : {j : Fin k // j ≠ g} → β), (e.symm (x, r)) g = x := fun _ _ => by
    simp [e]
  have hprod_split : ∀ (x : β) (r : {j : Fin k // j ≠ g} → β),
      ∏ j : Fin k, (Ds j).p ((e.symm (x, r)) j) =
        (Ds g).p x * ∏ j : {j : Fin k // j ≠ g}, (Ds j.1).p (r j) := by
    intro x r
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g)]
    congr 1
    · rw [hg_eval]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase g) (fun j => (Ds j).p ((e.symm (x, r)) j))]
      refine Fintype.prod_equiv
        { toFun := fun j : {j : Fin k // j ∈ Finset.univ.erase g} =>
            ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          invFun := fun j : {j : Fin k // j ≠ g} =>
            ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
        _ _ fun j => by simp [e, (Finset.mem_erase.mp j.2).1]
  simp_rw [hg_eval, hprod_split]
  rw [Finset.sum_eq_single b₀]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hrest : ∑ r : {j : Fin k // j ≠ g} → β,
        ∏ j : {j : Fin k // j ≠ g}, (Ds j.1).p (r j) = 1 := by
      rw [← Fintype.prod_sum (fun j : {j : Fin k // j ≠ g} => fun u => (Ds j.1).p u)]
      exact Finset.prod_eq_one fun j _ => (Ds j.1).sum_one
    rw [hrest, mul_one]
  · intro x _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

-- Fixed-seed transcript distribution typed explicitly on `Fin P.C → Bool`.
private noncomputable def fixedTranscriptDist {α : Type*} (P : PubCoinProtocol 2 α)
    (r : P.PubCoin) (x : Fin 2 → α) : ProbDist (Fin P.C → Bool) :=
  (P.fixPub r).prot.transcriptDist x

-- Fixed-seed two-party joint distribution typed explicitly on `(α × α) × (Fin P.C → Bool)`.
private noncomputable def fixedTwoPartyJoint {α : Type*} [Fintype α]
    (P : PubCoinProtocol 2 α) (r : P.PubCoin) (μ : ProbDist (α × α)) :
    ProbDist ((α × α) × (Fin P.C → Bool)) :=
  jointProbDist μ fun xy => fixedTranscriptDist P r ![xy.1, xy.2]

-- Factor `repeatPubCoin` single fixed-seed output distribution on deterministic `(a, b)`.
private theorem repeatPubCoin_fixPub_evalOutDist {α : Type*} {P : PubCoinProtocol 2 α}
    (hC : 0 < P.C) (k thresh : Nat) (r_vec : Fin k → P.PubCoin) (a b : α) :
    ((repeatPubCoin P hC k thresh).fixPub r_vec).evalOutDist ![a, b] =
      mapProbDist (fun bs : Fin k → Bool =>
        decide (thresh ≤ (Finset.univ.filter fun g : Fin k => bs g = true).card))
        (prodSeqProbDist Bool k fun g => (P.fixPub (r_vec g)).evalOutDist ![a, b]) := by
  classical
  let agg : (Fin k → Bool) → Bool := fun bs =>
    decide (thresh ≤ (Finset.univ.filter fun g : Fin k => bs g = true).card)
  let eτ : (Fin k → Fin P.C → Bool) ≃ (Fin (k * P.C) → Bool) := joinSliceEquiv (t := k) hC
  ext outb
  have hlhs : (((repeatPubCoin P hC k thresh).fixPub r_vec).evalOutDist ![a, b]).p outb =
      ∑ ts : Fin k → Fin P.C → Bool,
        (((repeatPubCoin P hC k thresh).fixPub r_vec).prot.transcriptDist ![a, b]).p (eτ ts) *
          ∑ bs : Fin k → Bool, (if agg bs = outb then
            (prodSeqProbDist Bool k fun g => P.out (r_vec g) (ts g)).p bs else 0) := by
    unfold PrivProtocolWithOut.evalOutDist bindProbDist
    refine (Fintype.sum_equiv eτ _ _ fun ts => ?_).symm
    have hsl' : sliceTranscript hC (eτ ts) = ts := eτ.left_inv ts
    have hout' : (((repeatPubCoin P hC k thresh).fixPub r_vec).out (eτ ts)).p outb =
        ∑ bs : Fin k → Bool, (if agg bs = outb then
          (prodSeqProbDist Bool k fun g => P.out (r_vec g) (ts g)).p bs else 0) := by
      change (mapProbDist agg
        (prodSeqProbDist Bool k fun g => P.out (r_vec g) (sliceTranscript hC (eτ ts) g))).p outb = _
      rw [hsl']
      rfl
    rw [hout']
  rw [hlhs]
  unfold mapProbDist
  dsimp only
  have htr : ∀ ts : Fin k → Fin P.C → Bool,
      (((repeatPubCoin P hC k thresh).fixPub r_vec).prot.transcriptDist ![a, b]).p (eτ ts) =
        ∏ g : Fin k, ((P.fixPub (r_vec g)).prot.transcriptDist ![a, b]).p (ts g) := fun ts => by
    have h1 := repeatPubCoin_transcriptDist_eq hC k thresh r_vec ![a, b] (eτ ts)
    have h2 : ∀ g, sliceTranscript hC (eτ ts) g = ts g := fun g => congrFun (eτ.left_inv ts) g
    rw [h1]
    exact Finset.prod_congr rfl fun g _ => by
      change (fixedTranscriptDist P (r_vec g) ![a, b]).p (sliceTranscript hC (eτ ts) g) =
        (fixedTranscriptDist P (r_vec g) ![a, b]).p (ts g)
      rw [h2 g]
  simp_rw [htr, prodSeqProbDist_p_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bs _ => ?_
  by_cases hagg : agg bs = outb
  · have hagg' : decide (thresh ≤ (Finset.univ.filter fun g : Fin k => bs g = true).card) = outb := hagg
    simp only [hagg, hagg', ↓reduceIte]
    have hprod_mul : ∀ ts : Fin k → Fin P.C → Bool,
        (∏ g : Fin k, ((P.fixPub (r_vec g)).prot.transcriptDist ![a, b]).p (ts g)) *
          ∏ g : Fin k, (P.out (r_vec g) (ts g)).p (bs g) =
          ∏ g : Fin k, ((P.fixPub (r_vec g)).prot.transcriptDist ![a, b]).p (ts g) *
            (P.out (r_vec g) (ts g)).p (bs g) :=
      fun _ => (Finset.prod_mul_distrib).symm
    simp_rw [hprod_mul]
    rw [← Fintype.prod_sum (fun g : Fin k => fun τ_g : Fin P.C → Bool =>
      ((P.fixPub (r_vec g)).prot.transcriptDist ![a, b]).p τ_g * (P.out (r_vec g) τ_g).p (bs g))]
    refine Finset.prod_congr rfl fun g _ => ?_
    unfold PrivProtocolWithOut.evalOutDist bindProbDist
    dsimp only [PubCoinProtocol.fixPub]
    rfl
  · have hagg' : decide (thresh ≤ (Finset.univ.filter fun g : Fin k => bs g = true).card) ≠ outb := hagg
    simp [hagg, hagg']

/-- **Exact output distribution of `repeatPubCoin` (`repeatPubCoin_evalOut_prob`):**
for `P : PubCoinProtocol 2 α` (`0 < P.C`), averaging `repeatPubCoin P hC k thresh` over public
coins yields independent Bernoulli trials with bias `Pr[P(a, b) = true]`. -/
theorem repeatPubCoin_evalOut_prob {α : Type*} {P : PubCoinProtocol 2 α}
    (hC : 0 < P.C) (k thresh : Nat) (a b : α) (outb : Bool) :
    ∑ r_vec : Fin k → P.PubCoin, (repeatPubCoin P hC k thresh).pubDist.p r_vec *
      (((repeatPubCoin P hC k thresh).fixPub r_vec).evalOutDist ![a, b]).p outb =
      (mapProbDist (fun bs : Fin k → Bool =>
        decide (thresh ≤ (Finset.univ.filter fun g : Fin k => bs g = true).card))
        (iidProbDist Bool k
          { p := fun v => ∑ r : P.PubCoin, P.pubDist.p r * ((P.fixPub r).evalOutDist ![a, b]).p v
            nonneg := fun v => Finset.sum_nonneg fun r _ => mul_nonneg (P.pubDist.nonneg r)
              (((P.fixPub r).evalOutDist ![a, b]).nonneg v)
            sum_one := by
              rw [Finset.sum_comm]
              calc ∑ r : P.PubCoin, ∑ v : Bool, P.pubDist.p r * ((P.fixPub r).evalOutDist ![a, b]).p v
                  = ∑ r : P.PubCoin, P.pubDist.p r * ∑ v : Bool, ((P.fixPub r).evalOutDist ![a, b]).p v :=
                    Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
                _ = ∑ r : P.PubCoin, P.pubDist.p r :=
                    Finset.sum_congr rfl fun r _ => by rw [((P.fixPub r).evalOutDist ![a, b]).sum_one, mul_one]
                _ = 1 := P.pubDist.sum_one })).p outb := by
  let avgOut : ProbDist Bool :=
    { p := fun v => ∑ r : P.PubCoin, P.pubDist.p r * ((P.fixPub r).evalOutDist ![a, b]).p v
      nonneg := fun v => Finset.sum_nonneg fun r _ => mul_nonneg (P.pubDist.nonneg r)
        (((P.fixPub r).evalOutDist ![a, b]).nonneg v)
      sum_one := by
        rw [Finset.sum_comm]
        calc ∑ r : P.PubCoin, ∑ v : Bool, P.pubDist.p r * ((P.fixPub r).evalOutDist ![a, b]).p v
            = ∑ r : P.PubCoin, P.pubDist.p r * ∑ v : Bool, ((P.fixPub r).evalOutDist ![a, b]).p v :=
              Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ r : P.PubCoin, P.pubDist.p r :=
              Finset.sum_congr rfl fun r _ => by rw [((P.fixPub r).evalOutDist ![a, b]).sum_one, mul_one]
          _ = 1 := P.pubDist.sum_one }
  simp_rw [repeatPubCoin_fixPub_evalOutDist hC k thresh _ a b]
  unfold mapProbDist
  dsimp only [repeatPubCoin]
  rw [← prodSeqProbDist_const_eq_iid P.pubDist k, ← prodSeqProbDist_const_eq_iid avgOut k]
  simp_rw [prodSeqProbDist_p_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bs _ => ?_
  by_cases hagg : decide (thresh ≤ (Finset.univ.filter fun g : Fin k => bs g = true).card) = outb
  · simp only [hagg, ↓reduceIte]
    have hprod_mul : ∀ r_vec : Fin k → P.PubCoin,
        (∏ g : Fin k, P.pubDist.p (r_vec g)) *
          ∏ g : Fin k, ((P.fixPub (r_vec g)).evalOutDist ![a, b]).p (bs g) =
          ∏ g : Fin k, P.pubDist.p (r_vec g) *
            ((P.fixPub (r_vec g)).evalOutDist ![a, b]).p (bs g) :=
      fun _ => (Finset.prod_mul_distrib).symm
    simp_rw [hprod_mul]
    rw [← Fintype.prod_sum (fun g : Fin k => fun r : P.PubCoin =>
      P.pubDist.p r * ((P.fixPub r).evalOutDist ![a, b]).p (bs g))]
  · simp [hagg]

-- Fixed-seed transcript distribution typed explicitly on `Fin P.C → Bool`.
-- Conditional independence of coordinate `gLast` from transcript prefix `< m` given `(fL p.1, fB p.1)`.
private theorem repeatPubCoin_pref_ind_cond {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {P : PubCoinProtocol 2 α} (k : Nat) (r_vec : Fin k → P.PubCoin) (μ : ProbDist (α × α))
    (m : Nat) (hm : m + 1 ≤ k) (fL fB : α × α → α)
    (hinj : ∀ xy₁ xy₂, (fL xy₁, fB xy₁) = (fL xy₂, fB xy₂) → xy₁ = xy₂) :
    let prodJ : ProbDist ((α × α) × (Fin k → Fin P.C → Bool)) :=
      jointProbDist μ (fun ab => prodSeqProbDist (Fin P.C → Bool) k
        (fun g => fixedTranscriptDist P (r_vec g) ![ab.1, ab.2]))
    let gLast : Fin k := ⟨m, hm⟩
    let prefM : ((α × α) × (Fin k → Fin P.C → Bool)) → Fin k → Option (Fin P.C → Bool) :=
      fun p j => if j.1 < m then some (p.2 j) else none
    condMI prodJ (fun p => p.2 gLast) prefM (fun p => (fL p.1, fB p.1)) = 0 := by
  classical
  intro prodJ gLast prefM
  refine condMI_eq_zero_of_prod prodJ _ _ _ fun ⟨ab, ts⟩ _ => ?_
  let T (p : α × α) : Fin k → ProbDist (Fin P.C → Bool) :=
    fun j => fixedTranscriptDist P (r_vec j) ![p.1, p.2]
  let eS : (Fin k → Fin P.C → Bool) ≃
      (Fin P.C → Bool) × ({j : Fin k // j ≠ gLast} → Fin P.C → Bool) :=
    { toFun := fun f => (f gLast, fun j => f j.1)
      invFun := fun pr j => if h : j = gLast then pr.1 else pr.2 ⟨j, h⟩
      left_inv := fun f => funext fun j => by
        by_cases h : j = gLast
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
  have hpref_indep : ∀ (p : α × α) (x : Fin P.C → Bool)
      (r : {j : Fin k // j ≠ gLast} → Fin P.C → Bool),
      prefM (p, eS.symm (x, r)) = prefM (ab, ts) ↔
        ∀ j : {j : Fin k // j ≠ gLast}, j.1.1 < m → some (r j) = prefM (ab, ts) j.1 := by
    intro p x r
    constructor
    · intro h j hj
      have hjc := congrFun h j.1
      dsimp only [prefM, eS] at hjc
      simp only [hj, ↓reduceIte, Equiv.coe_fn_symm_mk] at hjc
      by_cases hje : j.1 = gLast
      · exact absurd hje j.2
      · simp only [hje, ↓reduceDIte] at hjc
        have h' : some (r j) = some (ts j.1) := by simpa using hjc
        simpa [prefM, hj] using h'
    · intro h
      funext j
      by_cases hjm : j.1 < m
      · have hne : j ≠ gLast := fun heq => by
          have := congrArg Fin.val heq; dsimp [gLast] at this; omega
        have hh := h ⟨j, hne⟩ hjm
        dsimp only [prefM] at hh
        simp only [hjm, ↓reduceIte] at hh
        dsimp only [prefM, eS]
        simp only [hjm, ↓reduceIte, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte]
        exact hh
      · simp [prefM, hjm]
  have hprod_s : ∀ (p : α × α) (x : Fin P.C → Bool)
      (r : {j : Fin k // j ≠ gLast} → Fin P.C → Bool),
      ∏ j : Fin k, (T p j).p ((eS.symm (x, r)) j) =
        (T p gLast).p x * ∏ j : {j : Fin k // j ≠ gLast}, (T p j.1).p (r j) := by
    intro p x r
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ gLast)]
    congr 1
    · simp [eS]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase gLast)
        (fun j => (T p j).p ((eS.symm (x, r)) j))]
      refine Fintype.prod_equiv
        { toFun := fun j : {j : Fin k // j ∈ Finset.univ.erase gLast} =>
            ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          invFun := fun j : {j : Fin k // j ≠ gLast} =>
            ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
        _ _ fun j => by simp [eS, (Finset.mem_erase.mp j.2).1]
  let Rsum : ℝ := ∑ r : {j : Fin k // j ≠ gLast} → Fin P.C → Bool,
    if ∀ j : {j : Fin k // j ≠ gLast}, j.1.1 < m → some (r j) = prefM (ab, ts) j.1 then
      ∏ j : {j : Fin k // j ≠ gLast}, (T ab j.1).p (r j) else 0
  have hL1 : (∑ ts' : Fin k → Fin P.C → Bool,
      if ts' gLast = ts gLast ∧ prefM (ab, ts') = prefM (ab, ts) then
        ∏ j : Fin k, (T ab j).p (ts' j) else 0) =
      (T ab gLast).p (ts gLast) * Rsum := by
    rw [← Fintype.sum_equiv eS.symm (fun pr =>
      if (eS.symm pr) gLast = ts gLast ∧ prefM (ab, eS.symm pr) = prefM (ab, ts) then
        ∏ j : Fin k, (T ab j).p ((eS.symm pr) j) else 0) _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [show ∀ x r, (eS.symm (x, r)) gLast = x from fun _ _ => by simp [eS],
      hpref_indep ab, hprod_s ab]
    rw [Finset.sum_eq_single (ts gLast)]
    · simp only [true_and]
      dsimp only [Rsum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    · intro x _ hne; simp [hne]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hR1 : (∑ ts' : Fin k → Fin P.C → Bool,
      if prefM (ab, ts') = prefM (ab, ts) then ∏ j : Fin k, (T ab j).p (ts' j) else 0) = Rsum := by
    rw [← Fintype.sum_equiv eS.symm (fun pr =>
      if prefM (ab, eS.symm pr) = prefM (ab, ts) then
        ∏ j : Fin k, (T ab j).p ((eS.symm pr) j) else 0) _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [hpref_indep ab, hprod_s ab]
    rw [Finset.sum_comm]
    dsimp only [Rsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : ∀ j : {j : Fin k // j ≠ gLast}, j.1.1 < m → some (r j) = prefM (ab, ts) j.1
    · trans ∑ _x : Fin P.C → Bool,
          (T ab gLast).p _x * ∏ j : {j : Fin k // j ≠ gLast}, (T ab j.1).p (r j)
      · exact Finset.sum_congr rfl fun _x _ => by (split_ifs; rfl)
      · rw [← Finset.sum_mul, (T ab gLast).sum_one, one_mul]
        (split_ifs; rfl)
    · trans (0 : ℝ)
      · exact Finset.sum_eq_zero fun _x _ => by (split_ifs; rfl)
      · symm; (split_ifs; rfl)
  have hAB_id : ∀ xy : α × α, (fL xy, fB xy) = (fL ab, fB ab) ↔ xy = ab := fun xy =>
    ⟨fun h => hinj xy ab h, fun h => h ▸ rfl⟩
  have hproj : ∀ (Qts : (Fin k → Fin P.C → Bool) → Prop) [DecidablePred Qts],
      probEvent prodJ (fun p => Qts p.2 ∧ (fL p.1, fB p.1) = (fL ab, fB ab)) =
        μ.p ab * ∑ ts' : Fin k → Fin P.C → Bool,
          if Qts ts' then ∏ j : Fin k, (T ab j).p (ts' j) else 0 := by
    intro Qts _
    unfold probEvent prodJ jointProbDist
    rw [Fintype.sum_prod_type]
    simp_rw [hAB_id, prodSeqProbDist_p_eq]
    rw [Finset.sum_eq_single ab]
    · simp only [and_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ts' _ => by split_ifs <;> ring
    · intro xy _ hne; simp [hne]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have e1 : probEvent prodJ (fun p => p.2 gLast = ts gLast ∧
      prefM p = prefM (ab, ts) ∧ (fL p.1, fB p.1) = (fL ab, fB ab)) =
      μ.p ab * ((T ab gLast).p (ts gLast) * Rsum) := by
    have hc : probEvent prodJ (fun p => p.2 gLast = ts gLast ∧
        prefM p = prefM (ab, ts) ∧ (fL p.1, fB p.1) = (fL ab, fB ab)) =
        probEvent prodJ (fun p => (p.2 gLast = ts gLast ∧
          prefM (ab, p.2) = prefM (ab, ts)) ∧ (fL p.1, fB p.1) = (fL ab, fB ab)) := by
      unfold probEvent; refine Finset.sum_congr rfl fun ⟨xy, ts'⟩ _ => by
        have : prefM (xy, ts') = prefM (ab, ts') := rfl
        simp [this, and_assoc]
    rw [hc, hproj (fun ts' => ts' gLast = ts gLast ∧ prefM (ab, ts') = prefM (ab, ts)), hL1]
  have e2 : probEvent prodJ (fun p => (fL p.1, fB p.1) = (fL ab, fB ab)) = μ.p ab := by
    have hc : probEvent prodJ (fun p => (fL p.1, fB p.1) = (fL ab, fB ab)) =
        probEvent prodJ (fun p => True ∧ (fL p.1, fB p.1) = (fL ab, fB ab)) := by
      unfold probEvent; refine Finset.sum_congr rfl fun _ _ => by simp
    rw [hc, hproj (fun _ => True)]
    have h1 : (∑ ts' : Fin k → Fin P.C → Bool,
        if True then ∏ j : Fin k, (T ab j).p (ts' j) else 0) = 1 := by
      simpa [prodSeqProbDist_p_eq] using (prodSeqProbDist (Fin P.C → Bool) k (T ab)).sum_one
    rw [h1, mul_one]
  have e3 : probEvent prodJ (fun p => p.2 gLast = ts gLast ∧
      (fL p.1, fB p.1) = (fL ab, fB ab)) = μ.p ab * (T ab gLast).p (ts gLast) := by
    rw [hproj (fun ts' => ts' gLast = ts gLast), sum_prodSeqProbDist_coord_eq k (T ab) gLast (ts gLast)]
  have e4 : probEvent prodJ (fun p => prefM p = prefM (ab, ts) ∧
      (fL p.1, fB p.1) = (fL ab, fB ab)) = μ.p ab * Rsum := by
    have hc : probEvent prodJ (fun p => prefM p = prefM (ab, ts) ∧
        (fL p.1, fB p.1) = (fL ab, fB ab)) =
        probEvent prodJ (fun p => prefM (ab, p.2) = prefM (ab, ts) ∧
          (fL p.1, fB p.1) = (fL ab, fB ab)) := rfl
    rw [hc, hproj (fun ts' => prefM (ab, ts') = prefM (ab, ts)), hR1]
  rw [e1, e2, e3, e4]; ring

-- Subadditivity of `condMI` over prefix slices `0..m-1` of independent per-run transcripts.
private theorem repeatPubCoin_sub_gen {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {P : PubCoinProtocol 2 α} (k : Nat) (r_vec : Fin k → P.PubCoin) (μ : ProbDist (α × α)) :
    ∀ (m : Nat) (hm : m ≤ k) (fL fB : α × α → α),
      (∀ xy₁ xy₂, (fL xy₁, fB xy₁) = (fL xy₂, fB xy₂) → xy₁ = xy₂) →
      let prodJ : ProbDist ((α × α) × (Fin k → Fin P.C → Bool)) :=
        jointProbDist μ (fun ab => prodSeqProbDist (Fin P.C → Bool) k
          (fun g => fixedTranscriptDist P (r_vec g) ![ab.1, ab.2]))
      condMI prodJ (fun p => fL p.1)
        (fun p j => if j.1 < m then some (p.2 j) else none) (fun p => fB p.1) ≤
        ∑ g : Fin m, condMI prodJ (fun p => fL p.1)
          (fun p => p.2 ⟨g.1, lt_of_lt_of_le g.2 hm⟩) (fun p => fB p.1)
  | 0, _, fL, fB, _ => by
      classical
      dsimp only
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have h0 : condMI (jointProbDist μ fun ab => prodSeqProbDist (Fin P.C → Bool) k fun g =>
            fixedTranscriptDist P (r_vec g) ![ab.1, ab.2])
          (fun p => fL p.1) (fun p j => if j.1 < 0 then some (p.2 j) else none) (fun p => fB p.1) = 0 := by
        refine condMI_eq_zero_of_prod _ _ _ _ fun ω _ => ?_
        have hconst : ∀ p : (α × α) × (Fin k → Fin P.C → Bool),
            (fun j : Fin k => if j.1 < 0 then some (p.2 j) else none) = fun _ => none :=
          fun _ => funext fun _ => by simp
        simp_rw [hconst]
        have eA : probEvent (jointProbDist μ fun ab => prodSeqProbDist (Fin P.C → Bool) k fun g =>
              fixedTranscriptDist P (r_vec g) ![ab.1, ab.2])
            (fun p => fL p.1 = fL ω.1 ∧ True ∧ fB p.1 = fB ω.1) =
            probEvent (jointProbDist μ fun ab => prodSeqProbDist (Fin P.C → Bool) k fun g =>
              fixedTranscriptDist P (r_vec g) ![ab.1, ab.2])
              (fun p => fL p.1 = fL ω.1 ∧ fB p.1 = fB ω.1) := by
          unfold probEvent; refine Finset.sum_congr rfl fun _ _ => by simp
        have eC : probEvent (jointProbDist μ fun ab => prodSeqProbDist (Fin P.C → Bool) k fun g =>
              fixedTranscriptDist P (r_vec g) ![ab.1, ab.2])
            (fun p => True ∧ fB p.1 = fB ω.1) =
            probEvent (jointProbDist μ fun ab => prodSeqProbDist (Fin P.C → Bool) k fun g =>
              fixedTranscriptDist P (r_vec g) ![ab.1, ab.2])
              (fun p => fB p.1 = fB ω.1) := by
          unfold probEvent; refine Finset.sum_congr rfl fun _ _ => by simp
        rw [eA, eC, mul_comm]
      exact h0.le
  | m + 1, hm, fL, fB, hinj => by
      classical
      dsimp only
      let prodJ : ProbDist ((α × α) × (Fin k → Fin P.C → Bool)) :=
        jointProbDist μ (fun ab => prodSeqProbDist (Fin P.C → Bool) k
          (fun g => fixedTranscriptDist P (r_vec g) ![ab.1, ab.2]))
      have hm0 : m ≤ k := Nat.le_of_succ_le hm
      let gLast : Fin k := ⟨m, hm⟩
      let prefM : ((α × α) × (Fin k → Fin P.C → Bool)) → Fin k → Option (Fin P.C → Bool) :=
        fun p j => if j.1 < m then some (p.2 j) else none
      let prefS : ((α × α) × (Fin k → Fin P.C → Bool)) → Fin k → Option (Fin P.C → Bool) :=
        fun p j => if j.1 < m + 1 then some (p.2 j) else none
      have hcongr_pair : condMI prodJ (fun p => fL p.1) prefS (fun p => fB p.1) =
          condMI prodJ (fun p => fL p.1) (fun p => (prefM p, p.2 gLast)) (fun p => fB p.1) := by
        refine condMI_congr_iff prodJ _ _ prefS (fun p => (prefM p, p.2 gLast)) _ _
          (fun _ _ _ _ => Iff.rfl) (fun p1 p2 _ _ => ?_) (fun _ _ _ _ => Iff.rfl)
        constructor
        · intro h
          refine Prod.ext (funext fun j => ?_) ?_
          · by_cases hj : j.1 < m
            · have hj1 : j.1 < m + 1 := Nat.lt_succ_of_lt hj
              have hc := congrFun h j
              simp only [prefS, hj1, ↓reduceIte, prefM, hj] at hc ⊢
              exact hc
            · simp [prefM, hj]
          · have hc := congrFun h gLast
            simp only [prefS, gLast, Nat.lt_succ_self, ↓reduceIte] at hc
            exact Option.some.inj hc
        · intro h
          have hM : prefM p1 = prefM p2 := congrArg Prod.fst h
          have hg : p1.2 gLast = p2.2 gLast := congrArg Prod.snd h
          funext j
          by_cases hj : j.1 < m + 1
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | hj_eq
            · have hc := congrFun hM j
              simp only [prefS, hj, ↓reduceIte, prefM, hj_lt] at hc ⊢
              exact hc
            · have hjg : j = gLast := Fin.ext hj_eq
              subst hjg
              simp [prefS, gLast, hg]
          · simp only [prefS, hj, ↓reduceIte]
      have hind_cond := repeatPubCoin_pref_ind_cond k r_vec μ m hm fL fB hinj
      have hchain : condMI prodJ (fun p => fL p.1) (fun p => (prefM p, p.2 gLast)) (fun p => fB p.1) =
          condMI prodJ (fun p => fL p.1) prefM (fun p => fB p.1) +
            condMI prodJ (fun p => fL p.1) (fun p => p.2 gLast) (fun p => (fB p.1, prefM p)) := by
        rw [condMI_swap, condMI_chainRule prodJ prefM (fun p => p.2 gLast) (fun p => fL p.1) (fun p => fB p.1),
          condMI_swap prodJ prefM, condMI_swap prodJ (fun p => p.2 gLast),
          condMI_congr_iff prodJ (fun p => fL p.1) (fun p => fL p.1)
            (fun p => p.2 gLast) (fun p => p.2 gLast)
            (fun p => (prefM p, fB p.1)) (fun p => (fB p.1, prefM p))
            (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
            (fun _ _ _ _ => by simp [Prod.ext_iff, and_comm])]
      have hdrop : condMI prodJ (fun p => fL p.1) (fun p => p.2 gLast) (fun p => (fB p.1, prefM p)) ≤
          condMI prodJ (fun p => fL p.1) (fun p => p.2 gLast) (fun p => fB p.1) :=
        condMI_drop_cond prodJ (fun p => fL p.1) (fun p => p.2 gLast) (fun p => fB p.1) prefM hind_cond
      have hih := repeatPubCoin_sub_gen k r_vec μ m hm0 fL fB hinj
      have hsum_succ : ∑ g : Fin (m + 1), condMI prodJ (fun p => fL p.1)
          (fun p => p.2 ⟨g.1, lt_of_lt_of_le g.2 hm⟩) (fun p => fB p.1) =
          (∑ g : Fin m, condMI prodJ (fun p => fL p.1)
            (fun p => p.2 ⟨g.1, lt_of_lt_of_le g.2 hm0⟩) (fun p => fB p.1)) +
          condMI prodJ (fun p => fL p.1) (fun p => p.2 gLast) (fun p => fB p.1) := by
        rw [Fin.sum_univ_castSucc]; rfl
      linarith [hcongr_pair, hchain, hdrop, hih, hsum_succ]

-- Shared single-coordinate `condMI` identification over `prodJ` (`X|Y` or `Y|X`).
private theorem repeatPubCoin_coord_condMI {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {P : PubCoinProtocol 2 α} (k : Nat) (r_vec : Fin k → P.PubCoin) (μ : ProbDist (α × α))
    (fL fB : α × α → α) (g : Fin k) :
    let prodJ : ProbDist ((α × α) × (Fin k → Fin P.C → Bool)) :=
      jointProbDist μ (fun ab => prodSeqProbDist (Fin P.C → Bool) k
        (fun j => fixedTranscriptDist P (r_vec j) ![ab.1, ab.2]))
    condMI prodJ (fun p => fL p.1) (fun p => p.2 g) (fun p => fB p.1) =
      condMI (fixedTwoPartyJoint P (r_vec g) μ)
        (fun p => fL p.1) (fun p => p.2) (fun p => fB p.1) := by
  classical
  intro prodJ
  let πg : ((α × α) × (Fin k → Fin P.C → Bool)) → ((α × α) × (Fin P.C → Bool)) :=
    fun p => (p.1, p.2 g)
  have hmap_g : mapProbDist πg prodJ = fixedTwoPartyJoint P (r_vec g) μ := by
    ext ⟨⟨a, b⟩, τ⟩
    unfold mapProbDist prodJ jointProbDist fixedTwoPartyJoint πg
    dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (a, b)]
    · have hs := sum_prodSeqProbDist_coord_eq k
        (fun j => fixedTranscriptDist P (r_vec j) ![a, b]) g τ
      have hcongr : ∑ ts : Fin k → Fin P.C → Bool,
          (if ((a, b), ts g) = ((a, b), τ) then
            μ.p (a, b) * (prodSeqProbDist (Fin P.C → Bool) k fun j =>
              fixedTranscriptDist P (r_vec j) ![a, b]).p ts else 0) =
          μ.p (a, b) * ∑ ts : Fin k → Fin P.C → Bool,
            if ts g = τ then ∏ j : Fin k,
              (fixedTranscriptDist P (r_vec j) ![a, b]).p (ts j) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ts _ => ?_
        rw [prodSeqProbDist_p_eq]
        by_cases hgt : ts g = τ <;> simp [hgt]
      rw [hcongr, hs]
      rfl
    · intro xy _ hne
      refine Finset.sum_eq_zero fun ts _ => ?_
      have hp : (xy, ts g) ≠ ((a, b), τ) := fun h => hne (congrArg Prod.fst h)
      simp [hp]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hcm := condMI_mapProbDist πg prodJ (fun p => fL p.1) (fun p => p.2) (fun p => fB p.1)
  rw [hmap_g] at hcm
  exact hcm.symm

-- Shared one-sided (`X|Y` or `Y|X`) information subadditivity for fixed seeds `r_vec`.
private theorem repeatPubCoin_half_info_le {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {P : PubCoinProtocol 2 α} (hC : 0 < P.C) (k thresh : Nat) (r_vec : Fin k → P.PubCoin)
    (μ : ProbDist (α × α)) (fL fB : α × α → α)
    (hinj : ∀ xy₁ xy₂, (fL xy₁, fB xy₁) = (fL xy₂, fB xy₂) → xy₁ = xy₂) :
    condMI (twoPartyJoint ((repeatPubCoin P hC k thresh).fixPub r_vec).prot μ)
        (fun p => fL p.1) (fun p => p.2) (fun p => fB p.1) ≤
      ∑ g : Fin k, condMI (twoPartyJoint (P.fixPub (r_vec g)).prot μ)
        (fun p => fL p.1) (fun p => p.2) (fun p => fB p.1) := by
  classical
  let prodJ : ProbDist ((α × α) × (Fin k → Fin P.C → Bool)) :=
    jointProbDist μ (fun ab => prodSeqProbDist (Fin P.C → Bool) k
      (fun g => fixedTranscriptDist P (r_vec g) ![ab.1, ab.2]))
  let eτ : (Fin k → Fin P.C → Bool) ≃ (Fin (k * P.C) → Bool) := joinSliceEquiv (t := k) hC
  let eJ : ((α × α) × (Fin k → Fin P.C → Bool)) ≃ ((α × α) × (Fin (k * P.C) → Bool)) :=
    Equiv.prodCongr (Equiv.refl (α × α)) eτ
  have hmap_joint : mapProbDist eJ prodJ =
      twoPartyJoint
        ((repeatPubCoin P hC k thresh).fixPub r_vec).prot μ := by
    ext ⟨⟨a, b⟩, τ⟩
    have hR_tr : (((repeatPubCoin P hC k thresh).fixPub r_vec).prot.transcriptDist ![a, b]).p τ =
        ∏ g : Fin k, (fixedTranscriptDist P (r_vec g) ![a, b]).p (sliceTranscript hC τ g) :=
      repeatPubCoin_transcriptDist_eq hC k thresh r_vec ![a, b] τ
    have hL : (mapProbDist eJ prodJ).p ((a, b), τ) =
        μ.p (a, b) * ∏ g : Fin k, (fixedTranscriptDist P (r_vec g) ![a, b]).p (sliceTranscript hC τ g) := by
      rw [mapProbDist_equiv_p eJ prodJ ((a, b), τ)]
      dsimp only [prodJ, eJ, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.coe_refl]
      unfold jointProbDist
      dsimp only
      rw [prodSeqProbDist_p_eq]
      rfl
    have hR : (twoPartyJoint
          ((repeatPubCoin P hC k thresh).fixPub r_vec).prot μ).p ((a, b), τ) =
        μ.p (a, b) * ∏ g : Fin k, (fixedTranscriptDist P (r_vec g) ![a, b]).p (sliceTranscript hC τ g) := by
      change μ.p (a, b) *
          (((repeatPubCoin P hC k thresh).fixPub r_vec).prot.transcriptDist ![a, b]).p τ = _
      exact congrArg (μ.p (a, b) * ·) hR_tr
    exact hL.trans hR.symm
  have hcm := condMI_mapProbDist eJ prodJ (fun p => fL p.1) (fun p => p.2) (fun p => fB p.1)
  rw [hmap_joint] at hcm
  have hcongr_full : condMI prodJ (fun p => fL p.1) (fun p => eτ p.2) (fun p => fB p.1) =
      condMI prodJ (fun p => fL p.1)
        (fun p j => if j.1 < k then some (p.2 j) else none) (fun p => fB p.1) := by
    refine condMI_congr_iff prodJ _ _ _ _ _ _
      (fun _ _ _ _ => Iff.rfl) (fun p1 p2 _ _ => ?_) (fun _ _ _ _ => Iff.rfl)
    constructor
    · intro h; funext j; simp [j.isLt, eτ.injective h]
    · intro h; apply congrArg eτ; funext j
      have hc := congrFun h j; simp [j.isLt] at hc; exact hc
  have hgen := repeatPubCoin_sub_gen k r_vec μ k le_rfl fL fB hinj
  have heq_sum : (∑ g : Fin k, condMI prodJ (fun p => fL p.1)
        (fun p => p.2 ⟨g.1, lt_of_lt_of_le g.2 le_rfl⟩) (fun p => fB p.1)) =
      ∑ g : Fin k, condMI (twoPartyJoint (P.fixPub (r_vec g)).prot μ)
        (fun p => fL p.1) (fun p => p.2) (fun p => fB p.1) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    have h1 := repeatPubCoin_coord_condMI k r_vec μ fL fB g
    have h2 : condMI (fixedTwoPartyJoint P (r_vec g) μ) (fun p => fL p.1) (fun p => p.2) (fun p => fB p.1) =
        condMI (twoPartyJoint (P.fixPub (r_vec g)).prot μ)
          (fun p => fL p.1) (fun p => p.2) (fun p => fB p.1) := rfl
    exact h1.trans h2
  calc condMI (twoPartyJoint ((repeatPubCoin P hC k thresh).fixPub r_vec).prot μ)
        (fun p => fL p.1) (fun p => p.2) (fun p => fB p.1)
      = condMI prodJ (fun p => fL p.1) (fun p => eτ p.2) (fun p => fB p.1) := hcm
    _ = condMI prodJ (fun p => fL p.1)
        (fun p j => if j.1 < k then some (p.2 j) else none) (fun p => fB p.1) := hcongr_full
    _ ≤ _ := hgen
    _ = _ := heq_sum

/-- **Information Cost Subadditivity (`repeatPubCoin_pubInfoCost2_le`):**
`IC(repeatPubCoin P hC k thresh, μ) ≤ k * IC(P, μ)` for every two-party distribution `μ`. -/
theorem repeatPubCoin_pubInfoCost2_le {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {P : PubCoinProtocol 2 α} (hC : 0 < P.C) (k thresh : Nat) (μ : ProbDist (α × α)) :
    pubInfoCost2 (repeatPubCoin P hC k thresh) μ ≤ (k : ℝ) * pubInfoCost2 P μ := by
  classical
  have hsingle_r : ∀ r_vec : Fin k → P.PubCoin,
      privInfoCost2 ((repeatPubCoin P hC k thresh).fixPub r_vec).prot μ ≤
        ∑ g : Fin k, privInfoCost2 (P.fixPub (r_vec g)).prot μ := fun r_vec => by
    have hX := repeatPubCoin_half_info_le hC k thresh r_vec μ Prod.fst Prod.snd
      (fun xy₁ xy₂ h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hY := repeatPubCoin_half_info_le hC k thresh r_vec μ Prod.snd Prod.fst
      (fun xy₁ xy₂ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hx_id : ∀ (Q : Dinur23HellingerAndMissingElementCore.PrivCoinProtocol 2 α),
        privInfoXGivenY Q μ = condMI (twoPartyJoint Q μ)
          (fun p => p.1.1) (fun p => p.2) (fun p => p.1.2) := fun Q => by
      unfold privInfoXGivenY condMI
      congr 1
    have hy_id : ∀ (Q : Dinur23HellingerAndMissingElementCore.PrivCoinProtocol 2 α),
        privInfoYGivenX Q μ = condMI (twoPartyJoint Q μ)
          (fun p => p.1.2) (fun p => p.2) (fun p => p.1.1) := fun Q => by
      unfold privInfoYGivenX condMI
      congr 1
    unfold privInfoCost2
    simp_rw [hx_id, hy_id, Finset.sum_add_distrib]
    linarith [hX, hY]
  unfold pubInfoCost2
  dsimp only [repeatPubCoin]
  calc ∑ r_vec : Fin k → P.PubCoin, (iidProbDist P.PubCoin k P.pubDist).p r_vec *
        privInfoCost2 ((repeatPubCoin P hC k thresh).fixPub r_vec).prot μ
      ≤ ∑ r_vec : Fin k → P.PubCoin, (iidProbDist P.PubCoin k P.pubDist).p r_vec *
          ∑ g : Fin k, privInfoCost2 (P.fixPub (r_vec g)).prot μ :=
        Finset.sum_le_sum fun r_vec _ => mul_le_mul_of_nonneg_left (hsingle_r r_vec)
          ((iidProbDist P.PubCoin k P.pubDist).nonneg r_vec)
    _ = ∑ g : Fin k, ∑ r_vec : Fin k → P.PubCoin,
          (iidProbDist P.PubCoin k P.pubDist).p r_vec * privInfoCost2 (P.fixPub (r_vec g)).prot μ := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ _g : Fin k, ∑ r : P.PubCoin, P.pubDist.p r * privInfoCost2 (P.fixPub r).prot μ :=
        Finset.sum_congr rfl fun g _ =>
          sum_iidProbDist_coord P.pubDist k g (fun r => privInfoCost2 (P.fixPub r).prot μ)
    _ = (k : ℝ) * ∑ r : P.PubCoin, P.pubDist.p r * privInfoCost2 (P.fixPub r).prot μ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

end ProtocolCompilation

end PNP.ABDK21VersatileGadgetCore
