/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CL23AvgCondMinEntropyAndEdgeROCore
import PNP.BRRY14RegularAndKNP11PermROBPPRGCore
import PNP.Dvir09FiniteFieldKakeyaCore
import PNP.HeytingFPBinaryBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Oblivious ROLBP Hitting Sets & Rank-`r` Kakeya Bounds (`CL23 Sections 5 & 5.1`)

This module formalizes the deterministic pseudorandom hitting-set generator, rank-`r` Kakeya
theory, tight exponential Kakeya size lower bound, and width-3 non-regular CNF separation from
Section 5 and Section 5.1 of Eshan Chattopadhyay and Jyun-Jie Liao, *Hardness Against Linear
Branching Programs and More* (*CCC 2023*, LIPIcs Vol. 264, Art. 9, pp. 9:1–9:27,
`https://doi.org/10.4230/LIPIcs.CCC.2023.9`, ECCC `https://eccc.weizmann.ac.il/report/2022/153/`):

1. **Regular Oblivious ROLBPs, Crucial Layers (`CL23 Lemma 45`), & Kakeya Transfer
   (`CL23 Lemma 46`, `Theorem 18`):**
   - Defines `evalROBP`, `CanReachState`, `CanAcceptFrom`, `IsCrucialLayer`, `crucialLayers`,
     `ObliviousROLBP W n`, and `IsRegularObliviousROLBP`.
   - Proves `cl23_lemma45_reg_robp_crucial_layers`: every accepting `IsRegularROBP` of width
     `W` has at most `W - 1` crucial layers via dead-node in-degree parity accounting.
   - Proves `cl23_lemma46_reg_robp_hitting_set` and `cl23_thm18_kakeya_hits_reg_oblivious_rolbp`:
     every `IsRankRKakeyaSet (W - 1) K` hits every nonempty regular oblivious ROLBP of width `W`.
2. **Explicit `K_{n,r}` Construction (`CL23 Theorem 19`, `Corollary 47`, `Theorem 16`) & Physical
   `BinaryMachine` Compilation:**
   - Constructs `klssKakeyaSet n r` of cardinality at most `2 ^ (r + (n - n / 2 ^ r))`, proves
     `cl23_thm19_klss_kakeya` (`IsRankRKakeyaSet r (klssKakeyaSet n r)`), and deduces
     `cl23_cor47_explicit_hitting_set`.
   - Implements the uniform polynomial-time word generator `klssHsgW : Word → Word` in
     `CorePolyTimeFn`, compiles it via `coreWordExpr_to_bm_polyTimeFn` into a `Type 0`
     clocked `BinaryMachine` transducer (`cl23_thm16_hsg_bm_polyTimeFn`), and certifies
     soundness against all accepting width-`W` regular oblivious ROLBPs
     (`cl23_thm16_reg_oblivious_rolbp_hsg`).
3. **Rank-`r` Kakeya Size Lower Bound (`CL23 Theorem 20`, `[F-CL23-4]`) & Width-3 CNF Separation:**
   - Proves `cl23_thm20_kakeya_size_lower_bound`: for `r ≤ n`, every `IsRankRKakeyaSet r K`
     satisfies `2 ^ ((2 ^ r - 1) * (n + 2) - r * 2 ^ r) ≤ K.card ^ (2 ^ r)` (and its real
     root form `2 ^ ((1 - 2 ^ (-(r : ℝ))) * (n + 2 : ℝ) - r) ≤ K.card`) by induction over
     rank-`(r - 1)` projections `K'_a ⊆ 𝔽₂^{n-1}` and pair-difference counting over `a ≠ 0`.
   - Constructs the explicit read-once CNF family `klssSepCNF` (`ObliviousROLBP 3 n`) that is
     non-regular (`¬ IsRegularROBP`), vanishes everywhere on `klssKakeyaSet n r` (`0` hits), and
     has positive acceptance probability (with exact witness `9 / 16` vs `0` on `n = 4, r = 1`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CL23KakeyaRegROLBPHSGCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor vecZMod_injective
    vecXor_comm vecXor_assoc vecXor_self vecXor_zero_left vecXor_zero_right card_assignment)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceEmbed vecZMod_subspaceEmbed_mem subspaceEmbed_injective
    mem_subspace_iff_exists_subspaceEmbed)
open PNP.NisanZuckermanBlockSourcePRG
  (ROBP robpRunFrom robpRunFrom_add splitAddBits)
open PNP.BRRY14RegularAndKNP11PermROBPPRGCore
  (robpInDegree IsRegularROBP)
open PNP.HeytingRefutationLattice
  (Word pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn BMPolyTimeFn core_id core_const core_consBit core_headBit core_tailW core_isNil
    core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of core_fst_of core_snd_of
    core_pair core_eq core_ite core_loopBits_bounded coreWordExpr_to_bm_polyTimeFn)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

@[simp] private theorem vecZMod_zmodToVec {n : Nat} (v : Fin n → ZMod 2) :
    vecZMod (zmodToVec v) = v :=
  (vecZModEquiv n).right_inv v

@[simp] private theorem zmodToVec_vecZMod {n : Nat} (u : Assignment n) :
    zmodToVec (vecZMod u) = u :=
  (vecZModEquiv n).left_inv u

private theorem vecXor_cancel_left {n : Nat} (a b : Assignment n) :
    vecXor a (vecXor a b) = b := by
  rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]

/-! ## Section 1: Regular Oblivious ROLBPs, Crucial Layers (`Lemma 45`), & Kakeya Transfer -/

section RegularObliviousROLBP

/-- Evaluate a deterministic layered branching program `M : ROBP W L` on `x : Assignment L`. -/
def evalROBP {W L : Nat} (M : ROBP W L) (x : Assignment L) : Bool :=
  M.acc (robpRunFrom M M.start 0 L (by omega) (fun i => x i))

/-- Deterministic layered branching program modulo an invertible `𝔽₂`-linear input map
(`ObliviousROLBP W n`), evaluating `x ↦ evalROBP bp (linMap x)`. -/
structure ObliviousROLBP (W n : Nat) where
  -- Invertible `𝔽₂`-linear preprocessing transformation on `𝔽₂^n`.
  linMap : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)
  -- Underlying width-`W`, length-`n` deterministic layered ROBP.
  bp : ROBP W n

/-- Evaluate an `ObliviousROLBP W n` at `x : Assignment n`. -/
def ObliviousROLBP.eval {W n : Nat} (M : ObliviousROLBP W n) (x : Assignment n) : Bool :=
  evalROBP M.bp (zmodToVec (M.linMap (vecZMod x)))

/-- Regularity predicate on oblivious ROLBPs: the underlying `ROBP` has uniform in-degree `2`
at every layer and every vertex (`IsRegularROBP M.bp`). -/
def IsRegularObliviousROLBP {W n : Nat} (M : ObliviousROLBP W n) : Prop :=
  IsRegularROBP M.bp

/-- State `v : Fin W` at layer `k ≤ L` is reachable from `M.start` via some prefix `0..k-1`. -/
def CanReachState {W L : Nat} (M : ROBP W L) (k : Nat) (hk : k ≤ L) (v : Fin W) : Prop :=
  ∃ prefixBits : Fin k → Bool, robpRunFrom M M.start 0 k (by omega) prefixBits = v

/-- State `v : Fin W` at layer `k ≤ L` can reach an accepting state at layer `L` via some
suffix `k..L-1`. -/
def CanAcceptFrom {W L : Nat} (M : ROBP W L) (k : Nat) (hk : k ≤ L) (v : Fin W) : Prop :=
  ∃ tailBits : Fin (L - k) → Bool, M.acc (robpRunFrom M v k (L - k) (by omega) tailBits) = true

/-- Layer `j : Fin L` is *crucial* in `M : ROBP W L` (`CL23 Definition 44 / Lemma 45`) if there
exists a reachable live node `u` at layer `j` with an outgoing transition into a dead node
`M.step j u b` (`¬ CanAcceptFrom M (j+1) ... (M.step j u b)`). -/
def IsCrucialLayer {W L : Nat} (M : ROBP W L) (j : Fin L) : Prop :=
  ∃ u : Fin W, CanReachState M j.val (Nat.le_of_lt j.isLt) u ∧
    CanAcceptFrom M j.val (Nat.le_of_lt j.isLt) u ∧
    ∃ b : Bool, ¬ CanAcceptFrom M (j.val + 1) j.isLt (M.step j u b)

/-- Finite set of all crucial layers of `M : ROBP W L`. -/
noncomputable def crucialLayers {W L : Nat} (M : ROBP W L) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter fun j => IsCrucialLayer M j

private theorem mem_crucialLayers {W L : Nat} (M : ROBP W L) (j : Fin L) :
    j ∈ crucialLayers M ↔ IsCrucialLayer M j := by
  classical
  dsimp only [crucialLayers]
  simp

private theorem robpRunFrom_one {W L : Nat} (M : ROBP W L) (s : Fin W) (k : Nat)
    (hk : k + 1 ≤ L) (bits : Fin 1 → Bool) :
    robpRunFrom M s k 1 hk bits = M.step ⟨k, hk⟩ s (bits ⟨0, Nat.zero_lt_one⟩) := rfl

private theorem robpRunFrom_congr {W L : Nat} (M : ROBP W L) (s : Fin W) (k m : Nat)
    (hk : k + m ≤ L) {b1 b2 : Fin m → Bool} (hb : ∀ i : Fin m, b1 i = b2 i) :
    robpRunFrom M s k m hk b1 = robpRunFrom M s k m hk b2 := by
  have hfn : b1 = b2 := funext hb
  subst hfn
  rfl

private theorem robpRunFrom_cast_len {W L : Nat} (M : ROBP W L) (s : Fin W) (k : Nat)
    {m₁ m₂ : Nat} (hm : m₁ = m₂) (hk₁ : k + m₁ ≤ L) (hk₂ : k + m₂ ≤ L)
    (bits₁ : Fin m₁ → Bool) (bits₂ : Fin m₂ → Bool)
    (hbits : ∀ i : Fin m₂, bits₁ ⟨i.1, by omega⟩ = bits₂ i) :
    robpRunFrom M s k m₁ hk₁ bits₁ = robpRunFrom M s k m₂ hk₂ bits₂ := by
  subst hm
  exact robpRunFrom_congr M s k m₁ hk₁ fun i => hbits i

private theorem canReachState_zero {W L : Nat} (M : ROBP W L) :
    CanReachState M 0 (Nat.zero_le L) M.start :=
  ⟨fun i => Fin.elim0 i, rfl⟩

private theorem canReachState_step {W L : Nat} (M : ROBP W L) (j : Fin L) (u : Fin W)
    (hu : CanReachState M j.val (Nat.le_of_lt j.isLt) u) (b : Bool) :
    CanReachState M (j.val + 1) j.isLt (M.step j u b) := by
  rcases hu with ⟨pref, rfl⟩
  refine ⟨fun i => if h : i.val < j.val then pref ⟨i.val, h⟩ else b, ?_⟩
  dsimp only [robpRunFrom]
  have hp : (fun i : Fin j.val =>
      if h : i.1 < j.val then pref ⟨i.1, h⟩ else b) = pref := by
    funext i
    simp [i.isLt]
  have hnot : ¬ j.val < j.val := Nat.lt_irrefl _
  simp only [hp, hnot, ↓reduceDIte]
  congr 1
  exact Fin.ext (Nat.zero_add j.val)

private theorem canAcceptFrom_iff_or {W L : Nat} (M : ROBP W L) (j : Fin L) (u : Fin W) :
    CanAcceptFrom M j.val (Nat.le_of_lt j.isLt) u ↔
      CanAcceptFrom M (j.val + 1) j.isLt (M.step j u false) ∨
      CanAcceptFrom M (j.val + 1) j.isLt (M.step j u true) := by
  have hexp : L - j.val = 1 + (L - (j.val + 1)) := by omega
  constructor
  · rintro ⟨tail, hacc⟩
    let tail' : Fin (1 + (L - (j.val + 1))) → Bool := fun i => tail ⟨i.1, by omega⟩
    have hcast := robpRunFrom_cast_len M u j.val hexp (by omega) (by omega) tail tail'
      (fun _ => rfl)
    rw [hcast, robpRunFrom_add] at hacc
    have h1 := robpRunFrom_one M u j.val (by omega)
      (splitAddBits (a := 1) (b := L - (j.val + 1)) tail').1
    rw [h1] at hacc
    set b := (splitAddBits (a := 1) (b := L - (j.val + 1)) tail').1 ⟨0, Nat.zero_lt_one⟩
    have hstep_eq : M.step ⟨j.val, j.isLt⟩ u b = M.step j u b := rfl
    rw [hstep_eq] at hacc
    cases hb : b
    · left; rw [hb] at hacc; exact ⟨_, hacc⟩
    · right; rw [hb] at hacc; exact ⟨_, hacc⟩
  · intro h
    rcases h with ⟨tail, hacc⟩ | ⟨tail, hacc⟩
    · let full : Fin (1 + (L - (j.val + 1))) → Bool := fun i =>
        if hi : i.val = 0 then false else tail ⟨i.val - 1, by omega⟩
      refine ⟨fun i => full ⟨i.1, by omega⟩, ?_⟩
      have hcast := robpRunFrom_cast_len M u j.val hexp (by omega) (by omega)
        (fun i : Fin (L - j.val) => full ⟨i.1, by omega⟩) full (fun _ => rfl)
      rw [hcast, robpRunFrom_add]
      have hs2 : (splitAddBits (a := 1) (b := L - (j.val + 1)) full).2 = tail := by
        funext i
        dsimp only [splitAddBits, full]
        have hnz : ¬ (1 + i.val) = 0 := by omega
        simp only [hnz, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      have hfst0 : (splitAddBits (a := 1) (b := L - (j.val + 1)) full).1 ⟨0, Nat.zero_lt_one⟩ =
          false := rfl
      rw [robpRunFrom_one, hfst0, hs2]
      exact hacc
    · let full : Fin (1 + (L - (j.val + 1))) → Bool := fun i =>
        if hi : i.val = 0 then true else tail ⟨i.val - 1, by omega⟩
      refine ⟨fun i => full ⟨i.1, by omega⟩, ?_⟩
      have hcast := robpRunFrom_cast_len M u j.val hexp (by omega) (by omega)
        (fun i : Fin (L - j.val) => full ⟨i.1, by omega⟩) full (fun _ => rfl)
      rw [hcast, robpRunFrom_add]
      have hs2 : (splitAddBits (a := 1) (b := L - (j.val + 1)) full).2 = tail := by
        funext i
        dsimp only [splitAddBits, full]
        have hnz : ¬ (1 + i.val) = 0 := by omega
        simp only [hnz, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      have hfst0 : (splitAddBits (a := 1) (b := L - (j.val + 1)) full).1 ⟨0, Nat.zero_lt_one⟩ =
          true := rfl
      rw [robpRunFrom_one, hfst0, hs2]
      exact hacc

private theorem canAcceptFrom_step {W L : Nat} (M : ROBP W L) (j : Fin L) (u : Fin W) (b : Bool)
    (hstep : CanAcceptFrom M (j.val + 1) j.isLt (M.step j u b)) :
    CanAcceptFrom M j.val (Nat.le_of_lt j.isLt) u :=
  (canAcceptFrom_iff_or M j u).mpr (by cases b <;> [exact Or.inl hstep; exact Or.inr hstep])

private noncomputable def deadNodes {W L : Nat} (M : ROBP W L) (k : Nat) (hk : k ≤ L) :
    Finset (Fin W) := by
  classical
  exact Finset.univ.filter fun u => ¬ CanAcceptFrom M k hk u

private theorem mem_deadNodes {W L : Nat} (M : ROBP W L) (k : Nat) (hk : k ≤ L) (u : Fin W) :
    u ∈ deadNodes M k hk ↔ ¬ CanAcceptFrom M k hk u := by
  classical
  dsimp only [deadNodes]
  simp

private theorem deadNodes_step_count {W L : Nat} (M : ROBP W L) (hreg : IsRegularROBP M)
    (j : Fin L) :
    (deadNodes M j.val (Nat.le_of_lt j.isLt)).card ≤
      (deadNodes M (j.val + 1) j.isLt).card ∧
    (IsCrucialLayer M j →
      (deadNodes M j.val (Nat.le_of_lt j.isLt)).card + 1 ≤
        (deadNodes M (j.val + 1) j.isLt).card) := by
  classical
  let D0 := deadNodes M j.val (Nat.le_of_lt j.isLt)
  let D1 := deadNodes M (j.val + 1) j.isLt
  let E_dead : Finset (Fin W × Bool) := Finset.univ.filter fun p => M.step j p.1 p.2 ∈ D1
  have hE_eq : E_dead.card = 2 * D1.card := by
    have hsplit : E_dead.card =
        (Finset.univ.filter fun u : Fin W => M.step j u false ∈ D1).card +
        (Finset.univ.filter fun u : Fin W => M.step j u true ∈ D1).card := by
      let S0 := (Finset.univ.filter fun u : Fin W => M.step j u false ∈ D1).image
        (fun u => (u, false))
      let S1 := (Finset.univ.filter fun u : Fin W => M.step j u true ∈ D1).image
        (fun u => (u, true))
      have hun : E_dead = S0 ∪ S1 := by
        ext ⟨u, b⟩
        simp only [E_dead, S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, Prod.mk.injEq]
        cases b
        · simp
        · simp
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        rintro ⟨u, b⟩ h0 h1
        simp only [S0, S1, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at h0 h1
        rcases h0 with ⟨u0, _, _, hb0⟩
        rcases h1 with ⟨u1, _, _, hb1⟩
        rw [← hb0] at hb1
        cases hb1
      rw [hun, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    have hfib : ∀ b : Bool,
        (Finset.univ.filter fun u : Fin W => M.step j u b ∈ D1).card =
          ∑ v ∈ D1, (Finset.univ.filter fun u : Fin W => M.step j u b = v).card := by
      intro b
      rw [← Finset.card_biUnion]
      · congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun hu => ⟨M.step j u b, hu, rfl⟩, fun ⟨v, hv, heq⟩ => heq ▸ hv⟩
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hsplit, hfib false, hfib true, ← Finset.sum_add_distrib]
    have hsum2 : ∑ v ∈ D1, ((Finset.univ.filter fun u : Fin W => M.step j u false = v).card +
        (Finset.univ.filter fun u : Fin W => M.step j u true = v).card) = ∑ _v ∈ D1, 2 :=
      Finset.sum_congr rfl fun v _ => hreg j v
    rw [hsum2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub : D0 ×ˢ (Finset.univ : Finset Bool) ⊆ E_dead := by
    rintro ⟨u, b⟩ hub
    simp only [Finset.mem_product, Finset.mem_univ, and_true, D0, mem_deadNodes] at hub
    simp only [E_dead, Finset.mem_filter, Finset.mem_univ, true_and, D1, mem_deadNodes]
    intro hacc
    exact hub (canAcceptFrom_step M j u b hacc)
  have hcard_prod : (D0 ×ˢ (Finset.univ : Finset Bool)).card = 2 * D0.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hle : D0.card ≤ D1.card := by
    have h1 := Finset.card_le_card hsub
    rw [hcard_prod, hE_eq] at h1
    omega
  refine ⟨hle, fun hcru => ?_⟩
  rcases hcru with ⟨u₀, _, hu₀_live, b₀, hstep_dead⟩
  have hnot : (u₀, b₀) ∉ D0 ×ˢ (Finset.univ : Finset Bool) := by
    simp only [Finset.mem_product, Finset.mem_univ, and_true, D0, mem_deadNodes, not_not]
    exact hu₀_live
  have hmem : (u₀, b₀) ∈ E_dead := by
    simp only [E_dead, Finset.mem_filter, Finset.mem_univ, true_and, D1, mem_deadNodes]
    exact hstep_dead
  have hss : insert (u₀, b₀) (D0 ×ˢ (Finset.univ : Finset Bool)) ⊆ E_dead :=
    Finset.insert_subset_iff.mpr ⟨hmem, hsub⟩
  have hcard_ins := Finset.card_le_card hss
  rw [Finset.card_insert_of_notMem hnot, hcard_prod, hE_eq] at hcard_ins
  change D0.card + 1 ≤ D1.card
  omega

/-- **Crucial-Layer Bound (`CL23 Lemma 45`):**
Every regular ROBP `M : ROBP W L` (`IsRegularROBP M`) that accepts at least one input
(`∃ x₀, evalROBP M x₀ = true`) has at most `W - 1` crucial layers (`(crucialLayers M).card ≤ W - 1`). -/
theorem cl23_lemma45_reg_robp_crucial_layers {W L : Nat} (M : ROBP W L)
    (hreg : IsRegularROBP M) (hacc : ∃ x₀ : Assignment L, evalROBP M x₀ = true) :
    (crucialLayers M).card ≤ W - 1 := by
  classical
  have hprefix : ∀ k : Nat, (hk : k ≤ L) →
      ((crucialLayers M).filter fun j : Fin L => j.val < k).card ≤ (deadNodes M k hk).card := by
    intro k
    induction k with
    | zero =>
        intro hk
        have hemp : ((crucialLayers M).filter fun j : Fin L => j.val < 0) = ∅ := by
          ext j; simp
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
    | succ k ih =>
        intro hk
        let j : Fin L := ⟨k, hk⟩
        have hstep := deadNodes_step_count M hreg j
        have ihk := ih (by omega)
        by_cases hj : j ∈ crucialLayers M
        · have hsub : ((crucialLayers M).filter fun i : Fin L => i.val < k + 1) =
              insert j ((crucialLayers M).filter fun i : Fin L => i.val < k) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hi, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
              · exact Or.inr ⟨hi, h1⟩
              · exact Or.inl (Fin.ext h1)
            · rintro (rfl | ⟨hi, hlt⟩)
              · exact ⟨hj, Nat.lt_succ_self k⟩
              · exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
          have hnot : j ∉ (crucialLayers M).filter fun i : Fin L => i.val < k := by
            simp [j]
          rw [hsub, Finset.card_insert_of_notMem hnot]
          have hcru : IsCrucialLayer M j := (mem_crucialLayers M j).mp hj
          exact Nat.le_trans (Nat.add_le_add_right ihk 1) (hstep.2 hcru)
        · have hsub : ((crucialLayers M).filter fun i : Fin L => i.val < k + 1) =
              (crucialLayers M).filter fun i : Fin L => i.val < k := by
            ext i
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hi, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
              · exact ⟨hi, h1⟩
              · exfalso; apply hj
                have hij : i = j := Fin.ext h1
                exact hij ▸ hi
            · rintro ⟨hi, hlt⟩
              exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
          rw [hsub]
          exact ihk.trans hstep.1
  have hL := hprefix L le_rfl
  have hfilt : (crucialLayers M).filter (fun j : Fin L => j.val < L) = crucialLayers M := by
    ext j; simp [j.isLt]
  rw [hfilt] at hL
  rcases hacc with ⟨x₀, hx₀⟩
  let v₀ := robpRunFrom M M.start 0 L (by omega) (fun i => x₀ i)
  have hv₀_live : CanAcceptFrom M L le_rfl v₀ := by
    refine ⟨fun i => Fin.elim0 (Fin.cast (Nat.sub_self L) i), ?_⟩
    have hrun0 : robpRunFrom M v₀ L (L - L) (by omega)
        (fun i => Fin.elim0 (Fin.cast (Nat.sub_self L) i)) = v₀ := by
      rw [robpRunFrom_cast_len M v₀ L (Nat.sub_self L) (by omega) (by omega) _ Fin.elim0
        (fun i => Fin.elim0 i)]
      rfl
    rw [hrun0]
    exact hx₀
  have hv₀_not : v₀ ∉ deadNodes M L le_rfl := by
    rw [mem_deadNodes]
    exact fun h => h hv₀_live
  have hss : insert v₀ (deadNodes M L le_rfl) ⊆ (Finset.univ : Finset (Fin W)) :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩
  have hcard := Finset.card_le_card hss
  rw [Finset.card_insert_of_notMem hv₀_not, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- **Crucial-Layer Subcube Hitting Lemma (`CL23 Lemma 46`):**
If `M : ROBP W L` accepts at least one input, and `H` contains an entire affine subcube agreeing
with some fixed `a : Assignment L` outside `crucialLayers M`, then `∃ x ∈ H, evalROBP M x = true`. -/
theorem cl23_lemma46_reg_robp_hitting_set {W L : Nat} (M : ROBP W L)
    (hacc : ∃ x₀ : Assignment L, evalROBP M x₀ = true)
    (H : Finset (Assignment L)) (a : Assignment L)
    (hsub : ∀ x : Assignment L, (∀ j : Fin L, j ∉ crucialLayers M → x j = a j) → x ∈ H) :
    ∃ x ∈ H, evalROBP M x = true := by
  have hstart : CanAcceptFrom M 0 (Nat.zero_le L) M.start := by
    rcases hacc with ⟨x₀, hx₀⟩
    dsimp only [evalROBP] at hx₀
    have hcast := robpRunFrom_cast_len M M.start 0 (Nat.sub_zero L).symm (by omega) (by omega)
      (fun i => x₀ i) (fun i => x₀ ⟨i.1, by omega⟩) (fun _ => rfl)
    rw [hcast] at hx₀
    exact ⟨_, hx₀⟩
  have hbuild : ∀ (k : Nat) (hk : k ≤ L),
      ∃ x : Assignment L,
        (∀ j : Fin L, j ∉ crucialLayers M → x j = a j) ∧
        CanAcceptFrom M k hk (robpRunFrom M M.start 0 k (by omega) (fun i => x ⟨i.1, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact ⟨a, fun _ _ => rfl, hstart⟩
    | succ k ih =>
        intro hk
        obtain ⟨xprev, hx_agree, hlive⟩ := ih (by omega)
        let j : Fin L := ⟨k, hk⟩
        let u := robpRunFrom M M.start 0 k (by omega) (fun i => xprev ⟨i.1, by omega⟩)
        have hu_reach : CanReachState M j.val (Nat.le_of_lt j.isLt) u :=
          ⟨fun i => xprev ⟨i.1, by omega⟩, rfl⟩
        have hstep_b : ∃ b : Bool,
            (j ∉ crucialLayers M → b = a j) ∧
            CanAcceptFrom M (k + 1) hk (M.step j u b) := by
          by_cases hj : j ∈ crucialLayers M
          · rcases (canAcceptFrom_iff_or M j u).mp hlive with h0 | h1
            · exact ⟨false, fun hnot => False.elim (hnot hj), h0⟩
            · exact ⟨true, fun hnot => False.elim (hnot hj), h1⟩
          · have hnot_cru : ¬ IsCrucialLayer M j := by
              rwa [← mem_crucialLayers]
            have hall_live : ∀ b : Bool, CanAcceptFrom M (k + 1) hk (M.step j u b) := by
              intro b
              by_contra hdead
              exact hnot_cru ⟨u, hu_reach, hlive, b, hdead⟩
            exact ⟨a j, fun _ => rfl, hall_live (a j)⟩
        rcases hstep_b with ⟨b, hb_agree, hb_live⟩
        let xnext : Assignment L := Function.update xprev j b
        refine ⟨xnext, ?_, ?_⟩
        · intro i hi
          by_cases hij : i = j
          · subst hij; simp only [xnext, Function.update_self]; exact hb_agree hi
          · simp only [xnext, Function.update_of_ne hij]; exact hx_agree i hi
        · dsimp only [robpRunFrom]
          have hcongr : (fun i : Fin k => xnext ⟨i.1, by omega⟩) =
              (fun i : Fin k => xprev ⟨i.1, by omega⟩) := by
            funext i
            have hne : (⟨i.1, by omega⟩ : Fin L) ≠ j := fun h => by
              have hv := congrArg Fin.val h
              dsimp only [j] at hv
              omega
            exact Function.update_of_ne hne b xprev
          have hlast : xnext ⟨k, by omega⟩ = b := by
            have heq : (⟨k, by omega⟩ : Fin L) = j := rfl
            rw [heq]; exact Function.update_self j b xprev
          have heq_idx : (⟨0 + k, by omega⟩ : Fin L) = j := Fin.ext (Nat.zero_add k)
          rw [hcongr, hlast, heq_idx]
          exact hb_live
  obtain ⟨x, hx_agree, hx_live⟩ := hbuild L le_rfl
  refine ⟨x, hsub x hx_agree, ?_⟩
  rcases hx_live with ⟨tailEnd, hacc_end⟩
  have hrun0 : robpRunFrom M
      (robpRunFrom M M.start 0 L (by omega) (fun i => x ⟨i.1, i.isLt⟩))
      L (L - L) (by omega) tailEnd =
      robpRunFrom M M.start 0 L (by omega) (fun i => x ⟨i.1, i.isLt⟩) := by
    rw [robpRunFrom_cast_len M _ L (Nat.sub_self L) (by omega) (by omega) tailEnd Fin.elim0
      (fun i => Fin.elim0 i)]
    rfl
  rw [hrun0] at hacc_end
  dsimp only [evalROBP]
  have heq_run : robpRunFrom M M.start 0 L (by omega) (fun i => x i) =
      robpRunFrom M M.start 0 L (by omega) (fun i => x ⟨i.1, i.isLt⟩) := by
    apply robpRunFrom_congr; intro i; rfl
  rw [heq_run]
  exact hacc_end

/-- A finite set `K ⊆ 𝔽₂^n` is a **rank-`r` Kakeya set** (`IsRankRKakeyaSet r K`) if for every
linear subspace `V ⊆ 𝔽₂^n` of dimension `≤ r`, `K` contains some affine translate `b + V`. -/
def IsRankRKakeyaSet {n : Nat} (r : Nat) (K : Finset (Assignment n)) : Prop :=
  ∀ V : LinearSubspace n, subspaceDim V ≤ r →
    ∃ b : Assignment n, ∀ v : Assignment n, vecZMod v ∈ V → vecXor b v ∈ K

private noncomputable def coordSubspace {n : Nat} (I : Finset (Fin n)) : LinearSubspace n where
  carrier := { w : Fin n → ZMod 2 | ∀ i : Fin n, i ∉ I → w i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' c w hw i hi := by simp [hw i hi]

private theorem subspaceDim_coordSubspace {n : Nat} (I : Finset (Fin n)) :
    subspaceDim (coordSubspace I) = I.card := by
  let e : coordSubspace I ≃ₗ[ZMod 2] (↥I → ZMod 2) :=
    { toFun := fun w i => w.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun i => if h : i ∈ I then f ⟨i, h⟩ else 0,
          fun i hi => by simp [hi]⟩
      left_inv := fun w => by
        ext i
        dsimp only
        split_ifs with h
        · rfl
        · exact (w.2 i h).symm
      right_inv := fun f => by
        ext ⟨i, hi⟩
        simp [hi] }
  rw [subspaceDim, e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **Rank-`(w - 1)` Kakeya Sets Hit All Regular Oblivious ROLBPs (`CL23 Theorem 18`):**
If `M : ObliviousROLBP W n` is regular (`IsRegularObliviousROLBP M`), accepts at least one input
(`∃ x₀, M.eval x₀ = true`), and `K : Finset (Assignment n)` satisfies `IsRankRKakeyaSet (W - 1) K`,
then `∃ x ∈ K, M.eval x = true`. -/
theorem cl23_thm18_kakeya_hits_reg_oblivious_rolbp {W n : Nat} (M : ObliviousROLBP W n)
    (hreg : IsRegularObliviousROLBP M) (hacc : ∃ x₀ : Assignment n, M.eval x₀ = true)
    {K : Finset (Assignment n)} (hK : IsRankRKakeyaSet (W - 1) K) :
    ∃ x ∈ K, M.eval x = true := by
  classical
  have hacc_bp : ∃ y₀ : Assignment n, evalROBP M.bp y₀ = true := by
    rcases hacc with ⟨x₀, hx₀⟩
    exact ⟨zmodToVec (M.linMap (vecZMod x₀)), hx₀⟩
  let I : Finset (Fin n) := crucialLayers M.bp
  have hI_card : I.card ≤ W - 1 := cl23_lemma45_reg_robp_crucial_layers M.bp hreg hacc_bp
  let CI := coordSubspace I
  let V : LinearSubspace n := CI.comap M.linMap.toLinearMap
  have hdimV : subspaceDim V = I.card := by
    let e : V ≃ₗ[ZMod 2] CI :=
      { toFun := fun w => ⟨M.linMap w.1, w.2⟩
        map_add' := fun x y => by ext i; simp
        map_smul' := fun c x => by ext i; simp
        invFun := fun y => ⟨M.linMap.symm y.1, by simp [V]⟩
        left_inv := fun w => by ext i; simp
        right_inv := fun y => by ext i; simp }
    rw [subspaceDim, e.finrank_eq, ← subspaceDim_coordSubspace I]
  obtain ⟨b, hb⟩ := hK V (hdimV ▸ hI_card)
  let a : Assignment n := zmodToVec (M.linMap (vecZMod b))
  let H : Finset (Assignment n) := K.image fun x => zmodToVec (M.linMap (vecZMod x))
  have hsub : ∀ y : Assignment n, (∀ j : Fin n, j ∉ I → y j = a j) → y ∈ H := by
    intro y hy
    let dv : Fin n → ZMod 2 := vecZMod y - M.linMap (vecZMod b)
    have hdv_CI : dv ∈ CI := by
      intro i hi
      dsimp only [dv, Pi.sub_apply]
      have hyi : vecZMod y i = vecZMod a i := by simp [vecZMod, hy i hi]
      have hai : (M.linMap (vecZMod b)) i = (vecZMod a) i := by
        dsimp only [a]; rw [vecZMod_zmodToVec]
      rw [hai, hyi, sub_self]
    let v : Assignment n := zmodToVec (M.linMap.symm dv)
    have hv_V : vecZMod v ∈ V := by
      simp [v, V, hdv_CI]
    refine Finset.mem_image.mpr ⟨vecXor b v, hb v hv_V, ?_⟩
    apply vecZMod_injective
    rw [vecZMod_zmodToVec, vecZMod_xor, map_add]
    dsimp only [v]
    rw [vecZMod_zmodToVec, LinearEquiv.apply_symm_apply]
    dsimp only [dv]
    abel
  obtain ⟨y, hyH, hy_acc⟩ := cl23_lemma46_reg_robp_hitting_set M.bp hacc_bp H a hsub
  obtain ⟨x, hxK, hxy⟩ := Finset.mem_image.mp hyH
  refine ⟨x, hxK, ?_⟩
  dsimp only [ObliviousROLBP.eval]
  rw [hxy]
  exact hy_acc

end RegularObliviousROLBP

/-! ## Section 2: Explicit `K_{n,r}` Set (`Theorem 19`), Poly-Time `klssHsgW` & `BinaryMachine` Bridge -/

section ExplicitKLSSHittingSet

/-- Explicit `CL23 Theorem 19` rank-`r` Kakeya construction `K_{n,r} ⊆ 𝔽₂^n`:
all vectors vanishing identically on at least one residue block `I_t = {i < n | i % 2^r = t}`
for `t < 2^r`. -/
def klssKakeyaSet (n r : Nat) : Finset (Assignment n) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ t : Fin (2 ^ r), ∀ i : Fin n, i.val % 2 ^ r = t.val → x i = false

private theorem mem_klssKakeyaSet {n r : Nat} (x : Assignment n) :
    x ∈ klssKakeyaSet n r ↔
      ∃ t : Fin (2 ^ r), ∀ i : Fin n, i.val % 2 ^ r = t.val → x i = false := by
  classical
  dsimp only [klssKakeyaSet]
  simp

private def natToAssignment (d k : Nat) : Assignment d :=
  fun i => decide ((k / 2 ^ i.val) % 2 = 1)

private def assignmentToNat {d : Nat} (u : Assignment d) : Nat :=
  ∑ i : Fin d, if u i then 2 ^ i.val else 0

private theorem assignmentToNat_lt (d : Nat) (u : Assignment d) : assignmentToNat u < 2 ^ d := by
  induction d with
  | zero =>
      dsimp only [assignmentToNat]
      simp
  | succ d ih =>
      dsimp only [assignmentToNat]
      rw [Fin.sum_univ_castSucc]
      have htail : (∑ i : Fin d, if u i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ d :=
        ih (fun i => u i.castSucc)
      have hlast : (if u (Fin.last d) then 2 ^ (Fin.last d).val else 0) ≤ 2 ^ d := by
        split_ifs <;> simp
      rw [pow_succ, mul_two]
      omega

private theorem natToAssignment_assignmentToNat (d : Nat) (u : Assignment d) :
    natToAssignment d (assignmentToNat u) = u := by
  induction d with
  | zero =>
      funext i; exact Fin.elim0 i
  | succ d ih =>
      funext i
      have hsplit : assignmentToNat u =
          assignmentToNat (fun j : Fin d => u j.castSucc) +
            if u (Fin.last d) then 2 ^ d else 0 := by
        dsimp only [assignmentToNat]
        rw [Fin.sum_univ_castSucc]
        simp
      have hlt : assignmentToNat (fun j : Fin d => u j.castSucc) < 2 ^ d :=
        assignmentToNat_lt d _
      refine Fin.lastCases ?last ?cast i
      case last =>
        dsimp only [natToAssignment]
        rw [hsplit]
        by_cases hu : u (Fin.last d)
        · simp only [Fin.val_last, hu, ↓reduceIte]
          have hdiv : (assignmentToNat (fun j : Fin d => u j.castSucc) + 2 ^ d) / 2 ^ d = 1 := by
            rw [Nat.add_div (by positivity), Nat.div_eq_of_lt hlt,
              Nat.div_self (by positivity), Nat.mod_self, Nat.zero_add, add_zero,
              Nat.mod_eq_of_lt hlt]
            simp [not_le.mpr hlt]
          rw [hdiv]
          simp [hu]
        · simp only [Fin.val_last, hu, Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [Nat.div_eq_of_lt hlt]
          simp [hu]
      case cast =>
        intro j
        have hih := congrFun (ih (fun k : Fin d => u k.castSucc)) j
        dsimp only [natToAssignment] at hih ⊢
        rw [hsplit]
        have hdiv : (assignmentToNat (fun k : Fin d => u k.castSucc) +
            if u (Fin.last d) then 2 ^ d else 0) / 2 ^ j.val % 2 =
            assignmentToNat (fun k : Fin d => u k.castSucc) / 2 ^ j.val % 2 := by
          by_cases hu : u (Fin.last d)
          · simp only [hu, ↓reduceIte]
            have hexp : 2 ^ d = 2 ^ j.val * 2 ^ (d - j.val) := by
              rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt j.isLt)]
            have h2k : 2 ^ (d - j.val) = 2 * 2 ^ (d - j.val - 1) := by
              have hsub : d - j.val = (d - j.val - 1) + 1 := by omega
              conv_lhs => rw [hsub, pow_succ, mul_comm]
            rw [hexp, h2k, Nat.add_mul_div_left _ _ (by positivity),
              Nat.add_mul_mod_self_left]
          · simp [hu]
        have hcastv : j.castSucc.val = j.val := rfl
        rw [hcastv, hdiv]
        exact hih

/-- **Explicit Rank-`r` Kakeya Set (`CL23 Theorem 19`):**
`klssKakeyaSet n r` is a rank-`r` Kakeya set (`IsRankRKakeyaSet r (klssKakeyaSet n r)`) and has
cardinality at most `2 ^ (r + (n - n / 2 ^ r)) ≤ 2 ^ r * 2 ^ (n - n / 2 ^ r)`. -/
theorem cl23_thm19_klss_kakeya (n r : Nat) :
    IsRankRKakeyaSet r (klssKakeyaSet n r) ∧
    (klssKakeyaSet n r).card ≤ 2 ^ (r + (n - n / 2 ^ r)) := by
  classical
  constructor
  · intro V hdimV
    let d := subspaceDim V
    have hpow_le : 2 ^ d ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hdimV
    let vOfT : Fin (2 ^ r) → Assignment n := fun t =>
      if _ht : t.val < 2 ^ d then subspaceEmbed V (natToAssignment d t.val) else vecZero n
    let b : Assignment n := fun i =>
      vOfT ⟨i.val % 2 ^ r, Nat.mod_lt _ (by positivity)⟩ i
    refine ⟨b, fun v hv => ?_⟩
    obtain ⟨u, rfl⟩ := (mem_subspace_iff_exists_subspaceEmbed V v).mp hv
    let t₀ : Nat := assignmentToNat u
    have ht₀_d : t₀ < 2 ^ d := assignmentToNat_lt d u
    have ht₀_r : t₀ < 2 ^ r := lt_of_lt_of_le ht₀_d hpow_le
    rw [mem_klssKakeyaSet]
    refine ⟨⟨t₀, ht₀_r⟩, fun i hi => ?_⟩
    dsimp only [vecXor, b]
    have hidx : (⟨i.val % 2 ^ r, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ r)) = ⟨t₀, ht₀_r⟩ :=
      Fin.ext hi
    rw [hidx]
    dsimp only [vOfT]
    simp only [ht₀_d, ↓reduceDIte, t₀, natToAssignment_assignmentToNat d u]
    exact Bool.xor_self _
  · let blockSlice (t : Fin (2 ^ r)) : Finset (Assignment n) :=
      Finset.univ.filter fun x : Assignment n => ∀ i : Fin n, i.val % 2 ^ r = t.val → x i = false
    have hun : klssKakeyaSet n r = Finset.univ.biUnion blockSlice := by
      ext x
      simp only [mem_klssKakeyaSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
        blockSlice, Finset.mem_filter]
    have hblock_card : ∀ t : Fin (2 ^ r), (blockSlice t).card ≤ 2 ^ (n - n / 2 ^ r) := by
      intro t
      let I_t : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val % 2 ^ r = t.val
      let J_t : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val % 2 ^ r ≠ t.val
      have hIt_ge : n / 2 ^ r ≤ I_t.card := by
        let f : Fin (n / 2 ^ r) → Fin n := fun k =>
          ⟨k.val * 2 ^ r + t.val, by
            have hk1 : k.val + 1 ≤ n / 2 ^ r := k.isLt
            have h1 : (k.val + 1) * 2 ^ r ≤ (n / 2 ^ r) * 2 ^ r :=
              Nat.mul_le_mul_right _ hk1
            have h2 : (n / 2 ^ r) * 2 ^ r ≤ n := Nat.div_mul_le_self n (2 ^ r)
            have ht : t.val < 2 ^ r := t.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega⟩
        have hfinj : Function.Injective f := fun k₁ k₂ h => by
          have hv := congrArg Fin.val h
          dsimp only [f] at hv
          have hmul : k₁.val * 2 ^ r = k₂.val * 2 ^ r := Nat.add_right_cancel hv
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity) hmul)
        have hsub : Finset.univ.image f ⊆ I_t := by
          intro i hi
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
          simp only [I_t, Finset.mem_filter, Finset.mem_univ, true_and, f]
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt t.isLt]
        calc n / 2 ^ r = (Finset.univ : Finset (Fin (n / 2 ^ r))).card := by simp
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
          _ ≤ I_t.card := Finset.card_le_card hsub
      have hIJ_sum : I_t.card + J_t.card = n := by
        have hdisj : Disjoint I_t J_t := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [I_t, J_t, Finset.mem_filter] at h1 h2
          exact h2.2 h1.2
        have hun_ij : I_t ∪ J_t = Finset.univ := by
          ext i
          simp only [I_t, J_t, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          simp [Classical.em]
        rw [← Finset.card_union_of_disjoint hdisj, hun_ij, Finset.card_univ, Fintype.card_fin]
      have hJt_le : J_t.card ≤ n - n / 2 ^ r := by omega
      let restr : Assignment n → (↥J_t → Bool) := fun x j => x j.1
      have hinj : ∀ x₁ ∈ blockSlice t, ∀ x₂ ∈ blockSlice t, restr x₁ = restr x₂ → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂ heq
        funext i
        by_cases hi : i ∈ J_t
        · exact congrFun heq ⟨i, hi⟩
        · have hi_mod : i.val % 2 ^ r = t.val := by
            simp only [J_t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            exact hi
          simp only [blockSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          rw [hx₁ i hi_mod, hx₂ i hi_mod]
      calc (blockSlice t).card
          = ((blockSlice t).image restr).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (↥J_t → Bool)).card := Finset.card_le_univ _
        _ = 2 ^ J_t.card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe]
        _ ≤ 2 ^ (n - n / 2 ^ r) := Nat.pow_le_pow_right (by omega) hJt_le
    calc (klssKakeyaSet n r).card
        = (Finset.univ.biUnion blockSlice).card := by rw [hun]
      _ ≤ ∑ t : Fin (2 ^ r), (blockSlice t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin (2 ^ r), 2 ^ (n - n / 2 ^ r) := Finset.sum_le_sum fun t _ => hblock_card t
      _ = 2 ^ r * 2 ^ (n - n / 2 ^ r) := by rw [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      _ = 2 ^ (r + (n - n / 2 ^ r)) := (pow_add 2 r _).symm

/-- **Explicit Hitting Set for Regular Oblivious ROLBPs (`CL23 Corollary 47`):**
For every regular oblivious ROLBP `M : ObliviousROLBP W n` accepting at least one input,
`klssKakeyaSet n (W - 1)` (of size `≤ 2 ^ (W - 1 + (n - n / 2 ^ (W - 1)))`) contains an
accepting input for `M`. -/
theorem cl23_cor47_explicit_hitting_set {W n : Nat} (M : ObliviousROLBP W n)
    (hreg : IsRegularObliviousROLBP M) (hacc : ∃ x₀ : Assignment n, M.eval x₀ = true) :
    ∃ x ∈ klssKakeyaSet n (W - 1), M.eval x = true :=
  cl23_thm18_kakeya_hits_reg_oblivious_rolbp M hreg hacc (cl23_thm19_klss_kakeya n (W - 1)).1

/-- LSB-first `r`-bit binary representation of `k mod 2^r` as a `Word` of length `r`. -/
def natToWord : Nat → Nat → Word
  | 0, _ => []
  | r + 1, k => decide (k % 2 = 1) :: natToWord r (k / 2)

private theorem natToWord_length (r k : Nat) : (natToWord r k).length = r := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih => simp [natToWord, ih]

private theorem natToWord_eq_iff (r k₁ k₂ : Nat) :
    natToWord r k₁ = natToWord r k₂ ↔ k₁ % 2 ^ r = k₂ % 2 ^ r := by
  induction r generalizing k₁ k₂ with
  | zero => simp [natToWord, Nat.mod_one]
  | succ r ih =>
      simp only [natToWord, List.cons.injEq, ih]
      constructor
      · rintro ⟨hbit, hdiv⟩
        have hb : k₁ % 2 = k₂ % 2 := by
          rcases Nat.mod_two_eq_zero_or_one k₁ with h1 | h1 <;>
            rcases Nat.mod_two_eq_zero_or_one k₂ with h2 | h2 <;> simp_all
        have h1 : k₁ % 2 ^ (r + 1) = k₁ % 2 + 2 * ((k₁ / 2) % 2 ^ r) := by
          rw [pow_succ, mul_comm, Nat.mod_mul, Nat.add_comm]
        have h2 : k₂ % 2 ^ (r + 1) = k₂ % 2 + 2 * ((k₂ / 2) % 2 ^ r) := by
          rw [pow_succ, mul_comm, Nat.mod_mul, Nat.add_comm]
        rw [h1, h2, hb, hdiv]
      · intro hmod
        have hk1 : k₁ % 2 = (k₁ % 2 ^ (r + 1)) % 2 := by
          rw [Nat.mod_mod_of_dvd _ ⟨2 ^ r, by rw [pow_succ, mul_comm]⟩]
        have hk2 : k₂ % 2 = (k₂ % 2 ^ (r + 1)) % 2 := by
          rw [Nat.mod_mod_of_dvd _ ⟨2 ^ r, by rw [pow_succ, mul_comm]⟩]
        have hb : decide (k₁ % 2 = 1) = decide (k₂ % 2 = 1) := by
          rw [hk1, hk2, hmod]
        have hdv1 : (k₁ / 2) % 2 ^ r = (k₁ % 2 ^ (r + 1)) / 2 := by
          have h1 : k₁ % 2 ^ (r + 1) = k₁ % 2 + 2 * ((k₁ / 2) % 2 ^ r) := by
            rw [pow_succ, mul_comm, Nat.mod_mul, Nat.add_comm]
          rw [h1, Nat.add_mul_div_left _ _ (by norm_num),
            Nat.div_eq_of_lt (Nat.mod_lt k₁ (by norm_num)), Nat.zero_add]
        have hdv2 : (k₂ / 2) % 2 ^ r = (k₂ % 2 ^ (r + 1)) / 2 := by
          have h2 : k₂ % 2 ^ (r + 1) = k₂ % 2 + 2 * ((k₂ / 2) % 2 ^ r) := by
            rw [pow_succ, mul_comm, Nat.mod_mul, Nat.add_comm]
          rw [h2, Nat.add_mul_div_left _ _ (by norm_num),
            Nat.div_eq_of_lt (Nat.mod_lt k₂ (by norm_num)), Nat.zero_add]
        exact ⟨hb, by rw [hdv1, hdv2, hmod]⟩

private def revStepW (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)

private theorem revStepW_cons (b b' : Bool) (rs out u : Word) :
    revStepW b (pairWord (b' :: rs) out) u = pairWord rs (b' :: out) := by
  simp only [revStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]

private theorem core_revW : CorePolyTimeFn (fun x : Word => x.reverse) := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hhead : CorePolyTimeFn (fun p : Word =>
      match fstWord (fstWord (sndWord p)) with | [] => [] | b :: _ => [b]) :=
    core_comp core_headBit hrem
  have hstep : CorePolyTimeFn (fun p =>
      revStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite hhead (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [revStepW]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc; refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp only [revStepW, fstWord_pairWord, List.isEmpty_nil,
          ↓reduceIte], hl⟩
      | cons b rs => exact ⟨rs, b :: out, by simp only [revStepW, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => revStepW b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out u h; cases rem with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons, List.length_nil] at h; cases h
    | cons _ xs ih => intro rem out u h; cases rem with
        | nil => simp only [List.length_nil, List.length_cons] at h; cases h
        | cons b rs =>
            rw [List.foldl_cons, revStepW_cons, ih rs (b :: out) u (Nat.succ.inj h)]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact (core_snd_of hloop).of_eq fun x => by
    have hf := congrArg sndWord (hfold x x [] x rfl)
    simpa only [sndWord_pairWord, List.append_nil] using hf

private def incStepW (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  if rem.isEmpty then acc
  else
    let b := rem.headD false
    let st := sndWord acc
    let c := (fstWord st).headD false
    let out := sndWord st
    pairWord rem.tail (pairWord [b && c] ((xor b c) :: out))

private def incBitsAux : Bool → Word → Word
  | false, w => w
  | true, [] => []
  | true, b :: bs => (!b) :: incBitsAux b bs

/-- Polynomial-time LSB-first binary increment modulo `2 ^ cur.length` on `Word`. -/
def incBitsW (cur : Word) : Word :=
  (sndWord (sndWord (cur.foldl (fun a b => incStepW b a cur)
    (pairWord cur (pairWord [true] []))))).reverse

private theorem incStepW_cons (b' b : Bool) (rs : Word) (c : Bool) (out u : Word) :
    incStepW b' (pairWord (b :: rs) (pairWord [c] out)) u =
      pairWord rs (pairWord [b && c] ((xor b c) :: out)) := by
  simp only [incStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]

private theorem incBitsW_eq_aux (w : Word) : incBitsW w = incBitsAux true w := by
  have hfold : ∀ (xs rem : Word) (c : Bool) (out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => incStepW b a u) (pairWord rem (pairWord [c] out)) =
        pairWord [] (pairWord [c && rem.all id] ((incBitsAux c rem).reverse ++ out)) := by
    intro xs
    induction xs with
    | nil =>
        intro rem c out u hlen
        cases rem with
        | nil => cases c <;> simp [incBitsAux]
        | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; cases hlen
    | cons _ bs ih =>
        intro rem c out u hlen
        cases rem with
        | nil => simp only [List.length_nil, List.length_cons] at hlen; cases hlen
        | cons b rs =>
            rw [List.foldl_cons, incStepW_cons,
              ih rs (b && c) ((xor b c) :: out) u (Nat.succ.inj hlen)]
            congr 2
            · cases c <;> cases b <;> simp [List.all_cons, Bool.and_assoc]
            · cases c <;> simp [incBitsAux, List.reverse_cons, List.append_assoc]
  have hf := congrArg (fun z => (sndWord (sndWord z)).reverse) (hfold w w true [] w rfl)
  simp only [sndWord_pairWord, List.append_nil, List.reverse_reverse] at hf
  exact hf

private theorem incBitsW_length (w : Word) : (incBitsW w).length = w.length := by
  rw [incBitsW_eq_aux]
  have haux : ∀ (c : Bool) (xs : Word), (incBitsAux c xs).length = xs.length := by
    intro c xs
    induction xs generalizing c with
    | nil => cases c <;> rfl
    | cons b bs ih => cases c <;> simp [incBitsAux, ih]
  exact haux true w

private theorem incBitsW_natToWord (r k : Nat) :
    incBitsW (natToWord r k) = natToWord r (k + 1) := by
  rw [incBitsW_eq_aux]
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
      simp only [natToWord, incBitsAux]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hk1' : (k + 1) % 2 = 1 := by omega
        have hdv : (k + 1) / 2 = k / 2 := by omega
        have hfalse : decide (k % 2 = 1) = false := by simp [hk0]
        rw [hfalse]
        simp only [Bool.not_false, hk1', decide_true, hdv, incBitsAux]
      · have hk0' : (k + 1) % 2 = 0 := by omega
        have hdv : (k + 1) / 2 = k / 2 + 1 := by omega
        have htrue : decide (k % 2 = 1) = true := by simp [hk1]
        rw [htrue]
        simp only [Bool.not_true, hk0', decide_eq_true_eq, Nat.zero_ne_one, decide_false, hdv]
        exact congrArg (false :: ·) (ih (k / 2))

private theorem core_incBitsW : CorePolyTimeFn incBitsW := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hst := core_snd_of hacc
  have hb : CorePolyTimeFn (fun p : Word =>
      match fstWord (fstWord (sndWord p)) with | [] => [] | b :: _ => [b]) :=
    core_comp core_headBit hrem
  have hc : CorePolyTimeFn (fun p : Word =>
      match fstWord (sndWord (fstWord (sndWord p))) with | [] => [] | b :: _ => [b]) :=
    core_comp core_headBit (core_fst_of hst)
  have hout := core_snd_of hst
  have hstep : CorePolyTimeFn (fun p =>
      incStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair
          (core_ite hb (core_ite hc (core_const [true]) (core_const [false])) (core_const [false]))
          (core_ite hb
            (core_ite hc (core_consBit_of hout false) (core_consBit_of hout true))
            (core_ite hc (core_consBit_of hout true) (core_consBit_of hout false)))))).of_eq
      fun p => by
        dsimp only [incStepW]
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons b _ =>
            cases fstWord (sndWord (fstWord (sndWord p))) with
            | nil => cases b <;> rfl
            | cons c _ => cases b <;> cases c <;> rfl
  have hinit : CorePolyTimeFn (fun u => pairWord u (pairWord [true] [])) :=
    core_pair core_id (core_const (pairWord [true] []))
  have hloop := core_loopBits_bounded core_id hinit hstep
    (fun u acc => ∃ (rem : Word) (c : Bool) (out : Word),
      acc = pairWord rem (pairWord [c] out) ∧ rem.length + out.length = u.length) 6 1
    (fun u => ⟨u, true, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, c, out, hacc_eq, hl⟩ => by
      subst hacc_eq
      refine ⟨by simp only [pairWord_length, List.length_singleton, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], c, out,
            by simp only [incStepW, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs =>
          exact ⟨rs, b && c, xor b c :: out,
            by simp only [incStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
            by simp only [List.length_cons] at hl ⊢; omega⟩)
  exact (core_comp core_revW (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

private def zeroCurStepW (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  if rem.isEmpty then acc else pairWord rem.tail (false :: sndWord acc)

private def zeroCurW (u : Word) : Word :=
  sndWord ((fstWord (sndWord u)).foldl (fun a b => zeroCurStepW b a u)
    (pairWord (fstWord (sndWord u)) []))

private theorem zeroCurStepW_cons (b b' : Bool) (rs out u : Word) :
    zeroCurStepW b (pairWord (b' :: rs) out) u = pairWord rs (false :: out) := by
  simp only [zeroCurStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.tail_cons]

private theorem zeroCurW_eq_replicate (u : Word) :
    zeroCurW u = List.replicate (fstWord (sndWord u)).length false := by
  have hfold : ∀ (xs rem out : Word), rem.length = xs.length →
      xs.foldl (fun a b => zeroCurStepW b a u) (pairWord rem out) =
        pairWord [] (List.replicate rem.length false ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out h
        cases rem with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons, List.length_nil] at h; cases h
    | cons _ xs ih =>
        intro rem out h
        cases rem with
        | nil => simp only [List.length_nil, List.length_cons] at h; cases h
        | cons b rs =>
            rw [List.foldl_cons, zeroCurStepW_cons, ih rs (false :: out) (Nat.succ.inj h)]
            simp only [List.length_cons, List.replicate_succ', List.append_assoc,
              List.singleton_append]
  have hf := congrArg sndWord (hfold (fstWord (sndWord u)) (fstWord (sndWord u)) [] rfl)
  simp only [sndWord_pairWord, List.append_nil] at hf
  exact hf

private theorem core_zeroCurW : CorePolyTimeFn zeroCurW := by
  have hxs : CorePolyTimeFn (fun u : Word => fstWord (sndWord u)) := core_fst_of core_snd
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      zeroCurStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_consBit_of hout false))).of_eq fun p => by
      dsimp only [zeroCurStepW]
      cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded hxs (core_pair hxs (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length) 3 1
    (fun u => ⟨fstWord (sndWord u), [], rfl, by
      simpa only [List.length_nil, Nat.add_zero] using
        (fstWord_length_le (sndWord u)).trans (sndWord_length_le u)⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hl⟩ => by
      subst hacc_eq
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], out,
            by simp only [zeroCurStepW, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons _ rs =>
          exact ⟨rs, false :: out,
            by simp only [zeroCurStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons],
            by simp only [List.length_cons] at hl ⊢; omega⟩)
  exact core_snd_of hloop

private def klssStepW (_ : Bool) (acc u : Word) : Word :=
  let rem := fstWord (fstWord acc)
  if rem.isEmpty then acc
  else
    let cur := sndWord (fstWord acc)
    let srem := fstWord (sndWord acc)
    let outRev := sndWord (sndWord acc)
    let tBits := fstWord (sndWord (sndWord u))
    let hit := cur == tBits
    let bit := if hit then false else srem.headD false
    let srem' := if hit then srem else srem.tail
    pairWord (pairWord rem.tail (incBitsW cur)) (pairWord srem' (bit :: outRev))

/-- Uniform polynomial-time explicit KLSS hitting-set generator (`CL23 Theorem 16`):
given packed input `u = pairWord unary_n (pairWord r_bits (pairWord t_bits seed))`, outputs
the `n`-bit vector `(klssHsgW u : Word)` matching `seed` everywhere outside the `t_bits` residue
class modulo `2 ^ r_bits.length` and emitting `false` at every index in block `t_bits`. -/
def klssHsgW (u : Word) : Word :=
  let un := fstWord u
  let rest := sndWord u
  let seed := sndWord (sndWord rest)
  let initAcc := pairWord (pairWord un (zeroCurW u)) (pairWord seed [])
  let finAcc := un.foldl (fun a b => klssStepW b a u) initAcc
  (sndWord (sndWord finAcc)).reverse

/-- **Uniform Word-Model Computability of `klssHsgW` (`CL23 Theorem 16`, `CorePolyTimeFn`):** -/
theorem cl23_thm16_hsg_core_poly : CorePolyTimeFn klssHsgW := by
  have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of (core_fst_of hacc)
  have hcur := core_snd_of (core_fst_of hacc)
  have hsrem := core_fst_of (core_snd_of hacc)
  have houtRev := core_snd_of (core_snd_of hacc)
  have htBits := core_fst_of (core_snd_of (core_snd_of hu))
  have hhit := core_eq hcur htBits
  have hsremHead : CorePolyTimeFn (fun p : Word =>
      match fstWord (sndWord (fstWord (sndWord p))) with | [] => [] | b :: _ => [b]) :=
    core_comp core_headBit hsrem
  have hstep : CorePolyTimeFn (fun p =>
      klssStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair
        (core_pair (core_tailW_of hrem) (core_comp core_incBitsW hcur))
        (core_pair
          (core_ite hhit hsrem (core_tailW_of hsrem))
          (core_ite hhit (core_consBit_of houtRev false)
            (core_ite hsremHead (core_consBit_of houtRev true)
              (core_consBit_of houtRev false)))))).of_eq fun p => by
      dsimp only [klssStepW]
      cases fstWord (fstWord (fstWord (sndWord p))) with
      | nil => rfl
      | cons _ _ =>
          dsimp only [List.isEmpty_cons, Bool.false_eq_true]
          cases hheq : (sndWord (fstWord (fstWord (sndWord p))) ==
              fstWord (sndWord (sndWord (sndWord (sndWord p)))))
          · simp only [hheq, ↓reduceIte, Bool.false_eq_true]
            cases fstWord (sndWord (fstWord (sndWord p))) with
            | nil => simp [hheq]
            | cons b _ => cases b <;> simp [hheq]
          · simp [hheq]
  have hinit : CorePolyTimeFn (fun u : Word =>
      pairWord (pairWord (fstWord u) (zeroCurW u))
        (pairWord (sndWord (sndWord (sndWord u))) [])) :=
    core_pair (core_pair core_fst core_zeroCurW)
      (core_pair (core_snd_of (core_snd_of core_snd)) (core_const []))
  have hloop := core_loopBits_bounded core_fst hinit hstep
    (fun u acc => ∃ rem cur srem outRev,
      acc = pairWord (pairWord rem cur) (pairWord srem outRev) ∧
      rem.length + outRev.length ≤ u.length ∧
      cur.length ≤ u.length ∧ srem.length ≤ u.length) 9 1
    (fun u => ⟨fstWord u, zeroCurW u, sndWord (sndWord (sndWord u)), [], rfl,
      by simpa only [List.length_nil, Nat.add_zero] using fstWord_length_le u,
      by rw [zeroCurW_eq_replicate, List.length_replicate]
         exact (fstWord_length_le (sndWord u)).trans (sndWord_length_le u),
      (sndWord_length_le _).trans ((sndWord_length_le _).trans (sndWord_length_le u))⟩)
    (fun u _ acc ⟨rem, cur, srem, outRev, hacc_eq, hl1, hl2, hl3⟩ => by
      subst hacc_eq
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], cur, srem, outRev,
            by simp only [klssStepW, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte],
            hl1, hl2, hl3⟩
      | cons _ rs =>
          refine ⟨rs, incBitsW cur,
            (if cur == fstWord (sndWord (sndWord u)) then srem else srem.tail),
            (if cur == fstWord (sndWord (sndWord u)) then false else srem.headD false) :: outRev,
            by simp only [klssStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons],
            by simp only [List.length_cons] at hl1 ⊢; omega,
            by rw [incBitsW_length]; exact hl2, ?_⟩
          split_ifs
          · exact hl3
          · exact le_trans (by simp only [List.length_tail]; omega) hl3)
  exact (core_comp core_revW (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

/-- **Clocked Physical `BinaryMachine` Compilation (`CL23 Theorem 16`, `Type 0` `BMPolyTimeFn`):**
`klssHsgW` compiles directly via `coreWordExpr_to_bm_polyTimeFn` into a concrete polynomial-time
clocked 3-symbol single-tape `BinaryMachine` transducer. -/
theorem cl23_thm16_hsg_bm_polyTimeFn : BMPolyTimeFn klssHsgW :=
  coreWordExpr_to_bm_polyTimeFn cl23_thm16_hsg_core_poly

/-- Canonical packed input `Word` for `klssHsgW` on length `n`, rank `r`, block `t : Fin (2 ^ r)`,
and seed word `seed`. -/
def klssInputWord (n r : Nat) (t : Fin (2 ^ r)) (seed : Word) : Word :=
  pairWord (List.replicate n true)
    (pairWord (List.replicate r false) (pairWord (natToWord r t.val) seed))

/-- Convert an `n`-bit `Word` (defaulting out-of-range bits to `false`) into `Assignment n`. -/
def wordToAssignment (n : Nat) (w : Word) : Assignment n :=
  fun i => w.getD i.val false

private theorem natToWord_zero (r : Nat) : natToWord r 0 = List.replicate r false := by
  induction r with
  | zero => rfl
  | succ r ih => simp [natToWord, ih, List.replicate_succ]

private def klssRef (k m r : Nat) (t : Fin (2 ^ r)) (srem : Word) : Word :=
  match m with
  | 0 => []
  | m + 1 =>
      if k % 2 ^ r = t.val then
        false :: klssRef (k + 1) m r t srem
      else
        srem.headD false :: klssRef (k + 1) m r t srem.tail

private theorem klssStepW_cons (b b' : Bool) (rs cur srem outRev u : Word) :
    klssStepW b (pairWord (pairWord (b' :: rs) cur) (pairWord srem outRev)) u =
      let tBits := fstWord (sndWord (sndWord u))
      let hit := cur == tBits
      let bit := if hit then false else srem.headD false
      let srem' := if hit then srem else srem.tail
      pairWord (pairWord rs (incBitsW cur)) (pairWord srem' (bit :: outRev)) := by
  simp only [klssStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.tail_cons]

private theorem klssHsgW_fold_ref (n r : Nat) (t : Fin (2 ^ r)) (seed : Word) (m : Nat) :
    ∀ (k : Nat) (rem srem outRev : Word), rem.length = m →
      ∃ srem',
        (List.replicate m true).foldl (fun a b => klssStepW b a (klssInputWord n r t seed))
          (pairWord (pairWord rem (natToWord r k)) (pairWord srem outRev)) =
          pairWord (pairWord [] (natToWord r (k + m)))
            (pairWord srem' ((klssRef k m r t srem).reverse ++ outRev)) := by
  induction m with
  | zero =>
      intro k rem srem outRev hrem
      cases rem with
      | nil => exact ⟨srem, by simp [klssRef]⟩
      | cons _ _ => simp only [List.length_cons, List.length_nil] at hrem; cases hrem
  | succ m ih =>
      intro k rem srem outRev hrem
      cases rem with
      | nil => simp only [List.length_nil, List.length_cons] at hrem; cases hrem
      | cons _ rs =>
          rw [List.replicate_succ, List.foldl_cons, klssStepW_cons]
          have htBits : fstWord (sndWord (sndWord (klssInputWord n r t seed))) =
              natToWord r t.val := by
            simp only [klssInputWord, fstWord_pairWord, sndWord_pairWord]
          dsimp only
          rw [htBits, incBitsW_natToWord]
          have hbeq : (natToWord r k == natToWord r t.val) = decide (k % 2 ^ r = t.val) := by
            by_cases hk : k % 2 ^ r = t.val
            · have heq : natToWord r k = natToWord r t.val :=
                (natToWord_eq_iff r k t.val).mpr (by rwa [Nat.mod_eq_of_lt t.isLt])
              rw [decide_eq_true hk, heq, beq_self_eq_true]
            · have hne : natToWord r k ≠ natToWord r t.val := fun heq =>
                hk (by have h := (natToWord_eq_iff r k t.val).mp heq
                       rwa [Nat.mod_eq_of_lt t.isLt] at h)
              rw [decide_eq_false hk, beq_eq_false_iff_ne.mpr hne]
          rw [hbeq]
          by_cases hk : k % 2 ^ r = t.val
          · have hdt : decide (k % 2 ^ r = t.val) = true := decide_eq_true hk
            rw [hdt]
            simp only [↓reduceIte, klssRef, hk]
            obtain ⟨srem', hrec⟩ := ih (k + 1) rs srem (false :: outRev) (Nat.succ.inj hrem)
            refine ⟨srem', ?_⟩
            rw [hrec]
            simp only [Nat.add_assoc, show 1 + m = m + 1 by omega, List.reverse_cons,
              List.append_assoc, List.singleton_append]
          · have hdf : decide (k % 2 ^ r = t.val) = false := decide_eq_false hk
            rw [hdf]
            simp only [Bool.false_eq_true, ↓reduceIte, klssRef, hk]
            obtain ⟨srem', hrec⟩ := ih (k + 1) rs srem.tail (srem.headD false :: outRev)
              (Nat.succ.inj hrem)
            refine ⟨srem', ?_⟩
            rw [hrec]
            simp only [Nat.add_assoc, show 1 + m = m + 1 by omega, List.reverse_cons,
              List.append_assoc, List.singleton_append]

private theorem klssHsgW_eq_klssRef (n r : Nat) (t : Fin (2 ^ r)) (seed : Word) :
    klssHsgW (klssInputWord n r t seed) = klssRef 0 n r t seed := by
  have hz : zeroCurW (klssInputWord n r t seed) = natToWord r 0 := by
    rw [zeroCurW_eq_replicate, natToWord_zero]
    simp [klssInputWord]
  have hbase : klssHsgW (klssInputWord n r t seed) =
      (sndWord (sndWord ((List.replicate n true).foldl
        (fun a b => klssStepW b a (klssInputWord n r t seed))
        (pairWord (pairWord (List.replicate n true) (natToWord r 0)) (pairWord seed []))))).reverse := by
    conv_lhs => unfold klssHsgW
    dsimp only
    rw [hz]
    simp only [klssInputWord, fstWord_pairWord, sndWord_pairWord]
  obtain ⟨srem', hfold⟩ :=
    klssHsgW_fold_ref n r t seed n 0 (List.replicate n true) seed [] (List.length_replicate)
  have hrev := congrArg (fun z => (sndWord (sndWord z)).reverse) hfold
  simp only [sndWord_pairWord, List.append_nil, List.reverse_reverse] at hrev
  exact hbase.trans hrev

private theorem klssRef_hit_false (m r : Nat) (t : Fin (2 ^ r)) :
    ∀ (k j : Nat) (srem : Word), j < m → (k + j) % 2 ^ r = t.val →
      (klssRef k m r t srem).getD j false = false := by
  induction m with
  | zero => intro _ _ _ hj; omega
  | succ m ih =>
      intro k j srem hj hmod
      cases j with
      | zero =>
          simp only [Nat.add_zero] at hmod
          simp only [klssRef, hmod, ↓reduceIte, List.getD_cons_zero]
      | succ j =>
          dsimp only [klssRef]
          have hmod' : (k + 1 + j) % 2 ^ r = t.val := by
            rw [show k + 1 + j = k + (j + 1) by omega]; exact hmod
          split_ifs
          · simpa only [List.getD_cons_succ] using ih (k + 1) j srem (by omega) hmod'
          · simpa only [List.getD_cons_succ] using ih (k + 1) j srem.tail (by omega) hmod'

private theorem klssHsgW_mem_klssKakeyaSet (n r : Nat) (t : Fin (2 ^ r)) (seed : Word) :
    wordToAssignment n (klssHsgW (klssInputWord n r t seed)) ∈ klssKakeyaSet n r := by
  rw [mem_klssKakeyaSet]
  refine ⟨t, fun i hi => ?_⟩
  dsimp only [wordToAssignment]
  rw [klssHsgW_eq_klssRef]
  exact klssRef_hit_false n r t 0 i.val seed i.isLt (by simpa only [Nat.zero_add] using hi)

private def extractNonHit (n r : Nat) (t : Fin (2 ^ r)) (x : Assignment n) : Nat → Nat → Word
  | _, 0 => []
  | k, m + 1 =>
      if k % 2 ^ r = t.val then extractNonHit n r t x (k + 1) m
      else (if h : k < n then x ⟨k, h⟩ else false) :: extractNonHit n r t x (k + 1) m

private theorem extractNonHit_length_le (n r : Nat) (t : Fin (2 ^ r)) (x : Assignment n) :
    ∀ m k : Nat, k + m ≤ n →
      (extractNonHit n r t x k m).length ≤
        (Finset.univ.filter fun i : Fin n =>
          k ≤ i.val ∧ i.val < k + m ∧ i.val % 2 ^ r ≠ t.val).card := by
  intro m
  induction m with
  | zero =>
      intro k _
      simp [extractNonHit]
  | succ m ih =>
      intro k hkm
      dsimp only [extractNonHit]
      by_cases hmod : k % 2 ^ r = t.val
      · simp only [hmod, ↓reduceIte]
        have hsub :
            (Finset.univ.filter fun i : Fin n =>
              k + 1 ≤ i.val ∧ i.val < k + 1 + m ∧ i.val % 2 ^ r ≠ t.val) ⊆
            (Finset.univ.filter fun i : Fin n =>
              k ≤ i.val ∧ i.val < k + (m + 1) ∧ i.val % 2 ^ r ≠ t.val) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨by omega, by omega, hi.2.2⟩
        exact (ih (k + 1) (by omega)).trans (Finset.card_le_card hsub)
      · simp only [hmod, ↓reduceIte, List.length_cons]
        let kFin : Fin n := ⟨k, by omega⟩
        let S0 := Finset.univ.filter fun i : Fin n =>
          k + 1 ≤ i.val ∧ i.val < k + 1 + m ∧ i.val % 2 ^ r ≠ t.val
        let S1 := Finset.univ.filter fun i : Fin n =>
          k ≤ i.val ∧ i.val < k + (m + 1) ∧ i.val % 2 ^ r ≠ t.val
        have hnot : kFin ∉ S0 := by
          intro h
          have hmem := (Finset.mem_filter.mp h).2.1
          change k + 1 ≤ k at hmem
          omega
        have hsub : insert kFin S0 ⊆ S1 := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change k ≤ k ∧ k < k + (m + 1) ∧ k % 2 ^ r ≠ t.val
            exact ⟨le_rfl, by omega, hmod⟩
          · simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact ⟨by omega, by omega, hi.2.2⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hcard
        exact Nat.le_trans (Nat.add_le_add_right (ih (k + 1) (by omega)) 1) hcard

private theorem nonHit_card_le (n r : Nat) (t : Fin (2 ^ r)) :
    (Finset.univ.filter fun i : Fin n => i.val % 2 ^ r ≠ t.val).card ≤ n - n / 2 ^ r := by
  let I_t : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val % 2 ^ r = t.val
  let J_t : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val % 2 ^ r ≠ t.val
  have hIt_ge : n / 2 ^ r ≤ I_t.card := by
    let f : Fin (n / 2 ^ r) → Fin n := fun k =>
      ⟨k.val * 2 ^ r + t.val, by
        have hk1 : k.val + 1 ≤ n / 2 ^ r := k.isLt
        have h1 : (k.val + 1) * 2 ^ r ≤ (n / 2 ^ r) * 2 ^ r := Nat.mul_le_mul_right _ hk1
        have h2 : (n / 2 ^ r) * 2 ^ r ≤ n := Nat.div_mul_le_self n (2 ^ r)
        have ht : t.val < 2 ^ r := t.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega⟩
    have hfinj : Function.Injective f := fun k₁ k₂ h => by
      have hv := congrArg Fin.val h
      dsimp only [f] at hv
      have hmul : k₁.val * 2 ^ r = k₂.val * 2 ^ r := Nat.add_right_cancel hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity) hmul)
    have hsub : Finset.univ.image f ⊆ I_t := by
      intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      simp only [I_t, Finset.mem_filter, Finset.mem_univ, true_and, f]
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt t.isLt]
    calc n / 2 ^ r = (Finset.univ : Finset (Fin (n / 2 ^ r))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injOn fun _ _ _ _ h => hfinj h).symm
      _ ≤ I_t.card := Finset.card_le_card hsub
  have hIJ_sum : I_t.card + J_t.card = n := by
    have hdisj : Disjoint I_t J_t := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [I_t, J_t, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hun_ij : I_t ∪ J_t = Finset.univ := by
      ext i
      simp only [I_t, J_t, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Classical.em]
    rw [← Finset.card_union_of_disjoint hdisj, hun_ij, Finset.card_univ, Fintype.card_fin]
  change J_t.card ≤ n - n / 2 ^ r
  omega

private theorem klssRef_extractNonHit (n r : Nat) (t : Fin (2 ^ r)) (x : Assignment n)
    (hx : ∀ i : Fin n, i.val % 2 ^ r = t.val → x i = false) (pad : Word) :
    ∀ (m k j : Nat) (hkm : k + m ≤ n) (hj : j < m),
      (klssRef k m r t (extractNonHit n r t x k m ++ pad)).getD j false =
        x ⟨k + j, by omega⟩ := by
  intro m
  induction m with
  | zero => intro _ _ _ hj; omega
  | succ m ih =>
      intro k j hkm hj
      cases j with
      | zero =>
          dsimp only [klssRef, extractNonHit]
          by_cases hmod : k % 2 ^ r = t.val
          · simp only [hmod, ↓reduceIte, List.getD_cons_zero]
            exact (hx ⟨k, by omega⟩ hmod).symm
          · simp only [hmod, ↓reduceIte, List.getD_cons_zero, List.cons_append, List.headD_cons,
              show k < n by omega, ↓reduceDIte]
            rfl
      | succ j =>
          dsimp only [klssRef, extractNonHit]
          by_cases hmod : k % 2 ^ r = t.val
          · simp only [hmod, ↓reduceIte, List.getD_cons_succ]
            simpa only [Nat.add_assoc, show 1 + j = j + 1 by omega] using
              ih (k + 1) j (by omega) (by omega)
          · simp only [hmod, ↓reduceIte, List.getD_cons_succ, List.cons_append, List.tail_cons]
            simpa only [Nat.add_assoc, show 1 + j = j + 1 by omega] using
              ih (k + 1) j (by omega) (by omega)

/-- **End-to-End Regular Oblivious ROLBP Hitting-Set Theorem (`CL23 Theorem 16`):**
`klssHsgW` is computable by a physical polynomial-time `BinaryMachine` (`BMPolyTimeFn klssHsgW`),
every output `wordToAssignment n (klssHsgW (klssInputWord n (W - 1) t seed))` belongs to
`klssKakeyaSet n (W - 1)`, and for every nonempty regular oblivious ROLBP `M : ObliviousROLBP W n`,
there exist a block index `t : Fin (2 ^ (W - 1))` and a `seed` of length `n - n / 2 ^ (W - 1)`
such that `klssHsgW` produces an accepting input for `M`. -/
theorem cl23_thm16_reg_oblivious_rolbp_hsg {W n : Nat} (M : ObliviousROLBP W n)
    (hreg : IsRegularObliviousROLBP M) (hacc : ∃ x₀ : Assignment n, M.eval x₀ = true) :
    BMPolyTimeFn klssHsgW ∧
    ∃ (t : Fin (2 ^ (W - 1))) (seed : Word),
      seed.length = n - n / 2 ^ (W - 1) ∧
      M.eval (wordToAssignment n (klssHsgW (klssInputWord n (W - 1) t seed))) = true := by
  refine ⟨cl23_thm16_hsg_bm_polyTimeFn, ?_⟩
  obtain ⟨x, hx_mem, hx_acc⟩ := cl23_cor47_explicit_hitting_set M hreg hacc
  obtain ⟨t, ht⟩ := (mem_klssKakeyaSet x).mp hx_mem
  let raw := extractNonHit n (W - 1) t x 0 n
  have hraw_le : raw.length ≤ n - n / 2 ^ (W - 1) := by
    have h1 := extractNonHit_length_le n (W - 1) t x n 0 (by omega)
    have h2 : (Finset.univ.filter fun i : Fin n =>
          0 ≤ i.val ∧ i.val < 0 + n ∧ i.val % 2 ^ (W - 1) ≠ t.val) =
        Finset.univ.filter fun i : Fin n => i.val % 2 ^ (W - 1) ≠ t.val := by
      ext i; simp [i.isLt]
    rw [h2] at h1
    exact h1.trans (nonHit_card_le n (W - 1) t)
  let pad := List.replicate (n - n / 2 ^ (W - 1) - raw.length) false
  let seed := raw ++ pad
  have hseed_len : seed.length = n - n / 2 ^ (W - 1) := by
    dsimp only [seed, pad]
    rw [List.length_append, List.length_replicate]
    omega
  refine ⟨t, seed, hseed_len, ?_⟩
  have hvec : wordToAssignment n (klssHsgW (klssInputWord n (W - 1) t seed)) = x := by
    funext i
    dsimp only [wordToAssignment]
    rw [klssHsgW_eq_klssRef]
    have hidx : (⟨0 + i.val, by omega⟩ : Fin n) = i := Fin.ext (Nat.zero_add i.val)
    simpa only [hidx] using klssRef_extractNonHit n (W - 1) t x ht pad n 0 i.val (by omega) i.isLt
  rw [hvec]
  exact hx_acc

end ExplicitKLSSHittingSet

/-! ## Section 3: Rank-`r` Kakeya Lower Bound (`Theorem 20`, `[F-CL23-4]`) & Width-3 CNF Separation -/

section KakeyaLowerBoundAndSeparation

private def projAssignment {m : Nat} (i₀ : Fin (m + 1)) (x : Assignment (m + 1)) :
    Assignment m :=
  fun j => x (i₀.succAbove j)

private def liftZMod {m : Nat} (i₀ : Fin (m + 1)) (v : Fin m → ZMod 2) :
    Fin (m + 1) → ZMod 2 :=
  Fin.insertNth i₀ (0 : ZMod 2) v

private theorem liftZMod_self {m : Nat} (i₀ : Fin (m + 1)) (v : Fin m → ZMod 2) :
    liftZMod i₀ v i₀ = 0 := by
  simp [liftZMod]

private theorem liftZMod_succAbove {m : Nat} (i₀ : Fin (m + 1)) (v : Fin m → ZMod 2) (j : Fin m) :
    liftZMod i₀ v (i₀.succAbove j) = v j := by
  simp [liftZMod]

private theorem liftZMod_add {m : Nat} (i₀ : Fin (m + 1)) (u v : Fin m → ZMod 2) :
    liftZMod i₀ (u + v) = liftZMod i₀ u + liftZMod i₀ v := by
  ext k
  refine Fin.succAboveCases i₀ ?_ ?_ k
  · simp [liftZMod_self]
  · intro j; simp [liftZMod_succAbove]

private theorem liftZMod_smul {m : Nat} (i₀ : Fin (m + 1)) (c : ZMod 2) (v : Fin m → ZMod 2) :
    liftZMod i₀ (c • v) = c • liftZMod i₀ v := by
  ext k
  refine Fin.succAboveCases i₀ ?_ ?_ k
  · simp [liftZMod_self]
  · intro j; simp [liftZMod_succAbove]

private def liftZModLinear {m : Nat} (i₀ : Fin (m + 1)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) where
  toFun := liftZMod i₀
  map_add' := liftZMod_add i₀
  map_smul' := liftZMod_smul i₀

private theorem liftZModLinear_injective {m : Nat} (i₀ : Fin (m + 1)) :
    Function.Injective (liftZModLinear i₀) := by
  intro u v h
  ext j
  have hj := congrFun h (i₀.succAbove j)
  simpa [liftZModLinear, liftZMod_succAbove] using hj

private theorem two_pow_exp_ineq (t : Nat) : t * 2 ^ t ≤ (2 ^ t - 1) * (t + 2) := by
  induction t with
  | zero => simp
  | succ t iht =>
      have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by omega)
      set q := 2 ^ t - 1
      have hq : 2 ^ t = q + 1 := (Nat.sub_add_cancel h2t).symm
      have h2t1 : 2 ^ (t + 1) = 2 * q + 2 := by rw [pow_succ, hq]; ring
      have h2t1_sub : 2 ^ (t + 1) - 1 = 2 * q + 1 := by rw [h2t1]; omega
      rw [h2t1_sub, h2t1]
      rw [hq] at iht
      nlinarith

private theorem kakeya_lb_ind (r : Nat) :
    ∀ (n : Nat), r ≤ n → ∀ (K : Finset (Assignment n)),
      IsRankRKakeyaSet r K →
      2 ^ ((2 ^ r - 1) * (n + 2) - r * 2 ^ r) ≤ K.card ^ (2 ^ r) := by
  classical
  induction r with
  | zero =>
      intro n _ K hK
      have hsub : (1 : Nat) ≤ K.card := by
        obtain ⟨b, hb⟩ := hK ⊥ (by simp [subspaceDim])
        have hmem := hb (vecZero n) (by rw [vecZMod_zero]; exact Submodule.zero_mem ⊥)
        exact Finset.card_pos.mpr ⟨vecXor b (vecZero n), hmem⟩
      simpa using hsub
  | succ r ih =>
      intro n hrn K hK
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hrm : r ≤ m := by omega
      let nz : Finset (Assignment (m + 1)) := Finset.univ.erase (vecZero (m + 1))
      have hnz_ne : nz.Nonempty := by
        refine ⟨fun _ => true, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        intro h
        have h0 := congrFun h ⟨0, Nat.zero_lt_succ m⟩
        simp [vecZero] at h0
      let Ka (a : Assignment (m + 1)) : Finset (Assignment (m + 1)) :=
        K.filter fun x => vecXor x a ∈ K
      have hslice : ∀ a ∈ nz, ∃ i₀ : Fin (m + 1), a i₀ = true := by
        intro a ha
        have hne := (Finset.mem_erase.mp ha).1
        by_contra hnone
        push Not at hnone
        apply hne
        funext i
        cases h : a i
        · rfl
        · exact False.elim (hnone i h)
      have hKa_lb : ∀ a ∈ nz, ∃ Kpa : Finset (Assignment m),
          (Ka a).card = 2 * Kpa.card ∧ IsRankRKakeyaSet r Kpa := by
        intro a ha
        obtain ⟨i₀, hi₀⟩ := hslice a ha
        let Kpa : Finset (Assignment m) :=
          ((Ka a).filter fun x => x i₀ = false).image (projAssignment i₀)
        refine ⟨Kpa, ?_, ?_⟩
        · have hdisj : Disjoint ((Ka a).filter fun x => x i₀ = false)
              ((Ka a).filter fun x => x i₀ = true) := by
            rw [Finset.disjoint_left]; intro x h0 h1
            simp only [Finset.mem_filter] at h0 h1
            rw [h0.2] at h1; cases h1.2
          have hun : (Ka a).filter (fun x => x i₀ = false) ∪
              (Ka a).filter (fun x => x i₀ = true) = Ka a := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; cases hx : x i₀ <;> [exact Or.inl ⟨h, rfl⟩; exact Or.inr ⟨h, rfl⟩]
          have hbij_xor : ((Ka a).filter fun x => x i₀ = true).card =
              ((Ka a).filter fun x => x i₀ = false).card := by
            refine Finset.card_bij (fun x _ => vecXor x a) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Ka] at hx ⊢
              refine ⟨⟨hx.1.2, by rw [vecXor_assoc, vecXor_self, vecXor_zero_right]; exact hx.1.1⟩,
                ?_⟩
              simp [vecXor, hx.2, hi₀]
            · intro x₁ _ x₂ _ heq
              have h := congrArg (fun z => vecXor z a) heq
              simpa [vecXor_assoc, vecXor_self, vecXor_zero_right] using h
            · intro y hy
              simp only [Finset.mem_filter, Ka] at hy
              refine ⟨vecXor y a, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hy.1.2, by
                  rw [vecXor_assoc, vecXor_self, vecXor_zero_right]; exact hy.1.1⟩,
                by simp [vecXor, hy.2, hi₀]⟩,
                by rw [vecXor_assoc, vecXor_self, vecXor_zero_right]⟩
          have hinj_proj : Set.InjOn (projAssignment i₀)
              ↑((Ka a).filter fun x => x i₀ = false) := by
            intro x₁ hx₁ x₂ hx₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
            funext k
            refine Fin.succAboveCases i₀ ?_ ?_ k
            · rw [hx₁.2, hx₂.2]
            · intro j; exact congrFun heq j
          have hcard_kpa : Kpa.card = ((Ka a).filter fun x => x i₀ = false).card :=
            Finset.card_image_of_injOn hinj_proj
          rw [← hun, Finset.card_union_of_disjoint hdisj, hbij_xor, ← two_mul, hcard_kpa]
        · intro V' hV'
          let V_lift : LinearSubspace (m + 1) := V'.map (liftZModLinear i₀)
          let eLift : V' ≃ₗ[ZMod 2] V_lift :=
            { toFun := fun x => ⟨liftZModLinear i₀ x.1, ⟨x.1, x.2, rfl⟩⟩
              map_add' := fun x y => Subtype.ext ((liftZModLinear i₀).map_add x.1 y.1)
              map_smul' := fun c x => Subtype.ext ((liftZModLinear i₀).map_smul c x.1)
              invFun := fun y => ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
              left_inv := fun x => Subtype.ext (liftZModLinear_injective i₀
                (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : liftZModLinear i₀ x.1 ∈ V_lift)).2)
              right_inv := fun y => Subtype.ext (Classical.choose_spec y.2).2 }
          have hdim_lift : subspaceDim V_lift = subspaceDim V' := eLift.finrank_eq.symm
          have ha_not : vecZMod a ∉ V_lift := by
            rintro ⟨v', _, hv'⟩
            have h0 := congrFun hv' i₀
            rw [liftZModLinear] at h0
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h0
            rw [liftZMod_self] at h0
            have ha1 : vecZMod a i₀ = 1 := by simp [vecZMod, hi₀]
            rw [ha1] at h0
            cases h0
          let V : LinearSubspace (m + 1) := V_lift ⊔ Submodule.span (ZMod 2) {vecZMod a}
          have hinf : V_lift ⊓ Submodule.span (ZMod 2) {vecZMod a} = ⊥ := by
            rw [eq_bot_iff]
            rintro z ⟨hz1, hz2⟩
            rcases Submodule.mem_span_singleton.mp hz2 with ⟨c, rfl⟩
            have hc01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
            rcases hc01 c with rfl | rfl
            · simp
            · exfalso; apply ha_not; simpa using hz1
          have ha_ne0 : vecZMod a ≠ 0 := fun h => by
            have h0 := congrFun h i₀
            simp [vecZMod, hi₀] at h0
          have hdimV : subspaceDim V = subspaceDim V' + 1 := by
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq V_lift
              (Submodule.span (ZMod 2) {vecZMod a})
            rw [hinf, finrank_bot, add_zero, finrank_span_singleton ha_ne0] at hsup
            dsimp only [subspaceDim] at hdim_lift
            dsimp only [subspaceDim, V]
            rw [hsup, hdim_lift]
          obtain ⟨b_raw, hb_raw⟩ := hK V (by rw [hdimV]; omega)
          let b₀ := if b_raw i₀ then vecXor b_raw a else b_raw
          have hb₀_i0 : b₀ i₀ = false := by
            dsimp only [b₀]
            split_ifs with hb
            · simp [vecXor, hb, hi₀]
            · cases h : b_raw i₀ <;> simp_all
          refine ⟨projAssignment i₀ b₀, fun v' hv' => ?_⟩
          let w : Assignment (m + 1) := zmodToVec (liftZModLinear i₀ (vecZMod v'))
          have hw_i0 : w i₀ = false := by
            dsimp only [w, liftZModLinear]
            simp [zmodToVec, liftZMod_self]
          have hw_V : vecZMod w ∈ V := by
            apply Submodule.mem_sup_left
            rw [vecZMod_zmodToVec]
            exact ⟨vecZMod v', hv', rfl⟩
          have ha_V : vecZMod a ∈ V := Submodule.mem_sup_right (Submodule.subset_span rfl)
          have hwa_V : vecZMod (vecXor w a) ∈ V := by
            rw [vecZMod_xor]; exact V.add_mem hw_V ha_V
          have hmem1 : vecXor b₀ w ∈ K := by
            dsimp only [b₀]
            split_ifs with hb
            · rw [vecXor_assoc]; exact hb_raw (vecXor a w) (by rw [vecZMod_xor]; exact V.add_mem ha_V hw_V)
            · exact hb_raw w hw_V
          have hmem2 : vecXor (vecXor b₀ w) a ∈ K := by
            dsimp only [b₀]
            split_ifs with hb
            · rw [vecXor_assoc, vecXor_assoc, vecXor_comm w a, vecXor_cancel_left]
              exact hb_raw w hw_V
            · rw [vecXor_assoc]; exact hb_raw (vecXor w a) hwa_V
          have hka : vecXor b₀ w ∈ (Ka a).filter fun x => x i₀ = false := by
            simp only [Finset.mem_filter, Ka]
            exact ⟨⟨hmem1, hmem2⟩, by simp [vecXor, hb₀_i0, hw_i0]⟩
          refine Finset.mem_image.mpr ⟨vecXor b₀ w, hka, ?_⟩
          funext j
          have hwj : w (i₀.succAbove j) = v' j := by
            dsimp only [w, liftZModLinear]
            change zmodToVec (liftZMod i₀ (vecZMod v')) (i₀.succAbove j) = v' j
            have hcmp : zmodToVec (liftZMod i₀ (vecZMod v')) (i₀.succAbove j) =
                zmodToVec (vecZMod v') j := by
              simp only [zmodToVec, liftZMod_succAbove]
            rw [hcmp, zmodToVec_vecZMod]
          dsimp only [projAssignment, vecXor]
          rw [hwj]
      have hcount : K.card * K.card = K.card + ∑ a ∈ nz, (Ka a).card := by
        have hfib : (K ×ˢ K).card =
            ∑ a : Assignment (m + 1), ((K ×ˢ K).filter fun p => vecXor p.1 p.2 = a).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext ⟨x, y⟩; simp
          · intro a₁ _ a₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
            simp only [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        have hfib_eq : ∀ a : Assignment (m + 1),
            ((K ×ˢ K).filter fun p => vecXor p.1 p.2 = a).card = (Ka a).card := by
          intro a
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro ⟨x, y⟩ hp
            simp only [Finset.mem_filter, Finset.mem_product, Ka] at hp ⊢
            exact ⟨hp.1.1, by rw [← hp.2, vecXor_cancel_left]; exact hp.1.2⟩
          · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
            simp only [Finset.mem_filter] at hp₁ hp₂
            have hx : x₁ = x₂ := heq
            subst hx
            have hy : y₁ = y₂ := by
              have h := congrArg (fun z => vecXor x₁ z) (hp₁.2.trans hp₂.2.symm)
              simpa [vecXor_cancel_left] using h
            exact Prod.ext rfl hy
          · intro x hx
            simp only [Finset.mem_filter, Ka] at hx
            exact ⟨(x, vecXor x a), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hx.1, hx.2⟩, vecXor_cancel_left x a⟩, rfl⟩
        have h0 : (Ka (vecZero (m + 1))).card = K.card := by
          congr 1; ext x; simp [Ka, vecXor_zero_right]
        rw [← Finset.card_product, hfib]
        simp_rw [hfib_eq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (vecZero (m + 1))), h0]
      let getKpa (a : Assignment (m + 1)) (ha : a ∈ nz) :
          { Kpa : Finset (Assignment m) // (Ka a).card = 2 * Kpa.card ∧ IsRankRKakeyaSet r Kpa } :=
        ⟨Classical.choose (hKa_lb a ha), Classical.choose_spec (hKa_lb a ha)⟩
      let Smin : Finset Nat := nz.attach.image fun p => (getKpa p.1 p.2).1.card
      have hSmin_ne : Smin.Nonempty := by
        obtain ⟨a0, ha0⟩ := hnz_ne
        exact ⟨(getKpa a0 ha0).1.card, Finset.mem_image.mpr ⟨⟨a0, ha0⟩, Finset.mem_attach _ _, rfl⟩⟩
      let kmin := Smin.min' hSmin_ne
      obtain ⟨p0, _, hp0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem Smin hSmin_ne)
      have hkmin_le : ∀ a (ha : a ∈ nz), kmin ≤ (getKpa a ha).1.card := fun a ha =>
        Finset.min'_le Smin _ (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
      have hK_ge : 2 * kmin ≤ K.card := by
        dsimp only [kmin]
        rw [← hp0_eq, ← (getKpa p0.1 p0.2).2.1]
        exact Finset.card_le_card (Finset.filter_subset _ K)
      have hsum_ge : (2 ^ (m + 1) - 1) * (2 * kmin) ≤ ∑ a ∈ nz, (Ka a).card := by
        have hnz_card : nz.card = 2 ^ (m + 1) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_assignment]
        have hsum_const : (∑ _a ∈ nz, (2 * kmin)) = (2 ^ (m + 1) - 1) * (2 * kmin) := by
          rw [Finset.sum_const, smul_eq_mul, hnz_card]
        rw [← hsum_const]
        refine Finset.sum_le_sum fun a ha => ?_
        have hk := hkmin_le a ha
        have hc := (getKpa a ha).2.1
        omega
      have hsq_ge : 2 ^ (m + 2) * kmin ≤ K.card ^ 2 := by
        have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
        calc 2 ^ (m + 2) * kmin
            = (2 * 2 ^ (m + 1)) * kmin := by rw [pow_succ]; ring
          _ = 2 * kmin + (2 ^ (m + 1) - 1) * (2 * kmin) := by
              rw [Nat.sub_mul, Nat.one_mul, Nat.add_sub_cancel' (by
                have := Nat.mul_le_mul_right (2 * kmin) h1; omega)]
              ring
          _ ≤ K.card + ∑ a ∈ nz, (Ka a).card := Nat.add_le_add hK_ge hsum_ge
          _ = K.card * K.card := hcount.symm
          _ = K.card ^ 2 := by ring
      have ih0 := ih m hrm (getKpa p0.1 p0.2).1 (getKpa p0.1 p0.2).2.2
      rw [hp0_eq] at ih0
      have hexp_ge : (2 ^ (r + 1) - 1) * (m + 1 + 2) - (r + 1) * 2 ^ (r + 1) ≤
          (m + 2) * 2 ^ r + ((2 ^ r - 1) * (m + 2) - r * 2 ^ r) := by
        have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
        set q := 2 ^ r - 1 with hq_eq
        have h2r_eq : 2 ^ r = q + 1 := (Nat.sub_add_cancel h2r_pos).symm
        have h2r1_eq : 2 ^ (r + 1) = 2 * q + 2 := by rw [pow_succ, h2r_eq]; ring
        have h2r1_sub : 2 ^ (r + 1) - 1 = 2 * q + 1 := by rw [h2r1_eq]; omega
        have hmul1 : r * (q + 1) ≤ q * (m + 2) := by
          have h := two_pow_exp_ineq r
          have hmon : (2 ^ r - 1) * (r + 2) ≤ (2 ^ r - 1) * (m + 2) :=
            Nat.mul_le_mul_left _ (by omega)
          have hle := h.trans hmon
          rwa [← hq_eq, h2r_eq] at hle
        have hineq : (2 * q + 1) * (m + 3) + r * (q + 1) ≤
            (r + 1) * (2 * q + 2) + (m + 2) * (q + 1) + q * (m + 2) := by
          nlinarith
        rw [h2r1_sub, h2r1_eq, h2r_eq]
        change (2 * q + 1) * (m + 3) - (r + 1) * (2 * q + 2) ≤
          (m + 2) * (q + 1) + (q * (m + 2) - r * (q + 1))
        refine Nat.sub_le_iff_le_add'.mpr ?_
        have hsub_add : q * (m + 2) - r * (q + 1) + r * (q + 1) = q * (m + 2) :=
          Nat.sub_add_cancel hmul1
        linarith [hineq, hsub_add]
      calc 2 ^ ((2 ^ (r + 1) - 1) * (m + 1 + 2) - (r + 1) * 2 ^ (r + 1))
          ≤ 2 ^ ((m + 2) * 2 ^ r + ((2 ^ r - 1) * (m + 2) - r * 2 ^ r)) :=
            Nat.pow_le_pow_right (by omega) hexp_ge
        _ = (2 ^ (m + 2)) ^ (2 ^ r) * 2 ^ ((2 ^ r - 1) * (m + 2) - r * 2 ^ r) := by
            rw [pow_add, pow_mul]
        _ ≤ (2 ^ (m + 2)) ^ (2 ^ r) * kmin ^ (2 ^ r) := Nat.mul_le_mul_left _ ih0
        _ = (2 ^ (m + 2) * kmin) ^ (2 ^ r) := (Nat.mul_pow _ _ _).symm
        _ ≤ (K.card ^ 2) ^ (2 ^ r) := Nat.pow_le_pow_left hsq_ge _
        _ = K.card ^ (2 ^ (r + 1)) := by rw [← pow_mul, mul_comm 2 (2 ^ r), ← pow_succ]

/-- **Rank-`r` Kakeya Size Lower Bound (`CL23 Theorem 20`, `[F-CL23-4]` repaired):**
For every `r ≤ n` and every `IsRankRKakeyaSet r K`,
1. Integer power form: `2 ^ ((2 ^ r - 1) * (n + 2) - r * 2 ^ r) ≤ K.card ^ (2 ^ r)`.
2. Real root form (`CL23 Theorem 20`):
   `(2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℝ))) * (n + 2 : ℝ) - r) ≤ (K.card : ℝ)`. -/
theorem cl23_thm20_kakeya_size_lower_bound {n r : Nat} (hrn : r ≤ n)
    {K : Finset (Assignment n)} (hK : IsRankRKakeyaSet r K) :
    2 ^ ((2 ^ r - 1) * (n + 2) - r * 2 ^ r) ≤ K.card ^ (2 ^ r) ∧
    (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℝ))) * (n + 2 : ℝ) - r) ≤ (K.card : ℝ) := by
  have hnat := kakeya_lb_ind r n hrn K hK
  refine ⟨hnat, ?_⟩
  have hreal : (2 : ℝ) ^ ((2 ^ r - 1) * (n + 2) - r * 2 ^ r : Nat) ≤ (K.card : ℝ) ^ (2 ^ r) := by
    exact_mod_cast hnat
  have hexp_eq : ((2 : ℝ) ^ r) * ((1 - (2 : ℝ) ^ (-(r : ℝ))) * (n + 2 : ℝ) - r) =
      (((2 ^ r - 1) * (n + 2) - r * 2 ^ r : Nat) : ℝ) := by
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have h2r_rpow : (2 : ℝ) ^ (-(r : ℝ)) = ((2 : ℝ) ^ r)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hge1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
    have hsub_ge : r * 2 ^ r ≤ (2 ^ r - 1) * (n + 2) :=
      (two_pow_exp_ineq r).trans (Nat.mul_le_mul_left _ (by omega))
    rw [Nat.cast_sub hsub_ge, Nat.cast_mul, Nat.cast_sub hge1]
    push_cast
    rw [h2r_rpow]
    have hne : (2 : ℝ) ^ r ≠ 0 := ne_of_gt h2r_pos
    field_simp [hne]
  have hpow_rpow :
      ((2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℝ))) * (n + 2 : ℝ) - r)) ^ (2 ^ r) ≤
        (K.card : ℝ) ^ (2 ^ r) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), mul_comm]
    push_cast at hexp_eq ⊢
    rw [hexp_eq, Real.rpow_natCast]
    exact hreal
  exact (le_of_pow_le_pow_left₀ (by positivity) (by positivity) hpow_rpow)

/-- Explicit width-3 read-once CNF on `n` bits partitioned into `2 ^ r` residue blocks
`I_t = {i < n | i % 2^r = t}` (`klssSepCNFFn n r x = ∀ t < 2^r, ∃ i, i % 2^r = t ∧ x i = true`),
realized as a width-3 non-regular `ObliviousROLBP 3 n` when variables are ordered by block. -/
def klssSepCNFFn (n r : Nat) (x : Assignment n) : Bool :=
  decide (∀ t : Fin (2 ^ r), ∃ i : Fin n, i.val % 2 ^ r = t.val ∧ x i = true)

private def cnfOrderedBP {L : Nat} (isLastOfClause : Fin L → Bool) : ROBP 3 L where
  start := 0
  step i s b :=
    let sat := (s == 1) || b
    if s == 2 then 2
    else if isLastOfClause i then (if sat then 0 else 2)
    else (if sat then 1 else 0)
  acc s := decide (s ≠ 2)

/-- **Concrete `K_{4,1}` Width-3 Non-Regular CNF Separation Witness:**
On `n = 4, r = 1`, `klssSepCNFFn 4 1` (`(x₀ ∨ x₂) ∧ (x₁ ∨ x₃)`) is computed by a width-3
`ObliviousROLBP 3 4` that is **non-regular** (`¬ IsRegularObliviousROLBP`), achieves exact
uniform acceptance probability `9 / 16` (`(Finset.univ.filter ...).card = 9`), and vanishes
identically (`0` hits) on `klssKakeyaSet 4 1`. -/
theorem cl23_width3_nonreg_cnf_sep :
    ∃ M : ObliviousROLBP 3 4,
      ¬ IsRegularObliviousROLBP M ∧
      (∀ x : Assignment 4, M.eval x = klssSepCNFFn 4 1 x) ∧
      ((Finset.univ.filter fun x : Assignment 4 => M.eval x = true).card : ℚ) / 16 = 9 / 16 ∧
      (∀ x ∈ klssKakeyaSet 4 1, M.eval x = false) := by
  let perm : Fin 4 ≃ Fin 4 :=
    { toFun := fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
      invFun := fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let Lmap : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun v i => v (perm i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v i => v (perm.symm i)
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp }
  let isLast : Fin 4 → Bool := fun i => i.val == 1 || i.val == 3
  let M : ObliviousROLBP 3 4 := ⟨Lmap, cnfOrderedBP isLast⟩
  have hall : ∀ b0 b1 b2 b3 : Bool,
      M.eval ![b0, b1, b2, b3] = klssSepCNFFn 4 1 ![b0, b1, b2, b3] := by decide
  have hMeval : ∀ x : Assignment 4, M.eval x = klssSepCNFFn 4 1 x := fun x => by
    have hx : x = ![x 0, x 1, x 2, x 3] := by
      ext i
      fin_cases i <;> rfl
    rw [hx]
    exact hall (x 0) (x 1) (x 2) (x 3)
  refine ⟨M, ?_, hMeval, ?_, ?_⟩
  · intro hreg
    have h0 := hreg ⟨0, by decide⟩ ⟨1, by decide⟩
    revert h0; decide
  · have hcard : (Finset.univ.filter fun x : Assignment 4 => M.eval x = true).card = 9 := by
      have heq : (Finset.univ.filter fun x : Assignment 4 => M.eval x = true) =
          Finset.univ.filter fun x : Assignment 4 => klssSepCNFFn 4 1 x = true := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMeval x]
      rw [heq]
      decide
    rw [hcard]; norm_num
  · intro x hx
    rw [mem_klssKakeyaSet] at hx
    rcases hx with ⟨t, ht⟩
    have hfalse : klssSepCNFFn 4 1 x = false := by
      simp only [klssSepCNFFn, decide_eq_false_iff_not, not_forall, not_exists, not_and]
      refine ⟨t, fun i hi => ?_⟩
      rw [ht i hi]
      decide
    rw [hMeval x, hfalse]

/-- **General Read-Once CNF Hitting-Set Avoidance on `klssKakeyaSet n r`:**
For any `n, r` with `2 ^ r ≤ n`, `klssSepCNFFn n r` vanishes identically on `klssKakeyaSet n r`
yet accepts the all-true assignment `fun _ => true`. -/
theorem cl23_klss_avoids_cnf {n r : Nat} (hnr : 2 ^ r ≤ n) :
    (∀ x ∈ klssKakeyaSet n r, klssSepCNFFn n r x = false) ∧
    klssSepCNFFn n r (fun _ => true) = true := by
  constructor
  · intro x hx
    rw [mem_klssKakeyaSet] at hx
    rcases hx with ⟨t, ht⟩
    simp only [klssSepCNFFn, decide_eq_false_iff_not, not_forall, not_exists, not_and]
    refine ⟨t, fun i hi => ?_⟩
    rw [ht i hi]
    decide
  · simp only [klssSepCNFFn, decide_eq_true_eq]
    intro t
    exact ⟨⟨t.val, lt_of_lt_of_le t.isLt hnr⟩, Nat.mod_eq_of_lt t.isLt, trivial⟩

end KakeyaLowerBoundAndSeparation

end PNP.CL23KakeyaRegROLBPHSGCore
