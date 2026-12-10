/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DeterministicQueryLiftingCore
import PNP.BBCMWQuantumVsDetQueryTheorem

/-!
# Decision-Tree & Conjunction-DAG Lifting Dichotomies (AFS '24, Sections 3, 4.1–4.2, 4.4)

This module formalizes the decision-tree depth-to-size and conjunction-DAG width/leaf-size lifting
dichotomies from Yaroslav Alekseev, Yuval Filmus, and Alexander Smal (*Lifting Dichotomies*,
*CCC 2024*, `https://doi.org/10.4230/LIPIcs.CCC.2024.9`; *ECCC TR24-037* Rev. 2;
*computational complexity* 2025, `https://doi.org/10.1007/s00037-025-00276-5`), strictly within
the zero-black-box scope (Sections 3, 4.1–4.2, and 4.4; excluding Section 4.3):

1. **Block Composition & Exact Finite Counting (`Section 1`–`Section 2`):**
   - Defines block-index equivalence `blockEquiv n m : Fin n × Fin m ≃ Fin (n * m)`, block
     extraction `extractBlock`, gadget vector map `applyGadgetVec`, block composition
     `blockCompose f g` and `blockComposeRel R g`, partial assignments `PartialAssign`, and
     exact decision-tree leaf complexity `HasDTSize` / `dtSize`.
   - Reuses `DeterministicQueryLiftingCore.dtLeaves_le_two_pow_dtDepth` and
     `BBCMWQuantumVsDetQueryTheorem.hasDTDepth_cert_mul_bs` to prove `bs(f) ≤ C(f)`,
     `DT(f) ≤ C(f)²`, and `DTSize(f) ≤ 2 ^ DT(f)`.
   - Proves the exact integer probabilistic-method lemma `exists_avoiding_block_choice` via
     `2 * (M - 1) ^ M < M ^ M` (`M ≥ 2`), eliminating floating-point or measure-theoretic overhead.
2. **Decision-Tree Depth-to-Size Dichotomy (`Section 3`):**
   - **Section 3.1 (`Def 3.1`, `Thm 3.2`):** Defines `IsResistant` (non-constant and every
     single-coordinate restriction non-constant), proves `xor2Gadget_isResistant`,
     `not_or2Gadget_isResistant`, and `not_and2Gadget_isResistant`, and gives **both** proofs of
     Theorem 3.2 for arbitrary search relations: constructive simulation
     (`afs24_thm3_2_simulation_rel`) and random projections (`afs24_thm3_2_random_proj_rel`).
   - **Section 3.2 (`Def 3.3`, `Thm 3.4`, `Cor 3.5`):** Defines `IsWeaklyResistant`, verifies
     `x ∨ (y ∧ z)` is weakly resistant but not resistant while `OR₂` is not weakly resistant, and
     proves `log DTSize(f ⋄ g) = Ω_g(C(f))` (`afs24_thm3_4_weaklyResistant_cert_lb_rel`) and
     `DT(f) ≤ O_g((log DTSize(f ⋄ g))²)` (`afs24_cor3_5_weaklyResistant_dtDepth_lb`).
   - **Section 3.3 (`Lemma 3.8`, `Thm 3.9`):** Classifies every Boolean gadget as either a
     literal conjunction/disjunction or weakly resistant (`afs24_lemma3_8_gadget_dichotomy`) and
     proves the complete decision-tree dichotomy (`afs24_thm3_9_dt_dichotomy`), including the
     repaired constant-gadget witness `DTSize(f_n ⋄ g) = 1` (fixing the paper's `DTSize(f_n) = 1`
     slip).
3. **Conjunction-DAG Width-to-Size Dichotomy (`Sections 4.1–4.2, 4.4`):**
   - Defines topologically ordered `ConjunctionDAG n α` with `size`, `leafCount`, `width`, `eval`,
     `SolvesRel`, `ComputesFn`, and the `QueryDT` embedding `queryDT_to_conjunctionDAG`.
   - Proves the Section 4.2 Tribes width-versus-leaf-size separation (`tribesFn k` has a
     conjunction DAG of width `≤ 2 * k` yet every conjunction DAG computing it has at least
     `k ^ k` leaves).
   - Proves **Theorem 4.1** (`afs24_thm4_1_resistant_conjDAG_width`, width `O_g(log S)` for
     resistant gadgets), **Theorem 4.2** (`afs24_thm4_2_weaklyResistant_conjDAG_leaf_cert_lb`,
     `C(R) ≤ O_g(log leafCount)` for weakly resistant gadgets), and **Theorem 4.3**
     (`afs24_thm4_3_conjDAG_dichotomy`, with repaired `leafCount = 1` when `g` is constant).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.AFS24TreeAndConjunctionDichotomyCore

open Finset
open PNP.FiniteSearch (Assignment)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_of_mem flipBlock_of_not_mem
  BlocksDisjoint HasSensitiveBlocks)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtLeaves dtLeaves_pos
  dtLeaves_le_two_pow_dtDepth dtComputeFn dtSolvesRel HasDTDepth HasRelDTDepth)
open PNP.BBCMWBlockSensitivityDegreeCore (bs le_bs hasSensitiveBlocks_bs)
open PNP.BBCMWQuantumVsDetQueryTheorem (detDepth hasDTDepth_detDepth detDepth_le
  IsCertificate HasCertBound hasCertBound_n cert hasCertBound_cert cert_le
  hasDTDepth_cert_mul_bs)

/-! ## Section 1: Block Composition, Partial Assignments, and Basic Measures -/

section BlockComposition

/-- Linear coordinate index `(i, j) ↦ i * m + j` inside `Fin (n * m)`. -/
def blockIdx {n : Nat} (m : Nat) (i : Fin n) (j : Fin m) : Fin (n * m) :=
  ⟨i.val * m + j.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have h1 : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m hi
    have h2 : i.val * m + m = (i.val + 1) * m := by ring
    omega⟩

/-- Recover the block index `i : Fin n` from `v : Fin (n * m)` when `0 < m`. -/
def blockOf {n m : Nat} (_hm : 0 < m) (v : Fin (n * m)) : Fin n :=
  ⟨v.val / m, Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ v.isLt)⟩

/-- Recover the within-block offset `j : Fin m` from `v : Fin (n * m)` when `0 < m`. -/
def offsetOf {n m : Nat} (hm : 0 < m) (v : Fin (n * m)) : Fin m :=
  ⟨v.val % m, Nat.mod_lt v.val hm⟩

/-- Equivalence `Fin n × Fin m ≃ Fin (n * m)` sending `(i, j)` to `i * m + j`. -/
def blockEquiv (n m : Nat) : Fin n × Fin m ≃ Fin (n * m) where
  toFun p := blockIdx m p.1 p.2
  invFun v :=
    if hm : 0 < m then (blockOf hm v, offsetOf hm v)
    else
      have h0 : m = 0 := by omega
      have hlt : v.val < 0 := by simpa [h0] using v.isLt
      False.elim (Nat.not_lt_zero _ hlt)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    simp only [hm, ↓reduceDIte]
    apply Prod.ext
    · apply Fin.ext
      dsimp only [blockOf, blockIdx]
      rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · apply Fin.ext
      dsimp only [offsetOf, blockIdx]
      rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv v := by
    have hm : 0 < m := by
      by_contra h
      have h0 : m = 0 := by omega
      have hlt : v.val < 0 := by simpa [h0] using v.isLt
      exact Nat.not_lt_zero _ hlt
    simp only [hm, ↓reduceDIte]
    apply Fin.ext
    dsimp only [blockIdx, blockOf, offsetOf]
    rw [Nat.mul_comm (v.val / m) m]
    exact Nat.div_add_mod v.val m

/-- `blockIdx` is injective in the pair `(i, j)`. -/
theorem blockIdx_injective {n m : Nat} {i₁ i₂ : Fin n} {j₁ j₂ : Fin m}
    (h : blockIdx m i₁ j₁ = blockIdx m i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have heq : (blockEquiv n m) (i₁, j₁) = (blockEquiv n m) (i₂, j₂) := h
  have hp := (blockEquiv n m).injective heq
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- Extract the `i`-th `m`-bit block of `z : Assignment (n * m)`. -/
def extractBlock {n m : Nat} (z : Assignment (n * m)) (i : Fin n) : Assignment m :=
  fun j => z (blockIdx m i j)

/-- Assemble `n` blocks `blocks : Fin n → Assignment m` into `Assignment (n * m)`. -/
def assembleBlocks {n m : Nat} (blocks : Fin n → Assignment m) : Assignment (n * m) :=
  fun v => let p := (blockEquiv n m).symm v; blocks p.1 p.2

/-- Extracting block `i` after `assembleBlocks` recovers `blocks i`. -/
@[simp] theorem extractBlock_assembleBlocks {n m : Nat} (blocks : Fin n → Assignment m)
    (i : Fin n) : extractBlock (assembleBlocks blocks) i = blocks i := by
  funext j
  dsimp only [extractBlock, assembleBlocks]
  change blocks ((blockEquiv n m).symm ((blockEquiv n m) (i, j))).1
    ((blockEquiv n m).symm ((blockEquiv n m) (i, j))).2 = blocks i j
  rw [(blockEquiv n m).symm_apply_apply]

/-- Assembling the extracted blocks of `z` recovers `z`. -/
@[simp] theorem assembleBlocks_extractBlock {n m : Nat} (z : Assignment (n * m)) :
    assembleBlocks (extractBlock z) = z := by
  funext v
  dsimp only [assembleBlocks, extractBlock]
  change z ((blockEquiv n m) ((blockEquiv n m).symm v)) = z v
  rw [(blockEquiv n m).apply_symm_apply]

/-- Apply a Boolean gadget `g : Assignment m → Bool` blockwise: `gⁿ(z)_i = g(z_i)`. -/
def applyGadgetVec {n m : Nat} (g : Assignment m → Bool) (z : Assignment (n * m)) :
    Assignment n :=
  fun i => g (extractBlock z i)

/-- Block-composition `(f ⋄ g)(z) = f(g(z₁), ..., g(zₙ))` for a function `f`. -/
def blockCompose {n m : Nat} {α : Type} (f : Assignment n → α) (g : Assignment m → Bool) :
    Assignment (n * m) → α :=
  fun z => f (applyGadgetVec g z)

/-- Block-composition `R ⋄ g` for a search relation `R : Assignment n → α → Prop`. -/
def blockComposeRel {n m : Nat} {α : Type} (R : Assignment n → α → Prop)
    (g : Assignment m → Bool) : Assignment (n * m) → α → Prop :=
  fun z v => R (applyGadgetVec g z) v

/-- Binary `OR` gadget on `Assignment 2`. -/
def or2Gadget : Assignment 2 → Bool :=
  fun z => z ⟨0, by decide⟩ || z ⟨1, by decide⟩

/-- Binary `AND` gadget on `Assignment 2`. -/
def and2Gadget : Assignment 2 → Bool :=
  fun z => z ⟨0, by decide⟩ && z ⟨1, by decide⟩

/-- Binary `XOR` gadget on `Assignment 2`. -/
def xor2Gadget : Assignment 2 → Bool :=
  fun z => xor (z ⟨0, by decide⟩) (z ⟨1, by decide⟩)

/-- `n`-ary disjunction `OR_n : Assignment n → Bool`. -/
def orN (n : Nat) : Assignment n → Bool :=
  fun x => decide (∃ i : Fin n, x i = true)

/-- `n`-ary conjunction `AND_n : Assignment n → Bool`. -/
def andN (n : Nat) : Assignment n → Bool :=
  fun x => decide (∀ i : Fin n, x i = true)

/-- `n`-ary parity `XOR_n : Assignment n → Bool`. -/
def xorN (n : Nat) : Assignment n → Bool :=
  fun x => (List.finRange n).foldl (fun acc i => xor acc (x i)) false

/-- Predicate asserting that `g : Assignment m → Bool` is non-constant (attains both outputs). -/
def IsNonConst {m : Nat} (g : Assignment m → Bool) : Prop :=
  (∃ w0, g w0 = false) ∧ (∃ w1, g w1 = true)

/-- Predicate asserting that `g : Assignment m → Bool` is constant. -/
def IsConst {m : Nat} (g : Assignment m → Bool) : Prop :=
  ∃ b : Bool, ∀ w, g w = b

/-- Every Boolean function is either constant or non-constant. -/
theorem isConst_or_isNonConst {m : Nat} (g : Assignment m → Bool) :
    IsConst g ∨ IsNonConst g := by
  by_cases h0 : ∃ w0, g w0 = false
  · by_cases h1 : ∃ w1, g w1 = true
    · exact Or.inr ⟨h0, h1⟩
    · left
      refine ⟨false, fun w => ?_⟩
      cases hw : g w
      · rfl
      · exact False.elim (h1 ⟨w, hw⟩)
  · left
    refine ⟨true, fun w => ?_⟩
    cases hw : g w
    · exact False.elim (h0 ⟨w, hw⟩)
    · rfl

/-- Decision-tree leaf-size upper bound `DTSize(f) ≤ s`. -/
def HasDTSize {n : Nat} {α : Type} (f : Assignment n → α) (s : Nat) : Prop :=
  ∃ T : QueryDT n α, dtLeaves T ≤ s ∧ dtComputeFn T f

/-- Decision-tree leaf-size upper bound `DTSize(R) ≤ s` for a search relation `R`. -/
def HasRelDTSize {n : Nat} {α : Type} (R : Assignment n → α → Prop) (s : Nat) : Prop :=
  ∃ T : QueryDT n α, dtLeaves T ≤ s ∧ dtSolvesRel T R

/-- Every total function `f : Assignment n → α` has a decision tree of at most `2 ^ n` leaves. -/
theorem hasDTSize_two_pow_n {n : Nat} {α : Type} (f : Assignment n → α) :
    HasDTSize f (2 ^ n) := by
  obtain ⟨T, hd, hc⟩ := PNP.DeterministicQueryLiftingCore.hasDTDepth_n f
  exact ⟨T, (dtLeaves_le_two_pow_dtDepth T).trans (Nat.pow_le_pow_right (by decide) hd), hc⟩

/-- Exact minimum number of leaves `DTSize(f)` of a decision tree computing `f`. -/
noncomputable def dtSize {n : Nat} {α : Type} (f : Assignment n → α) : Nat := by
  classical
  exact Nat.find ⟨2 ^ n, hasDTSize_two_pow_n f⟩

/-- `dtSize f` is attained by a decision tree computing `f`. -/
theorem hasDTSize_dtSize {n : Nat} {α : Type} (f : Assignment n → α) :
    HasDTSize f (dtSize f) := by
  classical
  unfold dtSize
  exact Nat.find_spec ⟨2 ^ n, hasDTSize_two_pow_n f⟩

/-- `dtSize f ≤ s` whenever some decision tree of `≤ s` leaves computes `f`. -/
theorem dtSize_le {n : Nat} {α : Type} {f : Assignment n → α} {s : Nat}
    (h : HasDTSize f s) : dtSize f ≤ s := by
  classical
  unfold dtSize
  exact Nat.find_min' _ h

/-- `1 ≤ dtSize f` for every function `f`. -/
theorem dtSize_pos {n : Nat} {α : Type} (f : Assignment n → α) : 1 ≤ dtSize f := by
  obtain ⟨T, hle, _⟩ := hasDTSize_dtSize f
  exact (dtLeaves_pos T).trans hle

/-- Standard upper bound `DTSize(f) ≤ 2 ^ DT(f)` via `dtLeaves_le_two_pow_dtDepth`. -/
theorem dtSize_le_two_pow_detDepth {n : Nat} {α : Type} (f : Assignment n → α) :
    dtSize f ≤ 2 ^ detDepth f := by
  obtain ⟨T, hd, hc⟩ := hasDTDepth_detDepth f
  exact dtSize_le ⟨T, (dtLeaves_le_two_pow_dtDepth T).trans
    (Nat.pow_le_pow_right (by decide) hd), hc⟩

/-- Certificate complexity at a single input `x`: minimum cardinality of a certificate at `x`. -/
noncomputable def certAt {n : Nat} (f : Assignment n → Bool) (x : Assignment n) : Nat := by
  classical
  exact Nat.find (p := fun c => ∃ U : Finset (Fin n), IsCertificate f x U ∧ U.card ≤ c)
    ⟨n, Finset.univ, fun y hy => by
      have : y = x := funext fun i => hy i (Finset.mem_univ i)
      rw [this], by simp⟩

/-- `certAt f x` is attained by a certificate of `f` at `x`. -/
theorem exists_cert_card_eq_certAt {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    ∃ U : Finset (Fin n), IsCertificate f x U ∧ U.card ≤ certAt f x := by
  classical
  unfold certAt
  exact Nat.find_spec (p := fun c => ∃ U : Finset (Fin n), IsCertificate f x U ∧ U.card ≤ c) _

/-- `certAt f x ≤ U.card` for any certificate `U` of `f` at `x`. -/
theorem certAt_le_of_isCertificate {n : Nat} {f : Assignment n → Bool} {x : Assignment n}
    {U : Finset (Fin n)} (hU : IsCertificate f x U) : certAt f x ≤ U.card := by
  classical
  unfold certAt
  exact Nat.find_min' (p := fun c => ∃ U : Finset (Fin n), IsCertificate f x U ∧ U.card ≤ c)
    _ ⟨U, hU, Nat.le_refl _⟩

/-- `certAt f x ≤ cert f` for every input `x`. -/
theorem certAt_le_cert {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    certAt f x ≤ cert f := by
  obtain ⟨U, hU, hcard⟩ := hasCertBound_cert f x
  exact (certAt_le_of_isCertificate hU).trans hcard

/-- There exists an input `x` attaining `certAt f x = cert f`. -/
theorem exists_certAt_eq_cert {n : Nat} (f : Assignment n → Bool) :
    ∃ x : Assignment n, certAt f x = cert f := by
  classical
  let s : Finset (Assignment n) := Finset.univ
  have hne : s.Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image s (certAt f) hne
  refine ⟨x, le_antisymm (certAt_le_cert f x) ?_⟩
  apply cert_le
  intro y
  obtain ⟨U, hU, hcard⟩ := exists_cert_card_eq_certAt f y
  exact ⟨U, hU, hcard.trans (hxmax y (Finset.mem_univ y))⟩

/-- `bs(f) ≤ C(f)`: every certificate at `x` must intersect every disjoint sensitive block at `x`. -/
theorem bs_le_cert {n : Nat} (f : Assignment n → Bool) : bs f ≤ cert f := by
  classical
  obtain ⟨x, B, hdisj, hsens⟩ := hasSensitiveBlocks_bs f
  obtain ⟨U, hU, hUcard⟩ := hasCertBound_cert f x
  have hhit : ∀ i : Fin (bs f), ∃ j ∈ B i, j ∈ U := by
    intro i
    by_contra hnone
    push Not at hnone
    have hag : ∀ j ∈ U, flipBlock x (B i) j = x j := by
      intro j hjU
      have hjB : j ∉ B i := fun h => hnone j h hjU
      exact flipBlock_of_not_mem hjB
    exact hsens i (hU (flipBlock x (B i)) hag)
  choose idx hidxB hidxU using hhit
  have hinj : Function.Injective idx := by
    intro i₁ i₂ heq
    by_contra hne
    have hdj := hdisj i₁ i₂ hne
    exact Finset.disjoint_left.mp hdj (hidxB i₁) (heq ▸ hidxB i₂)
  have hle : bs f ≤ U.card := by
    calc bs f = (Finset.univ : Finset (Fin (bs f))).card := by simp
      _ = (Finset.univ.image idx).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ U.card := Finset.card_le_card (fun j hj => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
          exact hidxU i)
  exact hle.trans hUcard

/-- **`DT(f) ≤ C(f)²` (`detDepth_le_cert_sq`):** combines `BBCMW` `D(f) ≤ C(f) · bs(f)` with
`bs(f) ≤ C(f)`. -/
theorem detDepth_le_cert_sq {n : Nat} (f : Assignment n → Bool) :
    detDepth f ≤ cert f ^ 2 := by
  have h1 : detDepth f ≤ cert f * bs f := detDepth_le (hasDTDepth_cert_mul_bs f)
  calc detDepth f ≤ cert f * bs f := h1
    _ ≤ cert f * cert f := Nat.mul_le_mul_left _ (bs_le_cert f)
    _ = cert f ^ 2 := by ring

/-- Certificate of a search relation `R : Assignment n → α → Prop` at input `x` with output `v`. -/
def IsRelCertificate {n : Nat} {α : Type} (R : Assignment n → α → Prop)
    (x : Assignment n) (v : α) (U : Finset (Fin n)) : Prop :=
  ∀ y, (∀ i ∈ U, y i = x i) → R y v

/-- Relation certificate complexity upper bound `C(R) ≤ c`. -/
def HasRelCertBound {n : Nat} {α : Type} (R : Assignment n → α → Prop) (c : Nat) : Prop :=
  ∀ x, ∃ (v : α) (U : Finset (Fin n)), IsRelCertificate R x v U ∧ U.card ≤ c

/-- For the graph relation of a Boolean function `f`, `HasRelCertBound` equals `HasCertBound`. -/
theorem hasRelCertBound_fn_iff {n : Nat} (f : Assignment n → Bool) (c : Nat) :
    HasRelCertBound (fun x v => f x = v) c ↔ HasCertBound f c := by
  constructor
  · intro h x
    obtain ⟨v, U, hU, hcard⟩ := h x
    have hfx : f x = v := hU x (fun _ _ => rfl)
    exact ⟨U, fun y hy => (hU y hy).trans hfx.symm, hcard⟩
  · intro h x
    obtain ⟨U, hU, hcard⟩ := h x
    exact ⟨f x, U, hU, hcard⟩

/-- Partial assignment over `Fin N`, mapping each coordinate to `none` (`*`) or `some b`. -/
abbrev PartialAssign (N : Nat) := Fin N → Option Bool

/-- Empty partial assignment (`*` everywhere). -/
def PartialAssign.empty (N : Nat) : PartialAssign N := fun _ => none

/-- Update coordinate `v` of a partial assignment `ρ` to `some b`. -/
def PartialAssign.set {N : Nat} (ρ : PartialAssign N) (v : Fin N) (b : Bool) :
    PartialAssign N :=
  fun u => if u = v then some b else ρ u

/-- Agreement of a total assignment `w : Assignment N` with a partial assignment `ρ`. -/
def PartialAssign.agrees {N : Nat} (ρ : PartialAssign N) (w : Assignment N) : Prop :=
  ∀ i b, ρ i = some b → w i = b

/-- Support of a partial assignment: coordinates fixed to a Boolean value. -/
def PartialAssign.support {N : Nat} (ρ : PartialAssign N) : Finset (Fin N) :=
  Finset.univ.filter fun i => (ρ i).isSome

/-- Number of coordinates fixed by a partial assignment. -/
def PartialAssign.supportCard {N : Nat} (ρ : PartialAssign N) : Nat :=
  ρ.support.card

/-- Restriction of a partial assignment on `n * m` coordinates to block `i`. -/
def PartialAssign.block {n m : Nat} (ρ : PartialAssign (n * m)) (i : Fin n) :
    PartialAssign m :=
  fun j => ρ (blockIdx m i j)

/-- Set of blocks touched (having at least one assigned variable) by `ρ : PartialAssign (n * m)`. -/
def PartialAssign.touchedBlocks {n m : Nat} (ρ : PartialAssign (n * m)) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ j : Fin m, (ρ (blockIdx m i j)).isSome

/-- Every assignment agrees with `PartialAssign.empty`. -/
theorem PartialAssign.agrees_empty {N : Nat} (w : Assignment N) :
    (PartialAssign.empty N).agrees w := by
  intro i b h
  simp [PartialAssign.empty] at h

/-- Agreement with `ρ.set v b` splits into `w v = b` and agreement with `ρ` off `v`. -/
theorem PartialAssign.agrees_set_of_agrees {N : Nat} {ρ : PartialAssign N} {v : Fin N} {b : Bool}
    {w : Assignment N} (hρ : ρ.agrees w) (hv : w v = b) : (ρ.set v b).agrees w := by
  intro i c hi
  dsimp only [PartialAssign.set] at hi
  by_cases h : i = v
  · subst h
    simp only [↓reduceIte, Option.some.injEq] at hi
    rw [hv, hi]
  · simp only [h, ↓reduceIte] at hi
    exact hρ i c hi

/-- Support size increases by `1` when setting an unassigned coordinate. -/
theorem PartialAssign.supportCard_set_of_none {N : Nat} {ρ : PartialAssign N} {v : Fin N}
    {b : Bool} (hv : ρ v = none) : (ρ.set v b).supportCard = ρ.supportCard + 1 := by
  have hsub : (ρ.set v b).support = insert v ρ.support := by
    ext u
    rw [PartialAssign.support, PartialAssign.support, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_filter]
    by_cases h : u = v
    · subst h; simp [PartialAssign.set]
    · simp [PartialAssign.set, h]
  have hnot : v ∉ ρ.support := by
    simp [PartialAssign.support, hv]
  dsimp only [PartialAssign.supportCard]
  rw [hsub, Finset.card_insert_of_notMem hnot]

/-- Support size is bounded by `m` times the number of touched blocks. -/
theorem PartialAssign.supportCard_le_touchedBlocks_mul {n m : Nat} (ρ : PartialAssign (n * m)) :
    ρ.supportCard ≤ ρ.touchedBlocks.card * m := by
  have hsub : ρ.support ⊆ ρ.touchedBlocks.biUnion
      (fun i => Finset.univ.image (fun j : Fin m => blockIdx m i j)) := by
    intro v hv
    have hm : 0 < m := by
      by_contra h
      have h0 : m = 0 := by omega
      have hlt : v.val < 0 := by simpa [h0] using v.isLt
      exact Nat.not_lt_zero _ hlt
    let p := (blockEquiv n m).symm v
    have hp : blockIdx m p.1 p.2 = v := (blockEquiv n m).apply_symm_apply v
    rw [Finset.mem_biUnion]
    refine ⟨p.1, ?_, Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, hp⟩⟩
    simp only [PartialAssign.touchedBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨p.2, ?_⟩
    rw [hp]
    exact (Finset.mem_filter.mp hv).2
  calc ρ.supportCard ≤ (ρ.touchedBlocks.biUnion
        (fun i => Finset.univ.image (fun j : Fin m => blockIdx m i j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ ρ.touchedBlocks, (Finset.univ.image (fun j : Fin m => blockIdx m i j)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ ρ.touchedBlocks, m := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc (Finset.univ.image (fun j : Fin m => blockIdx m i j)).card
            ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
          _ = m := by simp
    _ = ρ.touchedBlocks.card * m := by simp

/-- Certificate complexity is bounded above by decision-tree depth: `C(f) ≤ DT(f)`. -/
theorem cert_le_detDepth {n : Nat} (f : Assignment n → Bool) : cert f ≤ detDepth f := by
  obtain ⟨T, hTd, hTc⟩ := hasDTDepth_detDepth f
  refine cert_le fun x => ⟨PNP.CriticalBlockSensitivityCore.queried T x, fun y hy => ?_,
    (PNP.CriticalBlockSensitivityCore.card_queried_le T x).trans hTd⟩
  rw [← hTc y, ← hTc x]
  exact PNP.CriticalBlockSensitivityCore.eval_eq_of_agree T x y hy

/-- Exact certificate complexity of `OR_n`: `cert (orN n) = n`. -/
theorem cert_orN (n : Nat) : cert (orN n) = n := by
  refine le_antisymm (cert_le (hasCertBound_n _)) ?_
  obtain ⟨U, hU, hcard⟩ := hasCertBound_cert (orN n) (fun _ => false)
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ U := by
    intro i _; by_contra hi
    have heq := hU (fun j => decide (j = i)) fun j hj => by
      have hne : j ≠ i := fun h => hi (h ▸ hj); simp [hne]
    have hy : orN n (fun j => decide (j = i)) = true := by
      simp only [orN, decide_eq_true_eq]; exact ⟨i, by simp⟩
    have h0 : orN n (fun _ => false) = false := by simp [orN]
    rw [hy, h0] at heq; cases heq
  have := Finset.card_le_card hsub; simp at this; omega

/-- Exact certificate complexity of `AND_n`: `cert (andN n) = n`. -/
theorem cert_andN (n : Nat) : cert (andN n) = n := by
  refine le_antisymm (cert_le (hasCertBound_n _)) ?_
  obtain ⟨U, hU, hcard⟩ := hasCertBound_cert (andN n) (fun _ => true)
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ U := by
    intro i _; by_contra hi
    have heq := hU (fun j => decide (j ≠ i)) fun j hj => by
      have hne : j ≠ i := fun h => hi (h ▸ hj); simp [hne]
    have hy : andN n (fun j => decide (j ≠ i)) = false := by
      simp only [andN, decide_eq_false_iff_not, not_forall]; exact ⟨i, by simp⟩
    have h1 : andN n (fun _ => true) = true := by simp [andN]
    rw [hy, h1] at heq; cases heq
  have := Finset.card_le_card hsub; simp at this; omega

/-- Exact decision-tree depth of `OR_n`: `detDepth (orN n) = n`. -/
theorem detDepth_orN (n : Nat) : detDepth (orN n) = n :=
  le_antisymm (detDepth_le (PNP.DeterministicQueryLiftingCore.hasDTDepth_n _))
    (calc n = cert (orN n) := (cert_orN n).symm
      _ ≤ detDepth (orN n) := cert_le_detDepth (orN n))

/-- Exact decision-tree depth of `AND_n`: `detDepth (andN n) = n`. -/
theorem detDepth_andN (n : Nat) : detDepth (andN n) = n :=
  le_antisymm (detDepth_le (PNP.DeterministicQueryLiftingCore.hasDTDepth_n _))
    (calc n = cert (andN n) := (cert_andN n).symm
      _ ≤ detDepth (andN n) := cert_le_detDepth (andN n))

end BlockComposition

/-! ## Section 2: Exact Integer Probabilistic-Method Counting Engine -/

section ExactCounting

/-- Elementary binomial lower bound `(a + 1) ^ k ≥ a ^ k + k * a ^ (k - 1)` for `1 ≤ k`. -/
private theorem pow_succ_ge_add_mul (a : Nat) :
    ∀ k : Nat, 1 ≤ k → a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := pow_succ_ge_add_mul a (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have h1 : (a + 1) * (a ^ (k + 1) + (k + 1) * a ^ k) ≤ (a + 1) ^ (k + 2) := by
        calc (a + 1) * (a ^ (k + 1) + (k + 1) * a ^ k)
            ≤ (a + 1) * (a + 1) ^ (k + 1) := Nat.mul_le_mul_left (a + 1) ih
          _ = (a + 1) ^ (k + 2) := by ring
      have hexp : (a + 1) * (a ^ (k + 1) + (k + 1) * a ^ k) =
          a ^ (k + 2) + (k + 2) * a ^ (k + 1) + (k + 1) * a ^ k := by ring
      show a ^ (k + 2) + (k + 2) * a ^ (k + 1) ≤ (a + 1) ^ (k + 2)
      omega

/-- Exact integer contraction bound: `2 * (M - 1) ^ M < M ^ M` for every `M ≥ 2`. -/
theorem two_mul_pred_pow_lt_pow {M : Nat} (hM : 2 ≤ M) :
    2 * (M - 1) ^ M < M ^ M := by
  obtain ⟨a, rfl⟩ : ∃ a, M = a + 1 := ⟨M - 1, by omega⟩
  have ha : 1 ≤ a := by omega
  have hge := pow_succ_ge_add_mul a (a + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hge ⊢
  have hpow_pos : 0 < a ^ a := Nat.pow_pos ha
  have heq : a ^ (a + 1) + (a + 1) * a ^ a = 2 * a ^ (a + 1) + a ^ a := by ring
  omega

/-- For `M ≥ 2` and `S ≥ 1`, setting `r = M * (Nat.log 2 S + 1)` yields `S * (M - 1)^r < M^r`. -/
theorem card_mul_pred_pow_lt_pow {M S : Nat} (hM : 2 ≤ M) (_hS : 1 ≤ S) :
    S * (M - 1) ^ (M * (Nat.log 2 S + 1)) < M ^ (M * (Nat.log 2 S + 1)) := by
  let L := Nat.log 2 S + 1
  have hSlt : S < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
  have hbase : 2 * (M - 1) ^ M ≤ M ^ M := Nat.le_of_lt (two_mul_pred_pow_lt_pow hM)
  have hpowpos : 0 < (M - 1) ^ (M * L) := Nat.pow_pos (by omega)
  calc S * (M - 1) ^ (M * L)
      < 2 ^ L * (M - 1) ^ (M * L) := Nat.mul_lt_mul_of_pos_right hSlt hpowpos
    _ = 2 ^ L * ((M - 1) ^ M) ^ L := by rw [Nat.pow_mul]
    _ = (2 * (M - 1) ^ M) ^ L := by rw [Nat.mul_pow]
    _ ≤ (M ^ M) ^ L := Nat.pow_le_pow_left hbase L
    _ = M ^ (M * L) := by rw [← Nat.pow_mul]

/-- Number of functions `ω : Fin n → Fin M` avoiding a forbidden value `forbid i` on each block
`i ∈ I` equals `(M - 1) ^ I.card * M ^ (n - I.card)`. -/
theorem card_avoiding_blocks {n M : Nat} (_hM : 1 ≤ M) (I : Finset (Fin n))
    (forbid : Fin n → Fin M) :
    (Finset.univ.filter fun ω : Fin n → Fin M => ∀ i ∈ I, ω i ≠ forbid i).card =
      (M - 1) ^ I.card * M ^ (n - I.card) := by
  classical
  let allowed : Fin n → Finset (Fin M) := fun i =>
    if i ∈ I then Finset.univ.erase (forbid i) else Finset.univ
  have hfilt : (Finset.univ.filter fun ω : Fin n → Fin M => ∀ i ∈ I, ω i ≠ forbid i) =
      Fintype.piFinset allowed := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
    constructor
    · intro h i
      by_cases hi : i ∈ I
      · simp [hi, h i hi]
      · simp [hi]
    · intro h i hi
      have := h i
      simp [hi] at this
      exact this
  rw [hfilt, Fintype.card_piFinset]
  have hprod : ∏ i : Fin n, (allowed i).card =
      (∏ i ∈ I, (allowed i).card) * (∏ i ∈ Iᶜ, (allowed i).card) := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  rw [hprod]
  have hI : ∏ i ∈ I, (allowed i).card = (M - 1) ^ I.card := by
    calc ∏ i ∈ I, (allowed i).card
        = ∏ _i ∈ I, (M - 1) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          simp [allowed, hi, Finset.card_erase_of_mem (Finset.mem_univ _)]
      _ = (M - 1) ^ I.card := Finset.prod_const _
  have hIc : ∏ i ∈ Iᶜ, (allowed i).card = M ^ (n - I.card) := by
    calc ∏ i ∈ Iᶜ, (allowed i).card
        = ∏ _i ∈ Iᶜ, M := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hni : i ∉ I := Finset.mem_compl.mp hi
          simp [allowed, hni]
      _ = M ^ Iᶜ.card := Finset.prod_const _
      _ = M ^ (n - I.card) := by rw [Finset.card_compl, Fintype.card_fin]
  rw [hI, hIc]

/-- Exact finite-counting union bound: given a list of `bad` predicates `survives : α → (Fin n →
Fin M) → Prop` where each `b ∈ bad` is killed whenever `ω i = forbid b i` on some `i ∈ blocks b`
with `r ≤ (blocks b).card`, if `bad.length * (M - 1) ^ r < M ^ r`, then there exists `ω : Fin n →
Fin M` such that NO `b ∈ bad` survives. -/
theorem exists_killing_choice {n M r : Nat} {β : Type} (hM : 1 ≤ M)
    (bad : List β) (survives : β → (Fin n → Fin M) → Prop) [∀ b ω, Decidable (survives b ω)]
    (blocks : β → Finset (Fin n)) (forbid : β → Fin n → Fin M)
    (hkill : ∀ b ∈ bad, r ≤ (blocks b).card ∧
      ∀ ω, survives b ω → ∀ i ∈ blocks b, ω i ≠ forbid b i)
    (hcnt : bad.length * (M - 1) ^ r < M ^ r) :
    ∃ ω : Fin n → Fin M, ∀ b ∈ bad, ¬ survives b ω := by
  classical
  have hMpos : 0 < M := hM
  -- Bound the sum over all `ω` of the number of surviving elements of `bad`.
  let cnt : (Fin n → Fin M) → Nat := fun ω => (bad.filter fun b => decide (survives b ω)).length
  have hsum_swap : ∑ ω : Fin n → Fin M, cnt ω =
      (bad.map fun b => (Finset.univ.filter fun ω : Fin n → Fin M => survives b ω).card).sum := by
    clear hkill hcnt
    induction bad with
    | nil => simp [cnt]
    | cons a bs ih =>
        simp only [cnt, List.filter_cons, List.map_cons, List.sum_cons]
        have hstep : ∀ ω : Fin n → Fin M,
            (if decide (survives a ω) = true then a :: bs.filter (fun b => decide (survives b ω))
             else bs.filter (fun b => decide (survives b ω))).length =
            (if survives a ω then 1 else 0) +
              (bs.filter fun b => decide (survives b ω)).length := by
          intro ω
          by_cases h : survives a ω
          · simp [h]; omega
          · simp [h]
        calc ∑ ω, (if decide (survives a ω) = true then
              a :: bs.filter (fun b => decide (survives b ω))
              else bs.filter (fun b => decide (survives b ω))).length
            = ∑ ω, ((if survives a ω then 1 else 0) +
                (bs.filter fun b => decide (survives b ω)).length) :=
              Finset.sum_congr rfl fun ω _ => hstep ω
          _ = (∑ ω, if survives a ω then 1 else 0) +
                ∑ ω, (bs.filter fun b => decide (survives b ω)).length := Finset.sum_add_distrib
          _ = (Finset.univ.filter fun ω : Fin n → Fin M => survives a ω).card +
                (bs.map fun b => (Finset.univ.filter fun ω => survives b ω).card).sum := by
              rw [Finset.card_filter, ih]
  -- If `bad` is empty, pick any `ω`.
  by_cases hbad0 : bad.length = 0
  · refine ⟨fun _ => ⟨0, hMpos⟩, fun b hb => ?_⟩
    have hlen : 0 < bad.length := List.length_pos_of_mem hb
    omega
  -- Otherwise `bad` is nonempty, so `r ≤ n` follows from any `b ∈ bad`.
  have hrle : r ≤ n := by
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil bad (List.ne_nil_of_length_pos (by omega))
    have h1 := (hkill b hb).1
    have h2 : (blocks b).card ≤ n := by
      simpa using Finset.card_le_univ (blocks b)
    omega
  -- Each `b ∈ bad` survives for at most `(M - 1) ^ r * M ^ (n - r)` choices of `ω`.
  have heach : ∀ b ∈ bad,
      (Finset.univ.filter fun ω : Fin n → Fin M => survives b ω).card ≤
        (M - 1) ^ r * M ^ (n - r) := by
    intro b hb
    obtain ⟨hrb, hfb⟩ := hkill b hb
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hrb
    have hsub : (Finset.univ.filter fun ω : Fin n → Fin M => survives b ω) ⊆
        (Finset.univ.filter fun ω : Fin n → Fin M => ∀ i ∈ J, ω i ≠ forbid b i) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact fun i hi => hfb ω hω i (hJsub hi)
    calc (Finset.univ.filter fun ω : Fin n → Fin M => survives b ω).card
        ≤ (Finset.univ.filter fun ω : Fin n → Fin M => ∀ i ∈ J, ω i ≠ forbid b i).card :=
          Finset.card_le_card hsub
      _ = (M - 1) ^ J.card * M ^ (n - J.card) := card_avoiding_blocks hM J (forbid b)
      _ = (M - 1) ^ r * M ^ (n - r) := by rw [hJcard]
  have hlist_le : ∀ (L : List β) (B : Nat),
      (∀ b ∈ L, (Finset.univ.filter fun ω : Fin n → Fin M => survives b ω).card ≤ B) →
      (L.map fun b => (Finset.univ.filter fun ω : Fin n → Fin M => survives b ω).card).sum ≤
        L.length * B := by
    intro L B hB
    induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hB a List.mem_cons_self
        have h2 := ih fun b hb => hB b (List.mem_cons_of_mem a hb)
        rw [Nat.add_mul, Nat.one_mul]
        omega
  have hsum_lt : ∑ ω : Fin n → Fin M, cnt ω < Fintype.card (Fin n → Fin M) := by
    rw [hsum_swap, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 := hlist_le bad ((M - 1) ^ r * M ^ (n - r)) heach
    have hpow : M ^ r * M ^ (n - r) = M ^ n := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hrle]
    have hpos : 0 < M ^ (n - r) := Nat.pow_pos hMpos
    calc (bad.map _).sum ≤ bad.length * ((M - 1) ^ r * M ^ (n - r)) := h1
      _ = (bad.length * (M - 1) ^ r) * M ^ (n - r) := by rw [Nat.mul_assoc]
      _ < M ^ r * M ^ (n - r) := Nat.mul_lt_mul_of_pos_right hcnt hpos
      _ = M ^ n := hpow
  -- By pigeonhole, some `ω` has `cnt ω = 0`.
  by_contra hall
  push Not at hall
  have hge1 : ∀ ω : Fin n → Fin M, 1 ≤ cnt ω := by
    intro ω
    obtain ⟨b, hb, hsurv⟩ := hall ω
    have hmem : b ∈ bad.filter fun b => decide (survives b ω) :=
      List.mem_filter.mpr ⟨hb, decide_eq_true hsurv⟩
    exact List.length_pos_of_mem hmem
  have hsum_ge : Fintype.card (Fin n → Fin M) ≤ ∑ ω : Fin n → Fin M, cnt ω := by
    calc Fintype.card (Fin n → Fin M) = ∑ _ω : Fin n → Fin M, 1 := by simp
      _ ≤ ∑ ω : Fin n → Fin M, cnt ω := Finset.sum_le_sum fun ω _ => hge1 ω
  omega

end ExactCounting

/-! ## Section 3: Resistant Gadgets and Both Proofs of Theorem 3.2 -/

section ResistantGadgets

/-- **Definition 3.1 (Resistant Gadget):** `g : Assignment m → Bool` is resistant if it is
non-constant and fixing any single coordinate `j` to any bit `b` leaves `g` non-constant. -/
def IsResistant {m : Nat} (g : Assignment m → Bool) : Prop :=
  IsNonConst g ∧
    ∀ (j : Fin m) (b : Bool),
      (∃ w, w j = b ∧ g w = false) ∧ (∃ w, w j = b ∧ g w = true)

/-- Every resistant gadget has at least one input coordinate (`1 ≤ m`). -/
theorem IsResistant.pos_arity {m : Nat} {g : Assignment m → Bool} (hg : IsResistant g) :
    0 < m := by
  by_contra h0
  have hm : m = 0 := by omega
  subst hm
  obtain ⟨⟨w0, h0⟩, ⟨w1, h1⟩⟩ := hg.1
  have heq : w0 = w1 := funext fun j => j.elim0
  rw [heq, h1] at h0
  cases h0

/-- Binary `XOR` is a resistant gadget. -/
theorem xor2Gadget_isResistant : IsResistant xor2Gadget := by
  refine ⟨⟨⟨fun _ => false, by decide⟩, ⟨fun j => decide (j.val = 0), by decide⟩⟩, ?_⟩
  intro j b
  fin_cases j <;> cases b
  · exact ⟨⟨fun _ => false, rfl, by decide⟩, ⟨fun i => decide (i.val = 1), rfl, by decide⟩⟩
  · exact ⟨⟨fun _ => true, rfl, by decide⟩, ⟨fun i => decide (i.val = 0), rfl, by decide⟩⟩
  · exact ⟨⟨fun _ => false, rfl, by decide⟩, ⟨fun i => decide (i.val = 0), rfl, by decide⟩⟩
  · exact ⟨⟨fun _ => true, rfl, by decide⟩, ⟨fun i => decide (i.val = 1), rfl, by decide⟩⟩

/-- Binary `OR` is NOT a resistant gadget (setting coordinate `0` to `true` fixes output `true`). -/
theorem not_or2Gadget_isResistant : ¬ IsResistant or2Gadget := by
  intro hg
  obtain ⟨⟨w, hw0, hgf⟩, _⟩ := hg.2 ⟨0, by decide⟩ true
  dsimp only [or2Gadget] at hgf
  rw [hw0] at hgf
  simp at hgf

/-- Binary `AND` is NOT a resistant gadget (setting coordinate `0` to `false` fixes output `false`). -/
theorem not_and2Gadget_isResistant : ¬ IsResistant and2Gadget := by
  intro hg
  obtain ⟨_, ⟨w, hw0, hgt⟩⟩ := hg.2 ⟨0, by decide⟩ false
  dsimp only [and2Gadget] at hgt
  rw [hw0] at hgt
  simp at hgt

/-- Non-constant projection construction (Section 3.1): given `h : Assignment m → Bool` with
`h w0 = false` and `h w1 = true`, build a literal projection `proj : Bool → Assignment m` satisfying
`proj false = w0`, `proj true = w1`, and `h (proj x) = x`. -/
def nonConstProj {m : Nat} (w0 w1 : Assignment m) (x : Bool) : Assignment m :=
  fun j => if w0 j = w1 j then w0 j else if w0 j = false then x else !x

/-- `nonConstProj w0 w1 false = w0`. -/
@[simp] theorem nonConstProj_false {m : Nat} (w0 w1 : Assignment m) :
    nonConstProj w0 w1 false = w0 := by
  funext j
  dsimp only [nonConstProj]
  cases h0 : w0 j <;> cases h1 : w1 j <;> rfl

/-- `nonConstProj w0 w1 true = w1`. -/
@[simp] theorem nonConstProj_true {m : Nat} (w0 w1 : Assignment m) :
    nonConstProj w0 w1 true = w1 := by
  funext j
  dsimp only [nonConstProj]
  cases h0 : w0 j <;> cases h1 : w1 j <;> rfl

/-- `h (nonConstProj w0 w1 x) = x` whenever `h w0 = false` and `h w1 = true`. -/
theorem eval_nonConstProj {m : Nat} {h : Assignment m → Bool} {w0 w1 : Assignment m}
    (h0 : h w0 = false) (h1 : h w1 = true) (x : Bool) :
    h (nonConstProj w0 w1 x) = x := by
  cases x
  · rw [nonConstProj_false, h0]
  · rw [nonConstProj_true, h1]

/-- If `w0 j = b` and `w1 j = b`, then `nonConstProj w0 w1 x j = b` identically. -/
theorem nonConstProj_fixed {m : Nat} {w0 w1 : Assignment m} {j : Fin m} {b : Bool}
    (h0 : w0 j = b) (h1 : w1 j = b) (x : Bool) :
    nonConstProj w0 w1 x j = b := by
  dsimp only [nonConstProj]
  rw [h0, h1]
  simp

/-! ### Proof 1 of Theorem 3.2: Constructive Simulation -/

-- Recursive simulation tree for Theorem 3.2: maintains a blockwise partial assignment
-- `assign : Fin n → Option (Assignment m)`. Whenever an unassigned block is queried, it picks the
-- smaller subtree, queries `x_i`, and completes block `i` using resistance of `g`.
private noncomputable def simTreeResistant {n m : Nat} {α : Type}
    (g : Assignment m → Bool) (hg : IsResistant g)
    (assign : Fin n → Option (Assignment m)) : QueryDT (n * m) α → QueryDT n α
  | .leaf out => .leaf out
  | .branch v k =>
      let p := (blockEquiv n m).symm v
      let i := p.1
      let j := p.2
      match assign i with
      | some wi => simTreeResistant g hg assign (k (wi j))
      | none =>
          let b : Bool := decide (dtLeaves (k true) ≤ dtLeaves (k false))
          let w0 := Classical.choose (hg.2 j b).1
          let w1 := Classical.choose (hg.2 j b).2
          .branch i fun xi =>
            let wi := if xi then w1 else w0
            simTreeResistant g hg (fun i' => if i' = i then some wi else assign i') (k b)

/-- Depth bound of `simTreeResistant`: `2 ^ dtDepth (simTreeResistant ...) ≤ dtLeaves T`. -/
private theorem simTreeResistant_depth_bound {n m : Nat} {α : Type}
    (g : Assignment m → Bool) (hg : IsResistant g) :
    ∀ (T : QueryDT (n * m) α) (assign : Fin n → Option (Assignment m)),
      2 ^ dtDepth (simTreeResistant g hg assign T) ≤ dtLeaves T
  | .leaf _, _ => by simp [simTreeResistant, dtDepth, dtLeaves]
  | .branch v k, assign => by
      simp only [simTreeResistant]
      split
      · rename_i wi _
        have ih := simTreeResistant_depth_bound g hg (k (wi ((blockEquiv n m).symm v).2)) assign
        dsimp only [dtLeaves]
        cases hb : wi ((blockEquiv n m).symm v).2
        · rw [hb] at ih; omega
        · rw [hb] at ih; omega
      · set p := (blockEquiv n m).symm v
        set b : Bool := decide (dtLeaves (k true) ≤ dtLeaves (k false))
        set w0 := Classical.choose (hg.2 p.2 b).1
        set w1 := Classical.choose (hg.2 p.2 b).2
        have ih0 := simTreeResistant_depth_bound g hg (k b)
          (fun i' => if i' = p.1 then some w0 else assign i')
        have ih1 := simTreeResistant_depth_bound g hg (k b)
          (fun i' => if i' = p.1 then some w1 else assign i')
        have hmin : 2 * dtLeaves (k b) ≤ dtLeaves (k false) + dtLeaves (k true) := by
          dsimp only [b]
          by_cases h : dtLeaves (k true) ≤ dtLeaves (k false)
          · simp [h]; omega
          · simp [h]; omega
        dsimp only [dtDepth, dtLeaves]
        rw [Nat.pow_succ, Nat.mul_comm _ 2]
        have hmax : 2 ^ max
            (dtDepth (simTreeResistant g hg
              (fun i' => if i' = p.1 then some (if false then w1 else w0) else assign i') (k b)))
            (dtDepth (simTreeResistant g hg
              (fun i' => if i' = p.1 then some (if true then w1 else w0) else assign i') (k b)))
            ≤ dtLeaves (k b) := by
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases le_total
            (dtDepth (simTreeResistant g hg (fun i' => if i' = p.1 then some w0 else assign i')
              (k b)))
            (dtDepth (simTreeResistant g hg (fun i' => if i' = p.1 then some w1 else assign i')
              (k b))) with hle | hle
          · rw [max_eq_right hle]; exact ih1
          · rw [max_eq_left hle]; exact ih0
        calc 2 * 2 ^ max _ _ ≤ 2 * dtLeaves (k b) := Nat.mul_le_mul_left 2 hmax
          _ ≤ dtLeaves (k false) + dtLeaves (k true) := hmin

/-- Correctness invariant for `simTreeResistant`: if `assign` is consistent with `x`, then there
exists `z : Assignment (n * m)` extending `assign` with `gⁿ(z) = x` and
`T.eval z = (simTreeResistant g hg assign T).eval x`. -/
private theorem simTreeResistant_eval_witness {n m : Nat} {α : Type}
    (g : Assignment m → Bool) (hg : IsResistant g) :
    ∀ (T : QueryDT (n * m) α) (assign : Fin n → Option (Assignment m)) (x : Assignment n),
      (∀ i wi, assign i = some wi → g wi = x i) →
      ∃ z : Assignment (n * m),
        (∀ i wi, assign i = some wi → extractBlock z i = wi) ∧
        applyGadgetVec g z = x ∧
        T.eval z = (simTreeResistant g hg assign T).eval x
  | .leaf out, assign, x, hcons => by
      classical
      let blocks : Fin n → Assignment m := fun i =>
        match assign i with
        | some wi => wi
        | none => if x i then Classical.choose hg.1.2 else Classical.choose hg.1.1
      refine ⟨assembleBlocks blocks, ?_, ?_, rfl⟩
      · intro i wi hi
        rw [extractBlock_assembleBlocks]
        simp [blocks, hi]
      · funext i
        dsimp only [applyGadgetVec]
        rw [extractBlock_assembleBlocks]
        dsimp only [blocks]
        cases h : assign i with
        | some wi => exact hcons i wi h
        | none =>
            cases hx : x i
            · simp [Classical.choose_spec hg.1.1]
            · simp [Classical.choose_spec hg.1.2]
  | .branch v k, assign, x, hcons => by
      simp only [simTreeResistant]
      set p := (blockEquiv n m).symm v with hp
      have hv : blockIdx m p.1 p.2 = v := (blockEquiv n m).apply_symm_apply v
      cases hass : assign p.1 with
      | some wi =>
          simp only [hass]
          obtain ⟨z, hze, hzg, hzt⟩ :=
            simTreeResistant_eval_witness g hg (k (wi p.2)) assign x hcons
          refine ⟨z, hze, hzg, ?_⟩
          have hzv : z v = wi p.2 := by
            have := congrFun (hze p.1 wi hass) p.2
            simpa [extractBlock, hv] using this
          dsimp only [PNP.QueryTFNP.QueryDT.eval]
          rw [hzv]
          exact hzt
      | none =>
          simp only [hass]
          set b : Bool := decide (dtLeaves (k true) ≤ dtLeaves (k false))
          set w0 := Classical.choose (hg.2 p.2 b).1
          set w1 := Classical.choose (hg.2 p.2 b).2
          let wi := if x p.1 then w1 else w0
          have hwi_j : wi p.2 = b := by
            dsimp only [wi]
            cases x p.1
            · exact (Classical.choose_spec (hg.2 p.2 b).1).1
            · exact (Classical.choose_spec (hg.2 p.2 b).2).1
          have hwi_g : g wi = x p.1 := by
            dsimp only [wi]
            cases hx : x p.1
            · exact (Classical.choose_spec (hg.2 p.2 b).1).2
            · exact (Classical.choose_spec (hg.2 p.2 b).2).2
          let assign' : Fin n → Option (Assignment m) :=
            fun i' => if i' = p.1 then some wi else assign i'
          have hcons' : ∀ i w, assign' i = some w → g w = x i := by
            intro i w hi
            dsimp only [assign'] at hi
            by_cases h : i = p.1
            · subst h
              simp only [↓reduceIte, Option.some.injEq] at hi
              rw [← hi, hwi_g]
            · simp only [h, ↓reduceIte] at hi
              exact hcons i w hi
          obtain ⟨z, hze, hzg, hzt⟩ :=
            simTreeResistant_eval_witness g hg (k b) assign' x hcons'
          refine ⟨z, ?_, hzg, ?_⟩
          · intro i w hi
            have hne : i ≠ p.1 := fun h => by rw [h, hass] at hi; cases hi
            exact hze i w (by simp [assign', hne, hi])
          · have hzp : extractBlock z p.1 = wi := hze p.1 wi (by simp [assign'])
            have hzv : z v = b := by
              have := congrFun hzp p.2
              simpa [extractBlock, hv, hwi_j] using this
            dsimp only [PNP.QueryTFNP.QueryDT.eval]
            rw [hzv]
            exact hzt

/-- **Theorem 3.2 (Proof 1 — Simulation, Search Relations):** If `g` is resistant and a decision
tree `T` of size `S = dtLeaves T` solves `R ⋄ g`, then `R` has a decision tree of depth at most
`Nat.log 2 S` (`2 ^ d ≤ S`). -/
theorem afs24_thm3_2_simulation_rel {n m : Nat} {α : Type}
    {R : Assignment n → α → Prop} {g : Assignment m → Bool} (hg : IsResistant g)
    (T : QueryDT (n * m) α) (hT : dtSolvesRel T (blockComposeRel R g)) :
    HasRelDTDepth R (Nat.log 2 (dtLeaves T)) := by
  let Q := simTreeResistant g hg (fun _ => none) T
  have h2pow : 2 ^ dtDepth Q ≤ dtLeaves T :=
    simTreeResistant_depth_bound g hg T (fun _ => none)
  have hdep : dtDepth Q ≤ Nat.log 2 (dtLeaves T) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by have := dtLeaves_pos T; omega)).mpr h2pow
  refine ⟨Q, hdep, fun x => ?_⟩
  obtain ⟨z, _, hzg, hzt⟩ := simTreeResistant_eval_witness g hg T (fun _ => none) x
    (fun _ _ h => by cases h)
  have hR := hT z
  dsimp only [blockComposeRel] at hR
  rw [hzg, hzt] at hR
  exact hR

/-- **Theorem 3.2 (Proof 1 — Simulation, Functions):** For resistant `g`,
`detDepth f ≤ Nat.log 2 (dtSize (blockCompose f g))`. -/
theorem afs24_thm3_2_simulation {n m : Nat} {α : Type}
    (f : Assignment n → α) {g : Assignment m → Bool} (hg : IsResistant g) :
    detDepth f ≤ Nat.log 2 (dtSize (blockCompose f g)) := by
  obtain ⟨T, hle, hcomp⟩ := hasDTSize_dtSize (blockCompose f g)
  have hrel := afs24_thm3_2_simulation_rel (R := fun x v => f x = v) hg T (fun z => (hcomp z).symm)
  obtain ⟨Q, hQd, hQsol⟩ := hrel
  have hfn : HasDTDepth f (Nat.log 2 (dtLeaves T)) := ⟨Q, hQd, fun x => (hQsol x).symm⟩
  exact (detDepth_le hfn).trans (Nat.log_mono_right hle)

/-! ### Proof 2 of Theorem 3.2: Random Projections -/

/-- Pick an arbitrary leaf label of a `QueryDT` (always exists since every tree has `≥ 1` leaf). -/
def dtFirstLeaf {N : Nat} {α : Type} : QueryDT N α → α
  | .leaf out => out
  | .branch _ k => dtFirstLeaf (k false)

/-- Prune redundant repeated queries along root-to-leaf paths of a `QueryDT`. -/
def pruneQueryDT {N : Nat} {α : Type} (ρ : PartialAssign N) : QueryDT N α → QueryDT N α
  | .leaf out => .leaf out
  | .branch v k =>
      match ρ v with
      | some b => pruneQueryDT ρ (k b)
      | none => .branch v fun b => pruneQueryDT (ρ.set v b) (k b)

/-- `pruneQueryDT` preserves evaluation on every input agreeing with `ρ`. -/
theorem pruneQueryDT_eval {N : Nat} {α : Type} :
    ∀ (T : QueryDT N α) (ρ : PartialAssign N) (z : Assignment N),
      ρ.agrees z → (pruneQueryDT ρ T).eval z = T.eval z
  | .leaf _, _, _, _ => rfl
  | .branch v k, ρ, z, hρ => by
      unfold pruneQueryDT
      cases h : ρ v with
      | some b =>
          have hzv : z v = b := hρ v b h
          dsimp only [PNP.QueryTFNP.QueryDT.eval]
          rw [hzv]
          exact pruneQueryDT_eval (k b) ρ z hρ
      | none =>
          dsimp only [PNP.QueryTFNP.QueryDT.eval]
          exact pruneQueryDT_eval (k (z v)) (ρ.set v (z v)) z
            (PartialAssign.agrees_set_of_agrees hρ rfl)

/-- `pruneQueryDT` never increases the leaf count. -/
theorem dtLeaves_pruneQueryDT_le {N : Nat} {α : Type} :
    ∀ (T : QueryDT N α) (ρ : PartialAssign N), dtLeaves (pruneQueryDT ρ T) ≤ dtLeaves T
  | .leaf _, _ => Nat.le_refl 1
  | .branch v k, ρ => by
      unfold pruneQueryDT
      cases ρ v with
      | some b =>
          have ih := dtLeaves_pruneQueryDT_le (k b) ρ
          dsimp only [dtLeaves]
          cases b <;> omega
      | none =>
          have ih0 := dtLeaves_pruneQueryDT_le (k false) (ρ.set v false)
          have ih1 := dtLeaves_pruneQueryDT_le (k true) (ρ.set v true)
          dsimp only [dtLeaves]
          omega

/-- Predicate that a `QueryDT` never queries a coordinate already fixed by `ρ`. -/
def DTNoRedundant {N : Nat} {α : Type} : PartialAssign N → QueryDT N α → Prop
  | _, .leaf _ => True
  | ρ, .branch v k =>
      ρ v = none ∧
        DTNoRedundant (ρ.set v false) (k false) ∧
        DTNoRedundant (ρ.set v true) (k true)

/-- `pruneQueryDT ρ T` is always non-redundant relative to `ρ`. -/
theorem pruneQueryDT_noRedundant {N : Nat} {α : Type} :
    ∀ (T : QueryDT N α) (ρ : PartialAssign N), DTNoRedundant ρ (pruneQueryDT ρ T)
  | .leaf _, _ => trivial
  | .branch v k, ρ => by
      unfold pruneQueryDT
      cases h : ρ v with
      | some b => exact pruneQueryDT_noRedundant (k b) ρ
      | none =>
          exact ⟨h, pruneQueryDT_noRedundant (k false) (ρ.set v false),
            pruneQueryDT_noRedundant (k true) (ρ.set v true)⟩

/-- List of path partial assignments at depth `D` inside a `QueryDT`. -/
def depthPaths {N : Nat} {α : Type} : Nat → PartialAssign N → QueryDT N α → List (PartialAssign N)
  | 0, ρ, _ => [ρ]
  | _ + 1, _, .leaf _ => []
  | D + 1, ρ, .branch v k =>
      depthPaths D (ρ.set v false) (k false) ++ depthPaths D (ρ.set v true) (k true)

/-- There are at most `dtLeaves T` paths at any depth `D`. -/
theorem depthPaths_length_le {N : Nat} {α : Type} :
    ∀ (D : Nat) (ρ : PartialAssign N) (T : QueryDT N α),
      (depthPaths D ρ T).length ≤ dtLeaves T
  | 0, _, T => dtLeaves_pos T
  | _ + 1, _, .leaf _ => Nat.zero_le _
  | D + 1, ρ, .branch v k => by
      simp only [depthPaths, List.length_append, dtLeaves]
      exact Nat.add_le_add (depthPaths_length_le D _ (k false))
        (depthPaths_length_le D _ (k true))

/-- Every path at depth `D` in a non-redundant tree has support size `ρ.supportCard + D`. -/
theorem depthPaths_supportCard {N : Nat} {α : Type} :
    ∀ (D : Nat) (ρ : PartialAssign N) (T : QueryDT N α),
      DTNoRedundant ρ T →
      ∀ σ ∈ depthPaths D ρ T, σ.supportCard = ρ.supportCard + D
  | 0, ρ, _, _, σ, hσ => by
      simp only [depthPaths, List.mem_singleton] at hσ
      rw [hσ, Nat.add_zero]
  | _ + 1, _, .leaf _, _, _, hσ => by simp [depthPaths] at hσ
  | D + 1, ρ, .branch v k, ⟨hv, h0, h1⟩, σ, hσ => by
      simp only [depthPaths, List.mem_append] at hσ
      rcases hσ with hσ | hσ
      · have ih := depthPaths_supportCard D (ρ.set v false) (k false) h0 σ hσ
        rw [ih, PartialAssign.supportCard_set_of_none hv]; omega
      · have ih := depthPaths_supportCard D (ρ.set v true) (k true) h1 σ hσ
        rw [ih, PartialAssign.supportCard_set_of_none hv]; omega

/-- Blockwise projection map `Assignment n → Assignment (n * m)` from per-block projections
`proj : Fin n → Bool → Assignment m`. -/
def applyBlockProj {n m : Nat} (proj : Fin n → Bool → Assignment m) (x : Assignment n) :
    Assignment (n * m) :=
  assembleBlocks (fun i => proj i (x i))

/-- Applying `g` blockwise after `applyBlockProj proj x` recovers `x` whenever each `proj i`
realizes `g (proj i b) = b`. -/
theorem applyGadgetVec_applyBlockProj {n m : Nat} {g : Assignment m → Bool}
    {proj : Fin n → Bool → Assignment m} (hproj : ∀ i b, g (proj i b) = b) (x : Assignment n) :
    applyGadgetVec g (applyBlockProj proj x) = x := by
  funext i
  dsimp only [applyGadgetVec, applyBlockProj]
  rw [extractBlock_assembleBlocks]
  exact hproj i (x i)

/-- Project a `QueryDT (n * m) α` along `proj : Fin n → Bool → Assignment m`, pruning subtrees
whose path assignment `ρ` is unreachable under `applyBlockProj proj`. -/
noncomputable def projQueryDT {n m : Nat} {α : Type}
    (proj : Fin n → Bool → Assignment m) (ρ : PartialAssign (n * m)) :
    QueryDT (n * m) α → QueryDT n α
  | .leaf out => .leaf out
  | .branch v k =>
      letI := Classical.dec
      if _hreach : ∃ x : Assignment n, ρ.agrees (applyBlockProj proj x) then
        let p := (blockEquiv n m).symm v
        let b0 := proj p.1 false p.2
        let b1 := proj p.1 true p.2
        if b0 = b1 then
          projQueryDT proj (ρ.set v b0) (k b0)
        else
          .branch p.1 fun xi =>
            let bv := proj p.1 xi p.2
            projQueryDT proj (ρ.set v bv) (k bv)
      else
        .leaf (dtFirstLeaf (k false))

/-- `projQueryDT` evaluates identically to `T` composed with `applyBlockProj proj`. -/
theorem projQueryDT_eval {n m : Nat} {α : Type}
    (proj : Fin n → Bool → Assignment m) :
    ∀ (T : QueryDT (n * m) α) (ρ : PartialAssign (n * m)) (x : Assignment n),
      ρ.agrees (applyBlockProj proj x) →
      (projQueryDT proj ρ T).eval x = T.eval (applyBlockProj proj x)
  | .leaf _, _, _, _ => rfl
  | .branch v k, ρ, x, hρ => by
      dsimp only [projQueryDT]
      have hreach : ∃ x' : Assignment n, ρ.agrees (applyBlockProj proj x') := ⟨x, hρ⟩
      simp only [hreach, ↓reduceDIte]
      set p := (blockEquiv n m).symm v
      have hval : applyBlockProj proj x v = proj p.1 (x p.1) p.2 := rfl
      split_ifs with heq
      · have hbv : applyBlockProj proj x v = proj p.1 false p.2 := by
          rw [hval]
          cases x p.1
          · rfl
          · exact heq.symm
        dsimp only [PNP.QueryTFNP.QueryDT.eval]
        rw [hbv]
        exact projQueryDT_eval proj (k (proj p.1 false p.2)) (ρ.set v (proj p.1 false p.2)) x
          (PartialAssign.agrees_set_of_agrees hρ hbv)
      · dsimp only [PNP.QueryTFNP.QueryDT.eval]
        rw [hval]
        exact projQueryDT_eval proj (k (proj p.1 (x p.1) p.2)) (ρ.set v (proj p.1 (x p.1) p.2)) x
          (PartialAssign.agrees_set_of_agrees hρ hval)

/-- If every depth-`D` path of `T` is unreachable under `applyBlockProj proj`, then
`dtDepth (projQueryDT proj ρ T) ≤ D`. -/
theorem projQueryDT_depth_le {n m : Nat} {α : Type}
    (proj : Fin n → Bool → Assignment m) :
    ∀ (D : Nat) (ρ : PartialAssign (n * m)) (T : QueryDT (n * m) α),
      (∀ σ ∈ depthPaths D ρ T, ∀ x : Assignment n, ¬ σ.agrees (applyBlockProj proj x)) →
      dtDepth (projQueryDT proj ρ T) ≤ D
  | 0, ρ, .leaf _, _ => by simp [projQueryDT, dtDepth]
  | 0, ρ, .branch v k, hkill => by
      have hρ : ¬ ∃ x : Assignment n, ρ.agrees (applyBlockProj proj x) := by
        rintro ⟨x, hx⟩
        exact hkill ρ (by simp [depthPaths]) x hx
      simp [projQueryDT, hρ, dtDepth]
  | D + 1, _, .leaf _, _ => by simp [projQueryDT, dtDepth]
  | D + 1, ρ, .branch v k, hkill => by
      dsimp only [projQueryDT]
      split_ifs with hreach heq
      · have hk0 : ∀ σ ∈ depthPaths D (ρ.set v (proj ((blockEquiv n m).symm v).1 false
            ((blockEquiv n m).symm v).2)) (k (proj ((blockEquiv n m).symm v).1 false
            ((blockEquiv n m).symm v).2)),
            ∀ x, ¬ σ.agrees (applyBlockProj proj x) := by
          intro σ hσ x
          apply hkill σ _ x
          simp only [depthPaths, List.mem_append]
          cases hbv : proj ((blockEquiv n m).symm v).1 false ((blockEquiv n m).symm v).2
          · rw [hbv] at hσ; exact Or.inl hσ
          · rw [hbv] at hσ; exact Or.inr hσ
        exact (projQueryDT_depth_le proj D _ _ hk0).trans (Nat.le_succ D)
      · dsimp only [dtDepth]
        have hsub : ∀ b : Bool,
            dtDepth (projQueryDT proj (ρ.set v (proj ((blockEquiv n m).symm v).1 b
              ((blockEquiv n m).symm v).2))
              (k (proj ((blockEquiv n m).symm v).1 b ((blockEquiv n m).symm v).2))) ≤ D := by
          intro b
          refine projQueryDT_depth_le proj D _ _ fun σ hσ x => hkill σ ?_ x
          simp only [depthPaths, List.mem_append]
          cases hbv : proj ((blockEquiv n m).symm v).1 b ((blockEquiv n m).symm v).2
          · rw [hbv] at hσ; exact Or.inl hσ
          · rw [hbv] at hσ; exact Or.inr hσ
        exact Nat.succ_le_succ (max_le (hsub false) (hsub true))
      · simp [dtDepth]

/-- Projection for a resistant gadget fixing coordinate `j` to bit `b`. -/
noncomputable def resistantProjJB {m : Nat} {g : Assignment m → Bool} (hg : IsResistant g)
    (j : Fin m) (b : Bool) : Bool → Assignment m :=
  nonConstProj (Classical.choose (hg.2 j b).1) (Classical.choose (hg.2 j b).2)

/-- Per-block projection indexed by `Fin (2 * m)` for a resistant gadget `g`: index `c = 2 * j + b`
fixes coordinate `j` to bit `b` and satisfies `g (resistantBlockProj hg c x) = x`. -/
noncomputable def resistantBlockProj {m : Nat} {g : Assignment m → Bool} (hg : IsResistant g)
    (c : Fin (2 * m)) : Bool → Assignment m :=
  resistantProjJB hg ⟨c.val / 2, by omega⟩ (decide (c.val % 2 = 1))

/-- `resistantBlockProj` realizes `g (resistantBlockProj hg c x) = x`. -/
theorem eval_resistantBlockProj {m : Nat} {g : Assignment m → Bool} (hg : IsResistant g)
    (c : Fin (2 * m)) (x : Bool) : g (resistantBlockProj hg c x) = x := by
  dsimp only [resistantBlockProj, resistantProjJB]
  exact eval_nonConstProj
    (Classical.choose_spec (hg.2 ⟨c.val / 2, by omega⟩ (decide (c.val % 2 = 1))).1).2
    (Classical.choose_spec (hg.2 ⟨c.val / 2, by omega⟩ (decide (c.val % 2 = 1))).2).2 x

/-- Index in `Fin (2 * m)` corresponding to fixing coordinate `j : Fin m` to bit `b : Bool`. -/
def coordBitCode {m : Nat} (j : Fin m) (b : Bool) : Fin (2 * m) :=
  ⟨2 * j.val + if b then 1 else 0, by cases b <;> dsimp <;> omega⟩

/-- At `c = coordBitCode j b`, `resistantBlockProj hg c x j = b` for every `x`. -/
theorem resistantBlockProj_coordBitCode {m : Nat} {g : Assignment m → Bool} (hg : IsResistant g)
    (j : Fin m) (b : Bool) (x : Bool) :
    resistantBlockProj hg (coordBitCode j b) x j = b := by
  have hj : (⟨(coordBitCode j b).val / 2, by omega⟩ : Fin m) = j := by
    apply Fin.ext; dsimp only [coordBitCode]; cases b <;> dsimp <;> omega
  have hmod : decide ((coordBitCode j b).val % 2 = 1) = b := by
    dsimp only [coordBitCode]; cases b <;> simp
  dsimp only [resistantBlockProj]
  rw [hj, hmod]
  dsimp only [resistantProjJB]
  exact nonConstProj_fixed
    (Classical.choose_spec (hg.2 j b).1).1 (Classical.choose_spec (hg.2 j b).2).1 x

/-- **Theorem 3.2 (Proof 2 — Random Projections, Search Relations):** For resistant `g` on `m`
bits and a decision tree `T` of size `S = dtLeaves T` solving `R ⋄ g`, random blockwise
projections yield a decision tree for `R` of depth at most `m * (2 * m) * (Nat.log 2 S + 1)`. -/
theorem afs24_thm3_2_random_proj_rel {n m : Nat} {α : Type}
    {R : Assignment n → α → Prop} {g : Assignment m → Bool} (hg : IsResistant g)
    (T : QueryDT (n * m) α) (hT : dtSolvesRel T (blockComposeRel R g)) :
    HasRelDTDepth R (m * (2 * m) * (Nat.log 2 (dtLeaves T) + 1)) := by
  classical
  have hm : 0 < m := hg.pos_arity
  let T0 := pruneQueryDT (PartialAssign.empty (n * m)) T
  have hT0_leaves : dtLeaves T0 ≤ dtLeaves T := dtLeaves_pruneQueryDT_le T _
  have hT0_nr : DTNoRedundant (PartialAssign.empty (n * m)) T0 := pruneQueryDT_noRedundant T _
  have hT0_sol : dtSolvesRel T0 (blockComposeRel R g) := fun z => by
    rw [pruneQueryDT_eval T _ z (PartialAssign.agrees_empty z)]
    exact hT z
  let M := 2 * m
  have hM2 : 2 ≤ M := by omega
  let r := M * (Nat.log 2 (dtLeaves T) + 1)
  let D := m * r
  let bad := depthPaths D (PartialAssign.empty (n * m)) T0
  let survives : PartialAssign (n * m) → (Fin n → Fin M) → Prop :=
    fun σ ω => ∃ x : Assignment n, σ.agrees (applyBlockProj (fun i => resistantBlockProj hg (ω i)) x)
  let forbid : PartialAssign (n * m) → Fin n → Fin M := fun σ i =>
    if h : ∃ j : Fin m, (σ (blockIdx m i j)).isSome then
      let j := Classical.choose h
      let val := (σ (blockIdx m i j)).get (Classical.choose_spec h)
      coordBitCode j (!val)
    else ⟨0, by omega⟩
  have hkill : ∀ σ ∈ bad, r ≤ σ.touchedBlocks.card ∧
      ∀ ω, survives σ ω → ∀ i ∈ σ.touchedBlocks, ω i ≠ forbid σ i := by
    intro σ hσ
    constructor
    · have hsc : σ.supportCard = D := by
        have := depthPaths_supportCard D (PartialAssign.empty (n * m)) T0 hT0_nr σ hσ
        have hem : (PartialAssign.empty (n * m)).supportCard = 0 := by
          simp [PartialAssign.supportCard, PartialAssign.support, PartialAssign.empty]
        omega
      have hle := σ.supportCard_le_touchedBlocks_mul
      rw [hsc] at hle
      have hle' : r * m ≤ σ.touchedBlocks.card * m := by
        simpa [D, Nat.mul_comm] using hle
      exact Nat.le_of_mul_le_mul_right hle' hm
    · intro ω ⟨x, hx⟩ i hi heq
      have hex : ∃ j : Fin m, (σ (blockIdx m i j)).isSome := (Finset.mem_filter.mp hi).2
      dsimp only [forbid] at heq
      simp only [hex, ↓reduceDIte] at heq
      let j := Classical.choose hex
      let hj := Classical.choose_spec hex
      let val := (σ (blockIdx m i j)).get hj
      have hσ_eq : σ (blockIdx m i j) = some val := (Option.some_get hj).symm
      have hag := hx (blockIdx m i j) val hσ_eq
      have hproj_val : applyBlockProj (fun i' => resistantBlockProj hg (ω i')) x (blockIdx m i j) =
          !val := by
        change extractBlock (applyBlockProj (fun i' => resistantBlockProj hg (ω i')) x) i j = !val
        rw [applyBlockProj, extractBlock_assembleBlocks, heq]
        exact resistantBlockProj_coordBitCode hg j (!val) (x i)
      rw [hproj_val] at hag
      cases val <;> simp at hag
  have hcnt : bad.length * (M - 1) ^ r < M ^ r := by
    have hbl : bad.length ≤ dtLeaves T := (depthPaths_length_le D _ T0).trans hT0_leaves
    have hlt := card_mul_pred_pow_lt_pow hM2 (dtLeaves_pos T)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hbl) hlt
  obtain ⟨ω, hω⟩ := exists_killing_choice (by omega : 1 ≤ M) bad survives
    PartialAssign.touchedBlocks forbid hkill hcnt
  let proj : Fin n → Bool → Assignment m := fun i => resistantBlockProj hg (ω i)
  refine ⟨projQueryDT proj (PartialAssign.empty (n * m)) T0, ?_, fun x => ?_⟩
  · have hdep := projQueryDT_depth_le proj D (PartialAssign.empty (n * m)) T0
      fun σ hσ x hx => hω σ hσ ⟨x, hx⟩
    simpa [D, r, M, Nat.mul_assoc] using hdep
  · rw [projQueryDT_eval proj T0 _ x (PartialAssign.agrees_empty _)]
    have hsol := hT0_sol (applyBlockProj proj x)
    dsimp only [blockComposeRel] at hsol
    rw [applyGadgetVec_applyBlockProj (fun i b => eval_resistantBlockProj hg (ω i) b)] at hsol
    exact hsol

/-- **Theorem 3.2 (Proof 2 — Random Projections, Functions):** For resistant `g` on `m` bits,
`detDepth f ≤ m * (2 * m) * (Nat.log 2 (dtSize (blockCompose f g)) + 1)`. -/
theorem afs24_thm3_2_random_proj {n m : Nat} {α : Type}
    (f : Assignment n → α) {g : Assignment m → Bool} (hg : IsResistant g) :
    detDepth f ≤ m * (2 * m) * (Nat.log 2 (dtSize (blockCompose f g)) + 1) := by
  obtain ⟨T, hle, hcomp⟩ := hasDTSize_dtSize (blockCompose f g)
  have hrel := afs24_thm3_2_random_proj_rel (R := fun x v => f x = v) hg T (fun z => (hcomp z).symm)
  obtain ⟨Q, hQd, hQsol⟩ := hrel
  have hfn : HasDTDepth f (m * (2 * m) * (Nat.log 2 (dtLeaves T) + 1)) :=
    ⟨Q, hQd, fun x => (hQsol x).symm⟩
  exact (detDepth_le hfn).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hle) 1))

end ResistantGadgets

/-! ## Section 4: Weakly Resistant Gadgets and Decision-Tree Dichotomy (Sec 3.2–3.3) -/

section WeaklyResistantAndDichotomy

/-- Predicate that `α : PartialAssign m` is a certificate for gadget `g` (fixes `g` to a constant). -/
def IsGadgetCert {m : Nat} (g : Assignment m → Bool) (α : PartialAssign m) : Prop :=
  ∃ val : Bool, ∀ w : Assignment m, α.agrees w → g w = val

/-- **Definition 3.3 (Weakly Resistant Gadget):** For every certificate `α` of `g`, there exists
a conflicting single-variable substitution `y_j = b` (`α j = some (!b)`) that does not make `g`
constant. Note that constant gadgets fail automatically on the empty certificate `α = ∅`. -/
def IsWeaklyResistant {m : Nat} (g : Assignment m → Bool) : Prop :=
  ∀ α : PartialAssign m, IsGadgetCert g α →
    ∃ (j : Fin m) (b : Bool),
      α j = some (!b) ∧
      (∃ w, w j = b ∧ g w = false) ∧
      (∃ w, w j = b ∧ g w = true)

/-- Every weakly resistant gadget is non-constant (since empty `α` would otherwise certify `g`). -/
theorem IsWeaklyResistant.isNonConst {m : Nat} {g : Assignment m → Bool}
    (hg : IsWeaklyResistant g) : IsNonConst g := by
  rcases isConst_or_isNonConst g with ⟨val, hval⟩ | hnc
  · obtain ⟨j, b, hα, _⟩ := hg (PartialAssign.empty m) ⟨val, fun w _ => hval w⟩
    simp [PartialAssign.empty] at hα
  · exact hnc

/-- Every resistant gadget is weakly resistant. -/
theorem IsResistant.toWeaklyResistant {m : Nat} {g : Assignment m → Bool}
    (hg : IsResistant g) : IsWeaklyResistant g := by
  intro α ⟨val, hval⟩
  -- Since `g` is non-constant, `α` must assign at least one coordinate.
  have hex : ∃ j : Fin m, ∃ c : Bool, α j = some c := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ w, α.agrees w := fun w j c hj => by exact absurd hj (hnone j c)
    obtain ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩⟩ := hg.1
    have e0 := hval w0 (h0 w0)
    have e1 := hval w1 (h0 w1)
    rw [hw0] at e0
    rw [hw1] at e1
    rw [← e0] at e1
    cases e1
  obtain ⟨j, c, hjc⟩ := hex
  refine ⟨j, !c, by simpa using hjc, hg.2 j (!c)⟩

/-- The gadget `h(x, y, z) = x ∨ (y ∧ z)` from Section 3.2. -/
def xOrYAndZ : Assignment 3 → Bool :=
  fun w => w ⟨0, by decide⟩ || (w ⟨1, by decide⟩ && w ⟨2, by decide⟩)

/-- **Section 3.2 Example:** `x ∨ (y ∧ z)` is weakly resistant yet NOT resistant. -/
theorem afs24_example_x_or_y_and_z_weaklyResistant_not_resistant :
    IsWeaklyResistant xOrYAndZ ∧ ¬ IsResistant xOrYAndZ := by
  constructor
  · intro α ⟨val, hval⟩
    cases val
    · have h12 : α ⟨1, by decide⟩ = some false ∨ α ⟨2, by decide⟩ = some false := by
        by_contra h; push Not at h
        have hag : α.agrees (fun j => decide (j.val ≠ 0)) := by
          intro j b hjb; fin_cases j
          · cases b
            · rfl
            · let u : Assignment 3 := fun i => (α i).getD false
              have hu : α.agrees u := fun i c hic => by simp [u, hic]
              have hres := hval u hu
              have hjb' : α ⟨0, by decide⟩ = some true := hjb
              have hu0 : u ⟨0, by decide⟩ = true := by
                change (α ⟨0, by decide⟩).getD false = true; rw [hjb']; rfl
              dsimp only [xOrYAndZ] at hres; rw [hu0] at hres; simp at hres
          · cases b
            · exact absurd hjb h.1
            · rfl
          · cases b
            · exact absurd hjb h.2
            · rfl
        have := hval (fun j => decide (j.val ≠ 0)) hag; simp [xOrYAndZ] at this
      rcases h12 with h1 | h2
      · exact ⟨⟨1, by decide⟩, true, by simpa using h1,
          ⟨fun j => decide (j.val = 1), by decide, by decide⟩,
          ⟨fun _ => true, by decide, by decide⟩⟩
      · exact ⟨⟨2, by decide⟩, true, by simpa using h2,
          ⟨fun j => decide (j.val = 2), by decide, by decide⟩,
          ⟨fun _ => true, by decide, by decide⟩⟩
    · by_cases h0 : α ⟨0, by decide⟩ = some true
      · exact ⟨⟨0, by decide⟩, false, by simpa using h0,
          ⟨fun _ => false, by decide, by decide⟩,
          ⟨fun j => decide (j.val ≠ 0), by decide, by decide⟩⟩
      · have h1 : α ⟨1, by decide⟩ = some true := by
          by_contra h1
          have hag : α.agrees (fun j => decide (j.val = 2)) := by
            intro j b hjb; fin_cases j
            · cases b
              · rfl
              · exact absurd hjb h0
            · cases b
              · rfl
              · exact absurd hjb h1
            · cases b
              · let u : Assignment 3 := fun i => (α i).getD false
                have hu : α.agrees u := fun i c hic => by simp [u, hic]
                have hu0 : u ⟨0, by decide⟩ = false := by
                  dsimp only [u]
                  cases hα0 : α ⟨0, by decide⟩ with
                  | none => rfl
                  | some c => cases c <;> simp_all
                have hjb' : α ⟨2, by decide⟩ = some false := hjb
                have hu2 : u ⟨2, by decide⟩ = false := by
                  change (α ⟨2, by decide⟩).getD false = false; rw [hjb']; rfl
                have hres := hval u hu
                dsimp only [xOrYAndZ] at hres; rw [hu0, hu2] at hres; simp at hres
              · rfl
          have := hval (fun j => decide (j.val = 2)) hag; simp [xOrYAndZ] at this
        exact ⟨⟨1, by decide⟩, false, by simpa using h1,
          ⟨fun _ => false, by decide, by decide⟩,
          ⟨fun j => decide (j.val = 0), by decide, by decide⟩⟩
  · intro hres
    obtain ⟨⟨w, hw0, hwf⟩, _⟩ := hres.2 ⟨0, by decide⟩ true
    dsimp only [xOrYAndZ] at hwf; rw [hw0] at hwf; simp at hwf

/-- **Section 3.2 Example:** Binary `OR` is NOT weakly resistant (certificate `y₀ = y₁ = 0`). -/
theorem afs24_example_or2_not_weaklyResistant : ¬ IsWeaklyResistant or2Gadget := by
  intro hg
  have hcert : IsGadgetCert or2Gadget (fun _ => some false) := by
    refine ⟨false, fun w hw => ?_⟩
    have h0 := hw ⟨0, by decide⟩ false rfl
    have h1 := hw ⟨1, by decide⟩ false rfl
    dsimp only [or2Gadget]; rw [h0, h1]; rfl
  obtain ⟨j, b, hα, ⟨w, hwj, hwf⟩, _⟩ := hg (fun _ => some false) hcert
  have hb : b = true := by
    cases b
    · simp at hα
    · rfl
  subst hb
  dsimp only [or2Gadget] at hwf
  fin_cases j
  · rw [hwj] at hwf; simp at hwf
  · rw [hwj] at hwf; simp at hwf

/-- Number of partial-assignment certificates of `g` (bounded by `3 ^ m`). -/
noncomputable def gadgetCertCount {m : Nat} (g : Assignment m → Bool) : Nat := by
  classical
  exact (Finset.univ.filter fun α : PartialAssign m => IsGadgetCert g α).card

/-- Every weakly resistant gadget has at least `2` certificates (full inputs for `false` and `true`). -/
theorem two_le_gadgetCertCount {m : Nat} {g : Assignment m → Bool} (hg : IsWeaklyResistant g) :
    2 ≤ gadgetCertCount g := by
  classical
  obtain ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩⟩ := hg.isNonConst
  let α0 : PartialAssign m := fun j => some (w0 j)
  let α1 : PartialAssign m := fun j => some (w1 j)
  have h0 : IsGadgetCert g α0 := ⟨false, fun w hw => by
    have heq : w = w0 := funext fun j => hw j (w0 j) rfl
    rw [heq, hw0]⟩
  have h1 : IsGadgetCert g α1 := ⟨true, fun w hw => by
    have heq : w = w1 := funext fun j => hw j (w1 j) rfl
    rw [heq, hw1]⟩
  have hne : α0 ≠ α1 := by
    intro h
    have heq : w0 = w1 := funext fun j => Option.some.inj (congrFun h j)
    rw [heq, hw1] at hw0
    cases hw0
  have hsub : ({α0, α1} : Finset (PartialAssign m)) ⊆
      Finset.univ.filter fun α => IsGadgetCert g α := by
    intro α hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hα with rfl | rfl <;> assumption
  calc 2 = ({α0, α1} : Finset (PartialAssign m)).card := (Finset.card_pair hne).symm
    _ ≤ gadgetCertCount g := Finset.card_le_card hsub

/-- `gadgetCertCount g ≤ 3 ^ m`. -/
theorem gadgetCertCount_le_three_pow {m : Nat} (g : Assignment m → Bool) :
    gadgetCertCount g ≤ 3 ^ m := by
  classical
  calc gadgetCertCount g ≤ Fintype.card (PartialAssign m) := Finset.card_le_univ _
    _ = 3 ^ m := by
        rw [Fintype.card_fun, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]

/-- List of all root-to-leaf path assignments of a `QueryDT`. -/
def leafPaths {N : Nat} {α : Type} : PartialAssign N → QueryDT N α → List (PartialAssign N × α)
  | ρ, .leaf out => [(ρ, out)]
  | ρ, .branch v k =>
      leafPaths (ρ.set v false) (k false) ++ leafPaths (ρ.set v true) (k true)

/-- The number of entries in `leafPaths ρ T` equals `dtLeaves T`. -/
theorem leafPaths_length {N : Nat} {α : Type} :
    ∀ (ρ : PartialAssign N) (T : QueryDT N α), (leafPaths ρ T).length = dtLeaves T
  | _, .leaf _ => rfl
  | ρ, .branch v k => by
      simp only [leafPaths, List.length_append, dtLeaves]
      rw [leafPaths_length _ (k false), leafPaths_length _ (k true)]

/-- Every leaf path of a non-redundant tree extends its prefix partial assignment `ρ`. -/
theorem leafPaths_extends_of_noRedundant {N : Nat} {α : Type} :
    ∀ (T : QueryDT N α) (ρ : PartialAssign N), DTNoRedundant ρ T →
      ∀ σ out, (σ, out) ∈ leafPaths ρ T → ∀ u b, ρ u = some b → σ u = some b
  | .leaf _, ρ, _, σ, _, hmem, u, b, hu => by
      simp only [leafPaths, List.mem_singleton, Prod.mk.injEq] at hmem
      rw [hmem.1]; exact hu
  | .branch v k, ρ, ⟨hv, h0, h1⟩, σ, out, hmem, u, b, hu => by
      have huv : u ≠ v := fun h => by rw [h, hv] at hu; cases hu
      simp only [leafPaths, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact leafPaths_extends_of_noRedundant (k false) (ρ.set v false) h0 σ out hmem u b
          (by simp [PartialAssign.set, huv, hu])
      · exact leafPaths_extends_of_noRedundant (k true) (ρ.set v true) h1 σ out hmem u b
          (by simp [PartialAssign.set, huv, hu])

/-- Every input `z` agreeing with `ρ` reaches a leaf `(σ, T.eval z) ∈ leafPaths ρ T` with
`σ.agrees z` and every `z'` agreeing with `σ` evaluates `T.eval z' = T.eval z`. -/
theorem exists_leafPath_of_agrees {N : Nat} {α : Type} :
    ∀ (T : QueryDT N α) (ρ : PartialAssign N), DTNoRedundant ρ T →
      ∀ z : Assignment N, ρ.agrees z →
        ∃ σ, (σ, T.eval z) ∈ leafPaths ρ T ∧ σ.agrees z ∧
          ∀ z', σ.agrees z' → T.eval z' = T.eval z
  | .leaf out, ρ, _, z, hρ =>
      ⟨ρ, by simp [leafPaths, PNP.QueryTFNP.QueryDT.eval], hρ, fun _ _ => rfl⟩
  | .branch v k, ρ, ⟨hv, h0, h1⟩, z, hρ => by
      have hnr : DTNoRedundant (ρ.set v (z v)) (k (z v)) := by
        cases hzv : z v
        · simpa [hzv] using h0
        · simpa [hzv] using h1
      obtain ⟨σ, hmem, hσz, hσeq⟩ :=
        exists_leafPath_of_agrees (k (z v)) (ρ.set v (z v)) hnr z
          (PartialAssign.agrees_set_of_agrees hρ rfl)
      have hmem' : (σ, (k (z v)).eval z) ∈ leafPaths ρ (.branch v k) := by
        simp only [leafPaths, List.mem_append]
        cases hzv : z v
        · rw [hzv] at hmem; exact Or.inl hmem
        · rw [hzv] at hmem; exact Or.inr hmem
      have hσv : σ v = some (z v) :=
        leafPaths_extends_of_noRedundant (k (z v)) (ρ.set v (z v)) hnr σ _ hmem v (z v)
          (by simp [PartialAssign.set])
      refine ⟨σ, hmem', hσz, fun z' hz' => ?_⟩
      dsimp only [PNP.QueryTFNP.QueryDT.eval]
      rw [hz' v (z v) hσv]
      exact hσeq z' hz'

/-- Set of blocks `i : Fin n` on which `σ : PartialAssign (n * m)` forms a certificate of `g`. -/
noncomputable def certBlocks {n m : Nat} (g : Assignment m → Bool) (σ : PartialAssign (n * m)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => IsGadgetCert g (σ.block i)

/-- **Core Weakly-Resistant Certificate Extraction (`weaklyResistant_cert_of_cover`):**
Given a list `leaves` of leaf assignments `(σ, out)` covering all inputs of `R ⋄ g` (soundness:
every `z` agreeing with `σ` satisfies `R (gⁿ z) out`), weak resistance of `g` yields
`HasRelCertBound R (M * (Nat.log 2 leaves.length + 1))` where `M = gadgetCertCount g`. -/
theorem weaklyResistant_cert_of_cover {n m : Nat} {α : Type}
    {R : Assignment n → α → Prop} {g : Assignment m → Bool} (hg : IsWeaklyResistant g)
    (leaves : List (PartialAssign (n * m) × α)) (hlen : 1 ≤ leaves.length)
    (hcover : ∀ z : Assignment (n * m), ∃ pr ∈ leaves, pr.1.agrees z)
    (hsound : ∀ pr ∈ leaves, ∀ z : Assignment (n * m),
      pr.1.agrees z → R (applyGadgetVec g z) pr.2) :
    HasRelCertBound R (gadgetCertCount g * (Nat.log 2 leaves.length + 1)) := by
  classical
  let certsFinset : Finset (PartialAssign m) := Finset.univ.filter fun α => IsGadgetCert g α
  let M := gadgetCertCount g
  have hMcard : certsFinset.card = M := rfl
  have hM2 : 2 ≤ M := two_le_gadgetCertCount hg
  let eCert : Fin M ≃ {α : PartialAssign m // α ∈ certsFinset} :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hMcard])).symm
  let blockProj : Fin M → Bool → Assignment m := fun c =>
    let hspec := Classical.choose_spec (Classical.choose_spec (hg (eCert c).1
      (Finset.mem_filter.mp (eCert c).2).2))
    nonConstProj (Classical.choose hspec.2.1) (Classical.choose hspec.2.2)
  have hblockProj_eval : ∀ c x, g (blockProj c x) = x := fun c x => by
    dsimp only [blockProj]
    exact eval_nonConstProj
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hg (eCert c).1 (Finset.mem_filter.mp (eCert c).2).2))).2.1).2
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hg (eCert c).1 (Finset.mem_filter.mp (eCert c).2).2))).2.2).2 x
  have hblockProj_kills : ∀ (c : Fin M) (x : Bool), ¬ (eCert c).1.agrees (blockProj c x) := by
    intro c x hag
    let hwr := hg (eCert c).1 (Finset.mem_filter.mp (eCert c).2).2
    let b := Classical.choose (Classical.choose_spec hwr)
    let hspec := Classical.choose_spec (Classical.choose_spec hwr)
    have hfix : blockProj c x (Classical.choose hwr) = b :=
      nonConstProj_fixed (Classical.choose_spec hspec.2.1).1 (Classical.choose_spec hspec.2.2).1 x
    have hneed := hag (Classical.choose hwr) (!b) hspec.1
    rw [hfix] at hneed; cases b <;> simp at hneed
  let D := M * (Nat.log 2 leaves.length + 1)
  let bad := leaves.filter fun pr => decide (D ≤ (certBlocks g pr.1).card)
  let survives : (PartialAssign (n * m) × α) → (Fin n → Fin M) → Prop :=
    fun pr ω => ∃ x : Assignment n, pr.1.agrees (applyBlockProj (fun i => blockProj (ω i)) x)
  let forbid : (PartialAssign (n * m) × α) → Fin n → Fin M := fun pr i =>
    if h : IsGadgetCert g (pr.1.block i) then
      eCert.symm ⟨pr.1.block i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    else ⟨0, by omega⟩
  have hkill : ∀ pr ∈ bad, D ≤ (certBlocks g pr.1).card ∧
      ∀ ω, survives pr ω → ∀ i ∈ certBlocks g pr.1, ω i ≠ forbid pr i := by
    intro pr hpr
    refine ⟨of_decide_eq_true (List.mem_filter.mp hpr).2, fun ω ⟨x, hx⟩ i hi heq => ?_⟩
    have hcert_i : IsGadgetCert g (pr.1.block i) := (Finset.mem_filter.mp hi).2
    dsimp only [forbid] at heq; simp only [hcert_i, ↓reduceDIte] at heq
    have hblk : (pr.1.block i).agrees (blockProj (ω i) (x i)) := fun j b hjb => by
      have h1 : extractBlock (applyBlockProj (fun i' => blockProj (ω i')) x) i j = b :=
        hx (blockIdx m i j) b hjb
      rwa [applyBlockProj, extractBlock_assembleBlocks] at h1
    rw [heq] at hblk
    have hkill' := hblockProj_kills
      (eCert.symm ⟨pr.1.block i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcert_i⟩⟩) (x i)
    simp only [Equiv.apply_symm_apply] at hkill'; exact hkill' hblk
  have hcnt : bad.length * (M - 1) ^ D < M ^ D :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (List.length_filter_le _ _))
      (card_mul_pred_pow_lt_pow hM2 hlen)
  obtain ⟨ω, hω⟩ := exists_killing_choice (by omega : 1 ≤ M) bad survives
    (fun pr => certBlocks g pr.1) forbid hkill hcnt
  intro x
  let z0 := applyBlockProj (fun i => blockProj (ω i)) x
  obtain ⟨pr, hpr_mem, hpr_ag⟩ := hcover z0
  have hcard_lt : (certBlocks g pr.1).card < D := by
    by_contra hge
    exact hω pr (List.mem_filter.mpr ⟨hpr_mem, decide_eq_true (by omega)⟩) ⟨x, hpr_ag⟩
  refine ⟨pr.2, certBlocks g pr.1, ?_, Nat.le_of_lt hcard_lt⟩
  intro x' hx'
  have hblk_ex : ∀ i : Fin n, ∃ wi : Assignment m, (pr.1.block i).agrees wi ∧ g wi = x' i := by
    intro i; by_cases hi : i ∈ certBlocks g pr.1
    · refine ⟨blockProj (ω i) (x i), fun j b hjb => ?_, by rw [hblockProj_eval, hx' i hi]⟩
      have h1 : extractBlock z0 i j = b := hpr_ag (blockIdx m i j) b hjb
      rwa [show z0 = applyBlockProj (fun i' => blockProj (ω i')) x from rfl,
        applyBlockProj, extractBlock_assembleBlocks] at h1
    · have hnotcert : ¬ IsGadgetCert g (pr.1.block i) := fun hc =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      by_contra hnone; push Not at hnone
      apply hnotcert; refine ⟨!(x' i), fun w hw => ?_⟩
      have hne := hnone w hw; cases hgw : g w <;> cases hx'i : x' i <;> simp_all
  choose blocks hblocks_ag hblocks_g using hblk_ex
  let z' := assembleBlocks blocks
  have hz'_ag : pr.1.agrees z' := fun v b hv => by
    let p := (blockEquiv n m).symm v
    have hp : blockIdx m p.1 p.2 = v := (blockEquiv n m).apply_symm_apply v
    simpa [z', assembleBlocks, p] using hblocks_ag p.1 p.2 b (by simpa [PartialAssign.block, hp] using hv)
  have hz'_g : applyGadgetVec g z' = x' := funext fun i => by
    dsimp only [applyGadgetVec, z']; rw [extractBlock_assembleBlocks]; exact hblocks_g i
  have hR := hsound pr hpr_mem z' hz'_ag; rwa [hz'_g] at hR

/-- **Theorem 3.4 (Search Relations):** If `g` is weakly resistant and a decision tree `T` of size
`S = dtLeaves T` solves `R ⋄ g`, then `C(R) ≤ gadgetCertCount g * (Nat.log 2 S + 1)`. -/
theorem afs24_thm3_4_weaklyResistant_cert_lb_rel {n m : Nat} {α : Type}
    {R : Assignment n → α → Prop} {g : Assignment m → Bool} (hg : IsWeaklyResistant g)
    (T : QueryDT (n * m) α) (hT : dtSolvesRel T (blockComposeRel R g)) :
    HasRelCertBound R (gadgetCertCount g * (Nat.log 2 (dtLeaves T) + 1)) := by
  let T0 := pruneQueryDT (PartialAssign.empty (n * m)) T
  have hT0_nr : DTNoRedundant (PartialAssign.empty (n * m)) T0 := pruneQueryDT_noRedundant T _
  have hT0_leaves : dtLeaves T0 ≤ dtLeaves T := dtLeaves_pruneQueryDT_le T _
  let leaves := leafPaths (PartialAssign.empty (n * m)) T0
  have hlen : leaves.length = dtLeaves T0 := leafPaths_length _ T0
  have hrel := weaklyResistant_cert_of_cover (R := R) hg leaves
    (by rw [hlen]; exact dtLeaves_pos T0)
    (fun z => by
      obtain ⟨σ, hmem, hσz, _⟩ :=
        exists_leafPath_of_agrees T0 _ hT0_nr z (PartialAssign.agrees_empty z)
      exact ⟨(σ, T0.eval z), hmem, hσz⟩)
    (fun pr hpr z hz => by
      have heval : ∀ (T' : QueryDT (n * m) α) (ρ' : PartialAssign (n * m)),
          DTNoRedundant ρ' T' → ∀ pr' ∈ leafPaths ρ' T', pr'.1.agrees z → T'.eval z = pr'.2 := by
        intro T'
        induction T' with
        | leaf out =>
            intro ρ' _ pr' hmem' _
            simp only [leafPaths, List.mem_singleton] at hmem'
            rw [hmem']; rfl
        | branch v k ih =>
            intro ρ' hnr' pr' hmem' hz'
            obtain ⟨_, h0, h1⟩ := hnr'
            simp only [leafPaths, List.mem_append] at hmem'
            rcases hmem' with hmem' | hmem'
            · have hv0 : pr'.1 v = some false :=
                leafPaths_extends_of_noRedundant (k false) (ρ'.set v false) h0 pr'.1 pr'.2 hmem'
                  v false (by simp [PartialAssign.set])
              have hzv : z v = false := hz' v false hv0
              dsimp only [PNP.QueryTFNP.QueryDT.eval]
              rw [hzv]
              exact ih false (ρ'.set v false) h0 pr' hmem' hz'
            · have hv1 : pr'.1 v = some true :=
                leafPaths_extends_of_noRedundant (k true) (ρ'.set v true) h1 pr'.1 pr'.2 hmem'
                  v true (by simp [PartialAssign.set])
              have hzv : z v = true := hz' v true hv1
              dsimp only [PNP.QueryTFNP.QueryDT.eval]
              rw [hzv]
              exact ih true (ρ'.set v true) h1 pr' hmem' hz'
      have hTeq : T.eval z = pr.2 := by
        rw [← pruneQueryDT_eval T (PartialAssign.empty (n * m)) z (PartialAssign.agrees_empty z)]
        exact heval T0 _ hT0_nr pr hpr hz
      rw [← hTeq]
      exact hT z)
  intro x
  obtain ⟨v, U, hU, hcard⟩ := hrel x
  refine ⟨v, U, hU, hcard.trans ?_⟩
  rw [hlen]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hT0_leaves) 1)

/-- **Theorem 3.4 (Functions):** For every weakly resistant gadget `g` and every Boolean function
`f`, `C(f) ≤ gadgetCertCount g * (Nat.log 2 (dtSize (blockCompose f g)) + 1)`. -/
theorem afs24_thm3_4_weaklyResistant_cert_lb {n m : Nat}
    (f : Assignment n → Bool) {g : Assignment m → Bool} (hg : IsWeaklyResistant g) :
    cert f ≤ gadgetCertCount g * (Nat.log 2 (dtSize (blockCompose f g)) + 1) := by
  obtain ⟨T, hle, hcomp⟩ := hasDTSize_dtSize (blockCompose f g)
  have hrel := afs24_thm3_4_weaklyResistant_cert_lb_rel (R := fun x v => f x = v) hg T
    (fun z => (hcomp z).symm)
  have hcb : HasCertBound f (gadgetCertCount g * (Nat.log 2 (dtLeaves T) + 1)) :=
    (hasRelCertBound_fn_iff f _).mp hrel
  exact (cert_le hcb).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hle) 1))

/-- **Corollary 3.5:** For every weakly resistant gadget `g` and every total Boolean function `f`,
`DT(f) ≤ (gadgetCertCount g * (Nat.log 2 (dtSize (blockCompose f g)) + 1))²`, i.e.,
`log DTSize(f ⋄ g) = Ω_g(√DT(f))`. -/
theorem afs24_cor3_5_weaklyResistant_dtDepth_lb {n m : Nat}
    (f : Assignment n → Bool) {g : Assignment m → Bool} (hg : IsWeaklyResistant g) :
    detDepth f ≤ (gadgetCertCount g * (Nat.log 2 (dtSize (blockCompose f g)) + 1)) ^ 2 := by
  calc detDepth f ≤ cert f ^ 2 := detDepth_le_cert_sq f
    _ ≤ (gadgetCertCount g * (Nat.log 2 (dtSize (blockCompose f g)) + 1)) ^ 2 :=
        Nat.pow_le_pow_left (afs24_thm3_4_weaklyResistant_cert_lb f hg) 2

/-- A gadget `g` is a (possibly empty) conjunction of literals. -/
def IsLiteralConj {m : Nat} (g : Assignment m → Bool) : Prop :=
  ∃ (S : Finset (Fin m)) (b : Fin m → Bool), ∀ w, g w = true ↔ ∀ j ∈ S, w j = b j

/-- A gadget `g` is a (possibly empty) disjunction of literals. -/
def IsLiteralDisj {m : Nat} (g : Assignment m → Bool) : Prop :=
  ∃ (S : Finset (Fin m)) (b : Fin m → Bool), ∀ w, g w = true ↔ ∃ j ∈ S, w j = b j

/-- **Lemma 3.8 (Gadget Classification):** Every Boolean gadget `g : Assignment m → Bool` is
either a (possibly empty) conjunction or disjunction of literals, or weakly resistant. -/
theorem afs24_lemma3_8_gadget_dichotomy {m : Nat} (g : Assignment m → Bool) :
    (IsLiteralConj g ∨ IsLiteralDisj g) ∨ IsWeaklyResistant g := by
  classical
  by_cases hwr : IsWeaklyResistant g
  · exact Or.inr hwr
  · left
    let badCerts : Finset (PartialAssign m) := Finset.univ.filter fun α =>
      IsGadgetCert g α ∧
        ∀ (j : Fin m) (b : Bool), α j = some (!b) →
          ¬ ((∃ w, w j = b ∧ g w = false) ∧ (∃ w, w j = b ∧ g w = true))
    have hne : badCerts.Nonempty := by
      unfold IsWeaklyResistant at hwr; push Not at hwr
      obtain ⟨α, hαc, hαb⟩ := hwr
      exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαc,
        fun j b hjb ⟨⟨w0, hw0a, hw0b⟩, ⟨w1, hw1a, hw1b⟩⟩ =>
          hαb j b hjb ⟨w0, hw0a, hw0b⟩ w1 hw1a hw1b⟩⟩
    obtain ⟨α, hαmem, hαmin⟩ := Finset.exists_min_image badCerts PartialAssign.supportCard hne
    obtain ⟨⟨val, hval⟩, hbad⟩ := (Finset.mem_filter.mp hαmem).2
    have hflip_const : ∀ (j : Fin m) (bj : Bool), α j = some bj →
        ∀ w : Assignment m, w j = !bj → g w = !val := by
      intro j bj hjb w hwj
      have hnotnc := hbad j (!bj) (by simpa using hjb)
      let α' : PartialAssign m := fun i => if i = j then none else α i
      have hsub_card : α'.supportCard < α.supportCard := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => by
          simp only [PartialAssign.support, Finset.mem_filter, Finset.mem_univ, true_and, α'] at hi ⊢
          by_cases hij : i = j; subst hij; simp at hi; simp [hij] at hi; exact hi,
        fun heq => by
          have hj : j ∈ α.support := by simp [PartialAssign.support, hjb]
          rw [← heq] at hj; simp [PartialAssign.support, α'] at hj⟩)
      have hnotcert' : ¬ IsGadgetCert g α' := fun hc' => by
        have hbad' : α' ∈ badCerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc',
          fun i b hib => hbad i b (by
            have hij : i ≠ j := fun h => by subst h; simp [α'] at hib
            simpa [α', hij] using hib)⟩
        have := hαmin α' hbad'; omega
      have hex_opp : ∃ w' : Assignment m, w' j = !bj ∧ g w' = !val := by
        by_contra hno; push Not at hno
        apply hnotcert'; refine ⟨val, fun u hu => ?_⟩
        by_cases huj : u j = bj
        · apply hval u; intro i c hic
          by_cases hij : i = j
          · subst hij; rw [hjb] at hic; cases hic; exact huj
          · exact hu i c (by simp [α', hij, hic])
        · have hne := hno u (by cases h1 : u j <;> cases bj <;> simp_all)
          cases hgu : g u <;> cases val <;> simp_all
      obtain ⟨w', hw'j, hw'g⟩ := hex_opp
      by_contra hne
      have hgw : g w = val := by cases h1 : g w <;> cases val <;> simp_all
      apply hnotnc; cases val
      · exact ⟨⟨w, hwj, hgw⟩, ⟨w', hw'j, hw'g⟩⟩
      · exact ⟨⟨w', hw'j, hw'g⟩, ⟨w, hwj, hgw⟩⟩
    have hiff : ∀ w : Assignment m, g w = val ↔ α.agrees w := fun w =>
      ⟨(fun hgw j bj hjb => by
        by_contra hne
        have hopp := hflip_const j bj hjb w (by cases h1 : w j <;> cases bj <;> simp_all)
        rw [hgw] at hopp; cases val <;> cases hopp), hval w⟩
    let bfn : Fin m → Bool := fun j => (α j).getD false
    have hag_iff : ∀ w : Assignment m, α.agrees w ↔ ∀ j ∈ α.support, w j = bfn j := fun w =>
      ⟨fun hag j hj => by
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
        simp only [bfn, hc, Option.getD_some]; exact hag j c hc,
      fun h j c hc => by simpa [bfn, hc] using h j (by simp [PartialAssign.support, hc])⟩
    cases val
    · right; refine ⟨α.support, fun j => !(bfn j), fun w => ?_⟩
      have h0 : g w = true ↔ ¬ (g w = false) := by cases g w <;> simp
      rw [h0, hiff w, hag_iff w]; push Not
      constructor
      · rintro ⟨j, hj, hne⟩
        refine ⟨j, hj, ?_⟩; cases h1 : w j <;> cases h2 : bfn j <;> simp [h1, h2] at hne ⊢
      · rintro ⟨j, hj, heq⟩
        refine ⟨j, hj, ?_⟩; cases h1 : w j <;> cases h2 : bfn j <;> simp [h1, h2] at heq ⊢
    · left; exact ⟨α.support, bfn, fun w => by rw [hiff w, hag_iff w]⟩

/-- Caterpillar decision tree checking a list of literal tests `(v, target)` with short-circuit
output `shortOut` and default fallback `fallOut`. -/
def literalChainDT {N : Nat} (shortOut fallOut : Bool) :
    List (Fin N × Bool) → QueryDT N Bool
  | [] => .leaf fallOut
  | (v, target) :: rest =>
      .branch v fun b =>
        if b = target then .leaf shortOut else literalChainDT shortOut fallOut rest

/-- Leaf count of `literalChainDT` is `L.length + 1`. -/
theorem dtLeaves_literalChainDT {N : Nat} (shortOut fallOut : Bool) :
    ∀ L : List (Fin N × Bool), dtLeaves (literalChainDT shortOut fallOut L) = L.length + 1
  | [] => rfl
  | (v, target) :: rest => by
      dsimp only [literalChainDT, dtLeaves]
      have ih := dtLeaves_literalChainDT shortOut fallOut rest
      cases target
      · simp only [dtLeaves, ih, ↓reduceIte, Bool.true_eq_false, List.length_cons]; omega
      · simp only [dtLeaves, ih, ↓reduceIte, Bool.false_eq_true, List.length_cons]

/-- Evaluation of `literalChainDT`: returns `shortOut` iff some `(v, target) ∈ L` matches `x`. -/
theorem eval_literalChainDT {N : Nat} (shortOut fallOut : Bool) :
    ∀ (L : List (Fin N × Bool)) (x : Assignment N),
      (literalChainDT shortOut fallOut L).eval x =
        if ∃ pr ∈ L, x pr.1 = pr.2 then shortOut else fallOut
  | [], _ => by simp [literalChainDT, PNP.QueryTFNP.QueryDT.eval]
  | (v, target) :: rest, x => by
      dsimp only [literalChainDT, PNP.QueryTFNP.QueryDT.eval]
      by_cases h : x v = target
      · have hex : ∃ pr ∈ (v, target) :: rest, x pr.1 = pr.2 := ⟨(v, target), List.mem_cons_self, h⟩
        rw [ite_eq_left h, ite_eq_left hex]; rfl
      · rw [ite_eq_right h, eval_literalChainDT shortOut fallOut rest x]
        have hiff : (∃ pr ∈ (v, target) :: rest, x pr.1 = pr.2) ↔
            (∃ pr ∈ rest, x pr.1 = pr.2) := by
          constructor
          · rintro ⟨pr, hmem, hpr⟩
            rcases List.mem_cons.mp hmem with rfl | hmem
            · exact absurd hpr h
            · exact ⟨pr, hmem, hpr⟩
          · rintro ⟨pr, hmem, hpr⟩
            exact ⟨pr, List.mem_cons_of_mem _ hmem, hpr⟩
        by_cases h2 : ∃ pr ∈ rest, x pr.1 = pr.2
        · rw [ite_eq_left h2, ite_eq_left (hiff.mpr h2)]
        · rw [ite_eq_right h2, ite_eq_right (fun hx => h2 (hiff.mp hx))]

/-- Helper: length of `xs.flatMap F` when every `F i` has length `≤ m`. -/
private theorem list_flatMap_length_le {α β : Type} (m : Nat) (xs : List α) (F : α → List β)
    (hF : ∀ a ∈ xs, (F a).length ≤ m) : (xs.flatMap F).length ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hF a List.mem_cons_self
      have h2 := ih fun x hx => hF x (List.mem_cons_of_mem a hx)
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- A constant function has `dtSize = 1`. -/
theorem dtSize_eq_one_of_const {N : Nat} {f : Assignment N → Bool} (h : IsConst f) :
    dtSize f = 1 := by
  obtain ⟨b, hb⟩ := h
  refine le_antisymm (dtSize_le ⟨.leaf b, Nat.le_refl 1, fun x => (hb x).symm⟩) (dtSize_pos f)

/-- If `g` is a disjunction of literals, `OR_n ⋄ g` has a decision tree of at most `m * n + 1`
leaves (and exactly `1` leaf if `g` is constant `false`). -/
theorem hasDTSize_orN_compose_literalDisj {n m : Nat} {g : Assignment m → Bool}
    (hg : IsLiteralDisj g) :
    HasDTSize (blockCompose (orN n) g) (m * n + 1) ∧
    (IsConst g → dtSize (blockCompose (orN n) g) = 1) := by
  obtain ⟨S, b, hS⟩ := hg
  constructor
  · let F : Fin n → List (Fin (n * m) × Bool) :=
      fun i => S.toList.map fun j => (blockIdx m i j, b j)
    let L := (List.finRange n).flatMap F
    refine ⟨literalChainDT true false L, ?_, fun z => ?_⟩
    · rw [dtLeaves_literalChainDT]
      have hlen : L.length ≤ m * n := by
        calc L.length ≤ (List.finRange n).length * m :=
              list_flatMap_length_le m _ F fun _ _ => by
                rw [List.length_map, Finset.length_toList]; simpa using Finset.card_le_univ S
          _ = n * m := by rw [List.length_finRange]
          _ = m * n := Nat.mul_comm n m
      omega
    · rw [eval_literalChainDT]
      dsimp only [blockCompose, orN, applyGadgetVec]
      have hiff : (∃ pr ∈ L, z pr.1 = pr.2) ↔ ∃ i : Fin n, g (extractBlock z i) = true := by
        constructor
        · rintro ⟨pr, hpr, hz⟩
          obtain ⟨i, _, hpr2⟩ := List.mem_flatMap.mp hpr
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hpr2
          exact ⟨i, (hS _).mpr ⟨j, Finset.mem_toList.mp hj, hz⟩⟩
        · rintro ⟨i, hi⟩
          obtain ⟨j, hj, hzj⟩ := (hS _).mp hi
          exact ⟨(blockIdx m i j, b j),
            List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
              List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩⟩, hzj⟩
      by_cases h : ∃ i : Fin n, g (extractBlock z i) = true
      · rw [ite_eq_left (hiff.mpr h)]; simp [h]
      · rw [ite_eq_right (fun hx => h (hiff.mp hx))]; simp [h]
  · rintro ⟨c, hc⟩
    exact dtSize_eq_one_of_const ⟨orN n (fun _ => c), fun z => by
      dsimp only [blockCompose, applyGadgetVec]; congr 1; funext i; exact hc _⟩

/-- If `g` is a conjunction of literals, `AND_n ⋄ g` has a decision tree of at most `m * n + 1`
leaves (and exactly `1` leaf if `g` is constant `true`). -/
theorem hasDTSize_andN_compose_literalConj {n m : Nat} {g : Assignment m → Bool}
    (hg : IsLiteralConj g) :
    HasDTSize (blockCompose (andN n) g) (m * n + 1) ∧
    (IsConst g → dtSize (blockCompose (andN n) g) = 1) := by
  obtain ⟨S, b, hS⟩ := hg
  constructor
  · let F : Fin n → List (Fin (n * m) × Bool) :=
      fun i => S.toList.map fun j => (blockIdx m i j, !(b j))
    let L := (List.finRange n).flatMap F
    refine ⟨literalChainDT false true L, ?_, fun z => ?_⟩
    · rw [dtLeaves_literalChainDT]
      have hlen : L.length ≤ m * n := by
        calc L.length ≤ (List.finRange n).length * m :=
              list_flatMap_length_le m _ F fun _ _ => by
                rw [List.length_map, Finset.length_toList]; simpa using Finset.card_le_univ S
          _ = n * m := by rw [List.length_finRange]
          _ = m * n := Nat.mul_comm n m
      omega
    · rw [eval_literalChainDT]
      dsimp only [blockCompose, andN, applyGadgetVec]
      have hiff : (∃ pr ∈ L, z pr.1 = pr.2) ↔ ¬ (∀ i : Fin n, g (extractBlock z i) = true) := by
        constructor
        · rintro ⟨pr, hpr, hz⟩ hall
          obtain ⟨i, _, hpr2⟩ := List.mem_flatMap.mp hpr
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hpr2
          have htrue := (hS _).mp (hall i) j (Finset.mem_toList.mp hj)
          dsimp only [extractBlock] at htrue
          rw [htrue] at hz
          cases b j <;> simp at hz
        · intro hnot; push Not at hnot
          obtain ⟨i, hi⟩ := hnot
          have hnotall : ¬ ∀ j ∈ S, extractBlock z i j = b j := fun h => hi ((hS _).mpr h)
          push Not at hnotall
          obtain ⟨j, hj, hne⟩ := hnotall
          refine ⟨(blockIdx m i j, !(b j)),
            List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
              List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩⟩, ?_⟩
          cases h1 : z (blockIdx m i j) <;> cases h2 : b j <;> simp [extractBlock, h1, h2] at hne ⊢
      by_cases h : ∀ i : Fin n, g (extractBlock z i) = true
      · rw [ite_eq_right (fun hx => hiff.mp hx h)]; simp [h]
      · rw [ite_eq_left (hiff.mpr h)]; simp [h]
  · rintro ⟨c, hc⟩
    exact dtSize_eq_one_of_const ⟨andN n (fun _ => c), fun z => by
      dsimp only [blockCompose, applyGadgetVec]; congr 1; funext i; exact hc _⟩

/-- **Theorem 3.9 (Decision-Tree Depth-to-Size Dichotomy, with Repaired Constant Case):**
For every Boolean gadget `g : Assignment m → Bool`, either:
1. There is an infinite family `f_n : Assignment n → Bool` with `detDepth (f_n) = n` and
   `dtSize (blockCompose (f_n) g) ≤ m * n + 1` (and `= 1` when `g` is constant, repairing the
   paper's `DTSize(f_n) = 1` slip to `DTSize(f_n ⋄ g) = 1`); OR
2. `g` is weakly resistant and every total Boolean function `f : Assignment n → Bool` satisfies
   `detDepth f ≤ (gadgetCertCount g * (Nat.log 2 (dtSize (blockCompose f g)) + 1))²`. -/
theorem afs24_thm3_9_dt_dichotomy {m : Nat} (g : Assignment m → Bool) :
    (∃ f : ∀ n : Nat, Assignment n → Bool,
      ∀ n : Nat, detDepth (f n) = n ∧ dtSize (blockCompose (f n) g) ≤ m * n + 1 ∧
        (IsConst g → dtSize (blockCompose (f n) g) = 1)) ∨
    (IsWeaklyResistant g ∧ ∀ (n : Nat) (f : Assignment n → Bool),
      detDepth f ≤ (gadgetCertCount g * (Nat.log 2 (dtSize (blockCompose f g)) + 1)) ^ 2) := by
  rcases afs24_lemma3_8_gadget_dichotomy g with (hconj | hdisj) | hwr
  · left
    refine ⟨andN, fun n => ?_⟩
    obtain ⟨hsz, hconst⟩ := hasDTSize_andN_compose_literalConj (n := n) hconj
    exact ⟨detDepth_andN n, dtSize_le hsz, hconst⟩
  · left
    refine ⟨orN, fun n => ?_⟩
    obtain ⟨hsz, hconst⟩ := hasDTSize_orN_compose_literalDisj (n := n) hdisj
    exact ⟨detDepth_orN n, dtSize_le hsz, hconst⟩
  · right
    exact ⟨hwr, fun _ f => afs24_cor3_5_weaklyResistant_dtDepth_lb f hwr⟩

end WeaklyResistantAndDichotomy

/-! ## Section 5: Conjunction DAGs, Tribes Separation, and Dichotomy (Sec 4.1–4.2, 4.4) -/

section ConjunctionDAGs

/-- **Section 4.1 (Conjunction DAG):** A single-rooted topologically ordered DAG (root is the
highest-index vertex `numNodes - 1`, all edges strictly decrease vertex index) where every vertex
`u` carries a partial assignment `label u`, the root has empty label, internal vertices query a
variable `v` with children `c0, c1` satisfying `label c_b ⊆ label u ∪ {v ← b}`, and leaves carry
output labels in `α`. -/
structure ConjunctionDAG (n : Nat) (α : Type) where
  -- Total number of vertices (`0 < numNodes`).
  numNodes : Nat
  -- Non-emptiness of the vertex set.
  hPos : 0 < numNodes
  -- Partial assignment annotating each vertex.
  label : Fin numNodes → PartialAssign n
  -- The root (`numNodes - 1`) is annotated with the empty partial assignment.
  label_root : label ⟨numNodes - 1, by omega⟩ = PartialAssign.empty n
  -- Vertex transition: either a leaf output `.inl out` or an internal query `.inr (v, c0, c1)`.
  step : Fin numNodes → Sum α (Fin n × Fin numNodes × Fin numNodes)
  -- Topological acyclicity: every edge points to a strictly smaller vertex index.
  acyclic : ∀ u v c0 c1, step u = Sum.inr (v, c0, c1) → c0.val < u.val ∧ c1.val < u.val
  -- Conjunction-DAG subset invariant: `ρ(v_b) ⊆ ρ(v) ∪ {x_i ← b}`.
  step_subset : ∀ u v c0 c1, step u = Sum.inr (v, c0, c1) →
    (∀ j b, label c0 j = some b → (j = v ∧ b = false) ∨ label u j = some b) ∧
    (∀ j b, label c1 j = some b → (j = v ∧ b = true) ∨ label u j = some b)

/-- Root vertex of a `ConjunctionDAG`. -/
def ConjunctionDAG.root {n : Nat} {α : Type} (D : ConjunctionDAG n α) : Fin D.numNodes :=
  ⟨D.numNodes - 1, by have := D.hPos; omega⟩

/-- Total vertex size of a `ConjunctionDAG`. -/
def ConjunctionDAG.size {n : Nat} {α : Type} (D : ConjunctionDAG n α) : Nat := D.numNodes

/-- List of all leaf vertices of a `ConjunctionDAG`. -/
def ConjunctionDAG.leavesList {n : Nat} {α : Type} (D : ConjunctionDAG n α) :
    List (Fin D.numNodes) :=
  (List.finRange D.numNodes).filter fun u => (D.step u).isLeft

/-- Total number of leaves in a `ConjunctionDAG`. -/
def ConjunctionDAG.leafCount {n : Nat} {α : Type} (D : ConjunctionDAG n α) : Nat :=
  D.leavesList.length

/-- Width of a `ConjunctionDAG`: maximum number of assigned variables at any vertex. -/
def ConjunctionDAG.width {n : Nat} {α : Type} (D : ConjunctionDAG n α) : Nat :=
  Finset.univ.sup fun u : Fin D.numNodes => (D.label u).supportCard

/-- Evaluate a `ConjunctionDAG` starting from vertex `u` on input `x`, returning the reached leaf
vertex together with its output value. -/
def ConjunctionDAG.evalLeafFrom {n : Nat} {α : Type} (D : ConjunctionDAG n α)
    (x : Assignment n) (u : Fin D.numNodes) : Fin D.numNodes × α :=
  match _h : D.step u with
  | .inl out => (u, out)
  | .inr (v, c0, c1) =>
      if x v then D.evalLeafFrom x c1 else D.evalLeafFrom x c0
termination_by u.val
decreasing_by
  · exact (D.acyclic u v c0 c1 _h).2
  · exact (D.acyclic u v c0 c1 _h).1

/-- Evaluate a `ConjunctionDAG` from the root on input `x`. -/
def ConjunctionDAG.eval {n : Nat} {α : Type} (D : ConjunctionDAG n α) (x : Assignment n) : α :=
  (D.evalLeafFrom x D.root).2

/-- Reaching a leaf from a vertex whose label agrees with `x` preserves label agreement and lands
on a genuine leaf vertex. -/
theorem ConjunctionDAG.evalLeafFrom_spec {n : Nat} {α : Type} (D : ConjunctionDAG n α)
    (x : Assignment n) (u : Fin D.numNodes) (hu : (D.label u).agrees x) :
    D.step (D.evalLeafFrom x u).1 = .inl (D.evalLeafFrom x u).2 ∧
    (D.label (D.evalLeafFrom x u).1).agrees x := by
  unfold ConjunctionDAG.evalLeafFrom
  split
  · rename_i out hstep
    exact ⟨hstep, hu⟩
  · rename_i v c0 c1 hstep
    have hsub := D.step_subset u v c0 c1 hstep
    have hlt := D.acyclic u v c0 c1 hstep
    by_cases hxv : x v = true
    · simp only [hxv, ↓reduceIte]
      have hc1 : (D.label c1).agrees x := by
        intro j b hjb
        rcases hsub.2 j b hjb with ⟨rfl, rfl⟩ | hlu
        · exact hxv
        · exact hu j b hlu
      exact D.evalLeafFrom_spec x c1 hc1
    · have hxvf : x v = false := Bool.eq_false_iff.mpr hxv
      simp only [hxvf, Bool.false_eq_true, ↓reduceIte]
      have hc0 : (D.label c0).agrees x := by
        intro j b hjb
        rcases hsub.1 j b hjb with ⟨rfl, rfl⟩ | hlu
        · exact hxvf
        · exact hu j b hlu
      exact D.evalLeafFrom_spec x c0 hc0
termination_by u.val

/-- Every `ConjunctionDAG` has at least one leaf (`1 ≤ D.leafCount`). -/
theorem ConjunctionDAG.leafCount_pos {n : Nat} {α : Type} (D : ConjunctionDAG n α) :
    1 ≤ D.leafCount := by
  let x0 : Assignment n := fun _ => false
  have hroot : (D.label D.root).agrees x0 := by
    rw [ConjunctionDAG.root, D.label_root]; exact PartialAssign.agrees_empty x0
  have hspec := D.evalLeafFrom_spec x0 D.root hroot
  have hmem : (D.evalLeafFrom x0 D.root).1 ∈ D.leavesList := by
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    rw [hspec.1]; rfl
  exact List.length_pos_of_mem hmem

/-- Predicate asserting that `D : ConjunctionDAG n α` solves search relation `R`: every leaf
annotation `label u` is a certificate of `R` for its output label. -/
def ConjunctionDAG.SolvesRel {n : Nat} {α : Type} (D : ConjunctionDAG n α)
    (R : Assignment n → α → Prop) : Prop :=
  ∀ u out, D.step u = .inl out → ∀ x : Assignment n, (D.label u).agrees x → R x out

/-- Predicate asserting that `D : ConjunctionDAG n α` computes function `f : Assignment n → α`. -/
def ConjunctionDAG.ComputesFn {n : Nat} {α : Type} (D : ConjunctionDAG n α)
    (f : Assignment n → α) : Prop :=
  D.SolvesRel (fun x v => f x = v)

/-- Soundness: if `D.SolvesRel R`, then `R x (D.eval x)` for every input `x`. -/
theorem ConjunctionDAG.solvesRel_eval {n : Nat} {α : Type} {D : ConjunctionDAG n α}
    {R : Assignment n → α → Prop} (hD : D.SolvesRel R) (x : Assignment n) :
    R x (D.eval x) := by
  have hroot : (D.label D.root).agrees x := by
    rw [ConjunctionDAG.root, D.label_root]; exact PartialAssign.agrees_empty x
  have hspec := D.evalLeafFrom_spec x D.root hroot
  exact hD _ _ hspec.1 x hspec.2

/-- Total node count of a `QueryDT`. -/
def dtNodes {n : Nat} {α : Type} : QueryDT n α → Nat
  | .leaf _ => 1
  | .branch _ k => dtNodes (k false) + dtNodes (k true) + 1

/-- Every `QueryDT` has at least one node. -/
theorem dtNodes_pos {n : Nat} {α : Type} : ∀ T : QueryDT n α, 0 < dtNodes T
  | .leaf _ => Nat.zero_lt_one
  | .branch _ k => by dsimp only [dtNodes]; omega

/-- Recursive node-array builder embedding a `QueryDT` into topological `ConjunctionDAG` layout. -/
private def queryDTNodeData {n : Nat} {α : Type} (ρ : PartialAssign n) :
    (T : QueryDT n α) → Fin (dtNodes T) →
      PartialAssign n × Sum α (Fin n × Fin (dtNodes T) × Fin (dtNodes T))
  | .leaf out, _ => (ρ, .inl out)
  | .branch v k, u =>
      let n0 := dtNodes (k false)
      let n1 := dtNodes (k true)
      have htot : dtNodes (.branch v k) = n0 + n1 + 1 := rfl
      if h0 : u.val < n0 then
        let pr := queryDTNodeData (ρ.set v false) (k false) ⟨u.val, h0⟩
        (pr.1, match pr.2 with
          | .inl out => .inl out
          | .inr (q, a, b) => .inr (q, ⟨a.val, by omega⟩, ⟨b.val, by omega⟩))
      else if h1 : u.val < n0 + n1 then
        let pr := queryDTNodeData (ρ.set v true) (k true) ⟨u.val - n0, by omega⟩
        (pr.1, match pr.2 with
          | .inl out => .inl out
          | .inr (q, a, b) => .inr (q, ⟨n0 + a.val, by omega⟩, ⟨n0 + b.val, by omega⟩))
      else
        (ρ, .inr (v, ⟨n0 - 1, by have := dtNodes_pos (k false); omega⟩,
          ⟨n0 + n1 - 1, by have := dtNodes_pos (k true); omega⟩))

/-- Root entry of `queryDTNodeData` always carries `ρ`. -/
private theorem queryDTNodeData_root {n : Nat} {α : Type} (ρ : PartialAssign n) :
    ∀ T : QueryDT n α,
      (queryDTNodeData ρ T ⟨dtNodes T - 1, by have := dtNodes_pos T; omega⟩).1 = ρ
  | .leaf _ => rfl
  | .branch v k => by
      dsimp only [queryDTNodeData, dtNodes]
      have h1 : ¬ (dtNodes (k false) + dtNodes (k true) + 1 - 1 < dtNodes (k false)) := by omega
      have h2 : ¬ (dtNodes (k false) + dtNodes (k true) + 1 - 1 <
          dtNodes (k false) + dtNodes (k true)) := by omega
      simp [h1, h2]

/-- Acyclicity and subset invariants of `queryDTNodeData`. -/
private theorem queryDTNodeData_invariants {n : Nat} {α : Type} :
    ∀ (T : QueryDT n α) (ρ : PartialAssign n) (u : Fin (dtNodes T))
      (q : Fin n) (c0 c1 : Fin (dtNodes T)),
      (queryDTNodeData ρ T u).2 = .inr (q, c0, c1) →
      (c0.val < u.val ∧ c1.val < u.val) ∧
      (∀ j b, (queryDTNodeData ρ T c0).1 j = some b →
        (j = q ∧ b = false) ∨ (queryDTNodeData ρ T u).1 j = some b) ∧
      (∀ j b, (queryDTNodeData ρ T c1).1 j = some b →
        (j = q ∧ b = true) ∨ (queryDTNodeData ρ T u).1 j = some b)
  | .leaf _, _, _, _, _, _, h => by simp [queryDTNodeData] at h
  | .branch v k, ρ, u, q, c0, c1, h => by
      dsimp only [queryDTNodeData] at h ⊢
      have htot : dtNodes (.branch v k) = dtNodes (k false) + dtNodes (k true) + 1 := rfl
      split_ifs at h with h0 h1
      · cases hst : (queryDTNodeData (ρ.set v false) (k false) ⟨u.val, h0⟩).2 with
        | inl out => simp [hst] at h
        | inr triple =>
            rcases triple with ⟨q', a, b⟩
            simp only [hst, Sum.inr.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have ih := queryDTNodeData_invariants (k false) (ρ.set v false) ⟨u.val, h0⟩ q' a b hst
            refine ⟨ih.1, ?_, ?_⟩
            · intro j bit hjb
              simp only [a.isLt, ↓reduceDIte] at hjb
              simpa [h0] using ih.2.1 j bit hjb
            · intro j bit hjb
              simp only [b.isLt, ↓reduceDIte] at hjb
              simpa [h0] using ih.2.2 j bit hjb
      · cases hst : (queryDTNodeData (ρ.set v true) (k true)
            ⟨u.val - dtNodes (k false), by omega⟩).2 with
        | inl out => simp [hst] at h
        | inr triple =>
            rcases triple with ⟨q', a, b⟩
            simp only [hst, Sum.inr.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have ih := queryDTNodeData_invariants (k true) (ρ.set v true)
              ⟨u.val - dtNodes (k false), by omega⟩ q' a b hst
            have ha_not : ¬ (dtNodes (k false) + a.val < dtNodes (k false)) := by omega
            have ha_lt : dtNodes (k false) + a.val < dtNodes (k false) + dtNodes (k true) := by omega
            have hb_not : ¬ (dtNodes (k false) + b.val < dtNodes (k false)) := by omega
            have hb_lt : dtNodes (k false) + b.val < dtNodes (k false) + dtNodes (k true) := by omega
            have ih1 := ih.1; dsimp only at ih1
            refine ⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_, ?_⟩
            · intro j bit hjb
              simp only [ha_not, ↓reduceDIte, ha_lt] at hjb
              have heq : (⟨dtNodes (k false) + a.val - dtNodes (k false), by omega⟩ :
                  Fin (dtNodes (k true))) = a := Fin.ext (by dsimp; omega)
              rw [heq] at hjb
              simpa [h0, h1] using ih.2.1 j bit hjb
            · intro j bit hjb
              simp only [hb_not, ↓reduceDIte, hb_lt] at hjb
              have heq : (⟨dtNodes (k false) + b.val - dtNodes (k false), by omega⟩ :
                  Fin (dtNodes (k true))) = b := Fin.ext (by dsimp; omega)
              rw [heq] at hjb
              simpa [h0, h1] using ih.2.2 j bit hjb
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hpos0 := dtNodes_pos (k false)
        have hpos1 := dtNodes_pos (k true)
        have hu_eq : u.val = dtNodes (k false) + dtNodes (k true) := by have := u.isLt; omega
        have hc0_lt : dtNodes (k false) - 1 < dtNodes (k false) := by omega
        have hc1_not : ¬ (dtNodes (k false) + dtNodes (k true) - 1 < dtNodes (k false)) := by omega
        have hc1_lt : dtNodes (k false) + dtNodes (k true) - 1 <
            dtNodes (k false) + dtNodes (k true) := by omega
        refine ⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_, ?_⟩
        · intro j bit hjb
          simp only [hc0_lt, ↓reduceDIte] at hjb
          rw [queryDTNodeData_root (ρ.set v false) (k false)] at hjb
          dsimp only [PartialAssign.set] at hjb
          by_cases hjv : j = v
          · subst hjv; simp at hjb; exact Or.inl ⟨rfl, by simp [hjb]⟩
          · simp [hjv] at hjb; simp [h0, h1, hjb]
        · intro j bit hjb
          simp only [hc1_not, ↓reduceDIte, hc1_lt] at hjb
          have heq : (⟨dtNodes (k false) + dtNodes (k true) - 1 - dtNodes (k false), by omega⟩ :
              Fin (dtNodes (k true))) = ⟨dtNodes (k true) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, queryDTNodeData_root (ρ.set v true) (k true)] at hjb
          dsimp only [PartialAssign.set] at hjb
          by_cases hjv : j = v
          · subst hjv; simp at hjb; exact Or.inl ⟨rfl, by simp [hjb]⟩
          · simp [hjv] at hjb; simp [h0, h1, hjb]

/-- Count of `.inl` leaves in `queryDTNodeData` equals `dtLeaves T`. -/
private theorem queryDTNodeData_leafCount {n : Nat} {α : Type} :
    ∀ (T : QueryDT n α) (ρ : PartialAssign n),
      ((List.finRange (dtNodes T)).filter fun u => (queryDTNodeData ρ T u).2.isLeft).length =
        dtLeaves T
  | .leaf _, _ => rfl
  | .branch v k, ρ => by
      classical
      have hlen_eq : ∀ (N : Nat) (p : Fin N → Bool),
          ((List.finRange N).filter p).length = (Finset.univ.filter fun u : Fin N => p u = true).card := by
        intro N p
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
        congr 1; ext u; simp
      rw [hlen_eq]
      have htot : dtNodes (.branch v k) = dtNodes (k false) + dtNodes (k true) + 1 := rfl
      let p : Fin (dtNodes (.branch v k)) → Bool :=
        fun u => (queryDTNodeData ρ (.branch v k) u).2.isLeft
      let s0 : Finset (Fin (dtNodes (.branch v k))) :=
        (Finset.univ.filter fun u : Fin (dtNodes (k false)) =>
          (queryDTNodeData (ρ.set v false) (k false) u).2.isLeft = true).image
          (fun u => ⟨u.val, by omega⟩)
      let s1 : Finset (Fin (dtNodes (.branch v k))) :=
        (Finset.univ.filter fun u : Fin (dtNodes (k true)) =>
          (queryDTNodeData (ρ.set v true) (k true) u).2.isLeft = true).image
          (fun u => ⟨dtNodes (k false) + u.val, by omega⟩)
      have hunion : Finset.univ.filter (fun u => p u = true) = s0 ∪ s1 := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, p, s0, s1]
        dsimp only [queryDTNodeData]
        split_ifs with h0 h1
        · constructor
          · intro hl
            left
            refine ⟨⟨u.val, h0⟩, ?_, Fin.ext rfl⟩
            cases hst : (queryDTNodeData (ρ.set v false) (k false) ⟨u.val, h0⟩).2 <;>
              simp [hst] at hl ⊢
          · rintro (⟨a, ha, hfa⟩ | ⟨a, _, hfa⟩)
            · have heq : (⟨u.val, h0⟩ : Fin (dtNodes (k false))) = a := Fin.ext (by
                have := congrArg Fin.val hfa; dsimp at this; exact this.symm)
              cases hst : (queryDTNodeData (ρ.set v false) (k false) a).2 with
              | inl _ => simp [heq, hst]
              | inr _ => simp [hst] at ha
            · have := congrArg Fin.val hfa; dsimp at this; omega
        · constructor
          · intro hl
            right
            refine ⟨⟨u.val - dtNodes (k false), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
            cases hst : (queryDTNodeData (ρ.set v true) (k true)
                ⟨u.val - dtNodes (k false), by omega⟩).2 <;>
              simp [hst] at hl ⊢
          · rintro (⟨a, _, hfa⟩ | ⟨a, ha, hfa⟩)
            · have := congrArg Fin.val hfa; dsimp at this; omega
            · have heq : (⟨u.val - dtNodes (k false), by omega⟩ : Fin (dtNodes (k true))) = a :=
                Fin.ext (by have := congrArg Fin.val hfa; dsimp at this ⊢; omega)
              cases hst : (queryDTNodeData (ρ.set v true) (k true) a).2 with
              | inl _ => simp [heq, hst]
              | inr _ => simp [hst] at ha
        · constructor
          · intro hl; simp at hl
          · rintro (⟨a, _, hfa⟩ | ⟨a, _, hfa⟩)
            · have := congrArg Fin.val hfa; dsimp at this; omega
            · have := congrArg Fin.val hfa; dsimp at this; omega
      have hdisj : Disjoint s0 s1 := by
        rw [Finset.disjoint_left]
        intro u hu0 hu1
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu0
        obtain ⟨b, _, hfb⟩ := Finset.mem_image.mp hu1
        have := congrArg Fin.val hfb; dsimp at this; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hc0 : s0.card = dtLeaves (k false) := by
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; exact this)),
          ← hlen_eq, queryDTNodeData_leafCount (k false)]
      have hc1 : s1.card = dtLeaves (k true) := by
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)),
          ← hlen_eq, queryDTNodeData_leafCount (k true)]
      rw [hc0, hc1]; rfl

/-- Every node label in `queryDTNodeData ρ T` extends `ρ` when `T` is non-redundant. -/
private theorem queryDTNodeData_extends {n : Nat} {α : Type} :
    ∀ (T : QueryDT n α) (ρ : PartialAssign n), DTNoRedundant ρ T →
      ∀ w j b, ρ j = some b → (queryDTNodeData ρ T w).1 j = some b
  | .leaf _, _, _, _, _, _, hb => hb
  | .branch q k, ρ, ⟨hq, hk0, hk1⟩, w, j, b, hb => by
      have hjq : j ≠ q := fun heq => by rw [heq, hq] at hb; cases hb
      dsimp only [queryDTNodeData]
      split_ifs with hw0 hw1
      · exact queryDTNodeData_extends (k false) _ hk0 _ j b (by simp [PartialAssign.set, hjq, hb])
      · exact queryDTNodeData_extends (k true) _ hk1 _ j b (by simp [PartialAssign.set, hjq, hb])
      · exact hb

/-- Soundness of leaf labels in `queryDTNodeData` for a non-redundant `QueryDT`. -/
private theorem queryDTNodeData_leaf_eval {n : Nat} {α : Type} :
    ∀ (T : QueryDT n α) (ρ : PartialAssign n), DTNoRedundant ρ T →
      ∀ u out, (queryDTNodeData ρ T u).2 = .inl out →
        ∀ x : Assignment n, (queryDTNodeData ρ T u).1.agrees x → T.eval x = out
  | .leaf o, _, _, _, out, h, _, _ => by
      simp only [queryDTNodeData, Sum.inl.injEq] at h
      exact h
  | .branch v k, ρ, ⟨hv, h0, h1⟩, u, out, h, x, hx => by
      dsimp only [queryDTNodeData] at h hx
      by_cases hu0 : u.val < dtNodes (k false)
      · simp only [hu0, ↓reduceDIte] at h hx
        cases hst : (queryDTNodeData (ρ.set v false) (k false) ⟨u.val, hu0⟩).2 with
        | inl o =>
            simp only [hst, Sum.inl.injEq] at h; subst h
            have hxv : x v = false := hx v false
              (queryDTNodeData_extends (k false) _ h0 ⟨u.val, hu0⟩ v false
                (by simp [PartialAssign.set]))
            dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxv]
            exact queryDTNodeData_leaf_eval (k false) (ρ.set v false) h0 ⟨u.val, hu0⟩ o hst x hx
        | inr _ => simp [hst] at h
      · by_cases hu1 : u.val < dtNodes (k false) + dtNodes (k true)
        · simp only [hu0, hu1, ↓reduceDIte] at h hx
          cases hst : (queryDTNodeData (ρ.set v true) (k true)
              ⟨u.val - dtNodes (k false), by omega⟩).2 with
          | inl o =>
              simp only [hst, Sum.inl.injEq] at h; subst h
              have hxv : x v = true := hx v true
                (queryDTNodeData_extends (k true) _ h1
                  ⟨u.val - dtNodes (k false), by omega⟩ v true (by simp [PartialAssign.set]))
              dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxv]
              exact queryDTNodeData_leaf_eval (k true) (ρ.set v true) h1 _ o hst x hx
          | inr _ => simp [hst] at h
        · simp [hu0, hu1] at h

/-- **Decision-Tree to Conjunction-DAG Embedding (`queryDT_to_conjunctionDAG`):** Every
`QueryDT n α` compiles into a `ConjunctionDAG n α` with at most `dtLeaves T` leaves that solves
the same relation (or computes the same function). -/
def queryDT_to_conjunctionDAG {n : Nat} {α : Type} (T : QueryDT n α) : ConjunctionDAG n α :=
  let T0 := pruneQueryDT (PartialAssign.empty n) T
  { numNodes := dtNodes T0
    hPos := dtNodes_pos T0
    label := fun u => (queryDTNodeData (PartialAssign.empty n) T0 u).1
    label_root := queryDTNodeData_root (PartialAssign.empty n) T0
    step := fun u => (queryDTNodeData (PartialAssign.empty n) T0 u).2
    acyclic := fun u v c0 c1 h =>
      (queryDTNodeData_invariants T0 (PartialAssign.empty n) u v c0 c1 h).1
    step_subset := fun u v c0 c1 h =>
      (queryDTNodeData_invariants T0 (PartialAssign.empty n) u v c0 c1 h).2 }

/-- `queryDT_to_conjunctionDAG` has leaf count at most `dtLeaves T`. -/
theorem queryDT_to_conjunctionDAG_leafCount_le {n : Nat} {α : Type} (T : QueryDT n α) :
    (queryDT_to_conjunctionDAG T).leafCount ≤ dtLeaves T := by
  dsimp only [queryDT_to_conjunctionDAG, ConjunctionDAG.leafCount, ConjunctionDAG.leavesList]
  rw [queryDTNodeData_leafCount]
  exact dtLeaves_pruneQueryDT_le T _

/-- `queryDT_to_conjunctionDAG` preserves `dtSolvesRel` as `ConjunctionDAG.SolvesRel`. -/
theorem queryDT_to_conjunctionDAG_solvesRel {n : Nat} {α : Type} {T : QueryDT n α}
    {R : Assignment n → α → Prop} (hT : dtSolvesRel T R) :
    (queryDT_to_conjunctionDAG T).SolvesRel R := by
  intro u out hstep x hx
  let T0 := pruneQueryDT (PartialAssign.empty n) T
  have hnr : DTNoRedundant (PartialAssign.empty n) T0 := pruneQueryDT_noRedundant T _
  have hev := queryDTNodeData_leaf_eval T0 (PartialAssign.empty n) hnr u out hstep x hx
  rw [pruneQueryDT_eval T _ x (PartialAssign.agrees_empty x)] at hev
  rw [← hev]
  exact hT x

/-! ### Section 4.2: Tribes Width-versus-Leaf-Size Exponential Separation -/

/-- **Section 4.2 Tribes Function (`tribesFn k`):** On a `k × k` Boolean matrix (`k * k` inputs),
evaluates to `true` iff at least one row consists entirely of `true` entries. -/
def tribesFn (k : Nat) : Assignment (k * k) → Bool :=
  fun x => decide (∃ i : Fin k, ∀ j : Fin k, x (blockIdx k i j) = true)

/-- **Section 4.2 Lower Bound (`afs24_sec4_2_tribes_conjDAG_leaf_lb`):** Every conjunction DAG
computing `tribesFn k` has at least `k ^ k` leaves (`N^{√N / 2}` for `N = k²`). -/
theorem afs24_sec4_2_tribes_conjDAG_leaf_lb {k : Nat} (D : ConjunctionDAG (k * k) Bool)
    (hD : D.ComputesFn (tribesFn k)) : k ^ k ≤ D.leafCount := by
  classical
  -- Each choice `c : Fin k → Fin k` places a unique `false` at `(i, c i)` in each row `i`.
  let inp : (Fin k → Fin k) → Assignment (k * k) := fun c v =>
    let p := (blockEquiv k k).symm v
    decide (p.2 ≠ c p.1)
  have hinp_false : ∀ c : Fin k → Fin k, tribesFn k (inp c) = false := by
    intro c
    simp only [tribesFn, decide_eq_false_iff_not, not_exists, not_forall]
    intro i
    refine ⟨c i, ?_⟩
    have hval : inp c (blockIdx k i (c i)) = false := by
      dsimp only [inp]
      change decide (((blockEquiv k k).symm ((blockEquiv k k) (i, c i))).2 ≠
        c ((blockEquiv k k).symm ((blockEquiv k k) (i, c i))).1) = false
      rw [(blockEquiv k k).symm_apply_apply]
      simp
    simp [hval]
  let leafOf : (Fin k → Fin k) → Fin D.numNodes := fun c => (D.evalLeafFrom (inp c) D.root).1
  have hleaf_mem : ∀ c : Fin k → Fin k, leafOf c ∈ D.leavesList := by
    intro c
    have hspec := D.evalLeafFrom_spec (inp c) D.root
      (by rw [ConjunctionDAG.root, D.label_root]; exact PartialAssign.agrees_empty _)
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    rw [hspec.1]; rfl
  have hleaf_inj : Function.Injective leafOf := by
    intro c₁ c₂ heq
    have hspec₁ := D.evalLeafFrom_spec (inp c₁) D.root
      (by rw [ConjunctionDAG.root, D.label_root]; exact PartialAssign.agrees_empty _)
    have hspec₂ := D.evalLeafFrom_spec (inp c₂) D.root
      (by rw [ConjunctionDAG.root, D.label_root]; exact PartialAssign.agrees_empty _)
    have hout₁ : (D.evalLeafFrom (inp c₁) D.root).2 = false := by
      have h1 := hD _ _ hspec₁.1 (inp c₁) hspec₁.2
      dsimp only at h1; rw [hinp_false c₁] at h1; exact h1.symm
    funext i
    by_contra hne
    let y : Assignment (k * k) := fun v =>
      if v = blockIdx k i (c₁ i) then true else inp c₁ v
    have hy_true : tribesFn k y = true := by
      simp only [tribesFn, decide_eq_true_eq]
      refine ⟨i, fun j => ?_⟩
      dsimp only [y]
      by_cases hj : j = c₁ i
      · subst hj; simp
      · have hneq : blockIdx k i j ≠ blockIdx k i (c₁ i) := fun h => hj (blockIdx_injective h).2
        simp only [hneq, ↓reduceIte, inp]
        change decide (((blockEquiv k k).symm ((blockEquiv k k) (i, j))).2 ≠
          c₁ ((blockEquiv k k).symm ((blockEquiv k k) (i, j))).1) = true
        rw [(blockEquiv k k).symm_apply_apply]; simp [hj]
    have hmust : D.label (leafOf c₁) (blockIdx k i (c₁ i)) = some false := by
      cases hlb : D.label (leafOf c₁) (blockIdx k i (c₁ i)) with
      | none =>
          have hy_ag : (D.label (leafOf c₁)).agrees y := by
            intro v b hv
            by_cases hvi : v = blockIdx k i (c₁ i)
            · subst hvi; rw [hlb] at hv; cases hv
            · simp only [y, hvi, ↓reduceIte]; exact hspec₁.2 v b hv
          have hfalse := hD _ _ hspec₁.1 y hy_ag
          dsimp only at hfalse; rw [hy_true, hout₁] at hfalse; cases hfalse
      | some b =>
          have hb := hspec₁.2 (blockIdx k i (c₁ i)) b hlb
          have h0 : inp c₁ (blockIdx k i (c₁ i)) = false := by
            dsimp only [inp]
            change decide (((blockEquiv k k).symm ((blockEquiv k k) (i, c₁ i))).2 ≠
              c₁ ((blockEquiv k k).symm ((blockEquiv k k) (i, c₁ i))).1) = false
            rw [(blockEquiv k k).symm_apply_apply]; simp
          rw [h0] at hb; rw [← hb]
    rw [heq] at hmust
    have hc2_false := hspec₂.2 (blockIdx k i (c₁ i)) false hmust
    have hc2_true : inp c₂ (blockIdx k i (c₁ i)) = true := by
      dsimp only [inp]
      change decide (((blockEquiv k k).symm ((blockEquiv k k) (i, c₁ i))).2 ≠
        c₂ ((blockEquiv k k).symm ((blockEquiv k k) (i, c₁ i))).1) = true
      rw [(blockEquiv k k).symm_apply_apply]; simp [hne]
    rw [hc2_true] at hc2_false; cases hc2_false
  calc k ^ k = Fintype.card (Fin k → Fin k) := by rw [Fintype.card_fun, Fintype.card_fin]
    _ = (Finset.univ.image leafOf).card := (Finset.card_image_of_injective _ hleaf_inj).symm
    _ ≤ D.leavesList.toFinset.card := Finset.card_le_card fun u hu => by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
        exact List.mem_toFinset.mpr (hleaf_mem c)
    _ ≤ D.leavesList.length := List.toFinset_card_le _

/-- Decoded vertex tag for the Tribes `ConjunctionDAG` construction. -/
private inductive TribesTag (k : Nat) where
  | acc (i : Fin k)
  | rej (ci : Fin (k ^ k))
  | scan (i j : Fin k) (ci : Fin (k ^ k))

/-- Slot index `(k - 1 - i) * k + (k - 1 - j)` strictly decreasing as `(i, j)` advances. -/
private def tribesSlot (k : Nat) (i j : Fin k) : Nat :=
  (k - 1 - i.val) * k + (k - 1 - j.val)

private theorem tribesSlot_lt {k : Nat} (i j : Fin k) : tribesSlot k i j < k * k := by
  have h1 : k - 1 - i.val ≤ k - 1 := by omega
  have h2 : k - 1 - j.val < k := by omega
  have h3 : (k - 1 - i.val) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k h1
  have h4 : (k - 1) * k + k = k * k := by
    cases k with
    | zero => exact i.elim0
    | succ k' => simp [Nat.succ_mul]
  dsimp only [tribesSlot]; omega

/-- Encode a `TribesTag k` into `Fin (k + k ^ k + k * k * k ^ k)`. -/
private def tribesEnc {k : Nat} :
    TribesTag k → Fin (k + k ^ k + k * k * k ^ k)
  | .acc i => ⟨i.val, by omega⟩
  | .rej ci => ⟨k + ci.val, by omega⟩
  | .scan i j ci =>
      ⟨k + k ^ k + tribesSlot k i j * k ^ k + ci.val, by
        have hs := tribesSlot_lt i j
        have h1 : (tribesSlot k i j + 1) * k ^ k ≤ k * k * k ^ k := Nat.mul_le_mul_right _ hs
        have h2 : tribesSlot k i j * k ^ k + k ^ k = (tribesSlot k i j + 1) * k ^ k := by ring
        have hci := ci.isLt
        omega⟩

/-- Decode `Fin (k + k ^ k + k * k * k ^ k)` back to `TribesTag k`. -/
private def tribesDec {k : Nat} (hk : 1 ≤ k) (u : Fin (k + k ^ k + k * k * k ^ k)) :
    TribesTag k :=
  if h1 : u.val < k then .acc ⟨u.val, h1⟩
  else if h2 : u.val < k + k ^ k then .rej ⟨u.val - k, by omega⟩
  else
    let K := k ^ k
    have hKpos : 0 < K := Nat.pow_pos hk
    let off := u.val - (k + K)
    let s := off / K
    let ci : Fin K := ⟨off % K, Nat.mod_lt off hKpos⟩
    let ri := s / k
    let rj := s % k
    have hi : k - 1 - ri < k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hk Nat.zero_lt_one)
    have hj : k - 1 - rj < k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hk Nat.zero_lt_one)
    .scan ⟨k - 1 - ri, hi⟩ ⟨k - 1 - rj, hj⟩ ci

private theorem tribesDec_enc {k : Nat} (hk : 1 ≤ k) (t : TribesTag k) :
    tribesDec hk (tribesEnc t) = t := by
  have hKpos : 0 < k ^ k := Nat.pow_pos hk
  cases t with
  | acc i => simp [tribesDec, tribesEnc, i.isLt]
  | rej ci =>
      have h1 : ¬ (k + ci.val < k) := by omega
      have h2 : k + ci.val < k + k ^ k := by have := ci.isLt; omega
      simp only [tribesDec, tribesEnc, h1, ↓reduceDIte, h2]
      congr 1; exact Fin.ext (by dsimp; omega)
  | scan i j ci =>
      have h1 : ¬ (k + k ^ k + tribesSlot k i j * k ^ k + ci.val < k) := by omega
      have h2 : ¬ (k + k ^ k + tribesSlot k i j * k ^ k + ci.val < k + k ^ k) := by omega
      simp only [tribesDec, tribesEnc, h1, h2, ↓reduceDIte]
      have hoff : k + k ^ k + tribesSlot k i j * k ^ k + ci.val - (k + k ^ k) =
          tribesSlot k i j * k ^ k + ci.val := by omega
      have hdiv : (tribesSlot k i j * k ^ k + ci.val) / k ^ k = tribesSlot k i j := by
        rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt ci.isLt, Nat.add_zero]
      have hmod : (tribesSlot k i j * k ^ k + ci.val) % k ^ k = ci.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ci.isLt]
      have hri : tribesSlot k i j / k = k - 1 - i.val := by
        dsimp only [tribesSlot]
        rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hrj : tribesSlot k i j % k = k - 1 - j.val := by
        dsimp only [tribesSlot]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      congr 1
      · apply Fin.ext; dsimp only; rw [hoff, hdiv, hri]; omega
      · apply Fin.ext; dsimp only; rw [hoff, hdiv, hrj]; omega
      · apply Fin.ext; dsimp only; rw [hoff, hmod]

private theorem tribesEnc_dec {k : Nat} (hk : 1 ≤ k) (u : Fin (k + k ^ k + k * k * k ^ k)) :
    tribesEnc (tribesDec hk u) = u := by
  have hKpos : 0 < k ^ k := Nat.pow_pos hk
  dsimp only [tribesDec]
  split_ifs with h1 h2
  · exact Fin.ext rfl
  · exact Fin.ext (by dsimp [tribesEnc]; omega)
  · apply Fin.ext
    dsimp only [tribesEnc, tribesSlot]
    set off := u.val - (k + k ^ k)
    have hoff_lt : off < k * k * k ^ k := by have := u.isLt; omega
    have hs_lt : off / k ^ k < k * k :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hoff_lt)
    set ri := off / k ^ k / k
    set rj := off / k ^ k % k
    have hri_lt : ri < k := Nat.div_lt_of_lt_mul hs_lt
    have hrj_lt : rj < k := Nat.mod_lt _ hk
    have hsub_inv : ∀ a : Nat, a < k → k - 1 - (k - 1 - a) = a := fun a ha => by omega
    rw [hsub_inv ri hri_lt, hsub_inv rj hrj_lt]
    have hs_eq : ri * k + rj = off / k ^ k := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ k
    have hoff_eq : off / k ^ k * k ^ k + off % k ^ k = off := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod off (k ^ k)
    rw [hs_eq]; omega

/-- **Section 4.2 Upper Bound (`afs24_sec4_2_tribes_conjDAG_width_ub`):** For every `k ≥ 1`,
`tribesFn k` has an explicit `ConjunctionDAG` of width at most `2 * k` (`O(√N)` for `N = k²`). -/
theorem afs24_sec4_2_tribes_conjDAG_width_ub {k : Nat} (hk : 1 ≤ k) :
    ∃ D : ConjunctionDAG (k * k) Bool, D.ComputesFn (tribesFn k) ∧ D.width ≤ 2 * k := by
  classical
  have hKpos : 0 < k ^ k := Nat.pow_pos hk
  let eC : (Fin k → Fin k) ≃ Fin (k ^ k) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin])
  let N := k + k ^ k + k * k * k ^ k
  have hNpos : 0 < N := by dsimp only [N]; omega
  let tagLabel : TribesTag k → PartialAssign (k * k)
    | .acc i => fun v => if ((blockEquiv k k).symm v).1 = i then some true else none
    | .rej ci => fun v =>
        if ((blockEquiv k k).symm v).2 = eC.symm ci ((blockEquiv k k).symm v).1 then some false
        else none
    | .scan i j ci => fun v =>
        let p := (blockEquiv k k).symm v
        if p.1.val < i.val then
          if p.2 = eC.symm ci p.1 then some false else none
        else if p.1 = i ∧ p.2.val < j.val then some true
        else none
  let tagStep : TribesTag k → Sum Bool (Fin (k * k) × Fin N × Fin N)
    | .acc _ => .inl true
    | .rej _ => .inl false
    | .scan i j ci =>
        let ci' := eC (fun r => if r = i then j else eC.symm ci r)
        let ch0 := if hi : i.val + 1 < k then tribesEnc (.scan ⟨i.val + 1, hi⟩ ⟨0, hk⟩ ci')
          else tribesEnc (.rej ci')
        let ch1 := if hj : j.val + 1 < k then tribesEnc (.scan i ⟨j.val + 1, hj⟩ ci)
          else tribesEnc (.acc i)
        .inr (blockIdx k i j, ch0, ch1)
  have hroot : tagLabel (tribesDec hk ⟨N - 1, Nat.sub_lt hNpos Nat.zero_lt_one⟩) =
      PartialAssign.empty (k * k) := by
    have hslot0 : tribesSlot k ⟨0, hk⟩ ⟨0, hk⟩ = k * k - 1 := by
      dsimp only [tribesSlot]; cases k with
      | zero => omega
      | succ k' => simp [Nat.mul_succ, Nat.succ_mul]
    have heq : (⟨N - 1, by omega⟩ : Fin N) =
        tribesEnc (.scan ⟨0, hk⟩ ⟨0, hk⟩ ⟨k ^ k - 1, by omega⟩) := by
      apply Fin.ext; dsimp only [tribesEnc, N]; rw [hslot0]
      have hmul : (k * k - 1) * k ^ k + k ^ k = k * k * k ^ k := by
        cases hkk : k * k with
        | zero => have : 0 < k * k := Nat.mul_pos hk hk; omega
        | succ m => simp [Nat.succ_mul]
      omega
    rw [heq, tribesDec_enc]; funext v
    dsimp only [tagLabel, PartialAssign.empty]
    simp only [Nat.not_lt_zero, and_false, ↓reduceIte]
  let D : ConjunctionDAG (k * k) Bool :=
    { numNodes := N, hPos := hNpos
      label := fun u => tagLabel (tribesDec hk u), label_root := hroot
      step := fun u => tagStep (tribesDec hk u)
      acyclic := fun u v c0 c1 h => by
        have hu_eq : u = tribesEnc (tribesDec hk u) := (tribesEnc_dec hk u).symm
        cases hd : tribesDec hk u with
        | acc _ => simp [hd, tagStep] at h
        | rej _ => simp [hd, tagStep] at h
        | scan i j ci =>
            simp only [hd, tagStep, Sum.inr.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩
            rw [hu_eq, hd]; dsimp only [tribesEnc]
            constructor
            · split_ifs with hi
              · dsimp only [tribesEnc]
                have hlt : tribesSlot k ⟨i.val + 1, hi⟩ ⟨0, hk⟩ < tribesSlot k i j := by
                  dsimp only [tribesSlot]
                  have hsub : k - 1 - i.val = (k - 1 - (i.val + 1)) + 1 := by omega
                  rw [hsub, Nat.add_mul, Nat.one_mul]; omega
                have hmul : tribesSlot k ⟨i.val + 1, hi⟩ ⟨0, hk⟩ * k ^ k + k ^ k ≤
                    tribesSlot k i j * k ^ k := by
                  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have hci' := (eC (fun r => if r = i then j else eC.symm ci r)).isLt
                omega
              · dsimp only [tribesEnc]
                have hci' := (eC (fun r => if r = i then j else eC.symm ci r)).isLt; omega
            · split_ifs with hj
              · dsimp only [tribesEnc]
                have hlt : tribesSlot k i ⟨j.val + 1, hj⟩ < tribesSlot k i j := by
                  dsimp only [tribesSlot]; omega
                have hmul : tribesSlot k i ⟨j.val + 1, hj⟩ * k ^ k + k ^ k ≤
                    tribesSlot k i j * k ^ k := by
                  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have hci := ci.isLt; omega
              · dsimp only [tribesEnc]; have := i.isLt; omega
      step_subset := fun u v c0 c1 h => by
        cases hd : tribesDec hk u with
        | acc _ => simp [hd, tagStep] at h
        | rej _ => simp [hd, tagStep] at h
        | scan i j ci =>
            simp only [hd, tagStep, Sum.inr.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            constructor
            · intro w bit hwb
              have hpw : blockIdx k ((blockEquiv k k).symm w).1 ((blockEquiv k k).symm w).2 = w :=
                (blockEquiv k k).apply_symm_apply w
              split_ifs at hwb with hi
              · rw [tribesDec_enc] at hwb; dsimp only [tagLabel] at hwb ⊢
                rw [Equiv.symm_apply_apply] at hwb
                set p := (blockEquiv k k).symm w
                by_cases hlt : p.1.val < i.val
                · have hne : p.1 ≠ i := fun he => by rw [he] at hlt; omega
                  have hlt' : p.1.val < i.val + 1 := by omega
                  simp only [hlt', hne, ↓reduceIte] at hwb
                  simp only [hlt, ↓reduceIte]; exact Or.inr hwb
                · by_cases heq : p.1 = i
                  · have hlt' : i.val < i.val + 1 := Nat.lt_succ_self _
                    simp only [heq, hlt', ↓reduceIte] at hwb
                    by_cases hp2 : p.2 = j
                    · simp only [hp2, ↓reduceIte, Option.some.injEq] at hwb
                      exact Or.inl ⟨by rw [← hpw, heq, hp2], hwb.symm⟩
                    · simp [hp2] at hwb
                  · have hnlt' : ¬ (p.1.val < i.val + 1) := by
                      have : p.1.val ≠ i.val := fun h' => heq (Fin.ext h'); omega
                    simp [hnlt', Nat.not_lt_zero] at hwb
              · rw [tribesDec_enc] at hwb; dsimp only [tagLabel] at hwb ⊢
                rw [Equiv.symm_apply_apply] at hwb
                set p := (blockEquiv k k).symm w
                by_cases hlt : p.1.val < i.val
                · have hne : p.1 ≠ i := fun he => by rw [he] at hlt; omega
                  simp only [hne, ↓reduceIte] at hwb
                  simp only [hlt, ↓reduceIte]; exact Or.inr hwb
                · have heq : p.1 = i := Fin.ext (by omega)
                  simp only [heq, ↓reduceIte] at hwb
                  by_cases hp2 : p.2 = j
                  · simp only [hp2, ↓reduceIte, Option.some.injEq] at hwb
                    exact Or.inl ⟨by rw [← hpw, heq, hp2], hwb.symm⟩
                  · simp [hp2] at hwb
            · intro w bit hwb
              have hpw : blockIdx k ((blockEquiv k k).symm w).1 ((blockEquiv k k).symm w).2 = w :=
                (blockEquiv k k).apply_symm_apply w
              split_ifs at hwb with hj
              · rw [tribesDec_enc] at hwb; dsimp only [tagLabel] at hwb ⊢
                set p := (blockEquiv k k).symm w
                by_cases hlt : p.1.val < i.val
                · simp only [hlt, ↓reduceIte] at hwb ⊢; exact Or.inr hwb
                · simp only [hlt, ↓reduceIte] at hwb ⊢
                  by_cases hp1 : p.1 = i
                  · by_cases hp2 : p.2.val < j.val
                    · have hp2' : p.2.val < j.val + 1 := by omega
                      simp only [hp1, hp2', and_self, ↓reduceIte] at hwb
                      simp only [hp1, hp2, and_self, ↓reduceIte]; exact Or.inr hwb
                    · by_cases hp2eq : p.2 = j
                      · have hp2' : p.2.val < j.val + 1 := by rw [hp2eq]; omega
                        simp only [hp1, hp2', and_self, ↓reduceIte, Option.some.injEq] at hwb
                        exact Or.inl ⟨by rw [← hpw, hp1, hp2eq], hwb.symm⟩
                      · have hnlt : ¬ (p.2.val < j.val + 1) := by
                          have : p.2.val ≠ j.val := fun h' => hp2eq (Fin.ext h'); omega
                        simp [hp1, hnlt] at hwb
                  · simp [hp1] at hwb
              · rw [tribesDec_enc] at hwb; dsimp only [tagLabel] at hwb ⊢
                set p := (blockEquiv k k).symm w
                by_cases hp1 : p.1 = i
                · simp only [hp1, ↓reduceIte, Option.some.injEq] at hwb
                  by_cases hp2 : p.2.val < j.val
                  · simp only [hp1, Nat.lt_irrefl, ↓reduceIte, hp2, and_self]
                    exact Or.inr (by rw [hwb])
                  · exact Or.inl ⟨by rw [← hpw, hp1, Fin.ext (by omega : p.2.val = j.val)], hwb.symm⟩
                · simp [hp1] at hwb }
  refine ⟨D, ?_, ?_⟩
  · intro u out hstep x hx
    dsimp only [D] at hstep hx
    cases hd : tribesDec hk u with
    | acc i =>
        simp only [hd, tagStep, Sum.inl.injEq] at hstep; subst hstep
        simp only [tribesFn, decide_eq_true_eq]
        refine ⟨i, fun j => hx (blockIdx k i j) true ?_⟩
        rw [hd]; dsimp only [tagLabel]
        change (if ((blockEquiv k k).symm ((blockEquiv k k) (i, j))).1 = i then some true else none) =
          some true
        rw [(blockEquiv k k).symm_apply_apply]; simp
    | rej ci =>
        simp only [hd, tagStep, Sum.inl.injEq] at hstep; subst hstep
        simp only [tribesFn, decide_eq_false_iff_not, not_exists, not_forall]
        intro i; refine ⟨eC.symm ci i, ?_⟩
        have h0 : x (blockIdx k i (eC.symm ci i)) = false := by
          apply hx (blockIdx k i (eC.symm ci i)) false
          rw [hd]; dsimp only [tagLabel]
          change (if ((blockEquiv k k).symm ((blockEquiv k k) (i, eC.symm ci i))).2 =
            eC.symm ci ((blockEquiv k k).symm ((blockEquiv k k) (i, eC.symm ci i))).1
            then some false else none) = some false
          rw [(blockEquiv k k).symm_apply_apply]; simp
        simp [h0]
    | scan _ _ _ => simp [hd, tagStep] at hstep
  · refine Finset.sup_le fun u _ => ?_
    dsimp only [D]
    cases hd : tribesDec hk u with
    | acc i =>
        have hsub : (tagLabel (.acc i)).support ⊆
            Finset.univ.image (fun j : Fin k => blockIdx k i j) := by
          intro w hw
          simp only [PartialAssign.support, Finset.mem_filter, Finset.mem_univ, true_and,
            tagLabel] at hw
          by_cases hp : ((blockEquiv k k).symm w).1 = i
          · exact Finset.mem_image.mpr ⟨((blockEquiv k k).symm w).2, Finset.mem_univ _, by
              rw [← hp]; exact (blockEquiv k k).apply_symm_apply w⟩
          · simp [hp] at hw
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp; omega))
    | rej ci =>
        have hsub : (tagLabel (.rej ci)).support ⊆
            Finset.univ.image (fun i : Fin k => blockIdx k i (eC.symm ci i)) := by
          intro w hw
          simp only [PartialAssign.support, Finset.mem_filter, Finset.mem_univ, true_and,
            tagLabel] at hw
          by_cases hp : ((blockEquiv k k).symm w).2 = eC.symm ci ((blockEquiv k k).symm w).1
          · exact Finset.mem_image.mpr ⟨((blockEquiv k k).symm w).1, Finset.mem_univ _, by
              rw [← hp]; exact (blockEquiv k k).apply_symm_apply w⟩
          · simp [hp] at hw
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp; omega))
    | scan i j ci =>
        have hsub : (tagLabel (.scan i j ci)).support ⊆
            Finset.univ.image (fun r : Fin k => blockIdx k r (eC.symm ci r)) ∪
            Finset.univ.image (fun col : Fin k => blockIdx k i col) := by
          intro w hw
          simp only [PartialAssign.support, Finset.mem_filter, Finset.mem_univ, true_and,
            tagLabel] at hw
          set p := (blockEquiv k k).symm w
          rw [Finset.mem_union]
          by_cases hlt : p.1.val < i.val
          · simp only [hlt, ↓reduceIte] at hw
            by_cases hp2 : p.2 = eC.symm ci p.1
            · left; exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, by
                rw [← hp2]; exact (blockEquiv k k).apply_symm_apply w⟩
            · simp [hp2] at hw
          · simp only [hlt, ↓reduceIte] at hw
            by_cases hcond : p.1 = i ∧ p.2.val < j.val
            · right; exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, by
                rw [← hcond.1]; exact (blockEquiv k k).apply_symm_apply w⟩
            · simp only [hcond, ↓reduceIte] at hw; cases hw
        have hc1 : (Finset.univ.image (fun r : Fin k => blockIdx k r (eC.symm ci r))).card ≤ k :=
          Finset.card_image_le.trans (by simp)
        have hc2 : (Finset.univ.image (fun col : Fin k => blockIdx k i col)).card ≤ k :=
          Finset.card_image_le.trans (by simp)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        dsimp only [PartialAssign.supportCard]; omega

/-! ### Section 4.4: Theorems 4.1, 4.2, and 4.3 (Conjunction-DAG Dichotomy) -/

/-- Project a partial assignment `ρ : PartialAssign (n * m)` through a blockwise projection
`proj : Fin n → Bool → Assignment m`. -/
noncomputable def projPartialAssign {n m : Nat} (proj : Fin n → Bool → Assignment m)
    (ρ : PartialAssign (n * m)) : PartialAssign n := by
  classical
  exact fun i =>
    let ok0 := decide ((ρ.block i).agrees (proj i false))
    let ok1 := decide ((ρ.block i).agrees (proj i true))
    if ok0 && ok1 then none
    else if ok0 then some false
    else if ok1 then some true
    else none

/-- For any satisfiable `ρ` under `applyBlockProj proj`, `projPartialAssign proj ρ` captures
exact agreement with `applyBlockProj proj x`. -/
theorem projPartialAssign_agrees_iff {n m : Nat} (proj : Fin n → Bool → Assignment m)
    {ρ : PartialAssign (n * m)} (hreach : ∃ x₀ : Assignment n, ρ.agrees (applyBlockProj proj x₀))
    (x : Assignment n) :
    ρ.agrees (applyBlockProj proj x) ↔ (projPartialAssign proj ρ).agrees x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hreach
  have hblk_iff : ∀ y : Assignment n,
      ρ.agrees (applyBlockProj proj y) ↔ ∀ i : Fin n, (ρ.block i).agrees (proj i (y i)) := by
    intro y
    constructor
    · intro hy i j b hjb
      have h1 : extractBlock (applyBlockProj proj y) i j = b := hy (blockIdx m i j) b hjb
      rwa [applyBlockProj, extractBlock_assembleBlocks] at h1
    · intro hy v b hvb
      have hm : 0 < m := by
        by_contra h
        have h0 : m = 0 := by omega
        have hlt : v.val < 0 := by simpa [h0] using v.isLt
        exact Nat.not_lt_zero _ hlt
      let p := (blockEquiv n m).symm v
      have hp : blockIdx m p.1 p.2 = v := (blockEquiv n m).apply_symm_apply v
      have h1 : (ρ.block p.1) p.2 = some b := by simpa [PartialAssign.block, hp] using hvb
      have h2 := hy p.1 p.2 b h1
      simpa [applyBlockProj, assembleBlocks, p] using h2
  rw [hblk_iff x]
  have hx₀' := (hblk_iff x₀).mp hx₀
  constructor
  · intro hx i b hb
    dsimp only [projPartialAssign] at hb
    have hxi := hx i
    by_cases h0 : (ρ.block i).agrees (proj i false) <;>
      by_cases h1 : (ρ.block i).agrees (proj i true)
    · simp [h0, h1] at hb
    · simp only [h0, h1, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at hb
      subst hb
      cases hxi' : x i
      · rfl
      · rw [hxi'] at hxi; exact absurd hxi h1
    · simp only [h0, h1, decide_false, decide_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at hb
      subst hb
      cases hxi' : x i
      · rw [hxi'] at hxi; exact absurd hxi h0
      · rfl
    · cases hx0i : x₀ i
      · exact absurd (by simpa [hx0i] using hx₀' i) h0
      · exact absurd (by simpa [hx0i] using hx₀' i) h1
  · intro hx i
    by_cases h0 : (ρ.block i).agrees (proj i false) <;>
      by_cases h1 : (ρ.block i).agrees (proj i true)
    · cases x i <;> assumption
    · have hfalse : x i = false := hx i false (by simp [projPartialAssign, h0, h1])
      rw [hfalse]; exact h0
    · have htrue : x i = true := hx i true (by simp [projPartialAssign, h0, h1])
      rw [htrue]; exact h1
    · cases hx0i : x₀ i
      · exact absurd (by simpa [hx0i] using hx₀' i) h0
      · exact absurd (by simpa [hx0i] using hx₀' i) h1

/-- Support of `projPartialAssign proj ρ` is contained in `ρ.touchedBlocks`. -/
theorem projPartialAssign_support_subset {n m : Nat} (proj : Fin n → Bool → Assignment m)
    (ρ : PartialAssign (n * m)) :
    (projPartialAssign proj ρ).support ⊆ ρ.touchedBlocks := by
  classical
  intro i hi
  by_contra hni
  have hemp : ∀ j : Fin m, ρ (blockIdx m i j) = none := by
    intro j
    cases h : ρ (blockIdx m i j)
    · rfl
    · exfalso
      apply hni
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, by simp [h]⟩⟩
  have h0 : (ρ.block i).agrees (proj i false) := fun j b h => by
    dsimp only [PartialAssign.block] at h; rw [hemp j] at h; cases h
  have h1 : (ρ.block i).agrees (proj i true) := fun j b h => by
    dsimp only [PartialAssign.block] at h; rw [hemp j] at h; cases h
  have hnone : projPartialAssign proj ρ i = none := by simp [projPartialAssign, h0, h1]
  simp [PartialAssign.support, hnone] at hi

/-- Helper predicate: node `u` of `D` survives under blockwise projection `proj`. -/
private def DagSurv {n m : Nat} {α : Type} (D : ConjunctionDAG (n * m) α)
    (proj : Fin n → Bool → Assignment m) (u : Fin D.numNodes) : Prop :=
  ∃ x : Assignment n, (D.label u).agrees (applyBlockProj proj x)

/-- Helper predicate: branch `b` of query `v` at node `u` is reachable under `proj`. -/
private def DagCanBranch {n m : Nat} {α : Type} (D : ConjunctionDAG (n * m) α)
    (proj : Fin n → Bool → Assignment m) (u : Fin D.numNodes) (v : Fin (n * m)) (b : Bool) : Prop :=
  ∃ x : Assignment n, (D.label u).agrees (applyBlockProj proj x) ∧ applyBlockProj proj x v = b

-- Top-level topological bypass map contracting one-branch surviving nodes of `D` under `proj`.
private noncomputable def dagRedirect {n m : Nat} {α : Type} (D : ConjunctionDAG (n * m) α)
    (proj : Fin n → Bool → Assignment m) (u : Fin D.numNodes) : Fin D.numNodes := by
  classical
  exact match _h : D.step u with
    | .inl _ => u
    | .inr (v, c0, c1) =>
        if DagSurv D proj u then
          if DagCanBranch D proj u v false ∧ DagCanBranch D proj u v true then u
          else if DagCanBranch D proj u v false then dagRedirect D proj c0
          else dagRedirect D proj c1
        else u
termination_by u.val
decreasing_by
  · exact (D.acyclic u v c0 c1 _h).1
  · exact (D.acyclic u v c0 c1 _h).2

/-- Monotonicity of `projPartialAssign` on any block `i` where parent agreement implies child
agreement. -/
private theorem projPartialAssign_mono_block {n m : Nat} (proj : Fin n → Bool → Assignment m)
    {ρ_u ρ_c : PartialAssign (n * m)} {i : Fin n} {bit : Bool}
    (hSu : ∃ x : Assignment n, ρ_u.agrees (applyBlockProj proj x))
    (himp : ∀ w : Assignment m, (ρ_u.block i).agrees w → (ρ_c.block i).agrees w)
    (hbit : projPartialAssign proj ρ_c i = some bit) :
    projPartialAssign proj ρ_u i = some bit := by
  have hSu_blk : (ρ_u.block i).agrees (proj i false) ∨ (ρ_u.block i).agrees (proj i true) := by
    obtain ⟨xu, hxu⟩ := hSu
    cases hxi : xu i
    · left; intro j b hjb
      have h1 : extractBlock (applyBlockProj proj xu) i j = b := hxu (blockIdx m i j) b hjb
      rw [applyBlockProj, extractBlock_assembleBlocks, hxi] at h1; exact h1
    · right; intro j b hjb
      have h1 : extractBlock (applyBlockProj proj xu) i j = b := hxu (blockIdx m i j) b hjb
      rw [applyBlockProj, extractBlock_assembleBlocks, hxi] at h1; exact h1
  dsimp only [projPartialAssign] at hbit ⊢
  by_cases hu0 : (ρ_u.block i).agrees (proj i false) <;>
    by_cases hu1 : (ρ_u.block i).agrees (proj i true)
  · have hc0 := himp _ hu0; have hc1 := himp _ hu1; simp [hc0, hc1] at hbit
  · have hc0 := himp _ hu0
    by_cases hc1 : (ρ_c.block i).agrees (proj i true)
    · simp [hc0, hc1] at hbit
    · simp [hc0, hc1] at hbit; subst hbit; simp [hu0, hu1]
  · have hc1 := himp _ hu1
    by_cases hc0 : (ρ_c.block i).agrees (proj i false)
    · simp [hc0, hc1] at hbit
    · simp [hc0, hc1] at hbit; subst hbit; simp [hu0, hu1]
  · rcases hSu_blk with h | h
    · exact absurd h hu0
    · exact absurd h hu1

/-- Specification of `dagRedirect`: preserves survivability, is idempotent, never increases index,
and projects labels monotonically. -/
private theorem dagRedirect_spec {n m : Nat} {α : Type} (D : ConjunctionDAG (n * m) α)
    (proj : Fin n → Bool → Assignment m) :
    ∀ (u : Fin D.numNodes), DagSurv D proj u →
      (dagRedirect D proj u).val ≤ u.val ∧
      DagSurv D proj (dagRedirect D proj u) ∧
      dagRedirect D proj (dagRedirect D proj u) = dagRedirect D proj u ∧
      (∀ i b, projPartialAssign proj (D.label (dagRedirect D proj u)) i = some b →
        projPartialAssign proj (D.label u) i = some b) := by
  classical
  suffices h : ∀ (t : Nat) (u : Fin D.numNodes), u.val = t → DagSurv D proj u →
      (dagRedirect D proj u).val ≤ u.val ∧
      DagSurv D proj (dagRedirect D proj u) ∧
      dagRedirect D proj (dagRedirect D proj u) = dagRedirect D proj u ∧
      (∀ i b, projPartialAssign proj (D.label (dagRedirect D proj u)) i = some b →
        projPartialAssign proj (D.label u) i = some b) from
    fun u hu => h u.val u rfl hu
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
      intro u hut hSu
      have hsub_of_imp : ∀ {w : Fin D.numNodes}, DagSurv D proj w →
          (∀ x : Assignment n, (D.label u).agrees (applyBlockProj proj x) →
            (D.label w).agrees (applyBlockProj proj x)) →
          ∀ i b, projPartialAssign proj (D.label w) i = some b →
            projPartialAssign proj (D.label u) i = some b := by
        intro w hSw himp i b hwb
        by_contra hne
        obtain ⟨x₀, hx₀⟩ := hSu
        have hx₀' := (projPartialAssign_agrees_iff proj ⟨x₀, hx₀⟩ x₀).mp hx₀
        let x : Assignment n := fun i' => if i' = i then !b else x₀ i'
        have hx_ag : (projPartialAssign proj (D.label u)).agrees x := by
          intro i' c hic; dsimp only [x]
          by_cases hi : i' = i
          · subst hi; cases hc : c <;> cases hb' : b <;> simp_all
          · simp only [hi, ↓reduceIte]; exact hx₀' i' c hic
        have hx_u := (projPartialAssign_agrees_iff proj ⟨x₀, hx₀⟩ x).mpr hx_ag
        have hx_w := (projPartialAssign_agrees_iff proj hSw x).mp (himp x hx_u)
        have hxi := hx_w i b hwb; simp [x] at hxi
      cases hstep : D.step u with
      | inl out =>
          have heq : dagRedirect D proj u = u := by unfold dagRedirect; rw [hstep]
          rw [heq]; exact ⟨Nat.le_refl _, hSu, heq, fun _ _ h => h⟩
      | inr triple =>
          rcases triple with ⟨v, c0, c1⟩
          have hlt := D.acyclic u v c0 c1 hstep
          have hss := D.step_subset u v c0 c1 hstep
          by_cases h0 : DagCanBranch D proj u v false <;>
            by_cases h1 : DagCanBranch D proj u v true
          · have heq : dagRedirect D proj u = u := by
              unfold dagRedirect; rw [hstep]; simp [hSu, h0, h1]
            rw [heq]; exact ⟨Nat.le_refl _, hSu, heq, fun _ _ h => h⟩
          · have heq : dagRedirect D proj u = dagRedirect D proj c0 := by
              conv_lhs => unfold dagRedirect
              rw [hstep]; simp [hSu, h0, h1]
            have himp0 : ∀ x, (D.label u).agrees (applyBlockProj proj x) →
                (D.label c0).agrees (applyBlockProj proj x) := by
              intro x hxu j bit hjb
              rcases hss.1 j bit hjb with ⟨rfl, rfl⟩ | hlu
              · cases hvx : applyBlockProj proj x j
                · rfl
                · exact absurd ⟨x, hxu, hvx⟩ h1
              · exact hxu j bit hlu
            obtain ⟨x0, hx0, _⟩ := h0
            have hSc0 : DagSurv D proj c0 := ⟨x0, himp0 x0 hx0⟩
            have ⟨hval, hSr, hid, hsub⟩ := ih c0.val (by omega) c0 rfl hSc0
            rw [heq]
            exact ⟨hval.trans (Nat.le_of_lt hlt.1), hSr, hid,
              fun i b hb => hsub_of_imp hSc0 himp0 i b (hsub i b hb)⟩
          · have heq : dagRedirect D proj u = dagRedirect D proj c1 := by
              conv_lhs => unfold dagRedirect
              rw [hstep]; simp [hSu, h0, h1]
            have himp1 : ∀ x, (D.label u).agrees (applyBlockProj proj x) →
                (D.label c1).agrees (applyBlockProj proj x) := by
              intro x hxu j bit hjb
              rcases hss.2 j bit hjb with ⟨rfl, rfl⟩ | hlu
              · cases hvx : applyBlockProj proj x j
                · exact absurd ⟨x, hxu, hvx⟩ h0
                · rfl
              · exact hxu j bit hlu
            obtain ⟨x1, hx1, _⟩ := h1
            have hSc1 : DagSurv D proj c1 := ⟨x1, himp1 x1 hx1⟩
            have ⟨hval, hSr, hid, hsub⟩ := ih c1.val (by omega) c1 rfl hSc1
            rw [heq]
            exact ⟨hval.trans (Nat.le_of_lt hlt.2), hSr, hid,
              fun i b hb => hsub_of_imp hSc1 himp1 i b (hsub i b hb)⟩
          · obtain ⟨x0, hx0⟩ := hSu
            cases hvx : applyBlockProj proj x0 v
            · exact absurd ⟨x0, hx0, hvx⟩ h0
            · exact absurd ⟨x0, hx0, hvx⟩ h1

/-- **Theorem 4.1 (Conjunction-DAG Width Lifting for Resistant Gadgets):** If `g` is resistant
and `D : ConjunctionDAG (n * m) α` of size `S = D.size` solves `R ⋄ g`, then there exists
`D' : ConjunctionDAG n α` solving `R` of width at most `(2 * m) * (Nat.log 2 S + 1)`. -/
theorem afs24_thm4_1_resistant_conjDAG_width {n m : Nat} {α : Type}
    {R : Assignment n → α → Prop} {g : Assignment m → Bool} (hg : IsResistant g)
    (D : ConjunctionDAG (n * m) α) (hD : D.SolvesRel (blockComposeRel R g)) :
    ∃ D' : ConjunctionDAG n α,
      D'.SolvesRel R ∧ D'.width ≤ (2 * m) * (Nat.log 2 D.size + 1) := by
  classical
  have hm : 0 < m := hg.pos_arity
  let M := 2 * m
  have hM2 : 2 ≤ M := by omega
  let r := M * (Nat.log 2 D.size + 1)
  let badNodes : List (Fin D.numNodes) :=
    (List.finRange D.numNodes).filter fun u => decide (r ≤ (D.label u).touchedBlocks.card)
  let survives : Fin D.numNodes → (Fin n → Fin M) → Prop := fun u ω =>
    DagSurv D (fun i => resistantBlockProj hg (ω i)) u
  let forbid : Fin D.numNodes → Fin n → Fin M := fun u i =>
    if h : ∃ j : Fin m, (D.label u (blockIdx m i j)).isSome then
      coordBitCode (Classical.choose h) !((D.label u (blockIdx m i (Classical.choose h))).get
        (Classical.choose_spec h))
    else ⟨0, by omega⟩
  have hkill : ∀ u ∈ badNodes, r ≤ (D.label u).touchedBlocks.card ∧
      ∀ ω, survives u ω → ∀ i ∈ (D.label u).touchedBlocks, ω i ≠ forbid u i := by
    intro u hu
    refine ⟨of_decide_eq_true (List.mem_filter.mp hu).2, fun ω ⟨x, hx⟩ i hi heq => ?_⟩
    have hex : ∃ j : Fin m, (D.label u (blockIdx m i j)).isSome := (Finset.mem_filter.mp hi).2
    dsimp only [forbid] at heq; simp only [hex, ↓reduceDIte] at heq
    let j := Classical.choose hex; let hj := Classical.choose_spec hex
    let val := (D.label u (blockIdx m i j)).get hj
    have hag := hx (blockIdx m i j) val (Option.some_get hj).symm
    have hproj_val : applyBlockProj (fun i' => resistantBlockProj hg (ω i')) x (blockIdx m i j) =
        !val := by
      change extractBlock (applyBlockProj (fun i' => resistantBlockProj hg (ω i')) x) i j = !val
      rw [applyBlockProj, extractBlock_assembleBlocks, heq]
      exact resistantBlockProj_coordBitCode hg j (!val) (x i)
    rw [hproj_val] at hag; cases val <;> simp at hag
  have hcnt : badNodes.length * (M - 1) ^ r < M ^ r :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans
      (by simp [ConjunctionDAG.size]))) (card_mul_pred_pow_lt_pow hM2 D.hPos)
  obtain ⟨ω, hω⟩ := exists_killing_choice (by omega : 1 ≤ M) badNodes survives
    (fun u => (D.label u).touchedBlocks) forbid hkill hcnt
  let proj : Fin n → Bool → Assignment m := fun i => resistantBlockProj hg (ω i)
  have hSurv_width : ∀ u, DagSurv D proj u → (projPartialAssign proj (D.label u)).supportCard < r := by
    intro u hu
    have hlt : (D.label u).touchedBlocks.card < r := by
      by_contra hge
      exact hω u (List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true (by omega)⟩) hu
    exact (Finset.card_le_card (projPartialAssign_support_subset proj (D.label u))).trans_lt hlt
  have hSroot : DagSurv D proj D.root :=
    ⟨fun _ => false, by rw [ConjunctionDAG.root, D.label_root]; exact PartialAssign.agrees_empty _⟩
  let root' := dagRedirect D proj D.root
  have hroot'_spec := dagRedirect_spec D proj D.root hSroot
  let kept : List (Fin D.numNodes) :=
    (List.finRange D.numNodes).filter fun u =>
      decide (u.val ≤ root'.val ∧ DagSurv D proj u ∧ dagRedirect D proj u = u)
  have hroot'_mem : root' ∈ kept := List.mem_filter.mpr
    ⟨List.mem_finRange root', decide_eq_true ⟨Nat.le_refl _, hroot'_spec.2.1, hroot'_spec.2.2.1⟩⟩
  have hkept_pos : 0 < kept.length := List.length_pos_of_mem hroot'_mem
  have hkept_sorted : kept.Pairwise (fun a b => a.val < b.val) :=
    List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      simp only [List.getElem_finRange]; exact hij)
  have hkept_lt : ∀ (i j : Fin kept.length), i.val < j.val → kept[i.val].val < kept[j.val].val :=
    fun i j hij => (List.pairwise_iff_getElem.mp hkept_sorted) i.val j.val i.isLt j.isLt hij
  have hkept_inj : ∀ (i j : Fin kept.length), kept[i.val] = kept[j.val] → i = j := by
    intro i j heq; by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := hkept_lt i j hlt; rw [heq] at this; exact Nat.lt_irrefl _ this
    · have := hkept_lt j i hgt; rw [heq] at this; exact Nat.lt_irrefl _ this
  have hkept_last : kept[kept.length - 1]'(by omega) = root' := by
    have hlast_mem : kept[kept.length - 1]'(by omega) ∈ kept := List.getElem_mem _
    have hle_root : (kept[kept.length - 1]'(by omega)).val ≤ root'.val :=
      (of_decide_eq_true (List.mem_filter.mp hlast_mem).2).1
    obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hroot'_mem
    by_cases heq : idx = kept.length - 1
    · subst heq; exact hidx_eq
    · have hlt_idx : idx < kept.length - 1 := by omega
      have hstrict := hkept_lt ⟨idx, hidx⟩ ⟨kept.length - 1, by omega⟩ hlt_idx
      dsimp only at hstrict; rw [hidx_eq] at hstrict; omega
  let idxOf (w : Fin D.numNodes) (hw : w ∈ kept) : Fin kept.length :=
    ⟨kept.idxOf w, List.idxOf_lt_length_iff.mpr hw⟩
  have hidxOf_get : ∀ w (hw : w ∈ kept), kept[(idxOf w hw).val] = w := fun _ _ => List.getElem_idxOf _
  have hidxOf_self : ∀ (kIdx : Fin kept.length) (hk : kept[kIdx.val] ∈ kept),
      idxOf kept[kIdx.val] hk = kIdx := fun kIdx hk => hkept_inj _ _ (hidxOf_get _ hk)
  have hidxOf_lt : ∀ {w₁ w₂ : Fin D.numNodes} (h1 : w₁ ∈ kept) (h2 : w₂ ∈ kept),
      w₁.val < w₂.val → (idxOf w₁ h1).val < (idxOf w₂ h2).val := by
    intro w₁ w₂ h1 h2 hlt; by_contra hge
    by_cases heq : (idxOf w₁ h1).val = (idxOf w₂ h2).val
    · have hweq : w₁ = w₂ := by
        have := congrArg (fun k : Fin kept.length => kept[k.val]) (Fin.ext heq)
        simpa [hidxOf_get w₁ h1, hidxOf_get w₂ h2] using this
      rw [hweq] at hlt; exact Nat.lt_irrefl _ hlt
    · have := hkept_lt (idxOf w₂ h2) (idxOf w₁ h1) (by omega)
      rw [hidxOf_get w₂ h2, hidxOf_get w₁ h1] at this; omega
  have hkept_branch : ∀ u ∈ kept, ∀ v c0 c1, D.step u = .inr (v, c0, c1) →
      DagCanBranch D proj u v false ∧ DagCanBranch D proj u v true ∧
      dagRedirect D proj c0 ∈ kept ∧ dagRedirect D proj c1 ∈ kept ∧
      (dagRedirect D proj c0).val < u.val ∧ (dagRedirect D proj c1).val < u.val := by
    intro u hu v c0 c1 hstep
    obtain ⟨hule, hSu, hred⟩ := of_decide_eq_true (List.mem_filter.mp hu).2
    have hlt := D.acyclic u v c0 c1 hstep
    have hss := D.step_subset u v c0 c1 hstep
    have hboth : DagCanBranch D proj u v false ∧ DagCanBranch D proj u v true := by
      by_contra hnb
      have hred_eq : dagRedirect D proj u = u := hred
      unfold dagRedirect at hred_eq; rw [hstep] at hred_eq
      by_cases h0 : DagCanBranch D proj u v false
      · have h1 : ¬ DagCanBranch D proj u v true := fun h1 => hnb ⟨h0, h1⟩
        simp only [hSu, h0, h1, and_false, ↓reduceIte] at hred_eq
        obtain ⟨x0, hx0, hv0⟩ := h0
        have hSc0 : DagSurv D proj c0 := ⟨x0, fun j b hjb => by
          rcases hss.1 j b hjb with ⟨rfl, rfl⟩ | hlu; exact hv0; exact hx0 j b hlu⟩
        have hc0le := (dagRedirect_spec D proj c0 hSc0).1
        rw [hred_eq] at hc0le; omega
      · have h1 : DagCanBranch D proj u v true := by
          obtain ⟨x0, hx0⟩ := hSu; cases hvx : applyBlockProj proj x0 v
          · exact absurd ⟨x0, hx0, hvx⟩ h0
          · exact ⟨x0, hx0, hvx⟩
        simp only [hSu, h0, h1, false_and, ↓reduceIte] at hred_eq
        obtain ⟨x1, hx1, hv1⟩ := h1
        have hSc1 : DagSurv D proj c1 := ⟨x1, fun j b hjb => by
          rcases hss.2 j b hjb with ⟨rfl, rfl⟩ | hlu; exact hv1; exact hx1 j b hlu⟩
        have hc1le := (dagRedirect_spec D proj c1 hSc1).1
        rw [hred_eq] at hc1le; omega
    obtain ⟨⟨x0, hx0, hv0⟩, ⟨x1, hx1, hv1⟩⟩ := hboth
    have hSc0 : DagSurv D proj c0 := ⟨x0, fun j b hjb => by
      rcases hss.1 j b hjb with ⟨rfl, rfl⟩ | hlu; exact hv0; exact hx0 j b hlu⟩
    have hSc1 : DagSurv D proj c1 := ⟨x1, fun j b hjb => by
      rcases hss.2 j b hjb with ⟨rfl, rfl⟩ | hlu; exact hv1; exact hx1 j b hlu⟩
    have hs0 := dagRedirect_spec D proj c0 hSc0; have hs1 := dagRedirect_spec D proj c1 hSc1
    exact ⟨⟨x0, hx0, hv0⟩, ⟨x1, hx1, hv1⟩,
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨by omega, hs0.2.1, hs0.2.2.1⟩⟩,
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨by omega, hs1.2.1, hs1.2.2.1⟩⟩,
      by omega, by omega⟩
  let step' : Fin kept.length → Sum α (Fin n × Fin kept.length × Fin kept.length) := fun kIdx =>
    let u := kept[kIdx.val]
    have hu : u ∈ kept := List.getElem_mem _
    match hst : D.step u with
    | .inl out => .inl out
    | .inr (v, c0, c1) =>
        have hb := hkept_branch u hu v c0 c1 hst
        let p := (blockEquiv n m).symm v
        if proj p.1 false p.2 then
          .inr (p.1, idxOf (dagRedirect D proj c1) hb.2.2.2.1, idxOf (dagRedirect D proj c0) hb.2.2.1)
        else
          .inr (p.1, idxOf (dagRedirect D proj c0) hb.2.2.1, idxOf (dagRedirect D proj c1) hb.2.2.2.1)
  have hroot'_label : projPartialAssign proj (D.label root') = PartialAssign.empty n := by
    funext i; cases h : projPartialAssign proj (D.label root') i with
    | none => rfl
    | some b =>
        have h0 := hroot'_spec.2.2.2 i b h
        have hemp : projPartialAssign proj (D.label D.root) = PartialAssign.empty n := by
          rw [ConjunctionDAG.root, D.label_root]; funext j
          have ha0 : ((PartialAssign.empty (n * m)).block j).agrees (proj j false) :=
            fun _ _ hc => by simp [PartialAssign.block, PartialAssign.empty] at hc
          have ha1 : ((PartialAssign.empty (n * m)).block j).agrees (proj j true) :=
            fun _ _ hc => by simp [PartialAssign.block, PartialAssign.empty] at hc
          simp [projPartialAssign, PartialAssign.empty, ha0, ha1]
        rw [hemp] at h0; simp [PartialAssign.empty] at h0
  let D' : ConjunctionDAG n α :=
    { numNodes := kept.length, hPos := hkept_pos
      label := fun kIdx => projPartialAssign proj (D.label kept[kIdx.val])
      label_root := by rw [hkept_last]; exact hroot'_label
      step := step'
      acyclic := fun kIdx q ch0 ch1 h => by
        dsimp only [step'] at h; split at h
        · simp at h
        · rename_i v c0 c1 hst
          have hu : kept[kIdx.val] ∈ kept := List.getElem_mem _
          have hb := hkept_branch kept[kIdx.val] hu v c0 c1 hst
          have hlt0 : (idxOf (dagRedirect D proj c0) hb.2.2.1).val < kIdx.val := by
            have := hidxOf_lt hb.2.2.1 hu hb.2.2.2.2.1; rwa [hidxOf_self kIdx hu] at this
          have hlt1 : (idxOf (dagRedirect D proj c1) hb.2.2.2.1).val < kIdx.val := by
            have := hidxOf_lt hb.2.2.2.1 hu hb.2.2.2.2.2; rwa [hidxOf_self kIdx hu] at this
          split_ifs at h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; exact ⟨hlt1, hlt0⟩
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; exact ⟨hlt0, hlt1⟩
      step_subset := fun kIdx q ch0 ch1 h => by
        dsimp only [step'] at h; split at h
        · simp at h
        · rename_i v c0 c1 hst
          have hu : kept[kIdx.val] ∈ kept := List.getElem_mem _
          have hSu : DagSurv D proj kept[kIdx.val] := (of_decide_eq_true (List.mem_filter.mp hu).2).2.1
          have hb := hkept_branch kept[kIdx.val] hu v c0 c1 hst
          have hss := D.step_subset kept[kIdx.val] v c0 c1 hst
          set p := (blockEquiv n m).symm v
          have hpv : blockIdx m p.1 p.2 = v := (blockEquiv n m).apply_symm_apply v
          have hdiff : proj p.1 false p.2 ≠ proj p.1 true p.2 := by
            intro heq; obtain ⟨x0, _, hv0⟩ := hb.1; obtain ⟨x1, _, hv1⟩ := hb.2.1
            have hval0 : applyBlockProj proj x0 v = proj p.1 false p.2 := by
              change proj p.1 (x0 p.1) p.2 = _; cases x0 p.1; rfl; exact heq.symm
            have hval1 : applyBlockProj proj x1 v = proj p.1 false p.2 := by
              change proj p.1 (x1 p.1) p.2 = _; cases x1 p.1; rfl; exact heq.symm
            rw [hval0] at hv0; rw [hval1] at hv1; rw [hv0] at hv1; cases hv1
          have hchild_sub : ∀ (xi : Bool) (c : Fin D.numNodes) (hc : dagRedirect D proj c ∈ kept),
              (∀ j b, D.label c j = some b →
                (j = v ∧ b = proj p.1 xi p.2) ∨ D.label kept[kIdx.val] j = some b) →
              DagCanBranch D proj kept[kIdx.val] v (proj p.1 xi p.2) →
              ∀ i bit, projPartialAssign proj
                (D.label kept[(idxOf (dagRedirect D proj c) hc).val]) i = some bit →
                (i = p.1 ∧ bit = xi) ∨ projPartialAssign proj (D.label kept[kIdx.val]) i = some bit := by
            intro xi c hc hsubc hcan i bit hbit
            rw [hidxOf_get _ hc] at hbit
            obtain ⟨x_w, hx_w, hv_w⟩ := hcan
            have hSc : DagSurv D proj c := ⟨x_w, fun j b hjb => by
              rcases hsubc j b hjb with ⟨rfl, rfl⟩ | hlu; exact hv_w; exact hx_w j b hlu⟩
            have hbit_c := (dagRedirect_spec D proj c hSc).2.2.2 i bit hbit
            by_cases hip : i = p.1
            · subst hip
              have hxw_i : x_w p.1 = xi := by
                have h1 : applyBlockProj proj x_w v = proj p.1 (x_w p.1) p.2 := rfl
                rw [h1] at hv_w
                cases hxi : xi <;> cases hxw' : x_w p.1
                · rfl
                · rw [hxi, hxw'] at hv_w; exact absurd hv_w.symm hdiff
                · rw [hxi, hxw'] at hv_w; exact absurd hv_w hdiff
                · rfl
              have hxw_c : (projPartialAssign proj (D.label c)).agrees x_w :=
                (projPartialAssign_agrees_iff proj hSc x_w).mp (fun j b hjb => by
                  rcases hsubc j b hjb with ⟨rfl, rfl⟩ | hlu; exact hv_w; exact hx_w j b hlu)
              have hbit_eq := hxw_c p.1 bit hbit_c
              rw [hxw_i] at hbit_eq; exact Or.inl ⟨rfl, hbit_eq.symm⟩
            · exact Or.inr (projPartialAssign_mono_block proj hSu (fun w hw j b hjb => by
                rcases hsubc (blockIdx m i j) b hjb with ⟨heq, _⟩ | hlu
                · exact absurd (blockIdx_injective (heq.trans hpv.symm)).1 hip
                · exact hw j b hlu) hbit_c)
          cases hb0 : proj p.1 false p.2
          · have hb1 : proj p.1 true p.2 = true := by
              cases ht : proj p.1 true p.2; exact absurd (hb0.trans ht.symm) hdiff; rfl
            simp only [hb0, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact ⟨hchild_sub false c0 hb.2.2.1 (by simpa [hb0] using hss.1)
                (by simpa [hb0] using hb.1),
              hchild_sub true c1 hb.2.2.2.1 (by simpa [hb1] using hss.2)
                (by simpa [hb1] using hb.2.1)⟩
          · have hb1 : proj p.1 true p.2 = false := by
              cases ht : proj p.1 true p.2; rfl; exact absurd (hb0.trans ht.symm) hdiff
            simp only [hb0, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact ⟨hchild_sub false c1 hb.2.2.2.1 (by simpa [hb0] using hss.2)
                (by simpa [hb0] using hb.2.1),
              hchild_sub true c0 hb.2.2.1 (by simpa [hb1] using hss.1)
                (by simpa [hb1] using hb.1)⟩ }
  refine ⟨D', ?_, ?_⟩
  · intro kIdx out hstep x hx
    dsimp only [D', step'] at hstep; split at hstep
    · rename_i out' hst
      simp only [Sum.inl.injEq] at hstep; subst hstep
      have hu : kept[kIdx.val] ∈ kept := List.getElem_mem _
      have hSu : DagSurv D proj kept[kIdx.val] := (of_decide_eq_true (List.mem_filter.mp hu).2).2.1
      have hzag := (projPartialAssign_agrees_iff proj hSu x).mpr hx
      have hR := hD kept[kIdx.val] out' hst (applyBlockProj proj x) hzag
      dsimp only [blockComposeRel] at hR
      rwa [applyGadgetVec_applyBlockProj (fun i b => eval_resistantBlockProj hg (ω i) b)] at hR
    · split_ifs at hstep
  · refine Finset.sup_le fun kIdx _ => ?_
    have hu : kept[kIdx.val] ∈ kept := List.getElem_mem _
    exact Nat.le_of_lt (hSurv_width kept[kIdx.val]
      (of_decide_eq_true (List.mem_filter.mp hu).2).2.1)

/-- **Theorem 4.2 (Conjunction-DAG Leaf-Size Lifting for Weakly Resistant Gadgets):** If `g` is
weakly resistant and `D : ConjunctionDAG (n * m) α` solves `R ⋄ g` with `S = D.leafCount` leaves,
then `C(R) ≤ gadgetCertCount g * (Nat.log 2 S + 1)`. -/
theorem afs24_thm4_2_weaklyResistant_conjDAG_leaf_cert_lb {n m : Nat} {α : Type}
    {R : Assignment n → α → Prop} {g : Assignment m → Bool} (hg : IsWeaklyResistant g)
    (D : ConjunctionDAG (n * m) α) (hD : D.SolvesRel (blockComposeRel R g)) :
    HasRelCertBound R (gadgetCertCount g * (Nat.log 2 D.leafCount + 1)) := by
  let leaves : List (PartialAssign (n * m) × α) :=
    D.leavesList.filterMap fun u =>
      match D.step u with
      | .inl out => some (D.label u, out)
      | .inr _ => none
  have hlen : leaves.length = D.leafCount := by
    dsimp only [leaves, ConjunctionDAG.leafCount]
    have haux : ∀ L : List (Fin D.numNodes),
        (∀ u ∈ L, (D.step u).isLeft = true) →
        (L.filterMap fun u => match D.step u with | .inl out => some (D.label u, out) | .inr _ => none).length =
          L.length := by
      intro L hL
      induction L with
      | nil => rfl
      | cons a as ih =>
          have ha := hL a List.mem_cons_self
          cases hst : D.step a with
          | inl out =>
              simp only [List.filterMap_cons, hst, List.length_cons]
              exact congrArg Nat.succ (ih fun u hu => hL u (List.mem_cons_of_mem a hu))
          | inr _ => simp [hst] at ha
    exact haux D.leavesList (fun u hu => (List.mem_filter.mp hu).2)
  have hrel := weaklyResistant_cert_of_cover (R := R) hg leaves
    (by rw [hlen]; exact D.leafCount_pos)
    (fun z => by
      have hroot : (D.label D.root).agrees z := by
        rw [ConjunctionDAG.root, D.label_root]; exact PartialAssign.agrees_empty z
      have hspec := D.evalLeafFrom_spec z D.root hroot
      let u := (D.evalLeafFrom z D.root).1
      let out := (D.evalLeafFrom z D.root).2
      have hu_mem : u ∈ D.leavesList := by
        refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
        rw [hspec.1]; rfl
      refine ⟨(D.label u, out), ?_, hspec.2⟩
      exact List.mem_filterMap.mpr ⟨u, hu_mem, by rw [hspec.1]⟩)
    (fun pr hpr z hz => by
      obtain ⟨u, _, hu_eq⟩ := List.mem_filterMap.mp hpr
      cases hst : D.step u with
      | inl out =>
          simp only [hst, Option.some.injEq] at hu_eq
          rw [← hu_eq] at hz ⊢
          exact hD u out hst z hz
      | inr _ => simp [hst] at hu_eq)
  rwa [hlen] at hrel

/-- **Theorem 4.3 (Conjunction-DAG Dichotomy, with Repaired Constant Case):** For every Boolean
gadget `g : Assignment m → Bool`, either:
1. There exists an infinite family `f_n : Assignment n → Bool` with `cert (f_n) = n` and a
   `ConjunctionDAG` computing `f_n ⋄ g` with at most `m * n + 1` leaves (and `1` leaf if `g` is
   constant, repairing the paper's `DTSize(f_n) = 1` slip); OR
2. `g` is weakly resistant and for every search relation `R : Assignment n → α → Prop` and every
   `ConjunctionDAG` `D` solving `R ⋄ g`,
   `HasRelCertBound R (gadgetCertCount g * (Nat.log 2 D.leafCount + 1))`. -/
theorem afs24_thm4_3_conjDAG_dichotomy {m : Nat} (g : Assignment m → Bool) :
    (∃ f : ∀ n : Nat, Assignment n → Bool,
      ∀ n : Nat, cert (f n) = n ∧
        (∃ D : ConjunctionDAG (n * m) Bool, D.ComputesFn (blockCompose (f n) g) ∧
          D.leafCount ≤ m * n + 1 ∧ (IsConst g → D.leafCount = 1))) ∨
    (IsWeaklyResistant g ∧ ∀ (n : Nat) (α : Type) (R : Assignment n → α → Prop)
      (D : ConjunctionDAG (n * m) α), D.SolvesRel (blockComposeRel R g) →
        HasRelCertBound R (gadgetCertCount g * (Nat.log 2 D.leafCount + 1))) := by
  rcases afs24_lemma3_8_gadget_dichotomy g with (hconj | hdisj) | hwr
  · left
    refine ⟨andN, fun n => ?_⟩
    obtain ⟨⟨T, hTle, hTcomp⟩, hconst⟩ := hasDTSize_andN_compose_literalConj (n := n) hconj
    refine ⟨cert_andN n, ?_⟩
    by_cases hc : IsConst g
    · obtain ⟨b, hb⟩ := hc
      let T1 : QueryDT (n * m) Bool := .leaf (andN n (fun _ => b))
      let D1 := queryDT_to_conjunctionDAG T1
      refine ⟨D1, queryDT_to_conjunctionDAG_solvesRel (fun z => by
        dsimp only [T1, PNP.QueryTFNP.QueryDT.eval, blockCompose, applyGadgetVec]
        congr 1; funext i; exact hb _), ?_, fun _ => ?_⟩
      · have hle1 : D1.leafCount ≤ 1 := queryDT_to_conjunctionDAG_leafCount_le T1
        omega
      · exact le_antisymm (queryDT_to_conjunctionDAG_leafCount_le T1) D1.leafCount_pos
    · refine ⟨queryDT_to_conjunctionDAG T,
        queryDT_to_conjunctionDAG_solvesRel (fun z => (hTcomp z).symm),
        (queryDT_to_conjunctionDAG_leafCount_le T).trans hTle, fun h => absurd h hc⟩
  · left
    refine ⟨orN, fun n => ?_⟩
    obtain ⟨⟨T, hTle, hTcomp⟩, hconst⟩ := hasDTSize_orN_compose_literalDisj (n := n) hdisj
    refine ⟨cert_orN n, ?_⟩
    by_cases hc : IsConst g
    · obtain ⟨b, hb⟩ := hc
      let T1 : QueryDT (n * m) Bool := .leaf (orN n (fun _ => b))
      let D1 := queryDT_to_conjunctionDAG T1
      refine ⟨D1, queryDT_to_conjunctionDAG_solvesRel (fun z => by
        dsimp only [T1, PNP.QueryTFNP.QueryDT.eval, blockCompose, applyGadgetVec]
        congr 1; funext i; exact hb _), ?_, fun _ => ?_⟩
      · have hle1 : D1.leafCount ≤ 1 := queryDT_to_conjunctionDAG_leafCount_le T1
        omega
      · exact le_antisymm (queryDT_to_conjunctionDAG_leafCount_le T1) D1.leafCount_pos
    · refine ⟨queryDT_to_conjunctionDAG T,
        queryDT_to_conjunctionDAG_solvesRel (fun z => (hTcomp z).symm),
        (queryDT_to_conjunctionDAG_leafCount_le T).trans hTle, fun h => absurd h hc⟩
  · right
    exact ⟨hwr, fun _ _ _ D hD => afs24_thm4_2_weaklyResistant_conjDAG_leaf_cert_lb hwr D hD⟩

end ConjunctionDAGs

end PNP.AFS24TreeAndConjunctionDichotomyCore

