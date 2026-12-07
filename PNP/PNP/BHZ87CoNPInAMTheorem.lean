/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BHZ87ArthurMerlinAmplifyCore
import PNP.BHZ87PHCollapseAndGraphIsoCore

/-!
# Boppana–Håstad–Zachos (1987) Flagship Theorems: `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ = AM` and `GNI ∈ AM`

This module assembles the flagship theorems of Ravi B. Boppana, Johan Håstad, and Stathis Zachos,
*Does co-NP have short interactive proofs?* (*Information Processing Letters* 25(2):127–132, 1987,
`doi:10.1016/0020-0190(87)90232-8`), together with concrete non-vacuity and sharpness witnesses.

## Main Results

1. **`bhz87_conp_in_am_collapses_ph`:** Unconditional proof that `coNP ⊆ AM` collapses the entire
   polynomial-time hierarchy to the second level: `PH = Σ₂ᵖ = Π₂ᵖ = AM = coAM`.
2. **`bhz87_gni_in_am` & `bhz87_gi_in_np_inter_coam`:** Unconditional proof that Graph
   Non-Isomorphism lies in `AM` (with completeness `≥ 4/5 ≥ 2/3`, soundness `≤ 1/4 ≤ 1/3`, and
   polynomially bounded coin and witness lengths) and Graph Isomorphism lies in `NP ∩ coAM`, via
   exact orbit-stabilizer counting (`2 · n!` vs. `n!`) and Goldwasser–Sipser pairwise-independent
   affine hashing.
3. **`bhz87_gi_np_complete_collapses_ph`:** Unconditional proof that if Graph Isomorphism is
   `NP`-complete under polynomial-time many-one reductions, then `coNP ⊆ AM` and hence
   `PH = Σ₂ᵖ = Π₂ᵖ = AM = coAM`.
4. **`bhz87_am_k_collapse`:** Unconditional constant-round Arthur–Merlin collapse `AM[2(d+1)] = AM`
   for every constant `d ≥ 0`, with explicit polynomial coin and witness growth bounds.
5. **Concrete Non-Vacuity and Sharpness Witnesses:**
   - Explicit `n = 4` graphs (`cycle4`, `cycle4Swap`, `trianglePlusIso`) proving
     `¬ GraphIso cycle4 trianglePlusIso`, `GraphIso cycle4 cycle4Swap`, exact pair-set sizes
     `|S(C₄, K₃ ⊔ K₁)| = 48 = 2 · 4!` vs. `|S(C₄, C₄')| = 24 = 4!`, and instantiated acceptance
     probabilities `≥ 4/5` vs. `≤ 1/4` under `gniAMProtocol 4`.
   - Sharpness theorems: equal-size sets produce identical expected zero-hash counts under
     `affineHash` (and identical `affineHitProb` when the sets coincide), and dropping the strict
     gap `s < c` in `AM` (`c = s = 1/2`) lets a trivial 1-coin fair-flip protocol decide every
     predicate `L : α → Prop`.
-/

namespace PNP.BHZ87CoNPInAMTheorem

open PNP.BHZ87ArthurMerlinAmplifyCore
open PNP.BHZ87PHCollapseAndGraphIsoCore

/-! ## Section 1: Flagship Theorem 1 — `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ = AM = coAM` -/

/-- **BHZ (1987) Theorem 2.3 (`bhz87_conp_in_am_collapses_ph`):**
If every polynomially length-indexed `coNP` family belongs to `AM`, then the entire polynomial-time
hierarchy collapses to `Σ₂ᵖ = Π₂ᵖ = AM = coAM`. -/
theorem bhz87_conp_in_am_collapses_ph (𝒱 : UniformVerifierClass)
    (hCoNP : ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InCoNP 𝒱 L → InAM 𝒱 L) :
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InPH 𝒱 L ↔ InSigmaK 𝒱 2 L) ∧
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InSigmaK 𝒱 2 L ↔ InPiK 𝒱 2 L) ∧
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InSigmaK 𝒱 2 L ↔ InAM 𝒱 L) ∧
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InAM 𝒱 L ↔ InCoAM 𝒱 L) := by
  obtain ⟨hS2AM, hP2S2, hCoAM, _, hPH⟩ := bhz87_conp_in_am_collapses_ph_core 𝒱 hCoNP
  refine ⟨hPH, fun hLen L => (hP2S2 hLen L).symm, hS2AM, fun hLen L => (hCoAM hLen L).symm⟩

/-! ## Section 2: Bitstring Encoding of `GI`/`GNI` and Flagship Theorem 2 — `GNI ∈ AM` -/

/-- Input bit-length `2 n²` for a pair of `n`-vertex adjacency matrices. -/
abbrev gniInputBits (n : Nat) : Nat := n * n + n * n

/-- `gniInputBits` is polynomially bounded. -/
theorem polyBound_gniInputBits : PolyBound gniInputBits :=
  polyBound_add (polyBound_mul polyBound_id polyBound_id) (polyBound_mul polyBound_id polyBound_id)

/-- Bitstring-encoded Graph Isomorphism family `GI`: holds on `x = (g₀, g₁)` iff `g₀` and `g₁`
encode valid isomorphic `n`-vertex simple graphs. -/
def giFamily : Family gniInputBits :=
  fun n x =>
    ∃ G₀ G₁ : FinGraph n,
      encodeFinGraph G₀ = splitLeft x ∧
      encodeFinGraph G₁ = splitRight x ∧
      GraphIso G₀ G₁

/-- Bitstring-encoded Graph Non-Isomorphism family `GNI := ¬ GI`. -/
def gniFamily : Family gniInputBits :=
  familyCompl giFamily

/-- Polynomial-time `NP` verifier for `giFamily`: checks valid graph encodings and valid
permutation matrix `p` mapping `g₀` to `g₁`. -/
def giNPVerifier (n : Nat) (z : Fin (gniInputBits n + n * n) → Bool) : Bool :=
  let g₀ := splitLeft (a := n * n) (b := n * n) (splitLeft z)
  let g₁ := splitRight (a := n * n) (b := n * n) (splitLeft z)
  let p := splitRight z
  isValidGraphBits g₀ && isValidGraphBits g₁ && isValidPermBits p && permBitsMapsGraph p g₀ g₁

/-- Exact specification of `giNPVerifier`. -/
theorem giFamily_iff_exists_giNPVerifier (n : Nat) (x : Fin (gniInputBits n) → Bool) :
    giFamily n x ↔ ∃ p : Fin (n * n) → Bool, giNPVerifier n (joinVec x p) = true := by
  unfold giFamily giNPVerifier
  simp only [splitLeft_joinVec, splitRight_joinVec, Bool.and_eq_true]
  constructor
  · rintro ⟨G₀, G₁, h₀, h₁, ⟨π, hπ⟩⟩
    refine ⟨encodePerm π, ⟨⟨⟨?_, ?_⟩, isValidPermBits_encodePerm π⟩, ?_⟩⟩
    · rw [← h₀]; exact isValidGraphBits_encodeFinGraph G₀
    · rw [← h₁]; exact isValidGraphBits_encodeFinGraph G₁
    · rw [← h₀, ← h₁]
      exact (permBitsMapsGraph_encode_iff π G₀ G₁).mpr hπ
  · rintro ⟨p, ⟨⟨⟨hg₀, hg₁⟩, hp⟩, hmap⟩⟩
    obtain ⟨G₀, hG₀⟩ := exists_finGraph_of_isValidGraphBits hg₀
    obtain ⟨G₁, hG₁⟩ := exists_finGraph_of_isValidGraphBits hg₁
    obtain ⟨π, hπ⟩ := exists_perm_of_isValidPermBits hp
    rw [← hG₀, ← hG₁, ← hπ] at hmap
    exact ⟨G₀, G₁, hG₀, hG₁, ⟨π, (permBitsMapsGraph_encode_iff π G₀ G₁).mp hmap⟩⟩

/-- Bitstring-level Goldwasser–Sipser `AMProtocol` for `gniFamily`: rejects invalid encodings into
`GNI` (accepting with probability `1`), and runs `gniAMProtocol n` on valid graph pairs. -/
def gniBitsAMProtocol (n : Nat) :
    AMProtocol (Fin (gniInputBits n) → Bool) (gniCoinBits n) (gniWitBits n) where
  V x r y :=
    let g₀ := splitLeft (a := n * n) (b := n * n) x
    let g₁ := splitRight (a := n * n) (b := n * n) x
    if h₀ : isValidGraphBits g₀ = true then
      if h₁ : isValidGraphBits g₁ = true then
        let G₀ : FinGraph n :=
          { adj := fun u v => g₀ (finProdFinEquiv (u, v))
            symm := (decide_eq_true_eq.mp h₀).1
            loopless := (decide_eq_true_eq.mp h₀).2 }
        let G₁ : FinGraph n :=
          { adj := fun u v => g₁ (finProdFinEquiv (u, v))
            symm := (decide_eq_true_eq.mp h₁).1
            loopless := (decide_eq_true_eq.mp h₁).2 }
        (gniAMProtocol n).V (G₀, G₁) r y
      else true
    else true

/-- On valid graph encodings `joinVec (encodeFinGraph G₀) (encodeFinGraph G₁)`,
`gniBitsAMProtocol n` has the exact same acceptance probability as `gniAMProtocol n`. -/
theorem gniBitsAMProtocol_acceptProb_valid (n : Nat) (G₀ G₁ : FinGraph n) :
    (gniBitsAMProtocol n).acceptProb (joinVec (encodeFinGraph G₀) (encodeFinGraph G₁)) =
      (gniAMProtocol n).acceptProb (G₀, G₁) := by
  have h₀ : isValidGraphBits (encodeFinGraph G₀) = true := isValidGraphBits_encodeFinGraph G₀
  have h₁ : isValidGraphBits (encodeFinGraph G₁) = true := isValidGraphBits_encodeFinGraph G₁
  have hVeq : ∀ r y,
      (gniBitsAMProtocol n).V (joinVec (encodeFinGraph G₀) (encodeFinGraph G₁)) r y =
        (gniAMProtocol n).V (G₀, G₁) r y := by
    intro r y
    unfold gniBitsAMProtocol
    simp only [splitLeft_joinVec, splitRight_joinVec, h₀, h₁, ↓reduceDIte]
    have hG₀ :
        ({ adj := fun u v => encodeFinGraph G₀ (finProdFinEquiv (u, v))
           symm := (decide_eq_true_eq.mp h₀).1
           loopless := (decide_eq_true_eq.mp h₀).2 } : FinGraph n) = G₀ := by
      ext u v; simp [encodeFinGraph]
    have hG₁ :
        ({ adj := fun u v => encodeFinGraph G₁ (finProdFinEquiv (u, v))
           symm := (decide_eq_true_eq.mp h₁).1
           loopless := (decide_eq_true_eq.mp h₁).2 } : FinGraph n) = G₁ := by
      ext u v; simp [encodeFinGraph]
    rw [hG₀, hG₁]
  unfold AMProtocol.acceptProb AMProtocol.acceptCount AMProtocol.accepts
  simp_rw [hVeq]

/-- Unconditional decision theorem for `gniBitsAMProtocol n` on `gniFamily n`: completeness `≥ 4/5`
(hence `≥ 2/3`) and soundness `≤ 1/4` (hence `≤ 1/3`). -/
theorem gniBitsAMProtocol_decides (n : Nat) :
    (gniBitsAMProtocol n).Decides (gniFamily n) := by
  have hgap : (gniBitsAMProtocol n).HasGap (gniFamily n) (4 / 5) (1 / 4) := by
    intro x
    let g₀ := splitLeft (a := n * n) (b := n * n) x
    let g₁ := splitRight (a := n * n) (b := n * n) x
    by_cases h₀ : isValidGraphBits g₀ = true
    · by_cases h₁ : isValidGraphBits g₁ = true
      · obtain ⟨G₀, hG₀⟩ := exists_finGraph_of_isValidGraphBits h₀
        obtain ⟨G₁, hG₁⟩ := exists_finGraph_of_isValidGraphBits h₁
        have hx : x = joinVec (encodeFinGraph G₀) (encodeFinGraph G₁) := by
          rw [hG₀, hG₁, joinVec_split]
        have hprob : (gniBitsAMProtocol n).acceptProb x = (gniAMProtocol n).acceptProb (G₀, G₁) := by
          rw [hx, gniBitsAMProtocol_acceptProb_valid]
        have hgi : giFamily n x ↔ GraphIso G₀ G₁ := by
          constructor
          · rintro ⟨G₀', G₁', e₀, e₁, hIso⟩
            have eq₀ : G₀' = G₀ := encodeFinGraph_injective n (e₀.trans hG₀.symm)
            have eq₁ : G₁' = G₁ := encodeFinGraph_injective n (e₁.trans hG₁.symm)
            rwa [← eq₀, ← eq₁]
          · intro hIso
            exact ⟨G₀, G₁, hG₀, hG₁, hIso⟩
        rw [hprob]
        refine ⟨fun hnotGI => ?_, fun hnotnotGI => ?_⟩
        · have hnotIso : ¬ GraphIso G₀ G₁ := fun hIso => hnotGI (hgi.mpr hIso)
          exact gniAMProtocol_complete n hnotIso
        · have hIso : GraphIso G₀ G₁ := hgi.mp (not_not.mp hnotnotGI)
          exact gniAMProtocol_sound n hIso
      · have hacc1 : (gniBitsAMProtocol n).acceptProb x = 1 := by
          unfold AMProtocol.acceptProb AMProtocol.acceptCount AMProtocol.accepts gniBitsAMProtocol
          have hall : ∀ r : Fin (gniCoinBits n) → Bool,
              decide (∃ y : Fin (gniWitBits n) → Bool,
                (if h₀' : isValidGraphBits g₀ = true then
                  if h₁' : isValidGraphBits g₁ = true then
                    (gniAMProtocol n).V
                      ({ adj := fun u v => g₀ (finProdFinEquiv (u, v))
                         symm := (decide_eq_true_eq.mp h₀').1
                         loopless := (decide_eq_true_eq.mp h₀').2 },
                       { adj := fun u v => g₁ (finProdFinEquiv (u, v))
                         symm := (decide_eq_true_eq.mp h₁').1
                         loopless := (decide_eq_true_eq.mp h₁').2 }) r y
                  else true
                 else true) = true) = true := by
            intro r
            simp only [h₀, h₁, Bool.false_eq_true, ↓reduceDIte, exists_const, decide_true]
          have hfilt :
              Finset.univ.filter (fun r : Fin (gniCoinBits n) → Bool =>
                decide (∃ y : Fin (gniWitBits n) → Bool,
                  (if h₀' : isValidGraphBits g₀ = true then
                    if h₁' : isValidGraphBits g₁ = true then
                      (gniAMProtocol n).V
                        ({ adj := fun u v => g₀ (finProdFinEquiv (u, v))
                           symm := (decide_eq_true_eq.mp h₀').1
                           loopless := (decide_eq_true_eq.mp h₀').2 },
                         { adj := fun u v => g₁ (finProdFinEquiv (u, v))
                           symm := (decide_eq_true_eq.mp h₁').1
                           loopless := (decide_eq_true_eq.mp h₁').2 }) r y
                    else true
                   else true) = true) = true) = Finset.univ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall r]
          change ((Finset.univ.filter _).card : ℚ) / (2 : ℚ) ^ gniCoinBits n = 1
          rw [hfilt, Finset.card_univ, card_fin_bool, Nat.cast_pow, Nat.cast_ofNat,
            div_self (by positivity)]
        have hnotGI : ¬ giFamily n x := by
          rintro ⟨_, G₁, _, e₁, _⟩
          have hv := isValidGraphBits_encodeFinGraph G₁
          rw [e₁] at hv
          exact h₁ hv
        refine ⟨fun _ => by rw [hacc1]; norm_num, fun h => absurd hnotGI h⟩
    · have hacc1 : (gniBitsAMProtocol n).acceptProb x = 1 := by
        unfold AMProtocol.acceptProb AMProtocol.acceptCount AMProtocol.accepts gniBitsAMProtocol
        have hall : ∀ r : Fin (gniCoinBits n) → Bool,
            decide (∃ y : Fin (gniWitBits n) → Bool,
              (if h₀' : isValidGraphBits g₀ = true then
                if h₁' : isValidGraphBits g₁ = true then
                  (gniAMProtocol n).V
                    ({ adj := fun u v => g₀ (finProdFinEquiv (u, v))
                       symm := (decide_eq_true_eq.mp h₀').1
                       loopless := (decide_eq_true_eq.mp h₀').2 },
                     { adj := fun u v => g₁ (finProdFinEquiv (u, v))
                       symm := (decide_eq_true_eq.mp h₁').1
                       loopless := (decide_eq_true_eq.mp h₁').2 }) r y
                else true
               else true) = true) = true := by
          intro r
          simp only [h₀, Bool.false_eq_true, ↓reduceDIte, exists_const, decide_true]
        have hfilt :
            Finset.univ.filter (fun r : Fin (gniCoinBits n) → Bool =>
              decide (∃ y : Fin (gniWitBits n) → Bool,
                (if h₀' : isValidGraphBits g₀ = true then
                  if h₁' : isValidGraphBits g₁ = true then
                    (gniAMProtocol n).V
                      ({ adj := fun u v => g₀ (finProdFinEquiv (u, v))
                         symm := (decide_eq_true_eq.mp h₀').1
                         loopless := (decide_eq_true_eq.mp h₀').2 },
                       { adj := fun u v => g₁ (finProdFinEquiv (u, v))
                         symm := (decide_eq_true_eq.mp h₁').1
                         loopless := (decide_eq_true_eq.mp h₁').2 }) r y
                  else true
                 else true) = true) = true) = Finset.univ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall r]
        change ((Finset.univ.filter _).card : ℚ) / (2 : ℚ) ^ gniCoinBits n = 1
        rw [hfilt, Finset.card_univ, card_fin_bool, Nat.cast_pow, Nat.cast_ofNat,
          div_self (by positivity)]
      have hnotGI : ¬ giFamily n x := by
        rintro ⟨G₀, _, e₀, _, _⟩
        have hv := isValidGraphBits_encodeFinGraph G₀
        rw [e₀] at hv
        exact h₀ hv
      refine ⟨fun _ => by rw [hacc1]; norm_num, fun h => absurd hnotGI h⟩
  exact hgap.mono (by norm_num) (by norm_num)

/-- Predicate stating that a `UniformVerifierClass` contains the explicit polynomial-time
verifiers for `giFamily` (`giNPVerifier`) and `gniFamily` (`gniBitsAMProtocol`). -/
structure HasGNIVerifiers (𝒱 : UniformVerifierClass) : Prop where
  -- The `NP` permutation-matrix isomorphism checker belongs to `𝒱.Pred`.
  gi_pred : 𝒱.Pred (fun n => gniInputBits n + n * n) giNPVerifier
  -- The Goldwasser–Sipser affine-hash verifier for `GNI` belongs to `𝒱.Pred`.
  gni_am_pred : 𝒱.Pred (fun n => gniInputBits n + (gniCoinBits n + gniWitBits n))
    (fun n z =>
      (gniBitsAMProtocol n).V (splitLeft z) (splitLeft (splitRight z)) (splitRight (splitRight z)))

/-- Concrete witness: `allDecidableVerifierClass` satisfies `HasGNIVerifiers`. -/
theorem allDecidableVerifierClass_hasGNIVerifiers : HasGNIVerifiers allDecidableVerifierClass :=
  ⟨trivial, trivial⟩

/-- **BHZ (1987) / Goldwasser–Sipser (1986) Flagship Theorem 2 (`bhz87_gni_in_am`):**
Graph Non-Isomorphism lies in `AM`, and Graph Isomorphism lies in `NP ∩ coAM`. -/
theorem bhz87_gni_in_am (𝒱 : UniformVerifierClass) (hGNI : HasGNIVerifiers 𝒱) :
    InAM 𝒱 gniFamily ∧ InNP 𝒱 giFamily ∧ InCoAM 𝒱 giFamily := by
  have hAM : InAM 𝒱 gniFamily :=
    ⟨gniCoinBits, gniWitBits, gniBitsAMProtocol,
      polyBound_gniCoinBits, polyBound_gniWitBits, hGNI.gni_am_pred, gniBitsAMProtocol_decides⟩
  have hNP : InNP 𝒱 giFamily :=
    ⟨fun n => n * n, fun n z => giNPVerifier n z = true,
      polyBound_mul polyBound_id polyBound_id,
      ⟨giNPVerifier, hGNI.gi_pred, fun _ _ => Iff.rfl⟩,
      giFamily_iff_exists_giNPVerifier⟩
  exact ⟨hAM, hNP, hAM⟩

/-! ## Section 3: Flagship Theorem 3 — `GI` `NP`-Complete ⇒ `PH = Σ₂ᵖ = Π₂ᵖ = AM = coAM` -/

/-- **BHZ (1987) Flagship Theorem 3 (`bhz87_gi_np_complete_collapses_ph`):**
If Graph Isomorphism (`giFamily`) is `NP`-complete under polynomial-time many-one reductions, then
`coNP ⊆ AM` and consequently the entire polynomial-time hierarchy collapses to
`PH = Σ₂ᵖ = Π₂ᵖ = AM = coAM`. -/
theorem bhz87_gi_np_complete_collapses_ph (𝒱 : UniformVerifierClass) (hGNI : HasGNIVerifiers 𝒱)
    (hComp : IsNPComplete 𝒱 giFamily) :
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InCoNP 𝒱 L → InAM 𝒱 L) ∧
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InPH 𝒱 L ↔ InSigmaK 𝒱 2 L) ∧
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InSigmaK 𝒱 2 L ↔ InPiK 𝒱 2 L) ∧
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InSigmaK 𝒱 2 L ↔ InAM 𝒱 L) ∧
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InAM 𝒱 L ↔ InCoAM 𝒱 L) := by
  have hGNI_AM : InAM 𝒱 gniFamily := (bhz87_gni_in_am 𝒱 hGNI).1
  have hCoNP_AM : ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InCoNP 𝒱 L → InAM 𝒱 L := by
    intro inLen hLen L hcoNP
    have hcompNP : InNP 𝒱 (familyCompl L) := (inPiK_iff_inSigmaK_compl 𝒱 1 L).mp hcoNP
    obtain ⟨f, hf, hred⟩ := hComp.2 hLen (familyCompl L) hcompNP
    have hredGNI : PolyManyOneReduces 𝒱 L gniFamily := by
      refine ⟨f, hf, fun n x => ?_⟩
      have h1 := hred n x
      unfold familyCompl at h1
      unfold gniFamily familyCompl
      tauto
    exact inAM_of_polyManyOneReduces hredGNI hGNI_AM
  exact ⟨hCoNP_AM, bhz87_conp_in_am_collapses_ph 𝒱 hCoNP_AM⟩

/-! ## Section 4: Flagship Theorem 4 — Constant-Round `AM[2(d+1)] = AM` Collapse -/

/-- Polynomial growth of `collapseCoins d (m n) (k n)` for every constant `d : Nat`. -/
theorem polyBound_collapseCoins :
    ∀ (d : Nat) {m k : Nat → Nat}, PolyBound m → PolyBound k →
      PolyBound (fun n => collapseCoins d (m n) (k n))
  | 0, _, _, hm, _ => hm
  | d + 1, m, k, hm, hk => by
      have hmA : PolyBound (fun n => 2 * 36 * m n) :=
        polyBound_mul (polyBound_const (2 * 36)) hm
      have hkA : PolyBound (fun n => 2 * 36 * k n) :=
        polyBound_mul (polyBound_const (2 * 36)) hk
      have hcoef : PolyBound (fun n => 2 * (6 * (2 * 36 * k n + 2))) :=
        polyBound_mul (polyBound_const 2) (polyBound_mul (polyBound_const 6)
          (polyBound_add hkA (polyBound_const 2)))
      have ih := polyBound_collapseCoins d hmA hkA
      exact polyBound_add hmA (polyBound_mul hcoef ih)

/-- Polynomial growth of `collapseWit d (m n) (k n)` for every constant `d : Nat`. -/
theorem polyBound_collapseWit :
    ∀ (d : Nat) {m k : Nat → Nat}, PolyBound m → PolyBound k →
      PolyBound (fun n => collapseWit d (m n) (k n))
  | 0, _, _, _, hk => hk
  | d + 1, m, k, hm, hk => by
      have hmA : PolyBound (fun n => 2 * 36 * m n) :=
        polyBound_mul (polyBound_const (2 * 36)) hm
      have hkA : PolyBound (fun n => 2 * 36 * k n) :=
        polyBound_mul (polyBound_const (2 * 36)) hk
      have hcoef : PolyBound (fun n => 2 * (6 * (2 * 36 * k n + 2))) :=
        polyBound_mul (polyBound_const 2) (polyBound_mul (polyBound_const 6)
          (polyBound_add hkA (polyBound_const 2)))
      have ih := polyBound_collapseWit d hmA hkA
      exact polyBound_add hkA (polyBound_mul hcoef ih)

/-- **BHZ / Babai–Moran Flagship Theorem 4 (`bhz87_am_k_collapse`):**
For every constant number of Arthur–Merlin exchanges `d + 1 ≥ 1` (i.e., `2(d+1) ≥ 2` messages),
any family of `(d + 1)`-exchange protocols with polynomially bounded coins and witnesses collapses
unconditionally to a family of two-message `AMProtocol`s with polynomially bounded coins and
witnesses deciding the exact same language family. -/
theorem bhz87_am_k_collapse (d : Nat) {inLen m k : Nat → Nat} (hm : PolyBound m) (hk : PolyBound k)
    (P : ∀ n, AMRoundProtocol (Fin (inLen n) → Bool) (d + 1) (m n) (k n))
    {L : Family inLen} (hDec : ∀ n, (P n).Decides (L n)) :
    ∃ (m' k' : Nat → Nat) (Q : ∀ n, AMProtocol (Fin (inLen n) → Bool) (m' n) (k' n)),
      PolyBound m' ∧ PolyBound k' ∧ ∀ n, (Q n).Decides (L n) :=
  ⟨fun n => collapseCoins d (m n) (k n),
   fun n => collapseWit d (m n) (k n),
   fun n => collapseRounds d (m n) (k n) (P n),
   polyBound_collapseCoins d hm hk,
   polyBound_collapseWit d hm hk,
   fun n => bhz87_am_k_collapse_finite (P n) (hDec n)⟩

/-! ## Section 5: Concrete `n = 4` Non-Vacuity and Sharpness Witnesses -/

/-- The 4-cycle `C₄` on `Fin 4`: edges `0-1-2-3-0`. -/
def cycle4 : FinGraph 4 where
  adj u v :=
    (u == 0 && v == 1) || (u == 1 && v == 0) ||
    (u == 1 && v == 2) || (u == 2 && v == 1) ||
    (u == 2 && v == 3) || (u == 3 && v == 2) ||
    (u == 3 && v == 0) || (u == 0 && v == 3)
  symm := by decide
  loopless := by decide

/-- Relabeled 4-cycle `C₄'` obtained by swapping vertices `1` and `2`: edges `0-2-1-3-0`. -/
def cycle4Swap : FinGraph 4 :=
  (Equiv.swap (1 : Fin 4) (2 : Fin 4)) • cycle4

/-- The graph `K₃ ⊔ K₁` on `Fin 4`: triangle `0-1-2-0` plus isolated vertex `3`. -/
def trianglePlusIso : FinGraph 4 where
  adj u v :=
    (u == 0 && v == 1) || (u == 1 && v == 0) ||
    (u == 1 && v == 2) || (u == 2 && v == 1) ||
    (u == 2 && v == 0) || (u == 0 && v == 2)
  symm := by decide
  loopless := by decide

/-- `cycle4` and `cycle4Swap` are distinct adjacency matrices (`0` is adjacent to `2` in `cycle4Swap`
but not in `cycle4`). -/
theorem cycle4_ne_cycle4Swap : cycle4 ≠ cycle4Swap := by
  intro h
  have h02 : cycle4.adj 0 2 = cycle4Swap.adj 0 2 := by rw [h]
  revert h02
  decide

/-- `cycle4` and `cycle4Swap` are isomorphic (witnessed by the transposition `1 ↔ 2`). -/
theorem cycle4_iso_cycle4Swap : GraphIso cycle4 cycle4Swap :=
  ⟨Equiv.swap 1 2, rfl⟩

/-- `cycle4` and `trianglePlusIso` are NOT isomorphic: vertex `3` is isolated in
`trianglePlusIso`, whereas every vertex in `cycle4` has a neighbor. -/
theorem cycle4_not_iso_trianglePlusIso : ¬ GraphIso cycle4 trianglePlusIso := by
  rintro ⟨π, hπ⟩
  have hdeg : ∀ u : Fin 4, ∃ v : Fin 4, cycle4.adj u v = true := by decide
  obtain ⟨v, hv⟩ := hdeg (π.symm 3)
  have hact : (π • cycle4).adj 3 (π v) = true := by
    change cycle4.adj (π.symm 3) (π.symm (π v)) = true
    simpa only [Equiv.symm_apply_apply] using hv
  rw [hπ] at hact
  have hiso : ∀ w : Fin 4, trianglePlusIso.adj 3 w = false := by decide
  rw [hiso (π v)] at hact
  exact Bool.false_ne_true hact

/-- Concrete verified pair-set cardinality `|S(C₄, K₃ ⊔ K₁)| = 48 = 2 · 4!`. -/
theorem gniSet_cycle4_trianglePlusIso_card :
    (gniSet cycle4 trianglePlusIso).card = 48 := by
  rw [gniSet_card_of_not_iso cycle4_not_iso_trianglePlusIso]
  decide

/-- Concrete verified pair-set cardinality `|S(C₄, C₄')| = 24 = 4!`. -/
theorem gniSet_cycle4_cycle4Swap_card :
    (gniSet cycle4 cycle4Swap).card = 24 := by
  rw [gniSet_card_of_iso cycle4_iso_cycle4Swap]
  decide

/-- Concrete end-to-end instantiation of `gniAMProtocol 4` on the `n = 4` witnesses:
acceptance probability is `≥ 4/5` on `(C₄, K₃ ⊔ K₁)` and `≤ 1/4` on `(C₄, C₄')`. -/
theorem gniAMProtocol_n4_witnesses :
    (4 : ℚ) / 5 ≤ (gniAMProtocol 4).acceptProb (cycle4, trianglePlusIso) ∧
    (gniAMProtocol 4).acceptProb (cycle4, cycle4Swap) ≤ (1 : ℚ) / 4 :=
  ⟨gniAMProtocol_complete 4 cycle4_not_iso_trianglePlusIso,
   gniAMProtocol_sound 4 cycle4_iso_cycle4Swap⟩

/-- **Sharpness Witness 1 (Why the 2-Way Orbit-Size Gap Matters):**
Under `affineHash`, the expected number of elements of `S` hashing to `0` equals `|S| / 2^b`, so
any two subsets `S₁, S₂` of identical cardinality have identical expected zero-hash counts; and
when `S₁ = S₂` (as for isomorphic pairs `S(G₀, G₁) = S(G₀, G₀)`), `affineHitProb` is identical for
every hash dimension `b`. -/
theorem affineHash_expected_hits_eq_of_card_eq {b d : Nat} {S₁ S₂ : Finset (Fin d → Bool)}
    (hcard : S₁.card = S₂.card) :
    (∑ Ac : (Fin b → Fin d → Bool) × (Fin b → Bool),
      ((S₁.filter (fun z => affineHash Ac.1 Ac.2 z = fun _ => false)).card : ℚ)) =
    (∑ Ac : (Fin b → Fin d → Bool) × (Fin b → Bool),
      ((S₂.filter (fun z => affineHash Ac.1 Ac.2 z = fun _ => false)).card : ℚ)) := by
  have hexp : ∀ S : Finset (Fin d → Bool),
      (∑ Ac : (Fin b → Fin d → Bool) × (Fin b → Bool),
        ((S.filter (fun z => affineHash Ac.1 Ac.2 z = fun _ => false)).card : ℚ)) =
      (S.card : ℚ) * ((2 : ℚ) ^ d) ^ b := by
    intro S
    have hZ : ∀ Ac : (Fin b → Fin d → Bool) × (Fin b → Bool),
        ((S.filter (fun z => affineHash Ac.1 Ac.2 z = fun _ => false)).card : ℚ) =
        ∑ z ∈ S, (if affineHash Ac.1 Ac.2 z = fun _ => false then (1 : ℚ) else 0) := by
      intro Ac; rw [Finset.sum_boole]
    simp_rw [hZ]
    rw [Finset.sum_comm]
    calc
      ∑ z ∈ S, ∑ Ac : (Fin b → Fin d → Bool) × (Fin b → Bool),
          (if affineHash Ac.1 Ac.2 z = fun _ => false then (1 : ℚ) else 0)
          = ∑ z ∈ S, ((Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
              affineHash Ac.1 Ac.2 z = fun _ => false)).card : ℚ) := by
            apply Finset.sum_congr rfl
            intro z _
            rw [Finset.sum_boole]
      _ = ∑ _z ∈ S, ((2 : ℚ) ^ d) ^ b := by
            apply Finset.sum_congr rfl
            intro z _
            exact_mod_cast affineHash_uniform_zero (b := b) z
      _ = (S.card : ℚ) * ((2 : ℚ) ^ d) ^ b := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hexp S₁, hexp S₂, hcard]

/-- Isomorphic pairs `(G₀, G₁)` and `(G₀, G₀)` have identical `gniSet` and hence identical
acceptance probability under `gniAMProtocol n`. -/
theorem gniAMProtocol_iso_eq_self (n : Nat) {G₀ G₁ : FinGraph n} (hIso : GraphIso G₀ G₁) :
    (gniAMProtocol n).acceptProb (G₀, G₁) = (gniAMProtocol n).acceptProb (G₀, G₀) := by
  have hset : gniSet G₀ G₁ = gniSet G₀ G₀ := by
    ext p
    simp only [gniSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0 | h1, ha⟩
      · exact ⟨Or.inl h0, ha⟩
      · exact ⟨Or.inl (graphIso_trans hIso h1), ha⟩
    · rintro ⟨h0 | h0, ha⟩ <;> exact ⟨Or.inl h0, ha⟩
  rw [gniAMProtocol_acceptProb_eq, gniAMProtocol_acceptProb_eq]
  unfold gniTupleSet
  rw [hset]

/-- Trivial 1-coin fair-flip `AMProtocol` that ignores its input and accepts iff Arthur's single
coin bit is `true` (acceptance probability identically `1/2`). -/
def fairCoinAM (α : Type) : AMProtocol α 1 0 where
  V _ r _ := r 0

/-- **Sharpness Witness 2 (Why Strict Gap `s < c` in `AM` Is Essential):**
Without a strict separation between completeness and soundness (specifically at `c = s = 1/2`),
the trivial 1-coin protocol `fairCoinAM` satisfies `HasGap L (1/2) (1/2)` for **every** language
`L : α → Prop`. -/
theorem am_gap_sharpness_trivial_at_half {α : Type} (L : α → Prop) :
    (fairCoinAM α).HasGap L (1 / 2) (1 / 2) := by
  have hprob : ∀ x : α, (fairCoinAM α).acceptProb x = 1 / 2 := by
    intro x
    unfold AMProtocol.acceptProb AMProtocol.acceptCount AMProtocol.accepts fairCoinAM
    have hcard :
        (Finset.univ.filter (fun r : Fin 1 → Bool =>
          decide (∃ _ : Fin 0 → Bool, r 0 = true) = true)).card = 1 := by
      have heq :
          Finset.univ.filter (fun r : Fin 1 → Bool =>
            decide (∃ _ : Fin 0 → Bool, r 0 = true) = true) = {fun _ => true} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hr0⟩
          funext i
          have hi : i = 0 := Fin.ext (by omega)
          rw [hi, hr0]
        · rintro rfl
          exact ⟨Fin.elim0, rfl⟩
      rw [heq, Finset.card_singleton]
    rw [hcard]
    norm_num
  intro x
  rw [hprob x]
  exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

end PNP.BHZ87CoNPInAMTheorem
