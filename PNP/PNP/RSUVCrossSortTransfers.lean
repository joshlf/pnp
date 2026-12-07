/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVS12ProofToV1
import PNP.AC0FregePHPLowerBound

/-!
# Bidirectional RSUV Isomorphism Bi-Interpretability and Cross-Sort Transfers

This module completes the Takeuti–Razborov–Krajíček–Cook–Nguyen RSUV isomorphism between
two-sorted (`V⁰`, `V¹`) and single-sorted (`S¹₁` / `IΔ₀(BIT, #)`, `S¹₂`) bounded arithmetic,
proving bidirectional Level-1 bi-interpretability and transporting flagship independence and
witnessing theorems across the isomorphism.

## Main Results

1. **Level-1 Bi-Interpretability (`V¹ ≃_{RSUV} S¹₂`, Cook–Nguyen Theorem V.4.25):**
   - `v1_to_s12Rsuv_map`: lifts any `V1SOProof` on RSUV-translated `Σ₁ᵇ` sequents back into
     `FullS12ProofAx S12RsuvAx` via `s12_roundTrip_iff`.
   - `v1_rsuv_biinterpretable_s12`: unifies forward compilers (`v1Proof_to_s12_rsuv`,
     `cookNguyenV1_to_s12_rsuv`, `v1_to_s12_rsuv`), backward compilers (`s12_to_v1_rsuv`,
     `fullS12_to_v1_rsuv`), and syntactic/semantic round-trip equivalences (`s12_roundTrip_iff`,
     `rsuvRoundTripTwoSorted_sat_iff`).
2. **Transfer 3A — Independence & Unconditional Strict Separation `S¹₁ ⊊ S¹₂`:**
   - `s11_unprovable_bit_php`: Ajtai's `V⁰ ⊬ PHP` yields `IsEmpty (S11SharpProof [] [phpBitS11])`.
   - `s11_unprovable_bit_parity`: `V⁰ ⊬ Parity` yields `IsEmpty (S11Proof [] [] [parityPrefixS11])`.
   - `s11_embeds_into_s12Rsuv` and `s12_proves_bit_parity`: `S¹₁ ⊆ S¹₂`, while `S¹₂` proves
     `parityPrefixS11.toBuss 1`, establishing `S¹₁ ⊊ S¹₂` unconditionally (`s11_strictly_below_s12`).
3. **Transfer 3B — Physical Clocked `BinaryMachine` Witnessing for `V¹`:**
   - `boundedFOS12_witnessing_pv1` and `fullS12Ax_sigma1b_witnessing_pv1`: generalized Buss
     `Σ₁ᵇ`-witnessing in Cobham `PV₁` for any sound substitution-closed sharply bounded base
     axiom family `Ax` (`BasicAxSpec Ax`).
   - `v1_string_witnessing_bm_fp`, `cookNguyenV1_string_witnessing_bm_fp`, and
     `v1SO_string_witnessing_bm_fp`: transport `V¹` derivations of `∃X ≤ t, φ` across RSUV,
     free-cut elimination, `PV₁` witnessing, and `BussS12Witnessing.pv1_wordNZ_to_bmPolyTimeFn`
     to extract genuine polynomial-time clocked `BinaryMachine` transducers (`BMPolyTimeFn g`).
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregePHPLowerBound
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.WindowCollapseAndMetaComplexity

/-! ## Section 1: Level-1 Bidirectional RSUV Equivalence (`V¹ ≃_{RSUV} S¹₂`) -/

private theorem fullS12_mapR_iff {α : Type} {ctx : Nat} {Ax : ∀ c, BussForm c → Prop}
    (f₁ f₂ : α → BussForm ctx) :
    ∀ (xs : List α) (Γ post : List (BussForm ctx)),
      (∀ x ∈ xs, FullS12ProofAx Ax [f₁ x] [f₂ x]) →
      FullS12ProofAx Ax Γ (xs.map f₁ ++ post) →
      FullS12ProofAx Ax Γ (xs.map f₂ ++ post)
  | [], _, _, _, h => h
  | a :: rest, Γ, post, himp, h => by
      have ha : FullS12ProofAx Ax [f₁ a] [f₂ a] := himp a List.mem_cons_self
      have h1 : FullS12ProofAx Ax Γ (f₂ a :: (rest.map f₁ ++ post)) :=
        .cut (f₁ a)
          (.weaken (fun _ m => m)
            (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              fun m' => List.Mem.tail _ (List.Mem.tail _ m')) h)
          (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
            (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0)) ha)
      have h2 := fullS12_mapR_iff (Ax := Ax) f₁ f₂ rest Γ (f₂ a :: post)
        (fun b hb => himp b (List.Mem.tail _ hb))
        (.weaken (fun _ m => m) (fun _ md =>
            (List.mem_cons.mp md).elim
              (· ▸ List.mem_append_right _ List.mem_cons_self)
              fun m1 => (List.mem_append.mp m1).elim
                (List.mem_append_left _)
                fun m2 => List.mem_append_right _ (List.Mem.tail _ m2)) h1)
      exact .weaken (fun _ m => m) (fun _ md =>
          (List.mem_append.mp md).elim
            (fun m1 => List.Mem.tail _ (List.mem_append_left _ m1))
            fun m2 => (List.mem_cons.mp m2).elim (· ▸ List.mem_cons_self)
              fun m3 => List.Mem.tail _ (List.mem_append_right _ m3)) h2

private theorem fullS12_mapL_iff {α : Type} {ctx : Nat} {Ax : ∀ c, BussForm c → Prop}
    (f₁ f₂ : α → BussForm ctx) :
    ∀ (xs : List α) (post Δ : List (BussForm ctx)),
      (∀ x ∈ xs, FullS12ProofAx Ax [f₁ x] [f₂ x]) →
      FullS12ProofAx Ax (xs.map f₂ ++ post) Δ →
      FullS12ProofAx Ax (xs.map f₁ ++ post) Δ
  | [], _, _, _, h => h
  | a :: rest, post, Δ, himp, h => by
      have ha : FullS12ProofAx Ax [f₁ a] [f₂ a] := himp a List.mem_cons_self
      have h1 : FullS12ProofAx Ax (f₁ a :: (rest.map f₂ ++ post)) Δ :=
        .cut (f₂ a)
          (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
            (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0)) ha)
          (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
            (fun _ m => m) h)
      have h2 := fullS12_mapL_iff (Ax := Ax) f₁ f₂ rest (f₁ a :: post) Δ
        (fun b hb => himp b (List.Mem.tail _ hb))
        (.weaken (fun _ mg =>
            (List.mem_cons.mp mg).elim
              (· ▸ List.mem_append_right _ List.mem_cons_self)
              fun m1 => (List.mem_append.mp m1).elim
                (List.mem_append_left _)
                fun m2 => List.mem_append_right _ (List.Mem.tail _ m2))
          (fun _ m => m) h1)
      exact .weaken (fun _ mg =>
          (List.mem_append.mp mg).elim
            (fun m1 => List.Mem.tail _ (List.mem_append_left _ m1))
            fun m2 => (List.mem_cons.mp m2).elim (· ▸ List.mem_cons_self)
              fun m3 => List.Mem.tail _ (List.mem_append_right _ m3))
        (fun _ m => m) h2

/-- **Syntactic Round-Trip Recovery (`V1SOProof → FullS12ProofAx S12RsuvAx`):**
Any two-sorted `V¹` derivation of the backward-translated `Σ₁ᵇ` sequent
`Γ.map rsuvToTwoSorted ⇒ Δ.map rsuvToTwoSorted` compiles forward to `S¹₂` and collapses via
`s12_roundTrip_iff` back to the original single-sorted sequent `Γ ⇒ Δ`. -/
theorem v1_to_s12Rsuv_map {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ)
    (π : V1SOProof (Γ.map rsuvToTwoSorted) (Δ.map rsuvToTwoSorted)) :
    FullS12ProofAx S12RsuvAx Γ Δ := by
  let σ_enc : Fin (0 + ctx) → PV1Term false ctx :=
    fun i => concatSentinelTerm (.var ⟨i.val, by omega⟩)
  have hf := fullS12ProofAx_subst s12RsuvAxSpec σ_enc (v1_to_s12_rsuv π (stdRSUVBind 0 ctx))
  rw [List.map_map, List.map_map, List.map_map, List.map_map] at hf
  change FullS12ProofAx S12RsuvAx (Γ.map rsuvRoundTripSingleSorted)
    (Δ.map rsuvRoundTripSingleSorted) at hf
  have h1 := fullS12_mapR_iff (Ax := S12RsuvAx)
    rsuvRoundTripSingleSorted id Δ (Γ.map rsuvRoundTripSingleSorted) []
    (fun δ mδ => (s12_roundTrip_iff δ (hΔ δ mδ)).1)
    (by simpa only [List.append_nil] using hf)
  have h2 := fullS12_mapL_iff (Ax := S12RsuvAx)
    id rsuvRoundTripSingleSorted Γ [] (Δ.map id)
    (fun γ mγ => (s12_roundTrip_iff γ (hΓ γ mγ)).2)
    (by simpa only [List.append_nil] using h1)
  simpa only [List.append_nil, List.map_id] using h2

/-- **Theorem 2 (`v1_rsuv_biinterpretable_s12` — Level-1 Bidirectional RSUV Isomorphism
`V¹ ≃_{RSUV} S¹₂`, Cook–Nguyen Theorem V.4.25):**
Packages the complete bidirectional proof-theoretic and semantic isomorphism between two-sorted `V¹`
(`V1Proof`, `CookNguyenV1Proof`, `V1SOProof`) and single-sorted `S¹₂` (`S12Proof`, `FullS12Proof`,
`FullS12ProofAx S12RsuvAx`):
1. Forward proof compilers for `V1Proof`, `CookNguyenV1Proof`, and `V1SOProof` into
   `FullS12ProofAx S12RsuvAx`.
2. Backward proof compilers from both free-cut-free `S12Proof` and unrestricted `FullS12Proof`
   into `V1SOProof`.
3. Faithful round-trip recovery on `Σ₁ᵇ` sequents (`FullS12Proof → V1SOProof → FullS12ProofAx`)
   and syntactic single-sorted round-trip (`s12_roundTrip_iff`).
4. Constructive semantic round-trip truth equivalence (`rsuvRoundTripTwoSorted_sat_iff` and
   `rsuvRoundTripTwoSorted_closed_iff`). -/
theorem v1_rsuv_biinterpretable_s12 :
    -- (1) Forward compilers V¹ → S¹₂
    ((∀ {S : Nat → Bool} {Γ : List SigmaB0Form} {Δ : List Sig11},
        V1Proof S Γ Δ → ∀ {ctx : Nat} (B : RSUVBind ctx),
        FullS12ProofAx S12RsuvAx (Γ.map (rsuvToSingle0 B)) (Δ.map fun d => rsuvToSingle B d.toSO)) ∧
     (∀ {Γ : List SigmaB0Form} {Δ : List Sig11},
        CookNguyenV1Proof Γ Δ → ∀ {ctx : Nat} (B : RSUVBind ctx),
        FullS12ProofAx S12RsuvAx (Γ.map (rsuvToSingle0 B)) (Δ.map fun d => rsuvToSingle B d.toSO)) ∧
     (∀ {Γ Δ : List SOForm}, V1SOProof Γ Δ →
        ∀ {ctx : Nat} (B : RSUVBind ctx),
          FullS12ProofAx S12RsuvAx (Γ.map (rsuvToSingle B)) (Δ.map (rsuvToSingle B)))) ∧
    -- (2) Backward compilers S¹₂ → V¹
    ((∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
        S12Proof Γ Δ → V1SOProof (Γ.map rsuvToTwoSorted) (Δ.map rsuvToTwoSorted)) ∧
     (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
        AllSigma1b Γ → AllSigma1b Δ → FullS12Proof Γ Δ →
        V1SOProof (Γ.map rsuvToTwoSorted) (Δ.map rsuvToTwoSorted))) ∧
    -- (3) Syntactic round-trip recovery in S¹₂ and faithful interpretability
    ((∀ {ctx : Nat} (ψ : BussForm ctx),
        IsSigma1b ψ = true → S12Iff [] (rsuvRoundTripSingleSorted ψ) ψ) ∧
     (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
        AllSigma1b Γ → AllSigma1b Δ →
        V1SOProof (Γ.map rsuvToTwoSorted) (Δ.map rsuvToTwoSorted) →
        FullS12ProofAx S12RsuvAx Γ Δ)) ∧
    -- (4) Exact two-sorted semantic round-trip equivalence
    ((∀ (m k : Nat) (ρ : Nat → Nat) (σ : Nat → ParisWilkieAC0FregeIndependence.Word) (φ : SOForm),
        SOSat ρ σ (rsuvRoundTripTwoSorted m k φ) ↔
          SOSat (fun x => if x < m then ρ x else 0) (fun X => if X < k then σ X else []) φ) ∧
     (∀ φ : SOForm,
        SOSat (fun _ => 0) (fun _ => []) (rsuvRoundTripTwoSorted 0 0 φ) ↔
          SOSat (fun _ => 0) (fun _ => []) φ)) :=
  ⟨⟨fun q _ B => v1Proof_to_s12_rsuv q B,
    fun q _ B => cookNguyenV1_to_s12_rsuv q B,
    fun π _ B => v1_to_s12_rsuv π B⟩,
   ⟨fun h => s12_to_v1_rsuv h,
    fun hΓ hΔ h => fullS12_to_v1_rsuv hΓ hΔ h⟩,
   ⟨fun ψ hψ => s12_roundTrip_iff ψ hψ,
    fun hΓ hΔ π => v1_to_s12Rsuv_map hΓ hΔ π⟩,
   ⟨fun m k ρ σ φ => rsuvRoundTripTwoSorted_sat_iff m k ρ σ φ,
    fun φ => rsuvRoundTripTwoSorted_closed_iff φ⟩⟩

/-! ## Section 2: Transfer 3A — Independence in `S¹₁` and Unconditional Separation `S¹₁ ⊊ S¹₂` -/

/-- Single-sorted `BIT`-encoded relational Pigeonhole Principle formula in `S¹₁` (`S11Form`),
obtained as the RSUV translation of `phpSigmaB0Form`. -/
def phpBitS11 : S11Form :=
  rsuvSigmaB0ToS11 phpSigmaB0Form

/-- Single-sorted `BIT`-encoded running parity-prefix comprehension formula in `S¹₁`
(`S11Sigma1Form`), obtained as the RSUV translation of `.bExStr 1 (.len 0) isParityPrefixForm`. -/
def parityPrefixS11 : S11Sigma1Form :=
  rsuvSigmaB1ToS11 (.bExStr 1 (.len 0) isParityPrefixForm)

/-- **Transfer 3A (Ajtai Independence in `S¹₁`):**
Transporting `AC0FregePHPLowerBound.v0_cannot_prove_php` across the Level-0 RSUV isomorphism
(`v0_rsuv_iff_s11`) proves unconditionally that single-sorted `S¹₁` (`S11SharpProof`) cannot
prove the `BIT`-encoded Pigeonhole Principle `phpBitS11`. -/
theorem s11_unprovable_bit_php : IsEmpty (S11SharpProof [] [phpBitS11]) := by
  refine ⟨fun π => ?_⟩
  have hv0 : Nonempty (V0Proof [] [phpSigmaB0Form]) :=
    (v0_rsuv_iff_s11.1 [] [phpSigmaB0Form]).mpr ⟨π⟩
  rcases hv0 with ⟨q⟩
  exact v0_cannot_prove_php.false q

/-- **Transfer 3A (Parity Independence in Full `S¹₁`):**
Transporting `ParisWilkieAC0FregeIndependence.v0_cannot_prove_parity_comprehension` across
`v0_rsuv_iff_s11` proves unconditionally that even `S11Proof` (with `Σ₀ᵇ` bit-packing
comprehension `comp` and index-arithmetic `basicIdxArith`) cannot prove `parityPrefixS11`. -/
theorem s11_unprovable_bit_parity : IsEmpty (S11Proof [] [] [parityPrefixS11]) := by
  refine ⟨fun π => ?_⟩
  have hv0 : Nonempty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) :=
    (v0_rsuv_iff_s11.2.2.1 [] [] [.bExStr 1 (.len 0) isParityPrefixForm]).mpr ⟨π⟩
  rcases hv0 with ⟨q⟩
  exact v0_cannot_prove_parity_comprehension.false q

private theorem s11Form_toBussTop_valid {ctx : Nat} (Γ Δ : List S11Form)
    (hvalid : ∀ uenv cenv : Nat → Nat,
      (∀ γ ∈ Γ, γ.eval uenv cenv = true) → ∃ δ ∈ Δ, δ.eval uenv cenv = true) :
    FullS12ProofAx S12RsuvAx (Γ.map (·.toBussTop ctx)) (Δ.map (·.toBussTop ctx)) :=
  s12Rsuv_sigma0b_valid
    (fun g mg => let ⟨γ, _, e⟩ := List.mem_map.mp mg; e ▸ isSigma0b_s11Form_toBussTop ctx γ)
    (fun d md => let ⟨δ, _, e⟩ := List.mem_map.mp md; e ▸ isSigma0b_s11Form_toBussTop ctx δ)
    fun ρ hall => by
      let cenv : Nat → Nat := fun X => if h : X < ctx then ρ ⟨X, h⟩ else 1
      obtain ⟨δ, mδ, hδ⟩ := hvalid (fun _ => 0) cenv fun γ mγ =>
        (sat_s11Form_toBussTop_iff ρ γ).mp
          ((evalSigma0b_iff_sat ρ (isSigma0b_s11Form_toBussTop ctx γ)).mp
            (hall (γ.toBussTop ctx) (List.mem_map_of_mem mγ)))
      exact ⟨δ.toBussTop ctx, List.mem_map_of_mem mδ,
        (evalSigma0b_iff_sat ρ (isSigma0b_s11Form_toBussTop ctx δ)).mpr
          ((sat_s11Form_toBussTop_iff ρ δ).mpr hδ)⟩

/-- Constructive embedding `S¹₁ ⊆ S¹₂` for the sharply bounded fragment `S11SharpProof`. -/
theorem s11Sharp_embeds_into_s12Rsuv {ctx : Nat} {Γ Δ : List S11Form}
    (π : S11SharpProof Γ Δ) :
    FullS12ProofAx S12RsuvAx (Γ.map (·.toBussTop ctx)) (Δ.map (·.toBussTop ctx)) :=
  s11Form_toBussTop_valid Γ Δ (s11Sharp_sound π)

/-- Convert a two-sorted `SigmaB1Form` into `SOForm`. -/
def sigmaB1ToSO : SigmaB1Form → SOForm
  | .s0 φ => .s0 φ
  | .bExStr Y t φ => .exStr Y t (.s0 φ)

/-- `sigmaB1ToSO` always produces a `Σ¹_1` formula (`IsSigma11b = true`). -/
@[simp] theorem isSigma11b_sigmaB1ToSO : ∀ δ : SigmaB1Form, IsSigma11b (sigmaB1ToSO δ) = true
  | .s0 _ => rfl
  | .bExStr _ _ _ => rfl

private theorem sigmaB1Form_hasStrVar_false_imp_hasFreeStrSO (Z : Nat) :
    ∀ δ : SigmaB1Form, δ.hasStrVar Z = false → hasFreeStrSO Z (sigmaB1ToSO δ) = false
  | .s0 _, h => h
  | .bExStr Y _ _, h => by
      dsimp only [SigmaB1Form.hasStrVar] at h
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [sigmaB1ToSO, hasFreeStrSO]
      have hne : Y ≠ Z := h.1.1
      simp only [hne, ↓reduceIte, h.1.2, h.2]; rfl

private theorem renameFreeStrSO_s0_eq (Y Y' : Nat) (φ : SigmaB0Form) :
    renameFreeStrSO Y Y' (.s0 φ) = .s0 (renameStrS0 Y Y' φ) := rfl

private theorem sat_renameStrS0_v0 {Y Y' : Nat} {φ : SigmaB0Form}
    (hY' : φ.hasStrVar Y' = false) (ρ : Nat → Nat)
    (σ : Nat → ParisWilkieAC0FregeIndependence.Word)
    (w : ParisWilkieAC0FregeIndependence.Word) :
    satSigmaB0 ρ (updateEnv σ Y' w) (renameStrS0 Y Y' φ) =
      satSigmaB0 ρ (updateEnv σ Y w) φ := by
  have hs := soSat_renameFreeStrSO (Y := Y) (Z := Y') (φ := .s0 φ) rfl ρ (updateEnv σ Y' w)
  have hus : updateEnv (updateEnv σ Y' w) Y (updateEnv σ Y' w Y') =
      updateEnv (updateEnv σ Y' w) Y w := by
    funext Z; rcases Decidable.em (Z = Y) with rfl | hne
    · rw [updateEnv_same, updateEnv_same, updateEnv_same]
    · rw [updateEnv_ne _ _ hne, updateEnv_ne _ _ hne]
  rw [hus] at hs
  have hs2 : SOSat ρ (updateEnv (updateEnv σ Y' w) Y w) (.s0 φ) ↔
      SOSat ρ (updateEnv σ Y w) (.s0 φ) := by
    rcases Decidable.em (Y' = Y) with rfl | hne
    · have heq : updateEnv (updateEnv σ Y' w) Y' w = updateEnv σ Y' w := by
        funext Z; rcases Decidable.em (Z = Y') with rfl | hz
        · rw [updateEnv_same, updateEnv_same]
        · rw [updateEnv_ne _ _ hz, updateEnv_ne _ _ hz]
      rw [heq]
    · have hcom : updateEnv (updateEnv σ Y' w) Y w = updateEnv (updateEnv σ Y w) Y' w := by
        funext Z
        rcases Decidable.em (Z = Y) with rfl | hZY
        · rw [updateEnv_same, updateEnv_ne _ _ (Ne.symm hne), updateEnv_same]
        · rcases Decidable.em (Z = Y') with rfl | hZY'
          · rw [updateEnv_ne _ _ hZY, updateEnv_same, updateEnv_same]
          · rw [updateEnv_ne _ _ hZY, updateEnv_ne _ _ hZY', updateEnv_ne _ _ hZY', updateEnv_ne _ _ hZY]
      rw [hcom, soSat_updateStr_unused w (show hasFreeStrSO Y' (.s0 φ) = false from hY')]
  dsimp only [SOSat] at hs hs2
  exact Bool.eq_iff_iff.mpr (hs.trans hs2)

/-- Constructive embedding `V⁰ ⊆ V¹` (`V0SigmaB1Proof → V1SOProof`). -/
theorem v0SigmaB1_to_v1so {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : V0SigmaB1Proof L Γ Δ) :
    V1SOProof (Γ.map .s0) (Δ.map sigmaB1ToSO) := by
  induction π with
  | @ofV0 _ Γ Δ q =>
      have h1 : Γ.map SOForm.s0 = (Γ.map V1BaseEntry.s0).map V1BaseEntry.toSO := by
        rw [List.map_map]; rfl
      have h2 : (Δ.map SigmaB1Form.s0).map sigmaB1ToSO =
          (Δ.map V1BaseEntry.s0).map V1BaseEntry.toSO := by
        rw [List.map_map, List.map_map]; rfl
      rw [h1, h2]
      exact .baseValid (Γ.map V1BaseEntry.s0) (Δ.map V1BaseEntry.s0) fun ρ σ hΓ => by
        obtain ⟨δ, mδ, hδ⟩ := v0Proof_sound q ρ σ fun γ mγ =>
          hΓ (.s0 γ) (List.mem_map_of_mem mγ)
        exact ⟨.s0 δ, List.mem_map_of_mem mδ, hδ⟩
  | weakL φ _ ih => exact .weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) ih
  | weakR δ _ ih => exact .weaken (fun _ m => m) (fun _ m => List.mem_cons_of_mem _ m) ih
  | contrL φ _ ih =>
      dsimp only [List.map] at ih ⊢
      exact .weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self)
        fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _))
        (fun _ m => m) ih
  | contrR δ _ ih =>
      dsimp only [List.map] at ih ⊢
      exact .weaken (fun _ m => m) (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self)
        fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _)) ih
  | @exchL _ Γ₁ Γ₂ Δ φ ψ _ ih =>
      simp only [List.map_append, List.map_cons] at ih ⊢
      exact .weaken (fun _ m => (List.mem_append.mp m).elim (List.mem_append_left _)
        fun m1 => (List.mem_cons.mp m1).elim
          (· ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
          fun m2 => (List.mem_cons.mp m2).elim
            (· ▸ List.mem_append_right _ List.mem_cons_self)
            fun m3 => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m3)))
        (fun _ m => m) ih
  | @exchR _ Γ Δ₁ Δ₂ δ₁ δ₂ _ ih =>
      simp only [List.map_append, List.map_cons] at ih ⊢
      exact .weaken (fun _ m => m) (fun _ m => (List.mem_append.mp m).elim (List.mem_append_left _)
        fun m1 => (List.mem_cons.mp m1).elim
          (· ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
          fun m2 => (List.mem_cons.mp m2).elim
            (· ▸ List.mem_append_right _ List.mem_cons_self)
            fun m3 => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m3))) ih
  | comp _ Y i t θ htY hθY hi => exact .compR Y i t θ htY hθY hi
  | @exStrR _ Γ Δ Y F φ _ ih =>
      dsimp only [List.map, sigmaB1ToSO] at ih ⊢
      let Y' := max (Y + 1)
        (max (pfiStrBoundT F.lenTerm)
          (max (pfiStrBound F.bitForm) (max (pfiStrBound φ) (pfiStrBound (φ.substStr Y F)))))
      let i := max F.lenTerm.maxVar (max F.bitVar F.bitForm.maxVar) + 1
      have htY' : F.lenTerm.hasStrVar Y' = false := pfi_hasStrVar_false_of_boundT (by omega)
      have hPY' : F.bitForm.hasStrVar Y' = false := pfi_hasStrVar_false_of_bound _ (by omega)
      have hφY' : φ.hasStrVar Y' = false := pfi_hasStrVar_false_of_bound _ (by omega)
      have hsubY' : (φ.substStr Y F).hasStrVar Y' = false := pfi_hasStrVar_false_of_bound _ (by omega)
      have hi_lt : F.lenTerm.maxVar < i := by omega
      let θi : SigmaB0Form :=
        .bEx F.bitVar (.add (.var i) .one) (.and (.eq (.var F.bitVar) (.var i)) F.bitForm)
      have hθiY' : θi.hasStrVar Y' = false := by
        dsimp only [θi, SigmaB0Form.hasStrVar]; rw [hPY']; rfl
      have hcomp : V1SOProof [] [.exStr Y' F.lenTerm (.s0 (.bAll i F.lenTerm (.iff (.mem (.var i) Y') θi)))] :=
        .compR Y' i F.lenTerm θi htY' hθiY' hi_lt
      have hstep : V1SOProof
          [.exStr Y' F.lenTerm (.s0 (.bAll i F.lenTerm (.iff (.mem (.var i) Y') θi))), .s0 (φ.substStr Y F)]
          [.exStr Y F.lenTerm (.s0 φ)] := by
        refine .exStrL Y'
          ⟨htY', rfl, fun h => absurd rfl h,
           fun _ m => (List.mem_singleton.mp m) ▸ hsubY',
           fun _ m => by
             rw [List.mem_singleton.mp m]
             have hne : Y ≠ Y' := by omega
             dsimp only [hasFreeStrSO]; simp [htY', hne, hφY']⟩ ?_
        refine .exStrR Y' rfl
          (.ax List.mem_cons_self List.mem_cons_self) ?_
        rw [renameFreeStrSO_s0_eq, renameFreeStrSO_s0_eq]
        refine .baseValid
          [.s0 (.eq (.len Y') F.lenTerm),
           .s0 (renameStrS0 Y' Y' (.bAll i F.lenTerm (.iff (.mem (.var i) Y') θi))),
           .s0 (φ.substStr Y F)]
          [.s0 (renameStrS0 Y Y' φ)] fun ρ σ hall => ?_
        have hlen := hall (.s0 (.eq (.len Y') F.lenTerm)) List.mem_cons_self
        have hall_b := hall (.s0 (renameStrS0 Y' Y' (.bAll i F.lenTerm (.iff (.mem (.var i) Y') θi))))
          (List.mem_cons_of_mem _ List.mem_cons_self)
        have hsub := hall (.s0 (φ.substStr Y F))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        dsimp only [V1BaseEntry.toSO, SOSat, satSigmaB0] at hlen hall_b hsub ⊢
        rw [decide_eq_true_eq] at hlen
        have hσ_eq : updateEnv σ Y' (σ Y') = σ := by
          funext Z; rcases Decidable.em (Z = Y') with rfl | hne
          · rw [updateEnv_same]
          · rw [updateEnv_ne _ _ hne]
        have hall_b' : satSigmaB0 ρ σ (.bAll i F.lenTerm (.iff (.mem (.var i) Y') θi)) = true := by
          have hb := (soSat_renameFreeStrSO (Y := Y') (Z := Y')
            (φ := .s0 (.bAll i F.lenTerm (.iff (.mem (.var i) Y') θi))) rfl ρ σ).mp hall_b
          dsimp only [SOSat] at hb
          rwa [hσ_eq] at hb
        have hY'_eq : σ Y' = F.eval ρ σ := by
          apply List.ext_getElem
          · rw [SigmaB0StrDef.eval_length]; exact hlen
          · intro j hj1 hj2
            rw [SigmaB0StrDef.eval_length] at hj2
            dsimp only [satSigmaB0] at hall_b'
            rw [List.all_eq_true] at hall_b'
            have hbi := hall_b' j (List.mem_range.mpr hj2)
            rw [satSigmaB0_iff, beq_iff_eq] at hbi
            have hmem : satSigmaB0 (updateEnv ρ i j) σ (.mem (.var i) Y') =
                OracleCircuit.lookup (σ Y') j := by
              dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
            have hi_gt_p : maxNumVarSO (.s0 F.bitForm) < i := by
              show F.bitForm.maxVar < i; omega
            have hθev : satSigmaB0 (updateEnv ρ i j) σ θi =
                satSigmaB0 (updateEnv ρ F.bitVar j) σ F.bitForm := by
              dsimp only [θi, satSigmaB0]
              have hev1 : NumTerm.eval (updateEnv ρ i j) σ (.add (.var i) .one) = j + 1 := by
                dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
              rw [hev1]
              apply Bool.eq_iff_iff.mpr
              rw [List.any_eq_true]
              constructor
              · rintro ⟨k, _, heq⟩
                rw [Bool.and_eq_true, decide_eq_true_eq] at heq
                dsimp only [NumTerm.eval, NumTerm.evalLen] at heq
                rw [updateEnv_same, updateEnv_ne _ _ (by omega : i ≠ F.bitVar),
                  updateEnv_same] at heq
                rcases heq with ⟨rfl, hp⟩
                have hfresh : satSigmaB0 (updateEnv (updateEnv ρ F.bitVar k) i k) σ F.bitForm =
                    satSigmaB0 (updateEnv ρ F.bitVar k) σ F.bitForm :=
                  Bool.eq_iff_iff.mpr (by
                    simpa only [SOSat] using soSat_updateNum_fresh (y := i) k
                      (φ := .s0 F.bitForm) hi_gt_p (updateEnv ρ F.bitVar k) σ)
                have hup : updateEnv (updateEnv ρ i k) F.bitVar k =
                    updateEnv (updateEnv ρ F.bitVar k) i k := by
                  funext z; rcases Decidable.em (z = F.bitVar) with rfl | hzf
                  · rw [updateEnv_same, updateEnv_ne _ _ (by omega : F.bitVar ≠ i), updateEnv_same]
                  · rcases Decidable.em (z = i) with rfl | hzi
                    · rw [updateEnv_ne _ _ hzf, updateEnv_same, updateEnv_same]
                    · rw [updateEnv_ne _ _ hzf, updateEnv_ne _ _ hzi, updateEnv_ne _ _ hzi,
                        updateEnv_ne _ _ hzf]
                rw [hup] at hp; exact hfresh ▸ hp
              · intro hp
                refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
                rw [Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨?_, ?_⟩
                · dsimp only [NumTerm.eval, NumTerm.evalLen]
                  rw [updateEnv_same, updateEnv_ne _ _ (by omega : i ≠ F.bitVar), updateEnv_same]
                have hfresh : satSigmaB0 (updateEnv (updateEnv ρ F.bitVar j) i j) σ F.bitForm =
                    satSigmaB0 (updateEnv ρ F.bitVar j) σ F.bitForm :=
                  Bool.eq_iff_iff.mpr (by
                    simpa only [SOSat] using soSat_updateNum_fresh (y := i) j
                      (φ := .s0 F.bitForm) hi_gt_p (updateEnv ρ F.bitVar j) σ)
                have hup : updateEnv (updateEnv ρ i j) F.bitVar j =
                    updateEnv (updateEnv ρ F.bitVar j) i j := by
                  funext z; rcases Decidable.em (z = F.bitVar) with rfl | hzf
                  · rw [updateEnv_same, updateEnv_ne _ _ (by omega : F.bitVar ≠ i), updateEnv_same]
                  · rcases Decidable.em (z = i) with rfl | hzi
                    · rw [updateEnv_ne _ _ hzf, updateEnv_same, updateEnv_same]
                    · rw [updateEnv_ne _ _ hzf, updateEnv_ne _ _ hzi, updateEnv_ne _ _ hzi,
                        updateEnv_ne _ _ hzf]
                rw [hup]; exact hfresh.trans hp
            rw [hmem, hθev] at hbi
            have hev_lu : OracleCircuit.lookup (F.eval ρ σ) j =
                satSigmaB0 (updateEnv ρ F.bitVar j) σ F.bitForm := by
              rw [SigmaB0StrDef.eval_lookup, decide_eq_true hj2, Bool.true_and]
            have hlu_eq : OracleCircuit.lookup (σ Y') j = OracleCircuit.lookup (F.eval ρ σ) j :=
              hbi.trans hev_lu.symm
            dsimp only [OracleCircuit.lookup] at hlu_eq
            rw [List.getElem?_eq_getElem hj1,
              List.getElem?_eq_getElem (by rwa [SigmaB0StrDef.eval_length])] at hlu_eq
            exact hlu_eq
        refine ⟨.s0 (renameStrS0 Y Y' φ), List.mem_cons_self, ?_⟩
        dsimp only [V1BaseEntry.toSO, SOSat]
        rw [← hσ_eq, sat_renameStrS0_v0 hφY', hY'_eq]
        exact (satSigmaB0_substStr Y F φ ρ σ).symm.trans hsub
      let C₁ : SOForm := .s0 (φ.substStr Y F)
      let C₂ : SOForm := .exStr Y' F.lenTerm (.s0 (.bAll i F.lenTerm (.iff (.mem (.var i) Y') θi)))
      refine .cut C₁ (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
        (· ▸ List.mem_cons_self) fun m' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')) ih) ?_
      refine .cut C₂ (.weaken (fun _ m => False.elim (List.not_mem_nil m))
        (fun _ md => (List.mem_singleton.mp md) ▸ List.mem_cons_self) hcomp) ?_
      exact .weaken
        (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            fun m2 => False.elim (List.not_mem_nil m2))
        (fun _ md => (List.mem_singleton.mp md) ▸ List.mem_cons_self) hstep
  | cutSigmaB0 φ _ _ ih1 ih2 => exact .cut (.s0 φ) ih1 ih2
  | @cutSigmaB1 _ Γ Δ Y t ψ htY _ hΓY hΔY _ _ ih1 ih2 =>
      refine .cut (.exStr Y t (.s0 ψ)) ih1 ?_
      refine .exStrL Y
        ⟨htY, rfl, fun h => absurd rfl h,
         fun γ mγ => let ⟨g, mg, e⟩ := List.mem_map.mp mγ; e ▸ hΓY g mg,
         fun δ mδ => let ⟨d, md, e⟩ := List.mem_map.mp mδ
           e ▸ sigmaB1Form_hasStrVar_false_imp_hasFreeStrSO Y d (hΔY d md)⟩ ?_
      have hren : V1SOProof [.s0 (renameStrS0 Y Y ψ)] [.s0 ψ] :=
        .baseValid [.s0 (renameStrS0 Y Y ψ)] [.s0 ψ] fun ρ σ hall => by
          have hs := hall (.s0 (renameStrS0 Y Y ψ)) List.mem_cons_self
          dsimp only [V1BaseEntry.toSO, SOSat] at hs ⊢
          have hs2 := (soSat_renameFreeStrSO (Y := Y) (Z := Y) (φ := .s0 ψ) rfl ρ σ).mp hs
          have hσ_eq : updateEnv σ Y (σ Y) = σ := by
            funext Z; rcases Decidable.em (Z = Y) with rfl | hne
            · rw [updateEnv_same]
            · rw [updateEnv_ne _ _ hne]
          rw [hσ_eq] at hs2
          exact ⟨.s0 ψ, List.mem_cons_self, hs2⟩
      exact .cut (.s0 ψ)
        (.weaken (fun _ mg => (List.mem_singleton.mp mg) ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          (fun _ md => (List.mem_singleton.mp md) ▸ List.mem_cons_self) hren)
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m1 => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1)))
          (fun _ m => m) ih2)

private theorem fullS12_s11Form_to_bussTop_bridge {ctx : Nat} (γ : S11Form) :
    let ren : Fin (0 + ctx) → Fin ctx := fun i => ⟨i.val, by omega⟩
    FullS12ProofAx S12RsuvAx
      [(rsuvToSingle (stdRSUVBind 0 ctx) (.s0 (rsuvS11ToV0 γ))).rename ren]
      [γ.toBussTop ctx] ∧
    FullS12ProofAx S12RsuvAx
      [γ.toBussTop ctx]
      [(rsuvToSingle (stdRSUVBind 0 ctx) (.s0 (rsuvS11ToV0 γ))).rename ren] := by
  intro ren
  have hs0_l : IsSigma0b ((rsuvToSingle (stdRSUVBind 0 ctx) (.s0 (rsuvS11ToV0 γ))).rename ren) = true := by
    rw [isSigma0b_rename]; exact isSigma0b_rsuvToSingle0 _ _
  have hs0_r : IsSigma0b (γ.toBussTop ctx) = true := isSigma0b_s11Form_toBussTop ctx γ
  have heqv : ∀ ρ : Fin ctx → Nat,
      evalSigma0b ρ ((rsuvToSingle (stdRSUVBind 0 ctx) (.s0 (rsuvS11ToV0 γ))).rename ren) =
        evalSigma0b ρ (γ.toBussTop ctx) := fun ρ => by
    apply Bool.eq_iff_iff.mpr
    rw [evalSigma0b_iff_sat _ hs0_l, evalSigma0b_iff_sat _ hs0_r, sat_rename,
      rsuvToSingle_sat_iff, SOSat, sat_s11Form_toBussTop_iff]
    have hm : (stdRSUVBind 0 ctx).toNumEnv (fun j => ρ (ren j)) = (fun _ => 0) := by
      funext x; dsimp only [RSUVBind.toNumEnv, stdRSUVBind]
      have hf : ¬ x < 0 := Nat.not_lt_zero x
      simp only [hf, ↓reduceDIte]; exact bitLen_zero
    have hc : (stdRSUVBind 0 ctx).toStrEnv (fun j => ρ (ren j)) =
        fun X => decodeWordRSUV (if h : X < ctx then ρ ⟨X, h⟩ else 1) := by
      funext X; dsimp only [RSUVBind.toStrEnv, stdRSUVBind]
      rcases Decidable.em (X < ctx) with h | h
      · simp only [h, ↓reduceDIte]
        exact congrArg (fun k : Fin ctx => decodeWordRSUV (ρ k)) (Fin.ext (Nat.zero_add X))
      · simp only [h, ↓reduceDIte]; rfl
    rw [hm, hc, ← eval_rsuvSigmaB0ToS11 (rsuvS11ToV0 γ) (fun _ => 0)
      (fun X => if h : X < ctx then ρ ⟨X, h⟩ else 1), rsuvSigmaB0ToS11_rsuvS11ToV0]
  exact ⟨s12Rsuv_s0_1 (fun _ m => (List.mem_singleton.mp m) ▸ hs0_l) hs0_r
      fun ρ h => by rw [← heqv ρ]; exact h _ List.mem_cons_self,
    s12Rsuv_s0_1 (fun _ m => (List.mem_singleton.mp m) ▸ hs0_r) hs0_l
      fun ρ h => by rw [heqv ρ]; exact h _ List.mem_cons_self⟩

private theorem bussForm_substOne_var0_liftRen_succ' {ctx : Nat} (φ : BussForm (ctx + 1)) :
    (φ.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = φ := by
  rw [bussForm_subst_rename]
  have hid : (fun i : Fin (ctx + 1) => substOne (b := false) (.var 0) (liftRen Fin.succ i)) =
      PV1Term.var := by
    funext i; cases i using Fin.cases <;> rfl
  rw [hid, bussForm_subst_var]

private theorem fullS12_s11Sigma1_to_buss_bridge {ctx : Nat} (δ : S11Sigma1Form) :
    let ren : Fin (0 + ctx) → Fin ctx := fun i => ⟨i.val, by omega⟩
    FullS12ProofAx S12RsuvAx
      [(rsuvToSingle (stdRSUVBind 0 ctx) (sigmaB1ToSO (rsuvS11Sigma1ToV0 δ))).rename ren]
      [δ.toBuss ctx] := by
  intro ren
  cases δ with
  | s0 φ => exact (fullS12_s11Form_to_bussTop_bridge φ).1
  | exStrCode Y lenB φ =>
      dsimp only [rsuvS11Sigma1ToV0, sigmaB1ToSO, rsuvToSingle, S11Sigma1Form.toBuss]
      let ct0 := rsuvCarrier (stdRSUVBind 0 ctx) lenB.toNumTerm
      let t0 := rsuvSmashTerm twoPV1Term (s1Term ct0)
      let body0 := rsuvToSingle0 ((stdRSUVBind 0 ctx).pushStr Y) (rsuvS11ToV0 φ)
      let conj0 : BussForm (0 + ctx + 1) :=
        .conj (.conj (.le oneTerm (.var 0))
          (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct0.rename Fin.succ)))) body0
      let conj1 : BussForm (ctx + 1) := conj0.rename (liftRen ren)
      let ct2 := lenB.toCarrier (fun _ => zeroTerm) (stdCodeMap ctx)
      let t2 := rsuvSmashTerm twoPV1Term (s1Term ct2)
      let body2 := φ.toBuss (fun _ => zeroTerm)
        (fun Z => if Z = Y then .var 0 else (stdCodeMap ctx Z).rename Fin.succ)
      let conj2 : BussForm (ctx + 1) :=
        .conj (.conj (.le oneTerm (.var 0))
          (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct2.rename Fin.succ)))) body2
      change FullS12ProofAx S12RsuvAx [.exB (t0.rename ren) conj1] [.exB t2 conj2]
      have hconj0_s0 : IsSigma0b conj0 = true := by
        dsimp only [conj0, IsSigma0b, body0]; rw [isSigma0b_rsuvToSingle0]; rfl
      have hconj1_s0 : IsSigma0b conj1 = true := by
        dsimp only [conj1]; rw [isSigma0b_rename]; exact hconj0_s0
      have hb2_s0 : IsSigma0b body2 = true := isSigma0b_s11Form_toBuss _ _ _
      have hconj2_s0 : IsSigma0b conj2 = true := by
        dsimp only [conj2, IsSigma0b]; rw [hb2_s0]; rfl
      have hlen_eq : ∀ env : Fin ctx → Nat,
          bitLen (evalTermPure (fun j => env (ren j)) ct0) = bitLen (evalTermPure env ct2) := fun env => by
        dsimp only [ct0, ct2]
        rw [bitLen_eval_rsuvCarrier, bitLen_eval_s11Idx_toCarrier]
        have hm : (stdRSUVBind 0 ctx).toNumEnv (fun j => env (ren j)) = (fun _ => 0) := by
          funext x; dsimp only [RSUVBind.toNumEnv, stdRSUVBind]
          have hf : ¬ x < 0 := Nat.not_lt_zero x
          simp only [hf, ↓reduceDIte]; exact bitLen_zero
        have hc : (fun X => evalTermPure env (stdCodeMap ctx X)) =
            fun X => if h : X < ctx then env ⟨X, h⟩ else 1 := by
          funext X; dsimp only [stdCodeMap]; rcases Decidable.em (X < ctx) with h | h
          · simp only [h, ↓reduceDIte]; rfl
          · simp only [h, ↓reduceDIte]; rfl
        have hu0 : (fun _ : Nat => bitLen (evalTermPure env zeroTerm)) = (fun _ => 0) :=
          funext fun _ => bitLen_zero
        rw [hm, hu0, hc, S11Idx.eval_eq_evalLen]
        dsimp only [NumTerm.eval]
        rw [evalLen_toNumTerm]
        have hlen_str : (fun X => ((stdRSUVBind 0 ctx).toStrEnv (fun j => env (ren j)) X).length) =
            fun X => bitLen ((if h : X < ctx then env ⟨X, h⟩ else 1) / 2) := by
          funext X; dsimp only [RSUVBind.toStrEnv, stdRSUVBind]
          rcases Decidable.em (X < ctx) with h | h
          · simp only [h, ↓reduceDIte, length_decodeWordRSUV]
            exact congrArg (fun k : Fin ctx => bitLen (env k / 2)) (Fin.ext (Nat.zero_add X))
          · simp only [h, ↓reduceDIte, length_decodeWordRSUV]; rfl
        rw [hlen_str]
      refine .exBL ?_
      dsimp only [List.map, BussForm.rename]
      refine .exBR (.var 0) ?_ ?_
      · have hle : FullS12ProofAx S12RsuvAx
            [.le (.var 0) ((t0.rename ren).rename Fin.succ)]
            [.le (.var 0) (t2.rename Fin.succ)] :=
          s12Rsuv_s0_1 (fun _ m => (List.mem_singleton.mp m) ▸ rfl) rfl fun ρ' hall => by
            have h0 := hall _ List.mem_cons_self
            dsimp only [evalSigma0b] at h0 ⊢
            rw [decide_eq_true_eq] at h0 ⊢
            dsimp only [evalTermPure] at h0 ⊢
            let env : Fin ctx → Nat := fun i => ρ' i.succ
            rw [evalTerm_rename defaultOracleFamily Fin.succ ρ' (t0.rename ren),
              evalTerm_rename defaultOracleFamily ren env t0] at h0
            rw [evalTerm_rename defaultOracleFamily Fin.succ ρ' t2]
            dsimp only [t0, t2] at h0 ⊢
            change evalTermPure ρ' (.var 0) ≤
              evalTermPure (fun j => env (ren j)) (rsuvSmashTerm twoPV1Term (s1Term ct0)) at h0
            change evalTermPure ρ' (.var 0) ≤ evalTermPure env (rsuvSmashTerm twoPV1Term (s1Term ct2))
            rw [evalTermPure_rsuvSmashTerm] at h0 ⊢
            have hs1 : bitLen (evalTermPure (fun j => env (ren j)) (s1Term ct0)) =
                bitLen (evalTermPure env (s1Term ct2)) := by
              have hlen' : bitLen (evalTerm defaultOracleFamily (fun j => env (ren j)) ct0) =
                  bitLen (evalTerm defaultOracleFamily env ct2) := hlen_eq env
              dsimp only [evalTermPure]
              rw [evalTerm_s1Term defaultOracleFamily, evalTerm_s1Term defaultOracleFamily,
                bitLen_s1, bitLen_s1, hlen']
            have hsm : smash (evalTermPure (fun j => env (ren j)) twoPV1Term)
                  (evalTermPure (fun j => env (ren j)) (s1Term ct0)) =
                smash (evalTermPure env twoPV1Term)
                  (evalTermPure env (s1Term ct2)) := by
              dsimp only [smash]; rw [hs1, evalTermPure_twoPV1Term, evalTermPure_twoPV1Term]
            rwa [← hsm]
        exact .weaken
          (fun _ mg => (List.mem_singleton.mp mg) ▸ List.mem_cons_self)
          (fun _ md => (List.mem_singleton.mp md) ▸ List.mem_cons_self) hle
      · rw [bussForm_substOne_var0_liftRen_succ']
        refine .weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self)
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            fun m2 => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)) (fun _ m => m) ?_
        exact .weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
          (s12Rsuv_s0_1 (fun _ m => (List.mem_singleton.mp m) ▸ hconj1_s0) hconj2_s0 fun ρ' hall => by
            have ha := (evalSigma0b_iff_sat ρ' hconj1_s0).mp (hall _ List.mem_cons_self)
            apply (evalSigma0b_iff_sat ρ' hconj2_s0).mpr
            let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
            have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
            have hlift : (fun j : Fin (0 + ctx + 1) => consEnv y env (liftRen ren j)) =
                consEnv y (fun j => env (ren j)) := by
              funext j; cases j using Fin.cases <;> rfl
            dsimp only [conj1] at ha
            rw [sat_rename, hr, hlift] at ha
            dsimp only [conj0] at ha
            refine ⟨⟨ha.1.1, ?_⟩, ?_⟩
            · have hle0 := ha.1.2
              dsimp only [Sat] at hle0 ⊢
              rw [evalTermPure_bitLenTerm, evalTermPure_bitLenTerm] at hle0 ⊢
              have hct0 : evalTerm defaultOracleFamily (consEnv y (fun j => env (ren j))) (ct0.rename Fin.succ) =
                  evalTermPure (fun j => env (ren j)) ct0 :=
                evalTerm_rename defaultOracleFamily Fin.succ _ ct0
              have hct2 : evalTerm defaultOracleFamily ρ' (ct2.rename Fin.succ) =
                  evalTermPure env ct2 :=
                evalTerm_rename defaultOracleFamily Fin.succ ρ' ct2
              dsimp only [evalTermPure] at hle0 ⊢
              rw [hct0] at hle0
              rw [hct2]
              change bitLen (evalTermPure (consEnv y (fun j => env (ren j))) (halfTerm (.var 0))) =
                bitLen (evalTermPure (fun j => env (ren j)) ct0) at hle0
              change bitLen (evalTermPure ρ' (halfTerm (.var 0))) = bitLen (evalTermPure env ct2)
              rw [← hlen_eq env]
              exact hle0
            · have hb1 := ha.2
              dsimp only [body0] at hb1
              rw [rsuvToSingle0_sat_iff,
                ((stdRSUVBind 0 ctx).pushStr_envs (fun j => env (ren j)) Y y).1,
                ((stdRSUVBind 0 ctx).pushStr_envs (fun j => env (ren j)) Y y).2] at hb1
              dsimp only [body2]
              rw [← evalSigma0b_iff_sat ρ' hb2_s0, evalSigma0b_s11Form_toBuss, hr]
              have hm : (stdRSUVBind 0 ctx).toNumEnv (fun j => env (ren j)) = (fun _ => 0) := by
                funext x; dsimp only [RSUVBind.toNumEnv, stdRSUVBind]
                have hf : ¬ x < 0 := Nat.not_lt_zero x; simp only [hf, ↓reduceDIte]; exact bitLen_zero
              have hu0 : (fun _ : Nat => bitLen (evalTermPure (consEnv y env) zeroTerm)) = (fun _ => 0) :=
                funext fun _ => bitLen_zero
              have hc1 : updateEnv ((stdRSUVBind 0 ctx).toStrEnv (fun j => env (ren j))) Y (decodeWordRSUV y) =
                  fun Z => decodeWordRSUV (updateEnv (fun X => if h : X < ctx then env ⟨X, h⟩ else 1) Y y Z) := by
                funext Z; rcases Decidable.em (Z = Y) with rfl | hne
                · rw [updateEnv_same, updateEnv_same]
                · rw [updateEnv_ne _ _ hne, updateEnv_ne _ _ hne]
                  dsimp only [RSUVBind.toStrEnv, stdRSUVBind]
                  rcases Decidable.em (Z < ctx) with h | h
                  · simp only [h, ↓reduceDIte]
                    exact congrArg (fun k : Fin ctx => decodeWordRSUV (env k)) (Fin.ext (Nat.zero_add Z))
                  · simp only [h, ↓reduceDIte]; rfl
              have hc2 : (fun Z => evalTermPure (consEnv y env)
                  (if Z = Y then .var 0 else (stdCodeMap ctx Z).rename Fin.succ)) =
                  updateEnv (fun X => if h : X < ctx then env ⟨X, h⟩ else 1) Y y := by
                funext Z; rcases Decidable.em (Z = Y) with rfl | hne
                · simp only [↓reduceIte, updateEnv_same]; rfl
                · simp only [hne, ↓reduceIte, updateEnv_ne _ _ hne]
                  dsimp only [stdCodeMap]; rcases Decidable.em (Z < ctx) with h | h
                  · simp only [h, ↓reduceDIte]; rfl
                  · simp only [h, ↓reduceDIte]; rfl
              rw [hm, hc1, ← eval_rsuvSigmaB0ToS11 (rsuvS11ToV0 φ) (fun _ => 0) _,
                rsuvSigmaB0ToS11_rsuvS11ToV0] at hb1
              rw [hu0, hc2]
              exact hb1)

/-- **Constructive Embedding `S¹₁ ⊆ S¹₂` (`S11Proof [] Γ Δ → FullS12ProofAx S12RsuvAx`):**
Every closed/top-level single-sorted `S¹₁` derivation `S11Proof [] Γ Δ` compiles via RSUV into
single-sorted `S¹₂` (`FullS12ProofAx S12RsuvAx (Γ.map (·.toBussTop ctx)) (Δ.map (·.toBuss ctx))`). -/
theorem s11_embeds_into_s12Rsuv {ctx : Nat} {Γ : List S11Form} {Δ : List S11Sigma1Form}
    (π : S11Proof [] Γ Δ) :
    FullS12ProofAx S12RsuvAx (Γ.map (·.toBussTop ctx)) (Δ.map (·.toBuss ctx)) := by
  let ren : Fin (0 + ctx) → Fin ctx := fun i => ⟨i.val, by omega⟩
  have h1 := fullS12ProofAx_rename s12RsuvAxSpec ren
    (v1_to_s12_rsuv (v0SigmaB1_to_v1so (s11_to_v0_rsuv π)) (stdRSUVBind 0 ctx))
  simp only [List.map_map] at h1
  let fΓ : S11Form → BussForm ctx := fun γ =>
    (rsuvToSingle (stdRSUVBind 0 ctx) (.s0 (rsuvS11ToV0 γ))).rename ren
  let fΔ : S11Sigma1Form → BussForm ctx := fun δ =>
    (rsuvToSingle (stdRSUVBind 0 ctx) (sigmaB1ToSO (rsuvS11Sigma1ToV0 δ))).rename ren
  change FullS12ProofAx S12RsuvAx (Γ.map fΓ) (Δ.map fΔ) at h1
  have hR := fullS12_mapR_iff (Ax := S12RsuvAx) fΔ (·.toBuss ctx) Δ (Γ.map fΓ) []
    (fun δ _ => fullS12_s11Sigma1_to_buss_bridge δ) (by simpa only [List.append_nil] using h1)
  have hL := fullS12_mapL_iff (Ax := S12RsuvAx) (·.toBussTop ctx) fΓ Γ []
    (Δ.map (·.toBuss ctx)) (fun γ _ => (fullS12_s11Form_to_bussTop_bridge γ).2)
    (by simpa only [List.append_nil] using hR)
  simpa only [List.append_nil] using hL

private def prefixParityCond (kVar : Nat) : SigmaB0Form :=
  .and
    (.imp (.and (.lt .zero (.var kVar)) (.lt .zero (.len 0)))
      (.iff (.mem .zero 1) (.mem .zero 0)))
    (.bAll 2 (.len 0)
      (.imp (.and (.lt (.add (.var 2) .one) (.var kVar)) (.lt (.add (.var 2) .one) (.len 0)))
        (.iff (.mem (.add (.var 2) .one) 1)
          (.xorForm (.mem (.var 2) 1) (.mem (.add (.var 2) .one) 0)))))

private theorem satSigmaB0_renameStrS0_eq (Y Z : Nat) (φ : SigmaB0Form)
    (ρ : Nat → Nat) (σ : Nat → ParisWilkieAC0FregeIndependence.Word) :
    satSigmaB0 ρ σ (renameStrS0 Y Z φ) = satSigmaB0 ρ (updateEnv σ Y (σ Z)) φ :=
  Bool.eq_iff_iff.mpr (soSat_renameFreeStrSO (Y := Y) (Z := Z) (φ := .s0 φ) rfl ρ σ)

/-- **Constructive `V¹` Parity-Prefix Comprehension (`V1SOProof [] [.exStr 1 (.len 0) (.s0 isParityPrefixForm)]`):**
Proved genuinely in `V¹` via `Σ^B_1`-`IND` (`indSigma11b`) on prefix length `k ≤ |X₀|` and
`Σ^B_0`-comprehension (`compR`) extending the running-parity prefix one bit per step. -/
theorem v1SO_proves_parity_comprehension :
    V1SOProof [] [.exStr 1 (.len 0) (.s0 isParityPrefixForm)] := by
  let inv : SOForm := .exStr 1 (.len 0) (.s0 (prefixParityCond 10))
  have hinv_s1 : IsSigma11b inv = true := rfl
  have hcap_len : noCaptureSubstSO 10 (.len 0) inv = true := rfl
  have hfresh_ind : maxNumVarSO inv < 11 ∧ (∀ γ ∈ ([] : List SOForm), maxNumVarSO γ < 11) ∧
      (∀ δ ∈ ([] : List SOForm), maxNumVarSO δ < 11) :=
    ⟨by decide, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  have hbase : V1SOProof [] [substNumSO 10 .zero inv] := by
    have hcomp : V1SOProof []
        [.exStr 1 (.len 0) (.s0 (.bAll 20 (.len 0) (.iff (.mem (.var 20) 1) (.const false))))] :=
      .compR 1 20 (.len 0) (.const false) rfl rfl (by decide)
    have hcut0 : V1SOProof
        [.exStr 1 (.len 0) (.s0 (.bAll 20 (.len 0) (.iff (.mem (.var 20) 1) (.const false))))]
        [substNumSO 10 .zero inv] := by
      refine .exStrL 10 ⟨rfl, rfl, fun _ => rfl, fun _ m => False.elim (List.not_mem_nil m),
        fun _ m => by rw [List.mem_singleton.mp m]; rfl⟩ ?_
      refine .exStrR 10 rfl (.ax List.mem_cons_self List.mem_cons_self) ?_
      dsimp only [substNumSO]
      rw [renameFreeStrSO_s0_eq, renameFreeStrSO_s0_eq]
      refine .baseValid
        [.s0 (.eq (.len 10) (.len 0)),
         .s0 (renameStrS0 1 10 (.bAll 20 (.len 0) (.iff (.mem (.var 20) 1) (.const false))))]
        [.s0 (renameStrS0 1 10 ((prefixParityCond 10).substNum 10 .zero))] fun ρ σ _ => by
        refine ⟨.s0 (renameStrS0 1 10 ((prefixParityCond 10).substNum 10 .zero)),
          List.mem_cons_self, ?_⟩
        dsimp only [V1BaseEntry.toSO, SOSat]
        rw [satSigmaB0_renameStrS0_eq, satSigmaB0_substNum]
        simp [prefixParityCond, satSigmaB0, satSigmaB0_imp, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    exact .cut _ (.weaken (fun _ m => m)
      (fun _ md => (List.mem_singleton.mp md) ▸ List.mem_cons_self) hcomp) hcut0
  have hstep : V1SOProof [substNumSO 10 (.var 11) inv] [substNumSO 10 (.add (.var 11) .one) inv] := by
    refine .exStrL 10 ⟨rfl, rfl, fun _ => rfl, fun _ m => False.elim (List.not_mem_nil m),
      fun _ m => by rw [List.mem_singleton.mp m]; rfl⟩ ?_
    let prevXor : SigmaB0Form :=
      .bEx 21 (.len 0) (.and (.eq (.add (.var 21) .one) (.var 20))
        (.xorForm (.mem (.var 21) 10) (.mem (.var 20) 0)))
    let bitAtY : SigmaB0Form :=
      .or (.and (.eq (.var 20) .zero) (.mem .zero 0))
          (.and (.neg (.eq (.var 20) .zero)) prevXor)
    let stepBit : SigmaB0Form :=
      .or (.and (.eq (.var 20) (.var 11)) bitAtY)
          (.and (.neg (.eq (.var 20) (.var 11))) (.mem (.var 20) 10))
    have hcomp : V1SOProof []
        [.exStr 12 (.len 0) (.s0 (.bAll 20 (.len 0) (.iff (.mem (.var 20) 12) stepBit)))] :=
      .compR 12 20 (.len 0) stepBit rfl rfl (by decide)
    have hcut1 : V1SOProof
        [.exStr 12 (.len 0) (.s0 (.bAll 20 (.len 0) (.iff (.mem (.var 20) 12) stepBit))),
         .s0 (.eq (.len 10) (.len 0)),
         .s0 (renameStrS0 1 10 ((prefixParityCond 10).substNum 10 (.var 11)))]
        [substNumSO 10 (.add (.var 11) .one) inv] := by
      refine .exStrL 12 ⟨rfl, rfl, fun h => absurd rfl h,
        fun _ m => by
          rcases List.mem_cons.mp m with rfl | m1
          · rfl
          · rw [List.mem_singleton.mp m1]; rfl,
        fun _ m => by rw [List.mem_singleton.mp m]; rfl⟩ ?_
      refine .exStrR 12 rfl (.ax List.mem_cons_self List.mem_cons_self) ?_
      dsimp only [substNumSO]
      rw [renameFreeStrSO_s0_eq, renameFreeStrSO_s0_eq]
      refine .baseValid
        [.s0 (.eq (.len 12) (.len 0)),
         .s0 (renameStrS0 12 12 (.bAll 20 (.len 0) (.iff (.mem (.var 20) 12) stepBit))),
         .s0 (.eq (.len 10) (.len 0)),
         .s0 (renameStrS0 1 10 ((prefixParityCond 10).substNum 10 (.var 11)))]
        [.s0 (renameStrS0 1 12 ((prefixParityCond 10).substNum 10 (.add (.var 11) .one)))]
        fun ρ σ hall => by
        refine ⟨.s0 (renameStrS0 1 12 ((prefixParityCond 10).substNum 10 (.add (.var 11) .one))),
          List.mem_cons_self, ?_⟩
        have hlen12 := hall (.s0 (.eq (.len 12) (.len 0))) List.mem_cons_self
        have hall12 := hall (.s0 (renameStrS0 12 12 (.bAll 20 (.len 0) (.iff (.mem (.var 20) 12) stepBit))))
          (List.mem_cons_of_mem _ List.mem_cons_self)
        have hprev := hall (.s0 (renameStrS0 1 10 ((prefixParityCond 10).substNum 10 (.var 11))))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        dsimp only [V1BaseEntry.toSO, SOSat] at hlen12 hall12 hprev ⊢
        rw [satSigmaB0_renameStrS0_eq] at hall12 hprev ⊢
        have hσ12 : updateEnv σ 12 (σ 12) = σ := by
          funext Z; rcases Decidable.em (Z = 12) with rfl | hne
          · rw [updateEnv_same]
          · rw [updateEnv_ne _ _ hne]
        rw [hσ12] at hall12
        rw [satSigmaB0_substNum] at hprev ⊢
        have heval_y : NumTerm.eval ρ (updateEnv σ 1 (σ 10)) (.var 11) = ρ 11 := rfl
        have heval_y1 : NumTerm.eval ρ (updateEnv σ 1 (σ 12)) (.add (.var 11) .one) = ρ 11 + 1 := rfl
        rw [heval_y] at hprev
        rw [heval_y1]
        let y := ρ 11
        let σ₁₀ := updateEnv σ 1 (σ 10)
        let σ₁₂ := updateEnv σ 1 (σ 12)
        have h0_eq12 : σ₁₂ 0 = σ 0 := updateEnv_ne _ _ (by decide)
        have h0_eq10 : σ₁₀ 0 = σ 0 := updateEnv_ne _ _ (by decide)
        have hlen0 : (σ 0).length = (σ 0).length := rfl
        have hbit12 : ∀ j < (σ 0).length,
            OracleCircuit.lookup (σ 12) j =
              if j = y then (if j = 0 then OracleCircuit.lookup (σ 0) 0
                else (0 < j && decide (j - 1 < (σ 0).length)) &&
                  (OracleCircuit.lookup (σ 10) (j - 1) != OracleCircuit.lookup (σ 0) j))
              else OracleCircuit.lookup (σ 10) j := by
          intro j hj
          dsimp only [satSigmaB0] at hall12
          rw [List.all_eq_true] at hall12
          have hb := hall12 j (List.mem_range.mpr hj)
          rw [satSigmaB0_iff, beq_iff_eq] at hb
          dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hb
          have hstep_ev : satSigmaB0 (updateEnv ρ 20 j) σ stepBit =
              (if j = y then
                (if j = 0 then OracleCircuit.lookup (σ 0) 0
                 else (decide (j - 1 < (σ 0).length) &&
                   (OracleCircuit.lookup (σ 10) (j - 1) != OracleCircuit.lookup (σ 0) j)))
              else OracleCircuit.lookup (σ 10) j) := by
            dsimp only [stepBit, bitAtY, prevXor, y]
            simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same,
              updateEnv_ne _ _ (by decide : (11 : Nat) ≠ 20)]
            by_cases hjy : j = ρ 11
            · simp only [hjy, ↓reduceIte, decide_true, Bool.true_and, Bool.not_true,
                Bool.false_and, Bool.or_false]
              by_cases hj0 : ρ 11 = 0
              · simp [hj0]
              · simp only [hj0, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and,
                  Bool.false_and, Bool.false_or]
                apply Bool.eq_iff_iff.mpr
                rw [List.any_eq_true]
                constructor
                · rintro ⟨k, hk, heq⟩
                  rw [Bool.and_eq_true, decide_eq_true_eq] at heq
                  rw [updateEnv_ne _ _ (by decide : (20 : Nat) ≠ 21), updateEnv_same] at heq
                  have hky : k = ρ 11 - 1 := by omega
                  subst hky
                  rw [Bool.and_eq_true, decide_eq_true_eq]
                  refine ⟨List.mem_range.mp hk, ?_⟩
                  have hxor := heq.2
                  simp only [satSigmaB0_xorForm, satSigmaB0, NumTerm.eval, NumTerm.evalLen,
                    updateEnv_same, updateEnv_ne _ _ (by decide : (20 : Nat) ≠ 21)] at hxor
                  cases h1 : OracleCircuit.lookup (σ 10) (ρ 11 - 1) <;>
                    cases h2 : OracleCircuit.lookup (σ 0) (ρ 11) <;>
                    simp only [h1, h2] at hxor ⊢ <;> exact hxor
                · intro h
                  rw [Bool.and_eq_true, decide_eq_true_eq] at h
                  refine ⟨ρ 11 - 1, List.mem_range.mpr h.1, ?_⟩
                  rw [Bool.and_eq_true, decide_eq_true_eq]
                  rw [updateEnv_ne _ _ (by decide : (20 : Nat) ≠ 21), updateEnv_same]
                  refine ⟨by omega, ?_⟩
                  simp only [satSigmaB0_xorForm, satSigmaB0, NumTerm.eval, NumTerm.evalLen,
                    updateEnv_same, updateEnv_ne _ _ (by decide : (20 : Nat) ≠ 21)]
                  have hxor := h.2
                  cases h1 : OracleCircuit.lookup (σ 10) (ρ 11 - 1) <;>
                    cases h2 : OracleCircuit.lookup (σ 0) (ρ 11) <;>
                    simp only [h1, h2] at hxor ⊢ <;> exact hxor
            · simp [hjy]
          have hup20 : OracleCircuit.lookup (σ 12) (updateEnv ρ 20 j 20) =
              OracleCircuit.lookup (σ 12) j := by rw [updateEnv_same]
          rw [hup20] at hb; rw [hb, hstep_ev]
          by_cases hjy : j = y
          · subst hjy
            by_cases hy0 : y = 0
            · simp [hy0]
            · simp [hy0, Nat.pos_of_ne_zero hy0]
          · simp [hjy]
        dsimp only [prefixParityCond, satSigmaB0] at hprev ⊢
        simp only [Bool.and_eq_true, Bool.and_eq_false_iff, satSigmaB0_imp, satSigmaB0_iff,
          satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same,
          updateEnv_ne _ _ (by decide : (10 : Nat) ≠ 2),
          updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1),
          List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.or_eq_true,
          decide_eq_false_iff_not, beq_iff_eq, satSigmaB0_xorForm] at hprev ⊢
        refine ⟨?_, ?_⟩
        · by_cases h0len : 0 < (σ 0).length
          · right
            rw [hbit12 0 h0len]
            by_cases hy0 : 0 = y
            · simp [hy0]
            · simp only [hy0, ↓reduceIte]
              rcases hprev.1 with (hbad | hbad) | hok
              · exfalso; omega
              · exfalso; omega
              · exact hok
          · left; right; exact h0len
        · intro i hi
          by_cases hilt1 : i + 1 < y + 1
          · by_cases hilt2 : i + 1 < (σ 0).length
            · right
              have hil0 : i < (σ 0).length := by omega
              have hiy_ne : i ≠ y := by omega
              have hsi : OracleCircuit.lookup (σ 12) i = OracleCircuit.lookup (σ 10) i := by
                rw [hbit12 i hil0]; simp only [hiy_ne, ↓reduceIte]
              rw [hsi]
              by_cases hiy1 : i + 1 = y
              · rw [hbit12 (i + 1) hilt2]
                have hne0y : y ≠ 0 := hiy1 ▸ Nat.succ_ne_zero i
                have hgt0y : 0 < y := hiy1 ▸ Nat.succ_pos i
                simp only [hiy1, ↓reduceIte, hne0y, hgt0y, decide_true, Bool.true_and]
                rw [← hiy1, Nat.add_sub_cancel]; simp [hil0]
              · rw [hbit12 (i + 1) hilt2]; simp only [hiy1, ↓reduceIte]
                rcases hprev.2 i hi with (hbad | hbad) | hok
                · exfalso; omega
                · exfalso; omega
                · exact hok
            · left; right; exact hilt2
          · left; left; exact hilt1
    exact .cut _ (.weaken (fun _ m => False.elim (List.not_mem_nil m))
      (fun _ md => (List.mem_singleton.mp md) ▸ List.mem_cons_self) hcomp) hcut1
  have hind := V1SOProof.indSigma11b 10 11 (.len 0) inv hinv_s1 hcap_len hfresh_ind hbase hstep
  have hfin : V1SOProof [substNumSO 10 (.len 0) inv] [.exStr 1 (.len 0) (.s0 isParityPrefixForm)] := by
    refine .exStrL 10 ⟨rfl, rfl, fun _ => rfl, fun _ m => False.elim (List.not_mem_nil m),
      fun _ m => by rw [List.mem_singleton.mp m]; rfl⟩ ?_
    refine .exStrR 10 rfl (.ax List.mem_cons_self List.mem_cons_self) ?_
    dsimp only [substNumSO]
    rw [renameFreeStrSO_s0_eq, renameFreeStrSO_s0_eq]
    refine .baseValid
      [.s0 (.eq (.len 10) (.len 0)),
       .s0 (renameStrS0 1 10 ((prefixParityCond 10).substNum 10 (.len 0)))]
      [.s0 (renameStrS0 1 10 isParityPrefixForm)] fun ρ σ hall => by
      refine ⟨.s0 (renameStrS0 1 10 isParityPrefixForm), List.mem_cons_self, ?_⟩
      have hprev := hall (.s0 (renameStrS0 1 10 ((prefixParityCond 10).substNum 10 (.len 0))))
        (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [V1BaseEntry.toSO, SOSat] at hprev ⊢
      rw [satSigmaB0_renameStrS0_eq] at hprev ⊢
      rw [satSigmaB0_substNum] at hprev
      dsimp only [prefixParityCond, isParityPrefixForm, satSigmaB0] at hprev ⊢
      simp only [Bool.and_eq_true, Bool.and_eq_false_iff, satSigmaB0_imp, satSigmaB0_iff,
        satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same,
        updateEnv_ne _ _ (by decide : (10 : Nat) ≠ 2),
        updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1),
        List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.or_eq_true,
        decide_eq_false_iff_not, beq_iff_eq, satSigmaB0_xorForm] at hprev ⊢
      refine ⟨?_, ?_⟩
      · rcases hprev.1 with (hbad | hbad) | hok
        · exact Or.inl hbad
        · exact Or.inl hbad
        · exact Or.inr hok
      · intro i hi
        rcases hprev.2 i hi with (hbad | hbad) | hok
        · exact Or.inl hbad
        · exact Or.inl hbad
        · exact Or.inr hok
  exact .cut _ (.weaken (fun _ m => m)
    (fun _ md => (List.mem_singleton.mp md) ▸ List.mem_cons_self) hind) hfin

/-- **Provability of `BIT`-Encoded Parity in `S¹₂` (`FullS12ProofAx S12RsuvAx [] [parityPrefixS11.toBuss 1]`):**
Compiled directly from `v1SO_proves_parity_comprehension` (`Σ^B_1-IND` + `Σ^B_0-COMP`) across the
forward Level-1 RSUV compiler `v1_to_s12_rsuv`. -/
theorem s12Rsuv_proves_bit_parity :
    FullS12ProofAx S12RsuvAx [] [parityPrefixS11.toBuss 1] := by
  let ren : Fin (0 + 1) → Fin 1 := fun i => ⟨i.val, by omega⟩
  have h1 := fullS12ProofAx_rename s12RsuvAxSpec ren
    (v1_to_s12_rsuv v1SO_proves_parity_comprehension (stdRSUVBind 0 1))
  dsimp only [List.map] at h1
  have heq : .exStr 1 (.len 0) (.s0 isParityPrefixForm) =
      sigmaB1ToSO (rsuvS11Sigma1ToV0 parityPrefixS11) := by
    dsimp only [parityPrefixS11]
    rw [rsuvS11Sigma1ToV0_rsuvSigmaB1ToS11]
    rfl
  rw [heq] at h1
  exact fullS12_cut1 _ h1 (fullS12_s11Sigma1_to_buss_bridge parityPrefixS11)

/-- **Theorem 3A (`s11_strictly_below_s12` — Unconditional Non-Relativized Strict Separation
`S¹₁ ⊊ S¹₂` via RSUV + Parity Comprehension):**
1. **Inclusion (`S¹₁ ⊆ S¹₂`):** every `S11SharpProof` and every closed `S11Proof [] Γ Δ` embeds
   constructively into single-sorted `S¹₂` (`FullS12ProofAx S12RsuvAx`).
2. **Independence in `S¹₁`:** `S¹₁` cannot prove `phpBitS11` (`S11SharpProof`) or
   `parityPrefixS11` (`S11Proof`).
3. **Provability in `S¹₂`:** `S¹₂` proves `parityPrefixS11.toBuss 1` via `V¹` `Σ^B_1-IND` compiled
   to `Σ₁ᵇ-PIND` across `v1_to_s12_rsuv`. -/
theorem s11_strictly_below_s12 :
    (∀ {ctx : Nat} {Γ : List S11Form} {Δ : List S11Sigma1Form},
      S11Proof [] Γ Δ →
        FullS12ProofAx S12RsuvAx (Γ.map (·.toBussTop ctx)) (Δ.map (·.toBuss ctx))) ∧
    IsEmpty (S11SharpProof [] [phpBitS11]) ∧
    IsEmpty (S11Proof [] [] [parityPrefixS11]) ∧
    FullS12ProofAx S12RsuvAx [] [parityPrefixS11.toBuss 1] :=
  ⟨fun π => s11_embeds_into_s12Rsuv π,
   s11_unprovable_bit_php,
   s11_unprovable_bit_parity,
   s12Rsuv_proves_bit_parity⟩

/-! ## Section 3: Transfer 3B — Buss `Σ₁ᵇ` Witnessing and Clocked `BinaryMachine` `FP` for `V¹` -/

private theorem rsuvExtractMemFunc {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx}
    (h : φ ∈ Γ) :
    ∃ f : PV1Func false 1, ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ = true → witnessBool ρ (evalPV1Pure f (fun _ => w)) φ = true := by
  induction Γ with
  | nil => cases h
  | cons ψ Γ ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · refine ⟨fstFn (.proj 0), fun ρ w hw => ?_⟩
        simp only [witnessAll, Bool.and_eq_true] at hw
        simpa only [evalPV1Pure_fstFn, evalPV1Pure_proj] using hw.1
      · obtain ⟨f, hf⟩ := ih hmem
        refine ⟨.comp f (fun _ => sndFn (.proj 0)), fun ρ w hw => ?_⟩
        simp only [witnessAll, Bool.and_eq_true] at hw
        simpa only [evalPV1Pure_comp, evalPV1Pure_sndFn, evalPV1Pure_proj] using
          hf ρ (sndNat w) hw.2

private theorem rsuvProjAllFunc {ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)}
    (h : ∀ γ ∈ Γ₁, γ ∈ Γ₂) :
    ∃ f : PV1Func false 1, ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ₂ = true → witnessAll ρ (evalPV1Pure f (fun _ => w)) Γ₁ = true := by
  induction Γ₁ with
  | nil => exact ⟨.zero 1, fun _ _ _ => rfl⟩
  | cons γ Γ₁ ih =>
      obtain ⟨fHead, hfHead⟩ := rsuvExtractMemFunc (h γ List.mem_cons_self)
      obtain ⟨fTail, hfTail⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨pairFn fHead fTail, fun ρ w hw => ?_⟩
      simp only [evalPV1Pure_pairFn, witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
      exact ⟨hfHead ρ w hw, hfTail ρ w hw⟩

private theorem rsuvInjectMemFunc {ctx : Nat} {Δ : List (BussForm ctx)} {φ : BussForm ctx}
    (h : φ ∈ Δ) :
    ∃ f : PV1Func false 1, ∀ (ρ : Fin ctx → Nat) (v : Nat),
      witnessBool ρ v φ = true → witnessAny ρ (evalPV1Pure f (fun _ => v)) Δ = true := by
  induction Δ with
  | nil => cases h
  | cons ψ Δ ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · refine ⟨pairFn (.proj 0) (.zero 1), fun ρ v hv => ?_⟩
        simp only [evalPV1Pure_pairFn, evalPV1Pure_proj, evalPV1Pure_zero, witnessAny,
          fstNat_pairNat, Bool.or_eq_true]
        exact Or.inl hv
      · obtain ⟨f, hf⟩ := ih hmem
        refine ⟨pairFn (.zero 1) f, fun ρ v hv => ?_⟩
        simp only [evalPV1Pure_pairFn, evalPV1Pure_zero, witnessAny, sndNat_pairNat,
          Bool.or_eq_true]
        exact Or.inr (hf ρ v hv)

private theorem rsuvInjAnyFunc {ctx : Nat} {Δ₁ Δ₂ : List (BussForm ctx)}
    (h : ∀ δ ∈ Δ₁, δ ∈ Δ₂) (hS1 : AllSigma1b Δ₁) :
    ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAny ρ w Δ₁ = true → witnessAny ρ (evalPV1Pure f (consEnv w ρ)) Δ₂ = true := by
  induction Δ₁ with
  | nil => exact ⟨.zero (ctx + 1), fun _ _ hw => by cases hw⟩
  | cons δ Δ₁ ih =>
      have hδ : IsSigma1b δ = true := hS1 δ List.mem_cons_self
      have hΔ₁ : AllSigma1b Δ₁ := fun x hx => hS1 x (List.mem_cons_of_mem _ hx)
      obtain ⟨fInj, hfInj⟩ := rsuvInjectMemFunc (h δ List.mem_cons_self)
      obtain ⟨fRest, hfRest⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hΔ₁
      let chk : PV1Func false (ctx + 1) :=
        .comp (witnessCheckFunc δ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ))
      let tBr : PV1Func false (ctx + 1) := .comp fInj (fun _ => fstFn (.proj 0))
      let eBr : PV1Func false (ctx + 1) :=
        .comp fRest (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteFn chk tBr eBr, fun ρ w hw => ?_⟩
      simp only [witnessAny, Bool.or_eq_true] at hw
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) =
          if witnessBool ρ (fstNat w) δ then 1 else 0 := by
        dsimp only [chk]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_fstFn]
        exact evalPV1Pure_witnessCheckFunc δ hδ ρ (fstNat w)
      rw [hchk]
      cases hb : witnessBool ρ (fstNat w) δ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          dsimp only [tBr]
          rw [evalPV1Pure_comp]
          have harg : (fun _ : Fin 1 => evalPV1Pure (fstFn (.proj 0)) (consEnv w ρ)) =
              (fun _ => fstNat w) := by
            funext _; simp [evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv]
          rw [harg]
          exact hfInj ρ (fstNat w) hb
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [eBr]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
          rcases hw with h1 | h2
          · rw [hb] at h1; cases h1
          · exact hfRest ρ (sndNat w) h2

private theorem rsuvConsEnv_substOne {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    (fun i : Fin (ctx + 1) => evalTermPure ρ (substOne t i)) =
      consEnv (evalTermPure ρ t) ρ := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private theorem rsuvConsEnv_substZeroInPlace {ctx : Nat} (ρ : Fin ctx → Nat) (a : Nat)
    (u : PV1Term false (ctx + 1)) :
    (fun i : Fin (ctx + 1) => evalTermPure (consEnv a ρ) (substZeroInPlace u i)) =
      consEnv (evalTermPure (consEnv a ρ) u) ρ := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private theorem rsuvEvalTermPure_halfVar0 {ctx : Nat} (ρ : Fin ctx → Nat) (a : Nat) :
    evalTermPure (consEnv a ρ) (halfTerm (.var 0)) = a / 2 := rfl

private theorem rsuvEvalTermPure_zeroTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ zeroTerm = 0 := rfl

private def rsuvDeltaFallback2Fn {ctx : Nat} (Δ : List (BussForm ctx))
    (f1 f2 out : PV1Func false (ctx + 1)) : PV1Func false (ctx + 1) :=
  iteFn (.comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn f1) (fun i => .proj i.succ)))
    (pairFn (.zero _) (sndFn f1))
    (iteFn (.comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn f2) (fun i => .proj i.succ)))
      (pairFn (.zero _) (sndFn f2)) out)

private theorem rsuvEvalPV1Pure_deltaFallback2Fn {ctx : Nat} {Δ : List (BussForm ctx)}
    {A B C : BussForm ctx} (hΔ : AllSigma1b Δ) {f1 f2 out : PV1Func false (ctx + 1)}
    (ρ : Fin ctx → Nat) (w : Nat)
    (h1 : witnessAny ρ (evalPV1Pure f1 (consEnv w ρ)) (A :: Δ) = true)
    (h2 : witnessAny ρ (evalPV1Pure f2 (consEnv w ρ)) (B :: Δ) = true)
    (hout : witnessBool ρ (fstNat (evalPV1Pure f1 (consEnv w ρ))) A = true →
      witnessBool ρ (fstNat (evalPV1Pure f2 (consEnv w ρ))) B = true →
      witnessAny ρ (evalPV1Pure out (consEnv w ρ)) (C :: Δ) = true) :
    witnessAny ρ (evalPV1Pure (rsuvDeltaFallback2Fn Δ f1 f2 out) (consEnv w ρ)) (C :: Δ) = true := by
  simp only [witnessAny, Bool.or_eq_true] at h1 h2
  dsimp only [rsuvDeltaFallback2Fn]
  rw [evalPV1Pure_iteFn, evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn,
    evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ _]
  cases h1Δ : witnessAny ρ (sndNat (evalPV1Pure f1 (consEnv w ρ))) Δ with
  | true =>
      simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, evalPV1Pure_sndFn,
        witnessAny, sndNat_pairNat, Bool.or_eq_true]
      exact Or.inr h1Δ
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_iteFn, evalPV1Pure_comp_cons_succ,
        evalPV1Pure_sndFn, evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ _]
      cases h2Δ : witnessAny ρ (sndNat (evalPV1Pure f2 (consEnv w ρ))) Δ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, evalPV1Pure_sndFn,
            witnessAny, sndNat_pairNat, Bool.or_eq_true]
          exact Or.inr h2Δ
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases h1 with hA | hbad1
          · rcases h2 with hB | hbad2
            · exact hout hA hB
            · rw [h2Δ] at hbad2; cases hbad2
          · rw [h1Δ] at hbad1; cases hbad1

private def rsuvExLFn {ctx : Nat} (f : PV1Func false (ctx + 2)) : PV1Func false (ctx + 1) :=
  .comp f (Fin.cases (pairFn (.zero _) (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0))))
    (Fin.cases (fstFn (fstFn (.proj 0))) (fun i => .proj i.succ)))

private theorem rsuvEvalPV1Pure_exLFn {ctx : Nat} (f : PV1Func false (ctx + 2))
    (ρ : Fin ctx → Nat) (w : Nat) :
    evalPV1Pure (rsuvExLFn f) (consEnv w ρ) =
      evalPV1Pure f (consEnv (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w)))
        (consEnv (fstNat (fstNat w)) ρ)) := by
  dsimp only [rsuvExLFn]
  rw [evalPV1Pure_comp_cons']
  congr 1; congr 1
  · simp only [evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_sndFn, evalPV1Pure_fstFn,
      evalPV1Pure_proj, consEnv_zero]
  · funext i; cases i using Fin.cases with
    | zero => simp only [Fin.cases_zero, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero]
    | succ j => rfl

private theorem s12Ax_allSharpR_witness {ctx' : Nat} {Γ Δ : List (BussForm ctx')}
    {t : PV1Term false ctx'} {φ : BussForm (ctx' + 1)} (hΔ : AllSigma1b Δ)
    (ih : ∃ f : PV1Func false (ctx' + 2), ∀ (ρ : Fin (ctx' + 1) → Nat) (w : Nat),
      witnessAll ρ w (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) ::
        Γ.map (BussForm.rename Fin.succ)) = true →
      witnessAny ρ (evalPV1Pure f (consEnv w ρ)) (φ :: Δ.map (BussForm.rename Fin.succ)) = true) :
    ∃ f : PV1Func false (ctx' + 1), ∀ (ρ : Fin ctx' → Nat) (w : Nat),
      witnessAll ρ w Γ = true →
      witnessAny ρ (evalPV1Pure f (consEnv w ρ)) (.allSharp t φ :: Δ) = true := by
  obtain ⟨f, hf⟩ := ih
  let fAtY : PV1Func false (ctx' + 2) :=
    .comp f (Fin.cases (pairFn (.zero _) (.proj 1))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let entryFn : PV1Func false (ctx' + 2) := fstFn fAtY
  let deltaAtY : PV1Func false (ctx' + 2) := sndFn fAtY
  let chkDeltaY : PV1Func false (ctx' + 2) :=
    .comp (witnessAnyCheckFunc Δ) (Fin.cases deltaAtY (fun i => .proj i.succ.succ))
  let scanStep : PV1Func false (ctx' + 3) :=
    let yCur : PV1Func false (ctx' + 3) := .comp bitLenFunc (fun _ => .proj 0)
    iteFn (.comp chkDeltaY (Fin.cases yCur (Fin.cases (.proj 2) (fun i => .proj i.succ.succ.succ))))
      yCur (.proj 1)
  let lenTerm : PV1Func false (ctx' + 1) := .comp t.toFunc (fun i => .proj i.succ)
  let yFound : PV1Func false (ctx' + 1) :=
    .comp (.lrn (.zero (ctx' + 1)) scanStep scanStep (.proj 0))
      (Fin.cases lenTerm (fun i => .proj i))
  let chkFound : PV1Func false (ctx' + 1) :=
    .comp chkDeltaY (Fin.cases yFound (fun i => .proj i))
  let deltaFound : PV1Func false (ctx' + 1) :=
    .comp deltaAtY (Fin.cases yFound (fun i => .proj i))
  let wPoly := (lenPoly entryFn).comp ((lenPoly lenTerm).max PolyBound.id)
  let seqFn : PV1Func false (ctx' + 1) :=
    buildSeqPV1Func lenTerm (polyBoundFunc (b := false) (ctx' + 1) wPoly) entryFn
  refine ⟨iteFn chkFound (pairFn (.zero _) deltaFound) (pairFn seqFn (.zero _)),
    fun ρ w hw => ?_⟩
  have hfAtY_eq : ∀ y : Nat, evalPV1Pure fAtY (consEnv y (consEnv w ρ)) =
      evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)) := fun y => by
    dsimp only [fAtY]
    rw [evalPV1Pure_comp_cons']
    congr 1; congr 1
    · simp only [evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj]; rfl
    · funext i; cases i using Fin.cases <;> rfl
  have hchkY_eq : ∀ y : Nat, evalPV1Pure chkDeltaY (consEnv y (consEnv w ρ)) =
      if witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)))) Δ
      then 1 else 0 := fun y => by
    dsimp only [chkDeltaY, deltaAtY]
    rw [evalPV1Pure_comp_cons']
    have harg : consEnv (evalPV1Pure (sndFn fAtY) (consEnv y (consEnv w ρ)))
        (fun i => evalPV1Pure (.proj i.succ.succ) (consEnv y (consEnv w ρ))) =
        consEnv (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)))) ρ := by
      congr 1; rw [evalPV1Pure_sndFn, hfAtY_eq]
    rw [harg]
    exact evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ _
  have hfSpec : ∀ y : Nat, y ≤ bitLen (evalTermPure ρ t) →
      witnessBool (consEnv y ρ)
          (fstNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)))) φ = true ∨
        witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)))) Δ = true := by
    intro y hy
    have hres := hf (consEnv y ρ) (pairNat 0 w) (by
      simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true,
        witnessAll_map_rename]
      refine ⟨?_, hw⟩
      simp only [witnessBool, evalTermPure_bitLenTerm, decide_eq_true_eq]
      change y ≤ bitLen (evalTerm defaultOracleFamily (consEnv y ρ) (t.rename Fin.succ))
      rw [evalTerm_rename]
      exact hy)
    simp only [witnessAny, witnessAny_map_rename, Bool.or_eq_true] at hres
    exact hres
  have hscan : ∀ cur : Nat,
      let y := evalPV1Pure (.lrn (.zero (ctx' + 1)) scanStep scanStep (.proj 0))
        (consEnv cur (consEnv w ρ))
      y ≤ bitLen cur ∧
      ((∃ z, z ≤ bitLen cur ∧
          witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv z ρ)))) Δ = true) →
        witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)))) Δ = true) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind c ihc =>
        cases c with
        | zero =>
            dsimp only
            rw [evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN, bitLen_zero]
            refine ⟨Nat.le_refl 0, ?_⟩
            rintro ⟨z, hz, hok⟩
            cases Nat.le_zero.mp hz
            exact hok
        | succ m =>
            dsimp only
            have hprev := ihc ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            rw [evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN]
            simp only [ite_self]
            set prev := evalLRN (evalPV1Pure (.zero (ctx' + 1)) (consEnv w ρ))
              (fun cur prev => evalPV1Pure scanStep (consEnv cur (consEnv prev (consEnv w ρ))))
              (fun cur prev => evalPV1Pure scanStep (consEnv cur (consEnv prev (consEnv w ρ))))
              (fun cur => evalPV1Pure (.proj 0) (consEnv cur (consEnv w ρ))) ((m + 1) / 2)
            have hprevEq : prev = evalPV1Pure (.lrn (.zero (ctx' + 1)) scanStep scanStep (.proj 0))
                (consEnv ((m + 1) / 2) (consEnv w ρ)) := rfl
            have hstepEq : evalPV1Pure scanStep (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                if witnessAny ρ
                    (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv (bitLen (m + 1)) ρ)))) Δ
                then bitLen (m + 1) else prev := by
              dsimp only [scanStep]
              rw [evalPV1Pure_iteFn, evalPV1Pure_comp_cons']
              have harg : consEnv (evalPV1Pure (.comp bitLenFunc (fun _ => .proj 0))
                  (consEnv (m + 1) (consEnv prev (consEnv w ρ))))
                  (fun i => evalPV1Pure (Fin.cases (.proj 2) (fun j => .proj j.succ.succ.succ) i)
                    (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) =
                  consEnv (bitLen (m + 1)) (consEnv w ρ) := by
                rw [evalPV1Pure_comp, evalPV1Pure_bitLenFunc]
                congr 1; funext i; cases i using Fin.cases <;> rfl
              rw [harg, hchkY_eq]
              cases witnessAny ρ
                  (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv (bitLen (m + 1)) ρ)))) Δ with
              | true =>
                  simp only [↓reduceIte, Nat.one_ne_zero]
                  exact evalPV1Pure_bitLenFunc (fun _ => m + 1)
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]; rfl
            let yNext := evalPV1Pure scanStep (consEnv (m + 1) (consEnv prev (consEnv w ρ)))
            change min yNext (m + 1) ≤ bitLen (m + 1) ∧
              ((∃ z, z ≤ bitLen (m + 1) ∧ witnessAny ρ
                  (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv z ρ)))) Δ = true) →
                witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w)
                  (consEnv (min yNext (m + 1)) ρ)))) Δ = true)
            dsimp only [yNext]
            rw [hstepEq]
            cases hcur : witnessAny ρ
                (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv (bitLen (m + 1)) ρ)))) Δ with
            | true =>
                simp only [↓reduceIte]
                rw [Nat.min_eq_left (bitLen_le_self (m + 1))]
                exact ⟨Nat.le_refl _, fun _ => hcur⟩
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hprev_le : prev ≤ bitLen (m + 1) :=
                  Nat.le_trans hprev.1 (bitLen_mono (Nat.div_le_self _ 2))
                rw [Nat.min_eq_left (Nat.le_trans hprev_le (bitLen_le_self (m + 1)))]
                refine ⟨hprev_le, ?_⟩
                rintro ⟨z, hz, hok⟩
                rcases Decidable.em (z = bitLen (m + 1)) with hzeq | hzeq
                · subst hzeq; rw [hcur] at hok; cases hok
                · exact hprev.2 ⟨z,
                    Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq (Nat.lt_of_le_of_ne hz hzeq) hbit), hok⟩
  have hlenEq : evalPV1Pure lenTerm (consEnv w ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc ρ t
  have hyFoundEq : evalPV1Pure yFound (consEnv w ρ) =
      evalPV1Pure (.lrn (.zero (ctx' + 1)) scanStep scanStep (.proj 0))
        (consEnv (evalTermPure ρ t) (consEnv w ρ)) := by
    dsimp only [yFound]
    rw [evalPV1Pure_comp_cons_proj, hlenEq]
  have hscanT := hscan (evalTermPure ρ t)
  rw [evalPV1Pure_iteFn]
  have hchkF : evalPV1Pure chkFound (consEnv w ρ) =
      if witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w)
        (consEnv (evalPV1Pure yFound (consEnv w ρ)) ρ)))) Δ then 1 else 0 := by
    dsimp only [chkFound]
    rw [evalPV1Pure_comp_cons_proj, hchkY_eq]
  rw [hchkF]
  cases hhit : witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w)
      (consEnv (evalPV1Pure yFound (consEnv w ρ)) ρ)))) Δ with
  | true =>
      simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, witnessAny,
        sndNat_pairNat, Bool.or_eq_true]
      right
      dsimp only [deltaFound, deltaAtY]
      rw [evalPV1Pure_comp_cons_proj, evalPV1Pure_sndFn, hfAtY_eq]
      exact hhit
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_pairFn, witnessAny,
        fstNat_pairNat, witnessBool, Bool.or_eq_true, List.all_eq_true, List.mem_range]
      left
      intro y hy
      have hyLe : y ≤ bitLen (evalTermPure ρ t) := Nat.le_of_lt_succ hy
      have hfit : bitLen (evalPV1Pure entryFn (consEnv y (consEnv w ρ))) ≤
          bitLen (evalPV1Pure (polyBoundFunc (b := false) (ctx' + 1) wPoly) (consEnv w ρ)) := by
        apply bitLen_mono
        apply le_evalPV1_polyBoundFunc_of_bitLen
        refine Nat.le_trans (pv1_poly_bitLen entryFn (consEnv y (consEnv w ρ))) ?_
        have hmb : maxBitLen (consEnv y (consEnv w ρ)) ≤
            ((lenPoly lenTerm).max PolyBound.id).eval (maxBitLen (consEnv w ρ)) := by
          rw [maxBitLen_consEnv]
          apply Nat.max_le.mpr
          constructor
          · have h1 : bitLen y ≤ bitLen (evalPV1Pure lenTerm (consEnv w ρ)) := by
              rw [hlenEq]; exact Nat.le_trans (bitLen_le_self y) hyLe
            exact Nat.le_trans (Nat.le_trans h1 (pv1_poly_bitLen lenTerm (consEnv w ρ)))
              (PolyBound.le_eval_max_left _ _ _)
          · exact Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
              (PolyBound.le_eval_max_right _ _ _)
        exact Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _)
      dsimp only [seqFn]
      rw [seqGetNat_buildSeqPV1Func _ _ _ (consEnv w ρ) y (by rw [hlenEq]; exact hyLe) hfit]
      dsimp only [entryFn]
      rw [evalPV1Pure_fstFn, hfAtY_eq]
      rcases hfSpec y hyLe with hφ | hΔbad
      · exact hφ
      · have hfound := hscanT.2 ⟨y, hyLe, hΔbad⟩
        rw [← hyFoundEq, hhit] at hfound
        cases hfound

private theorem s12Ax_pind_witness {ctx' : Nat} {Γ Δ : List (BussForm ctx')}
    {φ : BussForm (ctx' + 1)} {t : PV1Term false ctx'} (hΔ : AllSigma1b Δ)
    (ihBase : ∃ f : PV1Func false (ctx' + 1), ∀ (ρ : Fin ctx' → Nat) (w : Nat),
      witnessAll ρ w Γ = true →
      witnessAny ρ (evalPV1Pure f (consEnv w ρ)) (φ.subst (substOne zeroTerm) :: Δ) = true)
    (ihStep : ∃ f : PV1Func false (ctx' + 2), ∀ (ρ : Fin (ctx' + 1) → Nat) (w : Nat),
      witnessAll ρ w (φ.subst (substZeroInPlace (halfTerm (.var 0))) ::
        Γ.map (BussForm.rename Fin.succ)) = true →
      witnessAny ρ (evalPV1Pure f (consEnv w ρ)) (φ :: Δ.map (BussForm.rename Fin.succ)) = true) :
    ∃ f : PV1Func false (ctx' + 1), ∀ (ρ : Fin ctx' → Nat) (w : Nat),
      witnessAll ρ w Γ = true →
      witnessAny ρ (evalPV1Pure f (consEnv w ρ)) (φ.subst (substOne t) :: Δ) = true := by
  obtain ⟨fBase, hfBase⟩ := ihBase
  obtain ⟨fStep, hfStep⟩ := ihStep
  let pState : PolyBound :=
    let m := (witBoundPoly φ).max (witAnyBoundPoly Δ)
    (m.add m).add (PolyBound.const 1)
  let baseTrim : PV1Func false (ctx' + 1) :=
    pairFn
      (.comp (trimWitnessFunc φ)
        (Fin.cases (fstFn fBase) (Fin.cases (.zero (ctx' + 1)) (fun i => .proj i.succ))))
      (.comp (trimAnyFunc Δ) (Fin.cases (sndFn fBase) (fun i => .proj i.succ)))
  let chkPrevΔ : PV1Func false (ctx' + 3) :=
    .comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ.succ))
  let rStep : PV1Func false (ctx' + 3) :=
    .comp fStep (Fin.cases (pairFn (fstFn (.proj 1)) (.proj 2))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let stepTrim : PV1Func false (ctx' + 3) :=
    pairFn
      (.comp (trimWitnessFunc φ)
        (Fin.cases (fstFn rStep) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ))))
      (.comp (trimAnyFunc Δ) (Fin.cases (sndFn rStep) (fun i => .proj i.succ.succ.succ)))
  let stepFn : PV1Func false (ctx' + 3) :=
    iteFn chkPrevΔ (.proj 1) stepTrim
  let loopFn : PV1Func false (ctx' + 2) :=
    .lrn baseTrim stepFn stepFn (polyBoundFunc (b := false) (ctx' + 2) pState)
  let lenTerm : PV1Func false (ctx' + 1) := .comp t.toFunc (fun i => .proj i.succ)
  refine ⟨.comp loopFn (Fin.cases lenTerm (fun i => .proj i)), fun ρ w hw => ?_⟩
  have hinv : ∀ cur : Nat,
      let st := evalPV1Pure loopFn (consEnv cur (consEnv w ρ))
      bitLen st ≤ pState.eval (maxBitLen (consEnv cur ρ)) ∧
      (witnessBool (consEnv cur ρ) (fstNat st) φ = true ∨
        witnessAny ρ (sndNat st) Δ = true) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind c ihc =>
        cases c with
        | zero =>
            dsimp only
            rw [evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN]
            have hbaseEq : evalPV1Pure baseTrim (consEnv w ρ) =
                pairNat
                  (evalPV1Pure (trimWitnessFunc φ)
                    (consEnv (fstNat (evalPV1Pure fBase (consEnv w ρ))) (consEnv 0 ρ)))
                  (evalPV1Pure (trimAnyFunc Δ)
                    (consEnv (sndNat (evalPV1Pure fBase (consEnv w ρ))) ρ)) := by
              dsimp only [baseTrim]
              rw [evalPV1Pure_pairFn, evalPV1Pure_comp_cons', evalPV1Pure_comp_cons_succ,
                evalPV1Pure_sndFn]
              congr 1; congr 1; congr 1
              · exact evalPV1Pure_fstFn _ _
              · funext i; cases i using Fin.cases <;> rfl
            rw [hbaseEq]
            have h1 := trimWitnessFunc_spec φ (consEnv 0 ρ)
              (fstNat (evalPV1Pure fBase (consEnv w ρ)))
            have h2 := trimAnyFunc_spec Δ ρ (sndNat (evalPV1Pure fBase (consEnv w ρ)))
            have h2' : bitLen (evalPV1Pure (trimAnyFunc Δ)
                (consEnv (sndNat (evalPV1Pure fBase (consEnv w ρ))) ρ)) ≤
                (witAnyBoundPoly Δ).eval (maxBitLen (consEnv 0 ρ)) :=
              Nat.le_trans h2.1 (PolyBound.eval_mono _ (by
                rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _))
            refine ⟨pair_bitLen_poly_bound h1.1 h2', ?_⟩
            have hr0 := hfBase ρ w hw
            simp only [witnessAny, Bool.or_eq_true] at hr0
            simp only [fstNat_pairNat, sndNat_pairNat]
            rcases hr0 with hφ0 | hΔ0
            · rw [witnessBool_subst, rsuvConsEnv_substOne, rsuvEvalTermPure_zeroTerm] at hφ0
              exact Or.inl (h1.2 hφ0)
            · exact Or.inr (h2.2 hΔ0)
        | succ m =>
            dsimp only
            have hprev := ihc ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
            rw [evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN]
            simp only [ite_self]
            set prev := evalLRN (evalPV1Pure baseTrim (consEnv w ρ))
              (fun cur prev => evalPV1Pure stepFn (consEnv cur (consEnv prev (consEnv w ρ))))
              (fun cur prev => evalPV1Pure stepFn (consEnv cur (consEnv prev (consEnv w ρ))))
              (fun cur => evalPV1Pure (polyBoundFunc (b := false) (ctx' + 2) pState)
                (consEnv cur (consEnv w ρ))) ((m + 1) / 2)
            have hprevEq : evalPV1Pure loopFn (consEnv ((m + 1) / 2) (consEnv w ρ)) = prev := rfl
            rw [hprevEq] at hprev
            have hmb_grow : maxBitLen (consEnv ((m + 1) / 2) ρ) ≤
                maxBitLen (consEnv (m + 1) ρ) := by
              rw [maxBitLen_consEnv, maxBitLen_consEnv]
              have hle := bitLen_mono (Nat.div_le_self (m + 1) 2)
              exact Nat.max_le.mpr ⟨Nat.le_trans hle (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
            have hmb_rho : maxBitLen ρ ≤ maxBitLen (consEnv (m + 1) ρ) := by
              rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _
            have hmb_full : maxBitLen (consEnv (m + 1) ρ) ≤
                maxBitLen (consEnv (m + 1) (consEnv w ρ)) := by
              rw [maxBitLen_consEnv, maxBitLen_consEnv, maxBitLen_consEnv]
              exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
            have hchkEq : evalPV1Pure chkPrevΔ (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                if witnessAny ρ (sndNat prev) Δ then 1 else 0 := by
              dsimp only [chkPrevΔ]
              rw [evalPV1Pure_comp_cons']
              have harg : consEnv (evalPV1Pure (sndFn (.proj 1))
                  (consEnv (m + 1) (consEnv prev (consEnv w ρ))))
                  (fun i => evalPV1Pure (.proj i.succ.succ.succ)
                    (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) = consEnv (sndNat prev) ρ := by
                rw [evalPV1Pure_sndFn]; rfl
              rw [harg]
              exact evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ (sndNat prev)
            have hstepProp :
                let next := evalPV1Pure stepFn (consEnv (m + 1) (consEnv prev (consEnv w ρ)))
                bitLen next ≤ pState.eval (maxBitLen (consEnv (m + 1) ρ)) ∧
                (witnessBool (consEnv (m + 1) ρ) (fstNat next) φ = true ∨
                  witnessAny ρ (sndNat next) Δ = true) := by
              dsimp only [stepFn]
              rw [evalPV1Pure_iteFn, hchkEq]
              cases hΔp : witnessAny ρ (sndNat prev) Δ with
              | true =>
                  simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_proj]
                  have hp_eq : (consEnv (m + 1) (consEnv prev (consEnv w ρ))) 1 = prev := rfl
                  rw [hp_eq]
                  exact ⟨Nat.le_trans hprev.1 (PolyBound.eval_mono _ hmb_grow), Or.inr hΔp⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  let fStepAt :=
                    evalPV1Pure fStep (consEnv (pairNat (fstNat prev) w) (consEnv (m + 1) ρ))
                  have hrStepEq : evalPV1Pure rStep (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                      fStepAt := by
                    dsimp only [rStep, fStepAt]
                    rw [evalPV1Pure_comp_cons']
                    congr 1; congr 1
                    · simp only [evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_proj]; rfl
                    · funext i; cases i using Fin.cases <;> rfl
                  have htrimEq : evalPV1Pure stepTrim
                        (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                      pairNat
                        (evalPV1Pure (trimWitnessFunc φ)
                          (consEnv (fstNat fStepAt) (consEnv (m + 1) ρ)))
                        (evalPV1Pure (trimAnyFunc Δ) (consEnv (sndNat fStepAt) ρ)) := by
                    dsimp only [stepTrim]
                    rw [evalPV1Pure_pairFn, evalPV1Pure_comp_cons', evalPV1Pure_comp_cons']
                    congr 1
                    · congr 1; congr 1
                      · rw [evalPV1Pure_fstFn, hrStepEq]
                      · funext i; cases i using Fin.cases <;> rfl
                    · congr 1; congr 1
                      · rw [evalPV1Pure_sndFn, hrStepEq]
                  rw [htrimEq]
                  have h1 := trimWitnessFunc_spec φ (consEnv (m + 1) ρ) (fstNat fStepAt)
                  have h2 := trimAnyFunc_spec Δ ρ (sndNat fStepAt)
                  have h2' : bitLen (evalPV1Pure (trimAnyFunc Δ) (consEnv (sndNat fStepAt) ρ)) ≤
                      (witAnyBoundPoly Δ).eval (maxBitLen (consEnv (m + 1) ρ)) :=
                    Nat.le_trans h2.1 (PolyBound.eval_mono _ hmb_rho)
                  refine ⟨pair_bitLen_poly_bound h1.1 h2', ?_⟩
                  have hφPrev : witnessBool (consEnv ((m + 1) / 2) ρ) (fstNat prev) φ = true := by
                    rcases hprev.2 with hok | hbad
                    · exact hok
                    · rw [hΔp] at hbad; cases hbad
                  have hres := hfStep (consEnv (m + 1) ρ) (pairNat (fstNat prev) w) (by
                    simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true,
                      witnessAll_map_rename]
                    refine ⟨?_, hw⟩
                    rw [witnessBool_subst, rsuvConsEnv_substZeroInPlace, rsuvEvalTermPure_halfVar0]
                    exact hφPrev)
                  simp only [witnessAny, witnessAny_map_rename, Bool.or_eq_true] at hres
                  simp only [fstNat_pairNat, sndNat_pairNat]
                  rcases hres with hφNext | hΔNext
                  · exact Or.inl (h1.2 hφNext)
                  · exact Or.inr (h2.2 hΔNext)
            let sNext := evalPV1Pure stepFn (consEnv (m + 1) (consEnv prev (consEnv w ρ)))
            have hbd_le : sNext ≤
                evalPV1Pure (polyBoundFunc (b := false) (ctx' + 2) pState)
                  (consEnv (m + 1) (consEnv w ρ)) := by
              apply le_evalPV1_polyBoundFunc_of_bitLen
              exact Nat.le_trans hstepProp.1 (PolyBound.eval_mono _ hmb_full)
            change bitLen (min sNext _) ≤ _ ∧
              (witnessBool (consEnv (m + 1) ρ) (fstNat (min sNext _)) φ = true ∨
              witnessAny ρ (sndNat (min sNext _)) Δ = true)
            rw [Nat.min_eq_left hbd_le]
            exact hstepProp
  have hlenEq : evalPV1Pure lenTerm (consEnv w ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc ρ t
  rw [evalPV1Pure_comp_cons_proj, hlenEq]
  have hfin := (hinv (evalTermPure ρ t)).2
  simp only [witnessAny, Bool.or_eq_true]
  rcases hfin with hφt | hΔt
  · left; rw [witnessBool_subst, rsuvConsEnv_substOne]; exact hφt
  · exact Or.inr hΔt

private theorem allSigma1b_map_toBussForm {ctx : Nat} {Γ : List (FOForm ctx)}
    (h : AllFOSigma1b Γ) : AllSigma1b (Γ.map toBussForm) := fun _ m =>
  let ⟨φ, mφ, e⟩ := List.mem_map.mp m
  e ▸ isSigma1b_toBussForm (h φ mφ)

private theorem allBounded_of_allFOSigma1b {ctx : Nat} {Γ : List (FOForm ctx)}
    (h : AllFOSigma1b Γ) : AllBounded Γ := fun φ m =>
  isBounded_of_isFOSigma1b (h φ m)

/-- **Generalized Buss `Σ₁ᵇ` Witnessing for Free-Cut-Free `BoundedFOS12Proof Ax 0 h` (`PV₁` Form):**
Any height-bounded free-cut-free (`r = 0`) first-order `S¹₂` derivation over a sound substitution-closed
sharply bounded axiom family `Ax` (`BasicAxSpec Ax`) on `Σ₁ᵇ` sequents extracts an explicit Cobham
`PV₁` function `f : PV1Func false (ctx + 1)` witnessing `Δ.map toBussForm` from witnesses of
`Γ.map toBussForm`. -/
theorem boundedFOS12_sigma1b_witnessing_pv1 {Ax : ∀ ctx : Nat, BussForm ctx → Prop}
    (hAxSpec : BasicAxSpec Ax)
    (hAxSound : ∀ {ctx : Nat} {φ : BussForm ctx}, Ax ctx φ → ∀ ρ : Fin ctx → Nat, Sat ρ φ) :
    ∀ {r h ctx : Nat} {Γ Δ : List (FOForm ctx)},
      r = 0 → AllFOSigma1b Γ → AllFOSigma1b Δ → BoundedFOS12Proof Ax r h Γ Δ →
      ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
        witnessAll ρ w (Γ.map toBussForm) = true →
        witnessAny ρ (evalPV1Pure f (consEnv w ρ)) (Δ.map toBussForm) = true := by
  intro r h ctx Γ Δ hr hΓ hΔ π
  revert hr hΓ hΔ
  induction π with
  | @ax _ ctx' Γ' Δ' φ h1 h2 =>
      intro hr hΓ hΔ
      obtain ⟨fExt, hfExt⟩ := rsuvExtractMemFunc (List.mem_map_of_mem (f := toBussForm) h1)
      obtain ⟨fInj, hfInj⟩ := rsuvInjectMemFunc (List.mem_map_of_mem (f := toBussForm) h2)
      refine ⟨.comp fInj (fun _ => .comp fExt (fun _ => .proj 0)), fun ρ w hw => ?_⟩
      simp only [evalPV1Pure_comp, evalPV1Pure_proj, consEnv_zero]
      exact hfInj ρ _ (hfExt ρ w hw)
  | @basicAx _ ctx' Γ' Δ' φ hax hmem =>
      intro hr hΓ hΔ
      have hφ0 : IsSigma0b φ = true := hAxSpec.isSigma0b hax
      have hmem' : φ ∈ Δ'.map toBussForm := by
        simpa only [toBussForm_ofBussForm] using List.mem_map_of_mem (f := toBussForm) hmem
      obtain ⟨fInj, hfInj⟩ := rsuvInjectMemFunc hmem'
      refine ⟨.comp fInj (fun _ => .comp (sigma0bWitnessFunc φ) (fun i => .proj i.succ)),
        fun ρ w _ => ?_⟩
      simp only [evalPV1Pure_comp, evalPV1Pure_proj, consEnv_succ]
      exact hfInj ρ _ (witnessBool_sigma0bWitnessFunc φ hφ0 ρ
        ((evalSigma0b_iff_sat ρ hφ0).mpr (hAxSound hax ρ)))
  | @botL _ ctx' Γ' Δ' h =>
      intro hr hΓ hΔ
      have hmem' : .bot ∈ Γ'.map toBussForm := by
        simpa [toBussForm] using List.mem_map_of_mem (f := toBussForm) h
      obtain ⟨fExt, hfExt⟩ := rsuvExtractMemFunc hmem'
      refine ⟨.zero _, fun ρ w hw => ?_⟩
      have hb := hfExt ρ w hw
      cases hb
  | @topR _ ctx' Γ' Δ' h =>
      intro hr hΓ hΔ
      have hmem' : .top ∈ Δ'.map toBussForm := by
        simpa [toBussForm] using List.mem_map_of_mem (f := toBussForm) h
      obtain ⟨fInj, hfInj⟩ := rsuvInjectMemFunc hmem'
      refine ⟨.comp fInj (fun _ => .zero _), fun ρ w _ => ?_⟩
      exact hfInj ρ 0 rfl
  | @weaken _ ctx' Γ₁ Γ₂ Δ₁ Δ₂ h1 h2 _ ih =>
      intro hr hΓ hΔ
      have hΓ₁ : AllFOSigma1b Γ₁ := fun γ mγ => hΓ γ (h1 γ mγ)
      have hΔ₁ : AllFOSigma1b Δ₁ := fun δ mδ => hΔ δ (h2 δ mδ)
      obtain ⟨f, hf⟩ := ih hr hΓ₁ hΔ₁
      have hSubΓ : ∀ γ ∈ Γ₁.map toBussForm, γ ∈ Γ₂.map toBussForm := fun _ m =>
        let ⟨a, ma, e⟩ := List.mem_map.mp m; List.mem_map.mpr ⟨a, h1 a ma, e⟩
      have hSubΔ : ∀ δ ∈ Δ₁.map toBussForm, δ ∈ Δ₂.map toBussForm := fun _ m =>
        let ⟨a, ma, e⟩ := List.mem_map.mp m; List.mem_map.mpr ⟨a, h2 a ma, e⟩
      obtain ⟨fProj, hfProj⟩ := rsuvProjAllFunc hSubΓ
      obtain ⟨fInj, hfInj⟩ := rsuvInjAnyFunc hSubΔ (allSigma1b_map_toBussForm hΔ₁)
      let fSub : PV1Func false _ :=
        .comp f (Fin.cases (.comp fProj (fun _ => .proj 0)) (fun i => .proj i.succ))
      refine ⟨.comp fInj (Fin.cases fSub (fun i => .proj i.succ)), fun ρ w hw => ?_⟩
      rw [evalPV1Pure_comp_cons_succ]
      apply hfInj ρ
      dsimp only [fSub]
      rw [evalPV1Pure_comp_cons_succ]
      exact hf ρ _ (hfProj ρ w hw)
  | @eqRefl _ ctx' Γ' Δ' t h =>
      intro hr hΓ hΔ
      have hmem' : .eq t t ∈ Δ'.map toBussForm := by
        simpa [toBussForm] using List.mem_map_of_mem (f := toBussForm) h
      obtain ⟨fInj, hfInj⟩ := rsuvInjectMemFunc hmem'
      refine ⟨.comp fInj (fun _ => .zero _), fun ρ w _ => ?_⟩
      exact hfInj ρ 0 (decide_eq_true rfl)
  | @eqSubst _ ctx' Γ' Δ' t₁ t₂ φ hφ =>
      intro hr hΓ hΔ
      have hbφ : IsBounded φ = true := isBounded_of_isFOSigma1b hφ
      refine ⟨pairFn (fstFn (sndFn (.proj 0))) (.zero _), fun ρ w hw => ?_⟩
      simp only [List.map_cons, toBussForm, toBussForm_subst _ hbφ, witnessAll,
        Bool.and_eq_true] at hw ⊢
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := of_decide_eq_true hw.1
      have hsub := hw.2.1
      rw [witnessBool_subst, rsuvConsEnv_substOne, heq] at hsub
      simp only [evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj,
        consEnv_zero, witnessAny, fstNat_pairNat, Bool.or_eq_true]
      left
      rw [witnessBool_subst, rsuvConsEnv_substOne]
      exact hsub
  | @negL _ ctx' Γ' Δ' φ _ ih =>
      intro hr hΓ hΔ
      have hφ0 : IsFOSigma0b φ = true := hΓ (.neg φ) List.mem_cons_self
      have hφ1 : IsFOSigma1b φ = true := isFOSigma1b_of_isFOSigma0b hφ0
      have hΓ' : AllFOSigma1b Γ' := fun γ mγ => hΓ γ (List.mem_cons_of_mem _ mγ)
      have hΔ' : AllFOSigma1b (φ :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ hφ1) (fun m => hΔ δ m)
      have h0 : IsSigma0b (toBussForm φ) = true := isSigma0b_toBussForm hφ0
      obtain ⟨f, hf⟩ := ih hr hΓ' hΔ'
      refine ⟨sndFn (.comp f (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))),
        fun ρ w hw => ?_⟩
      simp only [List.map_cons, toBussForm, witnessAll, witnessBool, Bool.and_eq_true] at hw
      have hneg : evalSigma0b ρ (toBussForm φ) = false := by
        simpa only [Bool.not_eq_true'] using hw.1
      have hres := hf ρ (sndNat w) hw.2
      simp only [List.map_cons, witnessAny, Bool.or_eq_true] at hres
      rw [evalPV1Pure_sndFn, evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
      rcases hres with hφ | hΔres
      · have hsat := witnessBool_implies_sat ρ _ (isSigma1b_of_isSigma0b h0) hφ
        have ht := (evalSigma0b_iff_sat ρ h0).mpr hsat
        rw [hneg] at ht; cases ht
      · exact hΔres
  | @negR _ ctx' Γ' Δ' φ _ ih =>
      intro hr hΓ hΔ
      have hφ0 : IsFOSigma0b φ = true := hΔ (.neg φ) List.mem_cons_self
      have hφ1 : IsFOSigma1b φ = true := isFOSigma1b_of_isFOSigma0b hφ0
      have hΓ' : AllFOSigma1b (φ :: Γ') := fun γ mγ =>
        (List.mem_cons.mp mγ).elim (· ▸ hφ1) (fun m => hΓ γ m)
      have hΔ' : AllFOSigma1b Δ' := fun δ mδ => hΔ δ (List.mem_cons_of_mem _ mδ)
      have h0 : IsSigma0b (toBussForm φ) = true := isSigma0b_toBussForm hφ0
      obtain ⟨f, hf⟩ := ih hr hΓ' hΔ'
      let ψ := toBussForm φ
      let chk : PV1Func false (ctx' + 1) := .comp (sigma0bFunc ψ) (fun i => .proj i.succ)
      let wφ : PV1Func false (ctx' + 1) := .comp (sigma0bWitnessFunc ψ) (fun i => .proj i.succ)
      let fCall : PV1Func false (ctx' + 1) :=
        .comp f (Fin.cases (pairFn wφ (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteFn chk (pairFn (.zero _) fCall) (pairFn (.zero _) (.zero _)), fun ρ w hw => ?_⟩
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) = if evalSigma0b ρ ψ then 1 else 0 :=
        evalPV1Pure_sigma0bFunc ψ h0 ρ
      dsimp only [ψ] at hchk
      rw [hchk]
      simp only [List.map_cons, toBussForm, witnessAny, witnessBool]
      cases hb : evalSigma0b ρ (toBussForm φ) with
      | false =>
          simp only [Bool.not_false, Bool.true_or]
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, sndNat_pairNat,
            Bool.not_true, Bool.false_or]
          dsimp only [fCall]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn]
          apply hf ρ
          simp only [List.map_cons, witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          exact ⟨witnessBool_sigma0bWitnessFunc ψ h0 ρ hb, hw⟩
  | @conjL _ ctx' Γ' Δ' φ ψ _ ih =>
      intro hr hΓ hΔ
      have hconj : IsFOSigma1b (.conj φ ψ) = true := hΓ (.conj φ ψ) List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at hconj
      have hΓ' : AllFOSigma1b (φ :: ψ :: Γ') := fun γ mγ =>
        (List.mem_cons.mp mγ).elim (· ▸ hconj.1)
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ hconj.2)
            fun m2 => hΓ γ (List.mem_cons_of_mem _ m2)
      obtain ⟨f, hf⟩ := ih hr hΓ' hΔ
      let wNew : PV1Func false (ctx' + 1) :=
        pairFn (fstFn (fstFn (.proj 0))) (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0)))
      refine ⟨.comp f (Fin.cases wNew (fun i => .proj i.succ)), fun ρ w hw => ?_⟩
      simp only [List.map_cons, toBussForm, witnessAll, witnessBool, Bool.and_eq_true] at hw
      rw [evalPV1Pure_comp_cons_succ]
      apply hf ρ
      simp only [wNew, List.map_cons, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn,
        evalPV1Pure_proj, consEnv_zero, witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
      exact ⟨hw.1.1, hw.1.2, hw.2⟩
  | @conjR _ ctx' Γ' Δ' φ ψ _ _ ih1 ih2 =>
      intro hr hΓ hΔ
      have hconj : IsFOSigma1b (.conj φ ψ) = true := hΔ (.conj φ ψ) List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at hconj
      have hΔ' : AllFOSigma1b Δ' := fun δ mδ => hΔ δ (List.mem_cons_of_mem _ mδ)
      have hΔ1 : AllFOSigma1b (φ :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ hconj.1) (fun m => hΔ' δ m)
      have hΔ2 : AllFOSigma1b (ψ :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ hconj.2) (fun m => hΔ' δ m)
      obtain ⟨f1, hf1⟩ := ih1 hr hΓ hΔ1
      obtain ⟨f2, hf2⟩ := ih2 hr hΓ hΔ2
      let outBoth : PV1Func false (ctx' + 1) := pairFn (pairFn (fstFn f1) (fstFn f2)) (.zero _)
      refine ⟨rsuvDeltaFallback2Fn (Δ'.map toBussForm) f1 f2 outBoth, fun ρ w hw => ?_⟩
      simp only [List.map_cons, toBussForm] at hw ⊢
      exact rsuvEvalPV1Pure_deltaFallback2Fn (allSigma1b_map_toBussForm hΔ') ρ w
        (hf1 ρ w hw) (hf2 ρ w hw) fun hφ hψ => by
        simp only [outBoth, evalPV1Pure_pairFn, evalPV1Pure_fstFn, witnessAny, witnessBool,
          fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true, Bool.and_eq_true]
        exact Or.inl ⟨hφ, hψ⟩
  | @disjL _ ctx' Γ' Δ' φ ψ _ _ ih1 ih2 =>
      intro hr hΓ hΔ
      have hdisj : IsFOSigma1b (.disj φ ψ) = true := hΓ (.disj φ ψ) List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at hdisj
      have hΓ' : AllFOSigma1b Γ' := fun γ mγ => hΓ γ (List.mem_cons_of_mem _ mγ)
      have hΓ1 : AllFOSigma1b (φ :: Γ') := fun γ mγ =>
        (List.mem_cons.mp mγ).elim (· ▸ hdisj.1) (fun m => hΓ' γ m)
      have hΓ2 : AllFOSigma1b (ψ :: Γ') := fun γ mγ =>
        (List.mem_cons.mp mγ).elim (· ▸ hdisj.2) (fun m => hΓ' γ m)
      have hφb : IsSigma1b (toBussForm φ) = true := isSigma1b_toBussForm hdisj.1
      obtain ⟨f1, hf1⟩ := ih1 hr hΓ1 hΔ
      obtain ⟨f2, hf2⟩ := ih2 hr hΓ2 hΔ
      let chk : PV1Func false (ctx' + 1) :=
        .comp (witnessCheckFunc (toBussForm φ))
          (Fin.cases (fstFn (fstFn (.proj 0))) (fun i => .proj i.succ))
      let b1 : PV1Func false (ctx' + 1) :=
        .comp f1 (Fin.cases (pairFn (fstFn (fstFn (.proj 0))) (sndFn (.proj 0)))
          (fun i => .proj i.succ))
      let b2 : PV1Func false (ctx' + 1) :=
        .comp f2 (Fin.cases (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0)))
          (fun i => .proj i.succ))
      refine ⟨iteFn chk b1 b2, fun ρ w hw => ?_⟩
      simp only [List.map_cons, toBussForm, witnessAll, witnessBool, Bool.and_eq_true,
        Bool.or_eq_true] at hw
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) =
          if witnessBool ρ (fstNat (fstNat w)) (toBussForm φ) then 1 else 0 := by
        dsimp only [chk]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_fstFn, evalPV1Pure_fstFn]
        exact evalPV1Pure_witnessCheckFunc (toBussForm φ) hφb ρ _
      rw [hchk]
      cases hb : witnessBool ρ (fstNat (fstNat w)) (toBussForm φ) with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          dsimp only [b1]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_fstFn,
            evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
          apply hf1 ρ
          simp only [List.map_cons, witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          exact ⟨hb, hw.2⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [b2]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn, evalPV1Pure_sndFn, evalPV1Pure_fstFn,
            evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
          apply hf2 ρ
          simp only [List.map_cons, witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          rcases hw.1 with hbad | hψ
          · rw [hb] at hbad; cases hbad
          · exact ⟨hψ, hw.2⟩
  | @disjR _ ctx' Γ' Δ' φ ψ _ ih =>
      intro hr hΓ hΔ
      have hdisj : IsFOSigma1b (.disj φ ψ) = true := hΔ (.disj φ ψ) List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at hdisj
      have hΔ' : AllFOSigma1b (φ :: ψ :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ hdisj.1)
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ hdisj.2)
            fun m2 => hΔ δ (List.mem_cons_of_mem _ m2)
      obtain ⟨f, hf⟩ := ih hr hΓ hΔ'
      refine ⟨pairFn (pairFn (fstFn f) (fstFn (sndFn f))) (sndFn (sndFn f)), fun ρ w hw => ?_⟩
      have hr' := hf ρ w hw
      simp only [List.map_cons, toBussForm, witnessAny, Bool.or_eq_true] at hr' ⊢
      simp only [evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn, witnessBool,
        fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true]
      rcases hr' with hφ | (hψ | hΔres)
      · exact Or.inl (Or.inl hφ)
      · exact Or.inl (Or.inr hψ)
      · exact Or.inr hΔres
  | @implL _ ctx' Γ' Δ' φ ψ _ _ ih1 ih2 =>
      intro hr hΓ hΔ
      have himpl : IsFOSigma1b (.impl φ ψ) = true := hΓ (.impl φ ψ) List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at himpl
      have hφ1 : IsFOSigma1b φ = true := isFOSigma1b_of_isFOSigma0b himpl.1
      have hΓ' : AllFOSigma1b Γ' := fun γ mγ => hΓ γ (List.mem_cons_of_mem _ mγ)
      have hΔ1 : AllFOSigma1b (φ :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ hφ1) (fun m => hΔ δ m)
      have hΓ2 : AllFOSigma1b (ψ :: Γ') := fun γ mγ =>
        (List.mem_cons.mp mγ).elim (· ▸ himpl.2) (fun m => hΓ' γ m)
      have h0 : IsSigma0b (toBussForm φ) = true := isSigma0b_toBussForm himpl.1
      obtain ⟨f1, hf1⟩ := ih1 hr hΓ' hΔ1
      obtain ⟨f2, hf2⟩ := ih2 hr hΓ2 hΔ
      let bφ := toBussForm φ
      let chk : PV1Func false (ctx' + 1) := .comp (sigma0bFunc bφ) (fun i => .proj i.succ)
      let bTrue : PV1Func false (ctx' + 1) :=
        .comp f2 (Fin.cases (pairFn (fstFn (.proj 0)) (sndFn (.proj 0)))
          (fun i => .proj i.succ))
      let bFalse : PV1Func false (ctx' + 1) :=
        sndFn (.comp f1 (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
      refine ⟨iteFn chk bTrue bFalse, fun ρ w hw => ?_⟩
      simp only [List.map_cons, toBussForm, witnessAll, witnessBool, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hw
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) = if evalSigma0b ρ bφ then 1 else 0 :=
        evalPV1Pure_sigma0bFunc bφ h0 ρ
      rw [hchk]
      cases hb : evalSigma0b ρ bφ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          dsimp only [bTrue]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn,
            evalPV1Pure_proj, consEnv_zero]
          apply hf2 ρ
          simp only [List.map_cons, witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          rcases hw.1 with hbad | hψ
          · rw [hb] at hbad; cases hbad
          · exact ⟨hψ, hw.2⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [bFalse]
          rw [evalPV1Pure_sndFn, evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
          have hr1 := hf1 ρ (sndNat w) hw.2
          simp only [List.map_cons, witnessAny, Bool.or_eq_true] at hr1
          rcases hr1 with hφ | hΔres
          · have hsat := witnessBool_implies_sat ρ _ (isSigma1b_of_isSigma0b h0) hφ
            have ht := (evalSigma0b_iff_sat ρ h0).mpr hsat
            rw [hb] at ht; cases ht
          · exact hΔres
  | @implR _ ctx' Γ' Δ' φ ψ _ ih =>
      intro hr hΓ hΔ
      have himpl : IsFOSigma1b (.impl φ ψ) = true := hΔ (.impl φ ψ) List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at himpl
      have hφ1 : IsFOSigma1b φ = true := isFOSigma1b_of_isFOSigma0b himpl.1
      have hΔ' : AllFOSigma1b Δ' := fun δ mδ => hΔ δ (List.mem_cons_of_mem _ mδ)
      have hΓ1 : AllFOSigma1b (φ :: Γ') := fun γ mγ =>
        (List.mem_cons.mp mγ).elim (· ▸ hφ1) (fun m => hΓ γ m)
      have hΔ1 : AllFOSigma1b (ψ :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ himpl.2) (fun m => hΔ' δ m)
      have h0 : IsSigma0b (toBussForm φ) = true := isSigma0b_toBussForm himpl.1
      obtain ⟨f, hf⟩ := ih hr hΓ1 hΔ1
      let bφ := toBussForm φ
      let chk : PV1Func false (ctx' + 1) := .comp (sigma0bFunc bφ) (fun i => .proj i.succ)
      let wφ : PV1Func false (ctx' + 1) := .comp (sigma0bWitnessFunc bφ) (fun i => .proj i.succ)
      let fCall : PV1Func false (ctx' + 1) :=
        .comp f (Fin.cases (pairFn wφ (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteFn chk fCall (pairFn (.zero _) (.zero _)), fun ρ w hw => ?_⟩
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) = if evalSigma0b ρ bφ then 1 else 0 :=
        evalPV1Pure_sigma0bFunc bφ h0 ρ
      dsimp only [bφ] at hchk
      rw [hchk]
      simp only [List.map_cons, toBussForm, witnessAny]
      cases hb : evalSigma0b ρ (toBussForm φ) with
      | false =>
          simp only [witnessBool, hb, Bool.not_false, Bool.true_or]
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, Bool.or_eq_true]
          dsimp only [fCall]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn]
          have hres := hf ρ (pairNat (evalPV1Pure (sigma0bWitnessFunc bφ) ρ) w) (by
            simp only [List.map_cons, witnessAll, fstNat_pairNat, sndNat_pairNat,
              Bool.and_eq_true]
            exact ⟨witnessBool_sigma0bWitnessFunc bφ h0 ρ hb, hw⟩)
          simp only [List.map_cons, witnessAny, Bool.or_eq_true] at hres ⊢
          rcases hres with hψ | hΔres
          · left; simp only [witnessBool, Bool.or_eq_true]; exact Or.inr hψ
          · exact Or.inr hΔres
  | @cut _ ctx' Γ' Δ' A hA _ _ ih1 ih2 =>
      intro hr hΓ hΔ
      have hA1 : IsFOSigma1b A = true := by
        rcases hA with hok | hbad
        · exact hok
        · rw [hr] at hbad; exact absurd hbad (Nat.not_lt_zero _)
      have hAb : IsSigma1b (toBussForm A) = true := isSigma1b_toBussForm hA1
      have hΔ1 : AllFOSigma1b (A :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ hA1) (fun m => hΔ δ m)
      have hΓ2 : AllFOSigma1b (A :: Γ') := fun γ mγ =>
        (List.mem_cons.mp mγ).elim (· ▸ hA1) (fun m => hΓ γ m)
      obtain ⟨f1, hf1⟩ := ih1 hr hΓ hΔ1
      obtain ⟨f2, hf2⟩ := ih2 hr hΓ2 hΔ
      let bA := toBussForm A
      let chk : PV1Func false (ctx' + 1) :=
        .comp (witnessCheckFunc bA) (Fin.cases (fstFn f1) (fun i => .proj i.succ))
      let bACall : PV1Func false (ctx' + 1) :=
        .comp f2 (Fin.cases (pairFn (fstFn f1) (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteFn chk bACall (sndFn f1), fun ρ w hw => ?_⟩
      have hr1 := hf1 ρ w hw
      simp only [List.map_cons, witnessAny, Bool.or_eq_true] at hr1
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) =
          if witnessBool ρ (fstNat (evalPV1Pure f1 (consEnv w ρ))) bA then 1 else 0 := by
        dsimp only [chk]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_fstFn]
        exact evalPV1Pure_witnessCheckFunc bA hAb ρ _
      rw [hchk]
      cases hb : witnessBool ρ (fstNat (evalPV1Pure f1 (consEnv w ρ))) bA with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          dsimp only [bACall]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn, evalPV1Pure_fstFn,
            evalPV1Pure_proj, consEnv_zero]
          apply hf2 ρ
          simp only [List.map_cons, witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          exact ⟨hb, hw⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_sndFn]
          rcases hr1 with hbad | hΔres
          · rw [hb] at hbad; cases hbad
          · exact hΔres
  | @exBL _ ctx' Γ' Δ' t φ _ ih =>
      intro hr hΓ hΔ
      have hφ : IsFOSigma1b φ = true := hΓ (.exB t φ) List.mem_cons_self
      have hΓ' : AllFOSigma1b Γ' := fun γ mγ => hΓ γ (List.mem_cons_of_mem _ mγ)
      have hΓprem : AllFOSigma1b
          (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ'.map (·.rename Fin.succ)) := fun γ mγ =>
        (List.mem_cons.mp mγ).elim (· ▸ rfl) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ hφ) fun m2 =>
            let ⟨g, mg, e⟩ := List.mem_map.mp m2
            e ▸ by rw [isFOSigma1b_rename]; exact hΓ' g mg
      have hΔprem : AllFOSigma1b (Δ'.map (·.rename Fin.succ)) := fun δ mδ =>
        let ⟨d, md, e⟩ := List.mem_map.mp mδ
        e ▸ by rw [isFOSigma1b_rename]; exact hΔ d md
      obtain ⟨f, hf⟩ := ih hr hΓprem hΔprem
      refine ⟨rsuvExLFn f, fun ρ w hw => ?_⟩
      simp only [List.map_cons, toBussForm, witnessAll, witnessBool, Bool.and_eq_true,
        decide_eq_true_eq] at hw
      rw [rsuvEvalPV1Pure_exLFn]
      have hres := hf (consEnv (fstNat (fstNat w)) ρ)
        (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w))) (by
          simp only [List.map_cons, toBussForm,
            map_toBussForm_rename Fin.succ (allBounded_of_allFOSigma1b hΓ'),
            witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true, witnessAll_map_rename]
          refine ⟨?_, hw.1.2, hw.2⟩
          simp only [witnessBool, decide_eq_true_eq]
          change fstNat (fstNat w) ≤ evalTerm defaultOracleFamily (consEnv (fstNat (fstNat w)) ρ)
            (t.rename Fin.succ)
          rw [evalTerm_rename]
          exact hw.1.1)
      rw [map_toBussForm_rename Fin.succ (allBounded_of_allFOSigma1b hΔ)] at hres
      simpa only [witnessAny_map_rename, consEnv_succ] using hres
  | @exBR _ ctx' Γ' Δ' t φ u _ _ ih1 ih2 =>
      intro hr hΓ hΔ
      have hφ : IsFOSigma1b φ = true := hΔ (.exB t φ) List.mem_cons_self
      have hbφ : IsBounded φ = true := isBounded_of_isFOSigma1b hφ
      have hΔ' : AllFOSigma1b Δ' := fun δ mδ => hΔ δ (List.mem_cons_of_mem _ mδ)
      have hΔ1 : AllFOSigma1b (.le u t :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ rfl) (fun m => hΔ' δ m)
      have hΔ2 : AllFOSigma1b (φ.subst (substOne u) :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (fun e => e ▸ by rw [isFOSigma1b_subst]; exact hφ)
          (fun m => hΔ' δ m)
      obtain ⟨f1, hf1⟩ := ih1 hr hΓ hΔ1
      obtain ⟨f2, hf2⟩ := ih2 hr hΓ hΔ2
      let uLift : PV1Func false (ctx' + 1) := .comp u.toFunc (fun i => .proj i.succ)
      let outEx : PV1Func false (ctx' + 1) := pairFn (pairFn uLift (fstFn f2)) (.zero _)
      refine ⟨rsuvDeltaFallback2Fn (Δ'.map toBussForm) f1 f2 outEx, fun ρ w hw => ?_⟩
      simp only [List.map_cons, toBussForm] at hw ⊢
      refine rsuvEvalPV1Pure_deltaFallback2Fn (allSigma1b_map_toBussForm hΔ') ρ w
        (by simpa only [List.map_cons, toBussForm] using hf1 ρ w hw)
        (by simpa only [List.map_cons, toBussForm, toBussForm_subst _ hbφ] using hf2 ρ w hw)
        fun hle hφsat => ?_
      simp only [outEx, uLift, evalPV1Pure_pairFn, evalPV1Pure_fstFn, witnessAny, witnessBool,
        fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have hu : evalPV1Pure (.comp u.toFunc (fun i => .proj i.succ)) (consEnv w ρ) =
          evalTermPure ρ u := evalPV1Pure_termToFunc ρ u
      rw [hu]
      rw [witnessBool_subst, rsuvConsEnv_substOne] at hφsat
      exact Or.inl ⟨of_decide_eq_true (by simpa only [witnessBool] using hle), hφsat⟩
  | allBL _ _ _ =>
      intro _ hΓ _
      have hbad := hΓ (.allB _ _) List.mem_cons_self
      cases hbad
  | allBR _ =>
      intro _ _ hΔ
      have hbad := hΔ (.allB _ _) List.mem_cons_self
      cases hbad
  | @exSharpL _ ctx' Γ' Δ' t φ _ ih =>
      intro hr hΓ hΔ
      have hφ : IsFOSigma1b φ = true := hΓ (.exSharp t φ) List.mem_cons_self
      have hΓ' : AllFOSigma1b Γ' := fun γ mγ => hΓ γ (List.mem_cons_of_mem _ mγ)
      have hΓprem : AllFOSigma1b
          (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) ::
            φ :: Γ'.map (·.rename Fin.succ)) := fun γ mγ =>
        (List.mem_cons.mp mγ).elim (· ▸ rfl) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ hφ) fun m2 =>
            let ⟨g, mg, e⟩ := List.mem_map.mp m2
            e ▸ by rw [isFOSigma1b_rename]; exact hΓ' g mg
      have hΔprem : AllFOSigma1b (Δ'.map (·.rename Fin.succ)) := fun δ mδ =>
        let ⟨d, md, e⟩ := List.mem_map.mp mδ
        e ▸ by rw [isFOSigma1b_rename]; exact hΔ d md
      obtain ⟨f, hf⟩ := ih hr hΓprem hΔprem
      refine ⟨rsuvExLFn f, fun ρ w hw => ?_⟩
      simp only [List.map_cons, toBussForm, witnessAll, witnessBool, Bool.and_eq_true,
        decide_eq_true_eq] at hw
      rw [rsuvEvalPV1Pure_exLFn]
      have hres := hf (consEnv (fstNat (fstNat w)) ρ)
        (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w))) (by
          simp only [List.map_cons, toBussForm,
            map_toBussForm_rename Fin.succ (allBounded_of_allFOSigma1b hΓ'),
            witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true, witnessAll_map_rename]
          refine ⟨?_, hw.1.2, hw.2⟩
          simp only [witnessBool, evalTermPure_bitLenTerm, decide_eq_true_eq]
          change fstNat (fstNat w) ≤ bitLen (evalTerm defaultOracleFamily
            (consEnv (fstNat (fstNat w)) ρ) (t.rename Fin.succ))
          rw [evalTerm_rename]
          exact hw.1.1)
      rw [map_toBussForm_rename Fin.succ (allBounded_of_allFOSigma1b hΔ)] at hres
      simpa only [witnessAny_map_rename, consEnv_succ] using hres
  | @exSharpR _ ctx' Γ' Δ' t φ u _ _ ih1 ih2 =>
      intro hr hΓ hΔ
      have hφ : IsFOSigma1b φ = true := hΔ (.exSharp t φ) List.mem_cons_self
      have hbφ : IsBounded φ = true := isBounded_of_isFOSigma1b hφ
      have hΔ' : AllFOSigma1b Δ' := fun δ mδ => hΔ δ (List.mem_cons_of_mem _ mδ)
      have hΔ1 : AllFOSigma1b (.le u (bitLenTerm t) :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ rfl) (fun m => hΔ' δ m)
      have hΔ2 : AllFOSigma1b (φ.subst (substOne u) :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (fun e => e ▸ by rw [isFOSigma1b_subst]; exact hφ)
          (fun m => hΔ' δ m)
      obtain ⟨f1, hf1⟩ := ih1 hr hΓ hΔ1
      obtain ⟨f2, hf2⟩ := ih2 hr hΓ hΔ2
      let uLift : PV1Func false (ctx' + 1) := .comp u.toFunc (fun i => .proj i.succ)
      let outEx : PV1Func false (ctx' + 1) := pairFn (pairFn uLift (fstFn f2)) (.zero _)
      refine ⟨rsuvDeltaFallback2Fn (Δ'.map toBussForm) f1 f2 outEx, fun ρ w hw => ?_⟩
      simp only [List.map_cons, toBussForm] at hw ⊢
      refine rsuvEvalPV1Pure_deltaFallback2Fn (allSigma1b_map_toBussForm hΔ') ρ w
        (by simpa only [List.map_cons, toBussForm] using hf1 ρ w hw)
        (by simpa only [List.map_cons, toBussForm, toBussForm_subst _ hbφ] using hf2 ρ w hw)
        fun hle hφsat => ?_
      simp only [outEx, uLift, evalPV1Pure_pairFn, evalPV1Pure_fstFn, witnessAny, witnessBool,
        fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have hu : evalPV1Pure (.comp u.toFunc (fun i => .proj i.succ)) (consEnv w ρ) =
          evalTermPure ρ u := evalPV1Pure_termToFunc ρ u
      rw [hu]
      rw [witnessBool_subst, rsuvConsEnv_substOne] at hφsat
      have hle' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
        simpa only [witnessBool, evalTermPure_bitLenTerm, decide_eq_true_eq] using hle
      exact Or.inl ⟨hle', hφsat⟩
  | @allSharpL _ ctx' Γ' Δ' t φ u _ _ ih1 ih2 =>
      intro hr hΓ hΔ
      have hφ : IsFOSigma1b φ = true := hΓ (.allSharp t φ) List.mem_cons_self
      have hbφ : IsBounded φ = true := isBounded_of_isFOSigma1b hφ
      have hΓ' : AllFOSigma1b Γ' := fun γ mγ => hΓ γ (List.mem_cons_of_mem _ mγ)
      have hΔ1 : AllFOSigma1b (.le u (bitLenTerm t) :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ rfl) (fun m => hΔ δ m)
      have hΓ2 : AllFOSigma1b (φ.subst (substOne u) :: Γ') := fun γ mγ =>
        (List.mem_cons.mp mγ).elim (fun e => e ▸ by rw [isFOSigma1b_subst]; exact hφ)
          (fun m => hΓ' γ m)
      obtain ⟨f1, hf1⟩ := ih1 hr hΓ' hΔ1
      obtain ⟨f2, hf2⟩ := ih2 hr hΓ2 hΔ
      let wTail : PV1Func false (ctx' + 1) := sndFn (.proj 0)
      let f1Call : PV1Func false (ctx' + 1) := .comp f1 (Fin.cases wTail (fun i => .proj i.succ))
      let chk1 : PV1Func false (ctx' + 1) :=
        .comp (witnessAnyCheckFunc (Δ'.map toBussForm))
          (Fin.cases (sndFn f1Call) (fun i => .proj i.succ))
      let uLift : PV1Func false (ctx' + 1) := .comp u.toFunc (fun i => .proj i.succ)
      let wInst : PV1Func false (ctx' + 1) := .comp seqGetPV1Func (vec2 (fstFn (.proj 0)) uLift)
      let f2Call : PV1Func false (ctx' + 1) :=
        .comp f2 (Fin.cases (pairFn wInst wTail) (fun i => .proj i.succ))
      refine ⟨iteFn chk1 (sndFn f1Call) f2Call, fun ρ w hw => ?_⟩
      simp only [List.map_cons, toBussForm, witnessAll, witnessBool, Bool.and_eq_true,
        List.all_eq_true, List.mem_range] at hw
      have hr1 := hf1 ρ (sndNat w) hw.2
      simp only [List.map_cons, toBussForm, witnessAny, Bool.or_eq_true] at hr1
      rw [evalPV1Pure_iteFn]
      have hf1eq : evalPV1Pure f1Call (consEnv w ρ) = evalPV1Pure f1 (consEnv (sndNat w) ρ) := by
        dsimp only [f1Call, wTail]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]; rfl
      have hc1 : evalPV1Pure chk1 (consEnv w ρ) =
          if witnessAny ρ (sndNat (evalPV1Pure f1 (consEnv (sndNat w) ρ)))
            (Δ'.map toBussForm) then 1 else 0 := by
        dsimp only [chk1]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn, hf1eq]
        exact evalPV1Pure_witnessAnyCheckFunc (Δ'.map toBussForm)
          (allSigma1b_map_toBussForm hΔ) ρ _
      rw [hc1]
      cases h1Δ : witnessAny ρ (sndNat (evalPV1Pure f1 (consEnv (sndNat w) ρ)))
          (Δ'.map toBussForm) with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_sndFn, hf1eq]
          exact h1Δ
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [f2Call]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn]
          apply hf2 ρ
          simp only [List.map_cons, toBussForm_subst _ hbφ, witnessAll, fstNat_pairNat,
            sndNat_pairNat, Bool.and_eq_true]
          rcases hr1 with hle | hbad
          · have hle' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
              simpa only [witnessBool, evalTermPure_bitLenTerm, decide_eq_true_eq] using hle
            have hwInst : evalPV1Pure wInst (consEnv w ρ) =
                seqGetNat (fstNat w) (evalTermPure ρ u) := by
              dsimp only [wInst, uLift]
              rw [evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func]
              simp only [vec2_zero, vec2_one, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero]
              exact congrArg (seqGetNat (fstNat w)) (evalPV1Pure_termToFunc ρ u)
            have hwTail : evalPV1Pure wTail (consEnv w ρ) = sndNat w :=
              evalPV1Pure_sndFn (.proj 0) (consEnv w ρ)
            rw [hwInst, hwTail, witnessBool_subst, rsuvConsEnv_substOne]
            exact ⟨hw.1 (evalTermPure ρ u) (by omega), hw.2⟩
          · rw [h1Δ] at hbad; cases hbad
  | @allSharpR _ ctx' Γ' Δ' t φ _ ih =>
      intro hr hΓ hΔ
      have hφ : IsFOSigma1b φ = true := hΔ (.allSharp t φ) List.mem_cons_self
      have hΔ' : AllFOSigma1b Δ' := fun δ mδ => hΔ δ (List.mem_cons_of_mem _ mδ)
      have hΓprem : AllFOSigma1b
          (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ'.map (·.rename Fin.succ)) :=
        fun γ mγ => (List.mem_cons.mp mγ).elim (· ▸ rfl) fun m1 =>
          let ⟨g, mg, e⟩ := List.mem_map.mp m1
          e ▸ by rw [isFOSigma1b_rename]; exact hΓ g mg
      have hΔprem : AllFOSigma1b (φ :: Δ'.map (·.rename Fin.succ)) := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ hφ) fun m1 =>
          let ⟨d, md, e⟩ := List.mem_map.mp m1
          e ▸ by rw [isFOSigma1b_rename]; exact hΔ' d md
      have ih' := ih hr hΓprem hΔprem
      rw [List.map_cons, toBussForm, map_toBussForm_rename Fin.succ (allBounded_of_allFOSigma1b hΓ),
        List.map_cons, map_toBussForm_rename Fin.succ (allBounded_of_allFOSigma1b hΔ')] at ih'
      simpa only [List.map_cons, toBussForm] using
        s12Ax_allSharpR_witness (allSigma1b_map_toBussForm hΔ') ih'
  | exUL _ =>
      intro _ hΓ _
      have hbad := hΓ (.exU _) List.mem_cons_self
      cases hbad
  | exUR _ _ =>
      intro _ _ hΔ
      have hbad := hΔ (.exU _) List.mem_cons_self
      cases hbad
  | allUL _ _ =>
      intro _ hΓ _
      have hbad := hΓ (.allU _) List.mem_cons_self
      cases hbad
  | allUR _ =>
      intro _ _ hΔ
      have hbad := hΔ (.allU _) List.mem_cons_self
      cases hbad
  | @pind _ ctx' Γ' Δ' φ t hφ _ _ ihBase ihStep =>
      intro hr hΓ hΔ
      have hbφ : IsBounded φ = true := isBounded_of_isFOSigma1b hφ
      have hΔ' : AllFOSigma1b Δ' := fun δ mδ => hΔ δ (List.mem_cons_of_mem _ mδ)
      have hΔbase : AllFOSigma1b (φ.subst (substOne zeroTerm) :: Δ') := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (fun e => e ▸ by rw [isFOSigma1b_subst]; exact hφ)
          (fun m => hΔ' δ m)
      have hΓstep : AllFOSigma1b
          (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ'.map (·.rename Fin.succ)) :=
        fun γ mγ => (List.mem_cons.mp mγ).elim
          (fun e => e ▸ by rw [isFOSigma1b_subst]; exact hφ)
          fun m1 => let ⟨g, mg, e⟩ := List.mem_map.mp m1
            e ▸ by rw [isFOSigma1b_rename]; exact hΓ g mg
      have hΔstep : AllFOSigma1b (φ :: Δ'.map (·.rename Fin.succ)) := fun δ mδ =>
        (List.mem_cons.mp mδ).elim (· ▸ hφ) fun m1 =>
          let ⟨d, md, e⟩ := List.mem_map.mp m1
          e ▸ by rw [isFOSigma1b_rename]; exact hΔ' d md
      have ihBase' := ihBase hr hΓ hΔbase
      have ihStep' := ihStep hr hΓstep hΔstep
      rw [List.map_cons, toBussForm_subst _ hbφ] at ihBase'
      rw [List.map_cons, toBussForm_subst _ hbφ,
        map_toBussForm_rename Fin.succ (allBounded_of_allFOSigma1b hΓ),
        List.map_cons, map_toBussForm_rename Fin.succ (allBounded_of_allFOSigma1b hΔ')] at ihStep'
      rw [List.map_cons, toBussForm_subst _ hbφ]
      exact s12Ax_pind_witness (allSigma1b_map_toBussForm hΔ') ihBase' ihStep'

/-- **Generalized Buss `Σ₁ᵇ` Witnessing for `FullS12ProofAx Ax` (`PV₁` Form):**
Compiles any unrestricted `FullS12ProofAx Ax Γ Δ` on `Σ₁ᵇ` sequents (over a sound `BasicAxSpec Ax`)
through free-cut elimination (`foS12_free_cut_elimination`) and `boundedFOS12_sigma1b_witnessing_pv1`
into a Cobham `PV₁` witness transformer `f : PV1Func false (ctx + 1)`. -/
theorem fullS12Ax_sigma1b_witnessing_pv1 {Ax : ∀ ctx : Nat, BussForm ctx → Prop}
    (hAxSpec : BasicAxSpec Ax)
    (hAxSound : ∀ {ctx : Nat} {φ : BussForm ctx}, Ax ctx φ → ∀ ρ : Fin ctx → Nat, Sat ρ φ)
    {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ)
    (π : FullS12ProofAx Ax Γ Δ) :
    ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ = true → witnessAny ρ (evalPV1Pure f (consEnv w ρ)) Δ = true := by
  obtain ⟨h, hb⟩ := foS12_free_cut_elimination hAxSpec (fullS12_to_foS12 π)
  have hΓfo : AllFOSigma1b (Γ.map ofBussForm) := fun _ m =>
    let ⟨g, mg, e⟩ := List.mem_map.mp m; e ▸ by rw [isFOSigma1b_ofBussForm]; exact hΓ g mg
  have hΔfo : AllFOSigma1b (Δ.map ofBussForm) := fun _ m =>
    let ⟨d, md, e⟩ := List.mem_map.mp m; e ▸ by rw [isFOSigma1b_ofBussForm]; exact hΔ d md
  obtain ⟨f, hf⟩ := boundedFOS12_sigma1b_witnessing_pv1 hAxSpec hAxSound rfl hΓfo hΔfo hb
  rw [map_toBussForm_ofBussForm, map_toBussForm_ofBussForm] at hf
  exact ⟨f, hf⟩

/-- **Syntactic `PV₁` Witness Term Extraction for `FullS12ProofAx Ax` (`∀Σ₁ᵇ`):**
Every `FullS12ProofAx Ax [] [.exB t φ]` (`φ ∈ Σ₁ᵇ`, `Ax` sound `BasicAxSpec`) yields a syntactic
`PV₁` witness term `f : PV1Term false ctx`. -/
theorem fullS12Ax_witnessing_extracts_pv1 {Ax : ∀ ctx : Nat, BussForm ctx → Prop}
    (hAxSpec : BasicAxSpec Ax)
    (hAxSound : ∀ {ctx : Nat} {φ : BussForm ctx}, Ax ctx φ → ∀ ρ : Fin ctx → Nat, Sat ρ φ)
    {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (hφ : IsSigma1b φ = true) (π : FullS12ProofAx Ax [] [.exB t φ]) :
    ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
      evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ := by
  obtain ⟨g, hg⟩ := fullS12Ax_sigma1b_witnessing_pv1 hAxSpec hAxSound
    (fun _ m => False.elim (List.not_mem_nil m))
    (fun _ m => (List.mem_singleton.mp m) ▸ hφ) π
  let fFunc : PV1Func false ctx :=
    fstFn (fstFn (.comp g (Fin.cases (.zero ctx) (fun i => .proj i))))
  refine ⟨.app fFunc (fun i => .var i), fun ρ => ?_⟩
  have hres := hg ρ 0 rfl
  simp only [witnessAny, Bool.or_false, witnessBool, Bool.and_eq_true, decide_eq_true_eq] at hres
  have hfEval : evalTermPure ρ (.app fFunc (fun i => .var i)) =
      fstNat (fstNat (evalPV1Pure g (consEnv 0 ρ))) := by
    change evalPV1Pure fFunc ρ = _
    dsimp only [fFunc]
    rw [evalPV1Pure_fstFn, evalPV1Pure_fstFn, evalPV1Pure_comp_cons_proj, evalPV1Pure_zero]
  rw [hfEval]
  exact ⟨hres.1, witnessBool_implies_sat (consEnv _ ρ) _ hφ hres.2⟩

/-- Soundness of `S12RsuvAx` in `Sat`. -/
theorem s12RsuvAx_sound {ctx : Nat} {φ : BussForm ctx} (h : S12RsuvAx ctx φ) (ρ : Fin ctx → Nat) :
    Sat ρ φ :=
  (evalSigma0b_iff_sat ρ h.1).mp (h.2 ρ)

/-- **Buss `Σ₁ᵇ` Witnessing for `FullS12ProofAx S12RsuvAx` (`∀Σ₁ᵇ` → `PV₁` Term):**
Specializes `fullS12Ax_witnessing_extracts_pv1` to the single-sorted RSUV `S¹₂` calculus
`S12RsuvAx`. -/
theorem s12Rsuv_witnessing_extracts_pv1 {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (hφ : IsSigma1b φ = true) (π : FullS12ProofAx S12RsuvAx [] [.exB t φ]) :
    ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
      evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ :=
  fullS12Ax_witnessing_extracts_pv1 s12RsuvAxSpec s12RsuvAx_sound hφ π

private theorem sumPow2Bits_cons (b : Bool) (n : Nat) (X : Nat → Bool) :
    sumPow2Bits (n + 1) (fun i => match i with | 0 => b | k + 1 => X k) =
      (if b then 1 else 0) + 2 * sumPow2Bits n X := by
  induction n with
  | zero => cases b <;> rfl
  | succ k ih =>
      change sumPow2Bits (k + 1) (fun i => match i with | 0 => b | m + 1 => X m) +
          (if X k then 2 ^ (k + 1) else 0) =
        (if b then 1 else 0) + 2 * (sumPow2Bits k X + (if X k then 2 ^ k else 0))
      rw [ih, Nat.pow_succ]
      cases X k
      · simp
      · simp; omega

/-- Constructive identity `encodeWordRSUV w = encodeWordNZ w` aligning the RSUV sentinel string
code with `HeytingRefutationLattice.encodeWordNZ`. -/
theorem encodeWordRSUV_eq_encodeWordNZ : ∀ w : List Bool, encodeWordRSUV w = encodeWordNZ w
  | [] => rfl
  | b :: bs => by
      have ih := encodeWordRSUV_eq_encodeWordNZ bs
      dsimp only [encodeWordRSUV, encodeStrNat, encodeWordNZ, bitsToNat] at ih ⊢
      have hlen : (b :: bs).length = bs.length + 1 := rfl
      rw [List.cons_append]
      change 2 ^ (b :: bs).length +
          sumPow2Bits (b :: bs).length (OracleCircuit.lookup (b :: bs)) =
        (if b then 1 else 0) + 2 * bitsToNat (bs ++ [true])
      rw [hlen, Nat.pow_succ]
      have hcon : sumPow2Bits (bs.length + 1) (OracleCircuit.lookup (b :: bs)) =
          sumPow2Bits (bs.length + 1)
            (fun i => match i with | 0 => b | k + 1 => OracleCircuit.lookup bs k) :=
        sumPow2Bits_congr fun i _ => by cases i <;> rfl
      rw [hcon, sumPow2Bits_cons, ← ih]
      omega

/-- Constructive identity `decodeWordRSUV n = decodeWordNZ n` for every natural number `n`. -/
theorem decodeWordRSUV_eq_decodeWordNZ (n : Nat) : decodeWordRSUV n = decodeWordNZ n := by
  cases n with
  | zero =>
      rw [decodeWordNZ]; simp only [natToBits, List.dropLast_nil]
      apply List.eq_nil_of_length_eq_zero; rw [length_decodeWordRSUV]; exact bitLen_zero
  | succ m =>
      let w := decodeWordRSUV (m + 1)
      have hw : encodeWordRSUV w = m + 1 := encodeWordRSUV_decodeWordRSUV (Nat.succ_pos m)
      have hnz : encodeWordNZ w = m + 1 := (encodeWordRSUV_eq_encodeWordNZ w).symm.trans hw
      have hdec := decodeWordNZ_encodeWordNZ w
      rw [hnz] at hdec
      exact hdec.symm

/-- **Single-Sorted `S¹₂` (`S12RsuvAx`) Witnessing → Physical Clocked `BinaryMachine` `FP`:**
Every `FullS12ProofAx S12RsuvAx [] [.exB t φ]` (`φ ∈ Σ₁ᵇ`, `ctx = 1`) yields a genuine polynomial-time
clocked `BinaryMachine` transducer `g : List Bool → List Bool` (`BMPolyTimeFn g`) computing witnesses `y`
from binary encodings `natToBits x`. -/
theorem s12Rsuv_witnessing_extracts_bm_fp {t : PV1Term false 1} {φ : BussForm 2}
    (hφ : IsSigma1b φ = true) (π : FullS12ProofAx S12RsuvAx [] [.exB t φ]) :
    ∃ g : List Bool → List Bool, BMPolyTimeFn g ∧
      ∀ x : Nat,
        let y := bitsToNat (g (natToBits x))
        y ≤ evalTermPure (fun _ => x) t ∧ Sat (consEnv y (fun _ => x)) φ := by
  obtain ⟨fTerm, hfTerm⟩ := s12Rsuv_witnessing_extracts_pv1 hφ π
  refine ⟨fun w => natToBits (evalPV1Pure fTerm.toFunc (fun _ => bitsToNat w)),
    pv1_unary_to_bmPolyTimeFn fTerm.toFunc, fun x => ?_⟩
  simp only [bitsToNat_natToBits, evalPV1Pure_termToFunc]
  exact hfTerm (fun _ => x)

private theorem s12Rsuv_exStr_witnessing_bm_fp (X : Nat) (t : NumTerm) {ψ : SOForm}
    (hψ : IsSigma11b ψ = true)
    (hcomp : FullS12ProofAx S12RsuvAx [] [rsuvToSingle (stdRSUVBind 0 1) (.exStr X t ψ)]) :
    ∃ g : List Bool → List Bool, BMPolyTimeFn g ∧
      ∀ w : List Bool,
        (g w).length = t.eval (fun _ => 0) (singleStr w) ∧
        SOSat (fun _ => 0) (updateEnv (singleStr w) X (g w)) ψ := by
  let B : RSUVBind 1 := stdRSUVBind 0 1
  dsimp only [rsuvToSingle] at hcomp
  let ct := rsuvCarrier B t
  let body : BussForm 2 :=
    .conj (.conj (.le oneTerm (.var 0))
      (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ))))
      (rsuvToSingle (B.pushStr X) ψ)
  have hbody_s1 : IsSigma1b body = true := by
    dsimp only [body, IsSigma1b]
    rw [isSigma1b_rsuvToSingle _ _ hψ]
    rfl
  obtain ⟨fTerm, hfTerm⟩ := s12Rsuv_witnessing_extracts_pv1 hbody_s1 hcomp
  let g : List Bool → List Bool :=
    fun w => decodeWordNZ (evalPV1Pure fTerm.toFunc (fun _ => encodeWordNZ w))
  refine ⟨g, pv1_wordNZ_to_bmPolyTimeFn fTerm.toFunc, fun w => ?_⟩
  let ρ : Fin 1 → Nat := fun _ => encodeWordRSUV w
  have hf := hfTerm ρ
  have hval : evalPV1Pure fTerm.toFunc (fun _ => encodeWordNZ w) = evalTermPure ρ fTerm := by
    rw [evalPV1Pure_termToFunc (fun _ => encodeWordNZ w) fTerm]
    congr 1; funext _; dsimp only [ρ]; rw [encodeWordRSUV_eq_encodeWordNZ]
  have hgw : g w = decodeWordRSUV (evalTermPure ρ fTerm) := by
    dsimp only [g]; rw [hval, decodeWordRSUV_eq_decodeWordNZ]
  have hy_len : bitLen (evalTermPure ρ fTerm / 2) = bitLen (evalTermPure ρ ct) := by
    have hle := hf.2.1.2
    dsimp only [Sat] at hle
    rw [evalTermPure_bitLenTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hle
    exact hle
  have hnum : B.toNumEnv ρ = (fun _ => 0) := by
    funext x; dsimp only [B, RSUVBind.toNumEnv, stdRSUVBind]
    have hx : ¬ x < 0 := Nat.not_lt_zero x
    simp only [hx, ↓reduceDIte]; exact bitLen_zero
  have hstr : B.toStrEnv ρ = singleStr w := by
    funext Z; dsimp only [B, RSUVBind.toStrEnv, stdRSUVBind, singleStr]
    rcases Decidable.em (Z < 1) with hZ | hZ
    · have hZ0 : Z = 0 := by omega
      subst hZ0
      simp only [hZ, ↓reduceDIte, ↓reduceIte]
      exact decodeWordRSUV_encodeWordRSUV w
    · have hZ0 : Z ≠ 0 := by omega
      simp only [hZ, ↓reduceDIte, hZ0, ↓reduceIte]
      apply List.eq_nil_of_length_eq_zero
      rw [length_decodeWordRSUV, show evalTermPure ρ oneTerm = 1 from rfl]
      exact bitLen_zero
  refine ⟨?_, ?_⟩
  · rw [hgw, length_decodeWordRSUV, hy_len]
    dsimp only [ct]
    rw [bitLen_eval_rsuvCarrier, hnum, hstr]
  · have hsat := hf.2.2
    rw [rsuvToSingle_sat_iff] at hsat
    obtain ⟨hn, hs⟩ := B.pushStr_envs ρ X (evalTermPure ρ fTerm)
    rw [hn, hs, hnum, hstr, ← hgw] at hsat
    exact hsat

/-- **Transfer 3B (`v1SO_string_witnessing_bm_fp` — Buss Witnessing for `V¹` in Physical Clocked
`BinaryMachine` `FP`):**
Every `V¹` (`V1SOProof`) derivation of a `Σ¹₁` existential `∃X ≤ t(X₀), ψ(X₀, X)` (`IsSigma11b ψ`)
transports across `v1_to_s12_rsuv`, free-cut elimination (`foS12_free_cut_elimination`), `PV₁`
witness extraction (`s12Rsuv_witnessing_extracts_pv1`), and `pv1_wordNZ_to_bmPolyTimeFn` to extract
a physical polynomial-time clocked `BinaryMachine` string transducer `g : List Bool → List Bool`
(`BMPolyTimeFn g`) satisfying `(g w).length = t(w)` and
`SOSat (fun _ => 0) (updateEnv (singleStr w) X (g w)) ψ` for every input bitstring `w`. -/
theorem v1SO_string_witnessing_bm_fp (X : Nat) (t : NumTerm) {ψ : SOForm}
    (hψ : IsSigma11b ψ = true) (π : V1SOProof [] [.exStr X t ψ]) :
    ∃ g : List Bool → List Bool, BMPolyTimeFn g ∧
      ∀ w : List Bool,
        (g w).length = t.eval (fun _ => 0) (singleStr w) ∧
        SOSat (fun _ => 0) (updateEnv (singleStr w) X (g w)) ψ :=
  s12Rsuv_exStr_witnessing_bm_fp X t hψ (v1_to_s12_rsuv π (stdRSUVBind 0 1))

/-- **Transfer 3B (`v1_string_witnessing_bm_fp` — `V1Proof` Witnessing in Physical Clocked
`BinaryMachine` `FP`):**
Every `V¹` (`V1Proof S [] [.ex X t φ]`) derivation of a `Σ¹_1` formula `∃X ≤ t(X₀), φ(X₀, X)`
yields a physical polynomial-time clocked `BinaryMachine` transducer `g : List Bool → List Bool`
(`BMPolyTimeFn g`) witnessing `(g w).length = t(w)` and
`satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) X (g w)) φ = true` for every `w`. -/
theorem v1_string_witnessing_bm_fp {S : Nat → Bool} (X : Nat) (t : NumTerm) (φ : SigmaB0Form)
    (q : V1Proof S [] [.ex X t φ]) :
    ∃ g : List Bool → List Bool, BMPolyTimeFn g ∧
      ∀ w : List Bool,
        (g w).length = t.eval (fun _ => 0) (singleStr w) ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) X (g w)) φ = true :=
  s12Rsuv_exStr_witnessing_bm_fp X t rfl (v1Proof_to_s12_rsuv q (stdRSUVBind 0 1))

/-- **Transfer 3B (`cookNguyenV1_string_witnessing_bm_fp` — Cook–Nguyen `V¹` Witnessing in Physical
Clocked `BinaryMachine` `FP`):**
Every Cook–Nguyen `V¹` derivation `CookNguyenV1Proof [] [.ex X t φ]` yields a physical
polynomial-time clocked `BinaryMachine` transducer `g : List Bool → List Bool` (`BMPolyTimeFn g`). -/
theorem cookNguyenV1_string_witnessing_bm_fp (X : Nat) (t : NumTerm) (φ : SigmaB0Form)
    (q : CookNguyenV1Proof [] [.ex X t φ]) :
    ∃ g : List Bool → List Bool, BMPolyTimeFn g ∧
      ∀ w : List Bool,
        (g w).length = t.eval (fun _ => 0) (singleStr w) ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) X (g w)) φ = true :=
  s12Rsuv_exStr_witnessing_bm_fp X t rfl (cookNguyenV1_to_s12_rsuv q (stdRSUVBind 0 1))

end PNP.RSUVIsomorphism
