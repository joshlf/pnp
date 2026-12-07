import PNP.ViPHKarpLiptonCollapse
import PNP.ViToQuantifiedFregeGi

/-!
# Collapse of the Polynomial Hierarchy from `V^i = V^{i+1}` and the Strict `V^i` Hierarchy

This module closes the Krajíček–Pudlák–Takeuti (*JSL 1991*) collapse argument for the
second-order bounded arithmetic hierarchy `V^i` (Cook–Nguyen 2010, Ch. VIII–IX):

1. **Bounded existential closure and collapse propagation (`Section 1`).** `Σ^p_{k+1}` is closed
   under polynomially bounded existential quantification, so `Π^p_{k+1} ⊆ Σ^p_{k+1}` propagates to
   `PH ⊆ Σ^p_{k+1}` and `Σ^p_{k+1} = Π^p_{k+1}`.
2. **From conservativity to KPT protocols (`Section 2`).** If `V^{i+1}` is conservative over `V^i`
   for `Σ^B_{i+1}` sentences, then `V^i` proves every batch-truth sentence, and the KPT witnessing
   theorem for `V^i` produces bare-word KPT protocols for it.
3. **Main theorems (`Section 3`).**
   - `vi_eq_v_succ_implies_ph_collapse`: for `i ≥ 2`, `V^i = V^{i+1}` (on `Σ^B_{i+1}` sentences)
     implies `Π^p_{i+1} ⊆ Σ^p_{i+1}`, `Σ^p_{i+1} = Π^p_{i+1}` and `PH ⊆ Σ^p_{i+1}`.
   - `vFull_eq_vi_implies_ph_collapse`: for every `i`, `V = V^i` implies that `PH` collapses to the
     finite level `Σ^p_{max i 2 + 1}`.
   - `ph_proper_implies_vi_strict_hierarchy`: if `PH` does not collapse, then for every `i ≥ 2`
     some `Σ^B_{i+1}` sentence is provable in `V^{i+1}` but not in `V^i`, and `V ≠ V^i` for every
     `i`.
4. **Grand atlas (`Section 4`).** `second_order_vi_gi_ph_grand_atlas` collects soundness,
   monotonicity, exact `Σ^B_i ↔ Σ^p_i` definability, the `V^i → G_i` translation, witnessing,
   collapse and the conditional strict hierarchy.

## Scope

The collapse is proved for `i ≥ 2`: the fixed-width normal form used for the batch-truth argument
expresses `Σ^p_i` languages by a `Π^B_{i-1}` kernel through `Π^p_{i-1}`-definability, which needs
`i - 1 ≥ 1`. For `i ∈ {0, 1}` the statement `V = V^i ⇒ PH collapses` is still obtained (through
level `2`). Relativized (oracle) separations are not treated here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

namespace PHCollapse

/-! ## Section 1: Bounded Existential Closure and Collapse Propagation -/

/-- `Σ^p_{k+1}` is closed under polynomially bounded existential string quantification. -/
theorem inBM_SigmaP_exBounded {k : Nat} (d : Nat) {Q L : List Bool → Bool}
    (hQ : InBM_SigmaP (k + 1) Q)
    (hL : ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ (x.length + 2) ^ d ∧ Q (pairWord x w) = true) :
    InBM_SigmaP (k + 1) L := by
  have hdec : InBM_P (fun z : List Bool =>
      decide ((fstWord (sndWord z)).length ≤ ((fstWord z).length + 2) ^ d)) :=
    (inBM_P_iff_corePolyTimeFn _).mpr ((core_lenLe (core_fst_of core_snd)
      (core_polyPlusTwoUnary core_fst d)).of_eq fun z => by simp only [List.length_replicate])
  have hmap : InBM_FP (fun z => pairWord (fstWord z) (fstWord (sndWord z))) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_pair core_fst (core_fst_of core_snd))
  have hQ' := inBM_Alt_and (inBM_P_to_alt true (k + 1) hdec) (inBM_Alt_precomp hQ hmap)
  have ht : KarpLipton.UL (fun u => 2 * (u.length + 2) ^ d + 1) :=
    KarpLipton.ul_add (KarpLipton.ul_mul (KarpLipton.ul_const 2)
      (KarpLipton.ul_powTwo (KarpLipton.ul_len core_id) d)) (KarpLipton.ul_const 1)
  refine KarpLipton.inBM_Alt_congr_iff (inBM_SigmaP_exStr (k := k) ht hQ') fun x => ?_
  rw [hL x, List.any_eq_true]
  simp only [List.length_replicate, mem_allWordsOfLen_iff, fstWord_pairWord, sndWord_pairWord,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, -, hv, hq⟩
    exact ⟨fstWord v, hv, hq⟩
  · rintro ⟨w, hw, hq⟩
    refine ⟨BatchNormalForm.padW ((x.length + 2) ^ d) w, BatchNormalForm.padW_length _ _ hw, ?_, ?_⟩
    · rw [BatchNormalForm.fstWord_padW]
      exact hw
    · rw [BatchNormalForm.fstWord_padW]
      exact hq

/-- **Collapse propagation.** If `Π^p_{k+1} ⊆ Σ^p_{k+1}`, then every `Σ^p_m` language lies in
`Σ^p_{k+1}`. -/
theorem sigmaP_subset_of_piP_subset {k : Nat}
    (h : ∀ L : List Bool → Bool, InBM_PiP (k + 1) L → InBM_SigmaP (k + 1) L) :
    ∀ (m : Nat) (L : List Bool → Bool), InBM_SigmaP m L → InBM_SigmaP (k + 1) L := by
  intro m
  induction m with
  | zero =>
      intro L hL
      exact inBM_SigmaP_mono (Nat.zero_le _) hL
  | succ m ih =>
      intro L hL
      by_cases hm : m + 1 ≤ k + 1
      · exact inBM_SigmaP_mono hm hL
      · obtain ⟨degs, R, hR, hspec⟩ := hL
        let Q : List Bool → Bool := altQuantSatBool false m (fun j => degs j.succ) R
        have hQ : InBM_PiP m Q := ⟨fun j => degs j.succ, R, hR, fun z => altQuantSatBool_iff _ _ _ _ _⟩
        have hnQ : InBM_SigmaP (k + 1) (fun x => !Q x) :=
          ih _ ((inBM_SigmaP_compl_iff_inBM_PiP m Q).mpr hQ)
        have hQs : InBM_SigmaP (k + 1) Q := h Q ((inBM_SigmaP_compl_iff_inBM_PiP (k + 1) Q).mp hnQ)
        refine inBM_SigmaP_exBounded (degs 0) hQs fun x => ?_
        rw [hspec x]
        show (∃ w : List Bool, w.length ≤ (x.length + 2) ^ degs 0 ∧
          altQuantSat false m (fun j => degs j.succ) R (pairWord x w)) ↔ _
        refine exists_congr fun w => and_congr_right fun _ => ?_
        exact (altQuantSatBool_iff _ _ _ _ _).symm

/-- **Full collapse package.** If `Π^p_{k+1} ⊆ Σ^p_{k+1}`, then `PH ⊆ Σ^p_{k+1}`, every `Π^p_m`
language lies in `Σ^p_{k+1}`, and `Σ^p_{k+1} = Π^p_{k+1}`. -/
theorem ph_collapse_of_piP_subset {k : Nat}
    (h : ∀ L : List Bool → Bool, InBM_PiP (k + 1) L → InBM_SigmaP (k + 1) L) :
    (∀ L : List Bool → Bool, InBM_PH L → InBM_SigmaP (k + 1) L) ∧
      (∀ (m : Nat) (L : List Bool → Bool), InBM_PiP m L → InBM_SigmaP (k + 1) L) ∧
      (∀ L : List Bool → Bool, InBM_SigmaP (k + 1) L ↔ InBM_PiP (k + 1) L) := by
  have hS := sigmaP_subset_of_piP_subset h
  refine ⟨fun L ⟨m, hm⟩ => hS m L hm, fun m L hL => hS (m + 1) L (inBM_PiP_to_SigmaP_succ hL),
    fun L => ⟨fun hL => ?_, h L⟩⟩
  have hnn : InBM_PiP (k + 1) (fun x => !L x) :=
    (inBM_PiP_compl_iff_inBM_SigmaP (k + 1) L).mpr hL
  have hn : InBM_SigmaP (k + 1) (fun x => !L x) := h _ hnn
  exact (inBM_SigmaP_compl_iff_inBM_PiP (k + 1) L).mp hn

/-! ## Section 2: Conservativity Hypotheses and KPT Protocols -/

/-- `V^i = V^{i+1}` on `Σ^B_{i+1}` sentences: every `Σ^B_{i+1}` sentence provable in `V^{i+1}` is
provable in `V^i`. -/
def ViEqViSucc (i : Nat) : Prop :=
  ∀ φ : SOFormula, IsSigmaB (i + 1) φ = true → ViProof (i + 1) [] [] [φ] → Nonempty (ViProof i [] [] [φ])

/-- `V = V^i`: every sentence provable in `V = ⋃_j V^j` is provable in `V^i`. -/
def VEqVi (i : Nat) : Prop :=
  ∀ φ : SOFormula, VFullProof [] [] [φ] → Nonempty (ViProof i [] [] [φ])

/-- Iterated monotonicity `V^i ⊆ V^{i+d}`. -/
def vi_embeds_add {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} :
    (d : Nat) → ViProof i L Γ Δ → ViProof (i + d) L Γ Δ
  | 0, p => p
  | d + 1, p => vi_embeds_in_v_succ (vi_embeds_add d p)

/-- Monotonicity `V^i ⊆ V^j` for `i ≤ j`. -/
theorem vi_embeds_le {i j : Nat} (hij : i ≤ j) {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (p : ViProof i L Γ Δ) : Nonempty (ViProof j L Γ Δ) := by
  have e : i + (j - i) = j := by omega
  rw [← e]
  exact ⟨vi_embeds_add (j - i) p⟩

/-- **KPT protocols from conservativity.** If `V^{i+1}` is `Σ^B_{i+1}`-conservative over `V^i`
(`i ≥ 1`), then every valid batch layout with a `Π^B_{i-1}` kernel admits a KPT protocol winning
bare-word batch truth. -/
theorem kpt_of_viEqViSucc {i : Nat} (hi : 1 ≤ i) (hc : ViEqViSucc i) :
    ∀ B : BatchLayout, B.Valid → IsPiB (i - 1) B.ψ = true →
      ∃ r, ∃ P : SOKPTProtocol (i - 1) r,
        ∀ u₀, P.WinsDelta (i - 1) B.YVar B.lenY B.ZVar B.mLenN B.batchKernel u₀ := by
  intro B hV hψ
  have pf := B.vi_succ_proves_batchTruth hV hi hψ [] [] rfl
  obtain ⟨pf'⟩ := hc _ (B.batchTruth_isSigmaB hi hψ) pf
  obtain ⟨r, -, P, hP⟩ := (vi_sigmaB_succ_witnessing hi).2.2 B.YVar B.lenY B.ZVar B.mLenN
    B.batchKernel (B.batchKernel_isDeltaB hi hψ) pf'
  exact ⟨r, P, hP⟩

/-- `V = V^i` implies `V^{j+1} = V^j` for every `j ≥ i`. -/
theorem viEqViSucc_of_vEqVi {i j : Nat} (hij : i ≤ j) (hc : VEqVi i) : ViEqViSucc j := by
  intro φ _ pf
  obtain ⟨p⟩ := hc φ ⟨j + 1, pf⟩
  exact vi_embeds_le hij p

/-! ## Section 3: Main Collapse and Separation Theorems -/

/-- **KPT collapse (`i ≥ 2`).** If `V^i = V^{i+1}` on `Σ^B_{i+1}` sentences, then
`Π^p_{i+1} ⊆ Σ^p_{i+1}`, `Σ^p_{i+1} = Π^p_{i+1}`, and the Polynomial Hierarchy collapses to
`Σ^p_{i+1}`. -/
theorem vi_eq_v_succ_implies_ph_collapse {i : Nat} (hi : 2 ≤ i) (hc : ViEqViSucc i) :
    (∀ L : List Bool → Bool, InBM_PiP (i + 1) L → InBM_SigmaP (i + 1) L) ∧
      (∀ L : List Bool → Bool, InBM_SigmaP (i + 1) L ↔ InBM_PiP (i + 1) L) ∧
      (∀ L : List Bool → Bool, InBM_PH L → InBM_SigmaP (i + 1) L) := by
  have hsub : ∀ L : List Bool → Bool, InBM_PiP (i + 1) L → InBM_SigmaP (i + 1) L :=
    fun L hL => KarpLipton.piP_succ_subset_sigmaP_succ hi (kpt_of_viEqViSucc (by omega) hc) hL
  obtain ⟨hPH, -, hEq⟩ := ph_collapse_of_piP_subset hsub
  exact ⟨hsub, hEq, hPH⟩

/-- **`V = V^i` collapses `PH`.** For every `i`, if `V = V^i` then `PH ⊆ Σ^p_{max i 2 + 1}`. -/
theorem vFull_eq_vi_implies_ph_collapse {i : Nat} (hc : VEqVi i) :
    ∀ L : List Bool → Bool, InBM_PH L → InBM_SigmaP (max i 2 + 1) L :=
  (vi_eq_v_succ_implies_ph_collapse (le_max_right i 2)
    (viEqViSucc_of_vEqVi (le_max_left i 2) hc)).2.2

/-- **Contrapositive strict hierarchy.** If `PH` does not collapse to any finite level, then for
every `i ≥ 2` some `Σ^B_{i+1}` sentence is provable in `V^{i+1}` but not in `V^i`, and `V` differs
from every `V^i`. -/
theorem ph_proper_implies_vi_strict_hierarchy
    (hPH : ¬ ∃ k : Nat, ∀ L : List Bool → Bool, InBM_PH L → InBM_SigmaP k L) :
    (∀ i : Nat, 2 ≤ i → ∃ φ : SOFormula, IsSigmaB (i + 1) φ = true ∧
        Nonempty (ViProof (i + 1) [] [] [φ]) ∧ IsEmpty (ViProof i [] [] [φ])) ∧
      (∀ i : Nat, ¬ VEqVi i) := by
  refine ⟨fun i hi => ?_, fun i hc => hPH ⟨_, vFull_eq_vi_implies_ph_collapse hc⟩⟩
  by_contra hne
  apply hPH
  refine ⟨i + 1, (vi_eq_v_succ_implies_ph_collapse hi fun φ hφ pf => ?_).2.2⟩
  by_contra hno
  exact hne ⟨φ, hφ, ⟨pf⟩, not_nonempty_iff.mp hno⟩

/-- Strictness of `V^i ⊊ V^{i+1}` for `i ≥ 2` follows from `Σ^p_{i+1} ≠ Π^p_{i+1}`. -/
theorem sigmaP_ne_piP_implies_vi_ne_v_succ {i : Nat} (hi : 2 ≤ i)
    (hne : ∃ L : List Bool → Bool, InBM_PiP (i + 1) L ∧ ¬ InBM_SigmaP (i + 1) L) : ¬ ViEqViSucc i := by
  intro hc
  obtain ⟨L, hL, hnL⟩ := hne
  exact hnL ((vi_eq_v_succ_implies_ph_collapse hi hc).1 L hL)

/-! ## Section 4: Grand Atlas -/

/-- **Grand atlas for `V^i`, `G_i` and `PH`.**
1. Soundness of every `V^i` derivation in the standard two-sorted model.
2. Monotonicity `V^i ⊆ V^{i+1}`.
3. Exact definability `Σ^B_i ↔ Σ^p_i` and `Π^B_i ↔ Π^p_i` (`i ≥ 1`).
4. Polynomial-size `G_i` translations of `V^i` proofs (`i ≥ 1`).
5. `FP^{Σ^p_{i-1}}` witnessing of `V^i`-provable `Σ^B_i` sentences (`i ≥ 1`).
6. `V^i = V^{i+1} ⇒ PH ⊆ Σ^p_{i+1}` (`i ≥ 2`) and `V = V^i ⇒ PH ⊆ Σ^p_{max i 2 + 1}`.
7. If `PH` is infinite, then `V^i ⊊ V^{i+1}` for every `i ≥ 2`. -/
theorem second_order_vi_gi_ph_grand_atlas :
    (∀ {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (_ : ViProof i L Γ Δ)
        (ρ : Nat → Nat) (σ : Nat → Word), satSOSequent ρ σ L Γ Δ) ∧
      (∀ {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula},
        ViProof i L Γ Δ → Nonempty (ViProof (i + 1) L Γ Δ)) ∧
      (∀ i : Nat, 1 ≤ i → ∀ L : Word → Bool,
        (SigmaBiDefinable i L ↔ InBM_SigmaP i L) ∧ (PiBiDefinable i L ↔ InBM_PiP i L)) ∧
      (∀ {i : Nat}, 1 ≤ i → ∀ {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula},
        AllSigmaOrPiB i Γ = true → AllSigmaOrPiB i Δ = true → ViProof i L Γ Δ →
        ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ Lenv : Nat → Nat), ValidLenEnv L ρ Lenv →
          ∃ p : PNP.QuantifiedFregeG.GDAGProof i (Γ.map (translateSOForm ρ Lenv))
              (Δ.map (translateSOForm ρ Lenv)),
            ∀ B : Nat, 2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, Lenv X ≤ B) →
              PNP.QuantifiedFregeG.gDagSize p ≤ C * B ^ E) ∧
      (∀ {i : Nat}, 1 ≤ i → ∀ (Y : Nat) (t : NumTerm) (ψ : SOFormula), IsSigmaB i ψ = true →
        ViProof i [] [] [.exStr Y t ψ] →
        ∃ f : Word → Word, InBM_FP_SigmaP (i - 1) f ∧
          ∀ u : Word, (f u).length = t.eval (numEnvOf u) (strEnvOf u) ∧
            satSO (numEnvOf u) (updateEnv (strEnvOf u) Y (f u)) ψ) ∧
      (∀ i : Nat, 2 ≤ i → ViEqViSucc i → ∀ L : List Bool → Bool, InBM_PH L → InBM_SigmaP (i + 1) L) ∧
      (∀ i : Nat, VEqVi i → ∀ L : List Bool → Bool, InBM_PH L → InBM_SigmaP (max i 2 + 1) L) ∧
      ((¬ ∃ k : Nat, ∀ L : List Bool → Bool, InBM_PH L → InBM_SigmaP k L) →
        ∀ i : Nat, 2 ≤ i → ¬ ViEqViSucc i) :=
  ⟨fun π ρ σ => viProof_sound π ρ σ,
   fun p => ⟨vi_embeds_in_v_succ p⟩,
   fun _ hi L => ⟨sigmaBi_iff_inBM_SigmaP hi L, piBi_iff_inBM_PiP hi L⟩,
   fun hi _ _ _ hΓ hΔ π => vi_proof_translates_to_poly_gi hi hΓ hΔ π,
   fun hi Y t ψ hψ pf => (vi_sigmaB_succ_witnessing hi).1 Y t ψ hψ pf,
   fun _ hi hc => (vi_eq_v_succ_implies_ph_collapse hi hc).2.2,
   fun _ hc => vFull_eq_vi_implies_ph_collapse hc,
   fun hPH i hi hc => hPH ⟨i + 1, (vi_eq_v_succ_implies_ph_collapse hi hc).2.2⟩⟩

end PHCollapse

end PNP.SecondOrderPHHierarchy
