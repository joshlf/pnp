import PNP.ViPHKPTSemantics

/-!
# Fixed-Length `Π^B_{i-1}` Normal Form for `Σ^p_i` Languages

For `i ≥ 2`, every `Σ^p_i` language `R` admits a batch layout `B` (a `Π^B_{i-1}` kernel `ψ(x, w)`
with a fixed polynomial witness length `M(|x|)`) such that `R z ↔ ∃ w, |w| = M(|z|) ∧ ψ(z, w)`.
Variable-length witnesses `|w| ≤ b` are padded to the exact length `2b + 1` through the
self-delimiting pairing `padW b w = pairWord w 0^{2(b - |w|)}`, decoded by `fstWord`.

## Sections
1. Polynomial length terms (`powT`, `padLenT`) and the padding code (`padW`).
2. The normal-form theorem `sigmaP_batch_normal_form`.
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

namespace BatchNormalForm

/-! ## Section 1: Length Terms and Padding -/

/-- The term `(len 0 + 2)^d`. -/
def powT : Nat → NumTerm
  | 0 => .one
  | d + 1 => .mul (powT d) (.add (.len 0) (.add .one .one))

/-- Evaluation of the power term `powT d`. -/
theorem powT_eval (ρ L : Nat → Nat) : ∀ d : Nat, (powT d).evalLen ρ L = (L 0 + 2) ^ d
  | 0 => rfl
  | d + 1 => by
      simp only [powT, NumTerm.evalLen, powT_eval ρ L d, Nat.pow_succ]

/-- The power term has no numeric variables. -/
theorem powT_closed : ∀ (d v : Nat), numHasNumVar v (powT d) = false
  | 0, _ => rfl
  | d + 1, v => by simp [powT, numHasNumVar, powT_closed d v]

/-- The power term only mentions the length of string variable `0`. -/
theorem powT_str : ∀ (d U : Nat), U ≠ 0 → (powT d).hasStrVar U = false
  | 0, _, _ => rfl
  | d + 1, U, hU => by simp [powT, NumTerm.hasStrVar, powT_str d U hU, Ne.symm hU]

/-- Padded witness length term `2 (len 0 + 2)^d + 1`. -/
def padLenT (d : Nat) : NumTerm := .add (.add (powT d) (powT d)) .one

/-- Evaluation of the padded-length term. -/
theorem padLenT_eval (ρ L : Nat → Nat) (d : Nat) :
    (padLenT d).evalLen ρ L = 2 * (L 0 + 2) ^ d + 1 := by
  simp only [padLenT, NumTerm.evalLen, powT_eval]; ring

/-- Padding code: `padW b w = pairWord w 0^{2(b - |w|)}` (length `2b + 1` when `|w| ≤ b`). -/
def padW (b : Nat) (w : List Bool) : List Bool :=
  pairWord w (List.replicate (2 * (b - w.length)) false)

/-- Length of a padded word. -/
theorem padW_length (b : Nat) (w : List Bool) (hw : w.length ≤ b) :
    (padW b w).length = 2 * b + 1 := by
  simp only [padW, pairWord_length, List.length_replicate]; omega

/-- The first component of a padded word is the original word. -/
theorem fstWord_padW (b : Nat) (w : List Bool) : fstWord (padW b w) = w := by
  simp [padW]

/-- The first component of a word is at most half as long. -/
theorem two_fstWord_le (z : List Bool) : 2 * (fstWord z).length ≤ z.length := by
  unfold fstWord unpairWord
  rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
  · simp
  · have hz := SATCertificate.parseUnary_sound hp
    dsimp only
    split_ifs with hle
    · simp only [Option.getD_some, List.length_take]
      have : z.length = n + 1 + rest.length := by
        rw [hz, List.length_append, SATCertificate.unary_length]
      omega
    · simp

/-! ## Section 2: The Normal Form -/

/-- **Fixed-length normal form.** For `i ≥ 2`, every `Σ^p_i` language is the set of members of a
valid batch layout with a `Π^B_{i-1}` kernel. -/
theorem sigmaP_batch_normal_form {i : Nat} (hi : 2 ≤ i) {R : List Bool → Bool}
    (hR : InBM_SigmaP i R) :
    ∃ B : BatchLayout, B.Valid ∧ IsPiB (i - 1) B.ψ = true ∧
      (∃ d, ∀ n, B.mVal n = 2 * (n + 2) ^ d + 1) ∧
      ∀ z, R z = true ↔ B.IsMember z.length z := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  rcases hR with ⟨degs, Rp, hRp, hspec⟩
  let Q : List Bool → Bool := fun y => altQuantSatBool false (k + 1) (fun j => degs j.succ) Rp y
  have hQ : InBM_PiP (k + 1) Q :=
    ⟨fun j => degs j.succ, Rp, hRp, fun y => altQuantSatBool_iff _ _ _ _ _⟩
  let dec : List Bool → List Bool := fun y => pairWord (fstWord y) (fstWord (sndWord y))
  have hdec : CorePolyTimeFn dec := core_pair core_fst (core_fst_of core_snd)
  have hQ' : InBM_PiP (k + 1) (fun y => Q (dec y)) :=
    inBM_Alt_precomp hQ ((corePolyTimeFn_iff_bmPolyTimeFn dec).mp hdec)
  obtain ⟨χ, hχ, hχspec⟩ := (piBi_iff_inBM_PiP (by omega) _).mpr hQ'
  let V := χ.maxStrVar + 2
  let ψ : SOFormula := (χ.renameStr 1 V).substStr 0 (pairWordStrDef 0 1)
  let B : BatchLayout := ⟨ψ, padLenT (degs 0)⟩
  have hV : B.Valid := ⟨fun v => by simp [B, padLenT, numHasNumVar, powT_closed],
    fun U hU => by simp [B, padLenT, NumTerm.hasStrVar, powT_str _ U hU]⟩
  have hmVal : ∀ n, B.mVal n = 2 * (n + 2) ^ (degs 0) + 1 := fun n => by
    simp only [BatchLayout.mVal, B, padLenT_eval]
  have hphi : ∀ z v, B.phiψ z v ↔ Q (dec (pairWord z v)) = true := by
    intro z v
    have hVb : χ.hasBoundStrVar V = false :=
      SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ (by omega))
    simp only [BatchLayout.phiψ, B, ψ]
    rw [satSO_substStr, pairWordStrDef_eval, satSO_renameStr 1 V _ _ _ (Or.inr hVb)]
    have henv : updateEnv (updateEnv (updateEnv (updateEnv (fun _ => ([] : List Bool)) 0 z) 1 v) 0
        (pairWord (updateEnv (updateEnv (fun _ => ([] : List Bool)) 0 z) 1 v 0)
          (updateEnv (updateEnv (fun _ => ([] : List Bool)) 0 z) 1 v 1))) 1
        (updateEnv (updateEnv (updateEnv (fun _ => ([] : List Bool)) 0 z) 1 v) 0
          (pairWord (updateEnv (updateEnv (fun _ => ([] : List Bool)) 0 z) 1 v 0)
            (updateEnv (updateEnv (fun _ => ([] : List Bool)) 0 z) 1 v 1)) V) =
        singleStr (pairWord z v) := by
      funext X
      have hV0 : V ≠ 0 := by omega
      have hV1 : V ≠ 1 := by omega
      by_cases h1 : X = 1
      · subst h1; simp [updateEnv, singleStr, hV0, hV1]
      · by_cases h0 : X = 0
        · subst h0; simp [updateEnv, singleStr]
        · simp [updateEnv, singleStr, h0, h1]
    rw [henv, ← hχspec]
  refine ⟨B, hV, by simp [B, ψ, hχ], ⟨degs 0, hmVal⟩, fun z => ?_⟩
  rw [hspec z]
  simp only [altQuantSat, BatchLayout.IsMember, hmVal, hphi]
  constructor
  · rintro ⟨w, hw, hQw⟩
    refine ⟨padW ((z.length + 2) ^ degs 0) w, padW_length _ _ hw, ?_⟩
    simp only [Q, dec, fstWord_pairWord, sndWord_pairWord, fstWord_padW]
    exact (altQuantSatBool_iff _ _ _ _ _).mpr hQw
  · rintro ⟨v, hv, hQv⟩
    refine ⟨fstWord v, ?_, ?_⟩
    · have := two_fstWord_le v
      omega
    · simp only [Q, dec, fstWord_pairWord, sndWord_pairWord] at hQv
      exact (altQuantSatBool_iff _ _ _ _ _).mp hQv

end BatchNormalForm

end PNP.SecondOrderPHHierarchy
