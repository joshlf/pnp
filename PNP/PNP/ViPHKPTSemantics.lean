import PNP.ViPHKPTCoveringGame

/-!
# Semantics of Batch Truth and the KPT-Protocol / Slot-Game Bridge

Evaluates the batch-truth kernel `BatchLayout.batchKernel` semantically on environments encoding a
batch of inputs, and transfers bare-word KPT winning (`SOKPTProtocol.WinsDelta`) to winning in the
abstract slot game of `ViPHKPTCoveringGame`.

## Sections
1. Semantic slices (`sliceX`, `sliceW`), the kernel predicate `phiψ`, and witness length `mVal`.
2. Semantic evaluation of the positive and negative arms and of `batchKernel`.
3. Batch encodings `encTuple` and their decoded environments.
4. Protocol moves, histories, and the transfer `winsDelta_game_wins`.
5. Existence of covering advice (`exists_covering_advice`) and its soundness (`covT_member`).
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

namespace BatchLayout

/-! ## Section 1: Slices and the Kernel Predicate -/

/-- Input slice `x_j` of length `n` from a packed batch word `P`. -/
def sliceX (P : List Bool) (n j : Nat) : List Bool :=
  (List.range n).map (fun b => OracleCircuit.lookup P (j * n + b))

/-- Witness slice `w_j` of length `M` from a table word `S` with `K` selector bits. -/
def sliceW (S : List Bool) (K M j : Nat) : List Bool :=
  (List.range M).map (fun b => OracleCircuit.lookup S (K + (j * M + b)))

/-- Kernel predicate `ψ(x, w)` on the canonical environment (string `0 ↦ x`, `1 ↦ w`). -/
def phiψ (B : BatchLayout) (x w : List Bool) : Prop :=
  satSO (fun _ => 0) (updateEnv (updateEnv (fun _ => []) 0 x) 1 w) B.ψ

/-- Witness length `M(n)` at input length `n`. -/
def mVal (B : BatchLayout) (n : Nat) : Nat := B.mLen0.evalLen (fun _ => 0) (fun _ => n)

private theorem evalLen_substStrLen_closed (v : Nat) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ x, numHasNumVar x t = false) → (∀ U, U ≠ 0 → t.hasStrVar U = false) →
      (t.substStrLen 0 (.var v)).evalLen ρ L = t.evalLen (fun _ => 0) (fun _ => ρ v)
  | .var x, hn, _ => by have := hn x; simp [numHasNumVar] at this
  | .zero, _, _ | .one, _, _ => rfl
  | .len Z, _, hs => by
      by_cases hZ : Z = 0
      · subst hZ; simp [NumTerm.substStrLen, NumTerm.evalLen]
      · have := hs Z hZ; simp [NumTerm.hasStrVar] at this
  | .add a b, hn, hs | .mul a b, hn, hs => by
      have hna : ∀ x, numHasNumVar x a = false := fun x => by
        have := hn x; simp only [numHasNumVar, Bool.or_eq_false_iff] at this; exact this.1
      have hnb : ∀ x, numHasNumVar x b = false := fun x => by
        have := hn x; simp only [numHasNumVar, Bool.or_eq_false_iff] at this; exact this.2
      have hsa : ∀ U, U ≠ 0 → a.hasStrVar U = false := fun U hU => by
        have := hs U hU; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at this; exact this.1
      have hsb : ∀ U, U ≠ 0 → b.hasStrVar U = false := fun U hU => by
        have := hs U hU; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at this; exact this.2
      simp only [NumTerm.substStrLen, NumTerm.evalLen,
        evalLen_substStrLen_closed v ρ L a hna hsa, evalLen_substStrLen_closed v ρ L b hnb hsb]

/-- The instantiated witness length evaluates to `mVal (ρ nVar)`. -/
theorem mLenN_eval (B : BatchLayout) (hV : B.Valid) (ρ : Nat → Nat) (σ : Nat → List Bool) :
    B.mLenN.eval ρ σ = B.mVal (ρ B.nVar) := by
  dsimp only [NumTerm.eval, mLenN, N, mVal]
  exact evalLen_substStrLen_closed B.nVar ρ _ B.mLen0 hV.mLen0_closed_num hV.mLen0_str_zero

/-! ## Section 2: Semantic Evaluation of the Kernel -/

private theorem phiψ_of_env (B : BatchLayout) (ρ : Nat → Nat)
    (σ : Nat → List Bool) (hρ : ∀ y, y ≤ B.ψ.maxNumVar → ρ y = 0)
    (hσ : ∀ X, 2 ≤ X → X ≤ B.ψ.maxStrVar → σ X = []) :
    satSO ρ σ B.ψ ↔ B.phiψ (σ 0) (σ 1) := by
  unfold phiψ
  rw [← evalSOBool_iff_satSO, ← evalSOBool_iff_satSO,
    evalSOBool_congr_num B.ψ ρ (fun _ => 0) σ (fun y hy => hρ y hy)]
  rw [evalSOBool_congr_freeStr B.ψ (fun _ => 0) σ
    (updateEnv (updateEnv (fun _ => []) 0 (σ 0)) 1 (σ 1)) (fun X hX => by
      have hle : X ≤ B.ψ.maxStrVar := by
        by_contra hgt
        have := SOFormula.hasFreeStrVar_false_of_hasStrVar_false _
          (SOFormula.hasStrVar_of_gt B.ψ (Nat.lt_of_not_le hgt) : B.ψ.hasStrVar X = false)
        rw [this] at hX
        exact Bool.false_ne_true hX
      rcases Nat.lt_or_ge X 2 with h2 | h2
      · rcases (by omega : X = 0 ∨ X = 1) with rfl | rfl
        · simp [updateEnv]
        · simp [updateEnv]
      · have h0 : X ≠ 0 := by omega
        have h1 : X ≠ 1 := by omega
        simp [updateEnv, h0, h1, hσ X h2 hle])]

private theorem xDef_eval (B : BatchLayout) (ρ : Nat → Nat) (σ : Nat → List Bool) (j : Nat) :
    (B.xDef (.var B.jVar)).eval (updateEnv ρ B.jVar j) σ = sliceX (σ B.BVar) (ρ B.nVar) j := by
  have hj0 : B.jVar ≠ 0 := by dsimp only [jVar]; omega
  have hn0 : B.nVar ≠ 0 := by dsimp only [nVar]; omega
  have hnj : B.nVar ≠ B.jVar := by dsimp only [jVar]; omega
  simp only [SigmaB0StrDef.eval, xDef, N, sliceX, NumTerm.eval, NumTerm.evalLen, satSigmaB0]
  rw [updateEnv_ne _ _ hnj]
  refine List.map_congr_left (fun b _ => ?_)
  simp [updateEnv, hj0, hn0, hnj, NumTerm.eval, NumTerm.evalLen]

private theorem wDef_eval (B : BatchLayout) (hV : B.Valid) (ρ : Nat → Nat) (σ : Nat → List Bool)
    (Y j : Nat) :
    (B.wDef Y (.var B.jVar)).eval (updateEnv ρ B.jVar j) σ =
      sliceW (σ Y) (ρ B.kVar) (B.mVal (ρ B.nVar)) j := by
  have hj0 : B.jVar ≠ 0 := by dsimp only [jVar]; omega
  have hk0 : B.kVar ≠ 0 := by dsimp only [kVar]; omega
  have hkj : B.kVar ≠ B.jVar := by dsimp only [kVar, jVar]; omega
  have hn0 : B.nVar ≠ 0 := by dsimp only [nVar]; omega
  have hnj : B.nVar ≠ B.jVar := by dsimp only [jVar]; omega
  have hM : ∀ ρ', B.mLenN.eval ρ' σ = B.mVal (ρ' B.nVar) := fun ρ' => B.mLenN_eval hV ρ' σ
  simp only [SigmaB0StrDef.eval, wDef, sliceW]
  rw [hM]
  simp only [updateEnv_ne _ _ hnj]
  refine List.map_congr_left (fun b _ => ?_)
  simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, K]
  have h1 := hM (updateEnv (updateEnv ρ B.jVar j) 0 b)
  simp only [NumTerm.eval] at h1
  rw [h1]
  simp [updateEnv, hj0, hk0, hkj, hn0, hnj]

/-- Semantics of the positive arm at slot `j`. -/
theorem posArm_sat (B : BatchLayout) (hV : B.Valid) (ρ : Nat → Nat)
    (σ : Nat → List Bool) (hρ : ∀ y, y ≤ B.ψ.maxNumVar → ρ y = 0)
    (hσ : ∀ X, 2 ≤ X → X ≤ B.ψ.maxStrVar → σ X = []) (j : Nat) :
    satSO (updateEnv ρ B.jVar j) σ B.posArm ↔
      B.phiψ (sliceX (σ B.BVar) (ρ B.nVar) j) (sliceW (σ B.YVar) (ρ B.kVar) (B.mVal (ρ B.nVar)) j) := by
  have hjψ : B.ψ.maxNumVar < B.jVar := by dsimp only [jVar, nVar]; omega
  have hB1 : B.BVar ≠ 1 := by dsimp only [BVar]; omega
  have hB0 : B.BVar ≠ 0 := by dsimp only [BVar]; omega
  dsimp only [posArm, posAt, ψAt]
  rw [satSO_substStr, satSO_substStr]
  rw [phiψ_of_env B _ _ (fun y hy => by
    rw [updateEnv_ne _ _ (by omega)]; exact hρ y hy) (fun X h2 hle => by
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]; exact hσ X h2 hle)]
  rw [updateEnv_same, updateEnv_ne _ _ (by omega : (1 : Nat) ≠ 0), updateEnv_same]
  rw [B.xDef_eval, updateEnv_ne _ _ hB1, B.wDef_eval hV]

/-- Semantics of the negative-arm body at slot `j`. -/
theorem negArm_sat (B : BatchLayout) (ρ : Nat → Nat) (σ : Nat → List Bool)
    (hρ : ∀ y, y ≤ B.ψ.maxNumVar → ρ y = 0)
    (hσ : ∀ X, 2 ≤ X → X ≤ B.ψ.maxStrVar → σ X = []) (j : Nat) :
    satSO (updateEnv ρ B.jVar j) σ B.negArmBody ↔
      B.phiψ (sliceX (σ B.BVar) (ρ B.nVar) j) (σ B.ZVar) := by
  have hjψ : B.ψ.maxNumVar < B.jVar := by dsimp only [jVar, nVar]; omega
  have hB1 : B.BVar ≠ 1 := by dsimp only [BVar]; omega
  have hYZ : B.YVar < B.ZVar := by dsimp only [ZVar]; omega
  have hZψ : (B.ψAt (.var B.jVar)).hasBoundStrVar B.ZVar = false :=
    SOFormula.hasBoundStrVar_false_of_hasStrVar_false _
      (SOFormula.hasStrVar_of_gt _ (by dsimp only [ZVar]; omega))
  dsimp only [negArmBody, negAt]
  rw [satSO_renameStr 1 B.ZVar _ _ _ (Or.inr hZψ)]
  dsimp only [ψAt]
  rw [satSO_substStr]
  rw [phiψ_of_env B _ _ (fun y hy => by
    rw [updateEnv_ne _ _ (by omega)]; exact hρ y hy) (fun X h2 hle => by
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]; exact hσ X h2 hle)]
  rw [updateEnv_same, updateEnv_ne _ _ (by omega : (1 : Nat) ≠ 0), updateEnv_same,
    B.xDef_eval, updateEnv_ne _ _ hB1]

/-- **Kernel semantics.** `batchKernel` holds iff every slot `j < K` is correctly decided: selected
slots carry valid witnesses, unselected slots are not witnessed by `Z`. -/
theorem batchKernel_sat (B : BatchLayout) (hV : B.Valid) (ρ : Nat → Nat)
    (σ : Nat → List Bool) (hρ : ∀ y, y ≤ B.ψ.maxNumVar → ρ y = 0)
    (hσ : ∀ X, 2 ≤ X → X ≤ B.ψ.maxStrVar → σ X = []) :
    satSO ρ σ B.batchKernel ↔ ∀ j < ρ B.kVar,
      (OracleCircuit.lookup (σ B.YVar) j = true →
        B.phiψ (sliceX (σ B.BVar) (ρ B.nVar) j)
          (sliceW (σ B.YVar) (ρ B.kVar) (B.mVal (ρ B.nVar)) j)) ∧
      (OracleCircuit.lookup (σ B.YVar) j = false →
        ¬ B.phiψ (sliceX (σ B.BVar) (ρ B.nVar) j) (σ B.ZVar)) := by
  simp only [batchKernel, satSO, satSigmaB0, NumTerm.eval, NumTerm.evalLen, K, updateEnv_same,
    Bool.not_eq_true']
  refine forall_congr' (fun j => imp_congr_right (fun _ => ?_))
  rw [B.posArm_sat hV ρ σ hρ hσ j, B.negArm_sat ρ σ hρ hσ j]

/-! ## Section 3: Batch Encodings -/

/-- Packed batch word: concatenation of the first `K` slot words. -/
def packT (K : Nat) (u : Nat → List Bool) : List Bool := (List.range K).flatMap u

/-- Length of a packed tuple of equal-length words. -/
theorem packT_length (n K : Nat) (u : Nat → List Bool) (hu : ∀ i < K, (u i).length = n) :
    (packT K u).length = K * n := by
  induction K with
  | zero => simp [packT]
  | succ K ih =>
      simp only [packT, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append] at ih ⊢
      rw [ih (fun i hi => hu i (by omega)), hu K (by omega)]
      ring

/-- Bit lookup in a packed tuple of equal-length words. -/
theorem lookup_packT (n K : Nat) (u : Nat → List Bool) (hu : ∀ i < K, (u i).length = n)
    (j b : Nat) (hj : j < K) (hb : b < n) :
    OracleCircuit.lookup (packT K u) (j * n + b) = OracleCircuit.lookup (u j) b := by
  induction K with
  | zero => omega
  | succ K ih =>
      have hlen := packT_length n K u (fun i hi => hu i (by omega))
      simp only [packT, List.range_succ, List.flatMap_append, List.flatMap_singleton] at hlen ⊢
      unfold OracleCircuit.lookup
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · have hidx : j * n + b < ((List.range K).flatMap u).length := by
          rw [hlen]
          calc j * n + b < j * n + n := by omega
            _ = (j + 1) * n := by ring
            _ ≤ K * n := Nat.mul_le_mul_right _ hj
        rw [List.getElem?_append_left hidx]
        exact ih (fun i hi => hu i (by omega)) hj
      · subst hj
        rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
        congr 2
        omega

/-- Slicing a packed tuple recovers its entries. -/
theorem sliceX_packT (n K : Nat) (u : Nat → List Bool) (hu : ∀ i < K, (u i).length = n)
    (j : Nat) (hj : j < K) : sliceX (packT K u) n j = u j := by
  unfold sliceX
  refine List.ext_getElem (by simp [hu j hj]) (fun b h1 h2 => ?_)
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  rw [lookup_packT n K u hu j b hj h1]
  simp [OracleCircuit.lookup, List.getElem?_eq_getElem h2]

/-- Environment word encoding a batch of `K` inputs of length `n` (numeric `nVar ↦ n`,
`kVar ↦ K`, string `BVar ↦ packT K u`, everything else `0` / empty). -/
def encTuple (B : BatchLayout) (n K : Nat) (u : Nat → List Bool) : List Bool :=
  encodeEnv B.kVar B.BVar (fun y => if y = B.nVar then n else if y = B.kVar then K else 0)
    (fun Y => if Y = B.BVar then packT K u else [])

/-- Numeric environment of an encoded tuple. -/
theorem encTuple_num (B : BatchLayout) (n K : Nat) (u : Nat → List Bool) :
    numEnvOf (B.encTuple n K u) B.nVar = n ∧ numEnvOf (B.encTuple n K u) B.kVar = K ∧
      ∀ y, y ≤ B.ψ.maxNumVar → numEnvOf (B.encTuple n K u) y = 0 := by
  have hnk : B.nVar ≠ B.kVar := by dsimp only [kVar]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [encTuple, numEnvOf_encodeEnv _ _ (by dsimp only [kVar]; omega)]; simp
  · rw [encTuple, numEnvOf_encodeEnv _ _ (le_refl _)]; simp [Ne.symm hnk]
  · intro y hy
    have h1 : y ≠ B.nVar := by dsimp only [nVar]; omega
    have h2 : y ≠ B.kVar := by dsimp only [kVar, nVar]; omega
    rw [encTuple, numEnvOf_encodeEnv _ _ (by dsimp only [kVar, nVar]; omega)]
    simp [h1, h2]

/-- String environment of an encoded tuple. -/
theorem encTuple_str (B : BatchLayout) (n K : Nat) (u : Nat → List Bool) :
    strEnvOf (B.encTuple n K u) B.BVar = packT K u := by
  rw [encTuple, strEnvOf_encodeEnv _ _ (le_refl _)]; simp

/-! ## Section 4: Protocol Moves and the Slot-Game Transfer -/

/-- Student move of `P` at round `k` on history `h`. -/
def moveAt {lvl : Nat} : {r : Nat} → SOKPTProtocol lvl r → Nat → List Bool → List Bool
  | _, .single f _, _, h => f h
  | _, .step f _ _, 0, h => f h
  | _, .step _ _ next, k + 1, h => moveAt next k h

/-- History word after Teacher replies `rs`, starting from `h`. -/
def histOf (h : List Bool) (rs : List (List Bool)) : List Bool := rs.foldl pairWord h

/-- KPT protocols have at least one round. -/
theorem protocol_rounds_pos {lvl : Nat} : ∀ {r : Nat}, SOKPTProtocol lvl r → 1 ≤ r
  | _, .single _ _ => Nat.le_refl _
  | _, .step _ _ _ => by omega

/-- Bare-word KPT winning implies that along every genuine (in the sense of `Cx`) reply history
of length `r - 1` the final Student move has no `Cx`-counterexample. -/
theorem winsDelta_aux_final {lvl : Nat} (Y : Nat) (t₁ : NumTerm) (Z : Nat) (t₂ : NumTerm)
    (ψk : SOFormula) (u₀ : List Bool) (Cx : List Bool → List Bool → Prop)
    (hCx : ∀ S W, Cx S W → W.length = t₂.eval (numEnvOf u₀) (updateEnv (strEnvOf u₀) Y S) ∧
      ¬ satSO (numEnvOf u₀) (updateEnv (updateEnv (strEnvOf u₀) Y S) Z W) ψk) :
    ∀ {r : Nat} (P : SOKPTProtocol lvl r) (h : List Bool),
      P.WinsDeltaAux lvl Y t₁ Z t₂ ψk u₀ h →
      ∀ rs : List (List Bool), rs.length + 1 = r →
        (∀ m (hm : m < rs.length), Cx (moveAt P m (histOf h (rs.take m))) (rs.get ⟨m, hm⟩)) →
        ∀ W, ¬ Cx (moveAt P rs.length (histOf h rs)) W
  | _, .single f _, h, hw, rs, hlen, _, W, hc => by
      have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrs
      obtain ⟨hl, hns⟩ := hCx _ _ hc
      exact hns (hw.2 W hl)
  | _, .step f _ next, h, hw, rs, hlen, hg, W, hc => by
      have hpos := protocol_rounds_pos next
      obtain ⟨W₀, rs', rfl⟩ : ∃ W₀ rs', rs = W₀ :: rs' := by
        cases rs with
        | nil => simp at hlen; omega
        | cons a l => exact ⟨a, l, rfl⟩
      have h0 := hg 0 (by simp)
      simp only [List.take_zero, histOf, List.foldl_nil, moveAt, List.get_eq_getElem,
        List.getElem_cons_zero] at h0
      obtain ⟨hl0, hns0⟩ := hCx _ _ h0
      have hnext := hw.2 W₀ hl0 hns0
      refine winsDelta_aux_final Y t₁ Z t₂ ψk u₀ Cx hCx next (pairWord h W₀) hnext rs'
        (by simp at hlen; omega) (fun m hm => ?_) W ?_
      · have := hg (m + 1) (by simp; omega)
        simpa [histOf, moveAt, List.take_succ_cons] using this
      · simpa [histOf, moveAt] using hc

/-- Slot game of a batch layout at input length `n` with `K` slots. -/
def game (B : BatchLayout) (n K : Nat) : KPTGame.SlotGame where
  D := K
  M := B.mVal n
  Φ := B.phiψ
  sel := fun S j => OracleCircuit.lookup S j
  wit := fun S j => sliceW S K (B.mVal n) j

/-- Student of the slot game induced by a KPT protocol on encoded batches. -/
def studOf (B : BatchLayout) {lvl r : Nat} (P : SOKPTProtocol lvl r) (n K : Nat)
    (u : Nat → List Bool) (rs : List (List Bool)) : List Bool :=
  moveAt P rs.length (histOf (B.encTuple n K u) rs)

/-- A slot-game counterexample is a KPT counterexample: a reply of the right length falsifying the kernel. -/
theorem game_cex_kpt (B : BatchLayout) (hV : B.Valid) (n K : Nat)
    (u : Nat → List Bool) (hu : ∀ i < K, (u i).length = n) (S W : List Bool)
    (hc : (B.game n K).Cex u S W) :
    W.length = B.mLenN.eval (numEnvOf (B.encTuple n K u))
        (updateEnv (strEnvOf (B.encTuple n K u)) B.YVar S) ∧
      ¬ satSO (numEnvOf (B.encTuple n K u))
        (updateEnv (updateEnv (strEnvOf (B.encTuple n K u)) B.YVar S) B.ZVar W) B.batchKernel := by
  obtain ⟨hn, hk, h0⟩ := B.encTuple_num n K u
  have hYZ : B.YVar ≠ B.ZVar := by dsimp only [ZVar]; omega
  have hBY : B.BVar ≠ B.YVar := by dsimp only [YVar]; omega
  have hBZ : B.BVar ≠ B.ZVar := by dsimp only [ZVar, YVar]; omega
  obtain ⟨hlen, j, hj, hcj⟩ := hc
  refine ⟨by rw [B.mLenN_eval hV, hn]; exact hlen, fun hsat => ?_⟩
  have hσ0 : ∀ X, 2 ≤ X → X ≤ B.ψ.maxStrVar →
      updateEnv (updateEnv (strEnvOf (B.encTuple n K u)) B.YVar S) B.ZVar W X = [] := by
    intro X h2 hle
    have hXB : X < B.BVar := by dsimp only [BVar]; omega
    rw [updateEnv_ne _ _ (by dsimp only [ZVar, YVar] at *; omega),
      updateEnv_ne _ _ (by dsimp only [YVar] at *; omega), encTuple,
      strEnvOf_encodeEnv _ _ (Nat.le_of_lt hXB)]
    simp [Nat.ne_of_lt hXB]
  rw [B.batchKernel_sat hV _ _ h0 hσ0] at hsat
  simp only [updateEnv_same, updateEnv_ne _ _ hYZ, updateEnv_ne _ _ hBY, updateEnv_ne _ _ hBZ,
    B.encTuple_str, hn, hk] at hsat
  have hx := sliceX_packT n K u hu j hj
  have := hsat j hj
  rw [hx] at this
  rcases hcj with ⟨hs, hΦ⟩ | ⟨hs, hΦ⟩
  · exact hΦ (this.1 hs)
  · exact this.2 hs hΦ

/-- **Protocol-to-game transfer.** A KPT protocol winning bare-word batch truth on every encoded
environment wins the slot game on every batch of inputs of length `n`. -/
theorem winsDelta_game_wins (B : BatchLayout) (hV : B.Valid) {lvl r : Nat}
    (P : SOKPTProtocol lvl r) (n K : Nat)
    (hP : ∀ u₀, P.WinsDelta lvl B.YVar B.lenY B.ZVar B.mLenN B.batchKernel u₀)
    (u : Nat → List Bool) (hu : ∀ i < K, (u i).length = n) :
    (B.game n K).Wins r (B.studOf P n K u) u := by
  intro rs hlen hgen W hc
  exact winsDelta_aux_final B.YVar B.lenY B.ZVar B.mLenN B.batchKernel (B.encTuple n K u)
    ((B.game n K).Cex u) (fun S W h => B.game_cex_kpt hV n K u hu S W h) P _ (hP _) rs hlen
    (fun m hm => by
      have h := hgen m hm
      simp only [studOf, List.length_take, Nat.min_eq_left (Nat.le_of_lt hm)] at h
      exact h) W hc

/-! ## Section 5: Existence of Covering Advice -/

/-- Members of length `n`: inputs admitting a witness of length `mVal n`. -/
def IsMember (B : BatchLayout) (n : Nat) (x : List Bool) : Prop :=
  ∃ w, w.length = B.mVal n ∧ B.phiψ x w

private theorem allWordsOfLen_length : ∀ m : Nat, (allWordsOfLen m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by
      simp only [allWordsOfLen, List.length_append, List.length_map, allWordsOfLen_length m]
      ring

open Classical in
/-- Chosen witness for a member (empty word otherwise). -/
noncomputable def wsOf (B : BatchLayout) (n : Nat) (x : List Bool) : List Bool :=
  if h : B.IsMember n x then Classical.choose h else []

/-- The chosen witness of a member has the exact witness length and satisfies the kernel. -/
theorem wsOf_spec (B : BatchLayout) (n : Nat) (x : List Bool) (h : B.IsMember n x) :
    (B.wsOf n x).length = B.mVal n ∧ B.phiψ x (B.wsOf n x) := by
  unfold wsOf
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

open Classical in
/-- **Covering advice.** For every input length `n`, at most `r (n + 1)` contexts (tuples of
members of length `n`) cover every member of length `n` in the slot game of `B`. -/
theorem exists_covering_advice (B : BatchLayout) (hV : B.Valid)
    {lvl r : Nat} (P : SOKPTProtocol lvl r)
    (hP : ∀ u₀, P.WinsDelta lvl B.YVar B.lenY B.ZVar B.mLenN B.batchKernel u₀) (n : Nat) :
    ∃ ctxs : List ((Fin r → List Bool) × Fin r), ctxs.length ≤ r * (n + 1) ∧
      (∀ c ∈ ctxs, ∀ j, (c.1 j).length = n ∧ B.IsMember n (c.1 j)) ∧
      ∀ x, x.length = n → B.IsMember n x →
        ∃ c ∈ ctxs, (B.game n r).covT r (B.studOf P n r) (B.wsOf n) c.1 c.2 x := by
  have hr := protocol_rounds_pos P
  set G := B.game n r with hG
  have hGD : G.D = r := rfl
  set M₀ := (allWordsOfLen n).toFinset.filter (fun x => B.IsMember n x) with hM₀
  have hmem : ∀ x ∈ M₀, x.length = n ∧ B.IsMember n x := by
    intro x hx
    rw [hM₀, Finset.mem_filter, List.mem_toFinset, mem_allWordsOfLen_iff] at hx
    exact hx
  have hok : G.MemberOK M₀ (B.wsOf n) := by
    intro x hx
    obtain ⟨hl, hmx⟩ := hmem x hx
    obtain ⟨h1, h2⟩ := B.wsOf_spec n x hmx
    exact ⟨h2, h1⟩
  have hwin : ∀ t : Fin G.D → List Bool, (∀ j, t j ∈ M₀) →
      G.Wins r (B.studOf P n r (KPTGame.SlotGame.toU t)) (KPTGame.SlotGame.toU t) := by
    intro t ht
    refine B.winsDelta_game_wins hV P n r hP _ (fun i hi => ?_)
    have hi' : i < G.D := hi
    have : KPTGame.SlotGame.toU t i = t ⟨i, hi⟩ := by simp [KPTGame.SlotGame.toU, hi']
    rw [this]
    exact (hmem _ (ht _)).1
  have hcard : M₀.card < 2 ^ (n + 1) := by
    have h1 : M₀.card ≤ (allWordsOfLen n).toFinset.card := Finset.card_filter_le _ _
    have h2 := List.toFinset_card_le (allWordsOfLen n)
    rw [allWordsOfLen_length] at h2
    have h3 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  obtain ⟨ctxs, hlen, hent, hcov⟩ :=
    G.cover_all r hr (le_refl _) (B.studOf P n r) M₀ hwin (B.wsOf n) hok (n + 1) hcard
  refine ⟨ctxs, hlen, fun c hc j => hmem _ (hent c hc j), fun x hx hmx => ?_⟩
  have hxM : x ∈ M₀ := by
    rw [hM₀, Finset.mem_filter, List.mem_toFinset, mem_allWordsOfLen_iff]
    exact ⟨hx, hmx⟩
  exact hcov x hxM

/-- Coverage in the batch slot game is sound: covered inputs are members. -/
theorem covT_member (B : BatchLayout) {lvl r : Nat} (P : SOKPTProtocol lvl r) (n : Nat)
    (ws : List Bool → List Bool) (t : Fin r → List Bool) (p : Fin r) (x : List Bool)
    (h : (B.game n r).covT r (B.studOf P n r) ws t p x) : B.IsMember n x := by
  obtain ⟨k, -, -, hΦ⟩ := h
  exact ⟨_, by simp [game, sliceW], hΦ⟩

end BatchLayout

end PNP.SecondOrderPHHierarchy
