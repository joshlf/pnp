import PNP.VTC0PKTReflectionProof
import PNP.VTC0ToTC0FregeTranslation

/-!
# `VTC⁰` Bounded-Depth Soundness for `PKT` (`VTC⁰ ⊢ RFN_d(PKT)`) — Step Soundness & Reflection

Completes the internal bounded-arithmetic reflection proof for `PKT` (`TC⁰`-Frege) inside `VTC⁰`:
1. **`NUMONES` & `thGe` algebra**: unconditional step cases, all-false slice invariance, 4-term
   rearrangement, overflow-free addition, slice transfer (`v0_thGe_transfer_of_sums`,
   `v0_thGe_congr_eq_slice`), zero-threshold (`v0_thGe_of_thK_zero`), and empty-witness
   contradiction (`v0_thGe_empty_contra`).
2. **Depth-stratified semantics**: `v0_semAtLevel_zero`, `v0_semAtLevel_succ`, and
   `vtc0_build_semAtLevel` constructing `sVal ℓ`, `sCE ℓ`, `sCnt ℓ` across `0 ≤ ℓ ≤ d`.
3. **Line-by-line sequent soundness & reflection**: `v0_pkt_step_sound` covering all 16 rules of
   `pktStepValidAt` (`0..15`) and `vtc0_proves_pkt_reflection`.
4. **`VTC⁰`-reflection p-simulation certificate**: `VTC0ReflectionCert`,
   `vtc0_rfn_implies_pkt_p_simulates`, and `tc0_frege_self_reflection`.
-/

namespace PNP.VTC0PKTReflection

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.TC0Frege
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.VTC0ToTC0FregeTranslation

-- Bounded subset / membership discharger for `V0ExtProof` (avoids metavariable loops).
local macro "v0lhs1" : tactic => `(tactic| (first | exact v0mem_nil | refine v0mem_cons ?_ ?_))
local macro "v0lhs8" : tactic => `(tactic| (
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1))
local macro "v0step1" : tactic => `(tactic| (first | with_reducible_and_instances exact v0InHead | apply v0InTail))
local macro "v0step8" : tactic => `(tactic| (
  all_goals try v0step1; all_goals try v0step1; all_goals try v0step1; all_goals try v0step1
  all_goals try v0step1; all_goals try v0step1; all_goals try v0step1; all_goals try v0step1))
local macro "v0r" : tactic => `(tactic| (
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp, PropSchema.xorS,
    PropSchema.majS, v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, majForm, mem2D, mem3D,
    rowBV_bitAt, zeroBV_bitAt, oneBV_bitAt, negBV_bitAt, binSumBV_bitAt]
  try v0lhs8
  try v0lhs8
  try v0lhs8
  try v0lhs8
  try v0step8
  try v0step8
  try v0step8
  try v0step8))

/-! ### Part 1: `NUMONES` Step Cases, Slice Invariance, and Threshold Algebra -/

/-- Variable-absence lemma when `t.maxVar < x`. -/
private theorem numTermHasVar_of_maxVar_lt (x : Nat) (t : NumTerm) (ht : t.maxVar < x) :
    numTermHasVar x t = false := by
  induction t with
  | var y =>
      dsimp only [numTermHasVar, NumTerm.maxVar] at ht ⊢
      exact decide_eq_false (by omega)
  | zero | one | len _ => rfl
  | add a b iha ihb | mul a b iha ihb =>
      dsimp only [NumTerm.maxVar] at ht
      dsimp only [numTermHasVar]
      rw [iha (by omega), ihb (by omega)]; rfl

private theorem maxVar_iff (p q : SigmaB0Form) :
    (p.iff q).maxVar = max p.maxVar q.maxVar := by
  dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar]; omega

private theorem maxVar_imp (p q : SigmaB0Form) :
    (p.imp q).maxVar = max p.maxVar q.maxVar := by
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar]

private theorem maxVar_xorForm (p q : SigmaB0Form) :
    (p.xorForm q).maxVar = max p.maxVar q.maxVar := by
  dsimp only [SigmaB0Form.xorForm, SigmaB0Form.maxVar]; omega

private theorem maxVar_binEqForm_rowBV (U : Nat) (a b w : NumTerm) :
    (binEqForm (rowBV U a w) (rowBV U b w) w).maxVar ≤
      max (max a.maxVar b.maxVar) w.maxVar + 1 := by
  dsimp only [binEqForm]
  dsimp only [SigmaB0Form.maxVar]
  rw [maxVar_iff]
  dsimp only [rowBV, BitVecForm.boundVar, BitVecForm.bitAt, SigmaB0Form.maxVar, NumTerm.maxVar]
  omega

private theorem le_maxVar_binSuccForm_rowBV (U : Nat) (a b w : NumTerm) :
    max (max a.maxVar b.maxVar) w.maxVar + 2 ≤
      (binSuccForm (rowBV U a w) (rowBV U b w) w).maxVar := by
  dsimp only [binSuccForm]
  dsimp only [SigmaB0Form.maxVar]
  rw [maxVar_iff, maxVar_xorForm]
  dsimp only [rowBV, BitVecForm.boundVar, BitVecForm.bitAt, SigmaB0Form.maxVar, NumTerm.maxVar]
  omega

private theorem evalSub_agree_le {M : Nat} {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (h : ∀ y ≤ M, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (t : NumTerm) (ht : t.maxVar ≤ M) (ρ L : Nat → Nat) (hC : satArithList C ρ L) :
    evalSub s₁ ρ L t = evalSub s₂ ρ L t := by
  induction t with
  | zero | one | len _ => rfl
  | var y => exact h y ht ρ L hC
  | add a b iha ihb =>
      dsimp only [NumTerm.maxVar] at ht
      change evalSub s₁ ρ L a + evalSub s₁ ρ L b = evalSub s₂ ρ L a + evalSub s₂ ρ L b
      rw [iha (by omega), ihb (by omega)]
  | mul a b iha ihb =>
      dsimp only [NumTerm.maxVar] at ht
      change evalSub s₁ ρ L a * evalSub s₁ ρ L b = evalSub s₂ ρ L a * evalSub s₂ ρ L b
      rw [iha (by omega), ihb (by omega)]

private def v0_binEq_of_bitAgree (A B : BitVecForm) (wTerm : NumTerm) (Γ Δ : List SigmaB0Form)
    (h : ∀ q : Nat,
      max (max A.boundVar B.boundVar) (max wTerm.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < q →
      SameArithShapeEnv [] NumTerm.var NumTerm.var (A.bitAt (.var q)) (B.bitAt (.var q))) :
    V0ExtProof Γ (binEqForm A B wTerm :: Δ) :=
  v0_binEq_intro A B wTerm Γ Δ fun q hq =>
    let pair := v0ShapeEqCond [] (fun _ hmem => nomatch hmem)
      (A.bitAt (.var q)) (B.bitAt (.var q)) (h q hq)
    .andR ((A.bitAt (.var q)).imp (B.bitAt (.var q))) ((B.bitAt (.var q)).imp (A.bitAt (.var q)))
      (v0ImpR _ _ (v0W pair.1 (by v0r) (by v0r)))
      (v0ImpR _ _ (v0W pair.2 (by v0r) (by v0r)))

/-- Structural `SameArithShapeEnv` invariance for `binSuccForm` on `rowBV` indices with explicit binders. -/
private theorem sameShape_binSucc_rowBV (U : Nat) (wTerm : NumTerm)
    {s₁ s₂ : Nat → NumTerm} {a₁ a₂ b₁ b₂ : NumTerm}
    (hw : ∀ ρ L, evalSub s₁ ρ L wTerm = evalSub s₂ ρ L wTerm)
    (hk1 : ∀ sk ρ L,
      let k₁ := max (max (rowBV U a₁ wTerm).boundVar (rowBV U b₁ wTerm).boundVar) wTerm.maxVar + 1
      let k₂ := max (max (rowBV U a₂ wTerm).boundVar (rowBV U b₂ wTerm).boundVar) wTerm.maxVar + 1
      evalSub (updateEnv s₁ k₁ sk) ρ L wTerm = evalSub (updateEnv s₂ k₂ sk) ρ L wTerm ∧
      evalSub (updateEnv s₁ k₁ sk) ρ L a₁ = evalSub (updateEnv s₂ k₂ sk) ρ L a₂ ∧
      evalSub (updateEnv s₁ k₁ sk) ρ L b₁ = evalSub (updateEnv s₂ k₂ sk) ρ L b₂)
    (hj1 : ∀ sk sj ρ L,
      let k₁ := max (max (rowBV U a₁ wTerm).boundVar (rowBV U b₁ wTerm).boundVar) wTerm.maxVar + 1
      let k₂ := max (max (rowBV U a₂ wTerm).boundVar (rowBV U b₂ wTerm).boundVar) wTerm.maxVar + 1
      evalSub (updateEnv (updateEnv s₁ k₁ sk) (k₁ + 1) sj) ρ L wTerm =
        evalSub (updateEnv (updateEnv s₂ k₂ sk) (k₂ + 1) sj) ρ L wTerm ∧
      evalSub (updateEnv (updateEnv s₁ k₁ sk) (k₁ + 1) sj) ρ L a₁ =
        evalSub (updateEnv (updateEnv s₂ k₂ sk) (k₂ + 1) sj) ρ L a₂) :
    SameArithShapeEnv [] s₁ s₂
      (binSuccForm (rowBV U a₁ wTerm) (rowBV U b₁ wTerm) wTerm)
      (binSuccForm (rowBV U a₂ wTerm) (rowBV U b₂ wTerm) wTerm) := by
  dsimp only [binSuccForm]
  let k₁ := max (max (rowBV U a₁ wTerm).boundVar (rowBV U b₁ wTerm).boundVar) wTerm.maxVar + 1
  let k₂ := max (max (rowBV U a₂ wTerm).boundVar (rowBV U b₂ wTerm).boundVar) wTerm.maxVar + 1
  refine ⟨fun ρ L _ => hw ρ L, fun sk => ?_⟩
  have hB : SameArithShapeEnv [] (updateEnv s₁ k₁ sk) (updateEnv s₂ k₂ sk)
      ((rowBV U b₁ wTerm).bitAt (.var k₁)) ((rowBV U b₂ wTerm).bitAt (.var k₂)) :=
    ⟨rfl, fun ρ L _ => by
      have hk' := hk1 sk ρ L
      dsimp only [BitVecForm.bitAt, rowBV, evalSub, NumTerm.evalLen]
      rw [updateEnv_same, updateEnv_same]
      change evalSub (updateEnv s₁ k₁ sk) ρ L b₁ * evalSub (updateEnv s₁ k₁ sk) ρ L wTerm + _ =
        evalSub (updateEnv s₂ k₂ sk) ρ L b₂ * evalSub (updateEnv s₂ k₂ sk) ρ L wTerm + _
      rw [hk'.2.2, hk'.1]⟩
  have hA : SameArithShapeEnv [] (updateEnv s₁ k₁ sk) (updateEnv s₂ k₂ sk)
      ((rowBV U a₁ wTerm).bitAt (.var k₁)) ((rowBV U a₂ wTerm).bitAt (.var k₂)) :=
    ⟨rfl, fun ρ L _ => by
      have hk' := hk1 sk ρ L
      dsimp only [BitVecForm.bitAt, rowBV, evalSub, NumTerm.evalLen]
      rw [updateEnv_same, updateEnv_same]
      change evalSub (updateEnv s₁ k₁ sk) ρ L a₁ * evalSub (updateEnv s₁ k₁ sk) ρ L wTerm + _ =
        evalSub (updateEnv s₂ k₂ sk) ρ L a₂ * evalSub (updateEnv s₂ k₂ sk) ρ L wTerm + _
      rw [hk'.2.1, hk'.1]⟩
  have hAll : SameArithShapeEnv [] (updateEnv s₁ k₁ sk) (updateEnv s₂ k₂ sk)
      (.bAll (k₁ + 1) (.var k₁) ((rowBV U a₁ wTerm).bitAt (.var (k₁ + 1))))
      (.bAll (k₂ + 1) (.var k₂) ((rowBV U a₂ wTerm).bitAt (.var (k₂ + 1)))) := by
    refine ⟨fun ρ L _ => by
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same], fun sj => ?_⟩
    exact ⟨rfl, fun ρ L _ => by
      have hj' := hj1 sk sj ρ L
      dsimp only [BitVecForm.bitAt, rowBV, evalSub, NumTerm.evalLen]
      rw [updateEnv_same, updateEnv_same]
      change evalSub (updateEnv (updateEnv s₁ k₁ sk) (k₁ + 1) sj) ρ L a₁ *
          evalSub (updateEnv (updateEnv s₁ k₁ sk) (k₁ + 1) sj) ρ L wTerm + _ =
        evalSub (updateEnv (updateEnv s₂ k₂ sk) (k₂ + 1) sj) ρ L a₂ *
          evalSub (updateEnv (updateEnv s₂ k₂ sk) (k₂ + 1) sj) ρ L wTerm + _
      rw [hj'.2, hj'.1]⟩
  have hXor : SameArithShapeEnv [] (updateEnv s₁ k₁ sk) (updateEnv s₂ k₂ sk)
      (((rowBV U a₁ wTerm).bitAt (.var k₁)).xorForm
        (.bAll (k₁ + 1) (.var k₁) ((rowBV U a₁ wTerm).bitAt (.var (k₁ + 1)))))
      (((rowBV U a₂ wTerm).bitAt (.var k₂)).xorForm
        (.bAll (k₂ + 1) (.var k₂) ((rowBV U a₂ wTerm).bitAt (.var (k₂ + 1))))) :=
    ⟨⟨hA, hAll⟩, ⟨hA, hAll⟩⟩
  exact ⟨⟨hB, hXor⟩, ⟨hXor, hB⟩⟩

/-- Structural `SameArithShapeEnv` invariance for the `NUMONES` step body on variable `x` vs `u`. -/
private theorem sameShape_numOnesStep_var (X U : Nat) (wTerm : NumTerm) (x : Nat) (u : NumTerm)
    (hxw : wTerm.maxVar < x) (hk₁u : numTermHasVar (x + 1) u = false)
    (hj₁u : numTermHasVar (x + 2) u = false) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x u) NumTerm.var
      (.and
        (.imp (.neg (.mem (.var x) X))
          (binEqForm (rowBV U (.add (.var x) .one) wTerm) (rowBV U (.var x) wTerm) wTerm))
        (.imp (.mem (.var x) X)
          (binSuccForm (rowBV U (.var x) wTerm) (rowBV U (.add (.var x) .one) wTerm) wTerm)))
      (.and
        (.imp (.neg (.mem u X))
          (binEqForm (rowBV U (.add u .one) wTerm) (rowBV U u wTerm) wTerm))
        (.imp (.mem u X)
          (binSuccForm (rowBV U u wTerm) (rowBV U (.add u .one) wTerm) wTerm))) := by
  have hx0 : ∀ ρ L, evalSub (updateEnv NumTerm.var x u) ρ L (.var x) = evalSub NumTerm.var ρ L u := fun _ _ => by
    dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]
  have hxw' : numTermHasVar x wTerm = false := numTermHasVar_of_maxVar_lt _ _ (by omega)
  have hw : ∀ ρ L, evalSub (updateEnv NumTerm.var x u) ρ L wTerm = evalSub NumTerm.var ρ L wTerm := fun ρ L =>
    evalSub_upd_unused x wTerm u hxw' NumTerm.var ρ L
  have heq : SameArithShapeEnv [] (updateEnv NumTerm.var x u) NumTerm.var
      (binEqForm (rowBV U (.add (.var x) .one) wTerm) (rowBV U (.var x) wTerm) wTerm)
      (binEqForm (rowBV U (.add u .one) wTerm) (rowBV U u wTerm) wTerm) := by
    have ha : SameBVEnv [] (updateEnv NumTerm.var x u) NumTerm.var
        (rowBV U (.add (.var x) .one) wTerm) (rowBV U (.add u .one) wTerm) :=
      sameBVEnv_rowBV U (.add (.var x) .one) (.add u .one) wTerm wTerm
        (fun ρ L _ => by
          change evalSub _ ρ L (.var x) + 1 = evalSub _ ρ L u + 1
          rw [hx0 ρ L]) (fun ρ L _ => hw ρ L)
    have hb : SameBVEnv [] (updateEnv NumTerm.var x u) NumTerm.var
        (rowBV U (.var x) wTerm) (rowBV U u wTerm) :=
      sameBVEnv_rowBV U (.var x) u wTerm wTerm (fun ρ L _ => hx0 ρ L) (fun ρ L _ => hw ρ L)
    exact sameArithShapeEnv_binEq2 ha hb (fun ρ L _ => hw ρ L)
  refine ⟨⟨⟨rfl, fun ρ L _ => hx0 ρ L⟩, heq⟩, ⟨⟨rfl, fun ρ L _ => hx0 ρ L⟩, ?_⟩⟩
  refine sameShape_binSucc_rowBV U wTerm (fun ρ L => hw ρ L) (fun sk ρ L => ?_) (fun sk sj ρ L => ?_)
  · set k₁ := max (max (rowBV U (.var x) wTerm).boundVar
      (rowBV U (.add (.var x) .one) wTerm).boundVar) wTerm.maxVar + 1
    set k₂ := max (max (rowBV U u wTerm).boundVar
      (rowBV U (.add u .one) wTerm).boundVar) wTerm.maxVar + 1
    have hk₁_eq : k₁ = x + 1 := by
      dsimp only [k₁, rowBV, BitVecForm.boundVar, NumTerm.maxVar]; omega
    have hk₁u' : numTermHasVar k₁ u = false := hk₁_eq ▸ hk₁u
    have hk₁w : numTermHasVar k₁ wTerm = false :=
      numTermHasVar_of_maxVar_lt _ _ (by dsimp only [k₁, rowBV, BitVecForm.boundVar, NumTerm.maxVar]; omega)
    have hk₁x : k₁ ≠ x := by omega
    have hk₂u : numTermHasVar k₂ u = false :=
      numTermHasVar_of_maxVar_lt _ _ (by dsimp only [k₂, rowBV, BitVecForm.boundVar, NumTerm.maxVar]; omega)
    have hk₂w : numTermHasVar k₂ wTerm = false :=
      numTermHasVar_of_maxVar_lt _ _ (by dsimp only [k₂, rowBV, BitVecForm.boundVar, NumTerm.maxVar]; omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [evalSub_upd_unused k₁ wTerm sk hk₁w, hw ρ L, evalSub_upd_unused k₂ wTerm sk hk₂w]
    · dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hk₁x.symm, updateEnv_same]
      change evalSub NumTerm.var ρ L u = evalSub (updateEnv NumTerm.var k₂ sk) ρ L u
      rw [evalSub_upd_unused k₂ u sk hk₂u]
    · change evalSub _ ρ L (.var x) + 1 = evalSub _ ρ L u + 1
      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hk₁x.symm, updateEnv_same]
      change evalSub NumTerm.var ρ L u + 1 = evalSub (updateEnv NumTerm.var k₂ sk) ρ L u + 1
      rw [evalSub_upd_unused k₂ u sk hk₂u]
  · set k₁ := max (max (rowBV U (.var x) wTerm).boundVar
      (rowBV U (.add (.var x) .one) wTerm).boundVar) wTerm.maxVar + 1
    set k₂ := max (max (rowBV U u wTerm).boundVar
      (rowBV U (.add u .one) wTerm).boundVar) wTerm.maxVar + 1
    have hk₁_eq : k₁ = x + 1 := by
      dsimp only [k₁, rowBV, BitVecForm.boundVar, NumTerm.maxVar]; omega
    have hj₁u' : numTermHasVar (k₁ + 1) u = false := hk₁_eq ▸ hj₁u
    have hj₁w : numTermHasVar (k₁ + 1) wTerm = false :=
      numTermHasVar_of_maxVar_lt _ _ (by dsimp only [k₁, rowBV, BitVecForm.boundVar, NumTerm.maxVar]; omega)
    have hj₁x : k₁ + 1 ≠ x := by omega
    have hk₁u' : numTermHasVar k₁ u = false := hk₁_eq ▸ hk₁u
    have hk₁w : numTermHasVar k₁ wTerm = false :=
      numTermHasVar_of_maxVar_lt _ _ (by dsimp only [k₁, rowBV, BitVecForm.boundVar, NumTerm.maxVar]; omega)
    have hk₁x : k₁ ≠ x := by omega
    have hj₂u : numTermHasVar (k₂ + 1) u = false :=
      numTermHasVar_of_maxVar_lt _ _ (by dsimp only [k₂, rowBV, BitVecForm.boundVar, NumTerm.maxVar]; omega)
    have hj₂w : numTermHasVar (k₂ + 1) wTerm = false :=
      numTermHasVar_of_maxVar_lt _ _ (by dsimp only [k₂, rowBV, BitVecForm.boundVar, NumTerm.maxVar]; omega)
    have hk₂u : numTermHasVar k₂ u = false :=
      numTermHasVar_of_maxVar_lt _ _ (by dsimp only [k₂, rowBV, BitVecForm.boundVar, NumTerm.maxVar]; omega)
    have hk₂w : numTermHasVar k₂ wTerm = false :=
      numTermHasVar_of_maxVar_lt _ _ (by dsimp only [k₂, rowBV, BitVecForm.boundVar, NumTerm.maxVar]; omega)
    refine ⟨?_, ?_⟩
    · rw [evalSub_upd_unused (k₁ + 1) wTerm sj hj₁w, evalSub_upd_unused k₁ wTerm sk hk₁w,
          hw ρ L, evalSub_upd_unused (k₂ + 1) wTerm sj hj₂w, evalSub_upd_unused k₂ wTerm sk hk₂w]
    · dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ hj₁x.symm, updateEnv_ne _ _ hk₁x.symm, updateEnv_same]
      change evalSub NumTerm.var ρ L u =
        evalSub (updateEnv (updateEnv NumTerm.var k₂ sk) (k₂ + 1) sj) ρ L u
      rw [evalSub_upd_unused (k₂ + 1) u sj hj₂u, evalSub_upd_unused k₂ u sk hk₂u]

/-- Case-split step rule extracted from `numOnesForm X U nTerm wTerm` for any `t < nTerm`. -/
def v0_numOnes_step_cases (X U : Nat) (nTerm wTerm t : NumTerm) :
    V0ExtProof [numOnesForm X U nTerm wTerm, .lt t nTerm]
      [.and
        (.imp (.neg (.mem t X)) (binEqForm (rowBV U (.add t .one) wTerm) (rowBV U t wTerm) wTerm))
        (.imp (.mem t X) (binEqForm (rowBV U (.add t .one) wTerm) (binSumBV (rowBV U t wTerm) oneBV) wTerm))] := by
  let iv := max nTerm.maxVar wTerm.maxVar + 1
  let tv := max iv t.maxVar + 1
  let stepBody (s : NumTerm) : SigmaB0Form :=
    .and
      (.imp (.neg (.mem s X)) (binEqForm (rowBV U (.add s .one) wTerm) (rowBV U s wTerm) wTerm))
      (.imp (.mem s X) (binSuccForm (rowBV U s wTerm) (rowBV U (.add s .one) wTerm) wTerm))
  have halpha : V0ExtProof [numOnesForm X U nTerm wTerm] [.bAll tv nTerm (stepBody (.var tv))] := by
    dsimp only [numOnesForm]
    refine v0AndL (binEqForm (rowBV U .zero wTerm) zeroBV wTerm) (.bAll iv nTerm (stepBody (.var iv))) ?_
    refine v0BAllIntro tv nTerm (stepBody (.var tv)) (fun z => stepBody (.var z)) ?_ ?_
    · intro z hz
      have hztv : tv + 2 < z := by
        have h1 : (stepBody (.var tv)).maxVar < z :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hz
        have h2 := le_maxVar_binSuccForm_rowBV U (.var tv) (.add (.var tv) .one) wTerm
        simp only [stepBody, SigmaB0Form.imp, SigmaB0Form.maxVar] at h1
        simp only [NumTerm.maxVar] at h2
        omega
      clear hz
      exact sameShape_numOnesStep_var X U wTerm tv (.var z) (by dsimp only [tv, iv]; omega)
        (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
        (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
    · intro z hz
      have hztv : tv + 2 < z := by
        have h1 : (stepBody (.var tv)).maxVar < z :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hz
        have h2 := le_maxVar_binSuccForm_rowBV U (.var tv) (.add (.var tv) .one) wTerm
        simp only [stepBody, SigmaB0Form.imp, SigmaB0Form.maxVar] at h1
        simp only [NumTerm.maxVar] at h2
        omega
      clear hz
      have hsh : SameArithShapeEnv [] (updateEnv NumTerm.var iv (.var z)) NumTerm.var
          (stepBody (.var iv)) (stepBody (.var z)) :=
        sameShape_numOnesStep_var X U wTerm iv (.var z) (by dsimp only [iv]; omega)
          (by dsimp only [numTermHasVar]; exact decide_eq_false (by dsimp only [tv, iv] at hztv ⊢; omega))
          (by dsimp only [numTermHasVar]; exact decide_eq_false (by dsimp only [tv, iv] at hztv ⊢; omega))
      exact v0W (v0BAllUse iv nTerm (.var z) (stepBody (.var iv)) (stepBody (.var z)) hsh
        (Γ := [.lt (.var z) nTerm, binEqForm (rowBV U .zero wTerm) zeroBV wTerm])
        (Δ := [stepBody (.var z)])
        (v0W (.ax (.lt (.var z) nTerm)) (by v0r) (by v0r))
        (v0W (.ax (stepBody (.var z))) (by v0r) (by v0r))) (by v0r) (by v0r)
  have hstep : V0ExtProof [numOnesForm X U nTerm wTerm, .lt t nTerm] [stepBody t] := by
    refine v0Cut1 (.bAll tv nTerm (stepBody (.var tv))) (v0W halpha (by v0r) (by v0r)) ?_
    have hsh : SameArithShapeEnv [] (updateEnv NumTerm.var tv t) NumTerm.var
        (stepBody (.var tv)) (stepBody t) :=
      sameShape_numOnesStep_var X U wTerm tv t (by dsimp only [tv, iv]; omega)
        (numTermHasVar_of_maxVar_lt _ _ (by dsimp only [tv]; omega))
        (numTermHasVar_of_maxVar_lt _ _ (by dsimp only [tv]; omega))
    exact v0BAllUse tv nTerm t (stepBody (.var tv)) (stepBody t) hsh
      (Γ := [numOnesForm X U nTerm wTerm, .lt t nTerm]) (Δ := [stepBody t])
      (v0W (.ax (.lt t nTerm)) (by v0r) (by v0r))
      (v0W (.ax (stepBody t)) (by v0r) (by v0r))
  refine v0Cut1 (stepBody t) hstep ?_
  refine v0Cut1 ((binSuccForm (rowBV U t wTerm) (rowBV U (.add t .one) wTerm) wTerm).iff
      (binEqForm (rowBV U (.add t .one) wTerm) (binSumBV (rowBV U t wTerm) oneBV) wTerm))
    (v0W (v0_binSum_one_iff_succ (rowBV U t wTerm) (rowBV U (.add t .one) wTerm) wTerm) (by v0r) (by v0r)) ?_
  dsimp only [stepBody]
  exact v0W (buildV0ExtTT (v0EnvOf [
      .neg (.mem t X), .mem t X,
      binEqForm (rowBV U (.add t .one) wTerm) (rowBV U t wTerm) wTerm,
      binSuccForm (rowBV U t wTerm) (rowBV U (.add t .one) wTerm) wTerm,
      binEqForm (rowBV U (.add t .one) wTerm) (binSumBV (rowBV U t wTerm) oneBV) wTerm]) 5
    [.and (.imp (.atom 0) (.atom 2)) (.imp (.atom 1) (.atom 3)), .iff (.atom 3) (.atom 4)]
    [.and (.imp (.atom 0) (.atom 2)) (.imp (.atom 1) (.atom 4))] rfl) (by v0r) (by v0r)

/-- If all bits in `[a, a + lenTerm)` are false in `X`, `NUMONES` cumulative counters at `a` and `a + lenTerm` agree. -/
def v0_numOnes_allFalse_slice_eq (X U : Nat) (nTerm wTerm a lenTerm : NumTerm) :
    let jv := max (max a.maxVar lenTerm.maxVar) (max nTerm.maxVar wTerm.maxVar) + 1
    V0ExtProof
      [ numOnesForm X U nTerm wTerm
      , .le (.add a lenTerm) nTerm
      , .bAll jv lenTerm (.neg (.mem (.add a (.var jv)) X)) ]
      [ binEqForm (rowBV U (.add a lenTerm) wTerm) (rowBV U a wTerm) wTerm ] := by
  intro jv
  let allFalse (L : NumTerm) := SigmaB0Form.bAll jv L (.neg (.mem (.add a (.var jv)) X))
  let P : TermPredForm :=
    { boundVar := max (max a.maxVar nTerm.maxVar) (max wTerm.maxVar jv)
      pred := fun L => .imp (.and (.le (.add a L) nTerm) (allFalse L))
        (binEqForm (rowBV U (.add a L) wTerm) (rowBV U a wTerm) wTerm)
      pred_maxVar := fun L => by
        have hEq := maxVar_binEqForm_rowBV U (.add a L) a wTerm
        dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, allFalse, NumTerm.maxVar] at hEq ⊢
        omega
      pred_shape := fun C s₁ s₂ t₁ t₂ hf ht => by
        have ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a = evalSub s₂ ρ L a :=
          fun ρ L hC => evalSub_agree_le hf a (le_trans (le_max_left _ _) (le_max_left _ _)) ρ L hC
        have hn : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L nTerm = evalSub s₂ ρ L nTerm :=
          fun ρ L hC => evalSub_agree_le hf nTerm (le_trans (le_max_right _ _) (le_max_left _ _)) ρ L hC
        have hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L wTerm = evalSub s₂ ρ L wTerm :=
          fun ρ L hC => evalSub_agree_le hf wTerm (le_trans (le_max_left _ _) (le_max_right _ _)) ρ L hC
        have hjv_a : numTermHasVar jv a = false := by
          apply numTermHasVar_of_maxVar_lt; dsimp only [jv]; omega
        have hAllSh : SameArithShapeEnv C s₁ s₂ (allFalse t₁) (allFalse t₂) := by
          refine ⟨ht, fun sj => ⟨rfl, fun ρ L hC => ?_⟩⟩
          change evalSub (updateEnv s₁ jv sj) ρ L a + evalSub (updateEnv s₁ jv sj) ρ L (.var jv) =
            evalSub (updateEnv s₂ jv sj) ρ L a + evalSub (updateEnv s₂ jv sj) ρ L (.var jv)
          rw [evalSub_upd_unused jv a sj hjv_a, evalSub_upd_unused jv a sj hjv_a, ha ρ L hC]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        have hAdd : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.add a t₁) = evalSub s₂ ρ L (.add a t₂) :=
          fun ρ L hC => by
            change evalSub s₁ ρ L a + evalSub s₁ ρ L t₁ = evalSub s₂ ρ L a + evalSub s₂ ρ L t₂
            rw [ha ρ L hC, ht ρ L hC]
        exact ⟨⟨fun ρ L hC => by rw [hAdd ρ L hC, hn ρ L hC], hAllSh⟩,
          sameArithShapeEnv_binEq2 (sameBVEnv_rowBV U (.add a t₁) (.add a t₂) wTerm wTerm hAdd hw)
            (sameBVEnv_rowBV U a a wTerm wTerm ha hw) hw⟩ }
  let Γ₀ : List SigmaB0Form := [numOnesForm X U nTerm wTerm]
  have hBase : V0ExtProof Γ₀ [P.pred .zero] := by
    refine v0ImpR (.and (.le (.add a .zero) nTerm) (allFalse .zero))
      (binEqForm (rowBV U (.add a .zero) wTerm) (rowBV U a wTerm) wTerm) ?_
    exact v0W (v0_binEq_of_bitAgree (rowBV U (.add a .zero) wTerm) (rowBV U a wTerm) wTerm [] [] fun q _ =>
      ⟨rfl, fun ρ L _ => by
        change (a.evalLen ρ L + 0) * wTerm.evalLen ρ L + ρ q = a.evalLen ρ L * wTerm.evalLen ρ L + ρ q
        simp⟩) (by v0r) (by v0r)
  have hStep : ∀ z : Nat, max P.boundVar (max (listMaxVar Γ₀) (listMaxVar [])) < z →
      V0ExtProof (P.pred (.var z) :: Γ₀) [P.pred (.add (.var z) .one)] := by
    intro z hz
    have hjvz : jv < z := by dsimp only [P] at hz; omega
    have hja : numTermHasVar jv a = false := numTermHasVar_of_maxVar_lt _ _ (by dsimp only [jv]; omega)
    refine v0ImpR (.and (.le (.add a (.add (.var z) .one)) nTerm) (allFalse (.add (.var z) .one)))
      (binEqForm (rowBV U (.add a (.add (.var z) .one)) wTerm) (rowBV U a wTerm) wTerm) ?_
    refine v0AndL (.le (.add a (.add (.var z) .one)) nTerm) (allFalse (.add (.var z) .one)) ?_
    have hSubAll : V0ExtProof [allFalse (.add (.var z) .one)] [allFalse (.var z)] := by
      refine v0BAllIntro jv (.var z) (.neg (.mem (.add a (.var jv)) X))
        (fun y => .neg (.mem (.add a (.var y)) X))
        (fun y hy => ⟨rfl, fun ρ L _ => by
          change evalSub _ ρ L a + evalSub _ ρ L (.var jv) = evalSub _ ρ L a + evalSub _ ρ L (.var y)
          rw [evalSub_upd_unused jv a (.var y) hja]; dsimp only [evalSub, NumTerm.evalLen]
          rw [updateEnv_same]; rfl⟩) ?_
      · intro y hy
        exact v0W (v0BAllUse jv (.add (.var z) .one) (.var y)
          (.neg (.mem (.add a (.var jv)) X)) (.neg (.mem (.add a (.var y)) X))
          ⟨rfl, fun ρ L _ => by
            change evalSub _ ρ L a + evalSub _ ρ L (.var jv) = evalSub _ ρ L a + evalSub _ ρ L (.var y)
            rw [evalSub_upd_unused jv a (.var y) hja]; dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_same]; rfl⟩
          (Γ := [.lt (.var y) (.var z)]) (Δ := [.neg (.mem (.add a (.var y)) X)])
          (v0A1' (.lt (.var y) (.var z)) (.lt (.var y) (.add (.var z) .one)) rfl rfl
            (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r))
          (v0W (.ax (.neg (.mem (.add a (.var y)) X))) (by v0r) (by v0r))) (by v0r) (by v0r)
    have hAtZ : V0ExtProof [allFalse (.add (.var z) .one)] [.neg (.mem (.add a (.var z)) X)] :=
      v0BAllUse jv (.add (.var z) .one) (.var z) (.neg (.mem (.add a (.var jv)) X))
        (.neg (.mem (.add a (.var z)) X))
        ⟨rfl, fun ρ L _ => by
          change evalSub _ ρ L a + evalSub _ ρ L (.var jv) = evalSub _ ρ L a + evalSub _ ρ L (.var z)
          rw [evalSub_upd_unused jv a (.var z) hja]; dsimp only [evalSub, NumTerm.evalLen]
          rw [updateEnv_same]; rfl⟩
        (Γ := []) (Δ := [.neg (.mem (.add a (.var z)) X)])
        (v0ATrue (.lt (.var z) (.add (.var z) .one)) rfl
          fun ρ L => by dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
        (v0W (.ax (.neg (.mem (.add a (.var z)) X))) (by v0r) (by v0r))
    refine v0Cut1 (binEqForm (rowBV U (.add a (.var z)) wTerm) (rowBV U a wTerm) wTerm) ?_ ?_
    · refine v0Cut1 (allFalse (.var z)) (v0W hSubAll (by v0r) (by v0r)) ?_
      refine v0Cut1 (.le (.add a (.var z)) nTerm)
        (v0A1' (.le (.add a (.add (.var z) .one)) nTerm) (.le (.add a (.var z)) nTerm) rfl rfl
          (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r)) ?_
      dsimp only [P]
      exact v0W (buildV0ExtTT (v0EnvOf [.le (.add a (.var z)) nTerm, allFalse (.var z),
          binEqForm (rowBV U (.add a (.var z)) wTerm) (rowBV U a wTerm) wTerm]) 3
        [.imp (.and (.atom 0) (.atom 1)) (.atom 2), .atom 0, .atom 1] [.atom 2] rfl) (by v0r) (by v0r)
    · refine v0Cut1 (.neg (.mem (.add a (.var z)) X)) (v0W hAtZ (by v0r) (by v0r)) ?_
      refine v0Cut1 (.lt (.add a (.var z)) nTerm)
        (v0A1' (.le (.add a (.add (.var z) .one)) nTerm) (.lt (.add a (.var z)) nTerm) rfl rfl
          (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm (rowBV U (.add (.add a (.var z)) .one) wTerm) (rowBV U (.add a (.var z)) wTerm) wTerm)
        (v0Cut1 _ (v0W (v0_numOnes_step_cases X U nTerm wTerm (.add a (.var z))) (by v0r) (by v0r))
          (v0W (buildV0ExtTT (v0EnvOf [.neg (.mem (.add a (.var z)) X),
              binEqForm (rowBV U (.add (.add a (.var z)) .one) wTerm) (rowBV U (.add a (.var z)) wTerm) wTerm,
              .imp (.mem (.add a (.var z)) X)
                (binEqForm (rowBV U (.add (.add a (.var z)) .one) wTerm)
                  (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV) wTerm)]) 3
            [.and (.imp (.atom 0) (.atom 1)) (.atom 2), .atom 0] [.atom 1] rfl) (by v0r) (by v0r))) ?_
      have hreassoc : V0ExtProof [] [binEqForm (rowBV U (.add a (.add (.var z) .one)) wTerm)
          (rowBV U (.add (.add a (.var z)) .one) wTerm) wTerm] :=
        v0_binEq_of_bitAgree _ _ wTerm [] [] fun q _ =>
          ⟨rfl, fun ρ L _ => by
            change (a.evalLen ρ L + (ρ z + 1)) * wTerm.evalLen ρ L + ρ q =
              ((a.evalLen ρ L + ρ z) + 1) * wTerm.evalLen ρ L + ρ q
            rw [Nat.add_assoc]⟩
      refine v0Cut1 (binEqForm (rowBV U (.add a (.add (.var z) .one)) wTerm)
          (rowBV U (.add (.add a (.var z)) .one) wTerm) wTerm) (v0W hreassoc (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm (rowBV U (.add a (.add (.var z) .one)) wTerm)
          (rowBV U (.add a (.var z)) wTerm) wTerm)
        (v0W (v0_binEq_trans _ (rowBV U (.add (.add a (.var z)) .one) wTerm) _ wTerm) (by v0r) (by v0r)) ?_
      exact v0W (v0_binEq_trans (rowBV U (.add a (.add (.var z) .one)) wTerm)
        (rowBV U (.add a (.var z)) wTerm) (rowBV U a wTerm) wTerm) (by v0r) (by v0r)
  refine v0Cut1 (P.pred lenTerm) (v0W (v0IndPred P Γ₀ [] lenTerm hBase hStep) (by v0r) (by v0r)) ?_
  dsimp only [P]
  exact v0W (buildV0ExtTT (v0EnvOf [.le (.add a lenTerm) nTerm, allFalse lenTerm,
      binEqForm (rowBV U (.add a lenTerm) wTerm) (rowBV U a wTerm) wTerm]) 3
    [.imp (.and (.atom 0) (.atom 1)) (.atom 2), .atom 0, .atom 1] [.atom 2] rfl) (by v0r) (by v0r)

/-- Associativity-commutativity rearrangement `(A + B) + (C + D) = (A + C) + (B + D)`. -/
def v0_binSum_rearrange4 (A B C D : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof []
      [binEqForm (binSumBV (binSumBV A B) (binSumBV C D)) (binSumBV (binSumBV A C) (binSumBV B D)) wTerm] := by
  refine v0Cut0 (binEqForm (binSumBV (binSumBV (binSumBV A B) C) D)
      (binSumBV (binSumBV A B) (binSumBV C D)) wTerm) (v0_binSum_assoc (binSumBV A B) C D wTerm) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A B) (binSumBV C D))
      (binSumBV (binSumBV (binSumBV A B) C) D) wTerm) (v0W (v0_binEq_symm _ _ wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut0 (binEqForm (binSumBV (binSumBV A B) C) (binSumBV (binSumBV A C) B) wTerm)
    (v0_binSum_swap23 A B C wTerm) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV (binSumBV A B) C) D)
      (binSumBV (binSumBV (binSumBV A C) B) D) wTerm)
    (v0Cut0 (binEqForm D D wTerm) (v0_binEq_refl D wTerm)
      (v0W (v0_binEq_binSum_congr (binSumBV (binSumBV A B) C) (binSumBV (binSumBV A C) B) D D wTerm)
        (by v0r) (by v0r))) ?_
  refine v0Cut0 (binEqForm (binSumBV (binSumBV (binSumBV A C) B) D)
      (binSumBV (binSumBV A C) (binSumBV B D)) wTerm) (v0_binSum_assoc (binSumBV A C) B D wTerm) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A B) (binSumBV C D))
      (binSumBV (binSumBV (binSumBV A C) B) D) wTerm)
    (v0W (v0_binEq_trans (binSumBV (binSumBV A B) (binSumBV C D))
      (binSumBV (binSumBV (binSumBV A B) C) D) (binSumBV (binSumBV (binSumBV A C) B) D) wTerm)
      (by v0r) (by v0r)) ?_
  exact v0W (v0_binEq_trans (binSumBV (binSumBV A B) (binSumBV C D))
    (binSumBV (binSumBV (binSumBV A C) B) D) (binSumBV (binSumBV A C) (binSumBV B D)) wTerm) (by v0r) (by v0r)

/-- Overflow freedom for sums of pairs `(A + B) + (C + D)` bounded by `rTerm + 2 < wTerm`. -/
def v0_noCarry_sum2_sum2 (A B C D : BitVecForm) (rTerm wTerm : NumTerm) :
    V0ExtProof [.lt (.add (.add rTerm .one) .one) wTerm,
        zeroAbove A rTerm wTerm, zeroAbove B rTerm wTerm,
        zeroAbove C rTerm wTerm, zeroAbove D rTerm wTerm]
      [.neg (carryForm (binSumBV A B) (binSumBV C D) wTerm)] := by
  refine v0Cut1 (.lt (.add rTerm .one) wTerm)
    (v0A1' (.lt (.add (.add rTerm .one) .one) wTerm) (.lt (.add rTerm .one) wTerm) rfl rfl
      (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.and (.neg (carryForm A B wTerm)) (zeroAbove (binSumBV A B) (.add rTerm .one) wTerm))
    (v0W (v0_zeroAbove_binSum_noOverflow A B rTerm wTerm) (by v0r) (by v0r)) ?_
  refine v0AndL (.neg (carryForm A B wTerm)) (zeroAbove (binSumBV A B) (.add rTerm .one) wTerm) ?_
  refine v0Cut1 (.and (.neg (carryForm C D wTerm)) (zeroAbove (binSumBV C D) (.add rTerm .one) wTerm))
    (v0W (v0_zeroAbove_binSum_noOverflow C D rTerm wTerm) (by v0r) (by v0r)) ?_
  refine v0AndL (.neg (carryForm C D wTerm)) (zeroAbove (binSumBV C D) (.add rTerm .one) wTerm) ?_
  refine v0Cut1 (.and (.neg (carryForm (binSumBV A B) (binSumBV C D) wTerm))
      (zeroAbove (binSumBV (binSumBV A B) (binSumBV C D)) (.add (.add rTerm .one) .one) wTerm))
    (v0W (v0_zeroAbove_binSum_noOverflow (binSumBV A B) (binSumBV C D) (.add rTerm .one) wTerm)
      (by v0r) (by v0r)) ?_
  refine v0AndL (.neg (carryForm (binSumBV A B) (binSumBV C D) wTerm)) _ ?_
  exact v0W (.ax (.neg (carryForm (binSumBV A B) (binSumBV C D) wTerm))) (by v0r) (by v0r)

/-- Overflow freedom for sums of four `NUMONES` rows `(R₁ + R₂) + (R₃ + R₄)` bounded by `pktCELen`. -/
def v0_noCarry_sum2_sum2_row (X₁ U₁ X₂ U₂ X₃ U₃ X₄ U₄ : Nat) (r₁ r₂ r₃ r₄ : NumTerm) :
    V0ExtProof
      [ numOnesForm X₁ U₁ pktCELen pktWTerm, numOnesForm X₂ U₂ pktCELen pktWTerm
      , numOnesForm X₃ U₃ pktCELen pktWTerm, numOnesForm X₄ U₄ pktCELen pktWTerm
      , .le r₁ pktCELen, .le r₂ pktCELen, .le r₃ pktCELen, .le r₄ pktCELen ]
      [ .neg (carryForm (binSumBV (rowBV U₁ r₁ pktWTerm) (rowBV U₂ r₂ pktWTerm))
          (binSumBV (rowBV U₃ r₃ pktWTerm) (rowBV U₄ r₄ pktWTerm)) pktWTerm) ] := by
  refine v0Cut1 (.lt (.add (.add pktCELen .one) .one) pktWTerm)
    (v0ATrue (.lt (.add (.add pktCELen .one) .one) pktWTerm) rfl fun ρ L => by
      dsimp only [satArithAtom, pktWTerm, pktCELen, pktStride, numConst, NumTerm.evalLen]
      exact decide_eq_true (by omega)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₁ r₁ pktWTerm) r₁ pktWTerm)
    (v0W (v0_numOnes_zeroAbove X₁ U₁ pktCELen pktWTerm r₁) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₂ r₂ pktWTerm) r₂ pktWTerm)
    (v0W (v0_numOnes_zeroAbove X₂ U₂ pktCELen pktWTerm r₂) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₃ r₃ pktWTerm) r₃ pktWTerm)
    (v0W (v0_numOnes_zeroAbove X₃ U₃ pktCELen pktWTerm r₃) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₄ r₄ pktWTerm) r₄ pktWTerm)
    (v0W (v0_numOnes_zeroAbove X₄ U₄ pktCELen pktWTerm r₄) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₁ r₁ pktWTerm) pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono (rowBV U₁ r₁ pktWTerm) r₁ pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₂ r₂ pktWTerm) pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono (rowBV U₂ r₂ pktWTerm) r₂ pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₃ r₃ pktWTerm) pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono (rowBV U₃ r₃ pktWTerm) r₃ pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₄ r₄ pktWTerm) pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono (rowBV U₄ r₄ pktWTerm) r₄ pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  exact v0W (v0_noCarry_sum2_sum2 (rowBV U₁ r₁ pktWTerm) (rowBV U₂ r₂ pktWTerm)
    (rowBV U₃ r₃ pktWTerm) (rowBV U₄ r₄ pktWTerm) pktCELen pktWTerm) (by v0r) (by v0r)

/-- Transfers `thGe Cnt u` to `thGe Cnt v` given cumulative counter slice equalities. -/
def v0_thGe_transfer_of_sums (CE Cnt : Nat) (u v : NumTerm) :
    V0ExtProof
      [ numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CE Cnt pktCELen pktWTerm
      , .lt u (.var vF), .lt v (.var vF)
      , thGe Cnt u
      , binEqForm
          (binSumBV (rowBV sCntThK (.add (.mul u pktStride) pktStride) pktWTerm)
            (rowBV sCntThK (.mul v pktStride) pktWTerm))
          (binSumBV (rowBV sCntThK (.add (.mul v pktStride) pktStride) pktWTerm)
            (rowBV sCntThK (.mul u pktStride) pktWTerm))
          pktWTerm
      , binEqForm
          (binSumBV (rowBV Cnt (.add (.mul u pktStride) pktStride) pktWTerm)
            (rowBV Cnt (.mul v pktStride) pktWTerm))
          (binSumBV (rowBV Cnt (.add (.mul v pktStride) pktStride) pktWTerm)
            (rowBV Cnt (.mul u pktStride) pktWTerm))
          pktWTerm ]
      [ thGe Cnt v ] := by
  let k1u := rowBV sCntThK (.add (.mul u pktStride) pktStride) pktWTerm
  let k0u := rowBV sCntThK (.mul u pktStride) pktWTerm
  let k1v := rowBV sCntThK (.add (.mul v pktStride) pktStride) pktWTerm
  let k0v := rowBV sCntThK (.mul v pktStride) pktWTerm
  let c1u := rowBV Cnt (.add (.mul u pktStride) pktStride) pktWTerm
  let c0u := rowBV Cnt (.mul u pktStride) pktWTerm
  let c1v := rowBV Cnt (.add (.mul v pktStride) pktStride) pktWTerm
  let c0v := rowBV Cnt (.mul v pktStride) pktWTerm
  refine v0Cut1 (binLeForm (binSumBV k1u c0u) (binSumBV c1u k0u) pktWTerm)
    (v0W (show V0ExtProof [thGe Cnt u] [binLeForm (binSumBV k1u c0u) (binSumBV c1u k0u) pktWTerm]
      from .ax (thGe Cnt u)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add (.mul u pktStride) pktStride) pktCELen)
    (v0A1' (.lt u (.var vF)) (.le (.add (.mul u pktStride) pktStride) pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, pktCELen, pktStride, NumTerm.evalLen] at h1 ⊢; nlinarith)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add (.mul v pktStride) pktStride) pktCELen)
    (v0A1' (.lt v (.var vF)) (.le (.add (.mul v pktStride) pktStride) pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, pktCELen, pktStride, NumTerm.evalLen] at h1 ⊢; nlinarith)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.mul u pktStride) pktCELen)
    (v0A1' (.lt u (.var vF)) (.le (.mul u pktStride) pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, pktCELen, pktStride, NumTerm.evalLen] at h1 ⊢; nlinarith)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.mul v pktStride) pktCELen)
    (v0A1' (.lt v (.var vF)) (.le (.mul v pktStride) pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, pktCELen, pktStride, NumTerm.evalLen] at h1 ⊢; nlinarith)
      (by v0r) (by v0r)) ?_
  let addTerm := binSumBV k0v c0v
  let cancelTerm := binSumBV k0u c0u
  refine v0Cut1 (.neg (carryForm (binSumBV c1u k0u) addTerm pktWTerm))
    (v0W (v0_noCarry_sum2_sum2_row CE Cnt sThK sCntThK sThK sCntThK CE Cnt
      (.add (.mul u pktStride) pktStride) (.mul u pktStride) (.mul v pktStride) (.mul v pktStride))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (binSumBV (binSumBV k1u c0u) addTerm)
      (binSumBV (binSumBV c1u k0u) addTerm) pktWTerm)
    (v0Cut1 (.and (.neg (carryForm (binSumBV k1u c0u) addTerm pktWTerm))
        (binLeForm (binSumBV (binSumBV k1u c0u) addTerm) (binSumBV (binSumBV c1u k0u) addTerm) pktWTerm))
      (v0W (v0_binLe_add_mono (binSumBV k1u c0u) (binSumBV c1u k0u) addTerm pktWTerm) (by v0r) (by v0r))
      (v0AndL (.neg (carryForm (binSumBV k1u c0u) addTerm pktWTerm)) _
        (v0W (.ax (binLeForm (binSumBV (binSumBV k1u c0u) addTerm)
          (binSumBV (binSumBV c1u k0u) addTerm) pktWTerm)) (by v0r) (by v0r)))) ?_
  have hL : V0ExtProof
      [binEqForm (binSumBV k1u k0v) (binSumBV k1v k0u) pktWTerm]
      [binEqForm (binSumBV (binSumBV k1u c0u) addTerm) (binSumBV (binSumBV k1v c0v) cancelTerm) pktWTerm] := by
    refine v0Cut0 (binEqForm (binSumBV (binSumBV k1u c0u) (binSumBV k0v c0v))
        (binSumBV (binSumBV k1u k0v) (binSumBV c0u c0v)) pktWTerm)
      (v0_binSum_rearrange4 k1u c0u k0v c0v pktWTerm) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV k1u k0v) (binSumBV c0u c0v))
        (binSumBV (binSumBV k1v k0u) (binSumBV c0u c0v)) pktWTerm)
      (v0Cut0 (binEqForm (binSumBV c0u c0v) (binSumBV c0u c0v) pktWTerm)
        (v0_binEq_refl (binSumBV c0u c0v) pktWTerm)
        (v0W (v0_binEq_binSum_congr (binSumBV k1u k0v) (binSumBV k1v k0u)
          (binSumBV c0u c0v) (binSumBV c0u c0v) pktWTerm) (by v0r) (by v0r))) ?_
    refine v0Cut0 (binEqForm (binSumBV c0u c0v) (binSumBV c0v c0u) pktWTerm)
      (v0_binSum_comm c0u c0v pktWTerm) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV k1v k0u) (binSumBV c0u c0v))
        (binSumBV (binSumBV k1v k0u) (binSumBV c0v c0u)) pktWTerm)
      (v0Cut0 (binEqForm (binSumBV k1v k0u) (binSumBV k1v k0u) pktWTerm)
        (v0_binEq_refl (binSumBV k1v k0u) pktWTerm)
        (v0W (v0_binEq_binSum_congr (binSumBV k1v k0u) (binSumBV k1v k0u)
          (binSumBV c0u c0v) (binSumBV c0v c0u) pktWTerm) (by v0r) (by v0r))) ?_
    refine v0Cut0 (binEqForm (binSumBV (binSumBV k1v k0u) (binSumBV c0v c0u))
        (binSumBV (binSumBV k1v c0v) (binSumBV k0u c0u)) pktWTerm)
      (v0_binSum_rearrange4 k1v k0u c0v c0u pktWTerm) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV k1u c0u) addTerm)
        (binSumBV (binSumBV k1v k0u) (binSumBV c0u c0v)) pktWTerm)
      (v0W (v0_binEq_trans (binSumBV (binSumBV k1u c0u) addTerm)
        (binSumBV (binSumBV k1u k0v) (binSumBV c0u c0v))
        (binSumBV (binSumBV k1v k0u) (binSumBV c0u c0v)) pktWTerm) (by v0r) (by v0r)) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV k1u c0u) addTerm)
        (binSumBV (binSumBV k1v k0u) (binSumBV c0v c0u)) pktWTerm)
      (v0W (v0_binEq_trans (binSumBV (binSumBV k1u c0u) addTerm)
        (binSumBV (binSumBV k1v k0u) (binSumBV c0u c0v))
        (binSumBV (binSumBV k1v k0u) (binSumBV c0v c0u)) pktWTerm) (by v0r) (by v0r)) ?_
    exact v0W (v0_binEq_trans (binSumBV (binSumBV k1u c0u) addTerm)
      (binSumBV (binSumBV k1v k0u) (binSumBV c0v c0u))
      (binSumBV (binSumBV k1v c0v) cancelTerm) pktWTerm) (by v0r) (by v0r)
  have hR : V0ExtProof
      [binEqForm (binSumBV c1u c0v) (binSumBV c1v c0u) pktWTerm]
      [binEqForm (binSumBV (binSumBV c1u k0u) addTerm) (binSumBV (binSumBV c1v k0v) cancelTerm) pktWTerm] := by
    refine v0Cut0 (binEqForm addTerm (binSumBV c0v k0v) pktWTerm) (v0_binSum_comm k0v c0v pktWTerm) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV c1u k0u) addTerm)
        (binSumBV (binSumBV c1u k0u) (binSumBV c0v k0v)) pktWTerm)
      (v0Cut0 (binEqForm (binSumBV c1u k0u) (binSumBV c1u k0u) pktWTerm)
        (v0_binEq_refl (binSumBV c1u k0u) pktWTerm)
        (v0W (v0_binEq_binSum_congr (binSumBV c1u k0u) (binSumBV c1u k0u)
          addTerm (binSumBV c0v k0v) pktWTerm) (by v0r) (by v0r))) ?_
    refine v0Cut0 (binEqForm (binSumBV (binSumBV c1u k0u) (binSumBV c0v k0v))
        (binSumBV (binSumBV c1u c0v) (binSumBV k0u k0v)) pktWTerm)
      (v0_binSum_rearrange4 c1u k0u c0v k0v pktWTerm) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV c1u c0v) (binSumBV k0u k0v))
        (binSumBV (binSumBV c1v c0u) (binSumBV k0u k0v)) pktWTerm)
      (v0Cut0 (binEqForm (binSumBV k0u k0v) (binSumBV k0u k0v) pktWTerm)
        (v0_binEq_refl (binSumBV k0u k0v) pktWTerm)
        (v0W (v0_binEq_binSum_congr (binSumBV c1u c0v) (binSumBV c1v c0u)
          (binSumBV k0u k0v) (binSumBV k0u k0v) pktWTerm) (by v0r) (by v0r))) ?_
    refine v0Cut0 (binEqForm (binSumBV k0u k0v) (binSumBV k0v k0u) pktWTerm)
      (v0_binSum_comm k0u k0v pktWTerm) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV c1v c0u) (binSumBV k0u k0v))
        (binSumBV (binSumBV c1v c0u) (binSumBV k0v k0u)) pktWTerm)
      (v0Cut0 (binEqForm (binSumBV c1v c0u) (binSumBV c1v c0u) pktWTerm)
        (v0_binEq_refl (binSumBV c1v c0u) pktWTerm)
        (v0W (v0_binEq_binSum_congr (binSumBV c1v c0u) (binSumBV c1v c0u)
          (binSumBV k0u k0v) (binSumBV k0v k0u) pktWTerm) (by v0r) (by v0r))) ?_
    refine v0Cut0 (binEqForm (binSumBV (binSumBV c1v c0u) (binSumBV k0v k0u))
        (binSumBV (binSumBV c1v k0v) (binSumBV c0u k0u)) pktWTerm)
      (v0_binSum_rearrange4 c1v c0u k0v k0u pktWTerm) ?_
    refine v0Cut0 (binEqForm (binSumBV c0u k0u) cancelTerm pktWTerm) (v0_binSum_comm c0u k0u pktWTerm) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV c1v k0v) (binSumBV c0u k0u))
        (binSumBV (binSumBV c1v k0v) cancelTerm) pktWTerm)
      (v0Cut0 (binEqForm (binSumBV c1v k0v) (binSumBV c1v k0v) pktWTerm)
        (v0_binEq_refl (binSumBV c1v k0v) pktWTerm)
        (v0W (v0_binEq_binSum_congr (binSumBV c1v k0v) (binSumBV c1v k0v)
          (binSumBV c0u k0u) cancelTerm pktWTerm) (by v0r) (by v0r))) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV c1u k0u) addTerm)
        (binSumBV (binSumBV c1u c0v) (binSumBV k0u k0v)) pktWTerm)
      (v0W (v0_binEq_trans (binSumBV (binSumBV c1u k0u) addTerm)
        (binSumBV (binSumBV c1u k0u) (binSumBV c0v k0v))
        (binSumBV (binSumBV c1u c0v) (binSumBV k0u k0v)) pktWTerm) (by v0r) (by v0r)) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV c1u k0u) addTerm)
        (binSumBV (binSumBV c1v c0u) (binSumBV k0u k0v)) pktWTerm)
      (v0W (v0_binEq_trans (binSumBV (binSumBV c1u k0u) addTerm)
        (binSumBV (binSumBV c1u c0v) (binSumBV k0u k0v))
        (binSumBV (binSumBV c1v c0u) (binSumBV k0u k0v)) pktWTerm) (by v0r) (by v0r)) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV c1u k0u) addTerm)
        (binSumBV (binSumBV c1v c0u) (binSumBV k0v k0u)) pktWTerm)
      (v0W (v0_binEq_trans (binSumBV (binSumBV c1u k0u) addTerm)
        (binSumBV (binSumBV c1v c0u) (binSumBV k0u k0v))
        (binSumBV (binSumBV c1v c0u) (binSumBV k0v k0u)) pktWTerm) (by v0r) (by v0r)) ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV c1u k0u) addTerm)
        (binSumBV (binSumBV c1v k0v) (binSumBV c0u k0u)) pktWTerm)
      (v0W (v0_binEq_trans (binSumBV (binSumBV c1u k0u) addTerm)
        (binSumBV (binSumBV c1v c0u) (binSumBV k0v k0u))
        (binSumBV (binSumBV c1v k0v) (binSumBV c0u k0u)) pktWTerm) (by v0r) (by v0r)) ?_
    exact v0W (v0_binEq_trans (binSumBV (binSumBV c1u k0u) addTerm)
      (binSumBV (binSumBV c1v k0v) (binSumBV c0u k0u))
      (binSumBV (binSumBV c1v k0v) cancelTerm) pktWTerm) (by v0r) (by v0r)
  refine v0Cut1 (binEqForm (binSumBV (binSumBV k1u c0u) addTerm) (binSumBV (binSumBV k1v c0v) cancelTerm) pktWTerm)
    (v0W hL (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV c1u k0u) addTerm) (binSumBV (binSumBV c1v k0v) cancelTerm) pktWTerm)
    (v0W hR (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (binSumBV (binSumBV k1v c0v) cancelTerm)
      (binSumBV (binSumBV c1u k0u) addTerm) pktWTerm)
    (v0W (v0_binLe_congr_left (binSumBV (binSumBV k1u c0u) addTerm)
      (binSumBV (binSumBV k1v c0v) cancelTerm) (binSumBV (binSumBV c1u k0u) addTerm) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (binSumBV (binSumBV k1v c0v) cancelTerm)
      (binSumBV (binSumBV c1v k0v) cancelTerm) pktWTerm)
    (v0W (v0_binLe_congr_right (binSumBV (binSumBV k1v c0v) cancelTerm)
      (binSumBV (binSumBV c1u k0u) addTerm) (binSumBV (binSumBV c1v k0v) cancelTerm) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV k1v c0v) cancelTerm pktWTerm))
    (v0W (v0_noCarry_sum2_sum2_row sThK sCntThK CE Cnt sThK sCntThK CE Cnt
      (.add (.mul v pktStride) pktStride) (.mul v pktStride) (.mul u pktStride) (.mul u pktStride))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV c1v k0v) cancelTerm pktWTerm))
    (v0W (v0_noCarry_sum2_sum2_row CE Cnt sThK sCntThK sThK sCntThK CE Cnt
      (.add (.mul v pktStride) pktStride) (.mul v pktStride) (.mul u pktStride) (.mul u pktStride))
      (by v0r) (by v0r)) ?_
  dsimp only [thGe]
  exact v0W (v0_binLe_add_cancel (binSumBV k1v c0v) (binSumBV c1v k0v) cancelTerm pktWTerm) (by v0r) (by v0r)

/-- Congruence transfer for `thGe Cnt u` to `thGe Cnt v` when threshold and child masks agree on `[0, pktStride)`. -/
def v0_thGe_congr_eq_slice (CE Cnt : Nat) (u v : NumTerm) :
    let jv := max (max (NumTerm.mul u pktStride).maxVar (NumTerm.mul v pktStride).maxVar)
      (max (max pktCELen.maxVar pktCELen.maxVar) (max pktStride.maxVar pktWTerm.maxVar)) + 1
    V0ExtProof
      [ numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CE Cnt pktCELen pktWTerm
      , .lt u (.var vF), .lt v (.var vF)
      , thGe Cnt u
      , .bAll jv pktStride
          (.iff (mem2D sThK pktStride u (.var jv)) (mem2D sThK pktStride v (.var jv)))
      , .bAll jv pktStride
          (.iff (mem2D CE pktStride u (.var jv)) (mem2D CE pktStride v (.var jv))) ]
      [ thGe Cnt v ] := by
  intro jv
  refine v0Cut1 (.le (.add (.mul u pktStride) pktStride) pktCELen)
    (v0A1' (.lt u (.var vF)) (.le (.add (.mul u pktStride) pktStride) pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, pktCELen, pktStride, NumTerm.evalLen] at h1 ⊢; nlinarith)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add (.mul v pktStride) pktStride) pktCELen)
    (v0A1' (.lt v (.var vF)) (.le (.add (.mul v pktStride) pktStride) pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, pktCELen, pktStride, NumTerm.evalLen] at h1 ⊢; nlinarith)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm
      (binSumBV (rowBV sCntThK (.add (.mul u pktStride) pktStride) pktWTerm)
        (rowBV sCntThK (.mul v pktStride) pktWTerm))
      (binSumBV (rowBV sCntThK (.add (.mul v pktStride) pktStride) pktWTerm)
        (rowBV sCntThK (.mul u pktStride) pktWTerm))
      pktWTerm)
    (v0W (v0_numOnes_slice_sum_eq sThK sCntThK pktCELen sThK sCntThK pktCELen
      (.mul u pktStride) (.mul v pktStride) pktStride pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm
      (binSumBV (rowBV Cnt (.add (.mul u pktStride) pktStride) pktWTerm)
        (rowBV Cnt (.mul v pktStride) pktWTerm))
      (binSumBV (rowBV Cnt (.add (.mul v pktStride) pktStride) pktWTerm)
        (rowBV Cnt (.mul u pktStride) pktWTerm))
      pktWTerm)
    (v0W (v0_numOnes_slice_sum_eq CE Cnt pktCELen CE Cnt pktCELen
      (.mul u pktStride) (.mul v pktStride) pktStride pktWTerm) (by v0r) (by v0r)) ?_
  exact v0W (v0_thGe_transfer_of_sums CE Cnt u v) (by v0r) (by v0r)

/-- Zero effective threshold (`¬ sThK(u, 0)`) unconditionally entails `thGe Cnt u`. -/
def v0_thGe_of_thK_zero (d CE Cnt : Nat) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof
      [ pktValidCode d
      , numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CE Cnt pktCELen pktWTerm
      , .lt u (.var vF)
      , .neg (mem2D sThK pktStride u .zero) ]
      [ thGe Cnt u ] := by
  let a := NumTerm.mul u pktStride
  let jv := max (max a.maxVar pktStride.maxVar) (max pktCELen.maxVar pktWTerm.maxVar) + 1
  refine v0Cut1 (.le (.add a pktStride) pktCELen)
    (v0A1' (.lt u (.var vF)) (.le (.add a pktStride) pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, a, pktCELen, pktStride, NumTerm.evalLen] at h1 ⊢; nlinarith)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le a pktCELen)
    (v0A1' (.le (.add a pktStride) pktCELen) (.le a pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, a, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.mul u pktStride) (.add a pktStride))
    (v0ATrue (.le (.mul u pktStride) (.add a pktStride)) rfl fun ρ L => by
      dsimp only [satArithAtom, a, NumTerm.evalLen]; exact decide_eq_true (by omega)) ?_
  have hAllZero : V0ExtProof [pktValidCode d, .lt u (.var vF), .neg (mem2D sThK pktStride u .zero)]
      [.bAll jv pktStride (.neg (.mem (.add a (.var jv)) sThK))] := by
    refine v0BAllIntro jv pktStride (.neg (.mem (.add a (.var jv)) sThK))
      (fun j => .neg (.mem (.add a (.var j)) sThK))
      (fun j _ => ⟨rfl, fun ρ L _ => by
        have hja : numTermHasVar jv a = false := by
          apply numTermHasVar_of_maxVar_lt; dsimp only [jv]; omega
        change evalSub _ ρ L a + evalSub _ ρ L (.var jv) = evalSub _ ρ L a + evalSub _ ρ L (.var j)
        rw [evalSub_upd_unused jv a (.var j) hja]; dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_same]; rfl⟩) ?_
    · intro j hj
      refine .negR (mem2D sThK pktStride u (.var j)) ?_
      refine v0Cut1 (mem2D sThK pktStride u .zero)
        (v0Cut1 (.le .zero (.var j))
          (v0ATrue (.le .zero (.var j)) rfl fun _ _ => by simp [satArithAtom])
          (v0W (v0_pkt_thK_le_true d u .zero (.var j) hu) (by v0r) (by v0r))) ?_
      exact v0NegBot (mem2D sThK pktStride u .zero) (by v0r) (by v0r)
  refine v0Cut1 (.bAll jv pktStride (.neg (.mem (.add a (.var jv)) sThK)))
    (v0W hAllZero (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (rowBV sCntThK (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm)
    (v0W (v0_numOnes_allFalse_slice_eq sThK sCntThK pktCELen pktWTerm a pktStride) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (rowBV Cnt a pktWTerm) (rowBV Cnt (.add a pktStride) pktWTerm) pktWTerm)
    (v0Cut1 (.lt (.add pktCELen .one) pktWTerm)
      (v0ATrue (.lt (.add pktCELen .one) pktWTerm) rfl fun ρ L => by
        dsimp only [satArithAtom, pktWTerm, pktCELen, pktStride, numConst, NumTerm.evalLen]
        exact decide_eq_true (by omega))
      (v0W (v0_numOnes_mono CE Cnt pktCELen pktWTerm a (.add a pktStride)) (by v0r) (by v0r))) ?_
  refine v0Cut1 (.neg (carryForm (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm))
    (v0W (v0_noCarry_row2 CE Cnt sThK sCntThK (.add a pktStride) a) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.and (.neg (carryForm (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm))
      (binLeForm (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm))
        (binSumBV (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm))
    (v0W (v0_binLe_add_mono (rowBV Cnt a pktWTerm) (rowBV Cnt (.add a pktStride) pktWTerm)
      (rowBV sCntThK a pktWTerm) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0AndL (.neg (carryForm (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm)) _ ?_
  refine v0Cut1 (binEqForm (rowBV sCntThK a pktWTerm) (rowBV sCntThK (.add a pktStride) pktWTerm) pktWTerm)
    (v0W (v0_binEq_symm (rowBV sCntThK (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm))
      (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm)
    (v0W (v0_binSum_comm (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm))
      (binSumBV (rowBV sCntThK (.add a pktStride) pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm)
    (v0Cut0 (binEqForm (rowBV Cnt a pktWTerm) (rowBV Cnt a pktWTerm) pktWTerm)
      (v0_binEq_refl (rowBV Cnt a pktWTerm) pktWTerm)
      (v0W (v0_binEq_binSum_congr (rowBV sCntThK a pktWTerm) (rowBV sCntThK (.add a pktStride) pktWTerm)
        (rowBV Cnt a pktWTerm) (rowBV Cnt a pktWTerm) pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (binEqForm (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm))
      (binSumBV (rowBV sCntThK (.add a pktStride) pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm)
    (v0W (v0_binEq_trans _ (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) _ pktWTerm)
      (by v0r) (by v0r)) ?_
  dsimp only [thGe]
  exact v0W (v0_binLe_congr_left (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm))
    (binSumBV (rowBV sCntThK (.add a pktStride) pktWTerm) (rowBV Cnt a pktWTerm))
    (binSumBV (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm) (by v0r) (by v0r)

/-- Empty-child-set contradiction when `sThK(u, 0)` holds, all `CE(u, j)` fail, and `thGe Cnt u` holds. -/
def v0_thGe_empty_contra (CE Cnt : Nat) (u : NumTerm) :
    let jv := max (max (NumTerm.mul u pktStride).maxVar pktStride.maxVar) (max pktCELen.maxVar pktWTerm.maxVar) + 1
    V0ExtProof
      [ numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CE Cnt pktCELen pktWTerm
      , .lt u (.var vF)
      , mem2D sThK pktStride u .zero
      , .bAll jv pktStride (.neg (mem2D CE pktStride u (.var jv)))
      , thGe Cnt u ]
      [] := by
  intro jv
  let a := NumTerm.mul u pktStride
  refine v0Cut1 (binLeForm (binSumBV (rowBV sCntThK (.add a pktStride) pktWTerm) (rowBV Cnt a pktWTerm))
      (binSumBV (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm)
    (v0W (show V0ExtProof [thGe Cnt u] [binLeForm
        (binSumBV (rowBV sCntThK (.add a pktStride) pktWTerm) (rowBV Cnt a pktWTerm))
        (binSumBV (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm]
      from .ax (thGe Cnt u)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.mem a sThK)
    (v0W (v0ShapeEqCond [] (fun _ hmem => nomatch hmem) (mem2D sThK pktStride u .zero) (.mem a sThK)
      ⟨rfl, fun ρ L _ => by dsimp only [mem2D, a, evalSub, NumTerm.evalLen]; omega⟩).1
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt a pktCELen)
    (v0A1' (.lt u (.var vF)) (.lt a pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, a, pktCELen, pktStride, NumTerm.evalLen] at h1 ⊢; nlinarith)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a pktStride) pktCELen)
    (v0A1' (.lt u (.var vF)) (.le (.add a pktStride) pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, a, pktCELen, pktStride, NumTerm.evalLen] at h1 ⊢; nlinarith)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le a pktCELen)
    (v0A1' (.le (.add a pktStride) pktCELen) (.le a pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, a, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a .one) (.add a pktStride))
    (v0ATrue (.le (.add a .one) (.add a pktStride)) rfl fun ρ L => by
      dsimp only [satArithAtom, a, pktStride, NumTerm.evalLen]; exact decide_eq_true (by omega)) ?_
  refine v0Cut1 (.le a pktCELen)
    (v0A1' (.lt a pktCELen) (.le a pktCELen) rfl rfl
      (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV Cnt a pktWTerm) pktWTerm)
    (v0W (v0_numOnes_allFalse_slice_eq CE Cnt pktCELen pktWTerm a pktStride) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (rowBV sCntThK (.add a .one) pktWTerm)
      (binSumBV (rowBV sCntThK a pktWTerm) oneBV) pktWTerm)
    (v0Cut1 (.and
        (.imp (.neg (.mem a sThK))
          (binEqForm (rowBV sCntThK (.add a .one) pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm))
        (.imp (.mem a sThK) (binEqForm (rowBV sCntThK (.add a .one) pktWTerm)
          (binSumBV (rowBV sCntThK a pktWTerm) oneBV) pktWTerm)))
      (v0W (v0_numOnes_step_cases sThK sCntThK pktCELen pktWTerm a) (by v0r) (by v0r))
      (v0W (buildV0ExtTT (v0EnvOf [.mem a sThK,
          .imp (.neg (.mem a sThK)) (binEqForm (rowBV sCntThK (.add a .one) pktWTerm)
            (rowBV sCntThK a pktWTerm) pktWTerm),
          binEqForm (rowBV sCntThK (.add a .one) pktWTerm)
            (binSumBV (rowBV sCntThK a pktWTerm) oneBV) pktWTerm]) 3
        [.atom 0, .and (.atom 1) (.imp (.atom 0) (.atom 2))] [.atom 2] rfl) (by v0r) (by v0r))) ?_
  refine v0Cut1 (binLeForm (rowBV sCntThK (.add a .one) pktWTerm) (rowBV sCntThK (.add a pktStride) pktWTerm) pktWTerm)
    (v0Cut1 (.lt (.add pktCELen .one) pktWTerm)
      (v0ATrue (.lt (.add pktCELen .one) pktWTerm) rfl fun ρ L => by
        dsimp only [satArithAtom, pktWTerm, pktCELen, pktStride, numConst, NumTerm.evalLen]
        exact decide_eq_true (by omega))
      (v0W (v0_numOnes_mono sThK sCntThK pktCELen pktWTerm (.add a .one) (.add a pktStride)) (by v0r) (by v0r))) ?_
  refine v0Cut1 (binLeForm (binSumBV (rowBV sCntThK a pktWTerm) oneBV)
      (rowBV sCntThK (.add a pktStride) pktWTerm) pktWTerm)
    (v0W (v0_binLe_congr_left (rowBV sCntThK (.add a .one) pktWTerm)
      (binSumBV (rowBV sCntThK a pktWTerm) oneBV)
      (rowBV sCntThK (.add a pktStride) pktWTerm) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (rowBV sCntThK (.add a pktStride) pktWTerm) (rowBV Cnt a pktWTerm) pktWTerm))
    (v0W (v0_noCarry_row2 sThK sCntThK CE Cnt (.add a pktStride) a) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.and (.neg (carryForm (binSumBV (rowBV sCntThK a pktWTerm) oneBV) (rowBV Cnt a pktWTerm) pktWTerm))
      (binLeForm (binSumBV (binSumBV (rowBV sCntThK a pktWTerm) oneBV) (rowBV Cnt a pktWTerm))
        (binSumBV (rowBV sCntThK (.add a pktStride) pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm))
    (v0W (v0_binLe_add_mono (binSumBV (rowBV sCntThK a pktWTerm) oneBV)
      (rowBV sCntThK (.add a pktStride) pktWTerm) (rowBV Cnt a pktWTerm) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0AndL (.neg (carryForm (binSumBV (rowBV sCntThK a pktWTerm) oneBV) (rowBV Cnt a pktWTerm) pktWTerm)) _ ?_
  refine v0Cut1 (binLeForm (binSumBV (binSumBV (rowBV sCntThK a pktWTerm) oneBV) (rowBV Cnt a pktWTerm))
      (binSumBV (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm)
    (v0W (v0_binLe_trans
      (binSumBV (binSumBV (rowBV sCntThK a pktWTerm) oneBV) (rowBV Cnt a pktWTerm))
      (binSumBV (rowBV sCntThK (.add a pktStride) pktWTerm) (rowBV Cnt a pktWTerm))
      (binSumBV (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm))
      (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm)
    (v0Cut0 (binEqForm (rowBV sCntThK a pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm)
      (v0_binEq_refl (rowBV sCntThK a pktWTerm) pktWTerm)
      (v0W (v0_binEq_binSum_congr (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV Cnt a pktWTerm)
        (rowBV sCntThK a pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV (rowBV sCntThK a pktWTerm) oneBV) (rowBV Cnt a pktWTerm))
      (binSumBV (binSumBV (rowBV Cnt a pktWTerm) oneBV) (rowBV sCntThK a pktWTerm)) pktWTerm)
    (v0Cut0 (binEqForm (binSumBV (binSumBV (rowBV sCntThK a pktWTerm) oneBV) (rowBV Cnt a pktWTerm))
        (binSumBV (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) oneBV) pktWTerm)
      (v0_binSum_swap23 (rowBV sCntThK a pktWTerm) oneBV (rowBV Cnt a pktWTerm) pktWTerm)
      (v0Cut0 (binEqForm (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm))
          (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm)
        (v0_binSum_comm (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm) pktWTerm)
        (v0Cut1 (binEqForm (binSumBV (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) oneBV)
            (binSumBV (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) oneBV) pktWTerm)
          (v0Cut0 (binEqForm oneBV oneBV pktWTerm) (v0_binEq_refl oneBV pktWTerm)
            (v0W (v0_binEq_binSum_congr (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm))
              (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) oneBV oneBV pktWTerm) (by v0r) (by v0r)))
          (v0Cut0 (binEqForm (binSumBV (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) oneBV)
              (binSumBV (binSumBV (rowBV Cnt a pktWTerm) oneBV) (rowBV sCntThK a pktWTerm)) pktWTerm)
            (v0_binSum_swap23 (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm) oneBV pktWTerm)
            (v0Cut1 (binEqForm (binSumBV (binSumBV (rowBV sCntThK a pktWTerm) oneBV) (rowBV Cnt a pktWTerm))
                (binSumBV (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) oneBV) pktWTerm)
              (v0W (v0_binEq_trans _ (binSumBV (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) oneBV)
                _ pktWTerm) (by v0r) (by v0r))
              (v0W (v0_binEq_trans _ (binSumBV (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) oneBV)
                _ pktWTerm) (by v0r) (by v0r))))))) ?_
  refine v0Cut1 (binLeForm (binSumBV (binSumBV (rowBV Cnt a pktWTerm) oneBV) (rowBV sCntThK a pktWTerm))
      (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm)
    (v0Cut1 (binLeForm (binSumBV (binSumBV (rowBV Cnt a pktWTerm) oneBV) (rowBV sCntThK a pktWTerm))
        (binSumBV (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm)
      (v0W (v0_binLe_congr_left _ (binSumBV (binSumBV (rowBV Cnt a pktWTerm) oneBV) (rowBV sCntThK a pktWTerm))
        (binSumBV (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm) (by v0r) (by v0r))
      (v0W (v0_binLe_congr_right _ (binSumBV (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV sCntThK a pktWTerm))
        (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (.neg (carryForm (rowBV Cnt a pktWTerm) oneBV pktWTerm))
    (v0Cut1 (.lt (.add pktCELen .one) pktWTerm)
      (v0ATrue (.lt (.add pktCELen .one) pktWTerm) rfl fun ρ L => by
        dsimp only [satArithAtom, pktWTerm, pktCELen, pktStride, numConst, NumTerm.evalLen]
        exact decide_eq_true (by omega))
      (v0Cut1 (zeroAbove (rowBV Cnt a pktWTerm) a pktWTerm)
        (v0W (v0_numOnes_zeroAbove CE Cnt pktCELen pktWTerm a) (by v0r) (by v0r))
        (v0Cut1 (zeroAbove (rowBV Cnt a pktWTerm) pktCELen pktWTerm)
          (v0W (v0_zeroAbove_mono (rowBV Cnt a pktWTerm) a pktCELen pktWTerm) (by v0r) (by v0r))
          (v0Cut1 (.neg (carryForm oneBV (rowBV Cnt a pktWTerm) pktWTerm))
            (v0W (v0_noCarry_oneBV_of_zeroAbove (rowBV Cnt a pktWTerm) pktCELen pktWTerm) (by v0r) (by v0r))
            (v0Cut1 ((carryForm oneBV (rowBV Cnt a pktWTerm) pktWTerm).iff
                (carryForm (rowBV Cnt a pktWTerm) oneBV pktWTerm))
              (v0W (v0_carry_comm oneBV (rowBV Cnt a pktWTerm) pktWTerm) (by v0r) (by v0r))
              (v0W (buildV0ExtTT (v0EnvOf [carryForm oneBV (rowBV Cnt a pktWTerm) pktWTerm,
                  carryForm (rowBV Cnt a pktWTerm) oneBV pktWTerm]) 2
                [.neg (.atom 0), .iff (.atom 0) (.atom 1)] [.neg (.atom 1)] rfl) (by v0r) (by v0r))))))) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV (rowBV Cnt a pktWTerm) oneBV) (rowBV sCntThK a pktWTerm) pktWTerm))
    (v0Cut1 (.lt (.add (.add pktCELen .one) .one) pktWTerm)
      (v0ATrue (.lt (.add (.add pktCELen .one) .one) pktWTerm) rfl fun ρ L => by
        dsimp only [satArithAtom, pktWTerm, pktCELen, pktStride, numConst, NumTerm.evalLen]
        exact decide_eq_true (by omega))
      (v0Cut1 (.lt (.add pktCELen .one) pktWTerm)
        (v0ATrue (.lt (.add pktCELen .one) pktWTerm) rfl fun ρ L => by
          dsimp only [satArithAtom, pktWTerm, pktCELen, pktStride, numConst, NumTerm.evalLen]
          exact decide_eq_true (by omega))
        (v0Cut1 (zeroAbove (rowBV Cnt a pktWTerm) a pktWTerm)
          (v0W (v0_numOnes_zeroAbove CE Cnt pktCELen pktWTerm a) (by v0r) (by v0r))
          (v0Cut1 (zeroAbove (rowBV Cnt a pktWTerm) pktCELen pktWTerm)
            (v0W (v0_zeroAbove_mono (rowBV Cnt a pktWTerm) a pktCELen pktWTerm) (by v0r) (by v0r))
            (v0Cut1 (zeroAbove (binSumBV (rowBV Cnt a pktWTerm) oneBV) (.add pktCELen .one) pktWTerm)
              (v0W (v0_zeroAbove_add_one (rowBV Cnt a pktWTerm) pktCELen pktWTerm) (by v0r) (by v0r))
              (v0Cut1 (zeroAbove (rowBV sCntThK a pktWTerm) a pktWTerm)
                (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm a) (by v0r) (by v0r))
                (v0Cut1 (zeroAbove (rowBV sCntThK a pktWTerm) pktCELen pktWTerm)
                  (v0W (v0_zeroAbove_mono (rowBV sCntThK a pktWTerm) a pktCELen pktWTerm) (by v0r) (by v0r))
                  (v0Cut1 (zeroAbove (rowBV sCntThK a pktWTerm) (.add pktCELen .one) pktWTerm)
                    (v0Cut1 (.le pktCELen (.add pktCELen .one))
                      (v0ATrue (.le pktCELen (.add pktCELen .one)) rfl fun ρ L => by
                        dsimp only [satArithAtom, pktCELen, pktStride, NumTerm.evalLen]
                        exact decide_eq_true (by omega))
                      (v0W (v0_zeroAbove_mono (rowBV sCntThK a pktWTerm) pktCELen (.add pktCELen .one) pktWTerm)
                        (by v0r) (by v0r)))
                    (v0Cut1 (.and (.neg (carryForm (binSumBV (rowBV Cnt a pktWTerm) oneBV)
                          (rowBV sCntThK a pktWTerm) pktWTerm))
                        (zeroAbove (binSumBV (binSumBV (rowBV Cnt a pktWTerm) oneBV)
                          (rowBV sCntThK a pktWTerm)) (.add (.add pktCELen .one) .one) pktWTerm))
                      (v0W (v0_zeroAbove_binSum_noOverflow (binSumBV (rowBV Cnt a pktWTerm) oneBV)
                        (rowBV sCntThK a pktWTerm) (.add pktCELen .one) pktWTerm) (by v0r) (by v0r))
                      (v0AndL (.neg (carryForm (binSumBV (rowBV Cnt a pktWTerm) oneBV)
                        (rowBV sCntThK a pktWTerm) pktWTerm))
                        (zeroAbove (binSumBV (binSumBV (rowBV Cnt a pktWTerm) oneBV)
                          (rowBV sCntThK a pktWTerm)) (.add (.add pktCELen .one) .one) pktWTerm)
                        (v0W (.ax (.neg (carryForm (binSumBV (rowBV Cnt a pktWTerm) oneBV)
                          (rowBV sCntThK a pktWTerm) pktWTerm))) (by v0r) (by v0r)))))))))))) ?_
  refine v0Cut1 (.neg (carryForm (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm))
    (v0W (v0_noCarry_row2 CE Cnt sThK sCntThK a a) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (binSumBV (rowBV Cnt a pktWTerm) oneBV) (rowBV Cnt a pktWTerm) pktWTerm)
    (v0W (v0_binLe_add_cancel (binSumBV (rowBV Cnt a pktWTerm) oneBV) (rowBV Cnt a pktWTerm)
      (rowBV sCntThK a pktWTerm) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero pktWTerm)
    (v0ATrue (.lt .zero pktWTerm) rfl fun ρ L => by
      dsimp only [satArithAtom, pktWTerm, pktCELen, pktStride, numConst, NumTerm.evalLen]
      exact decide_eq_true (by omega)) ?_
  exact v0W (v0_binLe_succ_self_contra (rowBV Cnt a pktWTerm) pktWTerm) (by v0r) (by v0r)

/-! ### Part 2: Inductive Level-by-Level Semantics `semAtLevel` in `VTC⁰` -/

/-- Transfers `thGe Cnt₁ u` to `thGe Cnt₂ u` when child-evaluation masks `CE₁` and `CE₂` agree on row `u`. -/
def v0_thGe_congr_two_cnt (CE₁ Cnt₁ CE₂ Cnt₂ : Nat) (u : NumTerm) :
    let a := NumTerm.mul u pktStride
    let jv := max (max a.maxVar a.maxVar)
      (max (max pktCELen.maxVar pktCELen.maxVar) (max pktStride.maxVar pktWTerm.maxVar)) + 1
    V0ExtProof
      [ numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CE₁ Cnt₁ pktCELen pktWTerm
      , numOnesForm CE₂ Cnt₂ pktCELen pktWTerm
      , .lt u (.var vF)
      , thGe Cnt₁ u
      , .bAll jv pktStride (.iff (mem2D CE₁ pktStride u (.var jv)) (mem2D CE₂ pktStride u (.var jv))) ]
      [ thGe Cnt₂ u ] := by
  intro a jv
  let k1 := rowBV sCntThK (.add a pktStride) pktWTerm
  let k0 := rowBV sCntThK a pktWTerm
  let c1₁ := rowBV Cnt₁ (.add a pktStride) pktWTerm
  let c0₁ := rowBV Cnt₁ a pktWTerm
  let c1₂ := rowBV Cnt₂ (.add a pktStride) pktWTerm
  let c0₂ := rowBV Cnt₂ a pktWTerm
  refine v0Cut1 (binLeForm (binSumBV k1 c0₁) (binSumBV c1₁ k0) pktWTerm)
    (v0W (show V0ExtProof [thGe Cnt₁ u] [binLeForm (binSumBV k1 c0₁) (binSumBV c1₁ k0) pktWTerm]
      from .ax (thGe Cnt₁ u)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a pktStride) pktCELen)
    (v0A1' (.lt u (.var vF)) (.le (.add a pktStride) pktCELen) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, a, pktCELen, pktStride, NumTerm.evalLen] at h1 ⊢; nlinarith)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le a pktCELen)
    (v0A1' (.le (.add a pktStride) pktCELen) (.le a pktCELen) rfl rfl
      (fun ρ L h1 => by dsimp only [satArithAtomP, a, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV c1₁ c0₂) (binSumBV c1₂ c0₁) pktWTerm)
    (v0W (v0_numOnes_slice_sum_eq CE₁ Cnt₁ pktCELen CE₂ Cnt₂ pktCELen a a pktStride pktWTerm)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV c1₁ k0) c0₂ pktWTerm))
    (v0Cut1 (.and (.neg (carryForm c1₁ k0 pktWTerm)) (.neg (carryForm (binSumBV c1₁ k0) c0₂ pktWTerm)))
      (v0W (v0_zeroAbove_noCarry_2_row CE₁ Cnt₁ sThK sCntThK CE₂ Cnt₂ (.add a pktStride) a a)
        (by v0r) (by v0r))
      (v0AndL (.neg (carryForm c1₁ k0 pktWTerm)) (.neg (carryForm (binSumBV c1₁ k0) c0₂ pktWTerm))
        (v0W (.ax (.neg (carryForm (binSumBV c1₁ k0) c0₂ pktWTerm))) (by v0r) (by v0r)))) ?_
  refine v0Cut1 (binLeForm (binSumBV (binSumBV k1 c0₁) c0₂) (binSumBV (binSumBV c1₁ k0) c0₂) pktWTerm)
    (v0Cut1 (.and (.neg (carryForm (binSumBV k1 c0₁) c0₂ pktWTerm))
        (binLeForm (binSumBV (binSumBV k1 c0₁) c0₂) (binSumBV (binSumBV c1₁ k0) c0₂) pktWTerm))
      (v0W (v0_binLe_add_mono (binSumBV k1 c0₁) (binSumBV c1₁ k0) c0₂ pktWTerm) (by v0r) (by v0r))
      (v0AndL (.neg (carryForm (binSumBV k1 c0₁) c0₂ pktWTerm)) _
        (v0W (.ax (binLeForm (binSumBV (binSumBV k1 c0₁) c0₂)
          (binSumBV (binSumBV c1₁ k0) c0₂) pktWTerm)) (by v0r) (by v0r)))) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV k1 c0₁) c0₂) (binSumBV (binSumBV k1 c0₂) c0₁) pktWTerm)
    (v0W (v0_binSum_swap23 k1 c0₁ c0₂ pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV c1₁ k0) c0₂) (binSumBV (binSumBV c1₁ c0₂) k0) pktWTerm)
    (v0W (v0_binSum_swap23 c1₁ k0 c0₂ pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV c1₁ c0₂) k0) (binSumBV (binSumBV c1₂ c0₁) k0) pktWTerm)
    (v0Cut0 (binEqForm k0 k0 pktWTerm) (v0_binEq_refl k0 pktWTerm)
      (v0W (v0_binEq_binSum_congr (binSumBV c1₁ c0₂) (binSumBV c1₂ c0₁) k0 k0 pktWTerm)
        (by v0r) (by v0r))) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV c1₂ c0₁) k0) (binSumBV (binSumBV c1₂ k0) c0₁) pktWTerm)
    (v0W (v0_binSum_swap23 c1₂ c0₁ k0 pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV c1₁ k0) c0₂) (binSumBV (binSumBV c1₂ k0) c0₁) pktWTerm)
    (v0Cut1 (binEqForm (binSumBV (binSumBV c1₁ k0) c0₂) (binSumBV (binSumBV c1₂ c0₁) k0) pktWTerm)
      (v0W (v0_binEq_trans (binSumBV (binSumBV c1₁ k0) c0₂) (binSumBV (binSumBV c1₁ c0₂) k0)
        (binSumBV (binSumBV c1₂ c0₁) k0) pktWTerm) (by v0r) (by v0r))
      (v0W (v0_binEq_trans (binSumBV (binSumBV c1₁ k0) c0₂) (binSumBV (binSumBV c1₂ c0₁) k0)
        (binSumBV (binSumBV c1₂ k0) c0₁) pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (binLeForm (binSumBV (binSumBV k1 c0₂) c0₁) (binSumBV (binSumBV c1₁ k0) c0₂) pktWTerm)
    (v0W (v0_binLe_congr_left (binSumBV (binSumBV k1 c0₁) c0₂)
      (binSumBV (binSumBV k1 c0₂) c0₁) (binSumBV (binSumBV c1₁ k0) c0₂) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (binSumBV (binSumBV k1 c0₂) c0₁) (binSumBV (binSumBV c1₂ k0) c0₁) pktWTerm)
    (v0W (v0_binLe_congr_right (binSumBV (binSumBV k1 c0₂) c0₁)
      (binSumBV (binSumBV c1₁ k0) c0₂) (binSumBV (binSumBV c1₂ k0) c0₁) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV k1 c0₂) c0₁ pktWTerm))
    (v0Cut1 (.and (.neg (carryForm k1 c0₂ pktWTerm)) (.neg (carryForm (binSumBV k1 c0₂) c0₁ pktWTerm)))
      (v0W (v0_zeroAbove_noCarry_2_row sThK sCntThK CE₂ Cnt₂ CE₁ Cnt₁ (.add a pktStride) a a)
        (by v0r) (by v0r))
      (v0AndL (.neg (carryForm k1 c0₂ pktWTerm)) (.neg (carryForm (binSumBV k1 c0₂) c0₁ pktWTerm))
        (v0W (.ax (.neg (carryForm (binSumBV k1 c0₂) c0₁ pktWTerm))) (by v0r) (by v0r)))) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV c1₂ k0) c0₁ pktWTerm))
    (v0Cut1 (.and (.neg (carryForm c1₂ k0 pktWTerm)) (.neg (carryForm (binSumBV c1₂ k0) c0₁ pktWTerm)))
      (v0W (v0_zeroAbove_noCarry_2_row CE₂ Cnt₂ sThK sCntThK CE₁ Cnt₁ (.add a pktStride) a a)
        (by v0r) (by v0r))
      (v0AndL (.neg (carryForm c1₂ k0 pktWTerm)) (.neg (carryForm (binSumBV c1₂ k0) c0₁ pktWTerm))
        (v0W (.ax (.neg (carryForm (binSumBV c1₂ k0) c0₁ pktWTerm))) (by v0r) (by v0r)))) ?_
  dsimp only [thGe]
  exact v0W (v0_binLe_add_cancel (binSumBV k1 c0₂) (binSumBV c1₂ k0) c0₁ pktWTerm) (by v0r) (by v0r)

private theorem sameShape_iff {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {A A' B B' : SigmaB0Form}
    (hA : SameArithShapeEnv C s₁ s₂ A A') (hB : SameArithShapeEnv C s₁ s₂ B B') :
    SameArithShapeEnv C s₁ s₂ (A.iff B) (A'.iff B') :=
  ⟨⟨hA, hB⟩, ⟨hB, hA⟩⟩

private def v0IffIntro {Γ Δ : List SigmaB0Form} (A B : SigmaB0Form)
    (h1 : V0ExtProof (A :: Γ) (B :: Δ)) (h2 : V0ExtProof (B :: Γ) (A :: Δ)) :
    V0ExtProof Γ (.iff A B :: Δ) :=
  .andR (A.imp B) (B.imp A) (v0ImpR A B h1) (v0ImpR B A h2)

private def v0BAllUseMem {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ φs : SigmaB0Form)
    (hmem : .bAll x b φ ∈ Γ)
    (hsh : SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var φ φs)
    (hlt : V0ExtProof Γ (.lt s b :: Δ)) (hcont : V0ExtProof (φs :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  v0Cut1 (.bAll x b φ)
    (v0W (.ax (.bAll x b φ)) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hmem) (fun _ h => h))
    (v0BAllUse x b s φ φs hsh hlt hcont)

private theorem sameShape_valDef0_var (x : Nat) (u : NumTerm) (hx : vN < x) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x u) NumTerm.var (valDef0 (.var x)) (valDef0 u) := by
  dsimp only [valDef0]
  have hx1 : max (NumTerm.var x).maxVar vN + 1 = x + 1 := by
    dsimp only [NumTerm.maxVar]; omega
  set v₂ := max u.maxVar vN + 1
  have hx0 : ∀ ρ L, evalSub (updateEnv NumTerm.var x u) ρ L (.var x) = evalSub NumTerm.var ρ L u :=
    fun ρ L => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]
  have hN : ∀ ρ L, evalSub (updateEnv NumTerm.var x u) ρ L (.var vN) =
      evalSub NumTerm.var ρ L (.var vN) := fun ρ L => by
    dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
  refine ⟨⟨rfl, fun ρ L _ => hx0 ρ L⟩, ⟨⟨rfl, fun ρ L _ => hx0 ρ L⟩, ⟨fun ρ L _ => hN ρ L, fun sv => ?_⟩⟩⟩
  have hN' : ∀ ρ L, evalSub (updateEnv (updateEnv NumTerm.var x u) (max (NumTerm.var x).maxVar vN + 1) sv)
      ρ L (.var vN) = evalSub (updateEnv NumTerm.var v₂ sv) ρ L (.var vN) := fun ρ L => by
    dsimp only [evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (by rw [hx1]; omega), updateEnv_ne _ _ (by omega),
        updateEnv_ne _ _ (by dsimp only [v₂]; omega)]
  have hu' : ∀ ρ L, evalSub (updateEnv (updateEnv NumTerm.var x u) (max (NumTerm.var x).maxVar vN + 1) sv)
      ρ L (.var x) = evalSub (updateEnv NumTerm.var v₂ sv) ρ L u := fun ρ L => by
    dsimp only [evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (by rw [hx1]; omega), updateEnv_same]
    change evalSub NumTerm.var ρ L u = evalSub (updateEnv NumTerm.var v₂ sv) ρ L u
    rw [evalSub_upd_unused v₂ u sv (numTermHasVar_of_maxVar_lt _ _ (by dsimp only [v₂]; omega))]
  have hv' : ∀ ρ L, evalSub (updateEnv (updateEnv NumTerm.var x u) (max (NumTerm.var x).maxVar vN + 1) sv)
      ρ L (.var (max (NumTerm.var x).maxVar vN + 1)) =
      evalSub (updateEnv NumTerm.var v₂ sv) ρ L (.var v₂) := fun ρ L => by
    dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact ⟨mem2D_shape sVarLit (fun ρ L _ => hN' ρ L) (fun ρ L _ => hu' ρ L) (fun ρ L _ => hv' ρ L),
    ⟨rfl, fun ρ L _ => hv' ρ L⟩⟩

private theorem sameShape_valDefSucc_var (d ℓ Vprev CEprev Cntprev x : Nat) (u : NumTerm)
    (hxF : vF < x) (hxSm : vSm1 < x) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x u) NumTerm.var
      (valDefSucc d ℓ Vprev CEprev Cntprev (.var x)) (valDefSucc d ℓ Vprev CEprev Cntprev u) := by
  dsimp only [valDefSucc]
  have hx0 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var x u) ρ L (.var x) = evalSub NumTerm.var ρ L u :=
    fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]
  have hd : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var x u) ρ L (numConst (d + 1)) =
        evalSub NumTerm.var ρ L (numConst (d + 1)) := fun ρ L _ => by
    rw [evalSub_upd_unused x (numConst (d + 1)) u (numConst_hasVar x (d + 1))]
  have hl : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var x u) ρ L (numConst ℓ) =
        evalSub NumTerm.var ρ L (numConst ℓ) := fun ρ L _ => by
    rw [evalSub_upd_unused x (numConst ℓ) u (numConst_hasVar x ℓ)]
  have hdLe : SameArithShapeEnv [] (updateEnv NumTerm.var x u) NumTerm.var
      (mem2D sDepthLe (numConst (d + 1)) (.var x) (numConst ℓ))
      (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ)) :=
    mem2D_shape sDepthLe hd hx0 hl
  have hSm : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var x u) ρ L (.var vSm1) = evalSub NumTerm.var ρ L (.var vSm1) :=
    fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
  have hF : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var x u) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
    fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
  exact ⟨⟨hdLe, ⟨rfl, hx0⟩⟩, ⟨hdLe, sameArithShapeEnv_gateEval CEprev Cntprev hx0 hSm hF⟩⟩

private theorem sameShape_semAtLevel_var (d ℓ V CE Cnt x : Nat) (u : NumTerm)
    (hxN : vN < x) (hxF : vF < x) (hxSm : vSm1 < x) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x u) NumTerm.var
      (.imp (mem2D sDepthLe (numConst (d + 1)) (.var x) (numConst ℓ)) (semNodeBody V CE Cnt (.var x)))
      (.imp (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ)) (semNodeBody V CE Cnt u)) := by
  have hx0 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var x u) ρ L (.var x) = evalSub NumTerm.var ρ L u :=
    fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]
  have hd : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var x u) ρ L (numConst (d + 1)) =
        evalSub NumTerm.var ρ L (numConst (d + 1)) := fun ρ L _ => by
    rw [evalSub_upd_unused x (numConst (d + 1)) u (numConst_hasVar x (d + 1))]
  have hl : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var x u) ρ L (numConst ℓ) =
        evalSub NumTerm.var ρ L (numConst ℓ) := fun ρ L _ => by
    rw [evalSub_upd_unused x (numConst ℓ) u (numConst_hasVar x ℓ)]
  have hN : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var x u) ρ L (.var vN) = evalSub NumTerm.var ρ L (.var vN) :=
    fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
  have hF : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var x u) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
    fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
  have hSm : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var x u) ρ L (.var vSm1) = evalSub NumTerm.var ρ L (.var vSm1) :=
    fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
  exact ⟨mem2D_shape sDepthLe hd hx0 hl, sameArithShapeEnv_semNodeBody V CE Cnt hx0 hN hF hSm⟩

private theorem le_maxVar_valDef0_45 :
    46 ≤ (SigmaB0Form.bAll 45 (.var vF) (.iff (.mem (.var 45) (sVal 0)) (valDef0 (.var 45)))).maxVar := by
  dsimp only [valDef0, mem2D]
  simp only [SigmaB0Form.maxVar, maxVar_iff, NumTerm.maxVar]
  omega

private theorem le_maxVar_valDefSucc_45 (d ℓ Vprev CEprev Cntprev V : Nat) :
    46 ≤ (SigmaB0Form.bAll 45 (.var vF)
      (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))).maxVar := by
  dsimp only [valDefSucc, gateEval, mem2D]
  simp only [SigmaB0Form.maxVar, maxVar_iff, NumTerm.maxVar]
  omega

private def v0_semNodeBody_zero (d : Nat) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof
      [ pktValidCode d
      , .lt u (.var vF)
      , mem2D sDepthLe (numConst (d + 1)) u .zero
      , .iff (.mem u (sVal 0)) (valDef0 u) ]
      [ semNodeBody (sVal 0) (sCE 0) (sCnt 0) u ] := by
  let exLit : SigmaB0Form :=
    let vv := max u.maxVar vN + 1
    .bEx vv (.var vN) (.and (mem2D sVarLit (.var vN) u (.var vv)) (.mem (.var vv) sAlpha))
  dsimp only [semNodeBody, andListForm]
  refine .andR (semVarBody (sVal 0) u) _ ?_
    (.andR (semC0Body (sVal 0) u) _ ?_
      (.andR (semC1Body (sVal 0) u) _ ?_
        (.andR (semAndBody (sVal 0) (sCE 0) u) _ ?_
          (.andR (semOrBody (sVal 0) (sCE 0) u) (semThBody (sVal 0) (sCnt 0) u) ?_ ?_))))
  · refine v0ImpR (.mem u sKindVar) (.iff (nodeVal (sVal 0) u) exLit) ?_
    refine v0Cut1 (.neg (.mem u sKindNeg))
      (v0W (v0_pkt_nonNeg_of_posKind d sKindVar u hu (Or.inl rfl)) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.iff (nodeVal (sVal 0) u) (.mem u (sVal 0)))
      (v0W (v0_pkt_nonNeg_nodeVal_iff d (sVal 0) u hu) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.neg (.mem u sKindC1))
      (.negR (.mem u sKindC1)
        (v0W (v0_pkt_two_kinds_bot d sKindVar sKindC1 u hu 1 (by decide) false rfl) (by v0r) (by v0r))) ?_
    dsimp only [valDef0, exLit]
    exact v0W (buildV0ExtTT (v0EnvOf [
        nodeVal (sVal 0) u, .mem u (sVal 0), .mem u sKindC1, .mem u sKindVar, exLit]) 5
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.or (.atom 2) (.and (.atom 3) (.atom 4))),
       .neg (.atom 2), .atom 3] [.iff (.atom 0) (.atom 4)] rfl) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem u sKindNeg)) (.mem u sKindC0)) (.neg (nodeVal (sVal 0) u)) ?_
    refine v0AndL (.neg (.mem u sKindNeg)) (.mem u sKindC0) ?_
    refine v0Cut1 (.iff (nodeVal (sVal 0) u) (.mem u (sVal 0)))
      (v0W (v0_pkt_nonNeg_nodeVal_iff d (sVal 0) u hu) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.neg (.mem u sKindC1))
      (.negR (.mem u sKindC1)
        (v0W (v0_pkt_two_kinds_bot d sKindC0 sKindC1 u hu 6 (by decide) false rfl) (by v0r) (by v0r))) ?_
    refine v0Cut1 (.neg (.mem u sKindVar))
      (.negR (.mem u sKindVar)
        (v0W (v0_pkt_two_kinds_bot d sKindC0 sKindVar u hu 0 (by decide) true rfl) (by v0r) (by v0r))) ?_
    dsimp only [valDef0, exLit]
    exact v0W (buildV0ExtTT (v0EnvOf [
        nodeVal (sVal 0) u, .mem u (sVal 0), .mem u sKindC1, .mem u sKindVar, exLit]) 5
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.or (.atom 2) (.and (.atom 3) (.atom 4))),
       .neg (.atom 2), .neg (.atom 3)] [.neg (.atom 0)] rfl) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem u sKindNeg)) (.mem u sKindC1)) (nodeVal (sVal 0) u) ?_
    refine v0AndL (.neg (.mem u sKindNeg)) (.mem u sKindC1) ?_
    refine v0Cut1 (.iff (nodeVal (sVal 0) u) (.mem u (sVal 0)))
      (v0W (v0_pkt_nonNeg_nodeVal_iff d (sVal 0) u hu) (by v0r) (by v0r)) ?_
    dsimp only [valDef0, exLit]
    exact v0W (buildV0ExtTT (v0EnvOf [
        nodeVal (sVal 0) u, .mem u (sVal 0), .mem u sKindC1, .and (.mem u sKindVar) exLit]) 4
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.or (.atom 2) (.atom 3)), .atom 2]
      [.atom 0] rfl) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem u sKindNeg)) (.mem u sKindAnd)) _ ?_
    refine v0AndL (.neg (.mem u sKindNeg)) (.mem u sKindAnd) ?_
    exact v0W (v0_pkt_nonbase_not_depth0 d sKindAnd u hu (Or.inl rfl)) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem u sKindNeg)) (.mem u sKindOr)) _ ?_
    refine v0AndL (.neg (.mem u sKindNeg)) (.mem u sKindOr) ?_
    exact v0W (v0_pkt_nonbase_not_depth0 d sKindOr u hu (Or.inr (Or.inl rfl))) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem u sKindNeg)) (.mem u sKindTh)) _ ?_
    refine v0AndL (.neg (.mem u sKindNeg)) (.mem u sKindTh) ?_
    exact v0W (v0_pkt_nonbase_not_depth0 d sKindTh u hu (Or.inr (Or.inr rfl))) (by v0r) (by v0r)

/-- Base-level `semAtLevel d 0` from `pktValidCode d` and `sVal 0` comprehension. -/
def v0_semAtLevel_zero (d : Nat) :
    V0ExtProof
      [ pktValidCode d
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) (sVal 0)) (valDef0 (.var 45))) ]
      [ semAtLevel d 0 (sVal 0) (sCE 0) (sCnt 0) ] := by
  refine v0BAllIntro 40 (.var vF)
    (.imp (mem2D sDepthLe (numConst (d + 1)) (.var 40) (numConst 0))
      (semNodeBody (sVal 0) (sCE 0) (sCnt 0) (.var 40)))
    (fun z => .imp (mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst 0))
      (semNodeBody (sVal 0) (sCE 0) (sCnt 0) (.var z))) ?_ ?_
  · intro z _
    exact sameShape_semAtLevel_var d 0 (sVal 0) (sCE 0) (sCnt 0) 40 (.var z)
      (by dsimp only [vN]; omega) (by dsimp only [vF]; omega) (by dsimp only [vSm1]; omega)
  · intro z hz
    have hz46 : 46 < z := by
      have h46 := le_maxVar_valDef0_45
      have hm := listMaxVar_mem
        [pktValidCode d, .bAll 45 (.var vF) (.iff (.mem (.var 45) (sVal 0)) (valDef0 (.var 45)))]
        (.bAll 45 (.var vF) (.iff (.mem (.var 45) (sVal 0)) (valDef0 (.var 45)))) (by simp)
      have hm' : (SigmaB0Form.bAll 45 (.var vF) (.iff (.mem (.var 45) (sVal 0)) (valDef0 (.var 45)))).maxVar < z :=
        Nat.lt_of_le_of_lt (Nat.le_trans hm (Nat.le_trans (Nat.le_max_left _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hz
      omega
    clear hz
    have hcz : cleanTerm (.var z) := cleanTerm_var (Or.inr (by omega))
    refine v0ImpR (mem2D sDepthLe (numConst (d + 1)) (.var z) .zero)
      (semNodeBody (sVal 0) (sCE 0) (sCnt 0) (.var z)) ?_
    refine v0BAllUseMem 45 (.var vF) (.var z)
      (.iff (.mem (.var 45) (sVal 0)) (valDef0 (.var 45)))
      (.iff (.mem (.var z) (sVal 0)) (valDef0 (.var z)))
      (by simp)
      (sameShape_iff ⟨rfl, fun ρ L _ => by
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩
        (sameShape_valDef0_var 45 (.var z) (by dsimp only [vN]; omega)))
      (v0W (.ax (.lt (.var z) (.var vF))) (by v0r) (by v0r)) ?_
    exact v0W (v0_semNodeBody_zero d (.var z) hcz) (by v0r) (by v0r)

private theorem sigmaB0MaxStrVar_iff_imp (φ ψ : SigmaB0Form) :
    sigmaB0MaxStrVar (φ.imp ψ) = max (sigmaB0MaxStrVar φ) (sigmaB0MaxStrVar ψ) ∧
    sigmaB0MaxStrVar (φ.iff ψ) = max (sigmaB0MaxStrVar φ) (sigmaB0MaxStrVar ψ) := by
  simp only [SigmaB0Form.imp, SigmaB0Form.iff, sigmaB0MaxStrVar]
  exact ⟨trivial, by rw [max_comm (sigmaB0MaxStrVar ψ) (sigmaB0MaxStrVar φ), max_self]⟩

private theorem sigmaB0MaxStrVar_xorForm (φ ψ : SigmaB0Form) :
    sigmaB0MaxStrVar (φ.xorForm ψ) = max (sigmaB0MaxStrVar φ) (sigmaB0MaxStrVar ψ) := by
  dsimp only [SigmaB0Form.xorForm, sigmaB0MaxStrVar]
  omega

private theorem sigmaB0MaxStrVar_carryForm_loc (A B : BitVecForm) (k : NumTerm) (M : Nat)
    (hA : ∀ t, sigmaB0MaxStrVar (A.bitAt t) ≤ max M (numTermMaxStrVar t))
    (hB : ∀ t, sigmaB0MaxStrVar (B.bitAt t) ≤ max M (numTermMaxStrVar t))
    (hk : numTermMaxStrVar k ≤ M) :
    sigmaB0MaxStrVar (carryForm A B k) ≤ M := by
  let j := max (max A.boundVar B.boundVar) k.maxVar + 1
  let r := j + 1
  have hA1 : sigmaB0MaxStrVar (A.bitAt (.var j)) ≤ M := by
    have h := hA (.var j); dsimp only [numTermMaxStrVar] at h; omega
  have hB1 : sigmaB0MaxStrVar (B.bitAt (.var j)) ≤ M := by
    have h := hB (.var j); dsimp only [numTermMaxStrVar] at h; omega
  have hA2 : sigmaB0MaxStrVar (A.bitAt (.var r)) ≤ M := by
    have h := hA (.var r); dsimp only [numTermMaxStrVar] at h; omega
  have hB2 : sigmaB0MaxStrVar (B.bitAt (.var r)) ≤ M := by
    have h := hB (.var r); dsimp only [numTermMaxStrVar] at h; omega
  dsimp only [carryForm, SigmaB0Form.imp, sigmaB0MaxStrVar]
  exact max_le hk (max_le (max_le hA1 hB1) (max_le hk (max_le (Nat.zero_le _) (max_le hA2 hB2))))

private theorem sigmaB0MaxStrVar_rowBV_loc (X : Nat) (r w : NumTerm) (M : Nat)
    (hX : X ≤ M) (hr : numTermMaxStrVar r ≤ M) (hw : numTermMaxStrVar w ≤ M) :
    ∀ t, sigmaB0MaxStrVar ((rowBV X r w).bitAt t) ≤ max M (numTermMaxStrVar t) := fun t => by
  rw [rowBV_bitAt]
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar]
  omega

private theorem sigmaB0MaxStrVar_numOnesForm (X Y : Nat) (nTerm wTerm : NumTerm)
    (hX : X ≤ Y) (hn : numTermMaxStrVar nTerm ≤ Y) (hw : numTermMaxStrVar wTerm ≤ Y) :
    sigmaB0MaxStrVar (numOnesForm X Y nTerm wTerm) ≤ Y := by
  dsimp only [numOnesForm]
  have hBinEq : ∀ A B : BitVecForm,
      (∀ t, sigmaB0MaxStrVar (A.bitAt t) ≤ max Y (numTermMaxStrVar t)) →
      (∀ t, sigmaB0MaxStrVar (B.bitAt t) ≤ max Y (numTermMaxStrVar t)) →
      sigmaB0MaxStrVar (binEqForm A B wTerm) ≤ Y := fun A B hA hB => by
    dsimp only [binEqForm, sigmaB0MaxStrVar]
    rw [(sigmaB0MaxStrVar_iff_imp _ _).2]
    let k := max (max A.boundVar B.boundVar) wTerm.maxVar + 1
    have ha : sigmaB0MaxStrVar (A.bitAt (.var k)) ≤ Y := by
      have h := hA (.var k); dsimp only [numTermMaxStrVar] at h; omega
    have hb : sigmaB0MaxStrVar (B.bitAt (.var k)) ≤ Y := by
      have h := hB (.var k); dsimp only [numTermMaxStrVar] at h; omega
    dsimp only [k] at ha hb
    omega
  have hZeroBV : ∀ t, sigmaB0MaxStrVar (zeroBV.bitAt t) ≤ max Y (numTermMaxStrVar t) := fun _ =>
    Nat.zero_le _
  have hr0 := sigmaB0MaxStrVar_rowBV_loc Y .zero wTerm Y (le_refl _) (Nat.zero_le _) hw
  have hri := sigmaB0MaxStrVar_rowBV_loc Y (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm Y
    (le_refl _) (by dsimp only [numTermMaxStrVar]; omega) hw
  have hri1 := sigmaB0MaxStrVar_rowBV_loc Y
    (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm Y
    (le_refl _) (by dsimp only [numTermMaxStrVar]; omega) hw
  have hBaseEq := hBinEq (rowBV Y .zero wTerm) zeroBV hr0 hZeroBV
  have hStepEq := hBinEq (rowBV Y (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm)
    (rowBV Y (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm) hri1 hri
  have hStepSucc : sigmaB0MaxStrVar
      (binSuccForm (rowBV Y (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm)
        (rowBV Y (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm) wTerm) ≤ Y := by
    dsimp only [binSuccForm, sigmaB0MaxStrVar]
    rw [(sigmaB0MaxStrVar_iff_imp _ _).2, sigmaB0MaxStrVar_xorForm]
    let k := max (max (rowBV Y (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm).boundVar
      (rowBV Y (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm).boundVar) wTerm.maxVar + 1
    have hb1 : sigmaB0MaxStrVar
        ((rowBV Y (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm).bitAt (.var k)) ≤ Y := by
      have h := hri1 (.var k); dsimp only [numTermMaxStrVar] at h; omega
    have ha1 : sigmaB0MaxStrVar
        ((rowBV Y (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm).bitAt (.var k)) ≤ Y := by
      have h := hri (.var k); dsimp only [numTermMaxStrVar] at h; omega
    have ha2 : sigmaB0MaxStrVar
        ((rowBV Y (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm).bitAt (.var (k + 1))) ≤ Y := by
      have h := hri (.var (k + 1)); dsimp only [numTermMaxStrVar] at h; omega
    dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar] at ha2 ⊢
    dsimp only [k] at hb1 ha1 ha2
    omega
  dsimp only [sigmaB0MaxStrVar, SigmaB0Form.imp, numTermMaxStrVar]
  omega

private def v0_valSucc_depthLe_iff (d ℓ Vprev CEprev Cntprev V : Nat) (b : NumTerm)
    (hbF : vF < 45) (hbSm : vSm1 < 45) :
    V0ExtProof
      [ .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt b (.var vF)
      , mem2D sDepthLe (numConst (d + 1)) b (numConst ℓ) ]
      [ .iff (.mem b V) (.mem b Vprev) ] := by
  refine v0BAllUse 45 (.var vF) b
    (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
    (.iff (.mem b V) (valDefSucc d ℓ Vprev CEprev Cntprev b))
    (sameShape_iff ⟨rfl, fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩
      (sameShape_valDefSucc_var d ℓ Vprev CEprev Cntprev 45 b hbF hbSm))
    (v0W (.ax (.lt b (.var vF))) (by v0r) (by v0r)) ?_
  dsimp only [valDefSucc]
  exact v0W (buildV0ExtTT (v0EnvOf [
      .mem b V,
      mem2D sDepthLe (numConst (d + 1)) b (numConst ℓ),
      .mem b Vprev,
      gateEval CEprev Cntprev b]) 4
    [.iff (.atom 0) (.or (.and (.atom 1) (.atom 2)) (.and (.neg (.atom 1)) (.atom 3))), .atom 1]
    [.iff (.atom 0) (.atom 2)] rfl) (by v0r) (by v0r)

private theorem mem3D_shape {C : List SigmaB0Form} {r₁ r₂ : Nat → NumTerm} (X : Nat)
    {s₁ s₂ t₁ t₂ i₁ i₂ j₁ j₂ k₁ k₂ : NumTerm}
    (hs1 : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L s₁ = evalSub r₂ ρ L t₁)
    (hs2 : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L s₂ = evalSub r₂ ρ L t₂)
    (hi : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L i₁ = evalSub r₂ ρ L i₂)
    (hj : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L j₁ = evalSub r₂ ρ L j₂)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L k₁ = evalSub r₂ ρ L k₂) :
    SameArithShapeEnv C r₁ r₂ (mem3D X s₁ s₂ i₁ j₁ k₁) (mem3D X t₁ t₂ i₂ j₂ k₂) :=
  ⟨rfl, fun ρ L hC => by
    change ((evalSub r₁ ρ L i₁ * evalSub r₁ ρ L s₁ + evalSub r₁ ρ L j₁) * evalSub r₁ ρ L s₂ +
        evalSub r₁ ρ L k₁) =
      ((evalSub r₂ ρ L i₂ * evalSub r₂ ρ L t₁ + evalSub r₂ ρ L j₂) * evalSub r₂ ρ L t₂ +
        evalSub r₂ ρ L k₂)
    rw [hs1 ρ L hC, hs2 ρ L hC, hi ρ L hC, hj ρ L hC, hk ρ L hC]⟩

private theorem lt_of_mem_bex {b : NumTerm} {φ ψ : SigmaB0Form} {Γ Δ : List SigmaB0Form} {z : Nat}
    (hmem : ψ ∈ Γ) (hz : max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z) :
    ψ.maxVar < z :=
  Nat.lt_of_le_of_lt
    (Nat.le_trans (listMaxVar_mem Γ ψ hmem)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
    hz

private def v0_level_child_ex_step (d ℓ Vprev CEprev Cntprev V Va Vb K : Nat)
    (hℓ : ℓ < d) (hK : K = sKindAnd ∨ K = sKindOr ∨ K = sKindTh)
    (hstep : ∀ c b : Nat, V0ExtProof
      [ nodeVal Va (.var c)
      , .iff (nodeVal V (.var c)) (.neg (.iff (.mem (.var c) sPar) (.mem (.var b) V)))
      , .iff (nodeVal Vprev (.var c)) (.neg (.iff (.mem (.var c) sPar) (.mem (.var b) Vprev)))
      , .iff (.mem (.var b) V) (.mem (.var b) Vprev) ]
      [ nodeVal Vb (.var c) ])
    (u k : NumTerm) (hu : cleanTerm u) (hk : cleanTerm k)
    (hu43 : numTermHasVar 43 u = false) (hk43 : numTermHasVar 43 k = false) :
    V0ExtProof
      [ pktValidCode d
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt u (.var vF), .lt k pktStride
      , mem2D sDepthLe (numConst (d + 1)) u (numConst (ℓ + 1))
      , .mem u K
      , mem2D sChAct pktStride u k
      , .bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal Va (.var 43))) ]
      [ .bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal Vb (.var 43))) ] := by
  let exBody (W : Nat) (c : NumTerm) : SigmaB0Form :=
    .and (mem3D sChId pktStride (.var vF) u k c) (nodeVal W c)
  have hshEx : ∀ (W : Nat) (c : NumTerm),
      SameArithShapeEnv [] (updateEnv NumTerm.var 43 c) NumTerm.var (exBody W (.var 43)) (exBody W c) :=
    fun W c => by
      have hc0 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 43 c) ρ L (.var 43) = evalSub NumTerm.var ρ L c :=
        fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      have hF : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 43 c) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
        fun ρ L _ => by
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vF]; omega)]; rfl
      have hSm : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 43 c) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
        fun ρ L _ => by
          change evalSub (updateEnv NumTerm.var 43 c) ρ L (.var vSm1) + 1 = ρ vSm1 + 1
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vSm1]; omega)]; rfl
      have hu' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 43 c) ρ L u = evalSub NumTerm.var ρ L u :=
        fun ρ L _ => by rw [evalSub_upd_unused 43 u c hu43]
      have hk' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 43 c) ρ L k = evalSub NumTerm.var ρ L k :=
        fun ρ L _ => by rw [evalSub_upd_unused 43 k c hk43]
      exact ⟨mem3D_shape sChId hSm hF hu' hk' hc0, sameArithShapeEnv_nodeVal W hc0 hF⟩
  refine v0BExElimMem 43 (.var vF) (exBody Va (.var 43)) (by v0r)
    (fun c => exBody Va (.var c)) (fun c _ => hshEx Va (.var c)) ?_
  intro c hcz
  have hc46 : 46 < c := by
    have h46 := le_maxVar_valDefSucc_45 d ℓ Vprev CEprev Cntprev V
    have hlt := lt_of_mem_bex
      (ψ := SigmaB0Form.bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45))))
      (by v0step8; try v0step8) hcz
    omega
  clear hcz
  have hcc : cleanTerm (.var c) := cleanTerm_var (Or.inr (by omega))
  refine v0AndLMem (mem3D sChId pktStride (.var vF) u k (.var c)) (nodeVal Va (.var c)) (by v0step8) ?_
  refine v0Cut1 (.bEx 15 (.var vF) (.and (mem2D sBase (.var vF) (.var c) (.var 15)) (.neg (.mem (.var 15) sKindNeg))))
    (v0W (v0_pkt_base_ex d (.var c) hcc) (by v0r) (by v0r)) ?_
  let baseBody (b : NumTerm) :=
    SigmaB0Form.and (mem2D sBase (.var vF) (.var c) b) (.neg (.mem b sKindNeg))
  refine v0BExElim 15 (.var vF) (baseBody (.var 15)) (fun b => baseBody (.var b))
    (fun b _ => by
      have hc' : ∀ ρ L, evalSub (updateEnv NumTerm.var 15 (.var b)) ρ L (.var c) =
          evalSub NumTerm.var ρ L (.var c) := fun ρ L => by
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
      have hF' : ∀ ρ L, evalSub (updateEnv NumTerm.var 15 (.var b)) ρ L (.var vF) =
          evalSub NumTerm.var ρ L (.var vF) := fun ρ L => by
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vF]; omega)]; rfl
      have hb' : ∀ ρ L, evalSub (updateEnv NumTerm.var 15 (.var b)) ρ L (.var 15) =
          evalSub NumTerm.var ρ L (.var b) := fun ρ L => by
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
      exact ⟨mem2D_shape sBase (fun ρ L _ => hF' ρ L) (fun ρ L _ => hc' ρ L) (fun ρ L _ => hb' ρ L),
        ⟨rfl, fun ρ L _ => hb' ρ L⟩⟩) ?_
  intro b hbz
  have hb46 : 46 < b := by
    have h46 := le_maxVar_valDefSucc_45 d ℓ Vprev CEprev Cntprev V
    have hlt := lt_of_mem_bex
      (ψ := SigmaB0Form.bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45))))
      (by v0step8; try v0step8) hbz
    omega
  clear hbz
  have hcb : cleanTerm (.var b) := cleanTerm_var (Or.inr (by omega))
  refine v0AndLMem (mem2D sBase (.var vF) (.var c) (.var b)) (.neg (.mem (.var b) sKindNeg)) (by v0step8) ?_
  refine v0Cut1 (mem2D sDepthLe (numConst (d + 1)) (.var b) (numConst ℓ))
    (v0W (v0_pkt_nonbase_child_depth d ℓ K hℓ u k (.var c) (.var b) hu hk hcc hcb hK) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (.mem (.var b) V) (.mem (.var b) Vprev))
    (v0W (v0_valSucc_depthLe_iff d ℓ Vprev CEprev Cntprev V (.var b)
      (by dsimp only [vF]; omega) (by dsimp only [vSm1]; omega)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal V (.var c)) (.neg (.iff (.mem (.var c) sPar) (.mem (.var b) V))))
    (v0W (v0_pkt_base_nodeVal_iff d V (.var c) (.var b) hcc hcb) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal Vprev (.var c)) (.neg (.iff (.mem (.var c) sPar) (.mem (.var b) Vprev))))
    (v0W (v0_pkt_base_nodeVal_iff d Vprev (.var c) (.var b) hcc hcb) (by v0r) (by v0r)) ?_
  refine v0Cut1 (nodeVal Vb (.var c)) (v0W (hstep c b) (by v0r) (by v0r)) ?_
  · exact v0BExWit 43 (.var vF) (.var c) (exBody Vb (.var 43)) (exBody Vb (.var c)) (hshEx Vb (.var c))
      (v0W (.ax (.lt (.var c) (.var vF))) (by v0r) (by v0r))
      (.andR (mem3D sChId pktStride (.var vF) u k (.var c)) (nodeVal Vb (.var c))
        (v0W (.ax (mem3D sChId pktStride (.var vF) u k (.var c))) (by v0r) (by v0r))
        (v0W (.ax (nodeVal Vb (.var c))) (by v0r) (by v0r)))

private def v0_level_child_CE_iff (d ℓ Vprev CEprev Cntprev V CE K : Nat)
    (hℓ : ℓ < d) (hK : K = sKindAnd ∨ K = sKindOr ∨ K = sKindTh)
    (u k : NumTerm) (hu : cleanTerm u) (hk : cleanTerm k)
    (hu42 : numTermHasVar 42 u = false) (hu43 : numTermHasVar 43 u = false)
    (hk43 : numTermHasVar 43 k = false) :
    V0ExtProof
      [ pktValidCode d
      , ceGridAx Vprev CEprev
      , ceGridAx V CE
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt u (.var vF), .lt k pktStride
      , mem2D sDepthLe (numConst (d + 1)) u (numConst (ℓ + 1))
      , .mem u K ]
      [ .iff (mem2D CEprev pktStride u k) (mem2D CE pktStride u k) ] := by
  refine v0Cut1 (.iff (mem2D CEprev pktStride u k) (.and (mem2D sChAct pktStride u k)
      (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal Vprev (.var 43))))))
    (v0W (v0_ceGridAx_inst Vprev CEprev u k hu42 hu43 hk43) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (mem2D CE pktStride u k) (.and (mem2D sChAct pktStride u k)
      (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43))))))
    (v0W (v0_ceGridAx_inst V CE u k hu42 hu43 hk43) (by v0r) (by v0r)) ?_
  refine v0IffIntro (mem2D CEprev pktStride u k) (mem2D CE pktStride u k) ?_ ?_
  · refine v0Cut1 (.and (mem2D sChAct pktStride u k)
        (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal Vprev (.var 43)))))
      (v0W (buildV0ExtTT (v0EnvOf [
          mem2D CEprev pktStride u k,
          .and (mem2D sChAct pktStride u k)
            (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal Vprev (.var 43))))]) 2
        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
    refine v0AndL (mem2D sChAct pktStride u k)
      (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal Vprev (.var 43)))) ?_
    refine v0Cut1 (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43))))
      (v0W (v0_level_child_ex_step d ℓ Vprev CEprev Cntprev V Vprev V K hℓ hK (fun c b =>
          v0W (buildV0ExtTT (v0EnvOf [
              nodeVal V (.var c), nodeVal Vprev (.var c), .mem (.var c) sPar,
              .mem (.var b) V, .mem (.var b) Vprev]) 5
            [.iff (.atom 0) (.neg (.iff (.atom 2) (.atom 3))),
             .iff (.atom 1) (.neg (.iff (.atom 2) (.atom 4))),
             .iff (.atom 3) (.atom 4), .atom 1] [.atom 0] rfl) (by v0r) (by v0r))
        u k hu hk hu43 hk43)
        (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [
        mem2D sChAct pktStride u k,
        .bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43))),
        mem2D CE pktStride u k]) 3
      [.atom 0, .atom 1, .iff (.atom 2) (.and (.atom 0) (.atom 1))] [.atom 2] rfl) (by v0r) (by v0r)
  · refine v0Cut1 (.and (mem2D sChAct pktStride u k)
        (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43)))))
      (v0W (buildV0ExtTT (v0EnvOf [
          mem2D CE pktStride u k,
          .and (mem2D sChAct pktStride u k)
            (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43))))]) 2
        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
    refine v0AndL (mem2D sChAct pktStride u k)
      (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43)))) ?_
    refine v0Cut1 (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal Vprev (.var 43))))
      (v0W (v0_level_child_ex_step d ℓ Vprev CEprev Cntprev V V Vprev K hℓ hK (fun c b =>
          v0W (buildV0ExtTT (v0EnvOf [
              nodeVal V (.var c), nodeVal Vprev (.var c), .mem (.var c) sPar,
              .mem (.var b) V, .mem (.var b) Vprev]) 5
            [.iff (.atom 0) (.neg (.iff (.atom 2) (.atom 3))),
             .iff (.atom 1) (.neg (.iff (.atom 2) (.atom 4))),
             .iff (.atom 3) (.atom 4), .atom 0] [.atom 1] rfl) (by v0r) (by v0r))
        u k hu hk hu43 hk43)
        (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [
        mem2D sChAct pktStride u k,
        .bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal Vprev (.var 43))),
        mem2D CEprev pktStride u k]) 3
      [.atom 0, .atom 1, .iff (.atom 2) (.and (.atom 0) (.atom 1))] [.atom 2] rfl) (by v0r) (by v0r)

private theorem lt_var_in_ball_max {x : Nat} {b : NumTerm} {φ : SigmaB0Form} {Γ Δ : List SigmaB0Form}
    {z : Nat} (hle : x ≤ φ.maxVar)
    (hz : max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z) :
    x < z :=
  Nat.lt_of_le_of_lt (Nat.le_trans hle (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) hz

private def v0_gateEval_and_dir (d ℓ Vprev CEprev Cntprev V CE CE₁ CE₂ : Nat)
    (hℓ : ℓ < d) (z : Nat) (hz46 : 46 < z)
    (hCE : ∀ j : Nat, V0ExtProof
      [ .imp (mem2D sChAct pktStride (.var z) (.var j)) (mem2D CE₁ pktStride (.var z) (.var j))
      , .iff (mem2D CEprev pktStride (.var z) (.var j)) (mem2D CE pktStride (.var z) (.var j)) ]
      [ .imp (mem2D sChAct pktStride (.var z) (.var j)) (mem2D CE₂ pktStride (.var z) (.var j)) ]) :
    let kv := max (NumTerm.var z).maxVar vSm1 + 1
    V0ExtProof
      [ pktValidCode d, ceGridAx Vprev CEprev, ceGridAx V CE
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt (.var z) (.var vF)
      , mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst (ℓ + 1))
      , .mem (.var z) sKindAnd
      , .bAll kv pktStride (.imp (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE₁ pktStride (.var z) (.var kv))) ]
      [ .bAll kv pktStride
          (.imp (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE₂ pktStride (.var z) (.var kv))) ] := by
  intro kv
  have hkv_eq : kv = z + 1 := by dsimp only [kv, vSm1, NumTerm.maxVar]; omega
  have hcz : cleanTerm (.var z) := cleanTerm_var (Or.inr (by omega))
  have hsh : ∀ W (j : Nat), kv < j → SameArithShapeEnv [] (updateEnv NumTerm.var kv (.var j)) NumTerm.var
      (.imp (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D W pktStride (.var z) (.var kv)))
      (.imp (mem2D sChAct pktStride (.var z) (.var j)) (mem2D W pktStride (.var z) (.var j))) := fun W j _ => by
    have hs : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv NumTerm.var kv (.var j)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
      fun ρ L _ => by
        change evalSub (updateEnv NumTerm.var kv (.var j)) ρ L (.var vSm1) + 1 = ρ vSm1 + 1
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vSm1]; omega)]; rfl
    have hz' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv NumTerm.var kv (.var j)) ρ L (.var z) = evalSub NumTerm.var ρ L (.var z) :=
      fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
    have hj' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv NumTerm.var kv (.var j)) ρ L (.var kv) = evalSub NumTerm.var ρ L (.var j) :=
      fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
    exact ⟨mem2D_shape sChAct hs hz' hj', mem2D_shape W hs hz' hj'⟩
  refine v0BAllIntro kv pktStride
    (.imp (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE₂ pktStride (.var z) (.var kv)))
    (fun j => .imp (mem2D sChAct pktStride (.var z) (.var j)) (mem2D CE₂ pktStride (.var z) (.var j)))
    (fun j hj => by
      have hkj : kv < j := lt_var_in_ball_max (by
        rw [maxVar_imp]; dsimp only [kv, SigmaB0Form.maxVar, mem2D, NumTerm.maxVar]; omega) hj
      exact hsh CE₂ j hkj) ?_
  intro j hj
  have hkj : kv < j := lt_var_in_ball_max (by
    rw [maxVar_imp]; dsimp only [kv, SigmaB0Form.maxVar, mem2D, NumTerm.maxVar]; omega) hj
  clear hj
  have hcj : cleanTerm (.var j) := cleanTerm_var (Or.inr (by omega))
  refine v0BAllUseMem kv pktStride (.var j)
    (.imp (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE₁ pktStride (.var z) (.var kv)))
    (.imp (mem2D sChAct pktStride (.var z) (.var j)) (mem2D CE₁ pktStride (.var z) (.var j)))
    (by v0step8; try v0step8) (hsh CE₁ j hkj)
    (v0W (.ax (.lt (.var j) pktStride)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (mem2D CEprev pktStride (.var z) (.var j)) (mem2D CE pktStride (.var z) (.var j)))
    (v0W (v0_level_child_CE_iff d ℓ Vprev CEprev Cntprev V CE sKindAnd hℓ (Or.inl rfl)
      (.var z) (.var j) hcz hcj
      (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
      (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
      (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))) (by v0r) (by v0r)) ?_
  exact v0W (hCE j) (by v0r) (by v0r)

private def v0_gateEval_and_iff (d ℓ Vprev CEprev Cntprev V CE : Nat)
    (hℓ : ℓ < d) (z : Nat) (hz46 : 46 < z) :
    let kv := max (NumTerm.var z).maxVar vSm1 + 1
    V0ExtProof
      [ pktValidCode d, ceGridAx Vprev CEprev, ceGridAx V CE
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt (.var z) (.var vF)
      , mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst (ℓ + 1))
      , .mem (.var z) sKindAnd ]
      [ .iff
          (.bAll kv pktStride
            (.imp (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CEprev pktStride (.var z) (.var kv))))
          (.bAll kv pktStride
            (.imp (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE pktStride (.var z) (.var kv)))) ] :=
  v0IffIntro _ _
    (v0W (v0_gateEval_and_dir d ℓ Vprev CEprev Cntprev V CE CEprev CE hℓ z hz46 (fun j =>
      buildV0ExtTT (v0EnvOf [
          mem2D sChAct pktStride (.var z) (.var j),
          mem2D CEprev pktStride (.var z) (.var j),
          mem2D CE pktStride (.var z) (.var j)]) 3
        [.imp (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.imp (.atom 0) (.atom 2)] rfl)) (by v0r) (by v0r))
    (v0W (v0_gateEval_and_dir d ℓ Vprev CEprev Cntprev V CE CE CEprev hℓ z hz46 (fun j =>
      buildV0ExtTT (v0EnvOf [
          mem2D sChAct pktStride (.var z) (.var j),
          mem2D CEprev pktStride (.var z) (.var j),
          mem2D CE pktStride (.var z) (.var j)]) 3
        [.imp (.atom 0) (.atom 2), .iff (.atom 1) (.atom 2)] [.imp (.atom 0) (.atom 1)] rfl)) (by v0r) (by v0r))

private def v0_gateEval_or_dir (d ℓ Vprev CEprev Cntprev V CE CE₁ CE₂ : Nat)
    (hℓ : ℓ < d) (z : Nat) (hz46 : 46 < z)
    (hCE : ∀ j : Nat, V0ExtProof
      [ .and (mem2D sChAct pktStride (.var z) (.var j)) (mem2D CE₁ pktStride (.var z) (.var j))
      , .iff (mem2D CEprev pktStride (.var z) (.var j)) (mem2D CE pktStride (.var z) (.var j)) ]
      [ .and (mem2D sChAct pktStride (.var z) (.var j)) (mem2D CE₂ pktStride (.var z) (.var j)) ]) :
    let kv := max (NumTerm.var z).maxVar vSm1 + 1
    V0ExtProof
      [ pktValidCode d, ceGridAx Vprev CEprev, ceGridAx V CE
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt (.var z) (.var vF)
      , mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst (ℓ + 1))
      , .mem (.var z) sKindOr
      , .bEx kv pktStride (.and (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE₁ pktStride (.var z) (.var kv))) ]
      [ .bEx kv pktStride
          (.and (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE₂ pktStride (.var z) (.var kv))) ] := by
  intro kv
  have hkv_eq : kv = z + 1 := by dsimp only [kv, vSm1, NumTerm.maxVar]; omega
  have hcz : cleanTerm (.var z) := cleanTerm_var (Or.inr (by omega))
  have hsh : ∀ W (j : Nat), kv < j → SameArithShapeEnv [] (updateEnv NumTerm.var kv (.var j)) NumTerm.var
      (.and (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D W pktStride (.var z) (.var kv)))
      (.and (mem2D sChAct pktStride (.var z) (.var j)) (mem2D W pktStride (.var z) (.var j))) := fun W j _ => by
    have hs : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv NumTerm.var kv (.var j)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
      fun ρ L _ => by
        change evalSub (updateEnv NumTerm.var kv (.var j)) ρ L (.var vSm1) + 1 = ρ vSm1 + 1
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vSm1]; omega)]; rfl
    have hz' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv NumTerm.var kv (.var j)) ρ L (.var z) = evalSub NumTerm.var ρ L (.var z) :=
      fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
    have hj' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv NumTerm.var kv (.var j)) ρ L (.var kv) = evalSub NumTerm.var ρ L (.var j) :=
      fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
    exact ⟨mem2D_shape sChAct hs hz' hj', mem2D_shape W hs hz' hj'⟩
  refine v0BExElimMem kv pktStride
    (.and (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE₁ pktStride (.var z) (.var kv)))
    (by v0step8; try v0step8)
    (fun j => .and (mem2D sChAct pktStride (.var z) (.var j)) (mem2D CE₁ pktStride (.var z) (.var j)))
    (fun j hj => by
      have hkj : kv < j := lt_var_in_ball_max (by
        dsimp only [kv, SigmaB0Form.maxVar, mem2D, NumTerm.maxVar]; omega) hj
      exact hsh CE₁ j hkj) ?_
  intro j hj
  have hkj : kv < j := lt_var_in_ball_max (by
    dsimp only [kv, SigmaB0Form.maxVar, mem2D, NumTerm.maxVar]; omega) hj
  clear hj
  have hcj : cleanTerm (.var j) := cleanTerm_var (Or.inr (by omega))
  refine v0AndLMem (mem2D sChAct pktStride (.var z) (.var j)) (mem2D CE₁ pktStride (.var z) (.var j))
    (by v0step8) ?_
  refine v0Cut1 (.iff (mem2D CEprev pktStride (.var z) (.var j)) (mem2D CE pktStride (.var z) (.var j)))
    (v0W (v0_level_child_CE_iff d ℓ Vprev CEprev Cntprev V CE sKindOr hℓ (Or.inr (Or.inl rfl))
      (.var z) (.var j) hcz hcj
      (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
      (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
      (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))) (by v0r) (by v0r)) ?_
  refine v0BExWit kv pktStride (.var j)
    (.and (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE₂ pktStride (.var z) (.var kv)))
    (.and (mem2D sChAct pktStride (.var z) (.var j)) (mem2D CE₂ pktStride (.var z) (.var j)))
    (hsh CE₂ j hkj)
    (v0W (.ax (.lt (.var j) pktStride)) (by v0r) (by v0r)) ?_
  exact v0W (hCE j) (by v0r) (by v0r)

private def v0_gateEval_or_iff (d ℓ Vprev CEprev Cntprev V CE : Nat)
    (hℓ : ℓ < d) (z : Nat) (hz46 : 46 < z) :
    let kv := max (NumTerm.var z).maxVar vSm1 + 1
    V0ExtProof
      [ pktValidCode d, ceGridAx Vprev CEprev, ceGridAx V CE
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt (.var z) (.var vF)
      , mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst (ℓ + 1))
      , .mem (.var z) sKindOr ]
      [ .iff
          (.bEx kv pktStride
            (.and (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CEprev pktStride (.var z) (.var kv))))
          (.bEx kv pktStride
            (.and (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE pktStride (.var z) (.var kv)))) ] :=
  v0IffIntro _ _
    (v0W (v0_gateEval_or_dir d ℓ Vprev CEprev Cntprev V CE CEprev CE hℓ z hz46 (fun j =>
      buildV0ExtTT (v0EnvOf [
          mem2D sChAct pktStride (.var z) (.var j),
          mem2D CEprev pktStride (.var z) (.var j),
          mem2D CE pktStride (.var z) (.var j)]) 3
        [.and (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.and (.atom 0) (.atom 2)] rfl)) (by v0r) (by v0r))
    (v0W (v0_gateEval_or_dir d ℓ Vprev CEprev Cntprev V CE CE CEprev hℓ z hz46 (fun j =>
      buildV0ExtTT (v0EnvOf [
          mem2D sChAct pktStride (.var z) (.var j),
          mem2D CEprev pktStride (.var z) (.var j),
          mem2D CE pktStride (.var z) (.var j)]) 3
        [.and (.atom 0) (.atom 2), .iff (.atom 1) (.atom 2)] [.and (.atom 0) (.atom 1)] rfl)) (by v0r) (by v0r))

private def v0_gateEval_th_iff (d ℓ Vprev CEprev Cntprev V CE Cnt : Nat)
    (hℓ : ℓ < d) (z : Nat) (hz46 : 46 < z) :
    V0ExtProof
      [ pktValidCode d, ceGridAx Vprev CEprev, ceGridAx V CE
      , numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CEprev Cntprev pktCELen pktWTerm
      , numOnesForm CE Cnt pktCELen pktWTerm
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt (.var z) (.var vF)
      , mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst (ℓ + 1))
      , .mem (.var z) sKindTh ]
      [ .iff (thGe Cntprev (.var z)) (thGe Cnt (.var z)) ] := by
  let a := NumTerm.mul (.var z) pktStride
  let jv := max (max a.maxVar a.maxVar)
    (max (max pktCELen.maxVar pktCELen.maxVar) (max pktStride.maxVar pktWTerm.maxVar)) + 1
  have hjv_gt : z < jv := by
    have ha_le : z ≤ a.maxVar := by dsimp only [a, NumTerm.maxVar]; omega
    dsimp only [jv]; omega
  have hcz : cleanTerm (.var z) := cleanTerm_var (Or.inr (by omega))
  have hAllCE : V0ExtProof
      [ pktValidCode d, ceGridAx Vprev CEprev, ceGridAx V CE
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt (.var z) (.var vF)
      , mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst (ℓ + 1))
      , .mem (.var z) sKindTh ]
      [ .bAll jv pktStride
          (.iff (mem2D CEprev pktStride (.var z) (.var jv)) (mem2D CE pktStride (.var z) (.var jv))) ] := by
    refine v0BAllIntro jv pktStride
      (.iff (mem2D CEprev pktStride (.var z) (.var jv)) (mem2D CE pktStride (.var z) (.var jv)))
      (fun j => .iff (mem2D CEprev pktStride (.var z) (.var j)) (mem2D CE pktStride (.var z) (.var j)))
      (fun j hj => by
        have hs : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var jv (.var j)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
          fun ρ L _ => by
            change evalSub (updateEnv NumTerm.var jv (.var j)) ρ L (.var vSm1) + 1 = ρ vSm1 + 1
            dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vSm1]; omega)]; rfl
        have hz' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var jv (.var j)) ρ L (.var z) = evalSub NumTerm.var ρ L (.var z) :=
          fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
        have hj' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var jv (.var j)) ρ L (.var jv) = evalSub NumTerm.var ρ L (.var j) :=
          fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
        exact sameShape_iff (mem2D_shape CEprev hs hz' hj') (mem2D_shape CE hs hz' hj')) ?_
    intro j hj
    have hjjv : jv < j := lt_var_in_ball_max (by
      rw [maxVar_iff]; dsimp only [jv, a, SigmaB0Form.maxVar, mem2D, NumTerm.maxVar]; omega) hj
    clear hj
    have hcj : cleanTerm (.var j) := cleanTerm_var (Or.inr (by omega))
    exact v0W (v0_level_child_CE_iff d ℓ Vprev CEprev Cntprev V CE sKindTh hℓ (Or.inr (Or.inr rfl))
      (.var z) (.var j) hcz hcj
      (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
      (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
      (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))) (by v0r) (by v0r)
  refine v0Cut1 (.bAll jv pktStride (.iff (mem2D CEprev pktStride (.var z) (.var jv))
      (mem2D CE pktStride (.var z) (.var jv)))) (v0W hAllCE (by v0r) (by v0r)) ?_
  refine v0IffIntro (thGe Cntprev (.var z)) (thGe Cnt (.var z)) ?_ ?_
  · exact v0W (v0_thGe_congr_two_cnt CEprev Cntprev CE Cnt (.var z)) (by v0r) (by v0r)
  · refine v0Cut1 (.bAll jv pktStride
        (.iff (mem2D CE pktStride (.var z) (.var jv)) (mem2D CEprev pktStride (.var z) (.var jv))))
      (v0BAllIntro jv pktStride
        (.iff (mem2D CE pktStride (.var z) (.var jv)) (mem2D CEprev pktStride (.var z) (.var jv)))
        (fun j => .iff (mem2D CE pktStride (.var z) (.var j)) (mem2D CEprev pktStride (.var z) (.var j)))
        (fun j _ => by
          have hs : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var jv (.var j)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
            fun ρ L _ => by
              change evalSub (updateEnv NumTerm.var jv (.var j)) ρ L (.var vSm1) + 1 = ρ vSm1 + 1
              dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vSm1]; omega)]; rfl
          have hz' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var jv (.var j)) ρ L (.var z) = evalSub NumTerm.var ρ L (.var z) :=
            fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
          have hj' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var jv (.var j)) ρ L (.var jv) = evalSub NumTerm.var ρ L (.var j) :=
            fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
          exact sameShape_iff (mem2D_shape CE hs hz' hj') (mem2D_shape CEprev hs hz' hj'))
        fun j hj => by
          have hjjv : jv < j := lt_var_in_ball_max (by
            rw [maxVar_iff]; dsimp only [jv, a, SigmaB0Form.maxVar, mem2D, NumTerm.maxVar]; omega) hj
          clear hj
          have hcj : cleanTerm (.var j) := cleanTerm_var (Or.inr (by omega))
          refine v0Cut1 (.iff (mem2D CEprev pktStride (.var z) (.var j)) (mem2D CE pktStride (.var z) (.var j)))
            (v0W (v0_level_child_CE_iff d ℓ Vprev CEprev Cntprev V CE sKindTh hℓ (Or.inr (Or.inr rfl))
              (.var z) (.var j) hcz hcj
              (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
              (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
              (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))) (by v0r) (by v0r)) ?_
          exact v0W (buildV0ExtTT (v0EnvOf [
              mem2D CEprev pktStride (.var z) (.var j), mem2D CE pktStride (.var z) (.var j)]) 2
            [.iff (.atom 0) (.atom 1)] [.iff (.atom 1) (.atom 0)] rfl) (by v0r) (by v0r)) ?_
    exact v0W (v0_thGe_congr_two_cnt CE Cnt CEprev Cntprev (.var z)) (by v0r) (by v0r)

private def v0_succ_nodeVal_iff_of_nonNeg (d ℓ Vprev CEprev Cntprev V : Nat) (z : Nat) (hz46 : 46 < z) :
    V0ExtProof
      [ pktValidCode d
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt (.var z) (.var vF)
      , mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst ℓ)
      , .neg (.mem (.var z) sKindNeg) ]
      [ .iff (nodeVal V (.var z)) (nodeVal Vprev (.var z)) ] := by
  have hcz : cleanTerm (.var z) := cleanTerm_var (Or.inr (by omega))
  refine v0Cut1 (.iff (.mem (.var z) V) (.mem (.var z) Vprev))
    (v0W (v0_valSucc_depthLe_iff d ℓ Vprev CEprev Cntprev V (.var z)
      (by dsimp only [vF]; omega) (by dsimp only [vSm1]; omega)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal V (.var z)) (.mem (.var z) V))
    (v0W (v0_pkt_nonNeg_nodeVal_iff d V (.var z) hcz) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal Vprev (.var z)) (.mem (.var z) Vprev))
    (v0W (v0_pkt_nonNeg_nodeVal_iff d Vprev (.var z) hcz) (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [
      nodeVal V (.var z), .mem (.var z) V, .mem (.var z) Vprev, nodeVal Vprev (.var z)]) 4
    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2), .iff (.atom 3) (.atom 2)]
    [.iff (.atom 0) (.atom 3)] rfl) (by v0r) (by v0r)

private def v0_semNodeBody_intro {Γ : List SigmaB0Form} (V CE Cnt : Nat) (u : NumTerm)
    (h0 : V0ExtProof Γ [semVarBody V u]) (h1 : V0ExtProof Γ [semC0Body V u])
    (h2 : V0ExtProof Γ [semC1Body V u]) (h3 : V0ExtProof Γ [semAndBody V CE u])
    (h4 : V0ExtProof Γ [semOrBody V CE u]) (h5 : V0ExtProof Γ [semThBody V Cnt u]) :
    V0ExtProof Γ [semNodeBody V CE Cnt u] := by
  dsimp only [semNodeBody, andListForm]
  exact .andR _ _ h0 (.andR _ _ h1 (.andR _ _ h2 (.andR _ _ h3 (.andR _ _ h4 h5))))

/-- Projects out the `idx`-th branch of `semNodeBody V CE Cnt u`. -/
def v0_semNodeBody_at (V CE Cnt : Nat) (u : NumTerm) (idx : Nat) :
    V0ExtProof [semNodeBody V CE Cnt u]
      [[semVarBody V u, semC0Body V u, semC1Body V u,
        semAndBody V CE u, semOrBody V CE u, semThBody V Cnt u].getD idx (.const true)] := by
  dsimp only [semNodeBody]
  exact v0AndListAt _ idx

private def v0_semNodeBody_succ_preserve (d ℓ Vprev CEprev Cntprev V CE Cnt : Nat)
    (hℓ : ℓ < d) (z : Nat) (hz46 : 46 < z) :
    V0ExtProof
      [ pktValidCode d, ceGridAx Vprev CEprev, ceGridAx V CE
      , numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CEprev Cntprev pktCELen pktWTerm
      , numOnesForm CE Cnt pktCELen pktWTerm
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt (.var z) (.var vF)
      , mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst (ℓ + 1))
      , mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst ℓ)
      , semNodeBody Vprev CEprev Cntprev (.var z) ]
      [ semNodeBody V CE Cnt (.var z) ] := by
  have hcz : cleanTerm (.var z) := cleanTerm_var (Or.inr (by omega))
  refine v0_semNodeBody_intro V CE Cnt (.var z) ?_ ?_ ?_ ?_ ?_ ?_
  · refine v0ImpR (.mem (.var z) sKindVar) _ ?_
    refine v0Cut1 (.neg (.mem (.var z) sKindNeg))
      (v0W (v0_pkt_nonNeg_of_posKind d sKindVar (.var z) hcz (Or.inl rfl)) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.iff (nodeVal V (.var z)) (nodeVal Vprev (.var z)))
      (v0W (v0_succ_nodeVal_iff_of_nonNeg d ℓ Vprev CEprev Cntprev V z hz46) (by v0r) (by v0r)) ?_
    refine v0Cut1 (semVarBody Vprev (.var z))
      (v0W (v0_semNodeBody_at Vprev CEprev Cntprev (.var z) 0) (by v0r) (by v0r)) ?_
    dsimp only [semVarBody]
    let exLit := SigmaB0Form.bEx (max (NumTerm.var z).maxVar vN + 1) (.var vN)
      (.and (mem2D sVarLit (.var vN) (.var z) (.var (max (NumTerm.var z).maxVar vN + 1)))
        (.mem (.var (max (NumTerm.var z).maxVar vN + 1)) sAlpha))
    exact v0W (buildV0ExtTT (v0EnvOf [
        .mem (.var z) sKindVar, nodeVal V (.var z), nodeVal Vprev (.var z), exLit]) 4
      [.atom 0, .iff (.atom 1) (.atom 2), .imp (.atom 0) (.iff (.atom 2) (.atom 3))]
      [.iff (.atom 1) (.atom 3)] rfl) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindC0)) _ ?_
    refine v0AndL (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindC0) ?_
    refine v0Cut1 (.iff (nodeVal V (.var z)) (nodeVal Vprev (.var z)))
      (v0W (v0_succ_nodeVal_iff_of_nonNeg d ℓ Vprev CEprev Cntprev V z hz46) (by v0r) (by v0r)) ?_
    refine v0Cut1 (semC0Body Vprev (.var z))
      (v0W (v0_semNodeBody_at Vprev CEprev Cntprev (.var z) 1) (by v0r) (by v0r)) ?_
    dsimp only [semC0Body]
    exact v0W (buildV0ExtTT (v0EnvOf [
        .neg (.mem (.var z) sKindNeg), .mem (.var z) sKindC0,
        nodeVal V (.var z), nodeVal Vprev (.var z)]) 4
      [.atom 0, .atom 1, .iff (.atom 2) (.atom 3), .imp (.and (.atom 0) (.atom 1)) (.neg (.atom 3))]
      [.neg (.atom 2)] rfl) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindC1)) _ ?_
    refine v0AndL (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindC1) ?_
    refine v0Cut1 (.iff (nodeVal V (.var z)) (nodeVal Vprev (.var z)))
      (v0W (v0_succ_nodeVal_iff_of_nonNeg d ℓ Vprev CEprev Cntprev V z hz46) (by v0r) (by v0r)) ?_
    refine v0Cut1 (semC1Body Vprev (.var z))
      (v0W (v0_semNodeBody_at Vprev CEprev Cntprev (.var z) 2) (by v0r) (by v0r)) ?_
    dsimp only [semC1Body]
    exact v0W (buildV0ExtTT (v0EnvOf [
        .neg (.mem (.var z) sKindNeg), .mem (.var z) sKindC1,
        nodeVal V (.var z), nodeVal Vprev (.var z)]) 4
      [.atom 0, .atom 1, .iff (.atom 2) (.atom 3), .imp (.and (.atom 0) (.atom 1)) (.atom 3)]
      [.atom 2] rfl) (by v0r) (by v0r)
  · let kv := max (NumTerm.var z).maxVar vSm1 + 1
    let allPrev := SigmaB0Form.bAll kv pktStride
      (.imp (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CEprev pktStride (.var z) (.var kv)))
    let allCur := SigmaB0Form.bAll kv pktStride
      (.imp (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE pktStride (.var z) (.var kv)))
    refine v0ImpR (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindAnd)) _ ?_
    refine v0AndL (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindAnd) ?_
    refine v0Cut1 (.iff (nodeVal V (.var z)) (nodeVal Vprev (.var z)))
      (v0W (v0_succ_nodeVal_iff_of_nonNeg d ℓ Vprev CEprev Cntprev V z hz46) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.iff allPrev allCur)
      (v0W (v0_gateEval_and_iff d ℓ Vprev CEprev Cntprev V CE hℓ z hz46) (by v0r) (by v0r)) ?_
    refine v0Cut1 (semAndBody Vprev CEprev (.var z))
      (v0W (v0_semNodeBody_at Vprev CEprev Cntprev (.var z) 3) (by v0r) (by v0r)) ?_
    dsimp only [semAndBody]
    exact v0W (buildV0ExtTT (v0EnvOf [
        .neg (.mem (.var z) sKindNeg), .mem (.var z) sKindAnd,
        nodeVal V (.var z), nodeVal Vprev (.var z), allPrev, allCur]) 6
      [.atom 0, .atom 1, .iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 5),
       .imp (.and (.atom 0) (.atom 1)) (.iff (.atom 3) (.atom 4))]
      [.iff (.atom 2) (.atom 5)] rfl) (by v0r) (by v0r)
  · let kv := max (NumTerm.var z).maxVar vSm1 + 1
    let exPrev := SigmaB0Form.bEx kv pktStride
      (.and (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CEprev pktStride (.var z) (.var kv)))
    let exCur := SigmaB0Form.bEx kv pktStride
      (.and (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE pktStride (.var z) (.var kv)))
    refine v0ImpR (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindOr)) _ ?_
    refine v0AndL (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindOr) ?_
    refine v0Cut1 (.iff (nodeVal V (.var z)) (nodeVal Vprev (.var z)))
      (v0W (v0_succ_nodeVal_iff_of_nonNeg d ℓ Vprev CEprev Cntprev V z hz46) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.iff exPrev exCur)
      (v0W (v0_gateEval_or_iff d ℓ Vprev CEprev Cntprev V CE hℓ z hz46) (by v0r) (by v0r)) ?_
    refine v0Cut1 (semOrBody Vprev CEprev (.var z))
      (v0W (v0_semNodeBody_at Vprev CEprev Cntprev (.var z) 4) (by v0r) (by v0r)) ?_
    dsimp only [semOrBody]
    exact v0W (buildV0ExtTT (v0EnvOf [
        .neg (.mem (.var z) sKindNeg), .mem (.var z) sKindOr,
        nodeVal V (.var z), nodeVal Vprev (.var z), exPrev, exCur]) 6
      [.atom 0, .atom 1, .iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 5),
       .imp (.and (.atom 0) (.atom 1)) (.iff (.atom 3) (.atom 4))]
      [.iff (.atom 2) (.atom 5)] rfl) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindTh)) _ ?_
    refine v0AndL (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindTh) ?_
    refine v0Cut1 (.iff (nodeVal V (.var z)) (nodeVal Vprev (.var z)))
      (v0W (v0_succ_nodeVal_iff_of_nonNeg d ℓ Vprev CEprev Cntprev V z hz46) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.iff (thGe Cntprev (.var z)) (thGe Cnt (.var z)))
      (v0W (v0_gateEval_th_iff d ℓ Vprev CEprev Cntprev V CE Cnt hℓ z hz46) (by v0r) (by v0r)) ?_
    refine v0Cut1 (semThBody Vprev Cntprev (.var z))
      (v0W (v0_semNodeBody_at Vprev CEprev Cntprev (.var z) 5) (by v0r) (by v0r)) ?_
    dsimp only [semThBody]
    exact v0W (buildV0ExtTT (v0EnvOf [
        .neg (.mem (.var z) sKindNeg), .mem (.var z) sKindTh,
        nodeVal V (.var z), nodeVal Vprev (.var z), thGe Cntprev (.var z), thGe Cnt (.var z)]) 6
      [.atom 0, .atom 1, .iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 5),
       .imp (.and (.atom 0) (.atom 1)) (.iff (.atom 3) (.atom 4))]
      [.iff (.atom 2) (.atom 5)] rfl) (by v0r) (by v0r)

private def v0_baseKind_not_depthLe (d ℓ K : Nat) (hℓ : ℓ < d) (u : NumTerm) (hu : cleanTerm u)
    (idx : Nat) (hidx : idx < 3)
    (heq : ([sKindVar, sKindC0, sKindC1].getD idx sKindVar) = K) :
    V0ExtProof
      [ pktValidCode d, .lt u (.var vF)
      , .neg (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ))
      , .mem u K ]
      [] := by
  refine v0Cut1 (orListForm [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1]) ?_ ?_
  · have hAt : V0ExtProof [.mem u K] [orListForm [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1]] := by
      subst heq
      have h := v0OrListAt [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1] idx (by omega)
      rcases idx with _ | _ | _ | k
      · exact h
      · exact h
      · exact h
      · omega
    exact v0W hAt (by v0r) (by v0r)
  · refine v0Cut1 (.iff (mem2D sDepthLe (numConst (d + 1)) u .zero)
        (orListForm [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1]))
      (v0W (v0_pkt_depth0_iff d u hu) (by v0r) (by v0r)) ?_
    refine v0Cut1 (mem2D sDepthLe (numConst (d + 1)) u .zero)
      (v0W (buildV0ExtTT (v0EnvOf [
          mem2D sDepthLe (numConst (d + 1)) u .zero,
          orListForm [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1]]) 2
        [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0r) (by v0r)) ?_
    refine v0Cut1 (mem2D sDepthLe (numConst (d + 1)) u (numConst 0))
      (v0W (show V0ExtProof [mem2D sDepthLe (numConst (d + 1)) u .zero]
          [mem2D sDepthLe (numConst (d + 1)) u (numConst 0)] from .ax _) (by v0r) (by v0r)) ?_
    refine v0Cut1 (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ))
      (v0W (v0_pkt_depth_mono d 0 ℓ (Nat.zero_le ℓ) (Nat.le_of_lt hℓ) u hu) (by v0r) (by v0r)) ?_
    exact v0NegBot (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ)) (by v0step8) (by v0step8)

private def v0_semNodeBody_succ_new (d ℓ Vprev CEprev Cntprev V CE Cnt : Nat)
    (hℓ : ℓ < d) (z : Nat) (hz46 : 46 < z) :
    V0ExtProof
      [ pktValidCode d, ceGridAx Vprev CEprev, ceGridAx V CE
      , numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CEprev Cntprev pktCELen pktWTerm
      , numOnesForm CE Cnt pktCELen pktWTerm
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt (.var z) (.var vF)
      , mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst (ℓ + 1))
      , .neg (mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst ℓ)) ]
      [ semNodeBody V CE Cnt (.var z) ] := by
  have hcz : cleanTerm (.var z) := cleanTerm_var (Or.inr (by omega))
  let kv := max (NumTerm.var z).maxVar vSm1 + 1
  let allPrev := SigmaB0Form.bAll kv pktStride
    (.imp (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CEprev pktStride (.var z) (.var kv)))
  let allCur := SigmaB0Form.bAll kv pktStride
    (.imp (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE pktStride (.var z) (.var kv)))
  let exPrev := SigmaB0Form.bEx kv pktStride
    (.and (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CEprev pktStride (.var z) (.var kv)))
  let exCur := SigmaB0Form.bEx kv pktStride
    (.and (mem2D sChAct pktStride (.var z) (.var kv)) (mem2D CE pktStride (.var z) (.var kv)))
  have hNodeGate : V0ExtProof
      [ pktValidCode d
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      , .lt (.var z) (.var vF)
      , .neg (mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst ℓ))
      , .neg (.mem (.var z) sKindNeg) ]
      [ .iff (nodeVal V (.var z))
          (.or (.and (.mem (.var z) sKindAnd) allPrev)
            (.or (.and (.mem (.var z) sKindOr) exPrev) (.and (.mem (.var z) sKindTh) (thGe Cntprev (.var z))))) ] := by
    refine v0BAllUseMem 45 (.var vF) (.var z)
      (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45)))
      (.iff (.mem (.var z) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var z)))
      (by v0step8)
      (sameShape_iff ⟨rfl, fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩
        (sameShape_valDefSucc_var d ℓ Vprev CEprev Cntprev 45 (.var z)
          (by dsimp only [vF]; omega) (by dsimp only [vSm1]; omega)))
      (v0W (.ax (.lt (.var z) (.var vF))) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.iff (nodeVal V (.var z)) (.mem (.var z) V))
      (v0W (v0_pkt_nonNeg_nodeVal_iff d V (.var z) hcz) (by v0r) (by v0r)) ?_
    dsimp only [valDefSucc, gateEval]
    exact v0W (buildV0ExtTT (v0EnvOf [
        nodeVal V (.var z), .mem (.var z) V,
        mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst ℓ),
        .mem (.var z) Vprev,
        .or (.and (.mem (.var z) sKindAnd) allPrev)
          (.or (.and (.mem (.var z) sKindOr) exPrev) (.and (.mem (.var z) sKindTh) (thGe Cntprev (.var z))))]) 5
      [.iff (.atom 0) (.atom 1),
       .iff (.atom 1) (.or (.and (.atom 2) (.atom 3)) (.and (.neg (.atom 2)) (.atom 4))),
       .neg (.atom 2)]
      [.iff (.atom 0) (.atom 4)] rfl) (by v0r) (by v0r)
  dsimp only [semNodeBody, andListForm]
  refine .andR (semVarBody V (.var z)) _ ?_
    (.andR (semC0Body V (.var z)) _ ?_
      (.andR (semC1Body V (.var z)) _ ?_
        (.andR (semAndBody V CE (.var z)) _ ?_
          (.andR (semOrBody V CE (.var z)) (semThBody V Cnt (.var z)) ?_ ?_))))
  · refine v0ImpR (.mem (.var z) sKindVar) _ ?_
    exact v0W (v0_baseKind_not_depthLe d ℓ sKindVar hℓ (.var z) hcz 0 (by decide) rfl) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindC0)) _ ?_
    refine v0AndL (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindC0) ?_
    exact v0W (v0_baseKind_not_depthLe d ℓ sKindC0 hℓ (.var z) hcz 1 (by decide) rfl) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindC1)) _ ?_
    refine v0AndL (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindC1) ?_
    exact v0W (v0_baseKind_not_depthLe d ℓ sKindC1 hℓ (.var z) hcz 2 (by decide) rfl) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindAnd)) _ ?_
    refine v0AndL (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindAnd) ?_
    refine v0Cut1 (.iff (nodeVal V (.var z))
        (.or (.and (.mem (.var z) sKindAnd) allPrev)
          (.or (.and (.mem (.var z) sKindOr) exPrev) (.and (.mem (.var z) sKindTh) (thGe Cntprev (.var z))))))
      (v0W hNodeGate (by v0r) (by v0r)) ?_
    refine v0Cut1 (.neg (.mem (.var z) sKindOr))
      (.negR (.mem (.var z) sKindOr)
        (v0W (v0_pkt_two_kinds_bot d sKindAnd sKindOr (.var z) hcz 18 (by decide) false rfl) (by v0r) (by v0r))) ?_
    refine v0Cut1 (.neg (.mem (.var z) sKindTh))
      (.negR (.mem (.var z) sKindTh)
        (v0W (v0_pkt_two_kinds_bot d sKindAnd sKindTh (.var z) hcz 19 (by decide) false rfl) (by v0r) (by v0r))) ?_
    refine v0Cut1 (.iff allPrev allCur)
      (v0W (v0_gateEval_and_iff d ℓ Vprev CEprev Cntprev V CE hℓ z hz46) (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [
        nodeVal V (.var z), .mem (.var z) sKindAnd, .mem (.var z) sKindOr,
        .mem (.var z) sKindTh, allPrev, allCur, exPrev, thGe Cntprev (.var z)]) 8
      [.iff (.atom 0) (.or (.and (.atom 1) (.atom 4))
         (.or (.and (.atom 2) (.atom 6)) (.and (.atom 3) (.atom 7)))),
       .atom 1, .neg (.atom 2), .neg (.atom 3), .iff (.atom 4) (.atom 5)]
      [.iff (.atom 0) (.atom 5)] rfl) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindOr)) _ ?_
    refine v0AndL (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindOr) ?_
    refine v0Cut1 (.iff (nodeVal V (.var z))
        (.or (.and (.mem (.var z) sKindAnd) allPrev)
          (.or (.and (.mem (.var z) sKindOr) exPrev) (.and (.mem (.var z) sKindTh) (thGe Cntprev (.var z))))))
      (v0W hNodeGate (by v0r) (by v0r)) ?_
    refine v0Cut1 (.neg (.mem (.var z) sKindAnd))
      (.negR (.mem (.var z) sKindAnd)
        (v0W (v0_pkt_two_kinds_bot d sKindOr sKindAnd (.var z) hcz 18 (by decide) true rfl) (by v0r) (by v0r))) ?_
    refine v0Cut1 (.neg (.mem (.var z) sKindTh))
      (.negR (.mem (.var z) sKindTh)
        (v0W (v0_pkt_two_kinds_bot d sKindOr sKindTh (.var z) hcz 20 (by decide) false rfl) (by v0r) (by v0r))) ?_
    refine v0Cut1 (.iff exPrev exCur)
      (v0W (v0_gateEval_or_iff d ℓ Vprev CEprev Cntprev V CE hℓ z hz46) (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [
        nodeVal V (.var z), .mem (.var z) sKindAnd, .mem (.var z) sKindOr,
        .mem (.var z) sKindTh, allPrev, exPrev, exCur, thGe Cntprev (.var z)]) 8
      [.iff (.atom 0) (.or (.and (.atom 1) (.atom 4))
         (.or (.and (.atom 2) (.atom 5)) (.and (.atom 3) (.atom 7)))),
       .atom 2, .neg (.atom 1), .neg (.atom 3), .iff (.atom 5) (.atom 6)]
      [.iff (.atom 0) (.atom 6)] rfl) (by v0r) (by v0r)
  · refine v0ImpR (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindTh)) _ ?_
    refine v0AndL (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindTh) ?_
    refine v0Cut1 (.iff (nodeVal V (.var z))
        (.or (.and (.mem (.var z) sKindAnd) allPrev)
          (.or (.and (.mem (.var z) sKindOr) exPrev) (.and (.mem (.var z) sKindTh) (thGe Cntprev (.var z))))))
      (v0W hNodeGate (by v0r) (by v0r)) ?_
    refine v0Cut1 (.neg (.mem (.var z) sKindAnd))
      (.negR (.mem (.var z) sKindAnd)
        (v0W (v0_pkt_two_kinds_bot d sKindTh sKindAnd (.var z) hcz 19 (by decide) true rfl) (by v0r) (by v0r))) ?_
    refine v0Cut1 (.neg (.mem (.var z) sKindOr))
      (.negR (.mem (.var z) sKindOr)
        (v0W (v0_pkt_two_kinds_bot d sKindTh sKindOr (.var z) hcz 20 (by decide) true rfl) (by v0r) (by v0r))) ?_
    refine v0Cut1 (.iff (thGe Cntprev (.var z)) (thGe Cnt (.var z)))
      (v0W (v0_gateEval_th_iff d ℓ Vprev CEprev Cntprev V CE Cnt hℓ z hz46) (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [
        nodeVal V (.var z), .mem (.var z) sKindAnd, .mem (.var z) sKindOr,
        .mem (.var z) sKindTh, allPrev, exPrev, thGe Cntprev (.var z), thGe Cnt (.var z)]) 8
      [.iff (.atom 0) (.or (.and (.atom 1) (.atom 4))
         (.or (.and (.atom 2) (.atom 5)) (.and (.atom 3) (.atom 6)))),
       .atom 3, .neg (.atom 1), .neg (.atom 2), .iff (.atom 6) (.atom 7)]
      [.iff (.atom 0) (.atom 7)] rfl) (by v0r) (by v0r)

/-- Inductive step `semAtLevel d ℓ → semAtLevel d (ℓ + 1)` (`ℓ < d`) in `V0ExtProof`. -/
def v0_semAtLevel_succ (d ℓ Vprev CEprev Cntprev V CE Cnt : Nat) (hℓ : ℓ < d) :
    V0ExtProof
      [ pktValidCode d
      , semAtLevel d ℓ Vprev CEprev Cntprev
      , ceGridAx Vprev CEprev
      , ceGridAx V CE
      , numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CEprev Cntprev pktCELen pktWTerm
      , numOnesForm CE Cnt pktCELen pktWTerm
      , .bAll 45 (.var vF) (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45))) ]
      [ semAtLevel d (ℓ + 1) V CE Cnt ] := by
  refine v0BAllIntro 40 (.var vF)
    (.imp (mem2D sDepthLe (numConst (d + 1)) (.var 40) (numConst (ℓ + 1)))
      (semNodeBody V CE Cnt (.var 40)))
    (fun z => .imp (mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst (ℓ + 1)))
      (semNodeBody V CE Cnt (.var z))) ?_ ?_
  · intro z _
    exact sameShape_semAtLevel_var d (ℓ + 1) V CE Cnt 40 (.var z)
      (by dsimp only [vN]; omega) (by dsimp only [vF]; omega) (by dsimp only [vSm1]; omega)
  · intro z hz
    have hz46 : 46 < z := by
      have h46 := le_maxVar_valDefSucc_45 d ℓ Vprev CEprev Cntprev V
      have hlt := lt_of_mem_bex
        (ψ := SigmaB0Form.bAll 45 (.var vF)
          (.iff (.mem (.var 45) V) (valDefSucc d ℓ Vprev CEprev Cntprev (.var 45))))
        (by v0step8) hz
      omega
    clear hz
    let dLe := mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst ℓ)
    refine v0ImpR (mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst (ℓ + 1)))
      (semNodeBody V CE Cnt (.var z)) ?_
    refine v0Cut1 (.or dLe (.neg dLe))
      (v0W (buildV0ExtTT (v0EnvOf [dLe]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl) (by v0r) (by v0r)) ?_
    refine .orL dLe (.neg dLe) ?_ ?_
    · refine v0BAllUseMem 40 (.var vF) (.var z)
        (.imp (mem2D sDepthLe (numConst (d + 1)) (.var 40) (numConst ℓ))
          (semNodeBody Vprev CEprev Cntprev (.var 40)))
        (.imp dLe (semNodeBody Vprev CEprev Cntprev (.var z)))
        (by dsimp only [semAtLevel]; v0step8)
        (sameShape_semAtLevel_var d ℓ Vprev CEprev Cntprev 40 (.var z)
          (by dsimp only [vN]; omega) (by dsimp only [vF]; omega) (by dsimp only [vSm1]; omega))
        (v0W (.ax (.lt (.var z) (.var vF))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (semNodeBody Vprev CEprev Cntprev (.var z))
        (v0W (buildV0ExtTT (v0EnvOf [dLe, semNodeBody Vprev CEprev Cntprev (.var z)]) 2
          [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
      exact v0W (v0_semNodeBody_succ_preserve d ℓ Vprev CEprev Cntprev V CE Cnt hℓ z hz46) (by v0r) (by v0r)
    · exact v0W (v0_semNodeBody_succ_new d ℓ Vprev CEprev Cntprev V CE Cnt hℓ z hz46) (by v0r) (by v0r)

private theorem lenCtxMaxStrVar_cons (p : Nat × NumTerm) (L : List (Nat × NumTerm)) :
    lenCtxMaxStrVar (p :: L) = max (max p.1 (numTermMaxStrVar p.2)) (lenCtxMaxStrVar L) := rfl

private theorem listMaxStrVar_cons (φ : SigmaB0Form) (Γ : List SigmaB0Form) :
    listMaxStrVar (φ :: Γ) = max (sigmaB0MaxStrVar φ) (listMaxStrVar Γ) := rfl

private def vtc0_extend_level_step (d ℓ : Nat) (hℓ : ℓ < d)
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (hL : lenCtxMaxStrVar L < sVal (ℓ + 1))
    (hΓ : listMaxStrVar Γ < sVal (ℓ + 1))
    (hValid : pktValidCode d ∈ Γ)
    (hSat : pktSatCNF ∈ Γ)
    (hThK : numOnesForm sThK sCntThK pktCELen pktWTerm ∈ Γ)
    (hCntPrev : numOnesForm (sCE ℓ) (sCnt ℓ) pktCELen pktWTerm ∈ Γ)
    (hCEPrev : ceGridAx (sVal ℓ) (sCE ℓ) ∈ Γ)
    (hSemPrev : semAtLevel d ℓ (sVal ℓ) (sCE ℓ) (sCnt ℓ) ∈ Γ)
    (hcont : ∀ (L' : List (Nat × NumTerm)) (Γ' : List SigmaB0Form),
      lenCtxMaxStrVar L' < sVal (ℓ + 2) →
      listMaxStrVar Γ' < sVal (ℓ + 2) →
      pktValidCode d ∈ Γ' →
      pktSatCNF ∈ Γ' →
      numOnesForm sThK sCntThK pktCELen pktWTerm ∈ Γ' →
      numOnesForm (sCE (ℓ + 1)) (sCnt (ℓ + 1)) pktCELen pktWTerm ∈ Γ' →
      ceGridAx (sVal (ℓ + 1)) (sCE (ℓ + 1)) ∈ Γ' →
      semAtLevel d (ℓ + 1) (sVal (ℓ + 1)) (sCE (ℓ + 1)) (sCnt (ℓ + 1)) ∈ Γ' →
      VTC0Proof L' Γ' []) :
    VTC0Proof L Γ [] := by
  let V := sVal (ℓ + 1)
  let CE := sCE (ℓ + 1)
  let Cnt := sCnt (ℓ + 1)
  let compV : SigmaB0Form := .bAll 45 (.var vF)
    (.iff (.mem (.var 45) V) (valDefSucc d ℓ (sVal ℓ) (sCE ℓ) (sCnt ℓ) (.var 45)))
  have hV_gt_cnt : sCnt ℓ < V := by dsimp only [V, sVal, sCnt]; omega
  have hV_ge20 : 20 ≤ sVal ℓ := by dsimp only [sVal]; omega
  have hCE_ge20 : 20 ≤ sCE ℓ := by dsimp only [sCE]; omega
  have hCnt_ge22 : 22 ≤ sCnt ℓ := by dsimp only [sCnt]; omega
  have hValMax : sigmaB0MaxStrVar (valDefSucc d ℓ (sVal ℓ) (sCE ℓ) (sCnt ℓ) (.var 45)) ≤ sCnt ℓ :=
    valDefSucc_maxStrVar d ℓ (sVal ℓ) (sCE ℓ) (sCnt ℓ) (.var 45) (Nat.zero_le _)
      hV_ge20 hCE_ge20 hCnt_ge22 (by dsimp only [sVal, sCnt]; omega) (by dsimp only [sCE, sCnt]; omega)
  have hCompVMax : sigmaB0MaxStrVar compV ≤ V := by
    dsimp only [compV, sigmaB0MaxStrVar]
    rw [(sigmaB0MaxStrVar_iff_imp _ _).2]
    dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega
  refine vtc0CutStrNil hL (by
      have h0 : numTermMaxStrVar (.var vF) = 0 := (by decide)
      dsimp only [V, sVal]; omega) hΓ
    (.comp V (.var vF) (valDefSucc d ℓ (sVal ℓ) (sCE ℓ) (sCnt ℓ) (.var 45)) 45
      (by dsimp only [vF, NumTerm.maxVar]; omega) rfl
      (sigmaB0_hasStrVar_of_gt _ (by omega))) ?_
  have hL1 : lenCtxMaxStrVar ((V, .var vF) :: L) < CE := by
    rw [lenCtxMaxStrVar_cons]
    have hVCE : V < CE := by dsimp only [V, CE, sVal, sCE]; omega
    have hvF0 : numTermMaxStrVar (.var vF) = 0 := by decide
    dsimp only; omega
  have hΓ1 : listMaxStrVar (compV :: Γ) < CE := by
    rw [listMaxStrVar_cons]
    have hVCE : V < CE := by dsimp only [V, CE, sVal, sCE]; omega
    omega
  let compCE : SigmaB0Form := .bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))
  have hCEFormMax : sigmaB0MaxStrVar (ceEntryForm V (.var 45)) ≤ V :=
    ceEntryForm_maxStrVar V (.var 45) (Nat.zero_le _) (by dsimp only [V, sVal]; omega)
  have hCompCEMax : sigmaB0MaxStrVar compCE ≤ CE := by
    dsimp only [compCE, sigmaB0MaxStrVar]
    rw [(sigmaB0MaxStrVar_iff_imp _ _).2]
    dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar, pktCELen, vF, vSm1]
    have hVCE : V < CE := by dsimp only [V, CE, sVal, sCE]; omega
    omega
  refine vtc0CutStrNil hL1 (by
      have h0 : numTermMaxStrVar pktCELen = 0 := (by decide)
      dsimp only [CE, sCE]; omega) hΓ1
    (.comp CE pktCELen (ceEntryForm V (.var 45)) 45
      (by dsimp only [pktCELen, vF, vSm1, NumTerm.maxVar]; omega) rfl
      (sigmaB0_hasStrVar_of_gt _ (by
        have hVCE : V < CE := by dsimp only [V, CE, sVal, sCE]; omega
        omega))) ?_
  have hL2 : lenCtxMaxStrVar ((CE, pktCELen) :: (V, .var vF) :: L) < Cnt := by
    rw [lenCtxMaxStrVar_cons]
    have hCECnt : CE < Cnt := by dsimp only [CE, Cnt, sCE, sCnt]; omega
    have hp0 : numTermMaxStrVar pktCELen = 0 := by decide
    dsimp only; omega
  have hΓ2 : listMaxStrVar (compCE :: compV :: Γ) < Cnt := by
    rw [listMaxStrVar_cons]
    have hCECnt : CE < Cnt := by dsimp only [CE, Cnt, sCE, sCnt]; omega
    omega
  refine vtc0CutStrNil hL2 (by
      have h0 : numTermMaxStrVar (.mul (.add pktCELen .one) pktWTerm) = 0 := (by decide)
      dsimp only [Cnt, sCnt]; omega) hΓ2
    (.numOnesAx rfl CE Cnt pktCELen pktWTerm (by dsimp only [CE, Cnt, sCE, sCnt]; omega) rfl rfl) ?_
  refine .cutSigmaB0 (ceGridAx V CE)
    (.ofV0Ext (v0W (v0_ceGridAx_of_comp V CE) (fun _ hx => by
      rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ hx => hx))) ?_
  refine .cutSigmaB0 (semAtLevel d (ℓ + 1) V CE Cnt)
    (.ofV0Ext (v0W (v0_semAtLevel_succ d ℓ (sVal ℓ) (sCE ℓ) (sCnt ℓ) V CE Cnt hℓ) (fun φ hφ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hValid)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hSemPrev)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hCEPrev)))
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hThK)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hCntPrev)))
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (fun _ hx => hx))) ?_
  have hCntMax : sigmaB0MaxStrVar (numOnesForm CE Cnt pktCELen pktWTerm) ≤ Cnt :=
    sigmaB0MaxStrVar_numOnesForm CE Cnt pktCELen pktWTerm (by dsimp only [CE, Cnt, sCE, sCnt]; omega)
      (by have h0 : numTermMaxStrVar pktCELen = 0 := (by decide); omega)
      (by have h0 : numTermMaxStrVar pktWTerm = 0 := (by decide); omega)
  have hGridMax : sigmaB0MaxStrVar (ceGridAx V CE) ≤ CE :=
    ceGridAx_maxStrVar V CE (by dsimp only [V, sVal]; omega) (by dsimp only [V, CE, sVal, sCE]; omega)
  have hSemMax : sigmaB0MaxStrVar (semAtLevel d (ℓ + 1) V CE Cnt) ≤ Cnt :=
    semAtLevel_maxStrVar d (ℓ + 1) V CE Cnt (by dsimp only [V, sVal]; omega)
      (by dsimp only [CE, sCE]; omega) (by dsimp only [Cnt, sCnt]; omega)
      (by dsimp only [V, Cnt, sVal, sCnt]; omega) (by dsimp only [CE, Cnt, sCE, sCnt]; omega)
  have hCECnt : CE < Cnt := by dsimp only [CE, Cnt, sCE, sCnt]; omega
  have hCnt_lt_next : Cnt < sVal (ℓ + 2) := by dsimp only [Cnt, sCnt, sVal]; omega
  have hL3 : lenCtxMaxStrVar ((Cnt, .mul (.add pktCELen .one) pktWTerm) ::
      (CE, pktCELen) :: (V, .var vF) :: L) < sVal (ℓ + 2) := by
    rw [lenCtxMaxStrVar_cons]
    have hw0 : numTermMaxStrVar (.mul (.add pktCELen .one) pktWTerm) = 0 := by decide
    dsimp only; omega
  have hΓ3 : listMaxStrVar (semAtLevel d (ℓ + 1) V CE Cnt :: ceGridAx V CE ::
      numOnesForm CE Cnt pktCELen pktWTerm :: compCE :: compV :: Γ) < sVal (ℓ + 2) := by
    rw [listMaxStrVar_cons, listMaxStrVar_cons, listMaxStrVar_cons]
    omega
  refine hcont _ _ hL3 hΓ3
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hValid)))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hSat)))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hThK)))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self

private def vtc0_advance_levels (d : Nat) : (k ℓ : Nat) → ℓ + k = d →
    (L : List (Nat × NumTerm)) → (Γ : List SigmaB0Form) →
    lenCtxMaxStrVar L < sVal (ℓ + 1) →
    listMaxStrVar Γ < sVal (ℓ + 1) →
    pktValidCode d ∈ Γ →
    pktSatCNF ∈ Γ →
    numOnesForm sThK sCntThK pktCELen pktWTerm ∈ Γ →
    numOnesForm (sCE ℓ) (sCnt ℓ) pktCELen pktWTerm ∈ Γ →
    ceGridAx (sVal ℓ) (sCE ℓ) ∈ Γ →
    semAtLevel d ℓ (sVal ℓ) (sCE ℓ) (sCnt ℓ) ∈ Γ →
    (∀ (L' : List (Nat × NumTerm)) (Γ' : List SigmaB0Form),
      pktValidCode d ∈ Γ' →
      pktSatCNF ∈ Γ' →
      numOnesForm sThK sCntThK pktCELen pktWTerm ∈ Γ' →
      numOnesForm (sCE d) (sCnt d) pktCELen pktWTerm ∈ Γ' →
      ceGridAx (sVal d) (sCE d) ∈ Γ' →
      semAtLevel d d (sVal d) (sCE d) (sCnt d) ∈ Γ' →
      VTC0Proof L' Γ' []) →
    VTC0Proof L Γ []
  | 0, ℓ, hsum, L, Γ, _, _, h1, h2, h3, h4, h5, h6, hcont => by
      obtain rfl : ℓ = d := by omega
      exact hcont L Γ h1 h2 h3 h4 h5 h6
  | k + 1, ℓ, hsum, L, Γ, hL, hΓ, h1, h2, h3, h4, h5, h6, hcont =>
      vtc0_extend_level_step d ℓ (by omega) L Γ hL hΓ h1 h2 h3 h4 h5 h6
        fun L' Γ' hL' hΓ' h1' h2' h3' h4' h5' h6' =>
          vtc0_advance_levels d k (ℓ + 1) (by omega) L' Γ' hL' hΓ' h1' h2' h3' h4' h5' h6' hcont

/-- Builds global threshold counter `sCntThK` and all inductive level invariants `semAtLevel d 0..d`
inside `VTC0Proof`, handing the extended context `(L, Γ)` containing `semAtLevel d d` to a continuation. -/
def vtc0_with_semAtLevel_d (d : Nat)
    (hcont : ∀ (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form),
      pktValidCode d ∈ Γ →
      pktSatCNF ∈ Γ →
      numOnesForm sThK sCntThK pktCELen pktWTerm ∈ Γ →
      numOnesForm (sCE d) (sCnt d) pktCELen pktWTerm ∈ Γ →
      ceGridAx (sVal d) (sCE d) ∈ Γ →
      semAtLevel d d (sVal d) (sCE d) (sCnt d) ∈ Γ →
      VTC0Proof L Γ []) :
    VTC0Proof (pktLenCtx d) [pktValidCode d, pktSatCNF] [] := by
  have hL0 : lenCtxMaxStrVar (pktLenCtx d) < sCntThK := by
    have h := pktLenCtx_maxStrVar d; dsimp only [sCntThK]; omega
  have hΓ0 : listMaxStrVar [pktValidCode d, pktSatCNF] < sCntThK := by
    rw [listMaxStrVar_cons, listMaxStrVar_cons]
    have h1 := pktValidCode_maxStrVar d
    have h2 := pktSatCNF_maxStrVar
    have hnil : listMaxStrVar [] = 0 := rfl
    dsimp only [sCntThK]; omega
  refine vtc0CutStrNil hL0 (by decide) hΓ0
    (.numOnesAx rfl sThK sCntThK pktCELen pktWTerm (by dsimp only [sThK, sCntThK]; omega)
      (by decide) (by decide)) ?_
  have h01 : sCntThK < sVal 0 := by decide
  have hVCE0 : sVal 0 < sCE 0 := by decide
  have hCECnt0 : sCE 0 < sCnt 0 := by decide
  have hCnt0_lt : sCnt 0 < sVal 1 := by decide
  have hCntThKMax : sigmaB0MaxStrVar (numOnesForm sThK sCntThK pktCELen pktWTerm) ≤ sCntThK :=
    sigmaB0MaxStrVar_numOnesForm sThK sCntThK pktCELen pktWTerm
      (by dsimp only [sThK, sCntThK]; omega) (by decide) (by decide)
  have hL1 : lenCtxMaxStrVar ((sCntThK, .mul (.add pktCELen .one) pktWTerm) :: pktLenCtx d) < sVal 0 := by
    rw [lenCtxMaxStrVar_cons]
    have hw0 : numTermMaxStrVar (.mul (.add pktCELen .one) pktWTerm) = 0 := by decide
    dsimp only; omega
  have hΓ1 : listMaxStrVar (numOnesForm sThK sCntThK pktCELen pktWTerm :: [pktValidCode d, pktSatCNF]) < sVal 0 := by
    rw [listMaxStrVar_cons]
    omega
  let compV0 : SigmaB0Form := .bAll 45 (.var vF) (.iff (.mem (.var 45) (sVal 0)) (valDef0 (.var 45)))
  have hVal0Max : sigmaB0MaxStrVar (valDef0 (.var 45)) ≤ 19 := valDef0_maxStrVar (.var 45) (by decide)
  have hCompV0Max : sigmaB0MaxStrVar compV0 ≤ sVal 0 := by
    dsimp only [compV0, sigmaB0MaxStrVar]
    rw [(sigmaB0MaxStrVar_iff_imp _ _).2]
    dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar]
    have h19 : 19 ≤ sVal 0 := by decide
    omega
  refine vtc0CutStrNil hL1 (by decide) hΓ1
    (.comp (sVal 0) (.var vF) (valDef0 (.var 45)) 45
      (by dsimp only [vF, NumTerm.maxVar]; omega) (by decide)
      (sigmaB0_hasStrVar_of_gt _ (by dsimp only [sVal]; omega))) ?_
  have hL2 : lenCtxMaxStrVar ((sVal 0, .var vF) ::
      (sCntThK, .mul (.add pktCELen .one) pktWTerm) :: pktLenCtx d) < sCE 0 := by
    rw [lenCtxMaxStrVar_cons]
    have hvF0 : numTermMaxStrVar (.var vF) = 0 := by decide
    dsimp only; omega
  have hΓ2 : listMaxStrVar (compV0 :: numOnesForm sThK sCntThK pktCELen pktWTerm ::
      [pktValidCode d, pktSatCNF]) < sCE 0 := by
    rw [listMaxStrVar_cons]
    omega
  let compCE0 : SigmaB0Form := .bAll 45 pktCELen (.iff (.mem (.var 45) (sCE 0)) (ceEntryForm (sVal 0) (.var 45)))
  have hCEForm0Max : sigmaB0MaxStrVar (ceEntryForm (sVal 0) (.var 45)) ≤ sVal 0 :=
    ceEntryForm_maxStrVar (sVal 0) (.var 45) (Nat.zero_le _) (by dsimp only [sVal]; omega)
  have hCompCE0Max : sigmaB0MaxStrVar compCE0 ≤ sCE 0 := by
    dsimp only [compCE0, sigmaB0MaxStrVar]
    rw [(sigmaB0MaxStrVar_iff_imp _ _).2]
    dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar, pktCELen, vF, vSm1]
    omega
  refine vtc0CutStrNil hL2 (by decide) hΓ2
    (.comp (sCE 0) pktCELen (ceEntryForm (sVal 0) (.var 45)) 45
      (by dsimp only [pktCELen, vF, vSm1, NumTerm.maxVar]; omega) (by decide)
      (sigmaB0_hasStrVar_of_gt _ (by omega))) ?_
  have hL3 : lenCtxMaxStrVar ((sCE 0, pktCELen) :: (sVal 0, .var vF) ::
      (sCntThK, .mul (.add pktCELen .one) pktWTerm) :: pktLenCtx d) < sCnt 0 := by
    rw [lenCtxMaxStrVar_cons]
    have hw0 : numTermMaxStrVar pktCELen = 0 := by decide
    dsimp only; omega
  have hΓ3 : listMaxStrVar (compCE0 :: compV0 :: numOnesForm sThK sCntThK pktCELen pktWTerm ::
      [pktValidCode d, pktSatCNF]) < sCnt 0 := by
    rw [listMaxStrVar_cons]
    omega
  refine vtc0CutStrNil hL3 (by decide) hΓ3
    (.numOnesAx rfl (sCE 0) (sCnt 0) pktCELen pktWTerm (by dsimp only [sCE, sCnt]; omega)
      (by decide) (by decide)) ?_
  refine .cutSigmaB0 (ceGridAx (sVal 0) (sCE 0))
    (.ofV0Ext (v0W (v0_ceGridAx_of_comp (sVal 0) (sCE 0)) (fun _ hx => by
      rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ hx => hx))) ?_
  refine .cutSigmaB0 (semAtLevel d 0 (sVal 0) (sCE 0) (sCnt 0))
    (.ofV0Ext (v0W (v0_semAtLevel_zero d) (fun φ hφ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (fun _ hx => hx))) ?_
  have hCnt0Max : sigmaB0MaxStrVar (numOnesForm (sCE 0) (sCnt 0) pktCELen pktWTerm) ≤ sCnt 0 :=
    sigmaB0MaxStrVar_numOnesForm (sCE 0) (sCnt 0) pktCELen pktWTerm
      (by dsimp only [sCE, sCnt]; omega) (by decide) (by decide)
  have hGrid0Max : sigmaB0MaxStrVar (ceGridAx (sVal 0) (sCE 0)) ≤ sCE 0 :=
    ceGridAx_maxStrVar (sVal 0) (sCE 0) (by dsimp only [sVal]; omega) (by dsimp only [sVal, sCE]; omega)
  have hSem0Max : sigmaB0MaxStrVar (semAtLevel d 0 (sVal 0) (sCE 0) (sCnt 0)) ≤ sCnt 0 :=
    semAtLevel_maxStrVar d 0 (sVal 0) (sCE 0) (sCnt 0) (by dsimp only [sVal]; omega)
      (by dsimp only [sCE]; omega) (by dsimp only [sCnt]; omega)
      (by dsimp only [sVal, sCnt]; omega) (by dsimp only [sCE, sCnt]; omega)
  have hL4 : lenCtxMaxStrVar ((sCnt 0, .mul (.add pktCELen .one) pktWTerm) ::
      (sCE 0, pktCELen) :: (sVal 0, .var vF) ::
      (sCntThK, .mul (.add pktCELen .one) pktWTerm) :: pktLenCtx d) < sVal 1 := by
    rw [lenCtxMaxStrVar_cons]
    have hw0 : numTermMaxStrVar (.mul (.add pktCELen .one) pktWTerm) = 0 := by decide
    dsimp only; omega
  have hΓ4 : listMaxStrVar (semAtLevel d 0 (sVal 0) (sCE 0) (sCnt 0) :: ceGridAx (sVal 0) (sCE 0) ::
      numOnesForm (sCE 0) (sCnt 0) pktCELen pktWTerm :: compCE0 :: compV0 ::
      numOnesForm sThK sCntThK pktCELen pktWTerm :: [pktValidCode d, pktSatCNF]) < sVal 1 := by
    rw [listMaxStrVar_cons, listMaxStrVar_cons, listMaxStrVar_cons, listMaxStrVar_cons, listMaxStrVar_cons]
    omega
  exact vtc0_advance_levels d d 0 (Nat.zero_add d) _ _ hL4 hΓ4
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self hcont

/-! ### Part 3: Step-by-Step Sequent Soundness & `VTC⁰ ⊢ RFN_d(PKT)` -/

/-- Counterexample predicate stating step `t` falsifies its sequent under `sAlpha` (`Val(L)` and `¬Val(R)`). -/
def seqFalse (d : Nat) (t : NumTerm) : SigmaB0Form :=
  .and
    (.bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14))))
    (.bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14)))))

/-- Variable-absence preservation under updating an unused variable in `evalSub`. -/
theorem evalSub_updateEnv_unused (y : Nat) (st : NumTerm) (s₂ : Nat → NumTerm)
    (ρ L : Nat → Nat) : ∀ s : NumTerm, numTermHasVar y s = false →
    evalSub (updateEnv s₂ y st) ρ L s = evalSub s₂ ρ L s
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var v, hv => by
      dsimp only [numTermHasVar] at hv
      have hne : v ≠ y := by simp only [decide_eq_false_iff_not] at hv; exact hv
      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hne]
  | .add a b, hab => by
      dsimp only [numTermHasVar] at hab
      simp only [Bool.or_eq_false_iff] at hab
      change evalSub (updateEnv s₂ y st) ρ L a + evalSub (updateEnv s₂ y st) ρ L b =
        evalSub s₂ ρ L a + evalSub s₂ ρ L b
      rw [evalSub_updateEnv_unused y st s₂ ρ L a hab.1, evalSub_updateEnv_unused y st s₂ ρ L b hab.2]
  | .mul a b, hab => by
      dsimp only [numTermHasVar] at hab
      simp only [Bool.or_eq_false_iff] at hab
      change evalSub (updateEnv s₂ y st) ρ L a * evalSub (updateEnv s₂ y st) ρ L b =
        evalSub s₂ ρ L a * evalSub s₂ ρ L b
      rw [evalSub_updateEnv_unused y st s₂ ρ L a hab.1, evalSub_updateEnv_unused y st s₂ ρ L b hab.2]

/-- `SameArithShapeEnv` invariance for `nodeVal`. -/
theorem sameShape_nodeVal {C : List SigmaB0Form} (V : Nat) {s₁ s₂ : Nat → NumTerm}
    {u₁ u₂ : NumTerm}
    (hF : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var vF) = evalSub s₂ ρ L (.var vF))
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hbu : numTermHasVar (max u₁.maxVar vF + 1) u₁ = false)
    (hbv : numTermHasVar (max u₂.maxVar vF + 1) u₂ = false) :
    SameArithShapeEnv C s₁ s₂ (nodeVal V u₁) (nodeVal V u₂) := by
  dsimp only [nodeVal]
  let b₁ := max u₁.maxVar vF + 1
  let b₂ := max u₂.maxVar vF + 1
  have hb₁F : vF ≠ b₁ := by dsimp only [b₁, vF]; omega
  have hb₂F : vF ≠ b₂ := by dsimp only [b₂, vF]; omega
  refine ⟨hF, fun t => ?_⟩
  have hF' : ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ b₁ t) ρ L (.var vF) = evalSub (updateEnv s₂ b₂ t) ρ L (.var vF) := fun ρ L hC => by
    change (updateEnv s₁ b₁ t vF).evalLen ρ L = (updateEnv s₂ b₂ t vF).evalLen ρ L
    rw [updateEnv_ne _ _ hb₁F, updateEnv_ne _ _ hb₂F]
    exact hF ρ L hC
  have hu' : ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ b₁ t) ρ L u₁ = evalSub (updateEnv s₂ b₂ t) ρ L u₂ := fun ρ L hC => by
    rw [evalSub_updateEnv_unused b₁ t s₁ ρ L u₁ hbu, evalSub_updateEnv_unused b₂ t s₂ ρ L u₂ hbv]
    exact hu ρ L hC
  have ht' : ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ b₁ t) ρ L (.var b₁) = evalSub (updateEnv s₂ b₂ t) ρ L (.var b₂) := fun ρ L _ => by
    dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact ⟨mem2D_shape sBase hF' hu' ht', sameShape_iff ⟨rfl, hu'⟩ ⟨rfl, ht'⟩⟩

private theorem sameShape_seqFalse_side (X x : Nat) (u₁ u₂ : NumTerm)
    (hxF : x ≠ vF)
    (h14u₁ : numTermHasVar 14 u₁ = false) (h14u₂ : numTermHasVar 14 u₂ = false)
    (hu : ∀ ρ L, evalSub (updateEnv NumTerm.var x u₁) ρ L u₁ = evalSub NumTerm.var ρ L u₂)
    (posLit : NumTerm → SigmaB0Form)
    (hpos : ∀ s : NumTerm, SameArithShapeEnv [] (updateEnv (updateEnv NumTerm.var x u₁) 14 s)
      (updateEnv NumTerm.var 14 s) (posLit (.var 14)) (posLit (.var 14))) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x u₁) NumTerm.var
      (.bAll 14 (.var vF) (.imp (mem2D X (.var vF) u₁ (.var 14)) (posLit (.var 14))))
      (.bAll 14 (.var vF) (.imp (mem2D X (.var vF) u₂ (.var 14)) (posLit (.var 14)))) := by
  refine ⟨fun ρ L _ => by
      change (updateEnv NumTerm.var x u₁ vF).evalLen ρ L = ρ vF
      rw [updateEnv_ne _ _ hxF.symm]; rfl,
    fun s => ?_⟩
  have h14vF : vF ≠ 14 := by dsimp only [vF]; omega
  have hf14 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv (updateEnv NumTerm.var x u₁) 14 s) ρ L (.var vF) =
        evalSub (updateEnv NumTerm.var 14 s) ρ L (.var vF) := fun ρ L _ => by
    change (updateEnv (updateEnv NumTerm.var x u₁) 14 s vF).evalLen ρ L =
      (updateEnv NumTerm.var 14 s vF).evalLen ρ L
    rw [updateEnv_ne _ _ h14vF, updateEnv_ne _ _ h14vF, updateEnv_ne _ _ hxF.symm]
  have hu' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv (updateEnv NumTerm.var x u₁) 14 s) ρ L u₁ =
        evalSub (updateEnv NumTerm.var 14 s) ρ L u₂ := fun ρ L _ => by
    rw [evalSub_updateEnv_unused 14 s _ ρ L u₁ h14u₁, evalSub_updateEnv_unused 14 s _ ρ L u₂ h14u₂]
    exact hu ρ L
  have hv14 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv (updateEnv NumTerm.var x u₁) 14 s) ρ L (.var 14) =
        evalSub (updateEnv NumTerm.var 14 s) ρ L (.var 14) := fun ρ L _ => by
    dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact ⟨mem2D_shape X hf14 hu' hv14, hpos s⟩

/-- `SameArithShapeEnv` invariance for `seqFalse`. -/
theorem sameShape_seqFalse (d x : Nat) (u₁ u₂ : NumTerm)
    (hxF : x ≠ vF)
    (h14u₁ : numTermHasVar 14 u₁ = false) (h14u₂ : numTermHasVar 14 u₂ = false)
    (hu : ∀ ρ L, evalSub (updateEnv NumTerm.var x u₁) ρ L u₁ = evalSub NumTerm.var ρ L u₂) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x u₁) NumTerm.var (seqFalse d u₁) (seqFalse d u₂) := by
  have hNV : ∀ s : NumTerm, SameArithShapeEnv [] (updateEnv (updateEnv NumTerm.var x u₁) 14 s)
      (updateEnv NumTerm.var 14 s) (nodeVal (sVal d) (.var 14)) (nodeVal (sVal d) (.var 14)) := fun s => by
    have h14vF : vF ≠ 14 := by dsimp only [vF]; omega
    refine sameShape_nodeVal (sVal d)
      (fun ρ L _ => by
        change (updateEnv (updateEnv NumTerm.var x u₁) 14 s vF).evalLen ρ L =
          (updateEnv NumTerm.var 14 s vF).evalLen ρ L
        rw [updateEnv_ne _ _ h14vF, updateEnv_ne _ _ h14vF, updateEnv_ne _ _ hxF.symm])
      (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
      (by dsimp only [numTermHasVar, NumTerm.maxVar]; exact decide_eq_false (by omega))
      (by dsimp only [numTermHasVar, NumTerm.maxVar]; exact decide_eq_false (by omega))
  refine ⟨sameShape_seqFalse_side sL x u₁ u₂ hxF h14u₁ h14u₂ hu (nodeVal (sVal d)) hNV, ?_⟩
  exact sameShape_seqFalse_side sR x u₁ u₂ hxF h14u₁ h14u₂ hu (fun u => .neg (nodeVal (sVal d) u)) hNV

/-- Maximum variable index of any element of `l` is bounded by `listMaxVar l`. -/
theorem mem_maxVar_le_listMaxVar : ∀ {l : List SigmaB0Form} {φ : SigmaB0Form},
    φ ∈ l → φ.maxVar ≤ listMaxVar l
  | [], _, h => nomatch h
  | a :: l, φ, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (mem_maxVar_le_listMaxVar hmem) (le_max_right _ _)

/-- Subset predicate `X(src) ⊆ X(dst)`. -/
def rSubSubset (X : Nat) (src dst : NumTerm) : SigmaB0Form :=
  .bAll 14 (.var vF) (.imp (mem2D X (.var vF) src (.var 14)) (mem2D X (.var vF) dst (.var 14)))
/-- One-element subset predicate `X(src) ⊆ X(dst) ∪ {e1}`. -/
def rSubSubset1 (X : Nat) (src dst e1 : NumTerm) : SigmaB0Form :=
  .bAll 14 (.var vF) (.imp (mem2D X (.var vF) src (.var 14))
    (.or (mem2D X (.var vF) dst (.var 14)) (.eq (.var 14) e1)))
/-- Two-element subset predicate `X(src) ⊆ X(dst) ∪ {e1, e2}`. -/
def rSubSubset2 (X : Nat) (src dst e1 e2 : NumTerm) : SigmaB0Form :=
  .bAll 14 (.var vF) (.imp (mem2D X (.var vF) src (.var 14))
    (.or (mem2D X (.var vF) dst (.var 14)) (.or (.eq (.var 14) e1) (.eq (.var 14) e2))))
/-- Exposed `pktStepAx` predicate (`step t` is an axiom). -/
def rPktStep0 (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF) (.and (mem2D sL (.var vF) t (.var 20)) (mem2D sR (.var vF) t (.var 20)))
/-- Exposed `pktStepHyp` predicate (`step t` introduces a CNF clause). -/
def rPktStep1 (t : NumTerm) : SigmaB0Form :=
  .bEx 11 (.var vC) (.bEx 20 (.var vF)
    (.and (mem2D sR (.var vF) t (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
      (.and (.mem (.var 20) sKindOr) (.bAll 19 (.var vN)
        (.and (.imp (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.bEx 12 pktStride
            (.and (mem2D sChAct pktStride (.var 20) (.var 12)) (.bEx 16 (.var vF) (.bEx 15 (.var vF)
              (.and (mem3D sChId pktStride (.var vF) (.var 20) (.var 12) (.var 16))
                (.and (.neg (.mem (.var 16) sPar)) (.and (mem2D sBase (.var vF) (.var 16) (.var 15))
                  (.and (.mem (.var 15) sKindVar) (mem2D sVarLit (.var vN) (.var 15) (.var 19)))))))))))
          (.imp (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (.bEx 12 pktStride
            (.and (mem2D sChAct pktStride (.var 20) (.var 12)) (.bEx 16 (.var vF) (.bEx 15 (.var vF)
              (.and (mem3D sChId pktStride (.var vF) (.var 20) (.var 12) (.var 16))
                (.and (.mem (.var 16) sPar) (.and (mem2D sBase (.var vF) (.var 16) (.var 15))
                  (.and (.mem (.var 15) sKindVar) (mem2D sVarLit (.var vN) (.var 15) (.var 19)))))))))))))))))
/-- Exposed `pktStepConstFalseL` predicate. -/
def rPktStep2 (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF) (.and (mem2D sL (.var vF) t (.var 20))
    (.and (.neg (.mem (.var 20) sKindNeg)) (.mem (.var 20) sKindC0)))
/-- Exposed `pktStepConstTrueR` predicate. -/
def rPktStep3 (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF) (.and (mem2D sR (.var vF) t (.var 20))
    (.and (.neg (.mem (.var 20) sKindNeg)) (.mem (.var 20) sKindC1)))
/-- Exposed `pktStepStruct` predicate. -/
def rPktStep4 (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.and (rSubSubset sL (.var 11) t) (rSubSubset sR (.var 11) t))
/-- Exposed `pktStepCut` predicate. -/
def rPktStep5 (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 12 t (.bEx 29 (.var vF)
    (.and (rSubSubset sL (.var 11) t) (.and (rSubSubset1 sR (.var 11) t (.var 29))
      (.and (rSubSubset1 sL (.var 12) t (.var 29)) (rSubSubset sR (.var 12) t))))))
/-- Exposed `pktStepNegL` predicate. -/
def rPktStep6 (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 20 (.var vF) (.bEx 29 (.var vF)
    (.and (mem2D sL (.var vF) t (.var 20)) (.and (.mem (.var 20) sKindNeg)
      (.and (mem2D sNegCh (.var vF) (.var 20) (.var 29))
        (.and (rSubSubset sL (.var 11) t) (rSubSubset1 sR (.var 11) t (.var 29))))))))
/-- Exposed `pktStepNegR` predicate. -/
def rPktStep7 (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 20 (.var vF) (.bEx 29 (.var vF)
    (.and (mem2D sR (.var vF) t (.var 20)) (.and (.mem (.var 20) sKindNeg)
      (.and (mem2D sNegCh (.var vF) (.var 20) (.var 29))
        (.and (rSubSubset1 sL (.var 11) t (.var 29)) (rSubSubset sR (.var 11) t)))))))
/-- Exposed `pktStepAndL` predicate. -/
def rPktStep8 (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 20 (.var vF) (.bEx 28 pktStride (.bEx 16 (.var vF)
    (.and (mem2D sL (.var vF) t (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
      (.and (.mem (.var 20) sKindAnd) (.and (mem2D sChAct pktStride (.var 20) (.var 28))
        (.and (mem3D sChId pktStride (.var vF) (.var 20) (.var 28) (.var 16))
          (.and (rSubSubset1 sL (.var 11) t (.var 16)) (rSubSubset sR (.var 11) t))))))))))
/-- Exposed `pktStepAndR` predicate. -/
def rPktStep9 (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF) (.and (mem2D sR (.var vF) t (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
    (.and (.mem (.var 20) sKindAnd) (.bAll 12 pktStride
      (.imp (mem2D sChAct pktStride (.var 20) (.var 12)) (.bEx 16 (.var vF) (.bEx 13 t
        (.and (mem3D sChId pktStride (.var vF) (.var 20) (.var 12) (.var 16))
          (.and (rSubSubset sL (.var 13) t) (rSubSubset1 sR (.var 13) t (.var 16)))))))))))
/-- Exposed `pktStepOrL` predicate. -/
def rPktStep10 (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF) (.and (mem2D sL (.var vF) t (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
    (.and (.mem (.var 20) sKindOr) (.bAll 12 pktStride
      (.imp (mem2D sChAct pktStride (.var 20) (.var 12)) (.bEx 16 (.var vF) (.bEx 13 t
        (.and (mem3D sChId pktStride (.var vF) (.var 20) (.var 12) (.var 16))
          (.and (rSubSubset1 sL (.var 13) t (.var 16)) (rSubSubset sR (.var 13) t))))))))))
/-- Exposed `pktStepOrR` predicate. -/
def rPktStep11 (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 20 (.var vF) (.bEx 28 pktStride (.bEx 16 (.var vF)
    (.and (mem2D sR (.var vF) t (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
      (.and (.mem (.var 20) sKindOr) (.and (mem2D sChAct pktStride (.var 20) (.var 28))
        (.and (mem3D sChId pktStride (.var vF) (.var 20) (.var 28) (.var 16))
          (.and (rSubSubset sL (.var 11) t) (rSubSubset1 sR (.var 11) t (.var 16)))))))))))
/-- Exposed `pktStepThZeroR` predicate. -/
def rPktStep12 (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF) (.and (mem2D sR (.var vF) t (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
    (.and (.mem (.var 20) sKindTh) (.neg (mem2D sThK pktStride (.var 20) .zero)))))
/-- Exposed `pktStepThEmptyL` predicate. -/
def rPktStep13 (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF) (.and (mem2D sL (.var vF) t (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
    (.and (.mem (.var 20) sKindTh) (.and (.neg (mem2D sChAct pktStride (.var 20) .zero))
      (mem2D sThK pktStride (.var 20) .zero)))))
/-- Exposed threshold cons body predicate shared by `ThConsL` and `ThConsR`. -/
def rPktStepThBody (w1 w2 w3 w4 : NumTerm) : SigmaB0Form :=
  .and (.neg (.mem w1 sKindNeg)) (.and (.mem w1 sKindTh) (.and (.neg (.mem w2 sKindNeg)) (.and (.mem w2 sKindTh)
    (.and (.neg (.mem w3 sKindNeg)) (.and (.mem w3 sKindTh) (.and (mem2D sChAct pktStride w1 .zero)
      (.and (mem3D sChId pktStride (.var vF) w1 .zero w4)
        (.and (.bAll 26 (.var vSm1) (.and
            (.iff (mem2D sChAct pktStride w1 (.add (.var 26) .one)) (mem2D sChAct pktStride w2 (.var 26)))
            (.bAll 16 (.var vF) (.iff (mem3D sChId pktStride (.var vF) w1 (.add (.var 26) .one) (.var 16))
              (mem3D sChId pktStride (.var vF) w2 (.var 26) (.var 16))))))
          (.and (.bAll 26 pktStride (.and
              (.iff (mem2D sChAct pktStride w3 (.var 26)) (mem2D sChAct pktStride w2 (.var 26)))
              (.bAll 16 (.var vF) (.iff (mem3D sChId pktStride (.var vF) w3 (.var 26) (.var 16))
                (mem3D sChId pktStride (.var vF) w2 (.var 26) (.var 16))))))
            (.and (mem2D sThK pktStride w1 .zero)
              (.and (.bAll 26 (.var vSm1)
                  (.iff (mem2D sThK pktStride w1 (.add (.var 26) .one)) (mem2D sThK pktStride w2 (.var 26))))
                (.or (.and (mem2D sThK pktStride w3 .zero) (.bAll 26 (.var vSm1)
                    (.iff (mem2D sThK pktStride w3 (.add (.var 26) .one)) (mem2D sThK pktStride w2 (.var 26)))))
                  (.bEx 27 (.var vSm1) (.and (.bAll 26 (.var 27) (mem2D sChAct pktStride w2 (.var 26)))
                    (.and (.neg (mem2D sChAct pktStride w2 (.var 27))) (.and (mem2D sThK pktStride w2 (.var 27))
                      (.bAll 26 pktStride (.iff (mem2D sThK pktStride w3 (.var 26))
                        (mem2D sThK pktStride w2 (.var 26))))))))))))))))))))
/-- Exposed `pktStepThConsL` predicate. -/
def rPktStep14 (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 12 t (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF)
    (.and (mem2D sL (.var vF) t (.var 21)) (.and (rPktStepThBody (.var 21) (.var 22) (.var 23) (.var 29))
      (.and (rSubSubset2 sL (.var 11) t (.var 29) (.var 22)) (.and (rSubSubset sR (.var 11) t)
        (.and (rSubSubset1 sL (.var 12) t (.var 23)) (rSubSubset sR (.var 12) t)))))))))))
/-- Exposed `pktStepThConsR` predicate. -/
def rPktStep15 (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 12 t (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF)
    (.and (mem2D sR (.var vF) t (.var 21)) (.and (rPktStepThBody (.var 21) (.var 22) (.var 23) (.var 29))
      (.and (rSubSubset sL (.var 11) t) (.and (rSubSubset1 sR (.var 11) t (.var 22))
        (.and (rSubSubset sL (.var 12) t) (rSubSubset2 sR (.var 12) t (.var 29) (.var 23))))))))))))

/-- Definitional unfolding of `pktStepValidAt` into the 16 exposed step predicates. -/
theorem pktStepValidAt_eq (t : NumTerm) :
    pktStepValidAt t = orListForm
      [ rPktStep0 t, rPktStep1 t, rPktStep2 t, rPktStep3 t
      , rPktStep4 t, rPktStep5 t, rPktStep6 t, rPktStep7 t
      , rPktStep8 t, rPktStep9 t, rPktStep10 t, rPktStep11 t
      , rPktStep12 t, rPktStep13 t, rPktStep14 t, rPktStep15 t ] := rfl

/-- Casts `pktStepValidAt t` into `orListForm [rPktStep0 t, ..., rPktStep15 t]`. -/
def v0_pkt_stepValidAt_cast (t : NumTerm) :
    V0ExtProof [pktStepValidAt t] [orListForm
      [ rPktStep0 t, rPktStep1 t, rPktStep2 t, rPktStep3 t
      , rPktStep4 t, rPktStep5 t, rPktStep6 t, rPktStep7 t
      , rPktStep8 t, rPktStep9 t, rPktStep10 t, rPktStep11 t
      , rPktStep12 t, rPktStep13 t, rPktStep14 t, rPktStep15 t ]] :=
  cast (congrArg (fun x => V0ExtProof [pktStepValidAt t] [x]) (pktStepValidAt_eq t)) (.ax (pktStepValidAt t))

/-- Congruence for `nodeVal V` under term equality `u = v`. -/
def v0_nodeVal_eq_cong (V : Nat) (u v : NumTerm)
    (hbu : numTermHasVar (max u.maxVar vF + 1) u = false)
    (hbv : numTermHasVar (max v.maxVar vF + 1) v = false) :
    V0ExtProof [.eq u v, nodeVal V v] [nodeVal V u] := by
  have hsh : SameArithShapeEnv [.eq u v] NumTerm.var NumTerm.var (nodeVal V u) (nodeVal V v) :=
    sameShape_nodeVal V (fun _ _ _ => rfl) (fun ρ L h => by
      have h0 := h (.eq u v) List.mem_cons_self
      dsimp only [satArithAtom] at h0
      exact decide_eq_true_eq.mp h0) hbu hbv
  have pair := v0ShapeEqCond [.eq u v] (fun φ hm => by
    rcases List.mem_singleton.mp hm with rfl; rfl) (nodeVal V u) (nodeVal V v) hsh
  exact v0W pair.2 (by v0r) (by v0r)

private theorem sameShape_mem2D_var14 (X : Nat) (s : NumTerm) (hs14 : numTermHasVar 14 s = false)
    (j : Nat) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 14 (.var j)) NumTerm.var
      (mem2D X (.var vF) s (.var 14)) (mem2D X (.var vF) s (.var j)) :=
  mem2D_shape X
    (fun ρ L _ => by
      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vF]; omega)]; rfl)
    (fun ρ L _ => evalSub_updateEnv_unused 14 (.var j) NumTerm.var ρ L s hs14)
    (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)

/-- Pulls universal literal validity back along `rSubSubset X s t`. -/
def v0_pkt_sub0 (X : Nat) (litF : NumTerm → SigmaB0Form) (s t : NumTerm)
    (hs14 : numTermHasVar 14 s = false) (ht14 : numTermHasVar 14 t = false)
    (hlit : ∀ j : Nat, 14 < j → SameArithShapeEnv [] (updateEnv NumTerm.var 14 (.var j)) NumTerm.var
      (litF (.var 14)) (litF (.var j))) :
    V0ExtProof
      [ rSubSubset X s t
      , .bAll 14 (.var vF) (.imp (mem2D X (.var vF) t (.var 14)) (litF (.var 14))) ]
      [ .bAll 14 (.var vF) (.imp (mem2D X (.var vF) s (.var 14)) (litF (.var 14))) ] := by
  refine v0BAllIntro 14 (.var vF)
    (.imp (mem2D X (.var vF) s (.var 14)) (litF (.var 14)))
    (fun j => .imp (mem2D X (.var vF) s (.var j)) (litF (.var j)))
    (fun j hj => by
      have h14j : 14 < j := lt_var_in_ball_max (by
        have hle : 14 ≤ (mem2D X (.var vF) s (.var 14)).maxVar := by
          dsimp only [mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        rw [maxVar_imp]; exact le_trans hle (le_max_left _ _)) hj
      exact ⟨sameShape_mem2D_var14 X s hs14 j, hlit j h14j⟩) ?_
  intro j hj
  have h14j : 14 < j := lt_var_in_ball_max (by
    have hle : 14 ≤ (mem2D X (.var vF) s (.var 14)).maxVar := by
      dsimp only [mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    rw [maxVar_imp]; exact le_trans hle (le_max_left _ _)) hj
  refine v0BAllUseMem 14 (.var vF) (.var j)
    (.imp (mem2D X (.var vF) s (.var 14)) (mem2D X (.var vF) t (.var 14)))
    (.imp (mem2D X (.var vF) s (.var j)) (mem2D X (.var vF) t (.var j)))
    (by dsimp only [rSubSubset]; v0step8)
    (by exact ⟨sameShape_mem2D_var14 X s hs14 j, sameShape_mem2D_var14 X t ht14 j⟩)
    (v0W (.ax (.lt (.var j) (.var vF))) (by v0r) (by v0r)) ?_
  refine v0BAllUseMem 14 (.var vF) (.var j)
    (.imp (mem2D X (.var vF) t (.var 14)) (litF (.var 14)))
    (.imp (mem2D X (.var vF) t (.var j)) (litF (.var j)))
    (by v0step8)
    (by exact ⟨sameShape_mem2D_var14 X t ht14 j, hlit j h14j⟩)
    (v0W (.ax (.lt (.var j) (.var vF))) (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [
      mem2D X (.var vF) s (.var j), mem2D X (.var vF) t (.var j), litF (.var j)]) 3
    [.imp (.atom 0) (.atom 1), .imp (.atom 1) (.atom 2)] [.imp (.atom 0) (.atom 2)] rfl) (by v0r) (by v0r)

/-- Pulls universal literal validity back along `rSubSubset1 X s t e1` given `litF e1`. -/
def v0_pkt_sub1 (X : Nat) (litF : NumTerm → SigmaB0Form) (s t e1 : NumTerm)
    (hs14 : numTermHasVar 14 s = false) (ht14 : numTermHasVar 14 t = false)
    (he14 : numTermHasVar 14 e1 = false)
    (hlit : ∀ j : Nat, 14 < j → SameArithShapeEnv [] (updateEnv NumTerm.var 14 (.var j)) NumTerm.var
      (litF (.var 14)) (litF (.var j)))
    (hcong : ∀ j : Nat, V0ExtProof [.eq (.var j) e1, litF e1] [litF (.var j)]) :
    V0ExtProof
      [ rSubSubset1 X s t e1
      , .bAll 14 (.var vF) (.imp (mem2D X (.var vF) t (.var 14)) (litF (.var 14)))
      , litF e1 ]
      [ .bAll 14 (.var vF) (.imp (mem2D X (.var vF) s (.var 14)) (litF (.var 14))) ] := by
  refine v0BAllIntro 14 (.var vF)
    (.imp (mem2D X (.var vF) s (.var 14)) (litF (.var 14)))
    (fun j => .imp (mem2D X (.var vF) s (.var j)) (litF (.var j)))
    (fun j hj => by
      have h14j : 14 < j := lt_var_in_ball_max (by
        have hle : 14 ≤ (mem2D X (.var vF) s (.var 14)).maxVar := by
          dsimp only [mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        rw [maxVar_imp]; exact le_trans hle (le_max_left _ _)) hj
      exact ⟨sameShape_mem2D_var14 X s hs14 j, hlit j h14j⟩) ?_
  intro j hj
  have h14j : 14 < j := lt_var_in_ball_max (by
    have hle : 14 ≤ (mem2D X (.var vF) s (.var 14)).maxVar := by
      dsimp only [mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    rw [maxVar_imp]; exact le_trans hle (le_max_left _ _)) hj
  have he' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var 14 (.var j)) ρ L e1 = evalSub NumTerm.var ρ L e1 :=
    fun ρ L _ => evalSub_updateEnv_unused 14 (.var j) NumTerm.var ρ L e1 he14
  have hj' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var 14 (.var j)) ρ L (.var 14) = evalSub NumTerm.var ρ L (.var j) :=
    fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
  refine v0BAllUseMem 14 (.var vF) (.var j)
    (.imp (mem2D X (.var vF) s (.var 14)) (.or (mem2D X (.var vF) t (.var 14)) (.eq (.var 14) e1)))
    (.imp (mem2D X (.var vF) s (.var j)) (.or (mem2D X (.var vF) t (.var j)) (.eq (.var j) e1)))
    (by dsimp only [rSubSubset1]; v0step8)
    (by
      refine ⟨sameShape_mem2D_var14 X s hs14 j, ⟨sameShape_mem2D_var14 X t ht14 j, ?_⟩⟩
      intro ρ L hSat
      rw [hj' ρ L hSat, he' ρ L hSat])
    (v0W (.ax (.lt (.var j) (.var vF))) (by v0r) (by v0r)) ?_
  refine v0BAllUseMem 14 (.var vF) (.var j)
    (.imp (mem2D X (.var vF) t (.var 14)) (litF (.var 14)))
    (.imp (mem2D X (.var vF) t (.var j)) (litF (.var j)))
    (by v0step8)
    (by exact ⟨sameShape_mem2D_var14 X t ht14 j, hlit j h14j⟩)
    (v0W (.ax (.lt (.var j) (.var vF))) (by v0r) (by v0r)) ?_
  refine v0ImpR (mem2D X (.var vF) s (.var j)) _ ?_
  refine v0Cut1 (.or (mem2D X (.var vF) t (.var j)) (.eq (.var j) e1))
    (v0W (buildV0ExtTT (v0EnvOf [
        mem2D X (.var vF) s (.var j),
        .or (mem2D X (.var vF) t (.var j)) (.eq (.var j) e1)]) 2
      [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
  refine .orL (mem2D X (.var vF) t (.var j)) (.eq (.var j) e1) ?_ ?_
  · exact v0W (buildV0ExtTT (v0EnvOf [mem2D X (.var vF) t (.var j), litF (.var j)]) 2
      [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)
  · exact v0W (hcong j) (by v0r) (by v0r)

/-- Pulls universal literal validity back along `rSubSubset2 X s t e1 e2` given `litF e1` and `litF e2`. -/
def v0_pkt_sub2 (X : Nat) (litF : NumTerm → SigmaB0Form) (s t e1 e2 : NumTerm)
    (hs14 : numTermHasVar 14 s = false) (ht14 : numTermHasVar 14 t = false)
    (he1 : numTermHasVar 14 e1 = false) (he2 : numTermHasVar 14 e2 = false)
    (hlit : ∀ j : Nat, 14 < j → SameArithShapeEnv [] (updateEnv NumTerm.var 14 (.var j)) NumTerm.var
      (litF (.var 14)) (litF (.var j)))
    (hcong1 : ∀ j : Nat, V0ExtProof [.eq (.var j) e1, litF e1] [litF (.var j)])
    (hcong2 : ∀ j : Nat, V0ExtProof [.eq (.var j) e2, litF e2] [litF (.var j)]) :
    V0ExtProof
      [ rSubSubset2 X s t e1 e2
      , .bAll 14 (.var vF) (.imp (mem2D X (.var vF) t (.var 14)) (litF (.var 14)))
      , litF e1, litF e2 ]
      [ .bAll 14 (.var vF) (.imp (mem2D X (.var vF) s (.var 14)) (litF (.var 14))) ] := by
  refine v0BAllIntro 14 (.var vF)
    (.imp (mem2D X (.var vF) s (.var 14)) (litF (.var 14)))
    (fun j => .imp (mem2D X (.var vF) s (.var j)) (litF (.var j)))
    (fun j hj => by
      have h14j : 14 < j := lt_var_in_ball_max (by
        have hle : 14 ≤ (mem2D X (.var vF) s (.var 14)).maxVar := by
          dsimp only [mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        rw [maxVar_imp]; exact le_trans hle (le_max_left _ _)) hj
      exact ⟨sameShape_mem2D_var14 X s hs14 j, hlit j h14j⟩) ?_
  intro j hj
  have h14j : 14 < j := lt_var_in_ball_max (by
    have hle : 14 ≤ (mem2D X (.var vF) s (.var 14)).maxVar := by
      dsimp only [mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    rw [maxVar_imp]; exact le_trans hle (le_max_left _ _)) hj
  have he1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var 14 (.var j)) ρ L e1 = evalSub NumTerm.var ρ L e1 :=
    fun ρ L _ => evalSub_updateEnv_unused 14 (.var j) NumTerm.var ρ L e1 he1
  have he2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var 14 (.var j)) ρ L e2 = evalSub NumTerm.var ρ L e2 :=
    fun ρ L _ => evalSub_updateEnv_unused 14 (.var j) NumTerm.var ρ L e2 he2
  have hj' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var 14 (.var j)) ρ L (.var 14) = evalSub NumTerm.var ρ L (.var j) :=
    fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
  refine v0BAllUseMem 14 (.var vF) (.var j)
    (.imp (mem2D X (.var vF) s (.var 14))
      (.or (mem2D X (.var vF) t (.var 14)) (.or (.eq (.var 14) e1) (.eq (.var 14) e2))))
    (.imp (mem2D X (.var vF) s (.var j))
      (.or (mem2D X (.var vF) t (.var j)) (.or (.eq (.var j) e1) (.eq (.var j) e2))))
    (by dsimp only [rSubSubset2]; v0step8)
    (by
      refine ⟨sameShape_mem2D_var14 X s hs14 j, ⟨sameShape_mem2D_var14 X t ht14 j, ⟨?_, ?_⟩⟩⟩
      · intro ρ L hSat; rw [hj' ρ L hSat, he1' ρ L hSat]
      · intro ρ L hSat; rw [hj' ρ L hSat, he2' ρ L hSat])
    (v0W (.ax (.lt (.var j) (.var vF))) (by v0r) (by v0r)) ?_
  refine v0BAllUseMem 14 (.var vF) (.var j)
    (.imp (mem2D X (.var vF) t (.var 14)) (litF (.var 14)))
    (.imp (mem2D X (.var vF) t (.var j)) (litF (.var j)))
    (by v0step8)
    (by exact ⟨sameShape_mem2D_var14 X t ht14 j, hlit j h14j⟩)
    (v0W (.ax (.lt (.var j) (.var vF))) (by v0r) (by v0r)) ?_
  refine v0ImpR (mem2D X (.var vF) s (.var j)) _ ?_
  refine v0Cut1 (.or (mem2D X (.var vF) t (.var j)) (.or (.eq (.var j) e1) (.eq (.var j) e2)))
    (v0W (buildV0ExtTT (v0EnvOf [
        mem2D X (.var vF) s (.var j),
        .or (mem2D X (.var vF) t (.var j)) (.or (.eq (.var j) e1) (.eq (.var j) e2))]) 2
      [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
  refine .orL (mem2D X (.var vF) t (.var j)) (.or (.eq (.var j) e1) (.eq (.var j) e2)) ?_ ?_
  · exact v0W (buildV0ExtTT (v0EnvOf [mem2D X (.var vF) t (.var j), litF (.var j)]) 2
      [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)
  · refine .orL (.eq (.var j) e1) (.eq (.var j) e2) ?_ ?_
    · exact v0W (hcong1 j) (by v0r) (by v0r)
    · exact v0W (hcong2 j) (by v0r) (by v0r)

private theorem hNV_seq (d : Nat) (j : Nat) (_hj : 14 < j) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 14 (.var j)) NumTerm.var
      (nodeVal (sVal d) (.var 14)) (nodeVal (sVal d) (.var j)) :=
  sameShape_nodeVal (sVal d) (fun _ _ _ => rfl)
    (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
    (by dsimp only [numTermHasVar, NumTerm.maxVar]; exact decide_eq_false (by omega))
    (by dsimp only [numTermHasVar, NumTerm.maxVar]; exact decide_eq_false (by omega))

private def v0_neg_nodeVal_eq_cong (V : Nat) (e1 : NumTerm)
    (hbe : numTermHasVar (max e1.maxVar vF + 1) e1 = false) (j : Nat) :
    V0ExtProof [.eq (.var j) e1, .neg (nodeVal V e1)] [.neg (nodeVal V (.var j))] := by
  refine .negR _ ?_
  refine v0Cut1 (.eq e1 (.var j)) (v0W (show V0ExtProof [.eq (.var j) e1] [.eq e1 (.var j)] from
    .basicArith (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | hφ
      · rfl
      · rcases List.mem_singleton.mp hφ with rfl; rfl) (fun ρ L h => by
      have h0 := h (.eq (.var j) e1) List.mem_cons_self
      dsimp only [satArithAtom] at h0
      exact ⟨_, List.mem_cons_self, by dsimp only [satArithAtom]; exact decide_eq_true (decide_eq_true_eq.mp h0).symm⟩))
    (by v0r) (by v0r)) ?_
  refine v0Cut1 (nodeVal V e1) ?_ (v0NegBot (nodeVal V e1) (by v0r) (by v0r))
  exact v0W (v0_nodeVal_eq_cong V e1 (.var j) hbe
    (by dsimp only [numTermHasVar, NumTerm.maxVar]; exact decide_eq_false (by omega))) (by v0r) (by v0r)

/-- Derives `seqFalse d s` from `seqFalse d t` when step `s ⊆ t` on both sides. -/
def v0_pkt_seq_sub00 (d : Nat) (s t : NumTerm) (hs14 : numTermHasVar 14 s = false)
    (ht14 : numTermHasVar 14 t = false) :
    V0ExtProof [rSubSubset sL s t, rSubSubset sR s t, seqFalse d t] [seqFalse d s] := by
  have hL : V0ExtProof
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14)))
      , .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
      , rSubSubset sL s t, rSubSubset sR s t ]
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) s (.var 14)) (nodeVal (sVal d) (.var 14))) ] :=
    v0W (v0_pkt_sub0 sL (nodeVal (sVal d)) s t hs14 ht14 (hNV_seq d)) (by v0r) (by v0r)
  have hR : V0ExtProof
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14)))
      , .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
      , rSubSubset sL s t, rSubSubset sR s t ]
      [ .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) s (.var 14)) (.neg (nodeVal (sVal d) (.var 14)))) ] :=
    v0W (v0_pkt_sub0 sR (fun u => .neg (nodeVal (sVal d) u)) s t hs14 ht14 (hNV_seq d)) (by v0r) (by v0r)
  dsimp only [seqFalse]
  exact v0W (v0AndL
    (.bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14))))
    (.bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14)))))
    (.andR _ _ hL hR)) (by v0r) (by v0r)

/-- Derives `seqFalse d s` when `sL(s) ⊆ sL(t) ∪ {e1}` and `sR(s) ⊆ sR(t)` under `nodeVal (sVal d) e1`. -/
def v0_pkt_seq_sub1L (d : Nat) (s t e1 : NumTerm) (hs14 : numTermHasVar 14 s = false)
    (ht14 : numTermHasVar 14 t = false) (he1 : numTermHasVar 14 e1 = false)
    (hbe : numTermHasVar (max e1.maxVar vF + 1) e1 = false) :
    V0ExtProof [rSubSubset1 sL s t e1, rSubSubset sR s t, seqFalse d t, nodeVal (sVal d) e1]
      [seqFalse d s] := by
  have hL : V0ExtProof
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14)))
      , .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
      , rSubSubset1 sL s t e1, rSubSubset sR s t, nodeVal (sVal d) e1 ]
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) s (.var 14)) (nodeVal (sVal d) (.var 14))) ] :=
    v0W (v0_pkt_sub1 sL (nodeVal (sVal d)) s t e1 hs14 ht14 he1 (hNV_seq d) (fun j =>
      v0_nodeVal_eq_cong (sVal d) (.var j) e1
        (by dsimp only [numTermHasVar, NumTerm.maxVar]; exact decide_eq_false (by omega)) hbe))
      (by v0r) (by v0r)
  have hR : V0ExtProof
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14)))
      , .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
      , rSubSubset1 sL s t e1, rSubSubset sR s t, nodeVal (sVal d) e1 ]
      [ .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) s (.var 14)) (.neg (nodeVal (sVal d) (.var 14)))) ] :=
    v0W (v0_pkt_sub0 sR (fun u => .neg (nodeVal (sVal d) u)) s t hs14 ht14 (hNV_seq d)) (by v0r) (by v0r)
  dsimp only [seqFalse]
  exact v0W (v0AndL
    (.bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14))))
    (.bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14)))))
    (.andR _ _ hL hR)) (by v0r) (by v0r)

/-- Derives `seqFalse d s` when `sL(s) ⊆ sL(t)` and `sR(s) ⊆ sR(t) ∪ {e1}` under `¬nodeVal (sVal d) e1`. -/
def v0_pkt_seq_sub1R (d : Nat) (s t e1 : NumTerm) (hs14 : numTermHasVar 14 s = false)
    (ht14 : numTermHasVar 14 t = false) (he1 : numTermHasVar 14 e1 = false)
    (hbe : numTermHasVar (max e1.maxVar vF + 1) e1 = false) :
    V0ExtProof [rSubSubset sL s t, rSubSubset1 sR s t e1, seqFalse d t, .neg (nodeVal (sVal d) e1)]
      [seqFalse d s] := by
  have hL : V0ExtProof
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14)))
      , .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
      , rSubSubset sL s t, rSubSubset1 sR s t e1, .neg (nodeVal (sVal d) e1) ]
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) s (.var 14)) (nodeVal (sVal d) (.var 14))) ] :=
    v0W (v0_pkt_sub0 sL (nodeVal (sVal d)) s t hs14 ht14 (hNV_seq d)) (by v0r) (by v0r)
  have hR : V0ExtProof
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14)))
      , .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
      , rSubSubset sL s t, rSubSubset1 sR s t e1, .neg (nodeVal (sVal d) e1) ]
      [ .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) s (.var 14)) (.neg (nodeVal (sVal d) (.var 14)))) ] :=
    v0W (v0_pkt_sub1 sR (fun u => .neg (nodeVal (sVal d) u)) s t e1 hs14 ht14 he1 (hNV_seq d)
      (v0_neg_nodeVal_eq_cong (sVal d) e1 hbe)) (by v0r) (by v0r)
  dsimp only [seqFalse]
  exact v0W (v0AndL
    (.bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14))))
    (.bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14)))))
    (.andR _ _ hL hR)) (by v0r) (by v0r)

/-- Derives `seqFalse d s` when `sL(s) ⊆ sL(t) ∪ {e1, e2}` and `sR(s) ⊆ sR(t)`. -/
def v0_pkt_seq_sub2L (d : Nat) (s t e1 e2 : NumTerm) (hs14 : numTermHasVar 14 s = false)
    (ht14 : numTermHasVar 14 t = false) (he1 : numTermHasVar 14 e1 = false)
    (he2 : numTermHasVar 14 e2 = false)
    (hbe1 : numTermHasVar (max e1.maxVar vF + 1) e1 = false)
    (hbe2 : numTermHasVar (max e2.maxVar vF + 1) e2 = false) :
    V0ExtProof [rSubSubset2 sL s t e1 e2, rSubSubset sR s t, seqFalse d t,
        nodeVal (sVal d) e1, nodeVal (sVal d) e2]
      [seqFalse d s] := by
  have hL : V0ExtProof
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14)))
      , .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
      , rSubSubset2 sL s t e1 e2, rSubSubset sR s t, nodeVal (sVal d) e1, nodeVal (sVal d) e2 ]
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) s (.var 14)) (nodeVal (sVal d) (.var 14))) ] :=
    v0W (v0_pkt_sub2 sL (nodeVal (sVal d)) s t e1 e2 hs14 ht14 he1 he2 (hNV_seq d)
      (fun j => v0_nodeVal_eq_cong (sVal d) (.var j) e1
        (by dsimp only [numTermHasVar, NumTerm.maxVar]; exact decide_eq_false (by omega)) hbe1)
      (fun j => v0_nodeVal_eq_cong (sVal d) (.var j) e2
        (by dsimp only [numTermHasVar, NumTerm.maxVar]; exact decide_eq_false (by omega)) hbe2))
      (by v0r) (by v0r)
  have hR : V0ExtProof
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14)))
      , .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
      , rSubSubset2 sL s t e1 e2, rSubSubset sR s t, nodeVal (sVal d) e1, nodeVal (sVal d) e2 ]
      [ .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) s (.var 14)) (.neg (nodeVal (sVal d) (.var 14)))) ] :=
    v0W (v0_pkt_sub0 sR (fun u => .neg (nodeVal (sVal d) u)) s t hs14 ht14 (hNV_seq d)) (by v0r) (by v0r)
  dsimp only [seqFalse]
  exact v0W (v0AndL
    (.bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14))))
    (.bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14)))))
    (.andR _ _ hL hR)) (by v0r) (by v0r)

/-- Derives `seqFalse d s` when `sL(s) ⊆ sL(t)` and `sR(s) ⊆ sR(t) ∪ {e1, e2}`. -/
def v0_pkt_seq_sub2R (d : Nat) (s t e1 e2 : NumTerm) (hs14 : numTermHasVar 14 s = false)
    (ht14 : numTermHasVar 14 t = false) (he1 : numTermHasVar 14 e1 = false)
    (he2 : numTermHasVar 14 e2 = false)
    (hbe1 : numTermHasVar (max e1.maxVar vF + 1) e1 = false)
    (hbe2 : numTermHasVar (max e2.maxVar vF + 1) e2 = false) :
    V0ExtProof [rSubSubset sL s t, rSubSubset2 sR s t e1 e2, seqFalse d t,
        .neg (nodeVal (sVal d) e1), .neg (nodeVal (sVal d) e2)]
      [seqFalse d s] := by
  have hL : V0ExtProof
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14)))
      , .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
      , rSubSubset sL s t, rSubSubset2 sR s t e1 e2, .neg (nodeVal (sVal d) e1), .neg (nodeVal (sVal d) e2) ]
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) s (.var 14)) (nodeVal (sVal d) (.var 14))) ] :=
    v0W (v0_pkt_sub0 sL (nodeVal (sVal d)) s t hs14 ht14 (hNV_seq d)) (by v0r) (by v0r)
  have hR : V0ExtProof
      [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14)))
      , .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
      , rSubSubset sL s t, rSubSubset2 sR s t e1 e2, .neg (nodeVal (sVal d) e1), .neg (nodeVal (sVal d) e2) ]
      [ .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) s (.var 14)) (.neg (nodeVal (sVal d) (.var 14)))) ] :=
    v0W (v0_pkt_sub2 sR (fun u => .neg (nodeVal (sVal d) u)) s t e1 e2 hs14 ht14 he1 he2 (hNV_seq d)
      (v0_neg_nodeVal_eq_cong (sVal d) e1 hbe1) (v0_neg_nodeVal_eq_cong (sVal d) e2 hbe2)) (by v0r) (by v0r)
  dsimp only [seqFalse]
  exact v0W (v0AndL
    (.bAll 14 (.var vF) (.imp (mem2D sL (.var vF) t (.var 14)) (nodeVal (sVal d) (.var 14))))
    (.bAll 14 (.var vF) (.imp (mem2D sR (.var vF) t (.var 14)) (.neg (nodeVal (sVal d) (.var 14)))))
    (.andR _ _ hL hR)) (by v0r) (by v0r)

private theorem sameShape_predBody (t : NumTerm) (ht10 : numTermHasVar 10 t = false) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 20 t) NumTerm.var
      (.imp (.lt .zero (.var 20)) (.bEx 10 (.var 20) (.eq ((NumTerm.var 10).add .one) (.var 20))))
      (.imp (.lt .zero t) (.bEx 10 t (.eq ((NumTerm.var 10).add .one) t))) := by
  have ht' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
      evalSub (updateEnv NumTerm.var 20 t) ρ L (.var 20) = evalSub NumTerm.var ρ L t :=
    fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]
  refine ⟨fun ρ L h => by
      change (0 < evalSub (updateEnv NumTerm.var 20 t) ρ L (.var 20) ↔ 0 < evalSub NumTerm.var ρ L t)
      rw [ht' ρ L h],
    ⟨ht', fun s => ?_⟩⟩
  intro ρ L _
  change (evalSub (updateEnv (updateEnv NumTerm.var 20 t) 10 s) ρ L (NumTerm.var 10) + 1 =
      evalSub (updateEnv (updateEnv NumTerm.var 20 t) 10 s) ρ L (NumTerm.var 20) ↔
    evalSub (updateEnv NumTerm.var 10 s) ρ L (NumTerm.var 10) + 1 =
      evalSub (updateEnv NumTerm.var 10 s) ρ L t)
  rw [evalSub_updateEnv_unused 10 s _ ρ L (.var 20) (by decide)]
  rw [evalSub_updateEnv_unused 10 s _ ρ L t ht10]
  dsimp only [evalSub, NumTerm.evalLen]
  rw [updateEnv_same, updateEnv_same, updateEnv_same]

/-- Every positive integer `m > 0` has an immediate predecessor `t < m` (`t + 1 = m`) in `V0ExtProof`. -/
def v0_pkt_pred_exists :
    V0ExtProof [.lt .zero (.var vM)] [.bEx 10 (.var vM) (.eq ((NumTerm.var 10).add .one) (.var vM))] := by
  let ψ : SigmaB0Form :=
    .imp (.lt .zero (.var 20)) (.bEx 10 (.var 20) (.eq ((NumTerm.var 10).add .one) (.var 20)))
  have hBaseClean : V0ExtProof []
      [.imp (.lt .zero .zero) (.bEx 10 .zero (.eq ((NumTerm.var 10).add .one) .zero))] := by
    refine v0ImpR (.lt .zero .zero) _ ?_
    exact v0W (show V0ExtProof [.lt .zero .zero] [] from
      .basicArith (by decide) (fun ρ L hh => by
        have h0 := hh (.lt .zero .zero) List.mem_cons_self
        dsimp only [satArithAtom, NumTerm.evalLen] at h0; simp at h0))
      (by v0r) (fun _ h => nomatch h)
  have hBase : V0ExtProof [] [ψ.substNum 20 .zero] :=
    v0Cut1 (.imp (.lt .zero .zero) (.bEx 10 .zero (.eq ((NumTerm.var 10).add .one) .zero))) hBaseClean
      (v0W (v0SubstShape 20 .zero ψ _ (sameShape_predBody .zero (by decide))).2 (by v0r) (by v0r))
  have hStepClean :
      V0ExtProof
        [.imp (.lt .zero (.var 21)) (.bEx 10 (.var 21) (.eq ((NumTerm.var 10).add .one) (.var 21)))]
        [.imp (.lt .zero ((NumTerm.var 21).add .one))
          (.bEx 10 ((NumTerm.var 21).add .one)
            (.eq ((NumTerm.var 10).add .one) ((NumTerm.var 21).add .one)))] := by
    refine v0ImpR (.lt .zero ((NumTerm.var 21).add .one)) _ ?_
    refine v0BExWit 10 ((NumTerm.var 21).add .one) (.var 21)
      (.eq ((NumTerm.var 10).add .one) ((NumTerm.var 21).add .one))
      (.eq ((NumTerm.var 21).add .one) ((NumTerm.var 21).add .one))
      (fun ρ L _ => by
        change ((updateEnv NumTerm.var 10 (NumTerm.var 21) 10).evalLen ρ L + 1 =
            (updateEnv NumTerm.var 10 (NumTerm.var 21) 21).evalLen ρ L + 1 ↔
          (NumTerm.var 21).evalLen ρ L + 1 = (NumTerm.var 21).evalLen ρ L + 1)
        rw [updateEnv_same, updateEnv_ne _ _ (by omega)])
      (v0W (show V0ExtProof [] [.lt (.var 21) ((NumTerm.var 21).add .one)] from
        .basicArith (by decide) (fun _ _ _ => ⟨_, List.mem_cons_self, by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)) (by v0r) (by v0r))
      (v0W (show V0ExtProof [] [.eq ((NumTerm.var 21).add .one) ((NumTerm.var 21).add .one)] from
        .basicArith (by decide) (fun _ _ _ => ⟨_, List.mem_cons_self, by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true rfl⟩)) (by v0r) (by v0r))
  have hStep : V0ExtProof [ψ.substNum 20 (.var 21)] [ψ.substNum 20 ((NumTerm.var 21).add .one)] := by
    refine v0Cut1 (.imp (.lt .zero (.var 21)) (.bEx 10 (.var 21) (.eq ((NumTerm.var 10).add .one) (.var 21))))
      (v0W (v0SubstShape 20 (.var 21) ψ _ (sameShape_predBody (.var 21) (by decide))).1 (by v0r) (by v0r)) ?_
    refine v0Cut1 (.imp (.lt .zero ((NumTerm.var 21).add .one))
        (.bEx 10 ((NumTerm.var 21).add .one) (.eq ((NumTerm.var 10).add .one) ((NumTerm.var 21).add .one))))
      (v0W hStepClean (by v0r) (by v0r)) ?_
    exact v0W (v0SubstShape 20 ((NumTerm.var 21).add .one) ψ _
      (sameShape_predBody ((NumTerm.var 21).add .one) (by decide))).2 (by v0r) (by v0r)
  have hInd := V0ExtProof.ind 20 21 (.var vM) ψ (by
    have hv0 : ψ.maxVar < 21 := by
      dsimp only [ψ, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    exact ⟨hv0, by simp, by simp⟩) hBase hStep
  refine v0Cut1 (ψ.substNum 20 (.var vM)) (v0W hInd (by v0r) (by v0r)) ?_
  refine v0Cut1 (.imp (.lt .zero (.var vM)) (.bEx 10 (.var vM) (.eq ((NumTerm.var 10).add .one) (.var vM))))
    (v0W (v0SubstShape 20 (.var vM) ψ _ (sameShape_predBody (.var vM) (by dsimp only [vM]; decide))).1
      (by v0r) (by v0r)) ?_
  exact v0W (v0ImpElim
      (Γ := [.imp (.lt .zero (.var vM)) (.bEx 10 (.var vM) (.eq ((NumTerm.var 10).add .one) (.var vM))),
             .lt .zero (.var vM)])
      (Δ := [])
      (.lt .zero (.var vM))
      (.bEx 10 (.var vM) (.eq ((NumTerm.var 10).add .one) (.var vM)))
      (v0W (.ax (.imp (.lt .zero (.var vM))
        (.bEx 10 (.var vM) (.eq ((NumTerm.var 10).add .one) (.var vM))))) (by v0r) (by v0r))
      (v0W (.ax (.lt .zero (.var vM))) (by v0r) (by v0r)))
    (by v0r) (by v0r)

private theorem evalSub_upd_var_self (s : Nat → NumTerm) (x : Nat) (t : NumTerm) (ρ L : Nat → Nat) :
    evalSub (updateEnv s x t) ρ L (.var x) = NumTerm.evalLen ρ L t := by
  dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]

/-- For any non-negated gate `u < vF` (`¬(u ∈ sKindNeg)`), `pktValidCode d` implies `sBase u u`. -/
def v0_pkt_nonNeg_sBase_self (d : Nat) (u : NumTerm) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .neg (.mem u sKindNeg)]
      [mem2D sBase (.var vF) u u] := by
  have hConj : V0ExtProof [pktValidCode d]
      [.bAll 14 (.var vF) (.imp (.neg (.mem (.var 14) sKindNeg))
        (.and (mem2D sBase (.var vF) (.var 14) (.var 14)) (.neg (.mem (.var 14) sPar))))] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 9
  refine v0Cut1 (.bAll 14 (.var vF) (.imp (.neg (.mem (.var 14) sKindNeg))
      (.and (mem2D sBase (.var vF) (.var 14) (.var 14)) (.neg (.mem (.var 14) sPar)))))
    (v0W hConj (by v0r) (by v0r)) ?_
  refine v0BAllUseMem 14 (.var vF) u
    (.imp (.neg (.mem (.var 14) sKindNeg))
      (.and (mem2D sBase (.var vF) (.var 14) (.var 14)) (.neg (.mem (.var 14) sPar))))
    (.imp (.neg (.mem u sKindNeg))
      (.and (mem2D sBase (.var vF) u u) (.neg (.mem u sPar))))
    (by v0step8) ?_ (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  · have hf : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv NumTerm.var 14 u) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
      fun ρ L _ => evalSub_updateEnv_unused 14 u NumTerm.var ρ L (.var vF) (by decide)
    have hu' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv NumTerm.var 14 u) ρ L (.var 14) = evalSub NumTerm.var ρ L u :=
      fun ρ L _ => evalSub_upd_var_self NumTerm.var 14 u ρ L
    exact ⟨⟨rfl, hu'⟩, ⟨mem2D_shape sBase hf hu' hu', ⟨rfl, hu'⟩⟩⟩
  · exact v0W (buildV0ExtTT (v0EnvOf [
        .mem u sKindNeg, mem2D sBase (.var vF) u u, .mem u sPar]) 3
      [.neg (.atom 0), .imp (.neg (.atom 0)) (.and (.atom 1) (.neg (.atom 2)))] [.atom 1] rfl)
      (by v0r) (by v0r)

/-- From `pktValidCode d`, `sBase u b1` and `sBase u b2` imply `b1 = b2`. -/
def v0_pkt_sBase_uniq (d : Nat) (u b1 b2 : NumTerm)
    (hu24 : numTermHasVar 24 u = false) (hu25 : numTermHasVar 25 u = false)
    (hb1_25 : numTermHasVar 25 b1 = false) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .lt b1 (.var vF), .lt b2 (.var vF),
        mem2D sBase (.var vF) u b1, mem2D sBase (.var vF) u b2]
      [.eq b1 b2] := by
  have hConj : V0ExtProof [pktValidCode d]
      [.bAll 14 (.var vF) (.bAll 24 (.var vF) (.bAll 25 (.var vF)
        (.imp (.and (mem2D sBase (.var vF) (.var 14) (.var 24)) (mem2D sBase (.var vF) (.var 14) (.var 25)))
          (.eq (.var 24) (.var 25)))))] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 7
  refine v0Cut1 (.bAll 14 (.var vF) (.bAll 24 (.var vF) (.bAll 25 (.var vF)
      (.imp (.and (mem2D sBase (.var vF) (.var 14) (.var 24)) (mem2D sBase (.var vF) (.var 14) (.var 25)))
        (.eq (.var 24) (.var 25)))))) (v0W hConj (by v0r) (by v0r)) ?_
  refine v0BAllUseMem 14 (.var vF) u _
    (.bAll 24 (.var vF) (.bAll 25 (.var vF)
      (.imp (.and (mem2D sBase (.var vF) u (.var 24)) (mem2D sBase (.var vF) u (.var 25)))
        (.eq (.var 24) (.var 25)))))
    (by v0step8) ?_ (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  · refine ⟨fun ρ L _ => evalSub_updateEnv_unused 14 u NumTerm.var ρ L (.var vF) (by decide),
      fun s => ⟨fun ρ L _ => by
        simp only [evalSub_updateEnv_unused 24 s _ ρ L (.var vF) (by decide),
          evalSub_updateEnv_unused 14 u _ ρ L (.var vF) (by decide)],
      fun t => ?_⟩⟩
    have hf' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv (updateEnv (updateEnv NumTerm.var 14 u) 24 s) 25 t) ρ L (.var vF) =
          evalSub (updateEnv (updateEnv NumTerm.var 24 s) 25 t) ρ L (.var vF) := fun ρ L _ => by
      simp only [evalSub_updateEnv_unused 25 t _ ρ L (.var vF) (by decide),
        evalSub_updateEnv_unused 24 s _ ρ L (.var vF) (by decide),
        evalSub_updateEnv_unused 14 u _ ρ L (.var vF) (by decide)]
    have hu'' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv (updateEnv (updateEnv NumTerm.var 14 u) 24 s) 25 t) ρ L (.var 14) =
          evalSub (updateEnv (updateEnv NumTerm.var 24 s) 25 t) ρ L u := fun ρ L _ => by
      rw [evalSub_updateEnv_unused 25 t _ ρ L (.var 14) (by decide),
        evalSub_updateEnv_unused 24 s _ ρ L (.var 14) (by decide),
        evalSub_updateEnv_unused 25 t _ ρ L u hu25, evalSub_updateEnv_unused 24 s _ ρ L u hu24,
        evalSub_upd_var_self NumTerm.var 14 u ρ L, evalSub_id]
    have h24' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv (updateEnv (updateEnv NumTerm.var 14 u) 24 s) 25 t) ρ L (.var 24) =
          evalSub (updateEnv (updateEnv NumTerm.var 24 s) 25 t) ρ L (.var 24) := fun ρ L _ => by
      rw [evalSub_updateEnv_unused 25 t _ ρ L (.var 24) (by decide),
        evalSub_updateEnv_unused 25 t _ ρ L (.var 24) (by decide),
        evalSub_upd_var_self _ 24 s ρ L, evalSub_upd_var_self _ 24 s ρ L]
    have h25' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
        evalSub (updateEnv (updateEnv (updateEnv NumTerm.var 14 u) 24 s) 25 t) ρ L (.var 25) =
          evalSub (updateEnv (updateEnv NumTerm.var 24 s) 25 t) ρ L (.var 25) := fun ρ L _ => by
      rw [evalSub_upd_var_self _ 25 t ρ L, evalSub_upd_var_self _ 25 t ρ L]
    exact ⟨⟨mem2D_shape sBase hf' hu'' h24', mem2D_shape sBase hf' hu'' h25'⟩, fun ρ L h => by
      rw [h24' ρ L h, h25' ρ L h]⟩
  · refine v0BAllUseMem 24 (.var vF) b1 _
      (.bAll 25 (.var vF)
        (.imp (.and (mem2D sBase (.var vF) u b1) (mem2D sBase (.var vF) u (.var 25)))
          (.eq b1 (.var 25))))
      (by v0step8) ?_ (v0W (.ax (.lt b1 (.var vF))) (by v0r) (by v0r)) ?_
    · refine ⟨fun ρ L _ => evalSub_updateEnv_unused 24 b1 NumTerm.var ρ L (.var vF) (by decide), fun t => ?_⟩
      have hf' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv (updateEnv NumTerm.var 24 b1) 25 t) ρ L (.var vF) =
            evalSub (updateEnv NumTerm.var 25 t) ρ L (.var vF) := fun ρ L _ => by
        simp only [evalSub_updateEnv_unused 25 t _ ρ L (.var vF) (by decide),
          evalSub_updateEnv_unused 24 b1 _ ρ L (.var vF) (by decide)]
      have hu'' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv (updateEnv NumTerm.var 24 b1) 25 t) ρ L u =
            evalSub (updateEnv NumTerm.var 25 t) ρ L u := fun ρ L _ => by
        simp only [evalSub_updateEnv_unused 25 t _ ρ L u hu25,
          evalSub_updateEnv_unused 24 b1 _ ρ L u hu24]
      have h24' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv (updateEnv NumTerm.var 24 b1) 25 t) ρ L (.var 24) =
            evalSub (updateEnv NumTerm.var 25 t) ρ L b1 := fun ρ L _ => by
        rw [evalSub_updateEnv_unused 25 t _ ρ L (.var 24) (by decide),
          evalSub_updateEnv_unused 25 t _ ρ L b1 hb1_25, evalSub_upd_var_self NumTerm.var 24 b1 ρ L, evalSub_id]
      have h25' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv (updateEnv NumTerm.var 24 b1) 25 t) ρ L (.var 25) =
            evalSub (updateEnv NumTerm.var 25 t) ρ L (.var 25) := fun ρ L _ => by
        rw [evalSub_upd_var_self _ 25 t ρ L, evalSub_upd_var_self _ 25 t ρ L]
      exact ⟨⟨mem2D_shape sBase hf' hu'' h24', mem2D_shape sBase hf' hu'' h25'⟩, fun ρ L h => by
        rw [h24' ρ L h, h25' ρ L h]⟩
    · refine v0BAllUseMem 25 (.var vF) b2 _
        (.imp (.and (mem2D sBase (.var vF) u b1) (mem2D sBase (.var vF) u b2)) (.eq b1 b2))
        (by v0step8) ?_ (v0W (.ax (.lt b2 (.var vF))) (by v0r) (by v0r)) ?_
      · have hf' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 25 b2) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
          fun ρ L _ => evalSub_updateEnv_unused 25 b2 NumTerm.var ρ L (.var vF) (by decide)
        have hu'' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 25 b2) ρ L u = evalSub NumTerm.var ρ L u :=
          fun ρ L _ => evalSub_updateEnv_unused 25 b2 NumTerm.var ρ L u hu25
        have hb1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 25 b2) ρ L b1 = evalSub NumTerm.var ρ L b1 :=
          fun ρ L _ => evalSub_updateEnv_unused 25 b2 NumTerm.var ρ L b1 hb1_25
        have hb2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 25 b2) ρ L (.var 25) = evalSub NumTerm.var ρ L b2 :=
          fun ρ L _ => evalSub_upd_var_self NumTerm.var 25 b2 ρ L
        exact ⟨⟨mem2D_shape sBase hf' hu'' hb1', mem2D_shape sBase hf' hu'' hb2'⟩, fun ρ L h => by
          rw [hb1' ρ L h, hb2' ρ L h]⟩
      · exact v0W (buildV0ExtTT (v0EnvOf [
            mem2D sBase (.var vF) u b1, mem2D sBase (.var vF) u b2, .eq b1 b2]) 3
          [.atom 0, .atom 1, .imp (.and (.atom 0) (.atom 1)) (.atom 2)] [.atom 2] rfl) (by v0r) (by v0r)

/-- For any non-negated gate `u < vF` (`¬(u ∈ sKindNeg)`), extracts `semNodeBody` from `semAtLevel d d`. -/
def v0_pkt_nonNeg_semNode (d : Nat) (u : NumTerm) (hu : cleanTerm u)
    (hu15 : numTermHasVar 15 u = false)
    (hu24 : numTermHasVar 24 u = false) (hu25 : numTermHasVar 25 u = false) :
    V0ExtProof
      [ pktValidCode d, semAtLevel d d (sVal d) (sCE d) (sCnt d)
      , .lt u (.var vF), .neg (.mem u sKindNeg) ]
      [ semNodeBody (sVal d) (sCE d) (sCnt d) u ] := by
  refine v0Cut1 (mem2D sBase (.var vF) u u) (v0W (v0_pkt_nonNeg_sBase_self d u) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.bEx 15 (.var vF) (.and (mem2D sBase (.var vF) u (.var 15))
      (mem2D sDepthLe (numConst (d + 1)) (.var 15) (numConst d))))
    (v0W (v0_pkt_node_base_depth_d d u hu) (by v0r) (by v0r)) ?_
  refine v0BExElimMem 15 (.var vF) (.and (mem2D sBase (.var vF) u (.var 15))
      (mem2D sDepthLe (numConst (d + 1)) (.var 15) (numConst d)))
    (by v0step8) (fun b => .and (mem2D sBase (.var vF) u (.var b))
      (mem2D sDepthLe (numConst (d + 1)) (.var b) (numConst d)))
    (fun b _ => by
      have hf : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 15 (.var b)) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
        fun ρ L _ => evalSub_updateEnv_unused 15 (.var b) NumTerm.var ρ L (.var vF) (by decide)
      have h15 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 15 (.var b)) ρ L (.var 15) = evalSub NumTerm.var ρ L (.var b) :=
        fun ρ L _ => evalSub_upd_var_self NumTerm.var 15 (.var b) ρ L
      have hu' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 15 (.var b)) ρ L u = evalSub NumTerm.var ρ L u :=
        fun ρ L _ => evalSub_updateEnv_unused 15 (.var b) NumTerm.var ρ L u hu15
      have hd1 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 15 (.var b)) ρ L (numConst (d + 1)) =
            evalSub NumTerm.var ρ L (numConst (d + 1)) :=
        fun ρ L _ =>
          evalSub_updateEnv_unused 15 (.var b) NumTerm.var ρ L (numConst (d + 1)) (numConst_hasVar 15 (d + 1))
      have hd0 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 15 (.var b)) ρ L (numConst d) = evalSub NumTerm.var ρ L (numConst d) :=
        fun ρ L _ => evalSub_updateEnv_unused 15 (.var b) NumTerm.var ρ L (numConst d) (numConst_hasVar 15 d)
      exact ⟨mem2D_shape sBase hf hu' h15, mem2D_shape sDepthLe hd1 h15 hd0⟩)
    (fun z hz => by
      have h29 : 29 < z := by
        have hlt := (Nat.max_lt.mp (Nat.max_lt.mp (Nat.max_lt.mp hz).2).2).1
        exact Nat.lt_of_le_of_lt (pktValidCode_maxVar_ge_29 d)
          (Nat.lt_of_le_of_lt (listMaxVar_mem _ (pktValidCode d) (by simp)) hlt)
      refine v0AndLMem (mem2D sBase (.var vF) u (.var z))
        (mem2D sDepthLe (numConst (d + 1)) (.var z) (numConst d))
        (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      refine v0Cut1 (.eq (.var z) u)
        (v0W (v0_pkt_sBase_uniq d u (.var z) u hu24 hu25
          (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega)))
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (.eq (((NumTerm.var z).mul (numConst (d + 1))).add (numConst d))
          ((u.mul (numConst (d + 1))).add (numConst d)))
        (v0W (.basicArith
            (Γ := [.eq (.var z) u])
            (Δ := [.eq (((NumTerm.var z).mul (numConst (d + 1))).add (numConst d))
              ((u.mul (numConst (d + 1))).add (numConst d))])
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · rfl
              · rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L hh => by
              refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
              have hzu := hh _ List.mem_cons_self
              dsimp only [satArithAtom, NumTerm.evalLen] at hzu ⊢
              exact decide_eq_true (by have h := of_decide_eq_true hzu; rw [h]))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (mem2D sDepthLe (numConst (d + 1)) u (numConst d))
        (v0W (V0ExtProof.basicMemCong (((NumTerm.var z).mul (numConst (d + 1))).add (numConst d))
          ((u.mul (numConst (d + 1))).add (numConst d)) sDepthLe) (by v0r) (by v0r)) ?_
      refine v0BAllUseMem 40 (.var vF) u
        (.imp (mem2D sDepthLe (numConst (d + 1)) (.var 40) (numConst d))
          (semNodeBody (sVal d) (sCE d) (sCnt d) (.var 40)))
        (.imp (mem2D sDepthLe (numConst (d + 1)) u (numConst d))
          (semNodeBody (sVal d) (sCE d) (sCnt d) u))
        (by dsimp only [semAtLevel]; simp only [List.mem_cons, true_or, or_true])
        (sameShape_semAtLevel_var d d (sVal d) (sCE d) (sCnt d) 40 u
          (by dsimp only [vN]; omega) (by dsimp only [vF]; omega) (by dsimp only [vSm1]; omega))
        (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
      exact v0ImpElim (mem2D sDepthLe (numConst (d + 1)) u (numConst d))
        (semNodeBody (sVal d) (sCE d) (sCnt d) u)
        (v0W (.ax (.imp (mem2D sDepthLe (numConst (d + 1)) u (numConst d))
          (semNodeBody (sVal d) (sCE d) (sCnt d) u))) (by v0r) (by v0r))
        (v0W (.ax (mem2D sDepthLe (numConst (d + 1)) u (numConst d))) (by v0r) (by v0r)))

end PNP.VTC0PKTReflection
