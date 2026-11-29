import PNP.ExtendedAndSubstitutionFregeBasis

/-!
# Dowd (1985) / Krajíček–Pudlák (1989) `SF ≤_p EF` Backwards-MUX Simulation

Constructive, choice-free (`[propext, Quot.sound]`) mechanization of **Dowd (1985) /
Krajíček–Pudlák (1989)**: Extended Frege (`EF`) `p`-simulates Substitution Frege (`SF`) with
explicit polynomial formula-size bounds (`≤ sfToEFConst * (π.proofSize + 1) ^ 4`), combining with
Cook–Reckhow Theorem 4.10 (`PNP.ExtendedAndSubstitutionFregeBasis`) to establish
**`EF ≡_p SF ≡_p SF₀₁`**:

1. **Compact Wire Hilbert Schemas & Acyclic Extension Wire Trees (`ExtAlloc`, `WireTree`):**
   `O(1)`-size extension definitions per formula node, guarded wire biconditional congruence
   (`proveGuardedWireCongr`), structural wire equality (`proveWireEq`), substitution equivalence
   (`proveSubstWireEquiv`), and goal unrolling (`unrollWireToFormula`).
2. **Backwards-MUX Extension Table & Forward `EF` Simulation (`sfToEF`):**
   allocates backwards MUX extension wires `a^{(k)}_v` with constant-size (`≤ 17`) definitions per
   wire and replays every `SF` axiom, Modus Ponens, and simultaneous substitution line in `EF`.
3. **Headline Theorems:** `sfToEF`, `ef_p_simulates_sf`, `ef_p_equiv_sf`, and `ef_p_equiv_sf01`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ExtendedAndSubstitutionFrege

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing

/-! ## Section 3: Dowd (1985) / Krajíček–Pudlák (1989) Backwards-MUX Simulation (`SF ≤_p EF`) -/

/-! ### Compact Direct Wire Hilbert Schemas (Zero `fDeriv_deduction_cons` / Zero `fDeriv_complete`) -/

private def eqCompSchema (Γ : List PForm) (A B C : PForm) :
    FDeriv Γ ((B.imp C).imp ((A.imp B).imp (A.imp C))) :=
  fDeriv_comp (.axS Γ A B C) (.axK Γ (B.imp C) A)

private def eqFlip {Γ : List PForm} {P Q R : PForm} (d : FDeriv Γ (P.imp (Q.imp R))) :
    FDeriv Γ (Q.imp (P.imp R)) :=
  fDeriv_comp (.mp (.axS Γ P Q R) d) (.axK Γ Q P)

private def eqSwapApp (Γ : List PForm) (A B : PForm) :
    FDeriv Γ (A.imp ((A.imp B).imp B)) :=
  eqFlip (fDeriv_id Γ (A.imp B))

private def eqLiftUn (G : PForm) {P Q : PForm} (d : FDeriv [] (P.imp Q)) :
    FDeriv [] ((G.imp P).imp (G.imp Q)) :=
  .mp (.axS [] G P Q) (fDeriv_liftImp G d)

private def eqLiftBin (G : PForm) {P Q R : PForm} (d : FDeriv [] (P.imp (Q.imp R))) :
    FDeriv [] ((G.imp P).imp ((G.imp Q).imp (G.imp R))) :=
  fDeriv_comp (.axS [] G Q R) (.mp (.axS [] G P (Q.imp R)) (fDeriv_liftImp G d))

private def eqAndIntroSchema (Γ : List PForm) (A B : PForm) :
    FDeriv Γ (A.imp (B.imp (A.and B))) :=
  let H := A.imp (B.imp PForm.bot)
  let d2 := fDeriv_comp (eqCompSchema Γ H (B.imp PForm.bot) PForm.bot) (eqSwapApp Γ B PForm.bot)
  fDeriv_comp (eqFlip d2) (eqSwapApp Γ A (B.imp PForm.bot))

private def eqTinyAndIntro {Γ : List PForm} {A B : PForm}
    (dA : FDeriv Γ A) (dB : FDeriv Γ B) : FDeriv Γ (A.and B) :=
  .mp (.mp (eqAndIntroSchema Γ A B) dA) dB

private def eqTinyAndElimL : FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 0)) :=
  let A := PForm.var 0; let B := PForm.var 1
  let d1 := FDeriv.mp (eqCompSchema [] A PForm.bot (B.imp PForm.bot)) (fDeriv_efq [] (B.imp PForm.bot))
  fDeriv_comp (.axDN [] A) (.mp (eqFlip (eqCompSchema [] A.neg (A.imp (B.imp PForm.bot)) PForm.bot)) d1)

private def eqTinyAndElimR : FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 1)) :=
  let A := PForm.var 0; let B := PForm.var 1
  fDeriv_comp (.axDN [] B) (.mp (eqFlip (eqCompSchema [] B.neg (A.imp (B.imp PForm.bot)) PForm.bot)) (.axK [] B.neg A))

private def wireIffMP :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 0).imp (PForm.var 1))) :=
  eqTinyAndElimL.subst (fun v =>
    if v = 0 then (PForm.var 0).imp (PForm.var 1) else (PForm.var 1).imp (PForm.var 0))

private def wireIffMPR :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 1).imp (PForm.var 0))) :=
  eqTinyAndElimR.subst (fun v =>
    if v = 0 then (PForm.var 0).imp (PForm.var 1) else (PForm.var 1).imp (PForm.var 0))

private def wireIffRefl : FDeriv [] ((PForm.var 0).iff (PForm.var 0)) :=
  eqTinyAndIntro (fDeriv_id [] (PForm.var 0)) (fDeriv_id [] (PForm.var 0))

private def wireIffSymm :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 1).iff (PForm.var 0))) :=
  let H := (PForm.var 0).iff (PForm.var 1)
  .mp (.mp (.axS [] H ((PForm.var 0).imp (PForm.var 1)) ((PForm.var 1).iff (PForm.var 0)))
    (fDeriv_comp (eqAndIntroSchema [] ((PForm.var 1).imp (PForm.var 0)) ((PForm.var 0).imp (PForm.var 1)))
      wireIffMPR)) wireIffMP

private def eqCombine2 {P Q A B C : PForm}
    (dA : FDeriv [] (P.imp (Q.imp A))) (dB : FDeriv [] (P.imp (Q.imp B)))
    (dC : FDeriv [] (A.imp (B.imp C))) : FDeriv [] (P.imp (Q.imp C)) :=
  let d2 := FDeriv.mp (.mp (.axS [] P (Q.imp A) _) (fDeriv_liftImp P (eqLiftBin Q dC))) dA
  .mp (.mp (.axS [] P (Q.imp B) (Q.imp C)) d2) dB

private def wireIffTrans :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp
      (((PForm.var 1).iff (PForm.var 2)).imp ((PForm.var 0).iff (PForm.var 2)))) :=
  let v0 := PForm.var 0; let v1 := PForm.var 1; let v2 := PForm.var 2
  let mp01 := wireIffMP; let mpr01 := wireIffMPR
  let mp12 := wireIffMP.subst (fun v => if v = 0 then v1 else v2)
  let mpr12 := wireIffMPR.subst (fun v => if v = 0 then v1 else v2)
  let d02 := eqFlip (fDeriv_comp (.mp (eqFlip (eqCompSchema [] (v0.iff v1) (v0.imp v1) (v0.imp v2))) mp01)
    (fDeriv_comp (eqCompSchema [] v0 v1 v2) mp12))
  let d20 := fDeriv_comp (.mp (eqFlip (eqCompSchema [] (v1.iff v2) (v2.imp v1) (v2.imp v0))) mpr12)
    (fDeriv_comp (eqCompSchema [] v2 v1 v0) mpr01)
  eqCombine2 d02 d20 (eqAndIntroSchema [] (v0.imp v2) (v2.imp v0))

private def eqImpCongrHalf (A A' B B' : PForm) :
    FDeriv [] ((A'.imp A).imp ((B.imp B').imp ((A.imp B).imp (A'.imp B')))) :=
  let d1 := fDeriv_comp (eqCompSchema [] (A.imp B) (A'.imp B) (A'.imp B')) (eqCompSchema [] A' B B')
  eqFlip (fDeriv_comp (.mp (eqFlip (eqCompSchema [] (A'.imp A) ((A.imp B).imp (A'.imp B))
    ((A.imp B).imp (A'.imp B')))) (eqFlip (eqCompSchema [] A' A B))) d1)

private def wireIffCongrImp :
    FDeriv [] (((PForm.var 0).iff (PForm.var 2)).imp (((PForm.var 1).iff (PForm.var 3)).imp
      (((PForm.var 0).imp (PForm.var 1)).iff ((PForm.var 2).imp (PForm.var 3))))) :=
  let v0 := PForm.var 0; let v1 := PForm.var 1; let v2 := PForm.var 2; let v3 := PForm.var 3
  let mp02 := wireIffMP.subst (fun v => if v = 0 then v0 else v2)
  let mpr02 := wireIffMPR.subst (fun v => if v = 0 then v0 else v2)
  let mp13 := wireIffMP.subst (fun v => if v = 0 then v1 else v3)
  let mpr13 := wireIffMPR.subst (fun v => if v = 0 then v1 else v3)
  let fwd := fDeriv_comp (.mp (eqFlip (eqCompSchema [] (v1.iff v3) (v1.imp v3) ((v0.imp v1).imp (v2.imp v3)))) mp13)
    (fDeriv_comp (eqImpCongrHalf v0 v2 v1 v3) mpr02)
  let bwd := fDeriv_comp (.mp (eqFlip (eqCompSchema [] (v1.iff v3) (v3.imp v1) ((v2.imp v3).imp (v0.imp v1)))) mpr13)
    (fDeriv_comp (eqImpCongrHalf v2 v0 v3 v1) mp02)
  eqCombine2 fwd bwd (eqAndIntroSchema [] ((v0.imp v1).imp (v2.imp v3)) ((v2.imp v3).imp (v0.imp v1)))

private def wireGuardedRefl :
    FDeriv [] ((PForm.var 0).imp ((PForm.var 1).iff (PForm.var 1))) :=
  fDeriv_liftImp (PForm.var 0) (wireIffRefl.subst (fun _ => PForm.var 1))

private def wireGuardedTrans :
    FDeriv [] (((PForm.var 0).imp ((PForm.var 1).iff (PForm.var 2))).imp
      (((PForm.var 0).imp ((PForm.var 2).iff (PForm.var 3))).imp
        ((PForm.var 0).imp ((PForm.var 1).iff (PForm.var 3))))) :=
  eqLiftBin (PForm.var 0)
    (wireIffTrans.subst (fun v => if v = 0 then PForm.var 1 else if v = 1 then PForm.var 2 else PForm.var 3))

private def wireGuardedCongrImp :
    FDeriv [] (((PForm.var 0).imp ((PForm.var 1).iff (PForm.var 3))).imp
      (((PForm.var 0).imp ((PForm.var 2).iff (PForm.var 4))).imp
        ((PForm.var 0).imp (((PForm.var 1).imp (PForm.var 2)).iff ((PForm.var 3).imp (PForm.var 4)))))) :=
  eqLiftBin (PForm.var 0)
    (wireIffCongrImp.subst (fun v =>
      if v = 0 then PForm.var 1 else if v = 1 then PForm.var 2
      else if v = 2 then PForm.var 3 else PForm.var 4))

private def wireIteTrue :
    FDeriv [] ((PForm.var 0).imp ((PForm.iteForm (PForm.var 0) (PForm.var 1) (PForm.var 2)).iff (PForm.var 1))) :=
  let c := PForm.var 0; let t := PForm.var 1; let e := PForm.var 2; let I := PForm.iteForm c t e
  let fwd := eqFlip (eqTinyAndElimL.subst (fun v => if v = 0 then c.imp t else c.neg.imp e))
  let dCT := fDeriv_liftImp c (.axK [] t c)
  let dNCE := fDeriv_comp (.axK [] (c.neg.imp e) t)
    (fDeriv_comp (.mp (eqCompSchema [] c.neg PForm.bot e) (fDeriv_efq [] e)) (eqSwapApp [] c PForm.bot))
  let bwd := eqCombine2 dCT dNCE (eqAndIntroSchema [] (c.imp t) (c.neg.imp e))
  .mp (.mp (.axS [] c (t.imp I) (I.iff t)) (fDeriv_comp (eqAndIntroSchema [] (I.imp t) (t.imp I)) fwd)) bwd

private def wireIteFalse :
    FDeriv [] ((PForm.var 0).neg.imp
      ((PForm.iteForm (PForm.var 0) (PForm.var 1) (PForm.var 2)).iff (PForm.var 2))) :=
  let c := PForm.var 0; let t := PForm.var 1; let e := PForm.var 2; let I := PForm.iteForm c t e
  let fwd := eqFlip (eqTinyAndElimR.subst (fun v => if v = 0 then c.imp t else c.neg.imp e))
  let dCT := fDeriv_comp (.axK [] (c.imp t) e) (.mp (eqCompSchema [] c PForm.bot t) (fDeriv_efq [] t))
  let dNCE := fDeriv_liftImp c.neg (.axK [] e c.neg)
  let bwd := eqCombine2 dCT dNCE (eqAndIntroSchema [] (c.imp t) (c.neg.imp e))
  .mp (.mp (.axS [] c.neg (e.imp I) (I.iff e)) (fDeriv_comp (eqAndIntroSchema [] (I.imp e) (e.imp I)) fwd)) bwd

private def wireDni : FDeriv [] ((PForm.var 0).imp (PForm.var 0).neg.neg) :=
  eqSwapApp [] (PForm.var 0) PForm.bot

private def wireIteNegTrue :
    FDeriv [] (((PForm.var 0).iff (PForm.iteForm (PForm.var 1).neg (PForm.var 2) (PForm.var 3))).imp
      ((PForm.var 1).neg.imp ((PForm.var 0).iff (PForm.var 2)))) :=
  let v0 := PForm.var 0; let v1 := PForm.var 1; let v2 := PForm.var 2; let v3 := PForm.var 3
  let I := PForm.iteForm v1.neg v2 v3
  let dIT := wireIteTrue.subst (fun v => if v = 0 then v1.neg else if v = 1 then v2 else v3)
  let dGT := wireGuardedTrans.subst (fun v => if v = 0 then v1.neg else if v = 1 then v0 else if v = 2 then I else v2)
  fDeriv_comp (.mp (eqFlip dGT) dIT) (.axK [] (v0.iff I) v1.neg)

private def wireIteNegFalse :
    FDeriv [] (((PForm.var 0).iff (PForm.iteForm (PForm.var 1).neg (PForm.var 2) (PForm.var 3))).imp
      ((PForm.var 1).imp ((PForm.var 0).iff (PForm.var 3)))) :=
  let v0 := PForm.var 0; let v1 := PForm.var 1; let v2 := PForm.var 2; let v3 := PForm.var 3
  let I := PForm.iteForm v1.neg v2 v3
  let dIF := fDeriv_comp
    (wireIteFalse.subst (fun v => if v = 0 then v1.neg else if v = 1 then v2 else v3))
    (wireDni.subst (fun _ => v1))
  let dGT := wireGuardedTrans.subst (fun v => if v = 0 then v1 else if v = 1 then v0 else if v = 2 then I else v3)
  fDeriv_comp (.mp (eqFlip dGT) dIF) (.axK [] (v0.iff I) v1)

private def wireMuxFinish :
    FDeriv [] (((PForm.var 1).neg.imp ((PForm.var 0).iff (PForm.var 1))).imp
      ((PForm.var 0).imp (PForm.var 1))) :=
  let w := PForm.var 0; let t := PForm.var 1
  let dContr := fDeriv_comp (.axDN [] t) (.mp (.axS [] t.neg t PForm.bot) (fDeriv_id [] t.neg))
  let s2 := fDeriv_comp
    (.mp (eqFlip (eqCompSchema [] w (t.neg.imp w) (t.neg.imp t))) (.axK [] w t.neg)) (.axS [] t.neg w t)
  fDeriv_comp (eqLiftUn w dContr) (fDeriv_comp s2 (eqLiftUn t.neg wireIffMP))

/-- Uniform constant upper bound covering the tree size of every compact wire schema. -/
def wireSchemaMaxSize : Nat := 70000

private theorem wireIffMP_le : wireIffMP.treeSize ≤ wireSchemaMaxSize := by decide
private theorem wireIffMPR_le : wireIffMPR.treeSize ≤ wireSchemaMaxSize := by decide
private theorem wireIffRefl_le : wireIffRefl.treeSize ≤ wireSchemaMaxSize := by decide
private theorem wireIffSymm_le : wireIffSymm.treeSize ≤ wireSchemaMaxSize := by decide
private theorem wireIffTrans_le : wireIffTrans.treeSize ≤ wireSchemaMaxSize := by decide
private theorem wireIffCongrImp_le : wireIffCongrImp.treeSize ≤ wireSchemaMaxSize := by decide
private theorem wireGuardedRefl_le : wireGuardedRefl.treeSize ≤ wireSchemaMaxSize := by decide
private theorem wireGuardedTrans_le : wireGuardedTrans.treeSize ≤ wireSchemaMaxSize := by decide
private theorem wireGuardedCongrImp_le : wireGuardedCongrImp.treeSize ≤ wireSchemaMaxSize := by decide
private theorem wireIteNegTrue_le : wireIteNegTrue.treeSize ≤ wireSchemaMaxSize := by decide
private theorem wireIteNegFalse_le : wireIteNegFalse.treeSize ≤ wireSchemaMaxSize := by decide
private theorem wireMuxFinish_le : wireMuxFinish.treeSize ≤ wireSchemaMaxSize := by decide

/-! ### `GFBuilder` Wire-Step Helpers (Explicit `linesSize` Accounting) -/

private theorem gfPushMP_len {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp pformLang.botForm = A.imp B)
    (hg2 : b.lines.getD iAnt pformLang.botForm = A) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).steps.length = b.steps.length + 1 := by
  simp only [GFBuilder.pushMP, GFBuilder.pushRule2, GFBuilder.push,
    List.length_append, List.length_singleton]

private theorem gfPushMP_old {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp pformLang.botForm = A.imp B)
    (hg2 : b.lines.getD iAnt pformLang.botForm = A) {k : Nat} (hk : k < b.steps.length) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).lines.getD k pformLang.botForm =
      b.lines.getD k pformLang.botForm := by
  dsimp only [GFBuilder.pushMP, GFBuilder.pushRule2]
  exact b.push_getD_old _ _ hk

/-- Result of appending a derivation of `φ` to `b` within `linesSize` budget `budget`. -/
abbrev WireRes (hyps : List PForm) (b : GFBuilder pformLang stdPFormRules hyps)
    (φ : PForm) (budget : Nat) :=
  { b' : GFBuilder pformLang stdPFormRules hyps //
    b.steps.length < b'.steps.length ∧
    (∀ k < b.steps.length, b'.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
    b'.lines.getD (b'.steps.length - 1) pformLang.botForm = φ ∧
    b'.linesSize ≤ b.linesSize + budget }

local macro "GFB" : term => `(GFBuilder pformLang stdPFormRules)
local macro "PEFBuilder" ba:term:arg d:term:arg : term => `(GFB (pefExtHyps $ba $d))
private theorem le1_1 : 1 ≤ 1 := Nat.le_refl 1
private theorem le_trans3 {a b c d : Nat} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) : a ≤ d :=
  Nat.le_trans h1 (Nat.le_trans h2 h3)
private theorem le_trans4 {a b c d e : Nat} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d ≤ e) :
    a ≤ e := Nat.le_trans h1 (le_trans3 h2 h3 h4)
private theorem lt_trans3 {a b c d : Nat} (h1 : a < b) (h2 : b < c) (h3 : c < d) : a < d :=
  Nat.lt_trans h1 (Nat.lt_trans h2 h3)
private theorem lt_trans4 {a b c d e : Nat} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) :
    a < e := Nat.lt_trans h1 (lt_trans3 h2 h3 h4)

private theorem empty_hyps_sub {hyps : List PForm} : ∀ φ ∈ ([] : List PForm), φ ∈ hyps :=
  fun _ h => False.elim (by cases h)
private theorem sub_one_lt_of_lt {a b : Nat} (h : a < b) : b - 1 < b :=
  Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le a) h) Nat.one_pos
private theorem wireSchema0_linesSize {bSz bSz' dt dT M : Nat}
    (hb : bSz' = bSz + dt) (hs : dt ≤ dT * M) (hm : dT ≤ wireSchemaMaxSize) :
    bSz' ≤ bSz + wireSchemaMaxSize * M :=
  Nat.le_trans (Nat.le_of_eq hb) (Nat.add_le_add_left (Nat.le_trans hs (Nat.mul_le_mul_right M hm)) bSz)
private theorem wireSchema_concl_imp1 {P Q : PForm} (d : FDeriv [] (P.imp Q))
    (hd : d.treeSize ≤ wireSchemaMaxSize) : Q.formSize ≤ wireSchemaMaxSize := by
  have h1 := FDeriv.goal_formSize_le_treeSize d; simp only [PForm.formSize] at h1; omega
private theorem wireSchema_concl_imp2 {P Q R : PForm} (d : FDeriv [] (P.imp (Q.imp R)))
    (hd : d.treeSize ≤ wireSchemaMaxSize) : R.formSize ≤ wireSchemaMaxSize := by
  have h1 := FDeriv.goal_formSize_le_treeSize d; simp only [PForm.formSize] at h1; omega
private theorem wireSchema1_linesSize {s0 s1 s2 f M : Nat}
    (h1 : s1 ≤ s0 + wireSchemaMaxSize * M) (h2 : s2 = s1 + f) (hf : f ≤ wireSchemaMaxSize * M) :
    s2 ≤ s0 + 2 * wireSchemaMaxSize * M := by
  have h2m : 2 * wireSchemaMaxSize * M = wireSchemaMaxSize * M + wireSchemaMaxSize * M := by
    simp only [Nat.mul_assoc]; omega
  omega
private theorem wireSchema2_linesSize {s0 s1 s2 f M : Nat}
    (h1 : s1 ≤ s0 + 2 * wireSchemaMaxSize * M) (h2 : s2 = s1 + f) (hf : f ≤ wireSchemaMaxSize * M) :
    s2 ≤ s0 + 3 * wireSchemaMaxSize * M := by
  have h3m : 3 * wireSchemaMaxSize * M = 2 * wireSchemaMaxSize * M + wireSchemaMaxSize * M := by
    simp only [Nat.mul_assoc]; omega
  omega
private theorem lt_add_one_of_lt {a b c : Nat} (h : a < b) (hc : c = b + 1) : a < c := by omega
private theorem pushMP_last_eq {a b : Nat} (hc : a = b + 1) : a - 1 = b := by omega

private def withSub {α : Type _} {P : α → Prop} {β : Type _} (r : { x : α // P x })
    (k : (x : α) → P x → β) : β := k r.1 r.2

private def withR {hyps : List PForm} {b : GFB hyps} {φ : PForm} {n : Nat} {β : Type _}
    (r : WireRes hyps b φ n)
    (k : (b1 : GFB hyps) → b.steps.length < b1.steps.length →
      (∀ j < b.steps.length, b1.lines.getD j pformLang.botForm = b.lines.getD j pformLang.botForm) →
      b1.lines.getD (b1.steps.length - 1) pformLang.botForm = φ → b1.linesSize ≤ b.linesSize + n → β) : β :=
  k r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2

private def wirePushSchema0 {hyps : List PForm}
    (b : GFB hyps) {T : PForm} (d : FDeriv [] T)
    (σ : Nat → PForm) {M : Nat} (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M)
    (hd : d.treeSize ≤ wireSchemaMaxSize) :
    WireRes hyps b (T.subst σ) (wireSchemaMaxSize * M) :=
  let d' : FDeriv hyps (T.subst σ) := (d.subst σ).weaken empty_hyps_sub
  let b1 := b.pushFDeriv d'
  ⟨b1, b.pushFDeriv_steps_gt d', fun _ hk => b.pushFDeriv_getD_old d' hk,
    b.pushFDeriv_getD_last d',
    wireSchema0_linesSize
      ((b.pushFDeriv_linesSize d').trans (congrArg (b.linesSize + ·) (FDeriv.treeSize_weaken _ _)))
      (FDeriv.treeSize_subst_le σ d M hM hσ) hd⟩

private def wirePushSchema1 {hyps : List PForm}
    (b : GFB hyps) {P Q : PForm} (d : FDeriv [] (P.imp Q))
    (σ : Nat → PForm) {M : Nat} (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M)
    (hd : d.treeSize ≤ wireSchemaMaxSize)
    (iP : Nat) (hiP : iP < b.steps.length)
    (hgP : b.lines.getD iP pformLang.botForm = P.subst σ) :
    WireRes hyps b (Q.subst σ) (2 * wireSchemaMaxSize * M) :=
  let r1 := wirePushSchema0 b d σ hM hσ hd
  let b1 := r1.1
  have hiP1 : iP < b1.steps.length := Nat.lt_trans hiP r1.2.1
  have hgP1 : b1.lines.getD iP pformLang.botForm = P.subst σ := (r1.2.2.1 iP hiP).trans hgP
  have hLast : b1.steps.length - 1 < b1.steps.length := sub_one_lt_of_lt r1.2.1
  let b2 := b1.pushMP (b1.steps.length - 1) iP hLast hiP1 r1.2.2.2.1 hgP1
  have hb2len : b2.steps.length = b1.steps.length + 1 := gfPushMP_len _ _ _ _ _ _ _
  ⟨b2, lt_add_one_of_lt r1.2.1 hb2len,
    fun k hk => (gfPushMP_old _ _ _ _ _ _ _ (Nat.lt_trans hk r1.2.1)).trans (r1.2.2.1 k hk),
    (pushMP_last_eq hb2len).symm ▸ b1.pushMP_getD_new _ _ _ _ _ _,
    wireSchema1_linesSize r1.2.2.2.2
      (b1.pushMP_linesSize (b1.steps.length - 1) iP hLast hiP1 r1.2.2.2.1 hgP1)
      (Nat.le_trans (PForm.formSize_subst_le σ Q M hM (fun v _ => hσ v))
        (Nat.mul_le_mul_right M (wireSchema_concl_imp1 d hd)))⟩

private def wirePushSchema2 {hyps : List PForm}
    (b : GFB hyps) {P Q R : PForm} (d : FDeriv [] (P.imp (Q.imp R)))
    (σ : Nat → PForm) {M : Nat} (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M)
    (hd : d.treeSize ≤ wireSchemaMaxSize)
    (iP iQ : Nat) (hiP : iP < b.steps.length) (hiQ : iQ < b.steps.length)
    (hgP : b.lines.getD iP pformLang.botForm = P.subst σ)
    (hgQ : b.lines.getD iQ pformLang.botForm = Q.subst σ) :
    WireRes hyps b (R.subst σ) (3 * wireSchemaMaxSize * M) :=
  let r1 := wirePushSchema1 b d σ hM hσ hd iP hiP hgP
  let b1 := r1.1
  have hiQ1 : iQ < b1.steps.length := Nat.lt_trans hiQ r1.2.1
  have hgQ1 : b1.lines.getD iQ pformLang.botForm = Q.subst σ := (r1.2.2.1 iQ hiQ).trans hgQ
  have hLast : b1.steps.length - 1 < b1.steps.length := sub_one_lt_of_lt r1.2.1
  let b2 := b1.pushMP (b1.steps.length - 1) iQ hLast hiQ1 r1.2.2.2.1 hgQ1
  have hb2len : b2.steps.length = b1.steps.length + 1 := gfPushMP_len _ _ _ _ _ _ _
  ⟨b2, lt_add_one_of_lt r1.2.1 hb2len,
    fun k hk => (gfPushMP_old _ _ _ _ _ _ _ (Nat.lt_trans hk r1.2.1)).trans (r1.2.2.1 k hk),
    (pushMP_last_eq hb2len).symm ▸ b1.pushMP_getD_new _ _ _ _ _ _,
    wireSchema2_linesSize r1.2.2.2.2
      (b1.pushMP_linesSize (b1.steps.length - 1) iQ hLast hiQ1 r1.2.2.2.1 hgQ1)
      (Nat.le_trans (PForm.formSize_subst_le σ R M hM (fun v _ => hσ v))
        (Nat.mul_le_mul_right M (wireSchema_concl_imp2 d hd)))⟩

/-- Push a hypothesis `φ ∈ hyps` onto `b` with `linesSize` overhead `φ.formSize`. -/
def wirePushHyp {hyps : List PForm}
    (b : GFB hyps) (φ : PForm) (hm : φ ∈ hyps) :
    WireRes hyps b φ φ.formSize :=
  let b1 := b.pushHyp (φ : pformLang.Form) hm
  ⟨b1, by
      simp only [b1, GFBuilder.pushHyp, GFBuilder.push, List.length_append, List.length_singleton]
      exact Nat.lt_succ_self _,
    fun k hk => b.push_getD_old _ _ hk,
    by
      have hlen : b1.steps.length = b.steps.length + 1 := by
        simp only [b1, GFBuilder.pushHyp, GFBuilder.push, List.length_append, List.length_singleton]
      rw [hlen, Nat.add_sub_cancel]
      exact b.push_getD_new _ _,
    by
      have hval : (GenFregeStep.hyp (φ : pformLang.Form)).isValid hyps stdPFormRules b.lines = true := by
        change decide (φ ∈ hyps) = true
        exact decide_eq_true hm
      have hs := b.push_linesSize (.hyp (φ : pformLang.Form)) hval
      change (b.push (.hyp (φ : pformLang.Form)) hval).linesSize ≤ b.linesSize + φ.formSize
      rw [hs]; exact Nat.le_refl _⟩

/-- Push a Modus Ponens step onto `b` with `linesSize` overhead `B.formSize`. -/
def wirePushMP {hyps : List PForm}
    (b : GFB hyps) {A B : PForm}
    (iImp iAnt : Nat) (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp pformLang.botForm = A.imp B)
    (hg2 : b.lines.getD iAnt pformLang.botForm = A) :
    WireRes hyps b B B.formSize :=
  let b1 := b.pushMP iImp iAnt h1 h2 hg1 hg2
  have hlen : b1.steps.length = b.steps.length + 1 := gfPushMP_len _ _ _ _ _ _ _
  ⟨b1, hlen ▸ Nat.lt_succ_self _, fun _ hk => gfPushMP_old _ _ _ _ _ _ _ hk,
    (pushMP_last_eq hlen).symm ▸ b.pushMP_getD_new _ _ _ _ _ _,
    Nat.le_of_eq (b.pushMP_linesSize iImp iAnt h1 h2 hg1 hg2)⟩

/-! ### Acyclic Extension Allocator (`ExtAlloc`) and Subformula Wire Trees (`WireTree`) -/

/-- Acyclic sequential extension-definition allocator starting at `base`. -/
structure ExtAlloc (base : Nat) where
  defs : List PForm
  extValid : pefExtValid base defs

/-- Next fresh extension variable index `base + ea.defs.length`. -/
def ExtAlloc.nextVar {base : Nat} (ea : ExtAlloc base) : Nat :=
  base + ea.defs.length

/-- Allocate one fresh extension variable `w ↔ D` with `D.maxVarSucc ≤ ea.nextVar`. -/
def ExtAlloc.alloc {base : Nat} (ea : ExtAlloc base) (D : PForm)
    (hD : D.maxVarSucc ≤ ea.nextVar) : ExtAlloc base × Nat :=
  ({ defs := ea.defs ++ [D]
     extValid := (pefExtValid_append base ea.defs [D]).mpr ⟨ea.extValid, hD, trivial⟩ },
   ea.nextVar)

private theorem ExtAlloc.alloc_defs {base : Nat} (ea : ExtAlloc base) (D : PForm)
    (hD : D.maxVarSucc ≤ ea.nextVar) :
    (ea.alloc D hD).1.defs = ea.defs ++ [D] := rfl

private theorem ExtAlloc.alloc_nextVar {base : Nat} (ea : ExtAlloc base) (D : PForm)
    (hD : D.maxVarSucc ≤ ea.nextVar) :
    (ea.alloc D hD).1.nextVar = ea.nextVar + 1 := by
  simp only [ExtAlloc.alloc, ExtAlloc.nextVar, List.length_append, List.length_singleton]
  omega

/-- Subformula wire tree recording the exact extension variables allocated for a `PForm`. -/
inductive WireTree where
  | var (v wire : Nat)
  | bot (wire : Nat)
  | imp (wire : Nat) (l r : WireTree)

/-- Top-level output wire variable of a `WireTree`. -/
def WireTree.root : WireTree → Nat
  | .var _ w => w
  | .bot w => w
  | .imp w _ _ => w

/-- Structural correspondence between a `WireTree` and a `PForm` evaluated under wire map `env`
relative to extension table `(base, defs)`. -/
def WireTree.Matches (base : Nat) (defs : List PForm) (env : Nat → Nat) :
    PForm → WireTree → Prop
  | .var v, .var v' w => v = v' ∧ w = env v
  | .bot, .bot w => ∃ j, ∃ hj : j < defs.length, w = base + j ∧ defs[j]'hj = PForm.bot
  | .imp α β, .imp w l r =>
      (∃ j, ∃ hj : j < defs.length, w = base + j ∧
        defs[j]'hj = (PForm.var l.root).imp (PForm.var r.root)) ∧
      l.Matches base defs env α ∧ r.Matches base defs env β
  | _, _ => False

/-- `WireTree.Matches` is preserved whenever extension table `defs` is extended by appending. -/
theorem WireTree.Matches.append_right {base : Nat} {defs more : List PForm} {env : Nat → Nat}
    {φ : PForm} {t : WireTree} (h : t.Matches base defs env φ) :
    t.Matches base (defs ++ more) env φ := by
  induction φ generalizing t with
  | var v =>
      cases t with
      | var _ _ => exact h
      | bot _ => cases h
      | imp _ _ _ => cases h
  | bot =>
      cases t with
      | bot w =>
          rcases h with ⟨j, hj, hw, hdef⟩
          have hj' : j < (defs ++ more).length := by rw [List.length_append]; omega
          exact ⟨j, hj', hw, by rw [List.getElem_append_left hj]; exact hdef⟩
      | _ => cases h
  | imp α β ih₁ ih₂ =>
      cases t with
      | imp w l r =>
          rcases h with ⟨⟨j, hj, hw, hdef⟩, hl, hr⟩
          have hj' : j < (defs ++ more).length := by rw [List.length_append]; omega
          exact ⟨⟨j, hj', hw, by rw [List.getElem_append_left hj]; exact hdef⟩, ih₁ hl, ih₂ hr⟩
      | _ => cases h

private theorem nextVar_mono {base : Nat} {e₁ e₂ : ExtAlloc base} {more : List PForm}
    (hm : e₂.defs = e₁.defs ++ more) {x : Nat} (hx : x < e₁.nextVar) : x < e₂.nextVar := by
  simp only [ExtAlloc.nextVar, hm, List.length_append] at hx ⊢
  exact Nat.lt_of_lt_of_le hx (Nat.add_le_add_left (Nat.le_add_right _ _) _)

private theorem alloc_nextVar_lt {base : Nat} (ea : ExtAlloc base) (D : PForm)
    (hD : D.maxVarSucc ≤ ea.nextVar) {v : Nat} (hv : v < ea.nextVar) :
    v < (ea.alloc D hD).1.nextVar :=
  (ExtAlloc.alloc_nextVar ea D hD).symm ▸ Nat.lt_succ_of_lt hv

private theorem alloc_nextVar_self {base : Nat} (ea : ExtAlloc base) (D : PForm)
    (hD : D.maxVarSucc ≤ ea.nextVar) :
    (ea.alloc D hD).2 < (ea.alloc D hD).1.nextVar :=
  (ExtAlloc.alloc_nextVar ea D hD).symm ▸ Nat.lt_succ_self _

private theorem alloc_mem_self {base : Nat} (ea : ExtAlloc base) (D : PForm)
    (hD : D.maxVarSucc ≤ ea.nextVar) :
    ∃ j, ∃ hj : j < (ea.alloc D hD).1.defs.length,
      (ea.alloc D hD).2 = base + j ∧ ((ea.alloc D hD).1.defs[j]'hj) = D :=
  ⟨ea.defs.length, by simp only [ExtAlloc.alloc, List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
    rfl, by simp only [ExtAlloc.alloc, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]⟩

private theorem alloc_mem_old {base : Nat} (ea : ExtAlloc base) (D : PForm)
    (hD : D.maxVarSucc ≤ ea.nextVar) {w : Nat} {D' : PForm}
    (h : ∃ j, ∃ hj : j < ea.defs.length, w = base + j ∧ ea.defs[j]'hj = D') :
    ∃ j, ∃ hj : j < (ea.alloc D hD).1.defs.length, w = base + j ∧ (ea.alloc D hD).1.defs[j]'hj = D' :=
  h.elim fun j ⟨hj, hw, hd⟩ =>
    ⟨j, by simp only [ExtAlloc.alloc, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hj,
    hw, by simp only [ExtAlloc.alloc, List.getElem_append_left hj]; exact hd⟩

private def compileWireImp {base : Nat} (ea : ExtAlloc base) (env : Nat → Nat) (α β : PForm)
    (r1 : { r : ExtAlloc base × WireTree //
      (∃ more, r.1.defs = ea.defs ++ more ∧ more.length ≤ α.formSize ∧ ∀ d ∈ more, d.formSize ≤ 3) ∧
      r.2.root < r.1.nextVar ∧ r.2.Matches base r.1.defs env α })
    (r2 : { r : ExtAlloc base × WireTree //
      (∃ more, r.1.defs = r1.1.1.defs ++ more ∧ more.length ≤ β.formSize ∧ ∀ d ∈ more, d.formSize ≤ 3) ∧
      r.2.root < r.1.nextVar ∧ r.2.Matches base r.1.defs env β }) :
    { r : ExtAlloc base × WireTree //
      (∃ more, r.1.defs = ea.defs ++ more ∧
        more.length ≤ (α.imp β).formSize ∧ ∀ d ∈ more, d.formSize ≤ 3) ∧
      r.2.root < r.1.nextVar ∧
      r.2.Matches base r.1.defs env (α.imp β) } := by
  have hroot1 : r1.1.2.root < r2.1.1.nextVar :=
    r2.2.1.elim fun _ ⟨hm2, _⟩ => nextVar_mono hm2 r1.2.2.1
  have hDmax : ((PForm.var r1.1.2.root).imp (PForm.var r2.1.2.root)).maxVarSucc ≤ r2.1.1.nextVar := by
    simp only [PForm.maxVarSucc, Nat.max_le]
    exact ⟨hroot1, r2.2.2.1⟩
  let res := r2.1.1.alloc ((PForm.var r1.1.2.root).imp (PForm.var r2.1.2.root)) hDmax
  refine ⟨(res.1, .imp res.2 r1.1.2 r2.1.2), ?_, alloc_nextVar_self _ _ hDmax, ?_⟩
  · rcases r1.2.1 with ⟨m1, hm1, hl1, hs1⟩
    rcases r2.2.1 with ⟨m2, hm2, hl2, hs2⟩
    refine ⟨m1 ++ m2 ++ [(PForm.var r1.1.2.root).imp (PForm.var r2.1.2.root)],
      by simp only [res, ExtAlloc.alloc_defs, hm2, hm1, List.append_assoc],
      by
        rw [List.length_append, List.length_append, List.length_singleton,
          PForm.formSize, Nat.add_assoc 1, Nat.add_comm 1]
        exact Nat.add_le_add_right (Nat.add_le_add hl1 hl2) 1,
      fun d hd => ?_⟩
    rcases List.mem_append.mp hd with h12 | h3
    · exact (List.mem_append.mp h12).elim (hs1 d) (hs2 d)
    · rw [List.mem_singleton.mp h3]; exact Nat.le_refl 3
  · rcases r2.2.1 with ⟨m2, hm2, _, _⟩
    have hlM : r1.1.2.Matches base res.1.defs env α := by
      simpa only [res, ExtAlloc.alloc_defs, hm2, List.append_assoc] using
        r1.2.2.2.append_right (more := m2 ++ [(PForm.var r1.1.2.root).imp (PForm.var r2.1.2.root)])
    have hrM : r2.1.2.Matches base res.1.defs env β := by
      simpa only [res, ExtAlloc.alloc_defs] using
        r2.2.2.2.append_right (more := [(PForm.var r1.1.2.root).imp (PForm.var r2.1.2.root)])
    exact ⟨alloc_mem_self _ _ hDmax, hlM, hrM⟩

/-- Compile `φ : PForm` evaluated under wire environment `env` into acyclic constant-size (`≤ 3`)
extension definitions, returning the extended `ExtAlloc` and matching `WireTree`. -/
def compileWire {base : Nat} (ea : ExtAlloc base) (env : Nat → Nat)
    (henv : ∀ v, env v < ea.nextVar) :
    (φ : PForm) →
    { r : ExtAlloc base × WireTree //
      (∃ more, r.1.defs = ea.defs ++ more ∧
        more.length ≤ φ.formSize ∧
        ∀ d ∈ more, d.formSize ≤ 3) ∧
      r.2.root < r.1.nextVar ∧
      r.2.Matches base r.1.defs env φ }
  | .var v =>
      ⟨(ea, .var v (env v)),
        ⟨[], (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩,
        henv v, ⟨rfl, rfl⟩⟩
  | .bot =>
      let res := ea.alloc PForm.bot (Nat.zero_le _)
      ⟨(res.1, .bot res.2),
        ⟨[PForm.bot], rfl, Nat.le_refl 1, fun d hd => by
          rw [List.mem_singleton.mp hd]; exact by decide⟩,
        by
          change res.2 < res.1.nextVar
          dsimp only [res, ExtAlloc.alloc, ExtAlloc.nextVar]
          rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
        ⟨ea.defs.length, by
          simp only [res, ExtAlloc.alloc, List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
          rfl, by simp only [res, ExtAlloc.alloc, List.getElem_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem_cons_zero]⟩⟩
  | .imp α β =>
      let r1 := compileWire ea env henv α
      have henv1 : ∀ v, env v < r1.1.1.nextVar := fun v =>
        r1.2.1.elim fun _ ⟨hm1, _⟩ => nextVar_mono hm1 (henv v)
      let r2 := compileWire r1.1.1 env henv1 β
      compileWireImp ea env α β r1 r2

/-! ### Structural Wire Congruence, Equality, Substitution Equivalence, and Goal Unrolling -/

/-- Indexed result extending `b` with a derived line `r.2` equal to `φ` within `budget`. -/
abbrev WIdx (hyps : List PForm) (b : GFB hyps)
    (φ : PForm) (budget : Nat) :=
  { r : GFB hyps × Nat //
    b.steps.length ≤ r.1.steps.length ∧
    (∀ k < b.steps.length, r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
    r.2 < r.1.steps.length ∧
    r.1.lines.getD r.2 pformLang.botForm = φ ∧
    r.1.linesSize ≤ b.linesSize + budget }
local macro "PWIdx" ba:term:arg d:term:arg b:term:arg φ:term:arg bu:term:arg : term =>
  `(WIdx (pefExtHyps $ba $d) $b $φ $bu)

private theorem le1_3 : 1 ≤ 3 := by decide
private theorem le1_5 : 1 ≤ 5 := by decide
private theorem le1_7 : 1 ≤ 7 := by decide
private theorem le1_13 : 1 ≤ 13 := by decide
private theorem formSize_var_imp_le_three (a b : Nat) :
    ((PForm.var a).imp (PForm.var b)).formSize ≤ 3 := by simp only [PForm.formSize]; omega
private theorem formSize_var_neg_le_three (w : Nat) :
    (PForm.var w).neg.formSize ≤ 3 := by simp only [PForm.neg, PForm.formSize]; omega
private theorem formSize_var_neg_neg_le_five (w : Nat) :
    (PForm.var w).neg.neg.formSize ≤ 5 := by simp only [PForm.neg, PForm.formSize]; omega
private theorem formSize_K_ax_le_five (a b : Nat) :
    ((PForm.var a).imp ((PForm.var b).imp (PForm.var a))).formSize ≤ 5 := by
  simp only [PForm.formSize]; omega
private theorem formSize_S_ax_le_thirteen (a b c : Nat) :
    (((PForm.var a).imp ((PForm.var b).imp (PForm.var c))).imp
      (((PForm.var a).imp (PForm.var b)).imp ((PForm.var a).imp (PForm.var c)))).formSize ≤ 13 := by
  simp only [PForm.formSize]; omega
private theorem formSize_imp3_le_seven (a b c : Nat) :
    ((PForm.var a).imp ((PForm.var b).imp (PForm.var c))).formSize ≤ 7 := by
  simp only [PForm.formSize]; omega
private theorem formSize_mp_concl_le_seven (a b c : Nat) :
    (((PForm.var a).imp (PForm.var b)).imp ((PForm.var a).imp (PForm.var c))).formSize ≤ 7 := by
  simp only [PForm.formSize]; omega
private theorem formSize_dn_ax_le_seven (a : Nat) :
    ((PForm.var a).neg.neg.imp (PForm.var a)).formSize ≤ 7 := by
  simp only [PForm.neg, PForm.formSize]; omega
private theorem formSize_imp_vars_le_3M {l r M : Nat} (hM : 1 ≤ M) :
    ((PForm.var l).imp (PForm.var r)).formSize ≤ 3 * M := by simp only [PForm.formSize]; omega
private theorem three_mul_pos {M : Nat} (hM : 1 ≤ M) : 1 ≤ 3 * M := by omega
private theorem add_three_pos {M : Nat} (hM : 1 ≤ M) : 1 ≤ M + 3 := by omega
private theorem formSize_ite2 {A B : PForm} {M : Nat} (hA : A.formSize ≤ M) (hB : B.formSize ≤ M) (v : Nat) :
    (if v = 0 then A else B).formSize ≤ M := by split <;> assumption
private theorem formSize_ite3 {A B C : PForm} {M : Nat}
    (hA : A.formSize ≤ M) (hB : B.formSize ≤ M) (hC : C.formSize ≤ M) (v : Nat) :
    (if v = 0 then A else if v = 1 then B else C).formSize ≤ M := by split; exact hA; split; exact hB; exact hC
private theorem formSize_ite4 {A B C D : PForm} {M : Nat}
    (hA : A.formSize ≤ M) (hB : B.formSize ≤ M) (hC : C.formSize ≤ M) (hD : D.formSize ≤ M) (v : Nat) :
    (if v = 0 then A else if v = 1 then B else if v = 2 then C else D).formSize ≤ M := by
  split; exact hA; split; exact hB; split; exact hC; exact hD
private theorem formSize_ite5 {A B C D E : PForm} {M : Nat}
    (hA : A.formSize ≤ M) (hB : B.formSize ≤ M) (hC : C.formSize ≤ M)
    (hD : D.formSize ≤ M) (hE : E.formSize ≤ M) (v : Nat) :
    (if v = 0 then A else if v = 1 then B else if v = 2 then C else if v = 3 then D else E).formSize ≤ M := by
  split; exact hA; split; exact hB; split; exact hC; split; exact hD; exact hE

private theorem wireRes_lastLt {hyps : List PForm} {b : GFB hyps}
    {φ : PForm} {n : Nat} (r : WireRes hyps b φ n) : r.1.steps.length - 1 < r.1.steps.length :=
  sub_one_lt_of_lt r.2.1

private def WIdx.ofRes {hyps : List PForm} {b : GFB hyps}
    {φ : PForm} {budget : Nat} (r : WireRes hyps b φ budget) : WIdx hyps b φ budget :=
  ⟨(r.1, r.1.steps.length - 1), Nat.le_of_lt r.2.1, r.2.2.1,
    wireRes_lastLt r, r.2.2.2.1, r.2.2.2.2⟩

private def withW {hyps : List PForm} {b : GFB hyps} {φ : PForm} {n : Nat} {β : Type _}
    (r : WIdx hyps b φ n)
    (k : (b1 : GFB hyps) → (i1 : Nat) → b.steps.length ≤ b1.steps.length →
      (∀ j < b.steps.length, b1.lines.getD j pformLang.botForm = b.lines.getD j pformLang.botForm) →
      i1 < b1.steps.length → b1.lines.getD i1 pformLang.botForm = φ → b1.linesSize ≤ b.linesSize + n → β) : β :=
  k r.1.1 r.1.2 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2

private theorem step_mono_old {hyps : List PForm} {b0 b1 : GFB hyps} {i : Nat}
    (hle : b0.steps.length ≤ b1.steps.length)
    (hold : ∀ j < b0.steps.length, b1.lines.getD j pformLang.botForm = b0.lines.getD j pformLang.botForm)
    (hi : i < b0.steps.length) :
    i < b1.steps.length ∧ b1.lines.getD i pformLang.botForm = b0.lines.getD i pformLang.botForm :=
  ⟨Nat.lt_of_lt_of_le hi hle, hold i hi⟩
private theorem step_mono_lt {hyps : List PForm} {b0 b1 : GFB hyps} {i : Nat}
    (hlt : b0.steps.length < b1.steps.length)
    (hold : ∀ j < b0.steps.length, b1.lines.getD j pformLang.botForm = b0.lines.getD j pformLang.botForm)
    (hi : i < b0.steps.length) :
    i < b1.steps.length ∧ b1.lines.getD i pformLang.botForm = b0.lines.getD i pformLang.botForm :=
  ⟨Nat.lt_trans hi hlt, hold i hi⟩

/-- Push Hilbert axiom `K` (`A → B → A`) onto `b`. -/
def wirePushAxK {hyps : List PForm}
    (b : GFB hyps) (A B : PForm) :
    WireRes hyps b (A.imp (B.imp A)) (A.imp (B.imp A)).formSize :=
  let d : FDeriv hyps (A.imp (B.imp A)) := .axK hyps A B
  let b1 := b.pushFDeriv d
  ⟨b1, b.pushFDeriv_steps_gt d, fun k hk => b.pushFDeriv_getD_old d hk,
    b.pushFDeriv_getD_last d, by rw [b.pushFDeriv_linesSize d]; exact Nat.le_refl _⟩

/-- Push Hilbert axiom `S` onto `b`. -/
def wirePushAxS {hyps : List PForm}
    (b : GFB hyps) (A B C : PForm) :
    WireRes hyps b ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
      ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))).formSize :=
  let d : FDeriv hyps _ := .axS hyps A B C
  let b1 := b.pushFDeriv d
  ⟨b1, b.pushFDeriv_steps_gt d, fun k hk => b.pushFDeriv_getD_old d hk,
    b.pushFDeriv_getD_last d, by rw [b.pushFDeriv_linesSize d]; exact Nat.le_refl _⟩

/-- Push Hilbert double-negation axiom `DN` onto `b`. -/
def wirePushAxDN {hyps : List PForm}
    (b : GFB hyps) (A : PForm) :
    WireRes hyps b (A.neg.neg.imp A) (A.neg.neg.imp A).formSize :=
  let d : FDeriv hyps _ := .axDN hyps A
  let b1 := b.pushFDeriv d
  ⟨b1, b.pushFDeriv_steps_gt d, fun k hk => b.pushFDeriv_getD_old d hk,
    b.pushFDeriv_getD_last d, by rw [b.pushFDeriv_linesSize d]; exact Nat.le_refl _⟩

private theorem wireLiftG_linesSize {G φ : PForm} {s0 s1 s2 : Nat}
    (h1 : s1 ≤ s0 + (φ.imp (G.imp φ)).formSize) (h2 : s2 ≤ s1 + (G.imp φ).formSize) :
    s2 ≤ s0 + (3 * φ.formSize + 2 * G.formSize + 4) := by
  simp only [PForm.formSize] at h1 h2; omega

private def wireLiftG {hyps : List PForm}
    (b : GFB hyps) (G φ : PForm) (iφ : Nat) (hiφ : iφ < b.steps.length)
    (hgφ : b.lines.getD iφ pformLang.botForm = φ) :
    WireRes hyps b (G.imp φ) (3 * φ.formSize + 2 * G.formSize + 4) :=
  let rK := wirePushAxK b φ G
  let b1 := rK.1
  have hiφ1 : iφ < b1.steps.length := Nat.lt_trans hiφ rK.2.1
  have hgφ1 : b1.lines.getD iφ pformLang.botForm = φ := (rK.2.2.1 iφ hiφ).trans hgφ
  let rM := wirePushMP b1 (b1.steps.length - 1) iφ (wireRes_lastLt rK) hiφ1 rK.2.2.2.1 hgφ1
  ⟨rM.1, Nat.lt_trans rK.2.1 rM.2.1,
    fun k hk => (rM.2.2.1 k (Nat.lt_trans hk rK.2.1)).trans (rK.2.2.1 k hk),
    rM.2.2.2.1, wireLiftG_linesSize rK.2.2.2.2 rM.2.2.2.2⟩

/-- Uniform per-node budget constant for `O(1)` wire biconditional congruence steps. -/
def wireNodeConst : Nat :=
  36 * wireSchemaMaxSize + 400

private theorem wireSchemaMaxSize_pos : 1 ≤ wireSchemaMaxSize := by
  unfold wireSchemaMaxSize; omega

private theorem le_add_of_le {a b d D : Nat} (h : b ≤ a + d) (hd : d ≤ D) : b ≤ a + D := by omega
private theorem le_add_chain2 {x0 x1 x2 d1 d2 D : Nat}
    (h1 : x1 ≤ x0 + d1) (h2 : x2 ≤ x1 + d2) (hD : d1 + d2 ≤ D) : x2 ≤ x0 + D := by omega
private theorem le_add_chain3 {x0 x1 x2 x3 d1 d2 d3 D : Nat}
    (h1 : x1 ≤ x0 + d1) (h2 : x2 ≤ x1 + d2) (h3 : x3 ≤ x2 + d3)
    (hD : d1 + d2 + d3 ≤ D) : x3 ≤ x0 + D := by omega
private theorem le_add_chain4 {x0 x1 x2 x3 x4 d1 d2 d3 d4 D : Nat}
    (h1 : x1 ≤ x0 + d1) (h2 : x2 ≤ x1 + d2) (h3 : x3 ≤ x2 + d3) (h4 : x4 ≤ x3 + d4)
    (hD : d1 + d2 + d3 + d4 ≤ D) : x4 ≤ x0 + D := by omega
private theorem le_add_chain5 {x0 x1 x2 x3 x4 x5 d1 d2 d3 d4 d5 D : Nat}
    (h1 : x1 ≤ x0 + d1) (h2 : x2 ≤ x1 + d2) (h3 : x3 ≤ x2 + d3)
    (h4 : x4 ≤ x3 + d4) (h5 : x5 ≤ x4 + d5)
    (hD : d1 + d2 + d3 + d4 + d5 ≤ D) : x5 ≤ x0 + D := by omega
private theorem le_add_chain6 {x0 x1 x2 x3 x4 x5 x6 d1 d2 d3 d4 d5 d6 D : Nat}
    (h1 : x1 ≤ x0 + d1) (h2 : x2 ≤ x1 + d2) (h3 : x3 ≤ x2 + d3)
    (h4 : x4 ≤ x3 + d4) (h5 : x5 ≤ x4 + d5) (h6 : x6 ≤ x5 + d6)
    (hD : d1 + d2 + d3 + d4 + d5 + d6 ≤ D) : x6 ≤ x0 + D := by omega
private theorem le_add_chain7 {x0 x1 x2 x3 x4 x5 x6 x7 d1 d2 d3 d4 d5 d6 d7 D : Nat}
    (h1 : x1 ≤ x0 + d1) (h2 : x2 ≤ x1 + d2) (h3 : x3 ≤ x2 + d3) (h4 : x4 ≤ x3 + d4)
    (h5 : x5 ≤ x4 + d5) (h6 : x6 ≤ x5 + d6) (h7 : x7 ≤ x6 + d7)
    (hD : d1 + d2 + d3 + d4 + d5 + d6 + d7 ≤ D) : x7 ≤ x0 + D := by omega

/-- Preservation of prior lines across a `WIdx` extension. -/
theorem widx_mono_old {hyps : List PForm} {b : GFB hyps}
    {φ : PForm} {n : Nat} (r : WIdx hyps b φ n) {k : Nat} (hk : k < b.steps.length) :
    k < r.1.1.steps.length ∧ r.1.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm :=
  ⟨Nat.lt_of_lt_of_le hk r.2.1, r.2.2.1 k hk⟩

/-- Preservation of prior lines across a `WireRes` extension. -/
theorem wireRes_mono_old {hyps : List PForm} {b : GFB hyps}
    {φ : PForm} {n : Nat} (r : WireRes hyps b φ n) {k : Nat} (hk : k < b.steps.length) :
    k < r.1.steps.length ∧ r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm :=
  ⟨Nat.lt_trans hk r.2.1, r.2.2.1 k hk⟩

private theorem wireApplyIffMP_bound {bSz M : Nat} (hB : bSz ≤ M) :
    2 * wireSchemaMaxSize * M + bSz ≤ (2 * wireSchemaMaxSize + 1) * M := by
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Derive `B` as the last line of `b` from prior lines `A ↔ B` and `A`. -/
def wireApplyIffMPRes {hyps : List PForm}
    (b : GFB hyps) (A B : PForm) {M : Nat}
    (hM : 1 ≤ M) (hA : A.formSize ≤ M) (hB : B.formSize ≤ M)
    (iIff iA : Nat) (hIff : iIff < b.steps.length) (hAi : iA < b.steps.length)
    (hgIff : b.lines.getD iIff pformLang.botForm = A.iff B)
    (hgA : b.lines.getD iA pformLang.botForm = A) :
    WireRes hyps b B ((2 * wireSchemaMaxSize + 1) * M) :=
  let σ : Nat → PForm := fun v => if v = 0 then A else B
  let r1 := wirePushSchema1 b wireIffMP σ hM (formSize_ite2 hA hB) wireIffMP_le iIff hIff hgIff
  have hmA := wireRes_mono_old r1 hAi
  let r2 := wirePushMP r1.1 (r1.1.steps.length - 1) iA (wireRes_lastLt r1) hmA.1
    r1.2.2.2.1 (hmA.2.trans hgA)
  ⟨r2.1, Nat.lt_trans r1.2.1 r2.2.1,
    fun k hk => (r2.2.2.1 k (Nat.lt_trans hk r1.2.1)).trans (r1.2.2.1 k hk), r2.2.2.2.1,
    le_add_chain2 r1.2.2.2.2 r2.2.2.2.2 (wireApplyIffMP_bound hB)⟩

/-- Indexed version of `wireApplyIffMPRes`. -/
def wireApplyIffMP {hyps : List PForm}
    (b : GFB hyps) (A B : PForm) {M : Nat}
    (hM : 1 ≤ M) (hA : A.formSize ≤ M) (hB : B.formSize ≤ M)
    (iIff iA : Nat) (hIff : iIff < b.steps.length) (hAi : iA < b.steps.length)
    (hgIff : b.lines.getD iIff pformLang.botForm = A.iff B)
    (hgA : b.lines.getD iA pformLang.botForm = A) :
    WIdx hyps b B ((2 * wireSchemaMaxSize + 1) * M) :=
  WIdx.ofRes (wireApplyIffMPRes b A B hM hA hB iIff iA hIff hAi hgIff hgA)

/-- Per-step budget multiplier for `wireStepImpLift` (`≤ wireNodeConst / 2`). -/
def wireStepConst : Nat :=
  18 * wireSchemaMaxSize + 20

/-- Lift `(A ↔ var l)` and `(B ↔ var r)` across an extension wire `w ↔ (var l → var r)`. -/
private theorem formSize_imp_le_3M {A B : PForm} {M : Nat} (hM : 1 ≤ M)
    (hA : A.formSize ≤ M) (hB : B.formSize ≤ M) : (A.imp B).formSize ≤ 3 * M := by
  simp only [PForm.formSize]; omega

private theorem wireStepImpLift_bound (M : Nat) (hM : 1 ≤ M) :
    3 * wireSchemaMaxSize * M + 15 + 2 * wireSchemaMaxSize * 3 +
      3 * wireSchemaMaxSize * (3 * M) ≤ wireStepConst * M := by
  have hM1 : 2 * wireSchemaMaxSize * 3 ≤ 6 * wireSchemaMaxSize * M := by
    have : 6 * wireSchemaMaxSize * 1 ≤ 6 * wireSchemaMaxSize * M := Nat.mul_le_mul_left _ hM
    simp only [Nat.mul_assoc] at this ⊢; omega
  have h3 : 3 * wireSchemaMaxSize * (3 * M) = 9 * wireSchemaMaxSize * M := by
    simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm wireSchemaMaxSize 3 M, ← Nat.mul_assoc]
  dsimp only [wireStepConst]; rw [Nat.add_mul, h3]
  have h20 : 15 ≤ 20 * M := by omega
  simp only [Nat.mul_assoc] at hM1 ⊢; omega

private theorem mem_pefExtHyps_imp {base : Nat} {defs : List PForm} {w l r : Nat}
    (hw : ∃ j, ∃ hj : j < defs.length, w = base + j ∧
      defs[j]'hj = (PForm.var l).imp (PForm.var r)) :
    (PForm.var w).iff ((PForm.var l).imp (PForm.var r)) ∈ pefExtHyps base defs := by
  rcases hw with ⟨j, hj, rfl, hdef⟩; rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj

private theorem mem_pefExtHyps_bot {base : Nat} {defs : List PForm} {w : Nat}
    (hw : ∃ j, ∃ hj : j < defs.length, w = base + j ∧ defs[j]'hj = PForm.bot) :
    (PForm.var w).iff PForm.bot ∈ pefExtHyps base defs := by
  rcases hw with ⟨j, hj, rfl, hdef⟩; rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj

/-- Lift `(A ↔ var l)` and `(B ↔ var r)` across an extension wire `w ↔ (var l → var r)`. -/
def wireStepImpLift {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs) (A B : PForm) (w l r : Nat) {M : Nat}
    (hM : 1 ≤ M) (hA : A.formSize ≤ M) (hB : B.formSize ≤ M)
    (hw : ∃ j, ∃ hj : j < defs.length, w = base + j ∧
      defs[j]'hj = (PForm.var l).imp (PForm.var r))
    (iA iB : Nat) (hiA : iA < b.steps.length) (hiB : iB < b.steps.length)
    (hgA : b.lines.getD iA pformLang.botForm = A.iff (PForm.var l))
    (hgB : b.lines.getD iB pformLang.botForm = B.iff (PForm.var r)) :
    PWIdx base defs b ((A.imp B).iff (PForm.var w)) (wireStepConst * M) :=
  let σC : Nat → PForm := fun v =>
    if v = 0 then A else if v = 1 then B else if v = 2 then PForm.var l else PForm.var r
  withR (wirePushSchema2 b wireIffCongrImp σC hM (formSize_ite4 hA hB hM hM)
      wireIffCongrImp_le iA iB hiA hiB hgA hgB) fun bC hltC holdC hgC hszC =>
  withR (wirePushHyp bC ((PForm.var w).iff ((PForm.var l).imp (PForm.var r))) (mem_pefExtHyps_imp hw))
      fun bH hltH holdH hgH hszH =>
  let σS : Nat → PForm := fun v => if v = 0 then PForm.var w else (PForm.var l).imp (PForm.var r)
  withR (wirePushSchema1 bH wireIffSymm σS le1_3
      (formSize_ite2 le1_3 (formSize_var_imp_le_three l r)) wireIffSymm_le
      (bH.steps.length - 1) (sub_one_lt_of_lt hltH) hgH) fun bS hltS holdS hgS hszS =>
  let σT : Nat → PForm := fun v =>
    if v = 0 then A.imp B else if v = 1 then (PForm.var l).imp (PForm.var r) else PForm.var w
  have hM3 := Nat.le_trans hM (Nat.le_mul_of_pos_left M le1_3)
  have hiC1 := step_mono_lt hltH holdH (sub_one_lt_of_lt hltC)
  have hiC2 := step_mono_lt hltS holdS hiC1.1
  withR (wirePushSchema2 bS wireIffTrans σT (three_mul_pos hM)
      (formSize_ite3 (formSize_imp_le_3M hM hA hB) (formSize_imp_vars_le_3M hM) hM3) wireIffTrans_le
      (bC.steps.length - 1) (bS.steps.length - 1) hiC2.1 (sub_one_lt_of_lt hltS)
      (hiC2.2.trans (hiC1.2.trans hgC)) hgS) fun bT hltT holdT hgT hszT =>
  ⟨(bT, bT.steps.length - 1),
    Nat.le_of_lt (lt_trans4 hltC hltH hltS hltT),
    fun k hk =>
      have hk1 := Nat.lt_trans hk hltC; have hk2 := Nat.lt_trans hk1 hltH; have hk3 := Nat.lt_trans hk2 hltS
      (holdT k hk3).trans ((holdS k hk2).trans ((holdH k hk1).trans (holdC k hk))),
    sub_one_lt_of_lt hltT, hgT,
    le_add_chain4 hszC hszH hszS hszT (wireStepImpLift_bound M hM)⟩

/-- Push reflexivity `(var w) ↔ (var w)` onto `b`. -/
def wirePushIffRefl {hyps : List PForm} (b : GFB hyps) (w : Nat) :
    WIdx hyps b ((PForm.var w).iff (PForm.var w)) wireSchemaMaxSize :=
  let r := wirePushSchema0 b wireIffRefl (fun _ => PForm.var w) le1_1
    (fun _ => le1_1) wireIffRefl_le
  ⟨(r.1, r.1.steps.length - 1), Nat.le_of_lt r.2.1, r.2.2.1, wireRes_lastLt r,
    r.2.2.2.1, le_add_of_le r.2.2.2.2 (Nat.mul_one wireSchemaMaxSize).le⟩

private theorem wireBotToVarIff_bound :
    11 + 2 * wireSchemaMaxSize * 1 ≤ wireNodeConst := by decide

/-- Derive `⊥ ↔ var w` from an extension definition `w ↔ ⊥`. -/
def wireBotToVarIff {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs) (w : Nat)
    (hw : ∃ j, ∃ hj : j < defs.length, w = base + j ∧ defs[j]'hj = PForm.bot) :
    PWIdx base defs b (PForm.bot.iff (PForm.var w)) wireNodeConst :=
  withR (wirePushHyp b ((PForm.var w).iff PForm.bot) (mem_pefExtHyps_bot hw)) fun bH hltH holdH hgH hszH =>
  let σS : Nat → PForm := fun v => if v = 0 then PForm.var w else PForm.bot
  withR (wirePushSchema1 bH wireIffSymm σS le1_1
      (formSize_ite2 le1_1 le1_1) wireIffSymm_le
      (bH.steps.length - 1) (sub_one_lt_of_lt hltH) hgH) fun bS hltS holdS hgS hszS =>
  ⟨(bS, bS.steps.length - 1), Nat.le_of_lt (Nat.lt_trans hltH hltS),
    fun k hk => (holdS k (Nat.lt_trans hk hltH)).trans (holdH k hk),
    sub_one_lt_of_lt hltS, hgS, le_add_chain2 hszH hszS wireBotToVarIff_bound⟩

private theorem proveEqBotStep_bound :
    11 + 11 + 2 * wireSchemaMaxSize * 1 + 3 * wireSchemaMaxSize * 1 ≤ 5 * wireSchemaMaxSize + 22 := by omega

private def proveEqBotStep {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs) (w₁ w₂ : Nat)
    (hw₁ : ∃ j, ∃ hj : j < defs.length, w₁ = base + j ∧ defs[j]'hj = PForm.bot)
    (hw₂ : ∃ j, ∃ hj : j < defs.length, w₂ = base + j ∧ defs[j]'hj = PForm.bot) :
    PWIdx base defs b ((PForm.var w₁).iff (PForm.var w₂)) (5 * wireSchemaMaxSize + 22) :=
  withR (wirePushHyp b ((PForm.var w₁).iff PForm.bot) (mem_pefExtHyps_bot hw₁)) fun b1 hlt1 hold1 hg1 hsz1 =>
  withR (wirePushHyp b1 ((PForm.var w₂).iff PForm.bot) (mem_pefExtHyps_bot hw₂)) fun b2 hlt2 hold2 hg2 hsz2 =>
  let σS : Nat → PForm := fun v => if v = 0 then PForm.var w₂ else PForm.bot
  withR (wirePushSchema1 b2 wireIffSymm σS le1_1
      (formSize_ite2 le1_1 le1_1) wireIffSymm_le
      (b2.steps.length - 1) (sub_one_lt_of_lt hlt2) hg2) fun b3 hlt3 hold3 hg3 hsz3 =>
  let σT : Nat → PForm := fun v =>
    if v = 0 then PForm.var w₁ else if v = 1 then PForm.bot else PForm.var w₂
  have m1a := step_mono_lt hlt2 hold2 (sub_one_lt_of_lt hlt1)
  have m1b := step_mono_lt hlt3 hold3 m1a.1
  withR (wirePushSchema2 b3 wireIffTrans σT le1_1
      (formSize_ite3 le1_1 le1_1 le1_1) wireIffTrans_le
      (b1.steps.length - 1) (b3.steps.length - 1) m1b.1 (sub_one_lt_of_lt hlt3)
      (m1b.2.trans (m1a.2.trans hg1)) hg3) fun b4 hlt4 hold4 hg4 hsz4 =>
  ⟨(b4, b4.steps.length - 1),
    Nat.le_of_lt (Nat.lt_trans hlt1 (Nat.lt_trans hlt2 (Nat.lt_trans hlt3 hlt4))),
    fun k hk =>
      (hold4 k (Nat.lt_trans (Nat.lt_trans (Nat.lt_trans hk hlt1) hlt2) hlt3)).trans
        ((hold3 k (Nat.lt_trans (Nat.lt_trans hk hlt1) hlt2)).trans
          ((hold2 k (Nat.lt_trans hk hlt1)).trans (hold1 k hk))),
    sub_one_lt_of_lt hlt4, hg4, le_add_chain4 hsz1 hsz2 hsz3 hsz4 proveEqBotStep_bound⟩

private theorem proveGuardedBotStep_bound {G : PForm} (hG : G.formSize ≤ 3) :
    (5 * wireSchemaMaxSize + 22) + (3 * 11 + 2 * G.formSize + 4) ≤ wireNodeConst := by
  dsimp only [wireNodeConst]; omega

private def proveGuardedBotStep {base : Nat} {defs : List PForm}
    (G : PForm) (hG : G.formSize ≤ 3)
    (b : PEFBuilder base defs) (w₁ w₂ : Nat)
    (hw₁ : ∃ j, ∃ hj : j < defs.length, w₁ = base + j ∧ defs[j]'hj = PForm.bot)
    (hw₂ : ∃ j, ∃ hj : j < defs.length, w₂ = base + j ∧ defs[j]'hj = PForm.bot) :
    PWIdx base defs b (G.imp ((PForm.var w₁).iff (PForm.var w₂))) wireNodeConst :=
  withW (proveEqBotStep b w₁ w₂ hw₁ hw₂) fun b1 i1 hle1 hold1 hlt1 hg1 hsz1 =>
  withR (wireLiftG b1 G ((PForm.var w₁).iff (PForm.var w₂)) i1 hlt1 hg1) fun b5 hlt5 hold5 hg5 hsz5 =>
  ⟨(b5, b5.steps.length - 1), Nat.le_trans hle1 (Nat.le_of_lt hlt5),
    fun k hk => (hold5 k (Nat.lt_of_lt_of_le hk hle1)).trans (hold1 k hk),
    sub_one_lt_of_lt hlt5, hg5, le_add_chain2 hsz1 hsz5 (proveGuardedBotStep_bound hG)⟩

private theorem proveGuardedImpCombine_s12_bound {gSz : Nat} (hG : gSz ≤ 3) :
    3 * wireSchemaMaxSize * 3 + 15 + (3 * 15 + 2 * gSz + 4) ≤ 3 * wireSchemaMaxSize * 3 + 70 := by omega
private theorem proveGuardedImpCombine_s3_bound {gSz : Nat} (hG : gSz ≤ 3) :
    15 + 2 * wireSchemaMaxSize * 3 + (3 * 15 + 2 * gSz + 4) ≤ 2 * wireSchemaMaxSize * 3 + 70 := by omega
private theorem proveGuardedImpCombine_total_bound (nL nR : Nat) :
    nL + nR + (3 * wireSchemaMaxSize * 3 + 70) + (2 * wireSchemaMaxSize * 3 + 70) +
      (3 * wireSchemaMaxSize * 3 + 3 * wireSchemaMaxSize * 3) ≤ wireNodeConst + nL + nR := by
  have h : (3 * wireSchemaMaxSize * 3 + 70) + (2 * wireSchemaMaxSize * 3 + 70) +
      3 * wireSchemaMaxSize * 3 + 3 * wireSchemaMaxSize * 3 ≤ wireNodeConst := by decide
  omega

private def proveGuardedImpCombine_s12 {base : Nat} {defs : List PForm}
    (G : PForm) (hG : G.formSize ≤ 3) (bR : PEFBuilder base defs)
    (w₁ l₁ r₁ l₂ r₂ iL iR : Nat)
    (hm1 : (PForm.var w₁).iff ((PForm.var l₁).imp (PForm.var r₁)) ∈ pefExtHyps base defs)
    (hiL : iL < bR.steps.length) (hiR : iR < bR.steps.length)
    (hgL : bR.lines.getD iL pformLang.botForm = G.imp ((PForm.var l₁).iff (PForm.var l₂)))
    (hgR : bR.lines.getD iR pformLang.botForm = G.imp ((PForm.var r₁).iff (PForm.var r₂))) :
    { res : PEFBuilder base defs × Nat × Nat //
      bR.steps.length ≤ res.1.steps.length ∧
      (∀ k < bR.steps.length, res.1.lines.getD k pformLang.botForm = bR.lines.getD k pformLang.botForm) ∧
      res.2.1 < res.1.steps.length ∧ res.2.2 < res.1.steps.length ∧
      res.1.lines.getD res.2.1 pformLang.botForm =
        G.imp (((PForm.var l₁).imp (PForm.var r₁)).iff ((PForm.var l₂).imp (PForm.var r₂))) ∧
      res.1.lines.getD res.2.2 pformLang.botForm =
        G.imp ((PForm.var w₁).iff ((PForm.var l₁).imp (PForm.var r₁))) ∧
      res.1.linesSize ≤ bR.linesSize + (3 * wireSchemaMaxSize * 3 + 70) } :=
  -- Step 1: guarded imp congruence -> G → ((l₁→r₁) ↔ (l₂→r₂))
  let σC : Nat → PForm := fun v =>
    if v = 0 then G else if v = 1 then PForm.var l₁ else if v = 2 then PForm.var r₁
    else if v = 3 then PForm.var l₂ else PForm.var r₂
  withR (wirePushSchema2 bR wireGuardedCongrImp σC le1_3
      (formSize_ite5 hG le1_3 le1_3 le1_3 le1_3) wireGuardedCongrImp_le
      iL iR hiL hiR hgL hgR) fun bC hltC holdC hgC hszC =>
  -- Step 2: hyp w₁ ↔ (l₁→r₁) and lift under G
  withR (wirePushHyp bC ((PForm.var w₁).iff ((PForm.var l₁).imp (PForm.var r₁))) hm1)
      fun bH1 hltH1 holdH1 hgH1 hszH1 =>
  withR (wireLiftG bH1 G ((PForm.var w₁).iff ((PForm.var l₁).imp (PForm.var r₁)))
      (bH1.steps.length - 1) (sub_one_lt_of_lt hltH1) hgH1) fun bL1 hltL1 holdL1 hgL1 hszL1 =>
  have mCa := step_mono_lt hltH1 holdH1 (sub_one_lt_of_lt hltC)
  have mCb := step_mono_lt hltL1 holdL1 mCa.1
  ⟨(bL1, bC.steps.length - 1, bL1.steps.length - 1),
    Nat.le_of_lt (Nat.lt_trans hltC (Nat.lt_trans hltH1 hltL1)),
    fun k hk =>
      have hk1 := Nat.lt_trans hk hltC; have hk2 := Nat.lt_trans hk1 hltH1
      (holdL1 k hk2).trans ((holdH1 k hk1).trans (holdC k hk)),
    mCb.1, sub_one_lt_of_lt hltL1, mCb.2.trans (mCa.2.trans hgC), hgL1,
    le_add_chain3 hszC hszH1 hszL1 (proveGuardedImpCombine_s12_bound hG)⟩

private def proveGuardedImpCombine_s3 {base : Nat} {defs : List PForm}
    (G : PForm) (hG : G.formSize ≤ 3) (b1 : PEFBuilder base defs) (w₂ l₂ r₂ : Nat)
    (hm2 : (PForm.var w₂).iff ((PForm.var l₂).imp (PForm.var r₂)) ∈ pefExtHyps base defs) :
    PWIdx base defs b1
      (G.imp (((PForm.var l₂).imp (PForm.var r₂)).iff (PForm.var w₂)))
      (2 * wireSchemaMaxSize * 3 + 70) :=
  -- Step 3: hyp w₂ ↔ (l₂→r₂), symm, lift under G
  withR (wirePushHyp b1 ((PForm.var w₂).iff ((PForm.var l₂).imp (PForm.var r₂))) hm2)
      fun bH2 hltH2 holdH2 hgH2 hszH2 =>
  let σS : Nat → PForm := fun v => if v = 0 then PForm.var w₂ else (PForm.var l₂).imp (PForm.var r₂)
  withR (wirePushSchema1 bH2 wireIffSymm σS le1_3
      (formSize_ite2 le1_3 (formSize_var_imp_le_three l₂ r₂)) wireIffSymm_le
      (bH2.steps.length - 1) (sub_one_lt_of_lt hltH2) hgH2) fun bS2 hltS2 holdS2 hgS2 hszS2 =>
  withR (wireLiftG bS2 G (((PForm.var l₂).imp (PForm.var r₂)).iff (PForm.var w₂))
      (bS2.steps.length - 1) (sub_one_lt_of_lt hltS2) hgS2) fun bL2 hltL2 holdL2 hgL2 hszL2 =>
  ⟨(bL2, bL2.steps.length - 1),
    Nat.le_of_lt (Nat.lt_trans hltH2 (Nat.lt_trans hltS2 hltL2)),
    fun k hk =>
      have hk1 := Nat.lt_trans hk hltH2; have hk2 := Nat.lt_trans hk1 hltS2
      (holdL2 k hk2).trans ((holdS2 k hk1).trans (holdH2 k hk)),
    sub_one_lt_of_lt hltL2, hgL2,
    le_add_chain3 (hszH2 : bH2.linesSize ≤ b1.linesSize + 15) hszS2 hszL2 (proveGuardedImpCombine_s3_bound hG)⟩

private def proveGuardedImpCombine_s45 {base : Nat} {defs : List PForm}
    (G : PForm) (hG : G.formSize ≤ 3) (b2 : PEFBuilder base defs)
    (w₁ w₂ l₁ r₁ l₂ r₂ iC iL1 iL2 : Nat)
    (hiC : iC < b2.steps.length) (hiL1 : iL1 < b2.steps.length) (hiL2 : iL2 < b2.steps.length)
    (hgC : b2.lines.getD iC pformLang.botForm =
      G.imp (((PForm.var l₁).imp (PForm.var r₁)).iff ((PForm.var l₂).imp (PForm.var r₂))))
    (hgL1 : b2.lines.getD iL1 pformLang.botForm =
      G.imp ((PForm.var w₁).iff ((PForm.var l₁).imp (PForm.var r₁))))
    (hgL2 : b2.lines.getD iL2 pformLang.botForm =
      G.imp (((PForm.var l₂).imp (PForm.var r₂)).iff (PForm.var w₂))) :
    PWIdx base defs b2 (G.imp ((PForm.var w₁).iff (PForm.var w₂)))
      (3 * wireSchemaMaxSize * 3 + 3 * wireSchemaMaxSize * 3) :=
  -- Step 4: guarded transitivity: w₁ ↔ (l₁→r₁) ↔ (l₂→r₂)
  let σT1 : Nat → PForm := fun v =>
    if v = 0 then G else if v = 1 then PForm.var w₁
    else if v = 2 then (PForm.var l₁).imp (PForm.var r₁) else (PForm.var l₂).imp (PForm.var r₂)
  withR (wirePushSchema2 b2 wireGuardedTrans σT1 le1_3
      (formSize_ite4 hG le1_3 (formSize_var_imp_le_three l₁ r₁) (formSize_var_imp_le_three l₂ r₂))
      wireGuardedTrans_le iL1 iC hiL1 hiC hgL1 hgC) fun bT1 hltT1 holdT1 hgT1 hszT1 =>
  -- Step 5: guarded transitivity: w₁ ↔ (l₂→r₂) ↔ w₂
  let σT2 : Nat → PForm := fun v =>
    if v = 0 then G else if v = 1 then PForm.var w₁
    else if v = 2 then (PForm.var l₂).imp (PForm.var r₂) else PForm.var w₂
  have mL2 := step_mono_lt hltT1 holdT1 hiL2
  withR (wirePushSchema2 bT1 wireGuardedTrans σT2 le1_3
      (formSize_ite4 hG le1_3 (formSize_var_imp_le_three l₂ r₂) le1_3)
      wireGuardedTrans_le (bT1.steps.length - 1) iL2 (sub_one_lt_of_lt hltT1) mL2.1
      hgT1 (mL2.2.trans hgL2)) fun bT2 hltT2 holdT2 hgT2 hszT2 =>
  ⟨(bT2, bT2.steps.length - 1), Nat.le_of_lt (Nat.lt_trans hltT1 hltT2),
    fun k hk => (holdT2 k (Nat.lt_trans hk hltT1)).trans (holdT1 k hk),
    sub_one_lt_of_lt hltT2, hgT2, le_add_chain2 hszT1 hszT2 (Nat.le_refl _)⟩

private def proveGuardedImpCombine {base : Nat} {defs : List PForm}
    (G : PForm) (hG : G.formSize ≤ 3) (b : PEFBuilder base defs)
    (w₁ w₂ l₁ r₁ l₂ r₂ : Nat) {nL nR : Nat}
    (hw₁ : ∃ j, ∃ hj : j < defs.length, w₁ = base + j ∧
      defs[j]'hj = (PForm.var l₁).imp (PForm.var r₁))
    (hw₂ : ∃ j, ∃ hj : j < defs.length, w₂ = base + j ∧
      defs[j]'hj = (PForm.var l₂).imp (PForm.var r₂))
    (resL : PWIdx base defs b (G.imp ((PForm.var l₁).iff (PForm.var l₂))) nL)
    (resR : PWIdx base defs resL.1.1 (G.imp ((PForm.var r₁).iff (PForm.var r₂))) nR) :
    PWIdx base defs b (G.imp ((PForm.var w₁).iff (PForm.var w₂)))
      (wireNodeConst + nL + nR) :=
  withW resR fun bR iR hleR holdR hltR hgR hszR =>
  have hiL_bR : resL.1.2 < bR.steps.length := Nat.lt_of_lt_of_le resL.2.2.2.1 hleR
  have hgL_bR : bR.lines.getD resL.1.2 pformLang.botForm = G.imp ((PForm.var l₁).iff (PForm.var l₂)) :=
    (holdR resL.1.2 resL.2.2.2.1).trans resL.2.2.2.2.1
  withSub (proveGuardedImpCombine_s12 G hG bR w₁ l₁ r₁ l₂ r₂ resL.1.2 iR
      (mem_pefExtHyps_imp hw₁) hiL_bR hltR hgL_bR hgR) fun ⟨b12, iC, iL1⟩ h12 =>
  withW (proveGuardedImpCombine_s3 G hG b12 w₂ l₂ r₂ (mem_pefExtHyps_imp hw₂))
      fun b3 iL2 hle3 hold3 hlt3 hg3 hsz3 =>
  have mC := step_mono_old hle3 hold3 h12.2.2.1
  have mL1 := step_mono_old hle3 hold3 h12.2.2.2.1
  withW (proveGuardedImpCombine_s45 G hG b3 w₁ w₂ l₁ r₁ l₂ r₂ iC iL1 iL2
      mC.1 mL1.1 hlt3 (mC.2.trans h12.2.2.2.2.1) (mL1.2.trans h12.2.2.2.2.2.1) hg3)
      fun b45 i45 hle45 hold45 hlt45 hg45 hsz45 =>
  ⟨(b45, i45), Nat.le_trans resL.2.1 (le_trans4 hleR h12.1 hle3 hle45),
    fun k hk =>
      have hkL := Nat.lt_of_lt_of_le hk resL.2.1; have hkR := Nat.lt_of_lt_of_le hkL hleR
      have hk12 := Nat.lt_of_lt_of_le hkR h12.1; have hk3 := Nat.lt_of_lt_of_le hk12 hle3
      (hold45 k hk3).trans ((hold3 k hk12).trans ((h12.2.1 k hkR).trans
        ((holdR k hkL).trans (resL.2.2.1 k hk)))),
    hlt45, hg45,
    le_add_chain5 resL.2.2.2.2.2 hszR h12.2.2.2.2.2.2 hsz3 hsz45 (proveGuardedImpCombine_total_bound nL nR)⟩

private theorem wireSchema1_le_wireNode : wireSchemaMaxSize * 1 ≤ wireNodeConst * 1 := by decide
private theorem wireBot_le_wireNode : 5 * wireSchemaMaxSize + 22 ≤ wireNodeConst * 1 := by decide
private theorem wireImp_mul_add (a b : Nat) :
    wireNodeConst + wireNodeConst * a + wireNodeConst * b = wireNodeConst * (1 + a + b) := by
  simp only [Nat.mul_add, Nat.mul_one]

private def proveGuardedWireCongr {base : Nat} {defs : List PForm}
    (G : PForm) (hG : G.formSize ≤ 3) (env₁ env₂ : Nat → Nat)
    (b : PEFBuilder base defs)
    (varEqIdx : Nat → Nat) :
    (φ : PForm) → (t₁ t₂ : WireTree) →
    t₁.Matches base defs env₁ φ →
    t₂.Matches base defs env₂ φ →
    (∀ v, φ.occursIn v = true →
      varEqIdx v < b.steps.length ∧
      b.lines.getD (varEqIdx v) pformLang.botForm =
        G.imp ((PForm.var (env₁ v)).iff (PForm.var (env₂ v)))) →
    PWIdx base defs b
      (G.imp ((PForm.var t₁.root).iff (PForm.var t₂.root)))
      (wireNodeConst * φ.formSize)
  | .var v, .var _ w₁, .var _ w₂, hm₁, hm₂, hveq =>
      have hidx := hveq v (by simp [PForm.occursIn])
      ⟨(b, varEqIdx v), Nat.le_refl _, fun _ _ => rfl, hidx.1,
        by rw [WireTree.root, WireTree.root, hm₁.2, hm₂.2]; exact hidx.2,
        Nat.le_add_right _ _⟩
  | .var _, .bot _, _, hm₁, _, _ | .var _, .imp _ _ _, _, hm₁, _, _ => False.elim hm₁
  | .var _, .var _ _, .bot _, _, hm₂, _ | .var _, .var _ _, .imp _ _ _, _, hm₂, _ => False.elim hm₂
  | .bot, .bot w₁, .bot w₂, hm₁, hm₂, _ => by
      simpa only [PForm.formSize, Nat.mul_one, WireTree.root] using
        proveGuardedBotStep G hG b w₁ w₂ hm₁ hm₂
  | .bot, .var _ _, _, hm₁, _, _ | .bot, .imp _ _ _, _, hm₁, _, _ => False.elim hm₁
  | .bot, .bot _, .var _ _, _, hm₂, _ | .bot, .bot _, .imp _ _ _, _, hm₂, _ => False.elim hm₂
  | .imp α β, .imp w₁ l₁ r₁, .imp w₂ l₂ r₂, hm₁, hm₂, hveq =>
      let resL := proveGuardedWireCongr G hG env₁ env₂ b varEqIdx α l₁ l₂ hm₁.2.1 hm₂.2.1
        (fun v hv => hveq v (by simp only [PForm.occursIn, hv, Bool.true_or]))
      have hveqR : ∀ v, β.occursIn v = true →
          varEqIdx v < resL.1.1.steps.length ∧
          resL.1.1.lines.getD (varEqIdx v) pformLang.botForm =
            G.imp ((PForm.var (env₁ v)).iff (PForm.var (env₂ v))) := fun v hv => by
        have h := hveq v (by simp only [PForm.occursIn, hv, Bool.or_true])
        exact ⟨Nat.lt_of_lt_of_le h.1 resL.2.1, (resL.2.2.1 _ h.1).trans h.2⟩
      let resR := proveGuardedWireCongr G hG env₁ env₂ resL.1.1 varEqIdx β r₁ r₂ hm₁.2.2 hm₂.2.2 hveqR
      let comb := proveGuardedImpCombine G hG b w₁ w₂ l₁.root r₁.root l₂.root r₂.root hm₁.1 hm₂.1 resL resR
      ⟨comb.1, comb.2.1, comb.2.2.1, comb.2.2.2.1, comb.2.2.2.2.1, by
        simp only [PForm.formSize, ← wireImp_mul_add]; exact comb.2.2.2.2.2⟩
  | .imp _ _, .var _ _, _, hm₁, _, _ | .imp _ _, .bot _, _, hm₁, _, _ => False.elim hm₁
  | .imp _ _, .imp _ _ _, .var _ _, _, hm₂, _ | .imp _ _, .imp _ _ _, .bot _, _, hm₂, _ => False.elim hm₂
termination_by structural φ _ _ _ _ _ => φ

private theorem proveEqImpCombine_bound (nL nR : Nat) :
    nL + nR + wireStepConst * 1 + 15 + 3 * wireSchemaMaxSize * 3 ≤ wireNodeConst + nL + nR := by
  have hC : wireStepConst * 1 + 15 + 3 * wireSchemaMaxSize * 3 ≤ wireNodeConst := by decide
  omega

private def proveEqImpCombine {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs) (w₁ w₂ l₁ r₁ l₂ r₂ : Nat) {nL nR : Nat}
    (hw₁ : ∃ j, ∃ hj : j < defs.length, w₁ = base + j ∧
      defs[j]'hj = (PForm.var l₁).imp (PForm.var r₁))
    (hw₂ : ∃ j, ∃ hj : j < defs.length, w₂ = base + j ∧
      defs[j]'hj = (PForm.var l₂).imp (PForm.var r₂))
    (resL : PWIdx base defs b ((PForm.var l₁).iff (PForm.var l₂)) nL)
    (resR : PWIdx base defs resL.1.1 ((PForm.var r₁).iff (PForm.var r₂)) nR) :
    PWIdx base defs b ((PForm.var w₁).iff (PForm.var w₂)) (wireNodeConst + nL + nR) :=
  withW resR fun bR iR hleR holdR hltR hgR hszR =>
  have mL := step_mono_old hleR holdR resL.2.2.2.1
  withW (wireStepImpLift bR (PForm.var l₁) (PForm.var r₁) w₂ l₂ r₂
      le1_1 le1_1 le1_1 hw₂ resL.1.2 iR mL.1 hltR
      (mL.2.trans resL.2.2.2.2.1) hgR) fun bS iS hleS holdS hltS hgS hszS =>
  withR (wirePushHyp bS ((PForm.var w₁).iff ((PForm.var l₁).imp (PForm.var r₁)))
      (mem_pefExtHyps_imp hw₁)) fun bH hltH holdH hgH hszH =>
  have mSL := step_mono_lt hltH holdH hltS
  let σT : Nat → PForm := fun v =>
    if v = 0 then PForm.var w₁ else if v = 1 then (PForm.var l₁).imp (PForm.var r₁) else PForm.var w₂
  withR (wirePushSchema2 bH wireIffTrans σT le1_3
      (formSize_ite3 le1_3 (formSize_var_imp_le_three l₁ r₁) le1_3) wireIffTrans_le
      (bH.steps.length - 1) iS (sub_one_lt_of_lt hltH) mSL.1 hgH (mSL.2.trans hgS))
      fun bT hltT holdT hgT hszT =>
  have hszH' : bH.linesSize ≤ bS.linesSize + 15 := hszH
  ⟨(bT, bT.steps.length - 1),
    le_trans4 resL.2.1 hleR hleS (Nat.le_of_lt (Nat.lt_trans hltH hltT)),
    fun k hk =>
      have k1 := Nat.lt_of_lt_of_le hk resL.2.1; have k2 := Nat.lt_of_lt_of_le k1 hleR
      have k3 := Nat.lt_of_lt_of_le k2 hleS; have k4 := Nat.lt_trans k3 hltH
      (holdT k k4).trans ((holdH k k3).trans ((holdS k k2).trans ((holdR k k1).trans (resL.2.2.1 k hk)))),
    sub_one_lt_of_lt hltT, hgT,
    le_add_chain5 resL.2.2.2.2.2 hszR hszS hszH' hszT (proveEqImpCombine_bound nL nR)⟩

private def proveWireEq {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : PEFBuilder base defs) :
    (φ : PForm) → (t₁ t₂ : WireTree) →
    t₁.Matches base defs env φ →
    t₂.Matches base defs env φ →
    PWIdx base defs b ((PForm.var t₁.root).iff (PForm.var t₂.root))
      (wireNodeConst * φ.formSize)
  | .var v, .var _ w₁, .var _ w₂, hm₁, hm₂ =>
      have hw : w₁ = w₂ := hm₁.2.trans hm₂.2.symm
      let r := wirePushSchema0 b wireIffRefl (fun _ => PForm.var w₁) le1_1
        (fun _ => le1_1) wireIffRefl_le
      ⟨(r.1, r.1.steps.length - 1), Nat.le_of_lt r.2.1, r.2.2.1, sub_one_lt_of_lt r.2.1,
        by rw [WireTree.root, WireTree.root, ← hw]; exact r.2.2.2.1,
        le_add_of_le r.2.2.2.2 wireSchema1_le_wireNode⟩
  | .var _, .bot _, _, hm₁, _ | .var _, .imp _ _ _, _, hm₁, _ => False.elim hm₁
  | .var _, .var _ _, .bot _, _, hm₂ | .var _, .var _ _, .imp _ _ _, _, hm₂ => False.elim hm₂
  | .bot, .bot w₁, .bot w₂, hm₁, hm₂ =>
      let r := proveEqBotStep b w₁ w₂ hm₁ hm₂
      ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1,
        le_add_of_le r.2.2.2.2.2 wireBot_le_wireNode⟩
  | .bot, .var _ _, _, hm₁, _ | .bot, .imp _ _ _, _, hm₁, _ => False.elim hm₁
  | .bot, .bot _, .var _ _, _, hm₂ | .bot, .bot _, .imp _ _ _, _, hm₂ => False.elim hm₂
  | .imp α β, .imp w₁ l₁ r₁, .imp w₂ l₂ r₂, hm₁, hm₂ =>
      let resL := proveWireEq env b α l₁ l₂ hm₁.2.1 hm₂.2.1
      let resR := proveWireEq env resL.1.1 β r₁ r₂ hm₁.2.2 hm₂.2.2
      let comb := proveEqImpCombine b w₁ w₂ l₁.root r₁.root l₂.root r₂.root hm₁.1 hm₂.1 resL resR
      ⟨comb.1, comb.2.1, comb.2.2.1, comb.2.2.2.1, comb.2.2.2.2.1, by
        simp only [PForm.formSize, ← wireImp_mul_add]; exact comb.2.2.2.2.2⟩
  | .imp _ _, .var _ _, _, hm₁, _ | .imp _ _, .bot _, _, hm₁, _ => False.elim hm₁
  | .imp _ _, .imp _ _ _, .var _ _, _, hm₂ | .imp _ _, .imp _ _ _, .bot _, _, hm₂ => False.elim hm₂
termination_by structural φ _ _ _ _ => φ

private def proveSubstWireEquiv {base : Nat} {defs : List PForm}
    (bEnv aEnv : Nat → Nat) (σ : Nat → PForm) (subTree : Nat → WireTree)
    (b : PEFBuilder base defs) :
    (A : PForm) → (tA tSub : WireTree) →
    tA.Matches base defs bEnv A →
    tSub.Matches base defs aEnv (A.subst σ) →
    (∀ v, A.occursIn v = true →
      (subTree v).root = bEnv v ∧ (subTree v).Matches base defs aEnv (σ v)) →
    PWIdx base defs b ((PForm.var tA.root).iff (PForm.var tSub.root))
      (wireNodeConst * (A.subst σ).formSize)
  | .var v, .var _ wA, tSub, hmA, hmSub, hsub =>
      have hv := hsub v (by simp [PForm.occursIn])
      have hw : wA = (subTree v).root := hmA.2.trans hv.1.symm
      let res := proveWireEq aEnv b (σ v) (subTree v) tSub hv.2 hmSub
      ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, by rw [WireTree.root, hw]; exact res.2.2.2.2.1,
        res.2.2.2.2.2⟩
  | .var _, .bot _, _, hmA, _, _ | .var _, .imp _ _ _, _, hmA, _, _ => False.elim hmA
  | .bot, .bot w₁, .bot w₂, hm₁, hm₂, _ =>
      let r := proveEqBotStep b w₁ w₂ hm₁ hm₂
      ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1,
        le_add_of_le r.2.2.2.2.2 wireBot_le_wireNode⟩
  | .bot, .var _ _, _, hm₁, _, _ | .bot, .imp _ _ _, _, hm₁, _, _ => False.elim hm₁
  | .bot, .bot _, .var _ _, _, hm₂, _ | .bot, .bot _, .imp _ _ _, _, hm₂, _ => False.elim hm₂
  | .imp α β, .imp w₁ l₁ r₁, .imp w₂ l₂ r₂, hm₁, hm₂, hsub =>
      let resL := proveSubstWireEquiv bEnv aEnv σ subTree b α l₁ l₂ hm₁.2.1 hm₂.2.1
        (fun v hv => hsub v (by simp only [PForm.occursIn, hv, Bool.true_or]))
      let resR := proveSubstWireEquiv bEnv aEnv σ subTree resL.1.1 β r₁ r₂ hm₁.2.2 hm₂.2.2
        (fun v hv => hsub v (by simp only [PForm.occursIn, hv, Bool.or_true]))
      let comb := proveEqImpCombine b w₁ w₂ l₁.root r₁.root l₂.root r₂.root hm₁.1 hm₂.1 resL resR
      ⟨comb.1, comb.2.1, comb.2.2.1, comb.2.2.2.1, comb.2.2.2.2.1, by
        simp only [PForm.subst, PForm.formSize, ← wireImp_mul_add]; exact comb.2.2.2.2.2⟩
  | .imp _ _, .var _ _, _, hm₁, _, _ | .imp _ _, .bot _, _, hm₁, _, _ => False.elim hm₁
  | .imp _ _, .imp _ _ _, .var _ _, _, hm₂, _ | .imp _ _, .imp _ _ _, .bot _, _, hm₂, _ => False.elim hm₂
termination_by structural A _ _ _ _ _ => A

private theorem unrollImpCombine_bound (α β : PForm) (nL nR : Nat) :
    nL + nR + 3 * wireSchemaMaxSize * (α.imp β).formSize + 15 +
      3 * wireSchemaMaxSize * ((α.imp β).formSize + 3) ≤
      wireNodeConst * (α.imp β).formSize + nL + nR := by
  have hα := PForm.formSize_pos α; have hβ := PForm.formSize_pos β
  have hMge3 : 3 ≤ (α.imp β).formSize := by simp only [PForm.formSize]; omega
  have h3le : 3 * wireSchemaMaxSize * 3 ≤ 3 * wireSchemaMaxSize * (α.imp β).formSize :=
    Nat.mul_le_mul_left _ hMge3
  have hadd : 3 * wireSchemaMaxSize * ((α.imp β).formSize + 3) =
      3 * wireSchemaMaxSize * (α.imp β).formSize + 3 * wireSchemaMaxSize * 3 := Nat.mul_add _ _ _
  have hmul : 3 * wireSchemaMaxSize * (α.imp β).formSize +
      3 * wireSchemaMaxSize * ((α.imp β).formSize + 3) + 15 ≤
      wireNodeConst * (α.imp β).formSize := by
    dsimp only [wireNodeConst]; rw [Nat.add_mul, hadd]
    have h9' : 9 * (wireSchemaMaxSize * (α.imp β).formSize) ≤
        36 * (wireSchemaMaxSize * (α.imp β).formSize) := Nat.mul_le_mul_right _ (by decide)
    simp only [Nat.mul_assoc] at h3le h9' ⊢; omega
  omega

private theorem unroll_σC_l (α β : PForm) {v : Nat} : (PForm.var v).formSize ≤ (α.imp β).formSize :=
  PForm.formSize_pos _
private theorem unroll_σC_α (α β : PForm) : α.formSize ≤ (α.imp β).formSize := by
  simp only [PForm.formSize]; omega
private theorem unroll_σC_β (α β : PForm) : β.formSize ≤ (α.imp β).formSize := by
  simp only [PForm.formSize]; omega
private theorem unroll_σT_var (α β : PForm) {v : Nat} :
    (PForm.var v).formSize ≤ (α.imp β).formSize + 3 := by simp only [PForm.formSize]; omega
private theorem unroll_σT_imp (α β : PForm) {l r : Nat} :
    ((PForm.var l).imp (PForm.var r)).formSize ≤ (α.imp β).formSize + 3 := by
  simp only [PForm.formSize]; omega

private def unrollImpCombine {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs) (w l r : Nat) (α β : PForm) {nL nR : Nat}
    (hw : ∃ j, ∃ hj : j < defs.length, w = base + j ∧
      defs[j]'hj = (PForm.var l).imp (PForm.var r))
    (resL : PWIdx base defs b ((PForm.var l).iff α) nL)
    (resR : PWIdx base defs resL.1.1 ((PForm.var r).iff β) nR) :
    PWIdx base defs b ((PForm.var w).iff (α.imp β))
      (wireNodeConst * (α.imp β).formSize + nL + nR) :=
  withW resR fun bR iR hleR holdR hltR hgR hszR =>
  have hiL_bR : resL.1.2 < bR.steps.length := Nat.lt_of_lt_of_le resL.2.2.2.1 hleR
  have hgL_bR : bR.lines.getD resL.1.2 pformLang.botForm = (PForm.var l).iff α :=
    (holdR resL.1.2 resL.2.2.2.1).trans resL.2.2.2.2.1
  let M := (α.imp β).formSize
  have hMpos : 1 ≤ M := PForm.formSize_pos _
  let σC : Nat → PForm := fun v =>
    if v = 0 then PForm.var l else if v = 1 then PForm.var r else if v = 2 then α else β
  withR (wirePushSchema2 bR wireIffCongrImp σC hMpos
      (formSize_ite4 (unroll_σC_l α β) (unroll_σC_l α β) (unroll_σC_α α β) (unroll_σC_β α β))
      wireIffCongrImp_le resL.1.2 iR hiL_bR hltR hgL_bR hgR) fun bC hltC holdC hgC hszC =>
  withR (wirePushHyp bC ((PForm.var w).iff ((PForm.var l).imp (PForm.var r))) (mem_pefExtHyps_imp hw))
      fun bH hltH holdH hgH hszH =>
  let σT : Nat → PForm := fun v =>
    if v = 0 then PForm.var w else if v = 1 then (PForm.var l).imp (PForm.var r) else α.imp β
  have mC := step_mono_lt hltH holdH (sub_one_lt_of_lt hltC)
  withR (wirePushSchema2 bH wireIffTrans σT (add_three_pos hMpos)
      (formSize_ite3 (unroll_σT_var α β) (unroll_σT_imp α β) (Nat.le_add_right M 3)) wireIffTrans_le
      (bH.steps.length - 1) (bC.steps.length - 1) (sub_one_lt_of_lt hltH) mC.1
      hgH (mC.2.trans hgC)) fun bT hltT holdT hgT hszT =>
  ⟨(bT, bT.steps.length - 1),
    Nat.le_trans resL.2.1 (Nat.le_trans hleR (Nat.le_of_lt (Nat.lt_trans hltC (Nat.lt_trans hltH hltT)))),
    fun k hk =>
      have hkL := Nat.lt_of_lt_of_le hk resL.2.1; have hkR := Nat.lt_of_lt_of_le hkL hleR
      have hkC := Nat.lt_trans hkR hltC; have hkH := Nat.lt_trans hkC hltH
      (holdT k hkH).trans ((holdH k hkC).trans ((holdC k hkR).trans ((holdR k hkL).trans (resL.2.2.1 k hk)))),
    sub_one_lt_of_lt hltT, hgT,
    le_add_chain5 resL.2.2.2.2.2 hszR hszC hszH hszT (unrollImpCombine_bound α β nL nR)⟩

/-- Unroll a wire tree matching `φ` under base variable wires into `(var t.root) ↔ φ`. -/
def unrollWireToFormula {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : PEFBuilder base defs) :
    (φ : PForm) → (t : WireTree) →
    t.Matches base defs env φ →
    (∀ v, φ.occursIn v = true →
      (PForm.var (env v)).iff (PForm.var v) ∈ pefExtHyps base defs) →
    PWIdx base defs b ((PForm.var t.root).iff φ)
      (wireNodeConst * φ.formSize * φ.formSize)
  | .var v, .var _ w, hm, hvar =>
      have hm' : (PForm.var w).iff (PForm.var v) ∈ pefExtHyps base defs := by
        rw [hm.2]; exact hvar v (by simp [PForm.occursIn])
      let r := wirePushHyp b ((PForm.var w).iff (PForm.var v)) hm'
      ⟨(r.1, r.1.steps.length - 1), Nat.le_of_lt r.2.1, r.2.2.1, by dsimp only; have := r.2.1; omega,
        r.2.2.2.1, by
          dsimp only
          have h : r.1.linesSize ≤ b.linesSize + 11 := r.2.2.2.2
          exact le_add_of_le h (by dsimp only [PForm.formSize, wireNodeConst]; omega)⟩
  | .var _, .bot _, hm, _ | .var _, .imp _ _ _, hm, _ => False.elim hm
  | .bot, .bot w, hm, _ =>
      have hm' : (PForm.var w).iff PForm.bot ∈ pefExtHyps base defs := by
        rcases hm with ⟨j, hj, rfl, hdef⟩
        rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj
      let r := wirePushHyp b ((PForm.var w).iff PForm.bot) hm'
      ⟨(r.1, r.1.steps.length - 1), Nat.le_of_lt r.2.1, r.2.2.1, by dsimp only; have := r.2.1; omega,
        r.2.2.2.1, by
          dsimp only
          have h : r.1.linesSize ≤ b.linesSize + 11 := r.2.2.2.2
          exact le_add_of_le h (by dsimp only [PForm.formSize, wireNodeConst]; omega)⟩
  | .bot, .var _ _, hm, _ | .bot, .imp _ _ _, hm, _ => False.elim hm
  | .imp α β, .imp w l r, hm, hvar =>
      let resL := unrollWireToFormula env b α l hm.2.1
        (fun v hv => hvar v (by simp only [PForm.occursIn, hv, Bool.true_or]))
      let resR := unrollWireToFormula env resL.1.1 β r hm.2.2
        (fun v hv => hvar v (by simp only [PForm.occursIn, hv, Bool.or_true]))
      let comb := unrollImpCombine b w l.root r.root α β hm.1 resL resR
      ⟨comb.1, comb.2.1, comb.2.2.1, comb.2.2.2.1, comb.2.2.2.2.1, by
        have hα := PForm.formSize_pos α
        have hβ := PForm.formSize_pos β
        have hsq : α.formSize * α.formSize + β.formSize * β.formSize + (1 + α.formSize + β.formSize) ≤
            (1 + α.formSize + β.formSize) * (1 + α.formSize + β.formSize) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        have hmul : wireNodeConst * (1 + α.formSize + β.formSize) +
            wireNodeConst * α.formSize * α.formSize + wireNodeConst * β.formSize * β.formSize ≤
            wireNodeConst * (1 + α.formSize + β.formSize) * (1 + α.formSize + β.formSize) := by
          rw [Nat.mul_assoc wireNodeConst α.formSize, Nat.mul_assoc wireNodeConst β.formSize,
            Nat.mul_assoc wireNodeConst (1 + α.formSize + β.formSize),
            ← Nat.mul_add, ← Nat.mul_add]
          exact Nat.mul_le_mul_left wireNodeConst (by omega)
        exact le_add_of_le comb.2.2.2.2.2 (by simp only [PForm.formSize]; exact hmul)⟩
  | .imp _ _, .var _ _, hm, _ | .imp _ _, .bot _, hm, _ => False.elim hm
termination_by structural φ _ _ _ => φ

/-! ### Wire-Level Axiom, Modus Ponens, and Substitution Derivers -/

/-- Per-line budget multiplier for wire-level Hilbert axiom, MP, and substitution steps. -/
def wireAxConst : Nat :=
  wireNodeConst * 20

private theorem wireDeriveK_bound (φ ψ : PForm) :
    (5 + wireNodeConst * φ.formSize + wireSchemaMaxSize + wireNodeConst * 1 +
      wireSchemaMaxSize + wireNodeConst * 3) + (2 * wireSchemaMaxSize + 1) * 5 ≤
      wireAxConst * (φ.imp (ψ.imp φ)).formSize := by
  have hφ := PForm.formSize_pos φ
  have hψ := PForm.formSize_pos ψ
  have hge : φ.formSize + 5 ≤ 20 * (φ.imp (ψ.imp φ)).formSize := by
    simp only [PForm.formSize]; omega
  have hm1 : wireNodeConst * (φ.formSize + 5) ≤ wireAxConst * (φ.imp (ψ.imp φ)).formSize := by
    dsimp only [wireAxConst]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left wireNodeConst hge
  have hm2 : 5 + wireSchemaMaxSize + wireSchemaMaxSize + (2 * wireSchemaMaxSize + 1) * 5 ≤
      wireNodeConst := by
    dsimp only [wireNodeConst]; omega
  rw [Nat.mul_add] at hm1; omega

private theorem wireDeriveS_bound (φ ψ χ : PForm) :
    (13 + wireSchemaMaxSize + wireSchemaMaxSize + wireSchemaMaxSize +
      wireNodeConst * φ.formSize + wireNodeConst * φ.formSize) +
    (wireNodeConst * ψ.formSize + wireNodeConst * χ.formSize +
      wireNodeConst * 1 + wireNodeConst * 3 +
      wireNodeConst * 1 + wireNodeConst * 1) +
    (wireNodeConst * 3 + wireNodeConst * 7 + (2 * wireSchemaMaxSize + 1) * 13) ≤
    wireAxConst * ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize := by
  have hφ := PForm.formSize_pos φ
  have hψ := PForm.formSize_pos ψ
  have hχ := PForm.formSize_pos χ
  have hsz : 2 * φ.formSize + ψ.formSize + χ.formSize + 17 ≤
      20 * ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize := by
    simp only [PForm.formSize]; omega
  have hm1 : wireNodeConst * (2 * φ.formSize + ψ.formSize + χ.formSize + 17) ≤
      wireAxConst * ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize := by
    dsimp only [wireAxConst]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left wireNodeConst hsz
  have hm2 : 13 + 3 * wireSchemaMaxSize + (2 * wireSchemaMaxSize + 1) * 13 ≤ wireNodeConst := by
    dsimp only [wireNodeConst]; omega
  simp only [Nat.mul_add, Nat.mul_one] at hm1
  have h2φ : wireNodeConst * (2 * φ.formSize) =
      wireNodeConst * φ.formSize + wireNodeConst * φ.formSize := by
    rw [Nat.two_mul, Nat.mul_add]
  rw [h2φ] at hm1; omega

private theorem wireDeriveDN_bound (φ : PForm) :
    (7 + wireSchemaMaxSize + wireNodeConst + wireNodeConst + wireNodeConst * φ.formSize) +
    (wireNodeConst * 1 + wireNodeConst * 3 + wireNodeConst * 5 + (2 * wireSchemaMaxSize + 1) * 7) ≤
    wireAxConst * (φ.neg.neg.imp φ).formSize := by
  have hφ := PForm.formSize_pos φ
  have hsz : φ.formSize + 12 ≤ 20 * (φ.neg.neg.imp φ).formSize := by
    simp only [PForm.neg, PForm.formSize]; omega
  have hm1 : wireNodeConst * (φ.formSize + 12) ≤ wireAxConst * (φ.neg.neg.imp φ).formSize := by
    dsimp only [wireAxConst]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left wireNodeConst hsz
  have hm2 : 7 + wireSchemaMaxSize + (2 * wireSchemaMaxSize + 1) * 7 ≤ wireNodeConst := by
    dsimp only [wireNodeConst]; omega
  simp only [Nat.mul_add, Nat.mul_one] at hm1; omega

private theorem wireDeriveMP_bound (α β : PForm) :
    (15 + (2 * wireSchemaMaxSize + 1) * 3 + wireNodeConst * α.formSize +
      (2 * wireSchemaMaxSize + 1) * 1 + 1 + wireNodeConst * β.formSize) +
    (2 * wireSchemaMaxSize + 1) * 1 ≤ wireAxConst * (α.imp β).formSize := by
  have hm1 : wireNodeConst * (1 + α.formSize + β.formSize) ≤ wireAxConst * (α.imp β).formSize := by
    dsimp only [wireAxConst, PForm.formSize]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left wireNodeConst (by omega)
  have hm2 : 15 + (2 * wireSchemaMaxSize + 1) * 3 + (2 * wireSchemaMaxSize + 1) * 1 + 1 +
      (2 * wireSchemaMaxSize + 1) * 1 ≤ wireNodeConst := by
    dsimp only [wireNodeConst]; omega
  simp only [Nat.mul_add, Nat.mul_one] at hm1; omega

private theorem wireDeriveSubst_bound (A : PForm) (σ : Nat → PForm) :
    wireNodeConst * (A.subst σ).formSize + (2 * wireSchemaMaxSize + 1) * 1 ≤
      wireAxConst * (A.subst σ).formSize := by
  have hpos := PForm.formSize_pos (A.subst σ)
  have hm1 : wireNodeConst * ((A.subst σ).formSize + 1) ≤ wireAxConst * (A.subst σ).formSize := by
    dsimp only [wireAxConst]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left wireNodeConst (by omega)
  have hm2 : (2 * wireSchemaMaxSize + 1) * 1 ≤ wireNodeConst := by
    dsimp only [wireNodeConst]; omega
  rw [Nat.mul_add, Nat.mul_one] at hm1; omega

private def wireDeriveK {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : PEFBuilder base defs) (φ ψ : PForm) (t : WireTree)
    (hm : t.Matches base defs env (φ.imp (ψ.imp φ))) :
    PWIdx base defs b (PForm.var t.root)
      (wireAxConst * (φ.imp (ψ.imp φ)).formSize) :=
  match t, hm with
  | .var _ _, hm | .bot _, hm => False.elim hm
  | .imp _ _ (.var _ _), hm | .imp _ _ (.bot _), hm => False.elim hm.2.2
  | .imp wK tφ1 (.imp wIn tψ tφ2), hm =>
      let a1 := tφ1.root; let b1 := tψ.root; let a2 := tφ2.root
      withR (wirePushAxK b (PForm.var a1) (PForm.var b1)) fun b0 hlt0 hold0 hg0 hsz0 =>
      withW (proveWireEq env b0 φ tφ1 tφ2 hm.2.1 hm.2.2.2.2) fun b1' iEq hle1 hold1 hlt1 hg1 hsz1 =>
      withW (wirePushIffRefl b1' b1) fun b2 iRb hle2 hold2 hlt2 hg2 hsz2 =>
      have hEq1 := step_mono_old hle2 hold2 hlt1
      withW (wireStepImpLift b2 (PForm.var b1) (PForm.var a1) wIn b1 a2
          le1_1 le1_1 le1_1 hm.2.2.1
          iRb iEq hlt2 hEq1.1 hg2 (hEq1.2.trans hg1)) fun b3 iIn hle3 hold3 hlt3 hg3 hsz3 =>
      withW (wirePushIffRefl b3 a1) fun b4 iRa hle4 hold4 hlt4 hg4 hsz4 =>
      have hIn1 := step_mono_old hle4 hold4 hlt3
      withW (wireStepImpLift b4 (PForm.var a1) ((PForm.var b1).imp (PForm.var a1))
          wK a1 wIn le1_3 le1_3 (formSize_var_imp_le_three b1 a1) hm.1
          iRa iIn hlt4 hIn1.1 hg4 (hIn1.2.trans hg3)) fun b5 iOut hle5 hold5 hlt5 hg5 hsz5 =>
      have hAx1 := step_mono_old hle1 hold1 (sub_one_lt_of_lt hlt0)
      have hAx2 := step_mono_old hle2 hold2 hAx1.1; have hAx3 := step_mono_old hle3 hold3 hAx2.1
      have hAx4 := step_mono_old hle4 hold4 hAx3.1; have hAx5 := step_mono_old hle5 hold5 hAx4.1
      have hgAx := hAx5.2.trans (hAx4.2.trans (hAx3.2.trans (hAx2.2.trans (hAx1.2.trans hg0))))
      withW (wireApplyIffMP b5 ((PForm.var a1).imp ((PForm.var b1).imp (PForm.var a1)))
          (PForm.var wK) le1_5 (formSize_K_ax_le_five a1 b1) le1_5
          iOut (b0.steps.length - 1) hlt5 hAx5.1 hg5 hgAx) fun b6 iFin hle6 hold6 hlt6 hg6 hsz6 =>
      have hsz0' : b0.linesSize ≤ b.linesSize + 5 := hsz0
      ⟨(b6, iFin), le_trans3 (Nat.le_of_lt hlt0) (le_trans3 hle1 hle2 hle3) (le_trans3 hle4 hle5 hle6),
        fun _ hk =>
          have h1 := step_mono_lt hlt0 hold0 hk; have h2 := step_mono_old hle1 hold1 h1.1
          have h3 := step_mono_old hle2 hold2 h2.1; have h4 := step_mono_old hle3 hold3 h3.1
          have h5 := step_mono_old hle4 hold4 h4.1; have h6 := step_mono_old hle5 hold5 h5.1
          have h7 := step_mono_old hle6 hold6 h6.1
          h7.2.trans (h6.2.trans (h5.2.trans (h4.2.trans (h3.2.trans (h2.2.trans h1.2))))),
        hlt6, hg6,
        le_add_chain2
          (le_add_chain6 hsz0' hsz1 hsz2 hsz3 hsz4 hsz5
            (by dsimp only [wireNodeConst, wireStepConst]; omega))
          hsz6 (wireDeriveK_bound φ ψ)⟩

private def wireDeriveS_eqs {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : PEFBuilder base defs)
    (φ ψ χ : PForm) (tφ1 tφ2 tφ3 tψ1 tψ2 tχ1 tχ2 : WireTree)
    (hφ1 : tφ1.Matches base defs env φ) (hφ2 : tφ2.Matches base defs env φ)
    (hφ3 : tφ3.Matches base defs env φ) (hψ1 : tψ1.Matches base defs env ψ)
    (hψ2 : tψ2.Matches base defs env ψ) (hχ1 : tχ1.Matches base defs env χ)
    (hχ2 : tχ2.Matches base defs env χ) :
    { r : PEFBuilder base defs × Nat × Nat × Nat × Nat //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ k < b.steps.length, r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
      r.2.1 < r.1.steps.length ∧ r.2.2.1 < r.1.steps.length ∧
      r.2.2.2.1 < r.1.steps.length ∧ r.2.2.2.2 < r.1.steps.length ∧
      r.1.lines.getD r.2.1 pformLang.botForm = (PForm.var tφ1.root).iff (PForm.var tφ2.root) ∧
      r.1.lines.getD r.2.2.1 pformLang.botForm = (PForm.var tφ1.root).iff (PForm.var tφ3.root) ∧
      r.1.lines.getD r.2.2.2.1 pformLang.botForm = (PForm.var tψ1.root).iff (PForm.var tψ2.root) ∧
      r.1.lines.getD r.2.2.2.2 pformLang.botForm = (PForm.var tχ1.root).iff (PForm.var tχ2.root) ∧
      r.1.linesSize ≤ b.linesSize +
        (wireNodeConst * φ.formSize + wireNodeConst * φ.formSize +
          wireNodeConst * ψ.formSize + wireNodeConst * χ.formSize) } :=
  withW (proveWireEq env b φ tφ1 tφ2 hφ1 hφ2) fun b1 i1 hle1 hold1 hlt1 hg1 hsz1 =>
  withW (proveWireEq env b1 φ tφ1 tφ3 hφ1 hφ3) fun b2 i2 hle2 hold2 hlt2 hg2 hsz2 =>
  withW (proveWireEq env b2 ψ tψ1 tψ2 hψ1 hψ2) fun b3 i3 hle3 hold3 hlt3 hg3 hsz3 =>
  withW (proveWireEq env b3 χ tχ1 tχ2 hχ1 hχ2) fun b4 i4 hle4 hold4 hlt4 hg4 hsz4 =>
  have m1a := step_mono_old hle2 hold2 hlt1; have m1b := step_mono_old hle3 hold3 m1a.1
  have m1c := step_mono_old hle4 hold4 m1b.1; have m2a := step_mono_old hle3 hold3 hlt2
  have m2b := step_mono_old hle4 hold4 m2a.1; have m3a := step_mono_old hle4 hold4 hlt3
  ⟨(b4, i1, i2, i3, i4), le_trans4 hle1 hle2 hle3 hle4,
    fun _ hk =>
      have k1 := step_mono_old hle1 hold1 hk; have k2 := step_mono_old hle2 hold2 k1.1
      have k3 := step_mono_old hle3 hold3 k2.1; have k4 := step_mono_old hle4 hold4 k3.1
      k4.2.trans (k3.2.trans (k2.2.trans k1.2)),
    m1c.1, m2b.1, m3a.1, hlt4,
    m1c.2.trans (m1b.2.trans (m1a.2.trans hg1)), m2b.2.trans (m2a.2.trans hg2),
    m3a.2.trans hg3, hg4, le_add_chain4 hsz1 hsz2 hsz3 hsz4 (Nat.le_refl _)⟩

private def wireDeriveS_lhs {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs) (a1 b1 c1 wBC wABC : Nat)
    (hwBC : ∃ j, ∃ hj : j < defs.length, wBC = base + j ∧
      defs[j]'hj = (PForm.var b1).imp (PForm.var c1))
    (hwABC : ∃ j, ∃ hj : j < defs.length, wABC = base + j ∧
      defs[j]'hj = (PForm.var a1).imp (PForm.var wBC)) :
    PWIdx base defs b
      (((PForm.var a1).imp ((PForm.var b1).imp (PForm.var c1))).iff (PForm.var wABC))
      (3 * wireSchemaMaxSize + wireNodeConst * 4) :=
  withW (wirePushIffRefl b a1) fun b1' iRa hle1 hold1 hlt1 hg1 hsz1 =>
  withW (wirePushIffRefl b1' b1) fun b2 iRb hle2 hold2 hlt2 hg2 hsz2 =>
  withW (wirePushIffRefl b2 c1) fun b3 iRc hle3 hold3 hlt3 hg3 hsz3 =>
  have mRb := step_mono_old hle3 hold3 hlt2
  withW (wireStepImpLift b3 (PForm.var b1) (PForm.var c1) wBC b1 c1
      le1_1 le1_1 le1_1 hwBC
      iRb iRc mRb.1 hlt3 (mRb.2.trans hg2) hg3) fun b4 iBC hle4 hold4 hlt4 hg4 hsz4 =>
  have mRa1 := step_mono_old hle2 hold2 hlt1
  have mRa2 := step_mono_old hle3 hold3 mRa1.1; have mRa3 := step_mono_old hle4 hold4 mRa2.1
  withW (wireStepImpLift b4 (PForm.var a1) ((PForm.var b1).imp (PForm.var c1))
      wABC a1 wBC le1_3 le1_3 (formSize_var_imp_le_three b1 c1) hwABC iRa iBC mRa3.1 hlt4
      (mRa3.2.trans (mRa2.2.trans (mRa1.2.trans hg1))) hg4) fun b5 iABC hle5 hold5 hlt5 hg5 hsz5 =>
  ⟨(b5, iABC), Nat.le_trans hle1 (le_trans4 hle2 hle3 hle4 hle5),
    fun _ hk =>
      have k1 := step_mono_old hle1 hold1 hk; have k2 := step_mono_old hle2 hold2 k1.1
      have k3 := step_mono_old hle3 hold3 k2.1; have k4 := step_mono_old hle4 hold4 k3.1
      (hold5 _ k4.1).trans (k4.2.trans (k3.2.trans (k2.2.trans k1.2))),
    hlt5, hg5, le_add_chain5 hsz1 hsz2 hsz3 hsz4 hsz5 (by decide)⟩

private def wireDeriveS_rhs {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs) (a1 b1 c1 a2 b2 a3 c2 wAB wAC wABAC : Nat)
    (hwAB : ∃ j, ∃ hj : j < defs.length, wAB = base + j ∧
      defs[j]'hj = (PForm.var a2).imp (PForm.var b2))
    (hwAC : ∃ j, ∃ hj : j < defs.length, wAC = base + j ∧
      defs[j]'hj = (PForm.var a3).imp (PForm.var c2))
    (hwABAC : ∃ j, ∃ hj : j < defs.length, wABAC = base + j ∧
      defs[j]'hj = (PForm.var wAB).imp (PForm.var wAC))
    (iEφ2 iEφ3 iEψ2 iEχ2 : Nat)
    (h1 : iEφ2 < b.steps.length) (h2 : iEφ3 < b.steps.length)
    (h3 : iEψ2 < b.steps.length) (h4 : iEχ2 < b.steps.length)
    (g1 : b.lines.getD iEφ2 pformLang.botForm = (PForm.var a1).iff (PForm.var a2))
    (g2 : b.lines.getD iEφ3 pformLang.botForm = (PForm.var a1).iff (PForm.var a3))
    (g3 : b.lines.getD iEψ2 pformLang.botForm = (PForm.var b1).iff (PForm.var b2))
    (g4 : b.lines.getD iEχ2 pformLang.botForm = (PForm.var c1).iff (PForm.var c2)) :
    PWIdx base defs b
      ((((PForm.var a1).imp (PForm.var b1)).imp ((PForm.var a1).imp (PForm.var c1))).iff
        (PForm.var wABAC)) (wireNodeConst * 5) :=
  withW (wireStepImpLift b (PForm.var a1) (PForm.var b1) wAB a2 b2
      le1_1 le1_1 le1_1 hwAB iEφ2 iEψ2 h1 h3 g1 g3)
      fun b1' iAB hle1 hold1 hlt1 hg1 hsz1 =>
  have m2 := step_mono_old hle1 hold1 h2; have m4 := step_mono_old hle1 hold1 h4
  withW (wireStepImpLift b1' (PForm.var a1) (PForm.var c1) wAC a3 c2
      le1_1 le1_1 le1_1 hwAC iEφ3 iEχ2 m2.1 m4.1
      (m2.2.trans g2) (m4.2.trans g4)) fun b2' iAC hle2 hold2 hlt2 hg2 hsz2 =>
  have mAB := step_mono_old hle2 hold2 hlt1
  withW (wireStepImpLift b2' ((PForm.var a1).imp (PForm.var b1)) ((PForm.var a1).imp (PForm.var c1))
      wABAC wAB wAC le1_3 (formSize_var_imp_le_three a1 b1)
      (formSize_var_imp_le_three a1 c1) hwABAC iAB iAC mAB.1 hlt2
      (mAB.2.trans hg1) hg2) fun b3 iOut hle3 hold3 hlt3 hg3 hsz3 =>
  ⟨(b3, iOut), Nat.le_trans hle1 (Nat.le_trans hle2 hle3),
    fun _ hk =>
      have k1 := step_mono_old hle1 hold1 hk; have k2 := step_mono_old hle2 hold2 k1.1
      have k3 := step_mono_old hle3 hold3 k2.1
      k3.2.trans (k2.2.trans k1.2),
    hlt3, hg3, le_add_chain3 hsz1 hsz2 hsz3 (by decide)⟩

private theorem wireDeriveS_total_bound (φ ψ χ : PForm) :
    13 + (wireNodeConst * φ.formSize + wireNodeConst * φ.formSize +
        wireNodeConst * ψ.formSize + wireNodeConst * χ.formSize) +
      (3 * wireSchemaMaxSize + wireNodeConst * 4) +
      wireNodeConst * 5 + wireStepConst * 7 + (2 * wireSchemaMaxSize + 1) * 13 ≤
    wireAxConst * ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize := by
  have h := wireDeriveS_bound φ ψ χ
  have hw : wireStepConst ≤ wireNodeConst := by dsimp only [wireNodeConst, wireStepConst]; omega
  omega

private def wireDeriveS {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : PEFBuilder base defs) (φ ψ χ : PForm) (t : WireTree)
    (hm : t.Matches base defs env ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))) :
    PWIdx base defs b (PForm.var t.root)
      (wireAxConst * ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize) :=
  match t, hm with
  | .var _ _, hm | .bot _, hm => False.elim hm
  | .imp _ (.var _ _) _, hm | .imp _ (.bot _) _, hm => False.elim hm.2.1
  | .imp _ (.imp _ _ (.var _ _)) _, hm | .imp _ (.imp _ _ (.bot _)) _, hm => False.elim hm.2.1.2.2
  | .imp _ (.imp _ _ (.imp _ _ _)) (.var _ _), hm
  | .imp _ (.imp _ _ (.imp _ _ _)) (.bot _), hm => False.elim hm.2.2
  | .imp _ (.imp _ _ (.imp _ _ _)) (.imp _ (.var _ _) _), hm
  | .imp _ (.imp _ _ (.imp _ _ _)) (.imp _ (.bot _) _), hm => False.elim hm.2.2.2.1
  | .imp _ (.imp _ _ (.imp _ _ _)) (.imp _ (.imp _ _ _) (.var _ _)), hm
  | .imp _ (.imp _ _ (.imp _ _ _)) (.imp _ (.imp _ _ _) (.bot _)), hm => False.elim hm.2.2.2.2
  | .imp wS (.imp wABC tφ1 (.imp wBC tψ1 tχ1))
      (.imp wABAC (.imp wAB tφ2 tψ2) (.imp wAC tφ3 tχ2)), hm =>
      let a1 := tφ1.root; let b1 := tψ1.root; let c1 := tχ1.root
      withR (wirePushAxS b (PForm.var a1) (PForm.var b1) (PForm.var c1)) fun b0 hlt0 hold0 hg0 hsz0 =>
      withSub (wireDeriveS_eqs env b0 φ ψ χ tφ1 tφ2 tφ3 tψ1 tψ2 tχ1 tχ2
          hm.2.1.2.1 hm.2.2.2.1.2.1 hm.2.2.2.2.2.1
          hm.2.1.2.2.2.1 hm.2.2.2.1.2.2 hm.2.1.2.2.2.2 hm.2.2.2.2.2.2)
          fun ⟨bEq, i1, i2, i3, i4⟩ hEq =>
      withW (wireDeriveS_lhs bEq a1 b1 c1 wBC wABC hm.2.1.2.2.1 hm.2.1.1)
          fun bL iL hleL holdL hltL hgL hszL =>
      have m1 := step_mono_old hleL holdL hEq.2.2.1; have m2 := step_mono_old hleL holdL hEq.2.2.2.1
      have m3 := step_mono_old hleL holdL hEq.2.2.2.2.1; have m4 := step_mono_old hleL holdL hEq.2.2.2.2.2.1
      withW (wireDeriveS_rhs bL a1 b1 c1 tφ2.root tψ2.root tφ3.root tχ2.root
          wAB wAC wABAC hm.2.2.2.1.1 hm.2.2.2.2.1 hm.2.2.1
          i1 i2 i3 i4 m1.1 m2.1 m3.1 m4.1
          (m1.2.trans hEq.2.2.2.2.2.2.1) (m2.2.trans hEq.2.2.2.2.2.2.2.1)
          (m3.2.trans hEq.2.2.2.2.2.2.2.2.1) (m4.2.trans hEq.2.2.2.2.2.2.2.2.2.1))
          fun bR iR hleR holdR hltR hgR hszR =>
      have mL := step_mono_old hleR holdR hltL
      withW (wireStepImpLift bR ((PForm.var a1).imp ((PForm.var b1).imp (PForm.var c1)))
          (((PForm.var a1).imp (PForm.var b1)).imp ((PForm.var a1).imp (PForm.var c1)))
          wS wABC wABAC le1_7 (formSize_imp3_le_seven a1 b1 c1)
          (formSize_mp_concl_le_seven a1 b1 c1) hm.1 iL iR mL.1 hltR (mL.2.trans hgL) hgR)
          fun bOut iOut hleOut holdOut hltOut hgOut hszOut =>
      have hAx0 := sub_one_lt_of_lt hlt0
      have hAx1 : b0.steps.length - 1 < bEq.steps.length := Nat.lt_of_lt_of_le hAx0 hEq.1
      have mAx2 := step_mono_old hleL holdL hAx1; have mAx3 := step_mono_old hleR holdR mAx2.1
      have mAx4 := step_mono_old hleOut holdOut mAx3.1
      have hgAx := mAx4.2.trans (mAx3.2.trans (mAx2.2.trans ((hEq.2.1 _ hAx0).trans hg0)))
      withW (wireApplyIffMP bOut
          (((PForm.var a1).imp ((PForm.var b1).imp (PForm.var c1))).imp
            (((PForm.var a1).imp (PForm.var b1)).imp ((PForm.var a1).imp (PForm.var c1))))
          (PForm.var wS) le1_13 (formSize_S_ax_le_thirteen a1 b1 c1) le1_13
          iOut (b0.steps.length - 1) hltOut mAx4.1 hgOut hgAx)
          fun bFin iFin hleFin holdFin hltFin hgFin hszFin =>
      ⟨(bFin, iFin), Nat.le_trans (Nat.le_of_lt hlt0) (Nat.le_trans hEq.1 (le_trans4 hleL hleR hleOut hleFin)),
        fun k hk =>
          have k0 := step_mono_lt hlt0 hold0 hk
          have k2 := step_mono_old hleL holdL (Nat.lt_of_lt_of_le k0.1 hEq.1)
          have k3 := step_mono_old hleR holdR k2.1; have k4 := step_mono_old hleOut holdOut k3.1
          (holdFin k k4.1).trans (k4.2.trans (k3.2.trans (k2.2.trans ((hEq.2.1 k k0.1).trans k0.2)))),
        hltFin, hgFin,
        le_add_chain6 hsz0 hEq.2.2.2.2.2.2.2.2.2.2 hszL hszR hszOut hszFin
          (wireDeriveS_total_bound φ ψ χ)⟩

private def wireDeriveDN_lift {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs) (a1 a2 wB1 wB2 wN wNN wDN : Nat)
    (hwN : ∃ j, ∃ hj : j < defs.length, wN = base + j ∧
      defs[j]'hj = (PForm.var a1).imp (PForm.var wB1))
    (hwNN : ∃ j, ∃ hj : j < defs.length, wNN = base + j ∧
      defs[j]'hj = (PForm.var wN).imp (PForm.var wB2))
    (hwDN : ∃ j, ∃ hj : j < defs.length, wDN = base + j ∧
      defs[j]'hj = (PForm.var wNN).imp (PForm.var a2))
    (iRa iB1 iB2 iEq : Nat)
    (h1 : iRa < b.steps.length) (h2 : iB1 < b.steps.length)
    (h3 : iB2 < b.steps.length) (h4 : iEq < b.steps.length)
    (g1 : b.lines.getD iRa pformLang.botForm = (PForm.var a1).iff (PForm.var a1))
    (g2 : b.lines.getD iB1 pformLang.botForm = PForm.bot.iff (PForm.var wB1))
    (g3 : b.lines.getD iB2 pformLang.botForm = PForm.bot.iff (PForm.var wB2))
    (g4 : b.lines.getD iEq pformLang.botForm = (PForm.var a1).iff (PForm.var a2)) :
    PWIdx base defs b
      (((PForm.var a1).neg.neg.imp (PForm.var a1)).iff (PForm.var wDN)) (wireNodeConst * 9) :=
  withW (wireStepImpLift b (PForm.var a1) PForm.bot wN a1 wB1
      le1_1 le1_1 le1_1 hwN iRa iB1 h1 h2 g1 g2)
      fun b1 iN hle1 hold1 hlt1 hg1 hsz1 =>
  have mB2 := step_mono_old hle1 hold1 h3
  withW (wireStepImpLift b1 ((PForm.var a1).imp PForm.bot) PForm.bot
      wNN wN wB2 le1_3 (formSize_var_neg_le_three a1) le1_3
      hwNN iN iB2 hlt1 mB2.1 hg1 (mB2.2.trans g3)) fun b2 iNN hle2 hold2 hlt2 hg2 hsz2 =>
  have mEq1 := step_mono_old hle1 hold1 h4; have mEq2 := step_mono_old hle2 hold2 mEq1.1
  withW (wireStepImpLift b2 (PForm.var a1).neg.neg (PForm.var a1)
      wDN wNN a2 le1_5 (formSize_var_neg_neg_le_five a1) le1_5
      hwDN iNN iEq hlt2 mEq2.1 hg2 (mEq2.2.trans (mEq1.2.trans g4)))
      fun b3 iDN hle3 hold3 hlt3 hg3 hsz3 =>
  ⟨(b3, iDN), Nat.le_trans hle1 (Nat.le_trans hle2 hle3),
    fun _ hk =>
      have k1 := step_mono_old hle1 hold1 hk; have k2 := step_mono_old hle2 hold2 k1.1
      have k3 := step_mono_old hle3 hold3 k2.1
      k3.2.trans (k2.2.trans k1.2),
    hlt3, hg3, le_add_chain3 hsz1 hsz2 hsz3 (by decide)⟩

private theorem wireDeriveDN_total_bound (φ : PForm) :
    7 + wireSchemaMaxSize + wireNodeConst + wireNodeConst + wireNodeConst * φ.formSize +
      wireNodeConst * 9 + (2 * wireSchemaMaxSize + 1) * 7 ≤
    wireAxConst * (φ.neg.neg.imp φ).formSize := by
  have h := wireDeriveDN_bound φ; omega

private def wireDeriveDN {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : PEFBuilder base defs) (φ : PForm) (t : WireTree)
    (hm : t.Matches base defs env (φ.neg.neg.imp φ)) :
    PWIdx base defs b (PForm.var t.root)
      (wireAxConst * (φ.neg.neg.imp φ).formSize) :=
  match t, hm with
  | .var _ _, hm | .bot _, hm => False.elim hm
  | .imp _ (.var _ _) _, hm | .imp _ (.bot _) _, hm => False.elim hm.2.1
  | .imp _ (.imp _ (.var _ _) _) _, hm | .imp _ (.imp _ (.bot _) _) _, hm => False.elim hm.2.1.2.1
  | .imp _ (.imp _ (.imp _ _ (.var _ _)) _) _, hm
  | .imp _ (.imp _ (.imp _ _ (.imp _ _ _)) _) _, hm => False.elim hm.2.1.2.1.2.2
  | .imp _ (.imp _ (.imp _ _ (.bot _)) (.var _ _)) _, hm
  | .imp _ (.imp _ (.imp _ _ (.bot _)) (.imp _ _ _)) _, hm => False.elim hm.2.1.2.2
  | .imp wDN (.imp wNN (.imp wN tφ1 (.bot wB1)) (.bot wB2)) tφ2, hm =>
      let a1 := tφ1.root
      withR (wirePushAxDN b (PForm.var a1)) fun b0 hlt0 hold0 hg0 hsz0 =>
      withW (wirePushIffRefl b0 a1) fun bRa iRa hleRa holdRa hltRa hgRa hszRa =>
      withW (wireBotToVarIff bRa wB1 hm.2.1.2.1.2.2) fun bB1 iB1 hleB1 holdB1 hltB1 hgB1 hszB1 =>
      withW (wireBotToVarIff bB1 wB2 hm.2.1.2.2) fun bB2 iB2 hleB2 holdB2 hltB2 hgB2 hszB2 =>
      withW (proveWireEq env bB2 φ tφ1 tφ2 hm.2.1.2.1.2.1 hm.2.2)
          fun bEq iEq hleEq holdEq hltEq hgEq hszEq =>
      have mRa1 := step_mono_old hleB1 holdB1 hltRa
      have mRa2 := step_mono_old hleB2 holdB2 mRa1.1; have mRa3 := step_mono_old hleEq holdEq mRa2.1
      have mB1_1 := step_mono_old hleB2 holdB2 hltB1; have mB1_2 := step_mono_old hleEq holdEq mB1_1.1
      have mB2_1 := step_mono_old hleEq holdEq hltB2
      withW (wireDeriveDN_lift bEq a1 tφ2.root wB1 wB2 wN wNN wDN
          hm.2.1.2.1.1 hm.2.1.1 hm.1 iRa iB1 iB2 iEq mRa3.1 mB1_2.1 mB2_1.1 hltEq
          (mRa3.2.trans (mRa2.2.trans (mRa1.2.trans hgRa)))
          (mB1_2.2.trans (mB1_1.2.trans hgB1))
          (mB2_1.2.trans hgB2) hgEq) fun bDN iDN hleDN holdDN hltDN hgDN hszDN =>
      have mAx1 := step_mono_old hleRa holdRa (sub_one_lt_of_lt hlt0)
      have mAx2 := step_mono_old hleB1 holdB1 mAx1.1; have mAx3 := step_mono_old hleB2 holdB2 mAx2.1
      have mAx4 := step_mono_old hleEq holdEq mAx3.1; have mAx5 := step_mono_old hleDN holdDN mAx4.1
      have hgAx := mAx5.2.trans (mAx4.2.trans (mAx3.2.trans (mAx2.2.trans (mAx1.2.trans hg0))))
      withW (wireApplyIffMP bDN ((PForm.var a1).neg.neg.imp (PForm.var a1))
          (PForm.var wDN) le1_7 (formSize_dn_ax_le_seven a1) le1_7
          iDN (b0.steps.length - 1) hltDN mAx5.1 hgDN hgAx) fun bFin iFin hleFin holdFin hltFin hgFin hszFin =>
      ⟨(bFin, iFin), le_trans3 (Nat.le_of_lt hlt0) (le_trans3 hleRa hleB1 hleB2) (le_trans3 hleEq hleDN hleFin),
        fun _ hk =>
          have k0 := step_mono_lt hlt0 hold0 hk; have k1 := step_mono_old hleRa holdRa k0.1
          have k2 := step_mono_old hleB1 holdB1 k1.1; have k3 := step_mono_old hleB2 holdB2 k2.1
          have k4 := step_mono_old hleEq holdEq k3.1; have k5 := step_mono_old hleDN holdDN k4.1
          (holdFin _ k5.1).trans (k5.2.trans (k4.2.trans (k3.2.trans (k2.2.trans (k1.2.trans k0.2))))),
        hltFin, hgFin,
        le_add_chain7 hsz0 hszRa hszB1 hszB2 hszEq hszDN hszFin (wireDeriveDN_total_bound φ)⟩

private def wireDeriveMP {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : PEFBuilder base defs) (α β : PForm) (tImp tAnt tConcl : WireTree)
    (hmImp : tImp.Matches base defs env (α.imp β))
    (hmAnt : tAnt.Matches base defs env α)
    (hmConcl : tConcl.Matches base defs env β)
    (iImp iAnt : Nat) (hiImp : iImp < b.steps.length) (hiAnt : iAnt < b.steps.length)
    (hgImp : b.lines.getD iImp pformLang.botForm = PForm.var tImp.root)
    (hgAnt : b.lines.getD iAnt pformLang.botForm = PForm.var tAnt.root) :
    PWIdx base defs b (PForm.var tConcl.root)
      (wireAxConst * (α.imp β).formSize) :=
  match tImp, hmImp, hgImp with
  | .var _ _, hmImp, _ | .bot _, hmImp, _ => False.elim hmImp
  | .imp w tA tB, hmImp, hgImp =>
      withR (wirePushHyp b ((PForm.var w).iff ((PForm.var tA.root).imp (PForm.var tB.root)))
          (mem_pefExtHyps_imp hmImp.1)) fun bH hltH holdH hgH hszH =>
      have mImp1 := step_mono_lt hltH holdH hiImp
      withW (wireApplyIffMP bH (PForm.var w) ((PForm.var tA.root).imp (PForm.var tB.root))
          le1_3 le1_3 (formSize_var_imp_le_three tA.root tB.root)
          (bH.steps.length - 1) iImp (sub_one_lt_of_lt hltH) mImp1.1
          hgH (mImp1.2.trans hgImp)) fun bU iU hleU holdU hltU hgU hszU =>
      withW (proveWireEq env bU α tAnt tA hmAnt hmImp.2.1)
          fun bEqA iEqA hleEqA holdEqA hltEqA hgEqA hszEqA =>
      have mAnt1 := step_mono_lt hltH holdH hiAnt
      have mAnt2 := step_mono_old hleU holdU mAnt1.1
      have mAnt3 := step_mono_old hleEqA holdEqA mAnt2.1
      withW (wireApplyIffMP bEqA (PForm.var tAnt.root) (PForm.var tA.root)
          le1_1 le1_1 le1_1 iEqA iAnt hltEqA mAnt3.1
          hgEqA (mAnt3.2.trans (mAnt2.2.trans (mAnt1.2.trans hgAnt))))
          fun bA iA hleA holdA hltA hgA hszA =>
      have mU1 := step_mono_old hleEqA holdEqA hltU; have mU2 := step_mono_old hleA holdA mU1.1
      withR (wirePushMP bA iU iA mU2.1 hltA (mU2.2.trans (mU1.2.trans hgU)) hgA)
          fun bB hltB holdB hgB hszB =>
      withW (proveWireEq env bB β tB tConcl hmImp.2.2 hmConcl)
          fun bEqB iEqB hleEqB holdEqB hltEqB hgEqB hszEqB =>
      have mB1 := step_mono_old hleEqB holdEqB (sub_one_lt_of_lt hltB)
      withW (wireApplyIffMP bEqB (PForm.var tB.root) (PForm.var tConcl.root)
          le1_1 le1_1 le1_1
          iEqB (bB.steps.length - 1) hltEqB mB1.1 hgEqB (mB1.2.trans hgB))
          fun bFin iFin hleFin holdFin hltFin hgFin hszFin =>
      ⟨(bFin, iFin),
        le_trans3 (Nat.le_of_lt hltH) (le_trans3 hleU hleEqA hleA) (le_trans3 (Nat.le_of_lt hltB) hleEqB hleFin),
        fun _ hk =>
          have k0 := step_mono_lt hltH holdH hk; have k1 := step_mono_old hleU holdU k0.1
          have k2 := step_mono_old hleEqA holdEqA k1.1; have k3 := step_mono_old hleA holdA k2.1
          have k4 := step_mono_lt hltB holdB k3.1; have k5 := step_mono_old hleEqB holdEqB k4.1
          (holdFin _ k5.1).trans (k5.2.trans (k4.2.trans (k3.2.trans (k2.2.trans (k1.2.trans k0.2))))),
        hltFin, hgFin,
        le_add_chain7 hszH hszU hszEqA hszA hszB hszEqB hszFin (wireDeriveMP_bound α β)⟩

private def wireDeriveSubst {base : Nat} {defs : List PForm}
    (bEnv aEnv : Nat → Nat) (σ : Nat → PForm) (subTree : Nat → WireTree)
    (b : PEFBuilder base defs)
    (A : PForm) (tA tSub : WireTree)
    (hmA : tA.Matches base defs bEnv A)
    (hmSub : tSub.Matches base defs aEnv (A.subst σ))
    (hsub : ∀ v, A.occursIn v = true →
      (subTree v).root = bEnv v ∧ (subTree v).Matches base defs aEnv (σ v))
    (iPrem : Nat) (hiPrem : iPrem < b.steps.length)
    (hgPrem : b.lines.getD iPrem pformLang.botForm = PForm.var tA.root) :
    PWIdx base defs b (PForm.var tSub.root)
      (wireAxConst * (A.subst σ).formSize) :=
  withW (proveSubstWireEquiv bEnv aEnv σ subTree b A tA tSub hmA hmSub hsub)
      fun bEq iEq hleEq holdEq hltEq hgEq hszEq =>
  have mP := step_mono_old hleEq holdEq hiPrem
  withW (wireApplyIffMP bEq (PForm.var tA.root) (PForm.var tSub.root)
      le1_1 le1_1 le1_1 iEq iPrem hltEq mP.1 hgEq (mP.2.trans hgPrem))
      fun bFin iFin hleFin holdFin hltFin hgFin hszFin =>
  ⟨(bFin, iFin), Nat.le_trans hleEq hleFin,
    fun k hk => (holdFin k (Nat.lt_of_lt_of_le hk hleEq)).trans (holdEq k hk),
    hltFin, hgFin, le_add_chain2 hszEq hszFin (wireDeriveSubst_bound A σ)⟩

/-! ### Variable Collection and `SF` Run Indexing Lemmas -/

private def pformVars : PForm → List Nat
  | .var v => [v]
  | .bot => []
  | .imp α β => pformVars α ++ pformVars β

private theorem pformVars_length_le (φ : PForm) : (pformVars φ).length ≤ φ.formSize := by
  induction φ with
  | var _ => exact Nat.le_refl 1
  | bot => exact Nat.zero_le 1
  | imp α β ih₁ ih₂ => simp only [pformVars, List.length_append, PForm.formSize]; omega

private theorem mem_pformVars_of_occursIn {φ : PForm} {v : Nat} (h : φ.occursIn v = true) :
    v ∈ pformVars φ := by
  induction φ with
  | var w =>
      have hw : v = w := of_decide_eq_true h
      subst hw; exact List.mem_singleton_self _
  | bot => cases h
  | imp α β ih₁ ih₂ =>
      simp only [PForm.occursIn, Bool.or_eq_true] at h
      simp only [pformVars, List.mem_append]
      rcases h with h1 | h2
      · exact Or.inl (ih₁ h1)
      · exact Or.inr (ih₂ h2)

private def collectLinesVars (xs : List PForm) : List Nat :=
  xs.flatMap pformVars

private theorem collectLinesVars_length_le (xs : List PForm) :
    (collectLinesVars xs).length ≤ PForm.listFormSize xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      have hx := pformVars_length_le x
      simp only [collectLinesVars, List.flatMap_cons, List.length_append,
        PForm.listFormSize, List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem mem_collectLinesVars_of_mem {xs : List PForm} {φ : PForm} {v : Nat}
    (hφ : φ ∈ xs) (hv : φ.occursIn v = true) : v ∈ collectLinesVars xs :=
  List.mem_flatMap.mpr ⟨φ, hφ, mem_pformVars_of_occursIn hv⟩

private theorem formSize_subst_var_le (σ : Nat → PForm) :
    ∀ (A : PForm) (v : Nat), A.occursIn v = true → (σ v).formSize ≤ (A.subst σ).formSize
  | .var w, v, h => by
      have hw : v = w := of_decide_eq_true h
      subst hw; exact Nat.le_refl _
  | .bot, _, h => by cases h
  | .imp α β, v, h => by
      simp only [PForm.occursIn, Bool.or_eq_true] at h
      simp only [PForm.subst, PForm.formSize]
      rcases h with h1 | h2
      · have := formSize_subst_var_le σ α v h1; omega
      · have := formSize_subst_var_le σ β v h2; omega

private theorem sfRun_step_spec (ss : List SFStep) (hval : sfStepsValid [] ss = true)
    (k : Nat) (hk : k < ss.length) :
    let prev := sfRun [] (ss.take k)
    (ss[k]'hk).isValid prev = true ∧
    (sfRun [] ss).getD k PForm.bot = (ss[k]'hk).formula prev ∧
    prev.length = k ∧
    (∀ j < k, prev.getD j PForm.bot = (sfRun [] ss).getD j PForm.bot) := by
  have hsplit : ss = ss.take k ++ (ss[k]'hk :: ss.drop (k + 1)) := by
    conv_lhs => rw [← List.take_append_drop k ss]
    rw [List.drop_eq_getElem_cons hk]
  have hplen : (sfRun [] (ss.take k)).length = k := by
    rw [sfRun_length, List.length_nil, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hk)]
  have hval' : sfStepsValid [] (ss.take k ++ (ss[k]'hk :: ss.drop (k + 1))) = true := by
    rwa [← hsplit]
  rw [sfStepsValid_append, Bool.and_eq_true] at hval'
  have hstep : (ss[k]'hk).isValid (sfRun [] (ss.take k)) = true := by
    have h2 := hval'.2
    simp only [sfStepsValid, Bool.and_eq_true] at h2
    exact h2.1
  have hrun : sfRun [] ss =
      sfRun (sfRun [] (ss.take k) ++ [(ss[k]'hk).formula (sfRun [] (ss.take k))]) (ss.drop (k + 1)) := by
    conv_lhs => rw [hsplit]
    rw [sfRun_append, sfRun]
  have hk_lt : k < (sfRun [] (ss.take k) ++ [(ss[k]'hk).formula (sfRun [] (ss.take k))]).length := by
    rw [List.length_append, List.length_singleton, hplen]; omega
  refine ⟨hstep, ?_, hplen, ?_⟩
  · rw [hrun, sfRun_getD_prefix _ _ k hk_lt, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_eq hplen), hplen, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  · intro j hj
    have hj_lt : j < (sfRun [] (ss.take k)).length := by omega
    have hj_lt2 : j < (sfRun [] (ss.take k) ++ [(ss[k]'hk).formula (sfRun [] (ss.take k))]).length := by
      omega
    conv_rhs => rw [hrun, sfRun_getD_prefix _ _ j hj_lt2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj_lt]

/-! ### Phase 1: Backwards-MUX Extension Table Allocation -/

private def maxVarOfLines (xs : List PForm) : Nat :=
  max (xs.foldr (fun φ acc => max φ.maxVarSucc acc) 0) 1

private theorem maxVarOfLines_pos (xs : List PForm) : 1 ≤ maxVarOfLines xs :=
  Nat.le_max_right _ _

private theorem mem_maxVarOfLines {xs : List PForm} {φ : PForm} (h : φ ∈ xs) :
    φ.maxVarSucc ≤ maxVarOfLines xs := by
  have hle : φ.maxVarSucc ≤ xs.foldr (fun x acc => max x.maxVarSucc acc) 0 := by
    induction xs with
    | nil => cases h
    | cons x xs ih =>
        rcases List.mem_cons.mp h with rfl | hrest
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)
  exact Nat.le_trans hle (Nat.le_max_left _ _)

private theorem mem_listFormSize_le {xs : List PForm} {y : PForm} (hy : y ∈ xs) :
    y.formSize ≤ PForm.listFormSize xs := by
  induction xs with
  | nil => cases hy
  | cons z zs ih =>
      simp only [PForm.listFormSize, List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hy with rfl | hz
      · omega
      · have h := ih hz; dsimp only [PForm.listFormSize] at h; omega

private theorem formSize_getD_le_listFormSize (xs : List PForm) (k : Nat) (hk : k < xs.length) :
    (xs.getD k PForm.bot).formSize ≤ PForm.listFormSize xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact mem_listFormSize_le (List.getElem_mem hk)

/-- Bound total formula size of `pefExtHyps base defs` when each definition has size `≤ K`. -/
theorem pefExtHyps_listFormSize_le (base : Nat) (defs : List PForm) (K : Nat)
    (h : ∀ d ∈ defs, d.formSize ≤ K) :
    PForm.listFormSize (pefExtHyps base defs) ≤ (2 * K + 9) * defs.length := by
  induction defs generalizing base with
  | nil => simp [pefExtHyps, PForm.listFormSize]
  | cons d ds ih =>
      have hd : d.formSize ≤ K := h d List.mem_cons_self
      have hds := ih (base + 1) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hiff : ((PForm.var base).iff d).formSize = 2 * d.formSize + 9 := by
        simp only [PForm.iff, PForm.and, PForm.neg, PForm.formSize]; omega
      simp only [pefExtHyps, PForm.listFormSize, List.map_cons, List.sum_cons,
        List.length_cons, Nat.mul_succ] at hds ⊢
      have hiff' : ((PForm.var base).iff d).formSize ≤ 2 * K + 9 := by omega
      change ((PForm.var base).iff d).formSize + (List.map PForm.formSize (pefExtHyps (base + 1) ds)).sum ≤ _
      omega

private structure MuxEntry where
  refStep : Nat
  slot : Bool
  candEnv : Nat → Nat
  candTrees : Nat → WireTree
  testTree : WireTree
  prevEnv : Nat → Nat
  muxWires : Nat → Nat

private structure LinePlan where
  mainEnv : Nat → Nat
  mainTree : WireTree
  chain : List MuxEntry

private def defaultLinePlan : LinePlan := ⟨fun _ => 0, .bot 0, []⟩

private def MuxLayerDef (base : Nat) (defs : List PForm) (vs : List Nat) (t : Nat)
    (cEnv pEnv mEnv : Nat → Nat) : Prop :=
  ∀ v ∈ vs, ∃ j, ∃ hj : j < defs.length, mEnv v = base + j ∧
    defs[j]'hj = PForm.iteForm (PForm.var t).neg (PForm.var (cEnv v)) (PForm.var (pEnv v))

private theorem MuxLayerDef.append_right {base : Nat} {defs more : List PForm}
    {vs : List Nat} {t : Nat} {cEnv pEnv mEnv : Nat → Nat}
    (h : MuxLayerDef base defs vs t cEnv pEnv mEnv) :
    MuxLayerDef base (defs ++ more) vs t cEnv pEnv mEnv := by
  intro v hv
  rcases h v hv with ⟨j, hj, hw, hdef⟩
  have hj' : j < (defs ++ more).length := by rw [List.length_append]; omega
  exact ⟨j, hj', hw, by rw [List.getElem_append_left hj]; exact hdef⟩

private def MuxEntryValid (base : Nat) (defs : List PForm) (steps : List SFStep)
    (lines : List PForm) (vs : List Nat) (plans : Nat → LinePlan) (k : Nat) (e : MuxEntry) : Prop :=
  k < e.refStep ∧ e.refStep < steps.length ∧
  e.testTree.Matches base defs e.candEnv (lines.getD k PForm.bot) ∧
  MuxLayerDef base defs vs e.testTree.root e.candEnv e.prevEnv e.muxWires ∧
  (match steps.getD e.refStep (.axDN PForm.bot) with
   | .mp _ _ => e.candEnv = (plans e.refStep).mainEnv
   | .subst _ σ => ∀ v, (lines.getD k PForm.bot).occursIn v = true →
       (e.candTrees v).root = e.candEnv v ∧
       (e.candTrees v).Matches base defs (plans e.refStep).mainEnv (σ v)
   | _ => True)

private theorem MuxEntryValid.append_right {base : Nat} {defs more : List PForm}
    {steps : List SFStep} {lines : List PForm} {vs : List Nat} {plans : Nat → LinePlan}
    {k : Nat} {e : MuxEntry} (h : MuxEntryValid base defs steps lines vs plans k e) :
    MuxEntryValid base (defs ++ more) steps lines vs plans k e := by
  refine ⟨h.1, h.2.1, h.2.2.1.append_right, h.2.2.2.1.append_right, ?_⟩
  have h5 := h.2.2.2.2
  cases hs : steps.getD e.refStep (.axDN PForm.bot) with
  | axK _ _ => trivial
  | axS _ _ _ => trivial
  | axDN _ => trivial
  | mp _ _ => rw [hs] at h5; exact h5
  | subst _ σ =>
      rw [hs] at h5
      intro v hv
      exact ⟨(h5 v hv).1, (h5 v hv).2.append_right⟩

private def ChainValid (base : Nat) (defs : List PForm) (steps : List SFStep)
    (lines : List PForm) (vs : List Nat) (plans : Nat → LinePlan) (k : Nat) :
    (Nat → Nat) → List MuxEntry → Prop
  | _, [] => True
  | curEnv, e :: rest =>
      e.muxWires = curEnv ∧
      MuxEntryValid base defs steps lines vs plans k e ∧
      (∀ e' ∈ rest, (e'.refStep, e'.slot) ≠ (e.refStep, e.slot)) ∧
      ChainValid base defs steps lines vs plans k e.prevEnv rest

private theorem ChainValid.append_right {base : Nat} {defs more : List PForm}
    {steps : List SFStep} {lines : List PForm} {vs : List Nat} {plans : Nat → LinePlan}
    {k : Nat} {curEnv : Nat → Nat} {ch : List MuxEntry}
    (h : ChainValid base defs steps lines vs plans k curEnv ch) :
    ChainValid base (defs ++ more) steps lines vs plans k curEnv ch := by
  induction ch generalizing curEnv with
  | nil => trivial
  | cons e rest ih =>
      exact ⟨h.1, h.2.1.append_right, h.2.2.1, ih h.2.2.2⟩

private theorem ChainValid.update_le {base : Nat} {defs : List PForm}
    {steps : List SFStep} {lines : List PForm} {vs : List Nat} {plans : Nat → LinePlan}
    {k k0 : Nat} {p0 : LinePlan} {curEnv : Nat → Nat} {ch : List MuxEntry}
    (hk : k0 ≤ k) (h : ChainValid base defs steps lines vs plans k curEnv ch) :
    ChainValid base defs steps lines vs (fun i => if i = k0 then p0 else plans i) k curEnv ch := by
  induction ch generalizing curEnv with
  | nil => trivial
  | cons e rest ih =>
      refine ⟨h.1, ?_, h.2.2.1, ih h.2.2.2⟩
      have he := h.2.1
      have hlt : k < e.refStep := he.1
      have hne : e.refStep ≠ k0 := by omega
      refine ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, ?_⟩
      have h5 := he.2.2.2.2
      cases hs : steps.getD e.refStep (.axDN PForm.bot) with
      | axK _ _ => trivial
      | axS _ _ _ => trivial
      | axDN _ => trivial
      | mp _ _ => rw [hs] at h5; simp only [hne, ↓reduceIte]; exact h5
      | subst _ σ =>
          rw [hs] at h5; simp only [hne, ↓reduceIte]; exact h5

private def refsForStep (k r : Nat) : SFStep → List (Nat × Bool)
  | .mp i j => (if i = k then [(r, false)] else []) ++ (if j = k then [(r, true)] else [])
  | .subst i _ => if i = k then [(r, false)] else []
  | _ => []

private def refsAux (k r : Nat) : List SFStep → List (Nat × Bool)
  | [] => []
  | st :: rest => refsForStep k r st ++ refsAux k (r + 1) rest

private theorem refsForStep_len_le (k r : Nat) (st : SFStep) :
    (refsForStep k r st).length ≤ 2 := by
  cases st with
  | axK _ _ | axS _ _ _ | axDN _ => exact Nat.zero_le 2
  | mp i j =>
      simp only [refsForStep, List.length_append]
      split <;> split <;> (simp only [List.length_nil, List.length_singleton]; decide)
  | subst i _ =>
      simp only [refsForStep]
      split <;> (simp only [List.length_nil, List.length_singleton]; decide)

private theorem refsAux_len_le (k r : Nat) (ss : List SFStep) :
    (refsAux k r ss).length ≤ 2 * ss.length := by
  induction ss generalizing r with
  | nil => exact Nat.le_refl 0
  | cons st rest ih =>
      have h1 := refsForStep_len_le k r st; have h2 := ih (r + 1)
      simp only [refsAux, List.length_append, List.length_cons]; omega

private theorem refsForStep_fst_eq (k r : Nat) (st : SFStep) (p : Nat × Bool)
    (hp : p ∈ refsForStep k r st) : p.1 = r := by
  cases st with
  | axK _ _ | axS _ _ _ | axDN _ => cases hp
  | mp i j =>
      simp only [refsForStep, List.mem_append] at hp
      rcases hp with h | h <;> (split at h <;> first | exact congrArg Prod.fst (List.mem_singleton.mp h) | cases h)
  | subst i _ =>
      simp only [refsForStep] at hp
      split at hp <;> first | exact congrArg Prod.fst (List.mem_singleton.mp hp) | cases hp

private theorem refsAux_ge (k r : Nat) (ss : List SFStep) :
    ∀ p ∈ refsAux k r ss, r ≤ p.1 ∧ p.1 < r + ss.length := by
  induction ss generalizing r with
  | nil => intro _ hp; cases hp
  | cons st rest ih =>
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · have heq := refsForStep_fst_eq k r st p h1
        rw [heq]; exact ⟨Nat.le_refl r, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
      · have h := ih (r + 1) p h2
        refine ⟨Nat.le_trans (Nat.le_succ r) h.1, ?_⟩
        rw [List.length_cons, Nat.add_succ, ← Nat.succ_add]; exact h.2

private theorem refsAux_nodup (k r : Nat) (ss : List SFStep) : (refsAux k r ss).Nodup := by
  induction ss generalizing r with
  | nil => exact List.nodup_nil
  | cons st rest ih =>
      have hnd1 : (refsForStep k r st).Nodup := by
        cases st with
        | axK _ _ | axS _ _ _ | axDN _ => exact List.nodup_nil
        | mp i j => simp only [refsForStep]; split <;> split <;> simp
        | subst i _ => simp only [refsForStep]; split <;> simp
      refine List.nodup_append.mpr ⟨hnd1, ih (r + 1), ?_⟩
      intro a ha b hb heq; subst heq
      have hge := (refsAux_ge k (r + 1) rest a hb).1
      have ha1 := refsForStep_fst_eq k r st a ha; omega

private theorem mem_refsAux_of_getElem (k r : Nat) (ss : List SFStep) (idx : Nat)
    (hidx : idx < ss.length) (p : Nat × Bool) (hp : p ∈ refsForStep k (r + idx) (ss[idx]'hidx)) :
    p ∈ refsAux k r ss := by
  induction ss generalizing r idx with
  | nil => cases hidx
  | cons st rest ih =>
      cases idx with
      | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero] at hp
          exact List.mem_append_left _ hp
      | succ idx' =>
          have h' : idx' < rest.length := Nat.lt_of_succ_lt_succ hidx
          have hp' : p ∈ refsForStep k ((r + 1) + idx') (rest[idx']'h') := by
            have heq : r + (idx' + 1) = (r + 1) + idx' := by omega
            rw [← heq]; exact hp
          exact List.mem_append_right _ (ih (r + 1) idx' h' hp')

private def refsForLine (steps : List SFStep) (k : Nat) : List (Nat × Bool) :=
  refsAux k (k + 1) (steps.drop (k + 1))

private def allocBaseEnv {base : Nat} (hbase : 1 ≤ base) (ea : ExtAlloc base) :
    (vs : List Nat) → (∀ v ∈ vs, v < base) →
    { r : ExtAlloc base × (Nat → Nat) //
      (∃ more, r.1.defs = ea.defs ++ more ∧ more.length = vs.length ∧ ∀ d ∈ more, d.formSize ≤ 1) ∧
      (∀ v, r.2 v < r.1.nextVar) ∧
      (∀ v ∈ vs, ∃ j, ∃ hj : j < r.1.defs.length, r.2 v = base + j ∧ r.1.defs[j]'hj = PForm.var v) }
  | [], _ =>
      ⟨(ea, fun _ => 0), ⟨[], (List.append_nil _).symm, rfl, fun _ h => by cases h⟩,
        fun _ => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hbase) (Nat.le_add_right _ _),
        fun _ h => by cases h⟩
  | v :: vs, hvs =>
      withSub (allocBaseEnv hbase ea vs (fun x hx => hvs x (List.mem_cons_of_mem _ hx))) fun r1 h1 =>
      have hvlt : (PForm.var v).maxVarSucc ≤ r1.1.nextVar :=
        Nat.le_trans (hvs v List.mem_cons_self) (Nat.le_add_right _ _)
      let al := r1.1.alloc (PForm.var v) hvlt
      ⟨(al.1, fun x => if x = v then al.2 else r1.2 x),
        (h1.1.elim fun m ⟨hm, hl, hs⟩ =>
        ⟨m ++ [PForm.var v], by simp only [al, ExtAlloc.alloc_defs, hm, List.append_assoc],
          by rw [List.length_append, List.length_singleton, hl, List.length_cons],
          fun d hd => (List.mem_append.mp hd).elim (hs d)
            (fun h => by rw [List.mem_singleton.mp h]; exact Nat.le_refl 1)⟩),
        fun x => by dsimp only; split; exact alloc_nextVar_self _ _ hvlt; exact alloc_nextVar_lt _ _ hvlt (h1.2.1 x),
        fun x hx => by
          dsimp only
          rcases Decidable.em (x = v) with rfl | hne
          · simp only [↓reduceIte]; exact alloc_mem_self _ _ hvlt
          · simp only [hne, ↓reduceIte]
            exact alloc_mem_old _ _ hvlt (h1.2.2 x ((List.mem_cons.mp hx).resolve_left hne))⟩
termination_by structural vs _ => vs

private def allocSubstCands {base : Nat} (ea : ExtAlloc base)
    (aEnv : Nat → Nat) (haEnv : ∀ v, aEnv v < ea.nextVar)
    (A : PForm) (σ : Nat → PForm) :
    (vs : List Nat) →
    { r : ExtAlloc base × (Nat → Nat) × (Nat → WireTree) //
      (∃ more, r.1.defs = ea.defs ++ more ∧
        more.length ≤ vs.length * (A.subst σ).formSize ∧ ∀ d ∈ more, d.formSize ≤ 3) ∧
      (∀ v, r.2.1 v < r.1.nextVar) ∧
      (∀ v ∈ vs, A.occursIn v = true →
        (r.2.2 v).root = r.2.1 v ∧ (r.2.2 v).Matches base r.1.defs aEnv (σ v)) }
  | [] =>
      ⟨(ea, aEnv, fun _ => .bot 0), ⟨[], (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩,
        haEnv, fun _ h => by cases h⟩
  | v :: vs =>
      withSub (allocSubstCands ea aEnv haEnv A σ vs) fun r1 h1 =>
      have ha1 : ∀ x, aEnv x < r1.1.nextVar := fun x => h1.1.elim fun _ ⟨hm, _⟩ => nextVar_mono hm (haEnv x)
      if hv : A.occursIn v = true then
        withSub (compileWire r1.1 aEnv ha1 (σ v)) fun r2 h2 =>
        ⟨(r2.1, (fun x => if x = v then r2.2.root else r1.2.1 x),
            (fun x => if x = v then r2.2 else r1.2.2 x)),
          (h1.1.elim fun m1 ⟨hm1, hl1, hs1⟩ => h2.1.elim fun m2 ⟨hm2, hl2, hs2⟩ =>
          ⟨m1 ++ m2, by rw [hm2, hm1, List.append_assoc],
            by rw [List.length_append, List.length_cons, Nat.succ_mul]
               exact Nat.add_le_add hl1 (Nat.le_trans hl2 (formSize_subst_var_le σ A v hv)),
            fun d hd => (List.mem_append.mp hd).elim (hs1 d) (hs2 d)⟩),
          fun x => by
            dsimp only; split; exact h2.2.1; exact h2.1.elim fun _ ⟨hm, _⟩ => nextVar_mono hm (h1.2.1 x),
          fun x hx hocc => by
            dsimp only; rcases Decidable.em (x = v) with rfl | hne
            · simp only [↓reduceIte]; exact ⟨trivial, h2.2.2⟩
            · simp only [hne, ↓reduceIte]
              have hp := h1.2.2 x ((List.mem_cons.mp hx).resolve_left hne) hocc
              exact ⟨hp.1, by rcases h2.1 with ⟨_, hm, _, _⟩; rw [hm]; exact hp.2.append_right⟩⟩
      else
        ⟨r1, (h1.1.elim fun m1 ⟨hm1, hl1, hs1⟩ =>
          ⟨m1, hm1, by rw [List.length_cons, Nat.succ_mul]; exact Nat.le_trans hl1 (Nat.le_add_right _ _), hs1⟩),
          h1.2.1, fun x hx hocc =>
            (List.mem_cons.mp hx).elim (fun h => absurd (h ▸ hocc) hv) (fun h => h1.2.2 x h hocc)⟩
termination_by structural vs => vs

private def allocMuxLayer {base : Nat} (hbase : 1 ≤ base) (ea : ExtAlloc base)
    (t : Nat) (ht : t < ea.nextVar)
    (cEnv pEnv : Nat → Nat) (hc : ∀ v, cEnv v < ea.nextVar) (hp : ∀ v, pEnv v < ea.nextVar) :
    (vs : List Nat) →
    { r : ExtAlloc base × (Nat → Nat) //
      (∃ more, r.1.defs = ea.defs ++ more ∧ more.length = vs.length ∧ ∀ d ∈ more, d.formSize ≤ 17) ∧
      (∀ v, r.2 v < r.1.nextVar) ∧
      MuxLayerDef base r.1.defs vs t cEnv pEnv r.2 }
  | [] =>
      ⟨(ea, fun _ => 0), ⟨[], (List.append_nil _).symm, rfl, fun _ h => by cases h⟩,
        fun _ => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hbase) (Nat.le_add_right _ _),
        fun _ h => by cases h⟩
  | v :: vs =>
      withSub (allocMuxLayer hbase ea t ht cEnv pEnv hc hp vs) fun r1 h1 =>
      let D := PForm.iteForm (PForm.var t).neg (PForm.var (cEnv v)) (PForm.var (pEnv v))
      have hDmax : D.maxVarSucc ≤ r1.1.nextVar := by
        rcases h1.1 with ⟨_, hm, _, _⟩
        have ht' := nextVar_mono hm ht; have hc' := nextVar_mono hm (hc v)
        have hp' := nextVar_mono hm (hp v); have h0' : 0 ≤ r1.1.nextVar := Nat.zero_le _
        simp only [D, PForm.iteForm, PForm.and, PForm.neg, PForm.maxVarSucc, Nat.max_le]
        exact ⟨⟨⟨⟨ht', h0'⟩, hc'⟩, ⟨⟨⟨ht', h0'⟩, h0'⟩, hp'⟩, h0'⟩, h0'⟩
      let al := r1.1.alloc D hDmax
      ⟨(al.1, fun x => if x = v then al.2 else r1.2 x),
        (h1.1.elim fun m ⟨hm, hlen, hs⟩ =>
        ⟨m ++ [D], by simp only [al, ExtAlloc.alloc_defs, hm, List.append_assoc],
          by rw [List.length_append, List.length_singleton, hlen, List.length_cons],
          fun d hd => (List.mem_append.mp hd).elim (hs d) (fun h => by
            rw [List.mem_singleton.mp h]
            simp only [D, PForm.iteForm, PForm.and, PForm.neg, PForm.formSize]; decide)⟩),
        fun x => by dsimp only; split; exact alloc_nextVar_self _ _ hDmax; exact alloc_nextVar_lt _ _ hDmax (h1.2.1 x),
        fun x hx => by
          dsimp only; rcases Decidable.em (x = v) with rfl | hne
          · simp only [↓reduceIte]; exact alloc_mem_self _ _ hDmax
          · simp only [hne, ↓reduceIte]
            exact alloc_mem_old _ _ hDmax (h1.2.2 x ((List.mem_cons.mp hx).resolve_left hne))⟩

private theorem refsForLine_spec (steps : List SFStep) (k : Nat) :
    (refsForLine steps k).Nodup ∧
    (refsForLine steps k).length ≤ 2 * steps.length ∧
    (∀ p ∈ refsForLine steps k,
      k < p.1 ∧ p.1 < steps.length ∧
      match steps.getD p.1 (.axDN PForm.bot) with
      | .mp i j => (p.2 = false ∧ i = k) ∨ (p.2 = true ∧ j = k)
      | .subst i _ => p.2 = false ∧ i = k
      | _ => False) := by
  have haux : ∀ (r : Nat) (ss : List SFStep),
      (∀ idx (hidx : idx < ss.length), ss[idx]'hidx = steps.getD (r + idx) (.axDN PForm.bot)) →
      r + ss.length ≤ steps.length →
      ∀ p ∈ refsAux k r ss,
        r ≤ p.1 ∧ p.1 < steps.length ∧
        match steps.getD p.1 (.axDN PForm.bot) with
        | .mp i j => (p.2 = false ∧ i = k) ∨ (p.2 = true ∧ j = k)
        | .subst i _ => p.2 = false ∧ i = k
        | _ => False := by
    intro r ss
    induction ss generalizing r with
    | nil => intro _ _ _ hp; cases hp
    | cons st rest ih =>
        intro hget hlen p hp
        rcases List.mem_append.mp hp with h1 | h2
        · have hst : st = steps.getD r (.axDN PForm.bot) := by
            have h0 := hget 0 (Nat.zero_lt_succ _)
            simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
          have hrlt : r < steps.length := by simp only [List.length_cons] at hlen; omega
          cases st with
          | axK _ _ | axS _ _ _ | axDN _ => cases h1
          | mp i j =>
              simp only [refsForStep, List.mem_append] at h1
              rcases h1 with ha | hb
              · split at ha
                · rename_i hik; rw [List.mem_singleton.mp ha]
                  exact ⟨Nat.le_refl r, hrlt, by rw [← hst]; exact Or.inl ⟨rfl, hik⟩⟩
                · cases ha
              · split at hb
                · rename_i hjk; rw [List.mem_singleton.mp hb]
                  exact ⟨Nat.le_refl r, hrlt, by rw [← hst]; exact Or.inr ⟨rfl, hjk⟩⟩
                · cases hb
          | subst i σ =>
              simp only [refsForStep] at h1
              split at h1
              · rename_i hik; rw [List.mem_singleton.mp h1]
                exact ⟨Nat.le_refl r, hrlt, by rw [← hst]; exact ⟨rfl, hik⟩⟩
              · cases h1
        · have hrec := ih (r + 1) (fun idx hidx => by
              have h0 := hget (idx + 1) (Nat.succ_lt_succ hidx)
              have heq : r + (idx + 1) = (r + 1) + idx := by omega
              rw [← heq]; exact h0) (by simp only [List.length_cons] at hlen; omega) p h2
          exact ⟨Nat.le_trans (Nat.le_succ r) hrec.1, hrec.2.1, hrec.2.2⟩
  refine ⟨refsAux_nodup k (k + 1) _,
    Nat.le_trans (refsAux_len_le k (k + 1) (steps.drop (k + 1)))
      (Nat.mul_le_mul_left 2 (by rw [List.length_drop]; exact Nat.sub_le _ _)), ?_⟩
  intro p hp
  rcases Nat.lt_or_ge (k + 1) steps.length with hlt | hge
  · let ds := steps.drop (k + 1)
    have hget : ∀ idx (hidx : idx < ds.length),
        ds[idx]'hidx = steps.getD ((k + 1) + idx) (.axDN PForm.bot) := fun idx hidx => by
      have hlt2 : k + 1 + idx < steps.length := by simp only [ds, List.length_drop] at hidx; omega
      dsimp only [ds]
      rw [List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
    have hres := haux (k + 1) ds hget (by simp only [ds, List.length_drop]; omega) p hp
    exact ⟨by omega, hres.2.1, hres.2.2⟩
  · have hnil : steps.drop (k + 1) = [] := List.drop_eq_nil_of_le hge
    simp only [refsForLine, hnil, refsAux] at hp; cases hp

private theorem mem_refsForLine_of_step (steps : List SFStep) {k r : Nat} {sl : Bool}
    (hkr : k < r) (hr : r < steps.length)
    (hp : (r, sl) ∈ refsForStep k r (steps.getD r (.axDN PForm.bot))) :
    (r, sl) ∈ refsForLine steps k := by
  let ds := steps.drop (k + 1)
  have hidx : r - (k + 1) < ds.length := by simp only [ds, List.length_drop]; omega
  have hget : ds[r - (k + 1)]'hidx = steps.getD r (.axDN PForm.bot) := by
    dsimp only [ds]
    simp only [List.getElem_drop, show k + 1 + (r - (k + 1)) = r by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  apply mem_refsAux_of_getElem k (k + 1) ds (r - (k + 1)) hidx
  rw [show k + 1 + (r - (k + 1)) = r by omega, hget]; exact hp

private theorem candSpec_append_right {base : Nat} {d1 more : List PForm} {k : Nat}
    {lines : List PForm} {pEnv cEnv : Nat → Nat} {cTrees : Nat → WireTree} (st : SFStep) :
    (match st with
     | .mp _ _ => cEnv = pEnv
     | .subst _ σ => ∀ v, (lines.getD k PForm.bot).occursIn v = true →
         (cTrees v).root = cEnv v ∧ (cTrees v).Matches base d1 pEnv (σ v)
     | _ => True) →
    (match st with
     | .mp _ _ => cEnv = pEnv
     | .subst _ σ => ∀ v, (lines.getD k PForm.bot).occursIn v = true →
         (cTrees v).root = cEnv v ∧ (cTrees v).Matches base (d1 ++ more) pEnv (σ v)
     | _ => True) := by
  cases st with
  | mp _ _ => exact id
  | subst _ _ => intro h v hv; exact ⟨(h v hv).1, (h v hv).2.append_right⟩
  | _ => intro _; trivial

private def allocOneMuxStep {base : Nat} (hbase : 1 ≤ base) (steps : List SFStep)
    (hval : sfStepsValid [] steps = true) (vs : List Nat)
    (hvsAll : ∀ φ ∈ sfRun [] steps, ∀ v, φ.occursIn v = true → v ∈ vs)
    (plans : Nat → LinePlan)
    (k : Nat) (_hk : k < steps.length)
    (ea : ExtAlloc base) (prevEnv : Nat → Nat) (hprev : ∀ v, prevEnv v < ea.nextVar)
    (hplansEnv : ∀ r, k < r → r < steps.length → ∀ v, (plans r).mainEnv v < ea.nextVar)
    (r : Nat) (sl : Bool) (hkr : k < r) (hr : r < steps.length)
    (hstepMatch : match steps.getD r (.axDN PForm.bot) with
      | .mp i j => (sl = false ∧ i = k) ∨ (sl = true ∧ j = k)
      | .subst i _ => sl = false ∧ i = k
      | _ => False) :
    let lines := sfRun [] steps
    let S := PForm.listFormSize lines
    { res : ExtAlloc base × (Nat → Nat) × MuxEntry //
      (∃ more, res.1.defs = ea.defs ++ more ∧
        more.length ≤ vs.length * S + S + vs.length ∧ ∀ d ∈ more, d.formSize ≤ 17) ∧
      (∀ v, res.2.1 v < res.1.nextVar) ∧
      res.2.2.refStep = r ∧ res.2.2.slot = sl ∧
      res.2.2.prevEnv = prevEnv ∧ res.2.2.muxWires = res.2.1 ∧
      MuxEntryValid base res.1.defs steps lines vs plans k res.2.2 } := by
  intro lines S
  have hlinesLen : lines.length = steps.length := (sfRun_length [] steps).trans (Nat.zero_add _)
  have hLkMem : lines.getD k PForm.bot ∈ lines := by
    have hlt : k < lines.length := hlinesLen.symm ▸ Nat.lt_trans hkr hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hLkSz : (lines.getD k PForm.bot).formSize ≤ S :=
    formSize_getD_le_listFormSize lines k (hlinesLen.symm ▸ Nat.lt_trans hkr hr)
  have hLrSz : (lines.getD r PForm.bot).formSize ≤ S := formSize_getD_le_listFormSize lines r (hlinesLen.symm ▸ hr)
  -- Step A: build candidate env & trees
  let candRes : { cr : ExtAlloc base × (Nat → Nat) × (Nat → WireTree) //
      (∃ more, cr.1.defs = ea.defs ++ more ∧
        more.length ≤ vs.length * S ∧ ∀ d ∈ more, d.formSize ≤ 3) ∧
      (∀ v, cr.2.1 v < cr.1.nextVar) ∧
      (match steps.getD r (.axDN PForm.bot) with
       | .mp _ _ => cr.2.1 = (plans r).mainEnv
       | .subst _ σ => ∀ v, (lines.getD k PForm.bot).occursIn v = true →
           (cr.2.2 v).root = cr.2.1 v ∧ (cr.2.2 v).Matches base cr.1.defs (plans r).mainEnv (σ v)
       | _ => True) } := by
    cases hst : steps.getD r (.axDN PForm.bot) with
    | axK _ _ | axS _ _ _ | axDN _ => rw [hst] at hstepMatch; exact False.elim hstepMatch
    | mp i j =>
        exact ⟨(ea, (plans r).mainEnv, fun _ => .bot 0),
          ⟨[], (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩,
          hplansEnv r hkr hr, rfl⟩
    | subst i σ =>
        rw [hst] at hstepMatch; cases hstepMatch.2
        have hLrEq : lines.getD r PForm.bot = (lines.getD k PForm.bot).subst σ := by
          have h1 := (sfRun_step_spec steps hval r hr).2.1
          rw [show steps[r]'hr = .subst k σ by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some] at hst; exact hst,
            SFStep.formula, (sfRun_step_spec steps hval r hr).2.2.2 k hkr] at h1
          exact h1
        let sc := allocSubstCands ea (plans r).mainEnv (hplansEnv r hkr hr) (lines.getD k PForm.bot) σ vs
        refine ⟨sc.1, ?_, sc.2.2.1, fun v hv => sc.2.2.2 v (hvsAll _ hLkMem v hv) hv⟩
        rcases sc.2.1 with ⟨m, hm, hl, hs⟩
        exact ⟨m, hm, Nat.le_trans hl (Nat.mul_le_mul_left vs.length (hLrEq ▸ hLrSz)), hs⟩
  -- Step B: compile testTree for lines.getD k at candEnv
  exact withSub (compileWire candRes.1.1 candRes.1.2.1 candRes.2.2.1 (lines.getD k PForm.bot)) fun rTw hTw =>
  have hprev2 : ∀ v, prevEnv v < rTw.1.nextVar := fun v =>
    candRes.2.1.elim fun _ ⟨hm1, _⟩ => hTw.1.elim fun _ ⟨hm2, _⟩ =>
    nextVar_mono hm2 (nextVar_mono hm1 (hprev v))
  have hcand2 : ∀ v, candRes.1.2.1 v < rTw.1.nextVar := fun v =>
    hTw.1.elim fun _ ⟨hm2, _⟩ => nextVar_mono hm2 (candRes.2.2.1 v)
  -- Step C: allocate MUX layer
  withSub (allocMuxLayer hbase rTw.1 rTw.2.root hTw.2.1 candRes.1.2.1 prevEnv hcand2 hprev2 vs)
      fun rMx hMx =>
  let entry : MuxEntry := ⟨r, sl, candRes.1.2.1, candRes.1.2.2, rTw.2, prevEnv, rMx.2⟩
  ⟨(rMx.1, rMx.2, entry),
    (candRes.2.1.elim fun m1 ⟨hm1, hl1, hs1⟩ =>
      hTw.1.elim fun m2 ⟨hm2, hl2, hs2⟩ => hMx.1.elim fun m3 ⟨hm3, hl3, hs3⟩ =>
    ⟨m1 ++ m2 ++ m3, by simp only [hm3, hm2, hm1, List.append_assoc],
      by rw [List.length_append, List.length_append]
         exact Nat.add_le_add (Nat.add_le_add hl1 (Nat.le_trans hl2 hLkSz)) (hl3 ▸ Nat.le_refl _),
      fun d hd => (List.mem_append.mp hd).elim
        (fun h12 => (List.mem_append.mp h12).elim
          (fun h1 => Nat.le_trans (hs1 d h1) (by decide))
          (fun h2 => Nat.le_trans (hs2 d h2) (by decide)))
        (hs3 d)⟩),
    hMx.2.1, rfl, rfl, rfl, rfl,
    ⟨hkr, hr, (by rcases hMx.1 with ⟨_, hm3, _, _⟩; rw [hm3]; exact hTw.2.2.append_right), hMx.2.2,
      by
        dsimp only [entry]; rcases hTw.1 with ⟨m2, hm2, _, _⟩; rcases hMx.1 with ⟨m3, hm3, _, _⟩
        rw [hm3, hm2, List.append_assoc]; exact candSpec_append_right _ candRes.2.2.2⟩⟩

private def allocMuxChain {base : Nat} (hbase : 1 ≤ base) (steps : List SFStep)
    (hval : sfStepsValid [] steps = true) (vs : List Nat)
    (hvsAll : ∀ φ ∈ sfRun [] steps, ∀ v, φ.occursIn v = true → v ∈ vs)
    (plans : Nat → LinePlan)
    (k : Nat) (hk : k < steps.length)
    (ea : ExtAlloc base) (baseEnv : Nat → Nat) (hbaseEnv : ∀ v, baseEnv v < ea.nextVar)
    (hplansEnv : ∀ r, k < r → r < steps.length → ∀ v, (plans r).mainEnv v < ea.nextVar) :
    (refs : List (Nat × Bool)) → refs.Nodup →
    (∀ p ∈ refs, k < p.1 ∧ p.1 < steps.length ∧
      match steps.getD p.1 (.axDN PForm.bot) with
      | .mp i j => (p.2 = false ∧ i = k) ∨ (p.2 = true ∧ j = k)
      | .subst i _ => p.2 = false ∧ i = k
      | _ => False) →
    let lines := sfRun [] steps
    let S := PForm.listFormSize lines
    { res : ExtAlloc base × (Nat → Nat) × List MuxEntry //
      (∃ more, res.1.defs = ea.defs ++ more ∧
        more.length ≤ refs.length * (vs.length * S + S + vs.length) ∧
        ∀ d ∈ more, d.formSize ≤ 17) ∧
      (∀ v, res.2.1 v < res.1.nextVar) ∧
      ChainValid base res.1.defs steps lines vs plans k res.2.1 res.2.2 ∧
      res.2.2.length = refs.length ∧
      (∀ e ∈ res.2.2, (e.refStep, e.slot) ∈ refs) ∧
      (∀ p ∈ refs, ∃ e ∈ res.2.2, e.refStep = p.1 ∧ e.slot = p.2) }
  | [], _, _ =>
      ⟨(ea, baseEnv, []), ⟨[], (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩,
        hbaseEnv, trivial, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | (r, sl) :: rest, hnd, hrefs =>
      have hnd' := List.nodup_cons.mp hnd
      have hp0 := hrefs (r, sl) List.mem_cons_self
      withSub (allocMuxChain hbase steps hval vs hvsAll plans k hk ea baseEnv hbaseEnv hplansEnv
          rest hnd'.2 (fun p hp => hrefs p (List.mem_cons_of_mem _ hp))) fun ⟨ea1, env1, ch1⟩ hR =>
      have hpe : ∀ r', k < r' → r' < steps.length → ∀ v, (plans r').mainEnv v < ea1.nextVar :=
        fun r' h1 h2 v => hR.1.elim fun _ ⟨hm, _⟩ => nextVar_mono hm (hplansEnv r' h1 h2 v)
      withSub (allocOneMuxStep hbase steps hval vs hvsAll plans k hk ea1 env1 hR.2.1 hpe r sl
          hp0.1 hp0.2.1 hp0.2.2) fun ⟨ea2, env2, e2⟩ hS =>
      ⟨(ea2, env2, e2 :: ch1),
        (hR.1.elim fun m1 ⟨hm1, hl1, hs1⟩ => hS.1.elim fun m2 ⟨hm2, hl2, hs2⟩ =>
        ⟨m1 ++ m2, by dsimp only at hm1 hm2; rw [hm2, hm1, List.append_assoc],
          by rw [List.length_append, List.length_cons, Nat.succ_mul]; exact Nat.add_le_add hl1 hl2,
          fun d hd => (List.mem_append.mp hd).elim (hs1 d) (hs2 d)⟩),
        hS.2.1,
        ⟨hS.2.2.2.2.2.1, hS.2.2.2.2.2.2,
          (fun e' he' hEq => hnd'.1 ((hS.2.2.1 ▸ hS.2.2.2.1 ▸ hEq) ▸ hR.2.2.2.2.1 e' he')),
          by rcases hS.1 with ⟨_, hm2, _, _⟩; rw [hS.2.2.2.2.1, hm2]; exact hR.2.2.1.append_right⟩,
        by rw [List.length_cons, List.length_cons, hR.2.2.2.1],
        fun e he => (List.mem_cons.mp he).elim
          (fun h => by subst h; rw [hS.2.2.1, hS.2.2.2.1]; exact List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (hR.2.2.2.2.1 e h)),
        fun p hp => (List.mem_cons.mp hp).elim
          (fun h => by subst h; exact ⟨e2, List.mem_cons_self, hS.2.2.1, hS.2.2.2.1⟩)
          (fun h => (hR.2.2.2.2.2 p h).elim fun e ⟨he, h1, h2⟩ => ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩)⟩
termination_by structural refs _ _ => refs

private def AllPlansValid (base : Nat) (defs : List PForm) (steps : List SFStep)
    (lines : List PForm) (vs : List Nat) (plans : Nat → LinePlan) (lo : Nat) : Prop :=
  ∀ k, lo ≤ k → k < steps.length →
    (∀ v, (plans k).mainEnv v < base + defs.length) ∧
    (plans k).mainTree.Matches base defs (plans k).mainEnv (lines.getD k PForm.bot) ∧
    ChainValid base defs steps lines vs plans k (plans k).mainEnv (plans k).chain ∧
    (plans k).chain.length ≤ 2 * steps.length ∧
    (∀ p ∈ refsForLine steps k, ∃ e ∈ (plans k).chain, e.refStep = p.1 ∧ e.slot = p.2)

private def buildAllPlansLoop {base : Nat} (hbase : 1 ≤ base) (steps : List SFStep)
    (hval : sfStepsValid [] steps = true) (vs : List Nat)
    (hvsAll : ∀ φ ∈ sfRun [] steps, ∀ v, φ.occursIn v = true → v ∈ vs)
    (baseEnv : Nat → Nat) :
    (lo : Nat) → (hlo : lo < steps.length) →
    (ea : ExtAlloc base) → (hbaseEnv : ∀ v, baseEnv v < ea.nextVar) →
    (plans : Nat → LinePlan) →
    AllPlansValid base ea.defs steps (sfRun [] steps) vs plans lo →
    let lines := sfRun [] steps
    let S := PForm.listFormSize lines
    { res : ExtAlloc base × (Nat → LinePlan) //
      (∃ more, res.1.defs = ea.defs ++ more ∧
        more.length ≤ lo * (2 * steps.length * (vs.length * S + S + vs.length) + S) ∧
        ∀ d ∈ more, d.formSize ≤ 17) ∧
      (∀ k, lo ≤ k → k < steps.length → res.2 k = plans k) ∧
      AllPlansValid base res.1.defs steps lines vs res.2 0 }
  | 0, _, ea, _, plans, hInv =>
      ⟨(ea, plans), ⟨[], (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩,
        fun _ _ _ => rfl, hInv⟩
  | k + 1, hk1, ea, hbaseEnv, plans, hInv =>
      have hk := Nat.lt_of_succ_lt hk1
      have hLkSz : ((sfRun [] steps).getD k PForm.bot).formSize ≤ PForm.listFormSize (sfRun [] steps) :=
        formSize_getD_le_listFormSize (sfRun [] steps) k
          ((sfRun_length [] steps).trans (Nat.zero_add _) ▸ hk)
      have hRefSpec := refsForLine_spec steps k
      withSub (allocMuxChain hbase steps hval vs hvsAll plans k hk ea baseEnv hbaseEnv
          (fun r h1 h2 v => (hInv r h1 h2).1 v) (refsForLine steps k) hRefSpec.1 hRefSpec.2.2)
          fun rCh hCh =>
      withSub (compileWire rCh.1 rCh.2.1 hCh.2.1 ((sfRun [] steps).getD k PForm.bot)) fun rCw hCw =>
      let planK : LinePlan := ⟨rCh.2.1, rCw.2, rCh.2.2⟩
      let plans' : Nat → LinePlan := fun i => if i = k then planK else plans i
      have hbaseEnv1 : ∀ v, baseEnv v < rCw.1.nextVar := fun v =>
        hCh.1.elim fun _ ⟨hm1, _⟩ => hCw.1.elim fun _ ⟨hm2, _⟩ =>
        nextVar_mono hm2 (nextVar_mono hm1 (hbaseEnv v))
      have hInv' : AllPlansValid base rCw.1.defs steps (sfRun [] steps) vs plans' k := by
        rcases hCh.1 with ⟨m1, hm1, _, _⟩; rcases hCw.1 with ⟨m2, hm2, _, _⟩
        intro j hjk hjlt
        rcases Decidable.em (j = k) with rfl | hne
        · simp only [plans', ↓reduceIte, planK]
          refine ⟨fun v => nextVar_mono hm2 (hCh.2.1 v), hCw.2.2,
            ChainValid.update_le (Nat.le_refl j) (by rw [hm2]; exact hCh.2.2.1.append_right),
            hCh.2.2.2.1.symm ▸ hRefSpec.2.1, hCh.2.2.2.2.2⟩
        · have hOld := hInv j (Nat.lt_of_le_of_ne hjk (Ne.symm hne)) hjlt
          simp only [plans', hne, ↓reduceIte]
          refine ⟨fun v => nextVar_mono hm2 (nextVar_mono hm1 (hOld.1 v)),
            (by rw [hm2, hm1, List.append_assoc]; exact hOld.2.1.append_right),
            ChainValid.update_le hjk (by rw [hm2, hm1, List.append_assoc]; exact hOld.2.2.1.append_right),
            hOld.2.2.2.1, hOld.2.2.2.2⟩
      withSub (buildAllPlansLoop hbase steps hval vs hvsAll baseEnv k hk rCw.1 hbaseEnv1 plans' hInv')
          fun rRec hRec =>
      ⟨rRec,
        (hCh.1.elim fun m1 ⟨hm1, hl1, hs1⟩ => hCw.1.elim fun m2 ⟨hm2, hl2, hs2⟩ => hRec.1.elim fun m3 ⟨hm3, hl3, hs3⟩ =>
        ⟨m1 ++ m2 ++ m3, by simp only [hm3, hm2, hm1, List.append_assoc], by
          have h1 := Nat.le_trans hl1 (Nat.mul_le_mul_right _ hRefSpec.2.1)
          have h2 := Nat.le_trans hl2 hLkSz
          rw [List.length_append, List.length_append, Nat.succ_mul k, Nat.add_comm (k * _)]
          exact Nat.add_le_add (Nat.add_le_add h1 h2) hl3,
          fun d hd => (List.mem_append.mp hd).elim
            (fun h => (List.mem_append.mp h).elim (hs1 d) (fun hd2 => Nat.le_trans (hs2 d hd2) (by decide)))
            (hs3 d)⟩),
        fun j hj1 hj2 => by
          have hne : j ≠ k := Nat.ne_of_gt hj1
          have heq := hRec.2.1 j (Nat.le_of_succ_le hj1) hj2
          simp only [plans', hne, ↓reduceIte] at heq; exact heq,
        hRec.2.2⟩
termination_by structural lo _ _ _ _ _ => lo

/-! ### Phase 2: Forward `EF` Derivation Replay and MUX Chain Unpeeling -/

private abbrev EqMapInv {hyps : List PForm} (b : GFB hyps)
    (mEnv curEnv : Nat → Nat) (vs : List Nat) (eqMap : Nat → Nat) : Prop :=
  ∀ v ∈ vs, eqMap v < b.steps.length ∧
    b.lines.getD (eqMap v) pformLang.botForm = (PForm.var (mEnv v)).iff (PForm.var (curEnv v))

private abbrev GEqMapInv {hyps : List PForm} (b : GFB hyps)
    (G : PForm) (mEnv cEnv : Nat → Nat) (vs : List Nat) (gMap : Nat → Nat) : Prop :=
  ∀ v ∈ vs, gMap v < b.steps.length ∧
    b.lines.getD (gMap v) pformLang.botForm = G.imp ((PForm.var (mEnv v)).iff (PForm.var (cEnv v)))

private def initEqMap {hyps : List PForm} (b : GFB hyps)
    (mEnv : Nat → Nat) : (vs : List Nat) →
    { r : GFB hyps × (Nat → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ k < b.steps.length, r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
      EqMapInv r.1 mEnv mEnv vs r.2 ∧
      r.1.linesSize ≤ b.linesSize + wireSchemaMaxSize * vs.length }
  | [] =>
      ⟨(b, fun _ => 0), Nat.le_refl _, fun _ _ => rfl, (fun _ h => by cases h), Nat.le_add_right _ _⟩
  | v :: vs =>
      withSub (initEqMap b mEnv vs) fun rRec hRec =>
      withW (wirePushIffRefl rRec.1 (mEnv v)) fun b1 i1 hle1 hold1 hlt1 hg1 hsz1 =>
      ⟨(b1, fun x => if x = v then i1 else rRec.2 x), Nat.le_trans hRec.1 hle1,
        fun k hk => (hold1 k (Nat.lt_of_lt_of_le hk hRec.1)).trans (hRec.2.1 k hk),
        fun x hx => by
          dsimp only; rcases Decidable.em (x = v) with rfl | hne
          · simp only [↓reduceIte]; exact ⟨hlt1, hg1⟩
          · simp only [hne, ↓reduceIte]
            have hp := hRec.2.2.1 x ((List.mem_cons.mp hx).resolve_left hne)
            have hm := step_mono_old hle1 hold1 hp.1
            exact ⟨hm.1, hm.2.trans hp.2⟩,
        le_add_chain2 hRec.2.2.2 hsz1 (by rw [List.length_cons, Nat.mul_succ])⟩
termination_by structural vs => vs

private theorem buildGuardedEqOne_bound :
    43 + 2 * wireSchemaMaxSize * 1 + 43 + 3 * wireSchemaMaxSize * 3 ≤ wireNodeConst := by decide

private theorem mem_muxLayer_hyp {base : Nat} {defs : List PForm} {vs : List Nat}
    {t : Nat} {cEnv pEnv curEnv : Nat → Nat}
    (hMux : MuxLayerDef base defs vs t cEnv pEnv curEnv) {v : Nat} (hv : v ∈ vs) :
    (PForm.var (curEnv v)).iff
      (PForm.iteForm (PForm.var t).neg (PForm.var (cEnv v)) (PForm.var (pEnv v))) ∈
    pefExtHyps base defs :=
  (hMux v hv).elim fun j ⟨hj, hw, hd⟩ => hw ▸ hd ▸ mem_pefExtHyps_getElem base defs j hj

private def buildGuardedEqOne {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs) (t mv curV candV prevV iEq : Nat) (hiEq : iEq < b.steps.length)
    (hgEq : b.lines.getD iEq pformLang.botForm = (PForm.var mv).iff (PForm.var curV))
    (hmMux : (PForm.var curV).iff
      (PForm.iteForm (PForm.var t).neg (PForm.var candV) (PForm.var prevV)) ∈
      pefExtHyps base defs) :
    PWIdx base defs b
      ((PForm.var t).neg.imp ((PForm.var mv).iff (PForm.var candV))) wireNodeConst :=
  withR (wirePushHyp b _ hmMux) fun bH hltH holdH hgH hszH =>
  let σIT : Nat → PForm := fun v =>
    if v = 0 then PForm.var curV else if v = 1 then PForm.var t
    else if v = 2 then PForm.var candV else PForm.var prevV
  withR (wirePushSchema1 bH wireIteNegTrue σIT le1_1
      (formSize_ite4 le1_1 le1_1 le1_1 le1_1)
      wireIteNegTrue_le (bH.steps.length - 1) (sub_one_lt_of_lt hltH) hgH) fun bIT hltIT holdIT hgIT hszIT =>
  have mEq1 := step_mono_lt hltH holdH hiEq
  have mEq2 := step_mono_lt hltIT holdIT mEq1.1
  withR (wireLiftG bIT (PForm.var t).neg ((PForm.var mv).iff (PForm.var curV)) iEq
      mEq2.1 (mEq2.2.trans (mEq1.2.trans hgEq))) fun bL hltL holdL hgL hszL =>
  let σGT : Nat → PForm := fun v =>
    if v = 0 then (PForm.var t).neg else if v = 1 then PForm.var mv
    else if v = 2 then PForm.var curV else PForm.var candV
  have mIT := step_mono_lt hltL holdL (sub_one_lt_of_lt hltIT)
  withR (wirePushSchema2 bL wireGuardedTrans σGT le1_3
      (formSize_ite4 (formSize_var_neg_le_three t) le1_3 le1_3 le1_3)
      wireGuardedTrans_le (bL.steps.length - 1) (bIT.steps.length - 1)
      (sub_one_lt_of_lt hltL) mIT.1 hgL (mIT.2.trans hgIT)) fun bGT hltGT holdGT hgGT hszGT =>
  have hszH' : bH.linesSize ≤ b.linesSize + 43 := hszH
  have hszL' : bL.linesSize ≤ bIT.linesSize + 43 := hszL
  ⟨(bGT, bGT.steps.length - 1),
    Nat.le_of_lt (lt_trans4 hltH hltIT hltL hltGT),
    fun _ hk =>
      have k1 := step_mono_lt hltH holdH hk
      have k2 := step_mono_lt hltIT holdIT k1.1
      have k3 := step_mono_lt hltL holdL k2.1
      have k4 := step_mono_lt hltGT holdGT k3.1
      k4.2.trans (k3.2.trans (k2.2.trans k1.2)),
    sub_one_lt_of_lt hltGT, hgGT,
    le_add_chain4 hszH' hszIT hszL' hszGT (by decide)⟩

private def buildGuardedEqMap {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs)
    (t : Nat) (mEnv curEnv cEnv pEnv eqMap : Nat → Nat) :
    (vs : List Nat) →
    EqMapInv b mEnv curEnv vs eqMap →
    MuxLayerDef base defs vs t cEnv pEnv curEnv →
    { r : PEFBuilder base defs × (Nat → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ k < b.steps.length, r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
      GEqMapInv r.1 (PForm.var t).neg mEnv cEnv vs r.2 ∧
      r.1.linesSize ≤ b.linesSize + wireNodeConst * vs.length }
  | [], _, _ =>
      ⟨(b, fun _ => 0), Nat.le_refl _, fun _ _ => rfl, (fun _ h => by cases h), Nat.le_add_right _ _⟩
  | v :: vs, hEq, hMux =>
      withSub (buildGuardedEqMap b t mEnv curEnv cEnv pEnv eqMap vs
          (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
          (fun x hx => hMux x (List.mem_cons_of_mem _ hx))) fun rRec hRec =>
      have hEq0 := hEq v List.mem_cons_self
      withW (buildGuardedEqOne rRec.1 t (mEnv v) (curEnv v) (cEnv v) (pEnv v) (eqMap v)
          (Nat.lt_of_lt_of_le hEq0.1 hRec.1) ((hRec.2.1 _ hEq0.1).trans hEq0.2)
          (mem_muxLayer_hyp hMux List.mem_cons_self)) fun b1 i1 hle1 hold1 hlt1 hg1 hsz1 =>
      ⟨(b1, fun x => if x = v then i1 else rRec.2 x), Nat.le_trans hRec.1 hle1,
        fun k hk => (hold1 k (Nat.lt_of_lt_of_le hk hRec.1)).trans (hRec.2.1 k hk),
        fun x hx => by
          dsimp only; rcases Decidable.em (x = v) with rfl | hne
          · simp only [↓reduceIte]; exact ⟨hlt1, hg1⟩
          · simp only [hne, ↓reduceIte]
            have hp := hRec.2.2.1 x ((List.mem_cons.mp hx).resolve_left hne)
            have hm := step_mono_old hle1 hold1 hp.1
            exact ⟨hm.1, hm.2.trans hp.2⟩,
        le_add_chain2 hRec.2.2.2 hsz1 (by rw [List.length_cons, Nat.mul_succ])⟩
termination_by structural vs _ _ => vs

private theorem updateEqOne_bound :
    43 + 3 * wireSchemaMaxSize * 1 + 3 * wireSchemaMaxSize * 1 ≤ wireNodeConst := by decide

private def updateEqOne {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs) (t mv curV candV prevV iEq iT : Nat)
    (hiEq : iEq < b.steps.length) (hiT : iT < b.steps.length)
    (hgEq : b.lines.getD iEq pformLang.botForm = (PForm.var mv).iff (PForm.var curV))
    (hgT : b.lines.getD iT pformLang.botForm = PForm.var t)
    (hmMux : (PForm.var curV).iff
      (PForm.iteForm (PForm.var t).neg (PForm.var candV) (PForm.var prevV)) ∈
      pefExtHyps base defs) :
    PWIdx base defs b ((PForm.var mv).iff (PForm.var prevV)) wireNodeConst :=
  withR (wirePushHyp b _ hmMux) fun bH hltH holdH hgH hszH =>
  have mT := step_mono_lt hltH holdH hiT
  let σIF : Nat → PForm := fun v =>
    if v = 0 then PForm.var curV else if v = 1 then PForm.var t
    else if v = 2 then PForm.var candV else PForm.var prevV
  withR (wirePushSchema2 bH wireIteNegFalse σIF le1_1
      (formSize_ite4 le1_1 le1_1 le1_1 le1_1)
      wireIteNegFalse_le (bH.steps.length - 1) iT (sub_one_lt_of_lt hltH) mT.1 hgH (mT.2.trans hgT))
      fun bIF hltIF holdIF hgIF hszIF =>
  have mEq1 := step_mono_lt hltH holdH hiEq
  have mEq2 := step_mono_lt hltIF holdIF mEq1.1
  let σTr : Nat → PForm := fun v =>
    if v = 0 then PForm.var mv else if v = 1 then PForm.var curV else PForm.var prevV
  withR (wirePushSchema2 bIF wireIffTrans σTr le1_1
      (formSize_ite3 le1_1 le1_1 le1_1) wireIffTrans_le
      iEq (bIF.steps.length - 1) mEq2.1 (sub_one_lt_of_lt hltIF)
      (mEq2.2.trans (mEq1.2.trans hgEq)) hgIF) fun bTr hltTr holdTr hgTr hszTr =>
  have hszH' : bH.linesSize ≤ b.linesSize + 43 := hszH
  ⟨(bTr, bTr.steps.length - 1),
    Nat.le_of_lt (lt_trans3 hltH hltIF hltTr),
    fun _ hk =>
      have k1 := step_mono_lt hltH holdH hk
      have k2 := step_mono_lt hltIF holdIF k1.1
      have k3 := step_mono_lt hltTr holdTr k2.1
      k3.2.trans (k2.2.trans k1.2),
    sub_one_lt_of_lt hltTr, hgTr,
    le_add_chain3 hszH' hszIF hszTr (by decide)⟩

private def updateEqMap {base : Nat} {defs : List PForm}
    (b : PEFBuilder base defs)
    (t iT : Nat) (hiT : iT < b.steps.length) (hgT : b.lines.getD iT pformLang.botForm = PForm.var t)
    (mEnv curEnv cEnv pEnv eqMap : Nat → Nat) :
    (vs : List Nat) →
    EqMapInv b mEnv curEnv vs eqMap →
    MuxLayerDef base defs vs t cEnv pEnv curEnv →
    { r : PEFBuilder base defs × (Nat → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ k < b.steps.length, r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
      EqMapInv r.1 mEnv pEnv vs r.2 ∧
      r.1.linesSize ≤ b.linesSize + wireNodeConst * vs.length }
  | [], _, _ =>
      ⟨(b, fun _ => 0), Nat.le_refl _, fun _ _ => rfl, (fun _ h => by cases h), Nat.le_add_right _ _⟩
  | v :: vs, hEq, hMux =>
      withSub (updateEqMap b t iT hiT hgT mEnv curEnv cEnv pEnv eqMap vs
          (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
          (fun x hx => hMux x (List.mem_cons_of_mem _ hx))) fun rRec hRec =>
      have hEq0 := hEq v List.mem_cons_self
      withW (updateEqOne rRec.1 t (mEnv v) (curEnv v) (cEnv v) (pEnv v) (eqMap v) iT
          (Nat.lt_of_lt_of_le hEq0.1 hRec.1) (Nat.lt_of_lt_of_le hiT hRec.1)
          ((hRec.2.1 _ hEq0.1).trans hEq0.2) ((hRec.2.1 _ hiT).trans hgT)
          (mem_muxLayer_hyp hMux List.mem_cons_self)) fun b1 i1 hle1 hold1 hlt1 hg1 hsz1 =>
      ⟨(b1, fun x => if x = v then i1 else rRec.2 x), Nat.le_trans hRec.1 hle1,
        fun k hk => (hold1 k (Nat.lt_of_lt_of_le hk hRec.1)).trans (hRec.2.1 k hk),
        fun x hx => by
          dsimp only; rcases Decidable.em (x = v) with rfl | hne
          · simp only [↓reduceIte]; exact ⟨hlt1, hg1⟩
          · simp only [hne, ↓reduceIte]
            have hp := hRec.2.2.1 x ((List.mem_cons.mp hx).resolve_left hne)
            have hm := step_mono_old hle1 hold1 hp.1
            exact ⟨hm.1, hm.2.trans hp.2⟩,
        le_add_chain2 hRec.2.2.2 hsz1 (by rw [List.length_cons, Nat.mul_succ])⟩
termination_by structural vs _ _ => vs

private theorem unpeelOneMuxEntry_bound (n m : Nat) :
    wireNodeConst * n + wireNodeConst * m + 3 * wireSchemaMaxSize * 1 + wireNodeConst * n ≤
      wireNodeConst * (2 * n + m + 1) := by
  have h3 : 3 * wireSchemaMaxSize * 1 ≤ wireNodeConst := by dsimp only [wireNodeConst]; omega
  simp only [Nat.mul_add, Nat.mul_one, Nat.two_mul]; omega

private def unpeelOneMuxEntry {base : Nat} {defs : List PForm}
    (vs : List Nat) (Lk : PForm) (hLkVars : ∀ v, Lk.occursIn v = true → v ∈ vs)
    (mEnv curEnv : Nat → Nat) (mainTree : WireTree)
    (hMainMatch : mainTree.Matches base defs mEnv Lk)
    (b : PEFBuilder base defs)
    (iMain : Nat) (hiMain : iMain < b.steps.length)
    (hgMain : b.lines.getD iMain pformLang.botForm = PForm.var mainTree.root)
    (eqMap : Nat → Nat) (hEq : EqMapInv b mEnv curEnv vs eqMap)
    (e : MuxEntry) (heCur : e.muxWires = curEnv)
    (heMatch : e.testTree.Matches base defs e.candEnv Lk)
    (heMux : MuxLayerDef base defs vs e.testTree.root e.candEnv e.prevEnv e.muxWires) :
    { r : PEFBuilder base defs × Nat × (Nat → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ j < b.steps.length, r.1.lines.getD j pformLang.botForm = b.lines.getD j pformLang.botForm) ∧
      r.2.1 < r.1.steps.length ∧
      r.1.lines.getD r.2.1 pformLang.botForm = PForm.var e.testTree.root ∧
      EqMapInv r.1 mEnv e.prevEnv vs r.2.2 ∧
      r.1.linesSize ≤ b.linesSize + wireNodeConst * (2 * vs.length + Lk.formSize + 1) } :=
  have heMux' : MuxLayerDef base defs vs e.testTree.root e.candEnv e.prevEnv curEnv := heCur ▸ heMux
  withSub (buildGuardedEqMap b e.testTree.root mEnv curEnv e.candEnv e.prevEnv eqMap vs hEq heMux')
      fun ⟨bG, gMap⟩ hGres =>
  let G := (PForm.var e.testTree.root).neg
  withW (proveGuardedWireCongr G (formSize_var_neg_le_three _) mEnv e.candEnv bG gMap Lk mainTree e.testTree
      hMainMatch heMatch (fun v hv => hGres.2.2.1 v (hLkVars v hv))) fun bC iC hleC holdC hltC hgC hszC =>
  have mMain := step_mono_old hleC holdC (Nat.lt_of_lt_of_le hiMain hGres.1)
  let σF : Nat → PForm := fun v => if v = 0 then PForm.var mainTree.root else PForm.var e.testTree.root
  withR (wirePushSchema2 bC wireMuxFinish σF le1_1
      (formSize_ite2 le1_1 le1_1) wireMuxFinish_le
      iC iMain hltC mMain.1 hgC (mMain.2.trans ((hGres.2.1 _ hiMain).trans hgMain)))
      fun bF hltF holdF hgF hszF =>
  have hEqF : EqMapInv bF mEnv curEnv vs eqMap := fun v hv =>
    have h0 := hEq v hv
    have h2 := step_mono_old hleC holdC (Nat.lt_of_lt_of_le h0.1 hGres.1)
    have h3 := step_mono_lt hltF holdF h2.1
    ⟨h3.1, h3.2.trans (h2.2.trans ((hGres.2.1 _ h0.1).trans h0.2))⟩
  withSub (updateEqMap bF e.testTree.root (bF.steps.length - 1) (sub_one_lt_of_lt hltF) hgF
      mEnv curEnv e.candEnv e.prevEnv eqMap vs hEqF heMux') fun ⟨bU, eqMapU⟩ hU =>
  ⟨(bU, bF.steps.length - 1, eqMapU),
    Nat.le_trans hGres.1 (Nat.le_trans hleC (Nat.le_trans (Nat.le_of_lt hltF) hU.1)),
    fun j hj =>
      have j2 := step_mono_old hleC holdC (Nat.lt_of_lt_of_le hj hGres.1)
      have j3 := step_mono_lt hltF holdF j2.1
      (hU.2.1 j j3.1).trans (j3.2.trans (j2.2.trans (hGres.2.1 j hj))),
    Nat.lt_of_lt_of_le (sub_one_lt_of_lt hltF) hU.1,
    (hU.2.1 _ (sub_one_lt_of_lt hltF)).trans hgF, hU.2.2.1,
    le_add_chain4 hGres.2.2.2 hszC hszF hU.2.2.2 (unpeelOneMuxEntry_bound vs.length Lk.formSize)⟩

private def updDMap (dmap : Nat → Nat → Bool → Nat) (k r : Nat) (sl : Bool) (val : Nat) :
    Nat → Nat → Bool → Nat :=
  fun k' r' sl' => if k' = k ∧ r' = r ∧ sl' = sl then val else dmap k' r' sl'

private theorem updDMap_ne_k (dmap : Nat → Nat → Bool → Nat) (k r : Nat) (sl : Bool) (val : Nat)
    {k' r' : Nat} {sl' : Bool} (h : k' ≠ k) :
    updDMap dmap k r sl val k' r' sl' = dmap k' r' sl' := by
  dsimp only [updDMap]; split
  · next hc => exact False.elim (h hc.1)
  · rfl

private theorem updDMap_ne_pair (dmap : Nat → Nat → Bool → Nat) (k r : Nat) (sl : Bool) (val : Nat)
    {r' : Nat} {sl' : Bool} (h : (r, sl) ≠ (r', sl')) :
    updDMap dmap k r sl val k r' sl' = dmap k r' sl' := by
  dsimp only [updDMap]; split
  · next hc => exact False.elim (h (Prod.ext hc.2.1.symm hc.2.2.symm))
  · rfl

private theorem updDMap_self (dmap : Nat → Nat → Bool → Nat) (k r : Nat) (sl : Bool) (val : Nat) :
    updDMap dmap k r sl val k r sl = val := by
  dsimp only [updDMap]; split
  · rfl
  · next hc => exact False.elim (hc ⟨rfl, rfl, rfl⟩)

private def wireUnpeelMuxChain {base : Nat} {defs : List PForm}
    (steps : List SFStep) (lines : List PForm) (vs : List Nat) (plans : Nat → LinePlan)
    (k : Nat) (hLkVars : ∀ v, (lines.getD k PForm.bot).occursIn v = true → v ∈ vs)
    (mEnv : Nat → Nat) (mainTree : WireTree)
    (hMainMatch : mainTree.Matches base defs mEnv (lines.getD k PForm.bot))
    (ch : List MuxEntry) (curEnv : Nat → Nat)
    (hCh : ChainValid base defs steps lines vs plans k curEnv ch)
    (b : PEFBuilder base defs)
    (iMain : Nat) (hiMain : iMain < b.steps.length)
    (hgMain : b.lines.getD iMain pformLang.botForm = PForm.var mainTree.root)
    (eqMap : Nat → Nat) (hEq : EqMapInv b mEnv curEnv vs eqMap)
    (dmap : Nat → Nat → Bool → Nat) :
    { r : PEFBuilder base defs × (Nat → Nat → Bool → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ j < b.steps.length, r.1.lines.getD j pformLang.botForm = b.lines.getD j pformLang.botForm) ∧
      (∀ k' r' sl', k' ≠ k → r.2 k' r' sl' = dmap k' r' sl') ∧
      (∀ r' sl', (∀ e ∈ ch, (e.refStep, e.slot) ≠ (r', sl')) → r.2 k r' sl' = dmap k r' sl') ∧
      (∀ e ∈ ch, r.2 k e.refStep e.slot < r.1.steps.length ∧
        r.1.lines.getD (r.2 k e.refStep e.slot) pformLang.botForm = PForm.var e.testTree.root) ∧
      r.1.linesSize ≤
        b.linesSize + ch.length * (wireNodeConst * (2 * vs.length + (lines.getD k PForm.bot).formSize + 1)) } :=
  match ch, hCh with
  | [], _ =>
      ⟨(b, dmap), Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
        (fun _ h => by cases h), Nat.le_add_right _ _⟩
  | e :: rest, hCh =>
      withSub (unpeelOneMuxEntry vs (lines.getD k PForm.bot) hLkVars mEnv curEnv mainTree
          hMainMatch b iMain hiMain hgMain eqMap hEq e hCh.1 hCh.2.1.2.2.1 hCh.2.1.2.2.2.1)
          fun ⟨b1, iTest, eqMap1⟩ h1 =>
      withSub (wireUnpeelMuxChain steps lines vs plans k hLkVars mEnv mainTree hMainMatch
          rest e.prevEnv hCh.2.2.2 b1 iMain (Nat.lt_of_lt_of_le hiMain h1.1)
          ((h1.2.1 _ hiMain).trans hgMain) eqMap1 h1.2.2.2.2.1 (updDMap dmap k e.refStep e.slot iTest))
          fun ⟨b2, dmap2⟩ h2 =>
      ⟨(b2, dmap2), Nat.le_trans h1.1 h2.1,
        fun j hj => (h2.2.1 j (Nat.lt_of_lt_of_le hj h1.1)).trans (h1.2.1 j hj),
        fun k' r' sl' hne => (h2.2.2.1 k' r' sl' hne).trans (updDMap_ne_k _ _ _ _ _ hne),
        fun r' sl' hneAll =>
          (h2.2.2.2.1 r' sl' (fun x hx => hneAll x (List.mem_cons_of_mem _ hx))).trans
            (updDMap_ne_pair _ _ _ _ _ (hneAll e List.mem_cons_self)),
        fun e' he' => (List.mem_cons.mp he').elim
          (fun h => by
            subst h; rw [(h2.2.2.2.1 e'.refStep e'.slot hCh.2.2.1).trans (updDMap_self _ _ _ _ _)]
            exact ⟨Nat.lt_of_lt_of_le h1.2.2.1 h2.1, (h2.2.1 _ h1.2.2.1).trans h1.2.2.2.1⟩)
          (h2.2.2.2.2.1 e'),
        le_add_chain2 h1.2.2.2.2.2 h2.2.2.2.2.2 (by rw [List.length_cons, Nat.succ_mul rest.length, Nat.add_comm])⟩
termination_by structural ch

private def findMuxEntryOfExists (r : Nat) (sl : Bool) :
    (ch : List MuxEntry) → (∃ e ∈ ch, e.refStep = r ∧ e.slot = sl) →
    { e : MuxEntry // e ∈ ch ∧ e.refStep = r ∧ e.slot = sl }
  | [], hex => False.elim (by rcases hex with ⟨_, h, _⟩; cases h)
  | e :: rest, hex =>
      if h : e.refStep = r ∧ e.slot = sl then
        ⟨e, List.mem_cons_self, h.1, h.2⟩
      else
        have hex' : ∃ e' ∈ rest, e'.refStep = r ∧ e'.slot = sl := by
          rcases hex with ⟨e', he', h1, h2⟩
          rcases List.mem_cons.mp he' with rfl | hmem
          · exact absurd ⟨h1, h2⟩ h
          · exact ⟨e', hmem, h1, h2⟩
        let res := findMuxEntryOfExists r sl rest hex'
        ⟨res.1, List.mem_cons_of_mem _ res.2.1, res.2.2⟩

private theorem chainValid_mem_entry {base : Nat} {defs : List PForm} {steps : List SFStep}
    {lines : List PForm} {vs : List Nat} {plans : Nat → LinePlan} {k : Nat} :
    ∀ {curEnv : Nat → Nat} {ch : List MuxEntry},
      ChainValid base defs steps lines vs plans k curEnv ch →
      ∀ e ∈ ch, MuxEntryValid base defs steps lines vs plans k e
  | _, [], _, _, h => False.elim (by cases h)
  | _, e :: rest, hCh, e', he' => by
      rcases List.mem_cons.mp he' with rfl | hrest
      · exact hCh.2.1
      · exact chainValid_mem_entry hCh.2.2.2 e' hrest

private abbrev DMapValid {base : Nat} {defs : List PForm} (plans : Nat → LinePlan)
    (b : PEFBuilder base defs)
    (done : Nat) (dmap : Nat → Nat → Bool → Nat) : Prop :=
  ∀ k < done, ∀ e ∈ (plans k).chain,
    dmap k e.refStep e.slot < b.steps.length ∧
    b.lines.getD (dmap k e.refStep e.slot) pformLang.botForm = PForm.var e.testTree.root

private def runForwardStepMain {base : Nat} {defs : List PForm}
    (steps : List SFStep) (hval : sfStepsValid [] steps = true) (vs : List Nat)
    (plans : Nat → LinePlan) (hPlans : AllPlansValid base defs steps (sfRun [] steps) vs plans 0)
    (b : PEFBuilder base defs) (dmap : Nat → Nat → Bool → Nat) (k : Nat) (hk : k < steps.length)
    (hDMap : DMapValid plans b k dmap)
    (hlinesLen : (sfRun [] steps).length = steps.length)
    (hLkSz : ((sfRun [] steps).getD k PForm.bot).formSize ≤ PForm.listFormSize (sfRun [] steps)) :
    PWIdx base defs b (PForm.var (plans k).mainTree.root)
      (wireAxConst * PForm.listFormSize (sfRun [] steps)) := by
  have hspec := sfRun_step_spec steps hval k hk
  have hPlk := hPlans k (Nat.zero_le k) hk
  cases hst : steps[k]'hk with
  | axK φ ψ =>
      have hEq : (sfRun [] steps).getD k PForm.bot = φ.imp (ψ.imp φ) := by
        have h1 := hspec.2.1; rw [hst] at h1; exact h1
      let d := wireDeriveK (plans k).mainEnv b φ ψ (plans k).mainTree (hEq ▸ hPlk.2.1)
      exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
        le_add_of_le d.2.2.2.2.2 (Nat.mul_le_mul_left _ (hEq ▸ hLkSz))⟩
  | axS φ ψ χ =>
      have hEq : (sfRun [] steps).getD k PForm.bot = (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)) := by
        have h1 := hspec.2.1; rw [hst] at h1; exact h1
      let d := wireDeriveS (plans k).mainEnv b φ ψ χ (plans k).mainTree (hEq ▸ hPlk.2.1)
      exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
        le_add_of_le d.2.2.2.2.2 (Nat.mul_le_mul_left _ (hEq ▸ hLkSz))⟩
  | axDN φ =>
      have hEq : (sfRun [] steps).getD k PForm.bot = φ.neg.neg.imp φ := by
        have h1 := hspec.2.1; rw [hst] at h1; exact h1
      let d := wireDeriveDN (plans k).mainEnv b φ (plans k).mainTree (hEq ▸ hPlk.2.1)
      exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
        le_add_of_le d.2.2.2.2.2 (Nat.mul_le_mul_left _ (hEq ▸ hLkSz))⟩
  | mp i j =>
      have hv0 := hspec.1; rw [hst] at hv0
      simp only [SFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv0
      have hi : i < k := hspec.2.2.1 ▸ hv0.1.1
      have hj : j < k := hspec.2.2.1 ▸ hv0.1.2
      have hprevI := hspec.2.2.2 i hi; have hprevJ := hspec.2.2.2 j hj
      have hstGetD : steps.getD k (.axDN PForm.bot) = .mp i j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hst]
      cases hLi : (sfRun [] steps).getD i PForm.bot with
      | var _ => rw [hprevI, hLi] at hv0; cases hv0.2
      | bot => rw [hprevI, hLi] at hv0; cases hv0.2
      | imp α β =>
          rw [hprevI, hLi] at hv0
          have hLj : (sfRun [] steps).getD j PForm.bot = α := hprevJ ▸ of_decide_eq_true hv0.2
          have hLk : (sfRun [] steps).getD k PForm.bot = β := by
            have h1 := hspec.2.1; rw [hst, SFStep.formula, hprevI, hLi] at h1; exact h1
          have hPli := hPlans i (Nat.zero_le i) (Nat.lt_trans hi hk)
          have hPlj := hPlans j (Nat.zero_le j) (Nat.lt_trans hj hk)
          have hexI := hPli.2.2.2.2 (k, false)
            (mem_refsForLine_of_step steps hi hk (by rw [hstGetD]; simp [refsForStep]))
          have hexJ := hPlj.2.2.2.2 (k, true)
            (mem_refsForLine_of_step steps hj hk (by rw [hstGetD]; simp [refsForStep]))
          let rImp := findMuxEntryOfExists k false (plans i).chain hexI
          let rAnt := findMuxEntryOfExists k true (plans j).chain hexJ
          have hvI := chainValid_mem_entry hPli.2.2.1 rImp.1 rImp.2.1
          have hvJ := chainValid_mem_entry hPlj.2.2.1 rAnt.1 rAnt.2.1
          have hcEnvI : rImp.1.candEnv = (plans k).mainEnv := by
            have h5 := hvI.2.2.2.2; rw [rImp.2.2.1, hstGetD] at h5; exact h5
          have hcEnvJ : rAnt.1.candEnv = (plans k).mainEnv := by
            have h5 := hvJ.2.2.2.2; rw [rAnt.2.2.1, hstGetD] at h5; exact h5
          have hdmI := hDMap i hi rImp.1 rImp.2.1; rw [rImp.2.2.1, rImp.2.2.2] at hdmI
          have hdmJ := hDMap j hj rAnt.1 rAnt.2.1; rw [rAnt.2.2.1, rAnt.2.2.2] at hdmJ
          have hmI : rImp.1.testTree.Matches base defs (plans k).mainEnv (α.imp β) := hcEnvI ▸ hLi ▸ hvI.2.2.1
          have hmJ : rAnt.1.testTree.Matches base defs (plans k).mainEnv α := hcEnvJ ▸ hLj ▸ hvJ.2.2.1
          have hLiSz := hLi ▸ formSize_getD_le_listFormSize (sfRun [] steps) i (hlinesLen ▸ Nat.lt_trans hi hk)
          let d := wireDeriveMP (plans k).mainEnv b α β rImp.1.testTree rAnt.1.testTree
            (plans k).mainTree hmI hmJ (hLk ▸ hPlk.2.1) (dmap i k false) (dmap j k true) hdmI.1 hdmJ.1 hdmI.2 hdmJ.2
          exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, le_add_of_le d.2.2.2.2.2 (Nat.mul_le_mul_left _ hLiSz)⟩
  | subst i σ =>
      have hv0 := hspec.1; rw [hst] at hv0
      have hi : i < k := hspec.2.2.1 ▸ of_decide_eq_true hv0
      have hprevI := hspec.2.2.2 i hi
      have hLk : (sfRun [] steps).getD k PForm.bot = ((sfRun [] steps).getD i PForm.bot).subst σ := by
        have h1 := hspec.2.1; rw [hst, SFStep.formula, hprevI] at h1; exact h1
      have hstGetD : steps.getD k (.axDN PForm.bot) = .subst i σ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hst]
      have hPli := hPlans i (Nat.zero_le i) (Nat.lt_trans hi hk)
      have hexI := hPli.2.2.2.2 (k, false) (mem_refsForLine_of_step steps hi hk (by rw [hstGetD]; simp [refsForStep]))
      let rPrem := findMuxEntryOfExists k false (plans i).chain hexI
      have hvI := chainValid_mem_entry hPli.2.2.1 rPrem.1 rPrem.2.1
      have hSub := hvI.2.2.2.2; rw [rPrem.2.2.1, hstGetD] at hSub
      have hdmI := hDMap i hi rPrem.1 rPrem.2.1; rw [rPrem.2.2.1, rPrem.2.2.2] at hdmI
      let d := wireDeriveSubst rPrem.1.candEnv (plans k).mainEnv σ rPrem.1.candTrees b
        ((sfRun [] steps).getD i PForm.bot) rPrem.1.testTree (plans k).mainTree
        hvI.2.2.1 (hLk ▸ hPlk.2.1) hSub (dmap i k false) hdmI.1 hdmI.2
      exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
        le_add_of_le d.2.2.2.2.2 (Nat.mul_le_mul_left _ (hLk ▸ hLkSz))⟩



private theorem runForwardStep_dmap_old {base : Nat} {defs : List PForm}
    {plans : Nat → LinePlan} {b0 b1 b2 b3 : PEFBuilder base defs}
    {dmap dmap' : Nat → Nat → Bool → Nat} {k : Nat}
    (hMain1 : b0.steps.length ≤ b1.steps.length)
    (hMain2 : ∀ j < b0.steps.length, b1.lines.getD j pformLang.botForm = b0.lines.getD j pformLang.botForm)
    (hEq1 : b1.steps.length ≤ b2.steps.length)
    (hEq2 : ∀ j < b1.steps.length, b2.lines.getD j pformLang.botForm = b1.lines.getD j pformLang.botForm)
    (hUnp1 : b2.steps.length ≤ b3.steps.length)
    (hUnp2 : ∀ j < b2.steps.length, b3.lines.getD j pformLang.botForm = b2.lines.getD j pformLang.botForm)
    (hUnpOld : ∀ k' r' sl', k' ≠ k → dmap' k' r' sl' = dmap k' r' sl')
    (hUnpNew : ∀ e ∈ (plans k).chain, dmap' k e.refStep e.slot < b3.steps.length ∧
      b3.lines.getD (dmap' k e.refStep e.slot) pformLang.botForm = PForm.var e.testTree.root)
    (hDMap : DMapValid plans b0 k dmap) :
    DMapValid plans b3 (k + 1) dmap' := by
  intro k' hk' e he
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | rfl
  · rw [hUnpOld k' e.refStep e.slot (Nat.ne_of_lt hlt)]
    have h0 := hDMap k' hlt e he
    have j1 : dmap k' e.refStep e.slot < b1.steps.length := Nat.lt_of_lt_of_le h0.1 hMain1
    have j2 : dmap k' e.refStep e.slot < b2.steps.length := Nat.lt_of_lt_of_le j1 hEq1
    exact ⟨Nat.lt_of_lt_of_le j2 hUnp1,
      (hUnp2 _ j2).trans ((hEq2 _ j1).trans ((hMain2 _ h0.1).trans h0.2))⟩
  · exact hUnpNew e he

private def runForwardStep {base : Nat} {defs : List PForm}
    (steps : List SFStep) (hval : sfStepsValid [] steps = true)
    (vs : List Nat) (hvsAll : ∀ φ ∈ sfRun [] steps, ∀ v, φ.occursIn v = true → v ∈ vs)
    (plans : Nat → LinePlan) (hPlans : AllPlansValid base defs steps (sfRun [] steps) vs plans 0)
    (b : PEFBuilder base defs) (dmap : Nat → Nat → Bool → Nat) (k : Nat) (hk : k < steps.length)
    (hDMap : DMapValid plans b k dmap) :
    let S := PForm.listFormSize (sfRun [] steps)
    { r : PEFBuilder base defs × Nat × (Nat → Nat → Bool → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ j < b.steps.length, r.1.lines.getD j pformLang.botForm = b.lines.getD j pformLang.botForm) ∧
      r.2.1 < r.1.steps.length ∧
      r.1.lines.getD r.2.1 pformLang.botForm = PForm.var (plans k).mainTree.root ∧
      DMapValid plans r.1 (k + 1) r.2.2 ∧
      r.1.linesSize ≤ b.linesSize +
        (wireAxConst * S + wireSchemaMaxSize * vs.length +
          2 * steps.length * (wireNodeConst * (2 * vs.length + S + 1))) } :=
  have hlinesLen : (sfRun [] steps).length = steps.length :=
    (sfRun_length [] steps).trans (by rw [List.length_nil, Nat.zero_add])
  have hPlk := hPlans k (Nat.zero_le k) hk
  have hlt : k < (sfRun [] steps).length := hlinesLen.symm ▸ hk
  have hLkSz : ((sfRun [] steps).getD k PForm.bot).formSize ≤ PForm.listFormSize (sfRun [] steps) :=
    formSize_getD_le_listFormSize (sfRun [] steps) k hlt
  have hLkMem : (sfRun [] steps).getD k PForm.bot ∈ sfRun [] steps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  -- Step 1: derive PForm.var (plans k).mainTree.root
  withW (runForwardStepMain steps hval vs plans hPlans b dmap k hk hDMap hlinesLen hLkSz)
      fun b1 iMain hle1 hold1 hlt1 hg1 hsz1 =>
  -- Step 2: initEqMap + wireUnpeelMuxChain
  withSub (initEqMap b1 (plans k).mainEnv vs) fun ⟨b2, eqMap⟩ h2 =>
  have hiMain1 : iMain < b2.steps.length := Nat.lt_of_lt_of_le hlt1 h2.1
  have hgMain1 : b2.lines.getD iMain pformLang.botForm = PForm.var (plans k).mainTree.root :=
    (h2.2.1 _ hlt1).trans hg1
  withSub (wireUnpeelMuxChain steps (sfRun [] steps) vs plans k (hvsAll _ hLkMem)
      (plans k).mainEnv (plans k).mainTree hPlk.2.1 (plans k).chain (plans k).mainEnv hPlk.2.2.1
      b2 iMain hiMain1 hgMain1 eqMap h2.2.2.1 dmap) fun ⟨b3, dmap'⟩ h3 =>
  ⟨(b3, iMain, dmap'), Nat.le_trans hle1 (Nat.le_trans h2.1 h3.1),
    fun j hj =>
      have j1 := step_mono_old hle1 hold1 hj
      have j2 : j < b2.steps.length := Nat.lt_of_lt_of_le j1.1 h2.1
      (h3.2.1 j j2).trans ((h2.2.1 j j1.1).trans j1.2),
    Nat.lt_of_lt_of_le hiMain1 h3.1,
    (h3.2.1 _ hiMain1).trans hgMain1,
    runForwardStep_dmap_old hle1 hold1 h2.1 h2.2.1 h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.2.1 hDMap,
    le_add_chain3 hsz1 h2.2.2.2 h3.2.2.2.2.2
      (Nat.add_le_add_left (Nat.mul_le_mul hPlk.2.2.2.1
        (Nat.mul_le_mul_left wireNodeConst (Nat.add_le_add_right (Nat.add_le_add_left hLkSz _) 1))) _)⟩

private def runForwardLoop {base : Nat} {defs : List PForm}
    (steps : List SFStep) (hval : sfStepsValid [] steps = true)
    (vs : List Nat) (hvsAll : ∀ φ ∈ sfRun [] steps, ∀ v, φ.occursIn v = true → v ∈ vs)
    (plans : Nat → LinePlan) (hPlans : AllPlansValid base defs steps (sfRun [] steps) vs plans 0) :
    (done : Nat) → (hdone : done ≤ steps.length) →
    let S := PForm.listFormSize (sfRun [] steps)
    { r : PEFBuilder base defs × Nat × (Nat → Nat → Bool → Nat) //
      DMapValid plans r.1 done r.2.2 ∧
      (∀ _ : 0 < done, r.2.1 < r.1.steps.length ∧
        r.1.lines.getD r.2.1 pformLang.botForm = PForm.var (plans (done - 1)).mainTree.root) ∧
      r.1.linesSize ≤ done *
        (wireAxConst * S + wireSchemaMaxSize * vs.length +
          2 * steps.length * (wireNodeConst * (2 * vs.length + S + 1))) }
  | 0, _ =>
      ⟨(GFBuilder.empty pformLang stdPFormRules (pefExtHyps base defs), 0, fun _ _ _ => 0),
        fun _ h => False.elim (Nat.not_lt_zero _ h), fun h => False.elim (Nat.lt_irrefl 0 h),
        Nat.zero_le _⟩
  | k + 1, hk1 =>
      let prev := runForwardLoop steps hval vs hvsAll plans hPlans k (Nat.le_of_succ_le hk1)
      let st := runForwardStep steps hval vs hvsAll plans hPlans prev.1.1 prev.1.2.2 k hk1 prev.2.1
      ⟨st.1, st.2.2.2.2.2.1, fun _ => ⟨st.2.2.2.1, st.2.2.2.2.1⟩,
        Nat.le_trans st.2.2.2.2.2.2 (Nat.succ_mul k _ ▸ Nat.add_le_add_right prev.2.2.2 _)⟩
termination_by structural done _ => done

/-! ### Top-Level Dowd (1985) / Krajíček–Pudlák (1989) `SF ≤_p EF` Translation -/

/-- Explicit polynomial constant for the backwards-MUX `SF ≤_p EF` translation (`O(S^4)`). -/
def sfToEFConst : Nat :=
  20 * wireAxConst + 4000

private theorem gfBuilder_toDeriv_proofSize {hyps : List PForm} {goal : PForm}
    (b : GFB hyps) (hne : b.steps ≠ [])
    (hlast : b.lines.getD (b.steps.length - 1) pformLang.botForm = goal) :
    (b.toDeriv hne hlast).proofSize = b.linesSize := rfl

private theorem eqRec_proofSize {hyps₁ hyps₂ : List PForm} {goal : PForm}
    (h : hyps₁ = hyps₂) (d : GenFregeDeriv stdPFormRules hyps₁ goal) :
    (h ▸ d).proofSize = d.proofSize := by
  subst h; rfl

private theorem sfToEF_poly_arith (s vsLen S : Nat) (h1 : s ≤ S) (h2 : vsLen ≤ S) (h3 : 1 ≤ S) :
    43 * (vsLen + S + (s - 1) * (2 * s * (vsLen * S + S + vsLen) + S)) +
    (s * (wireAxConst * S + wireSchemaMaxSize * vsLen +
      2 * s * (wireNodeConst * (2 * vsLen + S + 1))) +
      wireNodeConst * S * S + (2 * wireSchemaMaxSize + 1) * S) ≤
    sfToEFConst * (S + 1) ^ 4 := by
  have hS1 : S ≤ S + 1 := Nat.le_succ S
  have hS2 : S * S ≤ (S + 1) ^ 2 := Nat.pow_two (S + 1) ▸ Nat.mul_le_mul hS1 hS1
  have hS3 : S * S * S ≤ (S + 1) ^ 3 := (Nat.pow_succ (S + 1) 2).symm ▸ Nat.mul_le_mul hS2 hS1
  have hS4 : S * S * S * S ≤ (S + 1) ^ 4 := (Nat.pow_succ (S + 1) 3).symm ▸ Nat.mul_le_mul hS3 hS1
  have hPow2 : S * S ≤ (S + 1) ^ 4 := Nat.le_trans hS2 (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
  have hPow3 : S * S * S ≤ (S + 1) ^ 4 := Nat.le_trans hS3 (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
  have hSS : S ≤ S * S := Nat.le_mul_of_pos_left S h3
  have hSSS : S ≤ S * S * S := Nat.le_trans hSS (Nat.le_mul_of_pos_right _ h3)
  have hPow1 : S ≤ (S + 1) ^ 4 := Nat.le_trans hSSS hPow3
  have hExt1 : vsLen * S + S + vsLen ≤ 3 * (S * S) := by have := Nat.mul_le_mul_right S h2; omega
  have hExt2 : 2 * s * (vsLen * S + S + vsLen) + S ≤ 7 * (S * S * S) := by
    have h2s := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) hExt1
    have h6 : 2 * S * (3 * (S * S)) = 6 * (S * S * S) := by
      rw [Nat.mul_assoc 2 S, Nat.mul_left_comm S 3, ← Nat.mul_assoc 2 3, Nat.mul_assoc S S S]
    omega
  have hExt3 : (s - 1) * (2 * s * (vsLen * S + S + vsLen) + S) ≤ 7 * (S * S * S * S) := by
    have hm := Nat.mul_le_mul (by omega : s - 1 ≤ S) hExt2
    have heq : S * (7 * (S * S * S)) = 7 * (S * S * S * S) := by rw [Nat.mul_left_comm, Nat.mul_comm S]
    omega
  have hStep : wireAxConst * S + wireSchemaMaxSize * vsLen +
      2 * s * (wireNodeConst * (2 * vsLen + S + 1)) ≤ 10 * wireAxConst * (S * S) := by
    have h1a := Nat.mul_le_mul_left wireAxConst hSS
    have h2a := Nat.le_trans (Nat.mul_le_mul (by decide : wireSchemaMaxSize ≤ wireAxConst) h2) h1a
    have h3a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1)
      (Nat.mul_le_mul_left wireNodeConst (by omega : 2 * vsLen + S + 1 ≤ 4 * S))
    have heq : 2 * S * (wireNodeConst * (4 * S)) = 8 * wireNodeConst * (S * S) := by
      rw [Nat.mul_left_comm wireNodeConst 4 S, ← Nat.mul_assoc, Nat.mul_right_comm 2 S 4,
        Nat.mul_assoc (2 * 4) S, Nat.mul_left_comm S wireNodeConst S, ← Nat.mul_assoc]
    have h4a := Nat.mul_le_mul_right (S * S) (Nat.mul_le_mul_left 8 (by decide : wireNodeConst ≤ wireAxConst))
    have h10 : wireAxConst * (S * S) + wireAxConst * (S * S) + 8 * wireAxConst * (S * S) =
        10 * wireAxConst * (S * S) := by rw [Nat.mul_assoc 8, Nat.mul_assoc 10]; omega
    omega
  have hLoop : s * (wireAxConst * S + wireSchemaMaxSize * vsLen +
      2 * s * (wireNodeConst * (2 * vsLen + S + 1))) ≤ 10 * wireAxConst * (S + 1) ^ 4 :=
    Nat.le_trans (Nat.mul_le_mul h1 hStep) (by
      rw [show S * (10 * wireAxConst * (S * S)) = 10 * wireAxConst * (S * S * S) by
        rw [Nat.mul_left_comm, Nat.mul_assoc S S S]]
      exact Nat.mul_le_mul_left _ hPow3)
  have hUnr1 : wireNodeConst * S * S ≤ wireAxConst * (S + 1) ^ 4 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul (by decide : wireNodeConst ≤ wireAxConst) hPow2
  have hUnr2 := Nat.mul_le_mul (by decide : 2 * wireSchemaMaxSize + 1 ≤ wireAxConst) hPow1
  have hFin := Nat.mul_le_mul_right ((S + 1) ^ 4) (by decide : 400 + 12 * wireAxConst ≤ sfToEFConst)
  have h400 : 43 * (vsLen + S + (s - 1) * (2 * s * (vsLen * S + S + vsLen) + S)) ≤ 400 * (S + 1) ^ 4 := by
    have := Nat.mul_le_mul_left 43
      (by omega : vsLen + S + (s - 1) * (2 * s * (vsLen * S + S + vsLen) + S) ≤ 9 * (S + 1) ^ 4)
    omega
  have h12e : (400 + 12 * wireAxConst) * (S + 1) ^ 4 =
      400 * (S + 1) ^ 4 + 10 * wireAxConst * (S + 1) ^ 4 + wireAxConst * (S + 1) ^ 4 + wireAxConst * (S + 1) ^ 4 := by
    simp only [Nat.add_mul, Nat.mul_assoc]; omega
  omega

private theorem occursIn_of_mem_pformVars {v : Nat} : ∀ {φ : PForm}, v ∈ pformVars φ → φ.occursIn v = true
  | .var _ => fun h => by rw [List.mem_singleton.mp h]; exact decide_eq_true rfl
  | .bot => fun h => by cases h
  | .imp _ _ => fun h => by
      simp only [PForm.occursIn, Bool.or_eq_true]
      exact (List.mem_append.mp h).elim (fun h1 => Or.inl (occursIn_of_mem_pformVars h1))
        (fun h2 => Or.inr (occursIn_of_mem_pformVars h2))

private theorem sfToEF_vsLt {lines : List PForm} :
    ∀ v ∈ collectLinesVars lines, v < maxVarOfLines lines := fun _ hv =>
  (List.mem_flatMap.mp hv).elim fun _ ⟨hφ, hvp⟩ =>
    Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn (occursIn_of_mem_pformVars hvp)) (mem_maxVarOfLines hφ)

private theorem sfToEF_ext_defs_bound {base : Nat} {defs0 defs1 defs2 : List PForm}
    {vsLen lastSz S sLen : Nat}
    (hL0 : defs0.length = vsLen) (hS0 : ∀ d ∈ defs0, d.formSize ≤ 1)
    (hL1 : defs1.length ≤ lastSz) (hS1 : ∀ d ∈ defs1, d.formSize ≤ 3) (hLast : lastSz ≤ S)
    (hL2 : defs2.length ≤ (sLen - 1) * (2 * sLen * (vsLen * S + S + vsLen) + S))
    (hS2 : ∀ d ∈ defs2, d.formSize ≤ 17) :
    PForm.listFormSize (pefExtHyps base (defs0 ++ defs1 ++ defs2)) ≤
      43 * (vsLen + S + (sLen - 1) * (2 * sLen * (vsLen * S + S + vsLen) + S)) := by
  have hLen : (defs0 ++ defs1 ++ defs2).length ≤
      vsLen + S + (sLen - 1) * (2 * sLen * (vsLen * S + S + vsLen) + S) := by
    rw [List.length_append, List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq hL0) (Nat.le_trans hL1 hLast)) hL2
  exact Nat.le_trans (pefExtHyps_listFormSize_le base _ 17 fun d hd =>
    (List.mem_append.mp hd).elim
      (fun h01 => (List.mem_append.mp h01).elim
        (fun h0 => Nat.le_trans (hS0 d h0) (by decide))
        (fun h1 => Nat.le_trans (hS1 d h1) (by decide)))
      (hS2 d)) (Nat.mul_le_mul_left 43 hLen)

private def sfToEFWithBound {goal : PForm} (π : SFDeriv goal) :
    { π' : PEFDeriv [] goal // π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4 } :=
  let lines := sfRun [] π.steps
  let S := PForm.listFormSize lines
  let base := maxVarOfLines lines
  have hbase : 1 ≤ base := maxVarOfLines_pos lines
  let vs := collectLinesVars lines
  have hlinesLen : lines.length = π.steps.length :=
    (sfRun_length [] π.steps).trans (by rw [List.length_nil, Nat.zero_add])
  have hsPos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hLastLt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hsPos Nat.one_pos
  have hGoalMem : goal ∈ lines := by
    have hlt : π.steps.length - 1 < lines.length := hlinesLen ▸ hLastLt
    rw [← π.last_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hGoalLt : goal.maxVarSucc ≤ base := mem_maxVarOfLines hGoalMem
  have hvsAll : ∀ φ ∈ lines, ∀ v, φ.occursIn v = true → v ∈ vs :=
    fun _ hφ _ hv => mem_collectLinesVars_of_mem hφ hv
  -- Phase 1A: base layer a^{(s-1)} and mainTree_{s-1}
  let ea0 : ExtAlloc base := ⟨[], trivial⟩
  withSub (allocBaseEnv hbase ea0 vs sfToEF_vsLt) fun bEnvR hbEnv =>
  withSub (compileWire bEnvR.1 bEnvR.2 hbEnv.2.1 (lines.getD (π.steps.length - 1) PForm.bot))
      fun cwR hcw =>
  let planLast : LinePlan := ⟨bEnvR.2, cwR.2, []⟩
  let plans0 : Nat → LinePlan := fun i => if i = π.steps.length - 1 then planLast else defaultLinePlan
  have hbEnv1 : ∀ v, bEnvR.2 v < cwR.1.nextVar := fun v =>
    hcw.1.elim fun _ ⟨hm, _⟩ => nextVar_mono hm (hbEnv.2.1 v)
  have hInv0 : AllPlansValid base cwR.1.defs π.steps lines vs plans0 (π.steps.length - 1) := by
    intro k hk1 hk2
    have hkeq : k = π.steps.length - 1 := Nat.le_antisymm (Nat.le_pred_of_lt hk2) hk1
    subst hkeq; simp only [plans0, ↓reduceIte, planLast]
    refine ⟨hbEnv1, hcw.2.2, trivial, Nat.zero_le _, ?_⟩
    intro p hp
    have hdrop : π.steps.drop (π.steps.length - 1 + 1) = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_eq (Nat.sub_add_cancel hsPos).symm)
    simp only [refsForLine, hdrop, refsAux] at hp; cases hp
  -- Phase 1B: backwards loop for k = s - 2 down to 0
  withSub (buildAllPlansLoop hbase π.steps π.valid vs hvsAll bEnvR.2
      (π.steps.length - 1) hLastLt cwR.1 hbEnv1 plans0 hInv0) fun pAll hpAll =>
  -- Phase 2: forward loop + goal unrolling
  withSub (runForwardLoop π.steps π.valid vs hvsAll pAll.2 hpAll.2.2 π.steps.length (Nat.le_refl _))
      fun fwd hfwd =>
  have hLastPlan : pAll.2 (π.steps.length - 1) = planLast := by
    have h := hpAll.2.1 (π.steps.length - 1) (Nat.le_refl _) hLastLt
    simp only [plans0, ↓reduceIte] at h; exact h
  have hLastMatch : (pAll.2 (π.steps.length - 1)).mainTree.Matches base pAll.1.defs
      (pAll.2 (π.steps.length - 1)).mainEnv goal :=
    (congrArg (WireTree.Matches base pAll.1.defs (pAll.2 (π.steps.length - 1)).mainEnv · _) π.last_eq).mp
      (hpAll.2.2 (π.steps.length - 1) (Nat.zero_le _) hLastLt).2.1
  have hLastVars : ∀ v, goal.occursIn v = true →
      (PForm.var ((pAll.2 (π.steps.length - 1)).mainEnv v)).iff (PForm.var v) ∈ pefExtHyps base pAll.1.defs := by
    intro v hv; rw [hLastPlan]; dsimp only [planLast]
    rcases hbEnv.2.2 v (hvsAll goal hGoalMem v hv) with ⟨j, hj, hw, hd⟩
    rcases hcw.1 with ⟨m1, hm1, _, _⟩; rcases hpAll.1 with ⟨m2, hm2, _, _⟩
    have hj' : j < pAll.1.defs.length := by
      rw [hm2, hm1, List.length_append, List.length_append]
      exact Nat.lt_of_lt_of_le hj (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    rw [hw, ← hd]
    simpa only [hm2, hm1, List.append_assoc, List.getElem_append_left hj] using
      mem_pefExtHyps_getElem base pAll.1.defs j hj'
  withW (unrollWireToFormula (pAll.2 (π.steps.length - 1)).mainEnv fwd.1 goal
      (pAll.2 (π.steps.length - 1)).mainTree hLastMatch hLastVars)
      fun bUnr iUnr hleUnr holdUnr hltUnr hgUnr hszUnr =>
  have hLastDerived := hfwd.2.1 hsPos
  have mLast := step_mono_old hleUnr holdUnr hLastDerived.1
  have hGoalPos : 1 ≤ goal.formSize := PForm.formSize_pos goal
  withR (wireApplyIffMPRes bUnr (PForm.var (pAll.2 (π.steps.length - 1)).mainTree.root) goal
      hGoalPos hGoalPos (Nat.le_refl _) iUnr fwd.2.1 hltUnr mLast.1 hgUnr (mLast.2.trans hLastDerived.2))
      fun bFin hltFin _ hgFin hszFin =>
  have hExtHypsEq : pefExtHyps base pAll.1.defs = pefExtHyps base pAll.1.defs ++ [] := (List.append_nil _).symm
  have hFinNe : bFin.steps ≠ [] := fun h => by have := hltFin; rw [h] at this; exact Nat.not_lt_zero _ this
  let drv0 : GenFregeDeriv stdPFormRules (pefExtHyps base pAll.1.defs) goal := bFin.toDeriv hFinNe hgFin
  ⟨⟨base, pAll.1.defs, fun _ h => False.elim (by cases h), hGoalLt, pAll.1.extValid, hExtHypsEq ▸ drv0⟩, by
    rcases hbEnv.1 with ⟨m0, hm0, hl0, hs0⟩; rcases hcw.1 with ⟨m1, hm1, hl1, hs1⟩
    rcases hpAll.1 with ⟨m2, hm2, hl2, hs2⟩
    have hLastSz := formSize_getD_le_listFormSize lines (π.steps.length - 1) (hlinesLen ▸ hLastLt)
    have hDefEq : pAll.1.defs = m0 ++ m1 ++ m2 := by simp only [hm2, hm1, hm0, ea0, List.nil_append, List.append_assoc]
    have hExtSz := hDefEq ▸ sfToEF_ext_defs_bound hl0 hs0 hl1 hs1 hLastSz hl2 hs2 (base := base)
    have hGoalSz : goal.formSize ≤ S := π.last_eq ▸ hLastSz
    have hBodySz := Nat.le_trans (le_add_of_le hszFin (Nat.mul_le_mul_left _ hGoalSz))
      (Nat.add_le_add_right (Nat.le_trans (le_add_of_le hszUnr
        (Nat.mul_le_mul (Nat.mul_le_mul_left wireNodeConst hGoalSz) hGoalSz))
        (Nat.add_le_add_right hfwd.2.2 _)) _)
    have hArith := sfToEF_poly_arith π.steps.length vs.length S π.proofLines_le_proofSize
      (collectLinesVars_length_le lines) π.proofSize_pos
    dsimp only [PEFDeriv.proofSize]
    rw [eqRec_proofSize hExtHypsEq, gfBuilder_toDeriv_proofSize]
    exact Nat.le_trans (Nat.add_le_add hExtSz hBodySz) hArith⟩

/-- **Dowd (1985) / Krajíček–Pudlák (1989) `SF ≤_p EF` Translation:**
explicitly compiles any closed Substitution Frege derivation `π : SFDeriv goal` into a closed
Extended Frege derivation `PEFDeriv [] goal` via backwards-MUX extension wires. -/
def sfToEF {goal : PForm} (π : SFDeriv goal) : PEFDeriv [] goal :=
  (sfToEFWithBound π).1

/-- **Dowd (1985) / Krajíček–Pudlák (1989) (`EF` `p`-Simulates `SF`, `[propext, Quot.sound]`):**
every closed Substitution Frege proof `π` translates to an Extended Frege proof of the same formula
with explicit quartic formula-size bound `≤ sfToEFConst * (π.proofSize + 1) ^ 4`. -/
theorem ef_p_simulates_sf {goal : PForm} (π : SFDeriv goal) :
    (sfToEF π).proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4 :=
  (sfToEFWithBound π).2

end PNP.ExtendedAndSubstitutionFrege
