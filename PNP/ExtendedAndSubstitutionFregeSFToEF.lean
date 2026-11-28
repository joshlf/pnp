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

set_option maxHeartbeats 400000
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
  let d1 : FDeriv Γ (A.imp (H.imp (B.imp PForm.bot))) := eqSwapApp Γ A (B.imp PForm.bot)
  let d2 : FDeriv Γ (B.imp ((H.imp (B.imp PForm.bot)).imp (H.imp PForm.bot))) :=
    fDeriv_comp (eqCompSchema Γ H (B.imp PForm.bot) PForm.bot) (eqSwapApp Γ B PForm.bot)
  fDeriv_comp (eqFlip d2) d1

private def eqTinyAndIntro {Γ : List PForm} {A B : PForm}
    (dA : FDeriv Γ A) (dB : FDeriv Γ B) : FDeriv Γ (A.and B) :=
  .mp (.mp (eqAndIntroSchema Γ A B) dA) dB

private def eqTinyAndElimL : FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 0)) :=
  let A := PForm.var 0; let B := PForm.var 1
  let d1 : FDeriv [] (A.neg.imp (A.imp (B.imp PForm.bot))) :=
    .mp (eqCompSchema [] A PForm.bot (B.imp PForm.bot)) (fDeriv_efq [] (B.imp PForm.bot))
  let d2 : FDeriv [] ((A.and B).imp A.neg.neg) :=
    .mp (eqFlip (eqCompSchema [] A.neg (A.imp (B.imp PForm.bot)) PForm.bot)) d1
  fDeriv_comp (.axDN [] A) d2

private def eqTinyAndElimR : FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 1)) :=
  let A := PForm.var 0; let B := PForm.var 1
  let d1 : FDeriv [] (B.neg.imp (A.imp (B.imp PForm.bot))) := .axK [] B.neg A
  let d2 : FDeriv [] ((A.and B).imp B.neg.neg) :=
    .mp (eqFlip (eqCompSchema [] B.neg (A.imp (B.imp PForm.bot)) PForm.bot)) d1
  fDeriv_comp (.axDN [] B) d2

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
  let d1 : FDeriv [] (P.imp ((Q.imp A).imp ((Q.imp B).imp (Q.imp C)))) :=
    fDeriv_liftImp P (eqLiftBin Q dC)
  let d2 : FDeriv [] (P.imp ((Q.imp B).imp (Q.imp C))) :=
    .mp (.mp (.axS [] P (Q.imp A) _) d1) dA
  .mp (.mp (.axS [] P (Q.imp B) (Q.imp C)) d2) dB

private def wireIffTrans :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp
      (((PForm.var 1).iff (PForm.var 2)).imp ((PForm.var 0).iff (PForm.var 2)))) :=
  let v0 := PForm.var 0; let v1 := PForm.var 1; let v2 := PForm.var 2
  let mp01 : FDeriv [] ((v0.iff v1).imp (v0.imp v1)) := wireIffMP
  let mpr01 : FDeriv [] ((v0.iff v1).imp (v1.imp v0)) := wireIffMPR
  let mp12 : FDeriv [] ((v1.iff v2).imp (v1.imp v2)) :=
    wireIffMP.subst (fun v => if v = 0 then v1 else v2)
  let mpr12 : FDeriv [] ((v1.iff v2).imp (v2.imp v1)) :=
    wireIffMPR.subst (fun v => if v = 0 then v1 else v2)
  let d02 : FDeriv [] ((v0.iff v1).imp ((v1.iff v2).imp (v0.imp v2))) :=
    let c1 : FDeriv [] ((v1.iff v2).imp ((v0.imp v1).imp (v0.imp v2))) :=
      fDeriv_comp (eqCompSchema [] v0 v1 v2) mp12
    let c2 : FDeriv [] ((v1.iff v2).imp ((v0.iff v1).imp (v0.imp v2))) :=
      fDeriv_comp (.mp (eqFlip (eqCompSchema [] (v0.iff v1) (v0.imp v1) (v0.imp v2))) mp01) c1
    eqFlip c2
  let d20 : FDeriv [] ((v0.iff v1).imp ((v1.iff v2).imp (v2.imp v0))) :=
    let c1 : FDeriv [] ((v0.iff v1).imp ((v2.imp v1).imp (v2.imp v0))) :=
      fDeriv_comp (eqCompSchema [] v2 v1 v0) mpr01
    fDeriv_comp (.mp (eqFlip (eqCompSchema [] (v1.iff v2) (v2.imp v1) (v2.imp v0))) mpr12) c1
  eqCombine2 d02 d20 (eqAndIntroSchema [] (v0.imp v2) (v2.imp v0))

private def eqImpCongrHalf (A A' B B' : PForm) :
    FDeriv [] ((A'.imp A).imp ((B.imp B').imp ((A.imp B).imp (A'.imp B')))) :=
  let pre : FDeriv [] ((A'.imp A).imp ((A.imp B).imp (A'.imp B))) := eqFlip (eqCompSchema [] A' A B)
  let post : FDeriv [] ((B.imp B').imp ((A'.imp B).imp (A'.imp B'))) := eqCompSchema [] A' B B'
  let d1 : FDeriv [] ((B.imp B').imp (((A.imp B).imp (A'.imp B)).imp ((A.imp B).imp (A'.imp B')))) :=
    fDeriv_comp (eqCompSchema [] (A.imp B) (A'.imp B) (A'.imp B')) post
  let d2 : FDeriv [] ((B.imp B').imp ((A'.imp A).imp ((A.imp B).imp (A'.imp B')))) :=
    fDeriv_comp (.mp (eqFlip (eqCompSchema [] (A'.imp A) ((A.imp B).imp (A'.imp B))
      ((A.imp B).imp (A'.imp B')))) pre) d1
  eqFlip d2

private def wireIffCongrImp :
    FDeriv [] (((PForm.var 0).iff (PForm.var 2)).imp (((PForm.var 1).iff (PForm.var 3)).imp
      (((PForm.var 0).imp (PForm.var 1)).iff ((PForm.var 2).imp (PForm.var 3))))) :=
  let v0 := PForm.var 0; let v1 := PForm.var 1; let v2 := PForm.var 2; let v3 := PForm.var 3
  let mp02 : FDeriv [] ((v0.iff v2).imp (v0.imp v2)) :=
    wireIffMP.subst (fun v => if v = 0 then v0 else v2)
  let mpr02 : FDeriv [] ((v0.iff v2).imp (v2.imp v0)) :=
    wireIffMPR.subst (fun v => if v = 0 then v0 else v2)
  let mp13 : FDeriv [] ((v1.iff v3).imp (v1.imp v3)) :=
    wireIffMP.subst (fun v => if v = 0 then v1 else v3)
  let mpr13 : FDeriv [] ((v1.iff v3).imp (v3.imp v1)) :=
    wireIffMPR.subst (fun v => if v = 0 then v1 else v3)
  let fwd : FDeriv [] ((v0.iff v2).imp ((v1.iff v3).imp ((v0.imp v1).imp (v2.imp v3)))) :=
    let c1 := fDeriv_comp (eqImpCongrHalf v0 v2 v1 v3) mpr02
    fDeriv_comp (.mp (eqFlip (eqCompSchema [] (v1.iff v3) (v1.imp v3) ((v0.imp v1).imp (v2.imp v3)))) mp13) c1
  let bwd : FDeriv [] ((v0.iff v2).imp ((v1.iff v3).imp ((v2.imp v3).imp (v0.imp v1)))) :=
    let c1 := fDeriv_comp (eqImpCongrHalf v2 v0 v3 v1) mp02
    fDeriv_comp (.mp (eqFlip (eqCompSchema [] (v1.iff v3) (v3.imp v1) ((v2.imp v3).imp (v0.imp v1)))) mpr13) c1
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
  let c := PForm.var 0; let t := PForm.var 1; let e := PForm.var 2
  let I := PForm.iteForm c t e
  let dEL : FDeriv [] (I.imp (c.imp t)) :=
    eqTinyAndElimL.subst (fun v => if v = 0 then c.imp t else c.neg.imp e)
  let fwd : FDeriv [] (c.imp (I.imp t)) := eqFlip dEL
  let dCT : FDeriv [] (c.imp (t.imp (c.imp t))) := fDeriv_liftImp c (.axK [] t c)
  let dNCE0 : FDeriv [] (c.imp (c.neg.imp e)) :=
    fDeriv_comp (.mp (eqCompSchema [] c.neg PForm.bot e) (fDeriv_efq [] e)) (eqSwapApp [] c PForm.bot)
  let dNCE : FDeriv [] (c.imp (t.imp (c.neg.imp e))) :=
    fDeriv_comp (.axK [] (c.neg.imp e) t) dNCE0
  let bwd : FDeriv [] (c.imp (t.imp I)) := eqCombine2 dCT dNCE (eqAndIntroSchema [] (c.imp t) (c.neg.imp e))
  .mp (.mp (.axS [] c (t.imp I) (I.iff t))
    (fDeriv_comp (eqAndIntroSchema [] (I.imp t) (t.imp I)) fwd)) bwd

private def wireIteFalse :
    FDeriv [] ((PForm.var 0).neg.imp
      ((PForm.iteForm (PForm.var 0) (PForm.var 1) (PForm.var 2)).iff (PForm.var 2))) :=
  let c := PForm.var 0; let t := PForm.var 1; let e := PForm.var 2
  let I := PForm.iteForm c t e
  let dER : FDeriv [] (I.imp (c.neg.imp e)) :=
    eqTinyAndElimR.subst (fun v => if v = 0 then c.imp t else c.neg.imp e)
  let fwd : FDeriv [] (c.neg.imp (I.imp e)) := eqFlip dER
  let dCT0 : FDeriv [] (c.neg.imp (c.imp t)) :=
    .mp (eqCompSchema [] c PForm.bot t) (fDeriv_efq [] t)
  let dCT : FDeriv [] (c.neg.imp (e.imp (c.imp t))) :=
    fDeriv_comp (.axK [] (c.imp t) e) dCT0
  let dNCE : FDeriv [] (c.neg.imp (e.imp (c.neg.imp e))) := fDeriv_liftImp c.neg (.axK [] e c.neg)
  let bwd : FDeriv [] (c.neg.imp (e.imp I)) := eqCombine2 dCT dNCE (eqAndIntroSchema [] (c.imp t) (c.neg.imp e))
  .mp (.mp (.axS [] c.neg (e.imp I) (I.iff e))
    (fDeriv_comp (eqAndIntroSchema [] (I.imp e) (e.imp I)) fwd)) bwd

private def wireDni : FDeriv [] ((PForm.var 0).imp (PForm.var 0).neg.neg) :=
  eqSwapApp [] (PForm.var 0) PForm.bot

private def wireIteNegTrue :
    FDeriv [] (((PForm.var 0).iff (PForm.iteForm (PForm.var 1).neg (PForm.var 2) (PForm.var 3))).imp
      ((PForm.var 1).neg.imp ((PForm.var 0).iff (PForm.var 2)))) :=
  let v0 := PForm.var 0; let v1 := PForm.var 1; let v2 := PForm.var 2; let v3 := PForm.var 3
  let I := PForm.iteForm v1.neg v2 v3
  let dIT : FDeriv [] (v1.neg.imp (I.iff v2)) :=
    wireIteTrue.subst (fun v => if v = 0 then v1.neg else if v = 1 then v2 else v3)
  let dGT : FDeriv [] ((v1.neg.imp (v0.iff I)).imp ((v1.neg.imp (I.iff v2)).imp (v1.neg.imp (v0.iff v2)))) :=
    wireGuardedTrans.subst (fun v => if v = 0 then v1.neg else if v = 1 then v0 else if v = 2 then I else v2)
  fDeriv_comp (.mp (eqFlip dGT) dIT) (.axK [] (v0.iff I) v1.neg)

private def wireIteNegFalse :
    FDeriv [] (((PForm.var 0).iff (PForm.iteForm (PForm.var 1).neg (PForm.var 2) (PForm.var 3))).imp
      ((PForm.var 1).imp ((PForm.var 0).iff (PForm.var 3)))) :=
  let v0 := PForm.var 0; let v1 := PForm.var 1; let v2 := PForm.var 2; let v3 := PForm.var 3
  let I := PForm.iteForm v1.neg v2 v3
  let dIF0 : FDeriv [] (v1.neg.neg.imp (I.iff v3)) :=
    wireIteFalse.subst (fun v => if v = 0 then v1.neg else if v = 1 then v2 else v3)
  let dIF : FDeriv [] (v1.imp (I.iff v3)) := fDeriv_comp dIF0 (wireDni.subst (fun _ => v1))
  let dGT : FDeriv [] ((v1.imp (v0.iff I)).imp ((v1.imp (I.iff v3)).imp (v1.imp (v0.iff v3)))) :=
    wireGuardedTrans.subst (fun v => if v = 0 then v1 else if v = 1 then v0 else if v = 2 then I else v3)
  fDeriv_comp (.mp (eqFlip dGT) dIF) (.axK [] (v0.iff I) v1)

private def wireMuxFinish :
    FDeriv [] (((PForm.var 1).neg.imp ((PForm.var 0).iff (PForm.var 1))).imp
      ((PForm.var 0).imp (PForm.var 1))) :=
  let w := PForm.var 0; let t := PForm.var 1
  let H := t.neg.imp (w.iff t)
  let d1 : FDeriv [] (H.imp (t.neg.imp (w.imp t))) := eqLiftUn t.neg wireIffMP
  let dContr : FDeriv [] ((t.neg.imp t).imp t) :=
    fDeriv_comp (.axDN [] t) (.mp (.axS [] t.neg t PForm.bot) (fDeriv_id [] t.neg))
  let dStep : FDeriv [] (H.imp (w.imp (t.neg.imp t))) :=
    let s1 : FDeriv [] ((t.neg.imp (w.imp t)).imp ((t.neg.imp w).imp (t.neg.imp t))) :=
      .axS [] t.neg w t
    let s2 : FDeriv [] ((t.neg.imp (w.imp t)).imp (w.imp (t.neg.imp t))) :=
      fDeriv_comp (.mp (eqFlip (eqCompSchema [] w (t.neg.imp w) (t.neg.imp t))) (.axK [] w t.neg)) s1
    fDeriv_comp s2 d1
  fDeriv_comp (eqLiftUn w dContr) dStep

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

private def wirePushSchema0 {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {T : PForm} (d : FDeriv [] T)
    (σ : Nat → PForm) {M : Nat} (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M)
    (hd : d.treeSize ≤ wireSchemaMaxSize) :
    WireRes hyps b (T.subst σ) (wireSchemaMaxSize * M) :=
  let d' : FDeriv hyps (T.subst σ) := (d.subst σ).weaken (fun _ h => by cases h)
  let b1 := b.pushFDeriv d'
  ⟨b1, b.pushFDeriv_steps_gt d', fun k hk => b.pushFDeriv_getD_old d' hk,
    b.pushFDeriv_getD_last d', by
      rw [b.pushFDeriv_linesSize d']
      have hw : d'.treeSize = (d.subst σ).treeSize := FDeriv.treeSize_weaken _ _
      have hs := FDeriv.treeSize_subst_le σ d M hM hσ
      have hmul : d.treeSize * M ≤ wireSchemaMaxSize * M := Nat.mul_le_mul_right M hd
      omega⟩

private theorem fDeriv_conclusion_le_treeSize {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ) :
    φ.formSize ≤ d.treeSize := by
  cases d with
  | hyp _ _ => exact Nat.le_refl _
  | axK _ _ => exact Nat.le_refl _
  | axS _ _ _ => exact Nat.le_refl _
  | axDN _ => exact Nat.le_refl _
  | mp _ _ => simp only [FDeriv.treeSize]; omega

private def wirePushSchema1 {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {P Q : PForm} (d : FDeriv [] (P.imp Q))
    (σ : Nat → PForm) {M : Nat} (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M)
    (hd : d.treeSize ≤ wireSchemaMaxSize)
    (iP : Nat) (hiP : iP < b.steps.length)
    (hgP : b.lines.getD iP pformLang.botForm = P.subst σ) :
    WireRes hyps b (Q.subst σ) (2 * wireSchemaMaxSize * M) :=
  let r1 := wirePushSchema0 b d σ hM hσ hd
  let b1 := r1.1
  have hiP1 : iP < b1.steps.length := Nat.lt_trans hiP r1.2.1
  have hgP1 : b1.lines.getD iP pformLang.botForm = P.subst σ := (r1.2.2.1 iP hiP).trans hgP
  let b2 := b1.pushMP (b1.steps.length - 1) iP (by have := r1.2.1; dsimp only [b1]; omega)
    hiP1 r1.2.2.2.1 hgP1
  have hb2len : b2.steps.length = b1.steps.length + 1 := gfPushMP_len _ _ _ _ _ _ _
  ⟨b2, by have := r1.2.1; dsimp only [b1] at hb2len; omega,
    fun k hk => (gfPushMP_old _ _ _ _ _ _ _ (Nat.lt_trans hk r1.2.1)).trans (r1.2.2.1 k hk),
    by
      rw [show b2.steps.length - 1 = b1.steps.length by omega]
      exact b1.pushMP_getD_new _ _ _ _ _ _,
    by
      have hs2 := b1.pushMP_linesSize (b1.steps.length - 1) iP
        (by have := r1.2.1; dsimp only [b1]; omega) hiP1 r1.2.2.2.1 hgP1
      have hs1 := r1.2.2.2.2
      have hQle : Q.formSize ≤ wireSchemaMaxSize := by
        have h1 := fDeriv_conclusion_le_treeSize d
        simp only [PForm.formSize] at h1; omega
      have hQsub : (Q.subst σ).formSize ≤ wireSchemaMaxSize * M :=
        Nat.le_trans (PForm.formSize_subst_le σ Q M hM (fun v _ => hσ v))
          (Nat.mul_le_mul_right M hQle)
      have h2m : 2 * wireSchemaMaxSize * M = wireSchemaMaxSize * M + wireSchemaMaxSize * M := by
        simp only [Nat.mul_assoc]; omega
      dsimp only [b2, b1] at hs2 hs1 ⊢; omega⟩

private def wirePushSchema2 {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {P Q R : PForm}
    (d : FDeriv [] (P.imp (Q.imp R)))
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
  let b2 := b1.pushMP (b1.steps.length - 1) iQ (by have := r1.2.1; dsimp only [b1]; omega)
    hiQ1 r1.2.2.2.1 hgQ1
  have hb2len : b2.steps.length = b1.steps.length + 1 := gfPushMP_len _ _ _ _ _ _ _
  ⟨b2, by have := r1.2.1; dsimp only [b1] at hb2len; omega,
    fun k hk => (gfPushMP_old _ _ _ _ _ _ _ (Nat.lt_trans hk r1.2.1)).trans (r1.2.2.1 k hk),
    by
      rw [show b2.steps.length - 1 = b1.steps.length by omega]
      exact b1.pushMP_getD_new _ _ _ _ _ _,
    by
      have hs2 := b1.pushMP_linesSize (b1.steps.length - 1) iQ
        (by have := r1.2.1; dsimp only [b1]; omega) hiQ1 r1.2.2.2.1 hgQ1
      have hs1 := r1.2.2.2.2
      have hRle : R.formSize ≤ wireSchemaMaxSize := by
        have h1 := fDeriv_conclusion_le_treeSize d
        simp only [PForm.formSize] at h1; omega
      have hRsub : (R.subst σ).formSize ≤ wireSchemaMaxSize * M :=
        Nat.le_trans (PForm.formSize_subst_le σ R M hM (fun v _ => hσ v))
          (Nat.mul_le_mul_right M hRle)
      have h3m : 3 * wireSchemaMaxSize * M = 2 * wireSchemaMaxSize * M + wireSchemaMaxSize * M := by
        simp only [Nat.mul_assoc]; omega
      dsimp only [b2, b1] at hs2 hs1 ⊢; omega⟩

/-- Push a hypothesis `φ ∈ hyps` onto `b` with `linesSize` overhead `φ.formSize`. -/
def wirePushHyp {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) (φ : PForm) (hm : φ ∈ hyps) :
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
    (b : GFBuilder pformLang stdPFormRules hyps) {A B : PForm}
    (iImp iAnt : Nat) (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp pformLang.botForm = A.imp B)
    (hg2 : b.lines.getD iAnt pformLang.botForm = A) :
    WireRes hyps b B B.formSize :=
  let b1 := b.pushMP iImp iAnt h1 h2 hg1 hg2
  have hlen : b1.steps.length = b.steps.length + 1 := gfPushMP_len _ _ _ _ _ _ _
  ⟨b1, by omega, fun k hk => gfPushMP_old _ _ _ _ _ _ _ hk,
    by rw [show b1.steps.length - 1 = b.steps.length by omega]; exact b.pushMP_getD_new _ _ _ _ _ _,
    by have hs := b.pushMP_linesSize iImp iAnt h1 h2 hg1 hg2; dsimp only [b1] at hs ⊢; omega⟩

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
    let ⟨_, hm2, _, _⟩ := r2.2.1; nextVar_mono hm2 r1.2.2.1
  have hDmax : ((PForm.var r1.1.2.root).imp (PForm.var r2.1.2.root)).maxVarSucc ≤ r2.1.1.nextVar := by
    simp only [PForm.maxVarSucc, Nat.max_le]
    exact ⟨hroot1, r2.2.2.1⟩
  let res := r2.1.1.alloc ((PForm.var r1.1.2.root).imp (PForm.var r2.1.2.root)) hDmax
  refine ⟨(res.1, .imp res.2 r1.1.2 r2.1.2), ?_, ?_, ?_⟩
  · rcases r1.2.1 with ⟨m1, hm1, hl1, hs1⟩
    rcases r2.2.1 with ⟨m2, hm2, hl2, hs2⟩
    refine ⟨m1 ++ m2 ++ [(PForm.var r1.1.2.root).imp (PForm.var r2.1.2.root)], ?_, ?_, ?_⟩
    · simp only [res, ExtAlloc.alloc_defs, hm2, hm1, List.append_assoc]
    · simp only [List.length_append, List.length_singleton, PForm.formSize]
      rw [Nat.add_comm 1 α.formSize, Nat.add_right_comm α.formSize 1 β.formSize]
      exact Nat.add_le_add_right (Nat.add_le_add hl1 hl2) 1
    · intro d hd
      rcases List.mem_append.mp hd with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hs1 d h1
        · exact hs2 d h2
      · rw [List.mem_singleton.mp h3]; exact Nat.le_refl 3
  · change res.2 < res.1.nextVar
    dsimp only [res, ExtAlloc.alloc, ExtAlloc.nextVar]
    rw [List.length_append, List.length_singleton]
    exact Nat.lt_succ_self _
  · rcases r2.2.1 with ⟨m2, hm2, _, _⟩
    have hlMatch : r1.1.2.Matches base res.1.defs env α := by
      have h := r1.2.2.2.append_right (more := m2 ++ [(PForm.var r1.1.2.root).imp (PForm.var r2.1.2.root)])
      simpa only [res, ExtAlloc.alloc_defs, hm2, List.append_assoc] using h
    have hrMatch : r2.1.2.Matches base res.1.defs env β := by
      have h := r2.2.2.2.append_right (more := [(PForm.var r1.1.2.root).imp (PForm.var r2.1.2.root)])
      simpa only [res, ExtAlloc.alloc_defs] using h
    exact ⟨⟨r2.1.1.defs.length, by
      simp only [res, ExtAlloc.alloc, List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
      rfl, by simp only [res, ExtAlloc.alloc, List.getElem_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem_cons_zero]⟩, hlMatch, hrMatch⟩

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
        let ⟨_, hm1, _, _⟩ := r1.2.1; nextVar_mono hm1 (henv v)
      let r2 := compileWire r1.1.1 env henv1 β
      compileWireImp ea env α β r1 r2

/-! ### Structural Wire Congruence, Equality, Substitution Equivalence, and Goal Unrolling -/

/-- Indexed result extending `b` with a derived line `r.2` equal to `φ` within `budget`. -/
abbrev WIdx (hyps : List PForm) (b : GFBuilder pformLang stdPFormRules hyps)
    (φ : PForm) (budget : Nat) :=
  { r : GFBuilder pformLang stdPFormRules hyps × Nat //
    b.steps.length ≤ r.1.steps.length ∧
    (∀ k < b.steps.length, r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
    r.2 < r.1.steps.length ∧
    r.1.lines.getD r.2 pformLang.botForm = φ ∧
    r.1.linesSize ≤ b.linesSize + budget }

private def WIdx.ofRes {hyps : List PForm} {b : GFBuilder pformLang stdPFormRules hyps}
    {φ : PForm} {budget : Nat} (r : WireRes hyps b φ budget) : WIdx hyps b φ budget :=
  ⟨(r.1, r.1.steps.length - 1), Nat.le_of_lt r.2.1, r.2.2.1,
    by dsimp only; have := r.2.1; omega, r.2.2.2.1, r.2.2.2.2⟩

/-- Push Hilbert axiom `K` (`A → B → A`) onto `b`. -/
def wirePushAxK {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) (A B : PForm) :
    WireRes hyps b (A.imp (B.imp A)) (A.imp (B.imp A)).formSize :=
  let d : FDeriv hyps (A.imp (B.imp A)) := .axK hyps A B
  let b1 := b.pushFDeriv d
  ⟨b1, b.pushFDeriv_steps_gt d, fun k hk => b.pushFDeriv_getD_old d hk,
    b.pushFDeriv_getD_last d, by rw [b.pushFDeriv_linesSize d]; exact Nat.le_refl _⟩

/-- Push Hilbert axiom `S` onto `b`. -/
def wirePushAxS {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) (A B C : PForm) :
    WireRes hyps b ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
      ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))).formSize :=
  let d : FDeriv hyps _ := .axS hyps A B C
  let b1 := b.pushFDeriv d
  ⟨b1, b.pushFDeriv_steps_gt d, fun k hk => b.pushFDeriv_getD_old d hk,
    b.pushFDeriv_getD_last d, by rw [b.pushFDeriv_linesSize d]; exact Nat.le_refl _⟩

/-- Push Hilbert double-negation axiom `DN` onto `b`. -/
def wirePushAxDN {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) (A : PForm) :
    WireRes hyps b (A.neg.neg.imp A) (A.neg.neg.imp A).formSize :=
  let d : FDeriv hyps _ := .axDN hyps A
  let b1 := b.pushFDeriv d
  ⟨b1, b.pushFDeriv_steps_gt d, fun k hk => b.pushFDeriv_getD_old d hk,
    b.pushFDeriv_getD_last d, by rw [b.pushFDeriv_linesSize d]; exact Nat.le_refl _⟩

private def wireLiftG {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) (G φ : PForm)
    (iφ : Nat) (hiφ : iφ < b.steps.length)
    (hgφ : b.lines.getD iφ pformLang.botForm = φ) :
    WireRes hyps b (G.imp φ) (3 * φ.formSize + 2 * G.formSize + 4) :=
  let rK := wirePushAxK b φ G
  let b1 := rK.1
  have hiφ1 : iφ < b1.steps.length := Nat.lt_trans hiφ rK.2.1
  have hgφ1 : b1.lines.getD iφ pformLang.botForm = φ := (rK.2.2.1 iφ hiφ).trans hgφ
  let rM := wirePushMP b1 (b1.steps.length - 1) iφ (by have := rK.2.1; dsimp only [b1]; omega)
    hiφ1 rK.2.2.2.1 hgφ1
  ⟨rM.1, Nat.lt_trans rK.2.1 rM.2.1,
    fun k hk => (rM.2.2.1 k (Nat.lt_trans hk rK.2.1)).trans (rK.2.2.1 k hk),
    rM.2.2.2.1, by
      have h1 : rK.1.linesSize ≤ b.linesSize + (φ.imp (G.imp φ)).formSize := rK.2.2.2.2
      have h2 : rM.1.linesSize ≤ rK.1.linesSize + (G.imp φ).formSize := rM.2.2.2.2
      simp only [PForm.formSize] at h1 h2 ⊢; omega⟩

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

/-- Preservation of prior lines across a `WIdx` extension. -/
theorem widx_mono_old {hyps : List PForm} {b : GFBuilder pformLang stdPFormRules hyps}
    {φ : PForm} {n : Nat} (r : WIdx hyps b φ n) {k : Nat} (hk : k < b.steps.length) :
    k < r.1.1.steps.length ∧ r.1.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm :=
  ⟨Nat.lt_of_lt_of_le hk r.2.1, r.2.2.1 k hk⟩

/-- Preservation of prior lines across a `WireRes` extension. -/
theorem wireRes_mono_old {hyps : List PForm} {b : GFBuilder pformLang stdPFormRules hyps}
    {φ : PForm} {n : Nat} (r : WireRes hyps b φ n) {k : Nat} (hk : k < b.steps.length) :
    k < r.1.steps.length ∧ r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm :=
  ⟨Nat.lt_trans hk r.2.1, r.2.2.1 k hk⟩

/-- Derive `B` as the last line of `b` from prior lines `A ↔ B` and `A`. -/
def wireApplyIffMPRes {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) (A B : PForm) {M : Nat}
    (hM : 1 ≤ M) (hA : A.formSize ≤ M) (hB : B.formSize ≤ M)
    (iIff iA : Nat) (hIff : iIff < b.steps.length) (hAi : iA < b.steps.length)
    (hgIff : b.lines.getD iIff pformLang.botForm = A.iff B)
    (hgA : b.lines.getD iA pformLang.botForm = A) :
    WireRes hyps b B ((2 * wireSchemaMaxSize + 1) * M) := by
  let σ : Nat → PForm := fun v => if v = 0 then A else B
  have hσ : ∀ v, (σ v).formSize ≤ M := fun v => by dsimp only [σ]; split <;> assumption
  let r1 := wirePushSchema1 b wireIffMP σ hM hσ wireIffMP_le iIff hIff hgIff
  have hmA := wireRes_mono_old r1 hAi
  let r2 := wirePushMP r1.1 (r1.1.steps.length - 1) iA (by have := r1.2.1; omega) hmA.1
    r1.2.2.2.1 (hmA.2.trans hgA)
  refine ⟨r2.1, Nat.lt_trans r1.2.1 r2.2.1,
    fun k hk => (r2.2.2.1 k (Nat.lt_trans hk r1.2.1)).trans (r1.2.2.1 k hk), r2.2.2.2.1, ?_⟩
  have h2 : r2.1.linesSize ≤ r1.1.linesSize + B.formSize := r2.2.2.2.2
  exact le_add_chain2 r1.2.2.2.2 h2 (by rw [Nat.add_mul, Nat.one_mul]; omega)

/-- Indexed version of `wireApplyIffMPRes`. -/
def wireApplyIffMP {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) (A B : PForm) {M : Nat}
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
def wireStepImpLift {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (A B : PForm) (w l r : Nat) {M : Nat}
    (hM : 1 ≤ M) (hA : A.formSize ≤ M) (hB : B.formSize ≤ M)
    (hw : ∃ j, ∃ hj : j < defs.length, w = base + j ∧
      defs[j]'hj = (PForm.var l).imp (PForm.var r))
    (iA iB : Nat) (hiA : iA < b.steps.length) (hiB : iB < b.steps.length)
    (hgA : b.lines.getD iA pformLang.botForm = A.iff (PForm.var l))
    (hgB : b.lines.getD iB pformLang.botForm = B.iff (PForm.var r)) :
    WIdx (pefExtHyps base defs) b ((A.imp B).iff (PForm.var w)) (wireStepConst * M) := by
  have hm : (PForm.var w).iff ((PForm.var l).imp (PForm.var r)) ∈ pefExtHyps base defs := by
    rcases hw with ⟨j, hj, rfl, hdef⟩
    rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj
  clear hw
  let σC : Nat → PForm := fun v =>
    if v = 0 then A else if v = 1 then B else if v = 2 then PForm.var l else PForm.var r
  have hσC : ∀ v, (σC v).formSize ≤ M := fun v => by
    dsimp only [σC]
    split; · exact hA
    split; · exact hB
    split <;> simp only [PForm.formSize] <;> omega
  let rC := wirePushSchema2 b wireIffCongrImp σC hM hσC wireIffCongrImp_le
    iA iB hiA hiB hgA hgB
  let rH := wirePushHyp rC.1 ((PForm.var w).iff ((PForm.var l).imp (PForm.var r))) hm
  let σS : Nat → PForm := fun v => if v = 0 then PForm.var w else (PForm.var l).imp (PForm.var r)
  have hσS : ∀ v, (σS v).formSize ≤ 3 := fun v => by
    dsimp only [σS]; split <;> (simp only [PForm.formSize]; decide)
  let rS := wirePushSchema1 rH.1 wireIffSymm σS (by decide) hσS wireIffSymm_le
    (rH.1.steps.length - 1) (by have := rH.2.1; omega) rH.2.2.2.1
  let σT : Nat → PForm := fun v =>
    if v = 0 then A.imp B else if v = 1 then (PForm.var l).imp (PForm.var r) else PForm.var w
  have hσT : ∀ v, (σT v).formSize ≤ 3 * M := fun v => by
    dsimp only [σT]
    split; · simp only [PForm.formSize]; omega
    split <;> simp only [PForm.formSize] <;> omega
  have hiC1 := wireRes_mono_old rH (by have := rC.2.1; omega : rC.1.steps.length - 1 < rC.1.steps.length)
  have hiC2 := wireRes_mono_old rS hiC1.1
  have hgC : rS.1.lines.getD (rC.1.steps.length - 1) pformLang.botForm =
      ((PForm.var 0).iff (PForm.var 1)).subst σT :=
    (hiC2.2.trans (hiC1.2.trans rC.2.2.2.1))
  let rT := wirePushSchema2 rS.1 wireIffTrans σT (by omega) hσT wireIffTrans_le
    (rC.1.steps.length - 1) (rS.1.steps.length - 1) hiC2.1 (by have := rS.2.1; omega) hgC rS.2.2.2.1
  refine ⟨(rT.1, rT.1.steps.length - 1),
    Nat.le_of_lt (Nat.lt_trans rC.2.1 (Nat.lt_trans rH.2.1 (Nat.lt_trans rS.2.1 rT.2.1))),
    fun k hk => ?_, by dsimp only; have := rT.2.1; omega, rT.2.2.2.1, ?_⟩
  · have hk1 := Nat.lt_trans hk rC.2.1
    have hk2 := Nat.lt_trans hk1 rH.2.1
    have hk3 := Nat.lt_trans hk2 rS.2.1
    exact (rT.2.2.1 k hk3).trans ((rS.2.2.1 k hk2).trans ((rH.2.2.1 k hk1).trans (rC.2.2.1 k hk)))
  · dsimp only
    have hH : rH.1.linesSize ≤ rC.1.linesSize + 15 := rH.2.2.2.2
    have hM1 : 2 * wireSchemaMaxSize * 3 ≤ 6 * wireSchemaMaxSize * M := by
      have : 6 * wireSchemaMaxSize * 1 ≤ 6 * wireSchemaMaxSize * M := Nat.mul_le_mul_left _ hM
      simp only [Nat.mul_assoc] at this ⊢; omega
    have h3 : 3 * wireSchemaMaxSize * (3 * M) = 9 * wireSchemaMaxSize * M := by
      simp only [Nat.mul_assoc]
      have hcomm : wireSchemaMaxSize * (3 * M) = 3 * (wireSchemaMaxSize * M) := by
        rw [Nat.mul_left_comm]
      rw [hcomm, ← Nat.mul_assoc]
    have hbound : 3 * wireSchemaMaxSize * M + 15 + 2 * wireSchemaMaxSize * 3 +
        3 * wireSchemaMaxSize * (3 * M) ≤ wireStepConst * M := by
      dsimp only [wireStepConst]
      rw [Nat.add_mul, h3]
      have h20 : 15 ≤ 20 * M := by omega
      simp only [Nat.mul_assoc] at hM1 ⊢; omega
    exact le_add_chain4 rC.2.2.2.2 hH rS.2.2.2.2 rT.2.2.2.2 hbound

/-- Push reflexivity `(var w) ↔ (var w)` onto `b`. -/
def wirePushIffRefl {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) (w : Nat) :
    WIdx hyps b ((PForm.var w).iff (PForm.var w)) wireSchemaMaxSize :=
  let r := wirePushSchema0 b wireIffRefl (fun _ => PForm.var w) (Nat.le_refl 1)
    (fun _ => Nat.le_refl 1) wireIffRefl_le
  ⟨(r.1, r.1.steps.length - 1), Nat.le_of_lt r.2.1, r.2.2.1, by dsimp only; have := r.2.1; omega,
    r.2.2.2.1, by dsimp only; exact le_add_of_le r.2.2.2.2 (by omega)⟩

/-- Derive `⊥ ↔ var w` from an extension definition `w ↔ ⊥`. -/
def wireBotToVarIff {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs)) (w : Nat)
    (hw : ∃ j, ∃ hj : j < defs.length, w = base + j ∧ defs[j]'hj = PForm.bot) :
    WIdx (pefExtHyps base defs) b (PForm.bot.iff (PForm.var w)) wireNodeConst := by
  have hm : (PForm.var w).iff PForm.bot ∈ pefExtHyps base defs := by
    rcases hw with ⟨j, hj, rfl, hdef⟩
    rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj
  clear hw
  let rH := wirePushHyp b ((PForm.var w).iff PForm.bot) hm
  let σS : Nat → PForm := fun v => if v = 0 then PForm.var w else PForm.bot
  have hσS : ∀ v, (σS v).formSize ≤ 1 := fun v => by dsimp only [σS]; split <;> rfl
  let rS := wirePushSchema1 rH.1 wireIffSymm σS (Nat.le_refl 1) hσS wireIffSymm_le
    (rH.1.steps.length - 1) (by have := rH.2.1; omega) rH.2.2.2.1
  refine ⟨(rS.1, rS.1.steps.length - 1), Nat.le_of_lt (Nat.lt_trans rH.2.1 rS.2.1),
    fun k hk => (rS.2.2.1 k (Nat.lt_trans hk rH.2.1)).trans (rH.2.2.1 k hk),
    by dsimp only; have := rS.2.1; omega, rS.2.2.2.1, ?_⟩
  dsimp only; have hH : rH.1.linesSize ≤ b.linesSize + 11 := rH.2.2.2.2
  exact le_add_chain2 hH rS.2.2.2.2 (by decide)

private def proveEqBotStep {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs)) (w₁ w₂ : Nat)
    (hw₁ : ∃ j, ∃ hj : j < defs.length, w₁ = base + j ∧ defs[j]'hj = PForm.bot)
    (hw₂ : ∃ j, ∃ hj : j < defs.length, w₂ = base + j ∧ defs[j]'hj = PForm.bot) :
    WIdx (pefExtHyps base defs) b ((PForm.var w₁).iff (PForm.var w₂)) (5 * wireSchemaMaxSize + 22) := by
  have hm1 : (PForm.var w₁).iff PForm.bot ∈ pefExtHyps base defs := by
    rcases hw₁ with ⟨j, hj, rfl, hdef⟩; rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj
  have hm2 : (PForm.var w₂).iff PForm.bot ∈ pefExtHyps base defs := by
    rcases hw₂ with ⟨j, hj, rfl, hdef⟩; rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj
  clear hw₁ hw₂
  let r1 := wirePushHyp b ((PForm.var w₁).iff PForm.bot) hm1
  let r2 := wirePushHyp r1.1 ((PForm.var w₂).iff PForm.bot) hm2
  let σS : Nat → PForm := fun v => if v = 0 then PForm.var w₂ else PForm.bot
  have hσS : ∀ v, (σS v).formSize ≤ 1 := fun v => by dsimp only [σS]; split <;> rfl
  let r3 := wirePushSchema1 r2.1 wireIffSymm σS (Nat.le_refl 1) hσS wireIffSymm_le
    (r2.1.steps.length - 1) (by have := r2.2.1; omega) r2.2.2.2.1
  let σT : Nat → PForm := fun v =>
    if v = 0 then PForm.var w₁ else if v = 1 then PForm.bot else PForm.var w₂
  have hσT : ∀ v, (σT v).formSize ≤ 1 := fun v => by
    dsimp only [σT]; split <;> try rfl
    split <;> rfl
  have hi1_r3 : r1.1.steps.length - 1 < r3.1.steps.length := by
    have := r1.2.1; have := r2.2.1; have := r3.2.1; omega
  have hg1_r3 : r3.1.lines.getD (r1.1.steps.length - 1) pformLang.botForm =
      ((PForm.var 0).iff (PForm.var 1)).subst σT := by
    rw [r3.2.2.1 _ (by have := r1.2.1; have := r2.2.1; omega),
      r2.2.2.1 _ (by have := r1.2.1; omega), r1.2.2.2.1]; rfl
  let r4 := wirePushSchema2 r3.1 wireIffTrans σT (Nat.le_refl 1) hσT wireIffTrans_le
    (r1.1.steps.length - 1) (r3.1.steps.length - 1) hi1_r3 (by have := r3.2.1; omega) hg1_r3 r3.2.2.2.1
  refine ⟨(r4.1, r4.1.steps.length - 1),
    by dsimp only; have := r1.2.1; have := r2.2.1; have := r3.2.1; have := r4.2.1; omega,
    fun k hk => (r4.2.2.1 k (Nat.lt_trans (Nat.lt_trans (Nat.lt_trans hk r1.2.1) r2.2.1) r3.2.1)).trans
      ((r3.2.2.1 k (Nat.lt_trans (Nat.lt_trans hk r1.2.1) r2.2.1)).trans
        ((r2.2.2.1 k (Nat.lt_trans hk r1.2.1)).trans (r1.2.2.1 k hk))),
    by dsimp only; have := r4.2.1; omega, r4.2.2.2.1, ?_⟩
  dsimp only; have h1 : r1.1.linesSize ≤ b.linesSize + 11 := r1.2.2.2.2
  have h2 : r2.1.linesSize ≤ r1.1.linesSize + 11 := r2.2.2.2.2
  have h3 : r3.1.linesSize ≤ r2.1.linesSize + 2 * wireSchemaMaxSize * 1 := r3.2.2.2.2
  have h4 : r4.1.linesSize ≤ r3.1.linesSize + 3 * wireSchemaMaxSize * 1 := r4.2.2.2.2
  exact le_add_chain4 h1 h2 h3 h4 (by omega)

private def proveGuardedBotStep {base : Nat} {defs : List PForm}
    (G : PForm) (hG : G.formSize ≤ 3)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs)) (w₁ w₂ : Nat)
    (hw₁ : ∃ j, ∃ hj : j < defs.length, w₁ = base + j ∧ defs[j]'hj = PForm.bot)
    (hw₂ : ∃ j, ∃ hj : j < defs.length, w₂ = base + j ∧ defs[j]'hj = PForm.bot) :
    WIdx (pefExtHyps base defs) b (G.imp ((PForm.var w₁).iff (PForm.var w₂))) wireNodeConst := by
  let r := proveEqBotStep b w₁ w₂ hw₁ hw₂
  let r5 := wireLiftG r.1.1 G ((PForm.var w₁).iff (PForm.var w₂)) r.1.2 r.2.2.2.1 r.2.2.2.2.1
  refine ⟨(r5.1, r5.1.steps.length - 1), Nat.le_trans r.2.1 (Nat.le_of_lt r5.2.1),
    fun k hk => (r5.2.2.1 k (Nat.lt_of_lt_of_le hk r.2.1)).trans (r.2.2.1 k hk),
    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) r5.2.1) Nat.one_pos, r5.2.2.2.1, ?_⟩
  dsimp only
  have h5 : r5.1.linesSize ≤ r.1.1.linesSize + (3 * 11 + 2 * G.formSize + 4) := r5.2.2.2.2
  exact le_add_chain2 r.2.2.2.2.2 h5 (Nat.le_trans (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hG) _) _) _) (by decide))

private def proveGuardedImpCombine {base : Nat} {defs : List PForm}
    (G : PForm) (hG : G.formSize ≤ 3)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (w₁ w₂ l₁ r₁ l₂ r₂ : Nat) {nL nR : Nat}
    (hw₁ : ∃ j, ∃ hj : j < defs.length, w₁ = base + j ∧
      defs[j]'hj = (PForm.var l₁).imp (PForm.var r₁))
    (hw₂ : ∃ j, ∃ hj : j < defs.length, w₂ = base + j ∧
      defs[j]'hj = (PForm.var l₂).imp (PForm.var r₂))
    (resL : WIdx (pefExtHyps base defs) b (G.imp ((PForm.var l₁).iff (PForm.var l₂))) nL)
    (resR : WIdx (pefExtHyps base defs) resL.1.1 (G.imp ((PForm.var r₁).iff (PForm.var r₂))) nR) :
    WIdx (pefExtHyps base defs) b (G.imp ((PForm.var w₁).iff (PForm.var w₂)))
      (wireNodeConst + nL + nR) := by
  have hm1 : (PForm.var w₁).iff ((PForm.var l₁).imp (PForm.var r₁)) ∈ pefExtHyps base defs := by
    rcases hw₁ with ⟨j, hj, rfl, hdef⟩
    rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj
  have hm2 : (PForm.var w₂).iff ((PForm.var l₂).imp (PForm.var r₂)) ∈ pefExtHyps base defs := by
    rcases hw₂ with ⟨j, hj, rfl, hdef⟩
    rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj
  clear hw₁ hw₂
  let bR := resR.1.1
  let iL := resL.1.2
  let iR := resR.1.2
  have hiL_bR : iL < bR.steps.length := Nat.lt_of_lt_of_le resL.2.2.2.1 resR.2.1
  have hgL_bR : bR.lines.getD iL pformLang.botForm = G.imp ((PForm.var l₁).iff (PForm.var l₂)) :=
    (resR.2.2.1 iL resL.2.2.2.1).trans resL.2.2.2.2.1
  -- Step 1: guarded imp congruence -> G → ((l₁→r₁) ↔ (l₂→r₂))
  let σC : Nat → PForm := fun v =>
    if v = 0 then G else if v = 1 then PForm.var l₁ else if v = 2 then PForm.var r₁
    else if v = 3 then PForm.var l₂ else PForm.var r₂
  have hσC : ∀ v, (σC v).formSize ≤ 3 := fun v => by
    dsimp only [σC]
    split; · exact hG
    split; · simp only [PForm.formSize]; omega
    split; · simp only [PForm.formSize]; omega
    split; · simp only [PForm.formSize]; omega
    simp only [PForm.formSize]; omega
  let sC := wirePushSchema2 bR wireGuardedCongrImp σC (by decide) hσC wireGuardedCongrImp_le
    iL iR hiL_bR resR.2.2.2.1 hgL_bR resR.2.2.2.2.1
  -- Step 2: hyp w₁ ↔ (l₁→r₁) and lift under G
  let sH1 := wirePushHyp sC.1 ((PForm.var w₁).iff ((PForm.var l₁).imp (PForm.var r₁))) hm1
  let sL1 := wireLiftG sH1.1 G ((PForm.var w₁).iff ((PForm.var l₁).imp (PForm.var r₁)))
    (sH1.1.steps.length - 1) (by have := sH1.2.1; omega) sH1.2.2.2.1
  -- Step 3: hyp w₂ ↔ (l₂→r₂), symm, lift under G
  let sH2 := wirePushHyp sL1.1 ((PForm.var w₂).iff ((PForm.var l₂).imp (PForm.var r₂))) hm2
  let σS : Nat → PForm := fun v =>
    if v = 0 then PForm.var w₂ else (PForm.var l₂).imp (PForm.var r₂)
  have hσS : ∀ v, (σS v).formSize ≤ 3 := fun v => by
    dsimp only [σS]; split <;> simp only [PForm.formSize] <;> omega
  let sS2 := wirePushSchema1 sH2.1 wireIffSymm σS (by decide) hσS wireIffSymm_le
    (sH2.1.steps.length - 1) (by have := sH2.2.1; omega) sH2.2.2.2.1
  let sL2 := wireLiftG sS2.1 G (((PForm.var l₂).imp (PForm.var r₂)).iff (PForm.var w₂))
    (sS2.1.steps.length - 1) (by have := sS2.2.1; omega) sS2.2.2.2.1
  -- Step 4: guarded transitivity: w₁ ↔ (l₁→r₁) ↔ (l₂→r₂)
  let σT1 : Nat → PForm := fun v =>
    if v = 0 then G else if v = 1 then PForm.var w₁
    else if v = 2 then (PForm.var l₁).imp (PForm.var r₁) else (PForm.var l₂).imp (PForm.var r₂)
  have hσT1 : ∀ v, (σT1 v).formSize ≤ 3 := fun v => by
    dsimp only [σT1]
    split; · exact hG
    split; · simp only [PForm.formSize]; omega
    split <;> simp only [PForm.formSize] <;> omega
  have hiL1_sL2 : sL1.1.steps.length - 1 < sL2.1.steps.length := by
    have := sL1.2.1; have := sH2.2.1; have := sS2.2.1; have := sL2.2.1; omega
  have hgL1_sL2 : sL2.1.lines.getD (sL1.1.steps.length - 1) pformLang.botForm =
      ((PForm.var 0).imp ((PForm.var 1).iff (PForm.var 2))).subst σT1 := by
    rw [sL2.2.2.1 _ (by have := sL1.2.1; have := sH2.2.1; have := sS2.2.1; omega),
      sS2.2.2.1 _ (by have := sL1.2.1; have := sH2.2.1; omega),
      sH2.2.2.1 _ (by have := sL1.2.1; omega), sL1.2.2.2.1]; rfl
  have hiC_sL2 : sC.1.steps.length - 1 < sL2.1.steps.length := by
    have := sC.2.1; have := sH1.2.1; have := sL1.2.1; have := sH2.2.1; have := sS2.2.1; have := sL2.2.1; omega
  have hgC_sL2 : sL2.1.lines.getD (sC.1.steps.length - 1) pformLang.botForm =
      ((PForm.var 0).imp ((PForm.var 2).iff (PForm.var 3))).subst σT1 := by
    rw [sL2.2.2.1 _ (by have := sC.2.1; have := sH1.2.1; have := sL1.2.1; have := sH2.2.1; have := sS2.2.1; omega),
      sS2.2.2.1 _ (by have := sC.2.1; have := sH1.2.1; have := sL1.2.1; have := sH2.2.1; omega),
      sH2.2.2.1 _ (by have := sC.2.1; have := sH1.2.1; have := sL1.2.1; omega),
      sL1.2.2.1 _ (by have := sC.2.1; have := sH1.2.1; omega),
      sH1.2.2.1 _ (by have := sC.2.1; omega), sC.2.2.2.1]; rfl
  let sT1 := wirePushSchema2 sL2.1 wireGuardedTrans σT1 (by decide) hσT1 wireGuardedTrans_le
    (sL1.1.steps.length - 1) (sC.1.steps.length - 1) hiL1_sL2 hiC_sL2 hgL1_sL2 hgC_sL2
  -- Step 5: guarded transitivity: w₁ ↔ (l₂→r₂) ↔ w₂
  let σT2 : Nat → PForm := fun v =>
    if v = 0 then G else if v = 1 then PForm.var w₁
    else if v = 2 then (PForm.var l₂).imp (PForm.var r₂) else PForm.var w₂
  have hσT2 : ∀ v, (σT2 v).formSize ≤ 3 := fun v => by
    dsimp only [σT2]
    split; · exact hG
    split; · simp only [PForm.formSize]; omega
    split <;> simp only [PForm.formSize] <;> omega
  have hiL2_sT1 : sL2.1.steps.length - 1 < sT1.1.steps.length := by
    have := sL2.2.1; have := sT1.2.1; omega
  have hgL2_sT1 : sT1.1.lines.getD (sL2.1.steps.length - 1) pformLang.botForm =
      ((PForm.var 0).imp ((PForm.var 2).iff (PForm.var 3))).subst σT2 := by
    rw [sT1.2.2.1 _ (by have := sL2.2.1; omega), sL2.2.2.2.1]; rfl
  let sT2 := wirePushSchema2 sT1.1 wireGuardedTrans σT2 (by decide) hσT2 wireGuardedTrans_le
    (sT1.1.steps.length - 1) (sL2.1.steps.length - 1) (by have := sT1.2.1; omega) hiL2_sT1
    sT1.2.2.2.1 hgL2_sT1
  refine ⟨(sT2.1, sT2.1.steps.length - 1), ?_, fun k hk => ?_,
    by dsimp only; have := sT2.2.1; omega, sT2.2.2.2.1, ?_⟩
  · dsimp only
    have := resL.2.1; have := resR.2.1; have := sC.2.1; have := sH1.2.1; have := sL1.2.1
    have := sH2.2.1; have := sS2.2.1; have := sL2.2.1; have := sT1.2.1; have := sT2.2.1
    dsimp only [bR] at *; omega
  · have hkL : k < resL.1.1.steps.length := Nat.lt_of_lt_of_le hk resL.2.1
    have hkR : k < bR.steps.length := Nat.lt_of_lt_of_le hkL resR.2.1
    have hkC := Nat.lt_trans hkR sC.2.1
    have hkH1 := Nat.lt_trans hkC sH1.2.1
    have hkL1 := Nat.lt_trans hkH1 sL1.2.1
    have hkH2 := Nat.lt_trans hkL1 sH2.2.1
    have hkS2 := Nat.lt_trans hkH2 sS2.2.1
    have hkL2 := Nat.lt_trans hkS2 sL2.2.1
    have hkT1 := Nat.lt_trans hkL2 sT1.2.1
    exact (sT2.2.2.1 k hkT1).trans ((sT1.2.2.1 k hkL2).trans ((sL2.2.2.1 k hkS2).trans
      ((sS2.2.2.1 k hkH2).trans ((sH2.2.2.1 k hkL1).trans ((sL1.2.2.1 k hkH1).trans
        ((sH1.2.2.1 k hkC).trans ((sC.2.2.1 k hkR).trans ((resR.2.2.1 k hkL).trans
          (resL.2.2.1 k hk)))))))))
  · dsimp only
    have hL : resL.1.1.linesSize ≤ b.linesSize + nL := resL.2.2.2.2.2
    have hR : bR.linesSize ≤ resL.1.1.linesSize + nR := resR.2.2.2.2.2
    have hC : sC.1.linesSize ≤ bR.linesSize + 3 * wireSchemaMaxSize * 3 := sC.2.2.2.2
    have hH1 : sH1.1.linesSize ≤ sC.1.linesSize + 15 := sH1.2.2.2.2
    have hL1 : sL1.1.linesSize ≤ sH1.1.linesSize + (3 * 15 + 2 * G.formSize + 4) := sL1.2.2.2.2
    have hH2 : sH2.1.linesSize ≤ sL1.1.linesSize + 15 := sH2.2.2.2.2
    have hS2 : sS2.1.linesSize ≤ sH2.1.linesSize + 2 * wireSchemaMaxSize * 3 := sS2.2.2.2.2
    have hL2 : sL2.1.linesSize ≤ sS2.1.linesSize + (3 * 15 + 2 * G.formSize + 4) := sL2.2.2.2.2
    have hT1 : sT1.1.linesSize ≤ sL2.1.linesSize + 3 * wireSchemaMaxSize * 3 := sT1.2.2.2.2
    have hT2 : sT2.1.linesSize ≤ sT1.1.linesSize + 3 * wireSchemaMaxSize * 3 := sT2.2.2.2.2
    dsimp only [wireNodeConst]; omega

private def proveGuardedWireCongr {base : Nat} {defs : List PForm}
    (G : PForm) (hG : G.formSize ≤ 3) (env₁ env₂ : Nat → Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (varEqIdx : Nat → Nat) :
    (φ : PForm) → (t₁ t₂ : WireTree) →
    t₁.Matches base defs env₁ φ →
    t₂.Matches base defs env₂ φ →
    (∀ v, φ.occursIn v = true →
      varEqIdx v < b.steps.length ∧
      b.lines.getD (varEqIdx v) pformLang.botForm =
        G.imp ((PForm.var (env₁ v)).iff (PForm.var (env₂ v)))) →
    WIdx (pefExtHyps base defs) b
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
        have h := comb.2.2.2.2.2
        simp only [PForm.formSize, Nat.mul_add, Nat.mul_one] at h ⊢; omega⟩
  | .imp _ _, .var _ _, _, hm₁, _, _ | .imp _ _, .bot _, _, hm₁, _, _ => False.elim hm₁
  | .imp _ _, .imp _ _ _, .var _ _, _, hm₂, _ | .imp _ _, .imp _ _ _, .bot _, _, hm₂, _ => False.elim hm₂

private def proveEqImpCombine {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (w₁ w₂ l₁ r₁ l₂ r₂ : Nat) {nL nR : Nat}
    (hw₁ : ∃ j, ∃ hj : j < defs.length, w₁ = base + j ∧
      defs[j]'hj = (PForm.var l₁).imp (PForm.var r₁))
    (hw₂ : ∃ j, ∃ hj : j < defs.length, w₂ = base + j ∧
      defs[j]'hj = (PForm.var l₂).imp (PForm.var r₂))
    (resL : WIdx (pefExtHyps base defs) b ((PForm.var l₁).iff (PForm.var l₂)) nL)
    (resR : WIdx (pefExtHyps base defs) resL.1.1 ((PForm.var r₁).iff (PForm.var r₂)) nR) :
    WIdx (pefExtHyps base defs) b ((PForm.var w₁).iff (PForm.var w₂)) (wireNodeConst + nL + nR) := by
  have hm1 : (PForm.var w₁).iff ((PForm.var l₁).imp (PForm.var r₁)) ∈ pefExtHyps base defs := by
    rcases hw₁ with ⟨j, hj, rfl, hdef⟩; rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj
  have mL := widx_mono_old resR resL.2.2.2.1
  let sL := wireStepImpLift resR.1.1 (PForm.var l₁) (PForm.var r₁) w₂ l₂ r₂
    (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1) hw₂ resL.1.2 resR.1.2 mL.1 resR.2.2.2.1
    (mL.2.trans resL.2.2.2.2.1) resR.2.2.2.2.1
  let sH1 := wirePushHyp sL.1.1 ((PForm.var w₁).iff ((PForm.var l₁).imp (PForm.var r₁))) hm1
  have mSL := wireRes_mono_old sH1 sL.2.2.2.1
  let σT : Nat → PForm := fun v =>
    if v = 0 then PForm.var w₁ else if v = 1 then (PForm.var l₁).imp (PForm.var r₁) else PForm.var w₂
  have hσT : ∀ v, (σT v).formSize ≤ 3 := fun v => by
    dsimp only [σT]; split; · (simp only [PForm.formSize]; decide)
    split <;> (simp only [PForm.formSize]; decide)
  let sT := wirePushSchema2 sH1.1 wireIffTrans σT (by decide) hσT wireIffTrans_le
    (sH1.1.steps.length - 1) sL.1.2 (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) sH1.2.1) Nat.one_pos)
    mSL.1 sH1.2.2.2.1 (mSL.2.trans sL.2.2.2.2.1)
  refine ⟨(sT.1, sT.1.steps.length - 1),
    Nat.le_trans resL.2.1 (Nat.le_trans resR.2.1 (Nat.le_trans sL.2.1
      (Nat.le_of_lt (Nat.lt_trans sH1.2.1 sT.2.1)))),
    fun k hk => ?_, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) sT.2.1) Nat.one_pos, sT.2.2.2.1, ?_⟩
  · have k1 := widx_mono_old resL hk; have k2 := widx_mono_old resR k1.1
    have k3 := widx_mono_old sL k2.1; have k4 := wireRes_mono_old sH1 k3.1
    exact (sT.2.2.1 k k4.1).trans (k4.2.trans (k3.2.trans (k2.2.trans k1.2)))
  · dsimp only; have hH : sH1.1.linesSize ≤ sL.1.1.linesSize + 15 := sH1.2.2.2.2
    have hC : wireStepConst * 1 + 15 + 3 * wireSchemaMaxSize * 3 ≤ wireNodeConst := by decide
    exact le_add_chain5 resL.2.2.2.2.2 resR.2.2.2.2.2 sL.2.2.2.2.2 hH sT.2.2.2.2 (by
      rw [Nat.add_assoc (nL + nR), Nat.add_assoc (nL + nR), Nat.add_comm (nL + nR),
        Nat.add_assoc wireNodeConst]; exact Nat.add_le_add_right hC (nL + nR))

private def proveWireEq {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs)) :
    (φ : PForm) → (t₁ t₂ : WireTree) →
    t₁.Matches base defs env φ →
    t₂.Matches base defs env φ →
    WIdx (pefExtHyps base defs) b ((PForm.var t₁.root).iff (PForm.var t₂.root))
      (wireNodeConst * φ.formSize)
  | .var v, .var _ w₁, .var _ w₂, hm₁, hm₂ =>
      have hw : w₁ = w₂ := hm₁.2.trans hm₂.2.symm
      let r := wirePushSchema0 b wireIffRefl (fun _ => PForm.var w₁) (Nat.le_refl 1)
        (fun _ => Nat.le_refl 1) wireIffRefl_le
      ⟨(r.1, r.1.steps.length - 1), Nat.le_of_lt r.2.1, r.2.2.1, by dsimp only; have := r.2.1; omega,
        by rw [WireTree.root, WireTree.root, ← hw]; exact r.2.2.2.1,
        by
          dsimp only
          have h : r.1.linesSize ≤ b.linesSize + wireSchemaMaxSize * 1 := r.2.2.2.2
          exact le_add_of_le h (by dsimp only [PForm.formSize, wireNodeConst]; omega)⟩
  | .var _, .bot _, _, hm₁, _ | .var _, .imp _ _ _, _, hm₁, _ => False.elim hm₁
  | .var _, .var _ _, .bot _, _, hm₂ | .var _, .var _ _, .imp _ _ _, _, hm₂ => False.elim hm₂
  | .bot, .bot w₁, .bot w₂, hm₁, hm₂ =>
      let r := proveEqBotStep b w₁ w₂ hm₁ hm₂
      ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1,
        le_add_of_le r.2.2.2.2.2 (by dsimp only [PForm.formSize, wireNodeConst]; omega)⟩
  | .bot, .var _ _, _, hm₁, _ | .bot, .imp _ _ _, _, hm₁, _ => False.elim hm₁
  | .bot, .bot _, .var _ _, _, hm₂ | .bot, .bot _, .imp _ _ _, _, hm₂ => False.elim hm₂
  | .imp α β, .imp w₁ l₁ r₁, .imp w₂ l₂ r₂, hm₁, hm₂ =>
      let resL := proveWireEq env b α l₁ l₂ hm₁.2.1 hm₂.2.1
      let resR := proveWireEq env resL.1.1 β r₁ r₂ hm₁.2.2 hm₂.2.2
      let comb := proveEqImpCombine b w₁ w₂ l₁.root r₁.root l₂.root r₂.root hm₁.1 hm₂.1 resL resR
      ⟨comb.1, comb.2.1, comb.2.2.1, comb.2.2.2.1, comb.2.2.2.2.1, by
        have h := comb.2.2.2.2.2
        simp only [PForm.formSize, Nat.mul_add, Nat.mul_one] at h ⊢; omega⟩
  | .imp _ _, .var _ _, _, hm₁, _ | .imp _ _, .bot _, _, hm₁, _ => False.elim hm₁
  | .imp _ _, .imp _ _ _, .var _ _, _, hm₂ | .imp _ _, .imp _ _ _, .bot _, _, hm₂ => False.elim hm₂

private def proveSubstWireEquiv {base : Nat} {defs : List PForm}
    (bEnv aEnv : Nat → Nat) (σ : Nat → PForm) (subTree : Nat → WireTree)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs)) :
    (A : PForm) → (tA tSub : WireTree) →
    tA.Matches base defs bEnv A →
    tSub.Matches base defs aEnv (A.subst σ) →
    (∀ v, A.occursIn v = true →
      (subTree v).root = bEnv v ∧ (subTree v).Matches base defs aEnv (σ v)) →
    WIdx (pefExtHyps base defs) b ((PForm.var tA.root).iff (PForm.var tSub.root))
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
        le_add_of_le r.2.2.2.2.2 (by dsimp only [PForm.subst, PForm.formSize, wireNodeConst]; omega)⟩
  | .bot, .var _ _, _, hm₁, _, _ | .bot, .imp _ _ _, _, hm₁, _, _ => False.elim hm₁
  | .bot, .bot _, .var _ _, _, hm₂, _ | .bot, .bot _, .imp _ _ _, _, hm₂, _ => False.elim hm₂
  | .imp α β, .imp w₁ l₁ r₁, .imp w₂ l₂ r₂, hm₁, hm₂, hsub =>
      let resL := proveSubstWireEquiv bEnv aEnv σ subTree b α l₁ l₂ hm₁.2.1 hm₂.2.1
        (fun v hv => hsub v (by simp only [PForm.occursIn, hv, Bool.true_or]))
      let resR := proveSubstWireEquiv bEnv aEnv σ subTree resL.1.1 β r₁ r₂ hm₁.2.2 hm₂.2.2
        (fun v hv => hsub v (by simp only [PForm.occursIn, hv, Bool.or_true]))
      let comb := proveEqImpCombine b w₁ w₂ l₁.root r₁.root l₂.root r₂.root hm₁.1 hm₂.1 resL resR
      ⟨comb.1, comb.2.1, comb.2.2.1, comb.2.2.2.1, comb.2.2.2.2.1, by
        have h := comb.2.2.2.2.2
        simp only [PForm.subst, PForm.formSize, Nat.mul_add, Nat.mul_one] at h ⊢; omega⟩
  | .imp _ _, .var _ _, _, hm₁, _, _ | .imp _ _, .bot _, _, hm₁, _, _ => False.elim hm₁
  | .imp _ _, .imp _ _ _, .var _ _, _, hm₂, _ | .imp _ _, .imp _ _ _, .bot _, _, hm₂, _ => False.elim hm₂

private def unrollImpCombine {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (w l r : Nat) (α β : PForm) {nL nR : Nat}
    (hw : ∃ j, ∃ hj : j < defs.length, w = base + j ∧
      defs[j]'hj = (PForm.var l).imp (PForm.var r))
    (resL : WIdx (pefExtHyps base defs) b ((PForm.var l).iff α) nL)
    (resR : WIdx (pefExtHyps base defs) resL.1.1 ((PForm.var r).iff β) nR) :
    WIdx (pefExtHyps base defs) b ((PForm.var w).iff (α.imp β))
      (wireNodeConst * (α.imp β).formSize + nL + nR) := by
  have hm : (PForm.var w).iff ((PForm.var l).imp (PForm.var r)) ∈ pefExtHyps base defs := by
    rcases hw with ⟨j, hj, rfl, hdef⟩
    rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj
  clear hw
  let bR := resR.1.1
  let iL := resL.1.2
  let iR := resR.1.2
  have hiL_bR : iL < bR.steps.length := Nat.lt_of_lt_of_le resL.2.2.2.1 resR.2.1
  have hgL_bR : bR.lines.getD iL pformLang.botForm = (PForm.var l).iff α :=
    (resR.2.2.1 iL resL.2.2.2.1).trans resL.2.2.2.2.1
  let M := (α.imp β).formSize
  have hMpos : 1 ≤ M := PForm.formSize_pos _
  let σC : Nat → PForm := fun v =>
    if v = 0 then PForm.var l else if v = 1 then PForm.var r else if v = 2 then α else β
  have hσC : ∀ v, (σC v).formSize ≤ M := fun v => by
    dsimp only [σC, M]
    split; · simp only [PForm.formSize]; omega
    split; · simp only [PForm.formSize]; omega
    split <;> simp only [PForm.formSize] <;> omega
  let sC := wirePushSchema2 bR wireIffCongrImp σC hMpos hσC wireIffCongrImp_le
    iL iR hiL_bR resR.2.2.2.1 hgL_bR resR.2.2.2.2.1
  let sH := wirePushHyp sC.1 ((PForm.var w).iff ((PForm.var l).imp (PForm.var r))) hm
  let σT : Nat → PForm := fun v =>
    if v = 0 then PForm.var w else if v = 1 then (PForm.var l).imp (PForm.var r) else α.imp β
  have hσT : ∀ v, (σT v).formSize ≤ M + 3 := fun v => by
    dsimp only [σT, M]
    split; · simp only [PForm.formSize]; omega
    split; · simp only [PForm.formSize]; omega
    exact Nat.le_add_right _ 3
  have hiC_sH : sC.1.steps.length - 1 < sH.1.steps.length := by
    have := sC.2.1; have := sH.2.1; omega
  have hgC_sH : sH.1.lines.getD (sC.1.steps.length - 1) pformLang.botForm =
      ((PForm.var 1).iff (PForm.var 2)).subst σT := by
    rw [sH.2.2.1 _ (by have := sC.2.1; omega), sC.2.2.2.1]; rfl
  let sT := wirePushSchema2 sH.1 wireIffTrans σT (by omega) hσT wireIffTrans_le
    (sH.1.steps.length - 1) (sC.1.steps.length - 1) (by have := sH.2.1; omega) hiC_sH
    sH.2.2.2.1 hgC_sH
  refine ⟨(sT.1, sT.1.steps.length - 1), ?_, fun k hk => ?_,
    by dsimp only; have := sT.2.1; omega, sT.2.2.2.1, ?_⟩
  · dsimp only
    have := resL.2.1; have := resR.2.1; have := sC.2.1; have := sH.2.1; have := sT.2.1
    dsimp only [bR] at *; omega
  · have hkL : k < resL.1.1.steps.length := Nat.lt_of_lt_of_le hk resL.2.1
    have hkR : k < bR.steps.length := Nat.lt_of_lt_of_le hkL resR.2.1
    have hkC := Nat.lt_trans hkR sC.2.1
    have hkH := Nat.lt_trans hkC sH.2.1
    exact (sT.2.2.1 k hkH).trans ((sH.2.2.1 k hkC).trans ((sC.2.2.1 k hkR).trans
      ((resR.2.2.1 k hkL).trans (resL.2.2.1 k hk))))
  · dsimp only
    have hL : resL.1.1.linesSize ≤ b.linesSize + nL := resL.2.2.2.2.2
    have hR : bR.linesSize ≤ resL.1.1.linesSize + nR := resR.2.2.2.2.2
    have hC : sC.1.linesSize ≤ bR.linesSize + 3 * wireSchemaMaxSize * M := sC.2.2.2.2
    have hH : sH.1.linesSize ≤ sC.1.linesSize + 15 := sH.2.2.2.2
    have hT : sT.1.linesSize ≤ sH.1.linesSize + 3 * wireSchemaMaxSize * (M + 3) := sT.2.2.2.2
    have hMge3 : 3 ≤ M := by
      have := PForm.formSize_pos α; have := PForm.formSize_pos β; dsimp only [M, PForm.formSize]; omega
    have h3le : 3 * wireSchemaMaxSize * 3 ≤ 3 * wireSchemaMaxSize * M :=
      Nat.mul_le_mul_left _ hMge3
    have hadd : 3 * wireSchemaMaxSize * (M + 3) =
        3 * wireSchemaMaxSize * M + 3 * wireSchemaMaxSize * 3 := Nat.mul_add _ _ _
    have hmul : 3 * wireSchemaMaxSize * M + 3 * wireSchemaMaxSize * (M + 3) + 15 ≤
        wireNodeConst * M := by
      dsimp only [wireNodeConst]
      rw [Nat.add_mul, hadd]
      have h9 : 3 * wireSchemaMaxSize * M + (3 * wireSchemaMaxSize * M + 3 * wireSchemaMaxSize * 3) ≤
          36 * wireSchemaMaxSize * M := by
        have h9' : 9 * (wireSchemaMaxSize * M) ≤ 36 * (wireSchemaMaxSize * M) :=
          Nat.mul_le_mul_right _ (by decide)
        simp only [Nat.mul_assoc] at h3le h9' ⊢; omega
      have h400 : 15 ≤ 400 * M := by omega
      omega
    dsimp only [M] at hC hT hmul ⊢
    omega

/-- Unroll a wire tree matching `φ` under base variable wires into `(var t.root) ↔ φ`. -/
def unrollWireToFormula {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs)) :
    (φ : PForm) → (t : WireTree) →
    t.Matches base defs env φ →
    (∀ v, φ.occursIn v = true →
      (PForm.var (env v)).iff (PForm.var v) ∈ pefExtHyps base defs) →
    WIdx (pefExtHyps base defs) b ((PForm.var t.root).iff φ)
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
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (φ ψ : PForm) (t : WireTree)
    (hm : t.Matches base defs env (φ.imp (ψ.imp φ))) :
    WIdx (pefExtHyps base defs) b (PForm.var t.root)
      (wireAxConst * (φ.imp (ψ.imp φ)).formSize) := by
  cases t with
  | var _ _ | bot _ => exact False.elim hm
  | imp wK tφ1 tIn =>
      cases tIn with
      | var _ _ | bot _ => exact False.elim hm.2.2
      | imp wIn tψ tφ2 =>
          let a1 := tφ1.root; let b1 := tψ.root; let a2 := tφ2.root
          let rAx := wirePushAxK b (PForm.var a1) (PForm.var b1)
          let rEq := proveWireEq env rAx.1 φ tφ1 tφ2 hm.2.1 hm.2.2.2.2
          let rRb := wirePushIffRefl rEq.1.1 b1
          have hEq1 := widx_mono_old rRb rEq.2.2.2.1
          let rIn := wireStepImpLift rRb.1.1 (PForm.var b1) (PForm.var a1) wIn b1 a2
            (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1) hm.2.2.1
            rRb.1.2 rEq.1.2 rRb.2.2.2.1 hEq1.1 rRb.2.2.2.2.1 (hEq1.2.trans rEq.2.2.2.2.1)
          let rRa := wirePushIffRefl rIn.1.1 a1
          have hIn1 := widx_mono_old rRa rIn.2.2.2.1
          let rOut := wireStepImpLift rRa.1.1 (PForm.var a1) ((PForm.var b1).imp (PForm.var a1))
            wK a1 wIn (by decide : 1 ≤ 3) (by simp only [PForm.formSize]; decide)
            (by simp only [PForm.formSize]; decide) hm.1
            rRa.1.2 rIn.1.2 rRa.2.2.2.1 hIn1.1 rRa.2.2.2.2.1 (hIn1.2.trans rIn.2.2.2.2.1)
          have hAx1 := widx_mono_old rEq (by have := rAx.2.1; omega : rAx.1.steps.length - 1 < rAx.1.steps.length)
          have hAx2 := widx_mono_old rRb hAx1.1
          have hAx3 := widx_mono_old rIn hAx2.1
          have hAx4 := widx_mono_old rRa hAx3.1
          have hAx5 := widx_mono_old rOut hAx4.1
          have hgAx : rOut.1.1.lines.getD (rAx.1.steps.length - 1) pformLang.botForm =
              (PForm.var a1).imp ((PForm.var b1).imp (PForm.var a1)) :=
            hAx5.2.trans (hAx4.2.trans (hAx3.2.trans (hAx2.2.trans (hAx1.2.trans rAx.2.2.2.1))))
          let rFin := wireApplyIffMP rOut.1.1 ((PForm.var a1).imp ((PForm.var b1).imp (PForm.var a1)))
            (PForm.var wK) (by decide : 1 ≤ 5) (by simp only [PForm.formSize]; decide)
            (by simp only [PForm.formSize]; decide)
            rOut.1.2 (rAx.1.steps.length - 1) rOut.2.2.2.1 hAx5.1 rOut.2.2.2.2.1 hgAx
          refine ⟨rFin.1, Nat.le_trans (Nat.le_of_lt rAx.2.1) (Nat.le_trans rEq.2.1
            (Nat.le_trans rRb.2.1 (Nat.le_trans rIn.2.1 (Nat.le_trans rRa.2.1
              (Nat.le_trans rOut.2.1 rFin.2.1))))), fun k hk => ?_, rFin.2.2.2.1, rFin.2.2.2.2.1, ?_⟩
          · have h1 := wireRes_mono_old rAx hk; have h2 := widx_mono_old rEq h1.1
            have h3 := widx_mono_old rRb h2.1; have h4 := widx_mono_old rIn h3.1
            have h5 := widx_mono_old rRa h4.1; have h6 := widx_mono_old rOut h5.1
            have h7 := widx_mono_old rFin h6.1
            exact h7.2.trans (h6.2.trans (h5.2.trans (h4.2.trans (h3.2.trans (h2.2.trans h1.2)))))
          · have hAxs : rAx.1.linesSize ≤ b.linesSize + 5 := rAx.2.2.2.2
            have hR1 : rOut.1.1.linesSize ≤ b.linesSize +
                (5 + wireNodeConst * φ.formSize + wireSchemaMaxSize + wireNodeConst * 1 +
                  wireSchemaMaxSize + wireNodeConst * 3) :=
              le_add_chain6 hAxs rEq.2.2.2.2.2 rRb.2.2.2.2.2 rIn.2.2.2.2.2 rRa.2.2.2.2.2 rOut.2.2.2.2.2
                (by dsimp only [wireNodeConst, wireStepConst]; omega)
            exact le_add_chain2 hR1 rFin.2.2.2.2.2 (wireDeriveK_bound φ ψ)

private def wireDeriveS_eqs {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (φ ψ χ : PForm) (tφ1 tφ2 tφ3 tψ1 tψ2 tχ1 tχ2 : WireTree)
    (hφ1 : tφ1.Matches base defs env φ) (hφ2 : tφ2.Matches base defs env φ)
    (hφ3 : tφ3.Matches base defs env φ) (hψ1 : tψ1.Matches base defs env ψ)
    (hψ2 : tψ2.Matches base defs env ψ) (hχ1 : tχ1.Matches base defs env χ)
    (hχ2 : tχ2.Matches base defs env χ) :
    { r : GFBuilder pformLang stdPFormRules (pefExtHyps base defs) × Nat × Nat × Nat × Nat //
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
          wireNodeConst * ψ.formSize + wireNodeConst * χ.formSize) } := by
  let r1 := proveWireEq env b φ tφ1 tφ2 hφ1 hφ2
  let r2 := proveWireEq env r1.1.1 φ tφ1 tφ3 hφ1 hφ3
  let r3 := proveWireEq env r2.1.1 ψ tψ1 tψ2 hψ1 hψ2
  let r4 := proveWireEq env r3.1.1 χ tχ1 tχ2 hχ1 hχ2
  have m1a := widx_mono_old r2 r1.2.2.2.1; have m1b := widx_mono_old r3 m1a.1
  have m1c := widx_mono_old r4 m1b.1; have m2a := widx_mono_old r3 r2.2.2.2.1
  have m2b := widx_mono_old r4 m2a.1; have m3a := widx_mono_old r4 r3.2.2.2.1
  refine ⟨(r4.1.1, r1.1.2, r2.1.2, r3.1.2, r4.1.2),
    Nat.le_trans r1.2.1 (Nat.le_trans r2.2.1 (Nat.le_trans r3.2.1 r4.2.1)),
    fun k hk => ?_, m1c.1, m2b.1, m3a.1, r4.2.2.2.1,
    m1c.2.trans (m1b.2.trans (m1a.2.trans r1.2.2.2.2.1)),
    m2b.2.trans (m2a.2.trans r2.2.2.2.2.1),
    m3a.2.trans r3.2.2.2.2.1, r4.2.2.2.2.1,
    le_add_chain4 r1.2.2.2.2.2 r2.2.2.2.2.2 r3.2.2.2.2.2 r4.2.2.2.2.2 (Nat.le_refl _)⟩
  have k1 := widx_mono_old r1 hk; have k2 := widx_mono_old r2 k1.1
  have k3 := widx_mono_old r3 k2.1; have k4 := widx_mono_old r4 k3.1
  exact k4.2.trans (k3.2.trans (k2.2.trans k1.2))

private def wireDeriveS_lhs {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (a1 b1 c1 wBC wABC : Nat)
    (hwBC : ∃ j, ∃ hj : j < defs.length, wBC = base + j ∧
      defs[j]'hj = (PForm.var b1).imp (PForm.var c1))
    (hwABC : ∃ j, ∃ hj : j < defs.length, wABC = base + j ∧
      defs[j]'hj = (PForm.var a1).imp (PForm.var wBC)) :
    WIdx (pefExtHyps base defs) b
      (((PForm.var a1).imp ((PForm.var b1).imp (PForm.var c1))).iff (PForm.var wABC))
      (3 * wireSchemaMaxSize + wireNodeConst * 4) := by
  let rRa := wirePushIffRefl b a1
  let rRb := wirePushIffRefl rRa.1.1 b1
  let rRc := wirePushIffRefl rRb.1.1 c1
  have mRb := widx_mono_old rRc rRb.2.2.2.1
  let sBC := wireStepImpLift rRc.1.1 (PForm.var b1) (PForm.var c1) wBC b1 c1
    (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1) hwBC
    rRb.1.2 rRc.1.2 mRb.1 rRc.2.2.2.1 (mRb.2.trans rRb.2.2.2.2.1) rRc.2.2.2.2.1
  have mRa1 := widx_mono_old rRb rRa.2.2.2.1
  have mRa2 := widx_mono_old rRc mRa1.1
  have mRa3 := widx_mono_old sBC mRa2.1
  let sABC := wireStepImpLift sBC.1.1 (PForm.var a1) ((PForm.var b1).imp (PForm.var c1))
    wABC a1 wBC (by decide : 1 ≤ 3) (by simp only [PForm.formSize]; decide)
    (by simp only [PForm.formSize]; decide) hwABC rRa.1.2 sBC.1.2 mRa3.1 sBC.2.2.2.1
    (mRa3.2.trans (mRa2.2.trans (mRa1.2.trans rRa.2.2.2.2.1))) sBC.2.2.2.2.1
  refine ⟨sABC.1, Nat.le_trans rRa.2.1 (Nat.le_trans rRb.2.1
      (Nat.le_trans rRc.2.1 (Nat.le_trans sBC.2.1 sABC.2.1))),
    fun k hk => ?_, sABC.2.2.2.1, sABC.2.2.2.2.1,
    le_add_chain5 rRa.2.2.2.2.2 rRb.2.2.2.2.2 rRc.2.2.2.2.2 sBC.2.2.2.2.2 sABC.2.2.2.2.2
      (by decide)⟩
  have k1 := widx_mono_old rRa hk
  have k2 := widx_mono_old rRb k1.1
  have k3 := widx_mono_old rRc k2.1
  have k4 := widx_mono_old sBC k3.1
  have k5 := widx_mono_old sABC k4.1
  exact k5.2.trans (k4.2.trans (k3.2.trans (k2.2.trans k1.2)))

private def wireDeriveS_rhs {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (a1 b1 c1 a2 b2 a3 c2 wAB wAC wABAC : Nat)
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
    WIdx (pefExtHyps base defs) b
      ((((PForm.var a1).imp (PForm.var b1)).imp ((PForm.var a1).imp (PForm.var c1))).iff
        (PForm.var wABAC)) (wireNodeConst * 5) := by
  let sAB := wireStepImpLift b (PForm.var a1) (PForm.var b1) wAB a2 b2
    (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1) hwAB iEφ2 iEψ2 h1 h3 g1 g3
  have m2 := widx_mono_old sAB h2
  have m4 := widx_mono_old sAB h4
  let sAC := wireStepImpLift sAB.1.1 (PForm.var a1) (PForm.var c1) wAC a3 c2
    (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1) hwAC iEφ3 iEχ2 m2.1 m4.1
    (m2.2.trans g2) (m4.2.trans g4)
  have mAB := widx_mono_old sAC sAB.2.2.2.1
  let sABAC := wireStepImpLift sAC.1.1
    ((PForm.var a1).imp (PForm.var b1)) ((PForm.var a1).imp (PForm.var c1))
    wABAC wAB wAC (by decide : 1 ≤ 3) (by simp only [PForm.formSize]; decide)
    (by simp only [PForm.formSize]; decide) hwABAC sAB.1.2 sAC.1.2 mAB.1 sAC.2.2.2.1
    (mAB.2.trans sAB.2.2.2.2.1) sAC.2.2.2.2.1
  refine ⟨sABAC.1, Nat.le_trans sAB.2.1 (Nat.le_trans sAC.2.1 sABAC.2.1),
    fun k hk => ?_, sABAC.2.2.2.1, sABAC.2.2.2.2.1,
    le_add_chain3 sAB.2.2.2.2.2 sAC.2.2.2.2.2 sABAC.2.2.2.2.2
      (by decide)⟩
  have k1 := widx_mono_old sAB hk
  have k2 := widx_mono_old sAC k1.1
  have k3 := widx_mono_old sABAC k2.1
  exact k3.2.trans (k2.2.trans k1.2)

private def wireDeriveS {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (φ ψ χ : PForm) (t : WireTree)
    (hm : t.Matches base defs env ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))) :
    WIdx (pefExtHyps base defs) b (PForm.var t.root)
      (wireAxConst * ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize) := by
  cases t with
  | var _ _ | bot _ => exact False.elim hm
  | imp wS tL tR =>
      cases tL with
      | var _ _ | bot _ => exact False.elim hm.2.1
      | imp wABC tφ1 tBC =>
          cases tBC with
          | var _ _ | bot _ => exact False.elim hm.2.1.2.2
          | imp wBC tψ1 tχ1 =>
              cases tR with
              | var _ _ | bot _ => exact False.elim hm.2.2
              | imp wABAC tAB tAC =>
                  cases tAB with
                  | var _ _ | bot _ => exact False.elim hm.2.2.2.1
                  | imp wAB tφ2 tψ2 =>
                      cases tAC with
                      | var _ _ | bot _ => exact False.elim hm.2.2.2.2
                      | imp wAC tφ3 tχ2 =>
                          let a1 := tφ1.root; let b1 := tψ1.root; let c1 := tχ1.root
                          let rAx := wirePushAxS b (PForm.var a1) (PForm.var b1) (PForm.var c1)
                          let sEq := wireDeriveS_eqs env rAx.1 φ ψ χ tφ1 tφ2 tφ3 tψ1 tψ2 tχ1 tχ2
                            hm.2.1.2.1 hm.2.2.2.1.2.1 hm.2.2.2.2.2.1
                            hm.2.1.2.2.2.1 hm.2.2.2.1.2.2 hm.2.1.2.2.2.2 hm.2.2.2.2.2.2
                          let sL := wireDeriveS_lhs sEq.1.1 a1 b1 c1 wBC wABC hm.2.1.2.2.1 hm.2.1.1
                          have m1 := widx_mono_old sL sEq.2.2.2.1
                          have m2 := widx_mono_old sL sEq.2.2.2.2.1
                          have m3 := widx_mono_old sL sEq.2.2.2.2.2.1
                          have m4 := widx_mono_old sL sEq.2.2.2.2.2.2.1
                          let sR := wireDeriveS_rhs sL.1.1 a1 b1 c1 tφ2.root tψ2.root tφ3.root tχ2.root
                            wAB wAC wABAC hm.2.2.2.1.1 hm.2.2.2.2.1 hm.2.2.1
                            sEq.1.2.1 sEq.1.2.2.1 sEq.1.2.2.2.1 sEq.1.2.2.2.2
                            m1.1 m2.1 m3.1 m4.1
                            (m1.2.trans sEq.2.2.2.2.2.2.2.1)
                            (m2.2.trans sEq.2.2.2.2.2.2.2.2.1)
                            (m3.2.trans sEq.2.2.2.2.2.2.2.2.2.1)
                            (m4.2.trans sEq.2.2.2.2.2.2.2.2.2.2.1)
                          have mL := widx_mono_old sR sL.2.2.2.1
                          let sOut := wireStepImpLift sR.1.1
                            ((PForm.var a1).imp ((PForm.var b1).imp (PForm.var c1)))
                            (((PForm.var a1).imp (PForm.var b1)).imp ((PForm.var a1).imp (PForm.var c1)))
                            wS wABC wABAC (by decide : 1 ≤ 7) (by simp only [PForm.formSize]; decide)
                            (by simp only [PForm.formSize]; decide) hm.1
                            sL.1.2 sR.1.2 mL.1 sR.2.2.2.1
                            (mL.2.trans sL.2.2.2.2.1) sR.2.2.2.2.1
                          have hAx0 : rAx.1.steps.length - 1 < rAx.1.steps.length := by
                            have := rAx.2.1; omega
                          have hAx1 : rAx.1.steps.length - 1 < sEq.1.1.steps.length :=
                            Nat.lt_of_lt_of_le hAx0 sEq.2.1
                          have mAx2 := widx_mono_old sL hAx1
                          have mAx3 := widx_mono_old sR mAx2.1
                          have mAx4 := widx_mono_old sOut mAx3.1
                          have hgAx := mAx4.2.trans (mAx3.2.trans (mAx2.2.trans
                            ((sEq.2.2.1 _ hAx0).trans rAx.2.2.2.1)))
                          let rFin := wireApplyIffMP sOut.1.1
                            (((PForm.var a1).imp ((PForm.var b1).imp (PForm.var c1))).imp
                              (((PForm.var a1).imp (PForm.var b1)).imp ((PForm.var a1).imp (PForm.var c1))))
                            (PForm.var wS) (by decide : 1 ≤ 13) (by simp only [PForm.formSize]; decide)
                            (by simp only [PForm.formSize]; decide)
                            sOut.1.2 (rAx.1.steps.length - 1) sOut.2.2.2.1 mAx4.1
                            sOut.2.2.2.2.1 hgAx
                          refine ⟨rFin.1, ?_, fun k hk => ?_, rFin.2.2.2.1, rFin.2.2.2.2.1, ?_⟩
                          · exact Nat.le_trans (Nat.le_of_lt rAx.2.1) (Nat.le_trans sEq.2.1
                              (Nat.le_trans sL.2.1 (Nat.le_trans sR.2.1
                                (Nat.le_trans sOut.2.1 rFin.2.1))))
                          · have k0 := wireRes_mono_old rAx hk
                            have k1_lt : k < sEq.1.1.steps.length := Nat.lt_of_lt_of_le k0.1 sEq.2.1
                            have k2 := widx_mono_old sL k1_lt; have k3 := widx_mono_old sR k2.1
                            have k4 := widx_mono_old sOut k3.1; have k5 := widx_mono_old rFin k4.1
                            exact k5.2.trans (k4.2.trans (k3.2.trans (k2.2.trans
                              ((sEq.2.2.1 k k0.1).trans k0.2))))
                          · have hAxS : rAx.1.linesSize ≤ b.linesSize + 13 := rAx.2.2.2.2
                            have hbound : 13 +
                                (wireNodeConst * φ.formSize + wireNodeConst * φ.formSize +
                                  wireNodeConst * ψ.formSize + wireNodeConst * χ.formSize) +
                                (3 * wireSchemaMaxSize + wireNodeConst * 4) +
                                wireNodeConst * 5 + wireStepConst * 7 +
                                (2 * wireSchemaMaxSize + 1) * 13 ≤
                                wireAxConst *
                                  ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize := by
                              have h := wireDeriveS_bound φ ψ χ
                              have hw : wireStepConst ≤ wireNodeConst := by
                                dsimp only [wireNodeConst, wireStepConst]; omega
                              omega
                            exact le_add_chain6 hAxS sEq.2.2.2.2.2.2.2.2.2.2.2
                              sL.2.2.2.2.2 sR.2.2.2.2.2 sOut.2.2.2.2.2 rFin.2.2.2.2.2 hbound

private def wireDeriveDN_lift {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (a1 a2 wB1 wB2 wN wNN wDN : Nat)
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
    WIdx (pefExtHyps base defs) b
      (((PForm.var a1).neg.neg.imp (PForm.var a1)).iff (PForm.var wDN)) (wireNodeConst * 9) := by
  let sN := wireStepImpLift b (PForm.var a1) PForm.bot wN a1 wB1
    (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1) hwN iRa iB1 h1 h2 g1 g2
  have mB2 := widx_mono_old sN h3
  let sNN := wireStepImpLift sN.1.1 ((PForm.var a1).imp PForm.bot) PForm.bot
    wNN wN wB2 (by decide : 1 ≤ 3) (by simp only [PForm.formSize]; decide)
    (by simp only [PForm.formSize]; decide) hwNN sN.1.2 iB2 sN.2.2.2.1 mB2.1
    sN.2.2.2.2.1 (mB2.2.trans g3)
  have mEq1 := widx_mono_old sN h4
  have mEq2 := widx_mono_old sNN mEq1.1
  let sDN := wireStepImpLift sNN.1.1 (PForm.var a1).neg.neg (PForm.var a1)
    wDN wNN a2 (by decide : 1 ≤ 5) (by simp only [PForm.neg, PForm.formSize]; decide)
    (by simp only [PForm.formSize]; decide) hwDN sNN.1.2 iEq sNN.2.2.2.1 mEq2.1
    sNN.2.2.2.2.1 (mEq2.2.trans (mEq1.2.trans g4))
  refine ⟨sDN.1, Nat.le_trans sN.2.1 (Nat.le_trans sNN.2.1 sDN.2.1),
    fun k hk => ?_, sDN.2.2.2.1, sDN.2.2.2.2.1,
    le_add_chain3 sN.2.2.2.2.2 sNN.2.2.2.2.2 sDN.2.2.2.2.2
      (by decide)⟩
  have k1 := widx_mono_old sN hk
  have k2 := widx_mono_old sNN k1.1
  have k3 := widx_mono_old sDN k2.1
  exact k3.2.trans (k2.2.trans k1.2)

private def wireDeriveDN {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (φ : PForm) (t : WireTree)
    (hm : t.Matches base defs env (φ.neg.neg.imp φ)) :
    WIdx (pefExtHyps base defs) b (PForm.var t.root)
      (wireAxConst * (φ.neg.neg.imp φ).formSize) := by
  cases t with
  | var _ _ | bot _ => exact False.elim hm
  | imp wDN tNN tφ2 =>
      cases tNN with
      | var _ _ | bot _ => exact False.elim hm.2.1
      | imp wNN tN tB2 =>
          cases tN with
          | var _ _ | bot _ => exact False.elim hm.2.1.2.1
          | imp wN tφ1 tB1 =>
              cases tB1 with
              | var _ _ | imp _ _ _ => exact False.elim hm.2.1.2.1.2.2
              | bot wB1 =>
                  cases tB2 with
                  | var _ _ | imp _ _ _ => exact False.elim hm.2.1.2.2
                  | bot wB2 =>
                      let a1 := tφ1.root
                      let rAx := wirePushAxDN b (PForm.var a1)
                      let rRa := wirePushIffRefl rAx.1 a1
                      let rB1 := wireBotToVarIff rRa.1.1 wB1 hm.2.1.2.1.2.2
                      let rB2 := wireBotToVarIff rB1.1.1 wB2 hm.2.1.2.2
                      let rEq := proveWireEq env rB2.1.1 φ tφ1 tφ2 hm.2.1.2.1.2.1 hm.2.2
                      have mRa1 := widx_mono_old rB1 rRa.2.2.2.1
                      have mRa2 := widx_mono_old rB2 mRa1.1
                      have mRa3 := widx_mono_old rEq mRa2.1
                      have mB1_1 := widx_mono_old rB2 rB1.2.2.2.1
                      have mB1_2 := widx_mono_old rEq mB1_1.1
                      have mB2_1 := widx_mono_old rEq rB2.2.2.2.1
                      let sDN := wireDeriveDN_lift rEq.1.1 a1 tφ2.root wB1 wB2 wN wNN wDN
                        hm.2.1.2.1.1 hm.2.1.1 hm.1 rRa.1.2 rB1.1.2 rB2.1.2 rEq.1.2
                        mRa3.1 mB1_2.1 mB2_1.1 rEq.2.2.2.1
                        (mRa3.2.trans (mRa2.2.trans (mRa1.2.trans rRa.2.2.2.2.1)))
                        (mB1_2.2.trans (mB1_1.2.trans rB1.2.2.2.2.1))
                        (mB2_1.2.trans rB2.2.2.2.2.1) rEq.2.2.2.2.1
                      have mAx1 := widx_mono_old rRa
                        (by have := rAx.2.1; omega : rAx.1.steps.length - 1 < rAx.1.steps.length)
                      have mAx2 := widx_mono_old rB1 mAx1.1
                      have mAx3 := widx_mono_old rB2 mAx2.1
                      have mAx4 := widx_mono_old rEq mAx3.1
                      have mAx5 := widx_mono_old sDN mAx4.1
                      have hgAx := mAx5.2.trans (mAx4.2.trans (mAx3.2.trans
                        (mAx2.2.trans (mAx1.2.trans rAx.2.2.2.1))))
                      let rFin := wireApplyIffMP sDN.1.1 ((PForm.var a1).neg.neg.imp (PForm.var a1))
                        (PForm.var wDN) (by decide : 1 ≤ 7) (by simp only [PForm.neg, PForm.formSize]; decide)
                        (by simp only [PForm.formSize]; decide)
                        sDN.1.2 (rAx.1.steps.length - 1) sDN.2.2.2.1 mAx5.1
                        sDN.2.2.2.2.1 hgAx
                      refine ⟨rFin.1, ?_, fun k hk => ?_, rFin.2.2.2.1, rFin.2.2.2.2.1, ?_⟩
                      · exact Nat.le_trans (Nat.le_of_lt rAx.2.1) (Nat.le_trans rRa.2.1
                          (Nat.le_trans rB1.2.1 (Nat.le_trans rB2.2.1 (Nat.le_trans rEq.2.1
                            (Nat.le_trans sDN.2.1 rFin.2.1)))))
                      · have k0 := wireRes_mono_old rAx hk; have k1 := widx_mono_old rRa k0.1
                        have k2 := widx_mono_old rB1 k1.1; have k3 := widx_mono_old rB2 k2.1
                        have k4 := widx_mono_old rEq k3.1; have k5 := widx_mono_old sDN k4.1
                        have k6 := widx_mono_old rFin k5.1
                        exact k6.2.trans (k5.2.trans (k4.2.trans (k3.2.trans
                          (k2.2.trans (k1.2.trans k0.2)))))
                      · have hAxS : rAx.1.linesSize ≤ b.linesSize + 7 := rAx.2.2.2.2
                        have hc1 : rEq.1.1.linesSize ≤ b.linesSize +
                            (7 + wireSchemaMaxSize + wireNodeConst + wireNodeConst +
                              wireNodeConst * φ.formSize) :=
                          le_add_chain5 hAxS rRa.2.2.2.2.2 rB1.2.2.2.2.2 rB2.2.2.2.2.2
                            rEq.2.2.2.2.2 (Nat.le_refl _)
                        have hbound : (7 + wireSchemaMaxSize + wireNodeConst + wireNodeConst +
                              wireNodeConst * φ.formSize) +
                            wireNodeConst * 9 + (2 * wireSchemaMaxSize + 1) * 7 ≤
                            wireAxConst * (φ.neg.neg.imp φ).formSize := by
                          have h := wireDeriveDN_bound φ; omega
                        exact le_add_chain3 hc1 sDN.2.2.2.2.2 rFin.2.2.2.2.2 hbound

private def wireDeriveMP {base : Nat} {defs : List PForm} (env : Nat → Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (α β : PForm) (tImp tAnt tConcl : WireTree)
    (hmImp : tImp.Matches base defs env (α.imp β))
    (hmAnt : tAnt.Matches base defs env α)
    (hmConcl : tConcl.Matches base defs env β)
    (iImp iAnt : Nat) (hiImp : iImp < b.steps.length) (hiAnt : iAnt < b.steps.length)
    (hgImp : b.lines.getD iImp pformLang.botForm = PForm.var tImp.root)
    (hgAnt : b.lines.getD iAnt pformLang.botForm = PForm.var tAnt.root) :
    WIdx (pefExtHyps base defs) b (PForm.var tConcl.root)
      (wireAxConst * (α.imp β).formSize) := by
  cases tImp with
  | var _ _ | bot _ => exact False.elim hmImp
  | imp w tA tB =>
      have hmW : (PForm.var w).iff ((PForm.var tA.root).imp (PForm.var tB.root)) ∈
          pefExtHyps base defs := by
        rcases hmImp.1 with ⟨j, hj, rfl, hdef⟩
        rw [← hdef]; exact mem_pefExtHyps_getElem base defs j hj
      let rH := wirePushHyp b ((PForm.var w).iff ((PForm.var tA.root).imp (PForm.var tB.root))) hmW
      have mImp1 := wireRes_mono_old rH hiImp
      let rUnpack := wireApplyIffMP rH.1 (PForm.var w) ((PForm.var tA.root).imp (PForm.var tB.root))
        (by decide : 1 ≤ 3) (by simp only [PForm.formSize]; decide)
        (by simp only [PForm.formSize]; decide)
        (rH.1.steps.length - 1) iImp (by have := rH.2.1; omega) mImp1.1
        rH.2.2.2.1 (mImp1.2.trans hgImp)
      let rEqA := proveWireEq env rUnpack.1.1 α tAnt tA hmAnt hmImp.2.1
      have mAnt1 := wireRes_mono_old rH hiAnt
      have mAnt2 := widx_mono_old rUnpack mAnt1.1
      have mAnt3 := widx_mono_old rEqA mAnt2.1
      let rA := wireApplyIffMP rEqA.1.1 (PForm.var tAnt.root) (PForm.var tA.root)
        (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1)
        rEqA.1.2 iAnt rEqA.2.2.2.1 mAnt3.1
        rEqA.2.2.2.2.1 (mAnt3.2.trans (mAnt2.2.trans (mAnt1.2.trans hgAnt)))
      have mU1 := widx_mono_old rEqA rUnpack.2.2.2.1
      have mU2 := widx_mono_old rA mU1.1
      let rB := wirePushMP rA.1.1 rUnpack.1.2 rA.1.2 mU2.1 rA.2.2.2.1
        (mU2.2.trans (mU1.2.trans rUnpack.2.2.2.2.1)) rA.2.2.2.2.1
      let rEqB := proveWireEq env rB.1 β tB tConcl hmImp.2.2 hmConcl
      have mB1 := widx_mono_old rEqB
        (by have := rB.2.1; omega : rB.1.steps.length - 1 < rB.1.steps.length)
      let rFin := wireApplyIffMP rEqB.1.1 (PForm.var tB.root) (PForm.var tConcl.root)
        (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1)
        rEqB.1.2 (rB.1.steps.length - 1) rEqB.2.2.2.1 mB1.1
        rEqB.2.2.2.2.1 (mB1.2.trans rB.2.2.2.1)
      refine ⟨rFin.1, ?_, fun k hk => ?_, rFin.2.2.2.1, rFin.2.2.2.2.1, ?_⟩
      · exact Nat.le_trans (Nat.le_of_lt rH.2.1) (Nat.le_trans rUnpack.2.1
          (Nat.le_trans rEqA.2.1 (Nat.le_trans rA.2.1 (Nat.le_trans (Nat.le_of_lt rB.2.1)
            (Nat.le_trans rEqB.2.1 rFin.2.1)))))
      · have k0 := wireRes_mono_old rH hk; have k1 := widx_mono_old rUnpack k0.1
        have k2 := widx_mono_old rEqA k1.1; have k3 := widx_mono_old rA k2.1
        have k4 := wireRes_mono_old rB k3.1; have k5 := widx_mono_old rEqB k4.1
        have k6 := widx_mono_old rFin k5.1
        exact k6.2.trans (k5.2.trans (k4.2.trans (k3.2.trans (k2.2.trans (k1.2.trans k0.2)))))
      · have hHs : rH.1.linesSize ≤ b.linesSize + 15 := rH.2.2.2.2
        have hBs : rB.1.linesSize ≤ rA.1.1.linesSize + 1 := rB.2.2.2.2
        have hc1 : rEqB.1.1.linesSize ≤ b.linesSize +
            (15 + (2 * wireSchemaMaxSize + 1) * 3 + wireNodeConst * α.formSize +
              (2 * wireSchemaMaxSize + 1) * 1 + 1 + wireNodeConst * β.formSize) :=
          le_add_chain6 hHs rUnpack.2.2.2.2.2 rEqA.2.2.2.2.2 rA.2.2.2.2.2 hBs
            rEqB.2.2.2.2.2 (Nat.le_refl _)
        exact le_add_chain2 hc1 rFin.2.2.2.2.2 (wireDeriveMP_bound α β)

private def wireDeriveSubst {base : Nat} {defs : List PForm}
    (bEnv aEnv : Nat → Nat) (σ : Nat → PForm) (subTree : Nat → WireTree)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (A : PForm) (tA tSub : WireTree)
    (hmA : tA.Matches base defs bEnv A)
    (hmSub : tSub.Matches base defs aEnv (A.subst σ))
    (hsub : ∀ v, A.occursIn v = true →
      (subTree v).root = bEnv v ∧ (subTree v).Matches base defs aEnv (σ v))
    (iPrem : Nat) (hiPrem : iPrem < b.steps.length)
    (hgPrem : b.lines.getD iPrem pformLang.botForm = PForm.var tA.root) :
    WIdx (pefExtHyps base defs) b (PForm.var tSub.root)
      (wireAxConst * (A.subst σ).formSize) := by
  let rEq := proveSubstWireEquiv bEnv aEnv σ subTree b A tA tSub hmA hmSub hsub
  have mP := widx_mono_old rEq hiPrem
  let rFin := wireApplyIffMP rEq.1.1 (PForm.var tA.root) (PForm.var tSub.root)
    (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1)
    rEq.1.2 iPrem rEq.2.2.2.1 mP.1 rEq.2.2.2.2.1 (mP.2.trans hgPrem)
  refine ⟨rFin.1, Nat.le_trans rEq.2.1 rFin.2.1,
    fun k hk => (rFin.2.2.1 k (Nat.lt_of_lt_of_le hk rEq.2.1)).trans (rEq.2.2.1 k hk),
    rFin.2.2.2.1, rFin.2.2.2.2.1,
    le_add_chain2 rEq.2.2.2.2.2 rFin.2.2.2.2.2 (wireDeriveSubst_bound A σ)⟩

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
  | v :: vs, hvs => by
      let res := allocBaseEnv hbase ea vs (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
      have hvlt : (PForm.var v).maxVarSucc ≤ res.1.1.nextVar :=
        Nat.le_trans (hvs v List.mem_cons_self) (Nat.le_add_right _ _)
      let al := res.1.1.alloc (PForm.var v) hvlt
      let env' : Nat → Nat := fun x => if x = v then al.2 else res.1.2 x
      refine ⟨(al.1, env'), ?_, ?_, ?_⟩
      · rcases res.2.1 with ⟨m, hm, hlen, hs⟩
        refine ⟨m ++ [PForm.var v], ?_, by
          rw [List.length_append, List.length_singleton, hlen, List.length_cons], ?_⟩
        · simp only [al, ExtAlloc.alloc_defs, hm, List.append_assoc]
        · intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact hs d h1
          · rw [List.mem_singleton.mp h2]; exact Nat.le_refl 1
      · intro x
        dsimp only [env']
        have hal : al.1.nextVar = res.1.1.nextVar + 1 := ExtAlloc.alloc_nextVar res.1.1 (PForm.var v) hvlt
        split
        · change res.1.1.nextVar < al.1.nextVar; rw [hal]; exact Nat.lt_succ_self _
        · rw [hal]; exact Nat.lt_succ_of_lt (res.2.2.1 x)
      · intro x hx
        dsimp only [env']
        rcases Decidable.em (x = v) with hxv | hxv
        · subst hxv
          simp only [↓reduceIte]
          refine ⟨res.1.1.defs.length, ?_, rfl, ?_⟩
          · simp only [al, ExtAlloc.alloc, List.length_append, List.length_singleton]
            exact Nat.lt_succ_self _
          · simp only [al, ExtAlloc.alloc, List.getElem_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem_cons_zero]
        · simp only [hxv, ↓reduceIte]
          have hx' : x ∈ vs := (List.mem_cons.mp hx).resolve_left hxv
          rcases res.2.2.2 x hx' with ⟨j, hj, hw, hd⟩
          have hj' : j < al.1.defs.length := by
            simp only [al, ExtAlloc.alloc, List.length_append, List.length_singleton]
            exact Nat.lt_succ_of_lt hj
          exact ⟨j, hj', hw, by simp only [al, ExtAlloc.alloc, List.getElem_append_left hj]; exact hd⟩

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
  | v :: vs => by
      let res := allocSubstCands ea aEnv haEnv A σ vs
      have haEnv1 : ∀ x, aEnv x < res.1.1.nextVar := fun x =>
        let ⟨_, hm, _, _⟩ := res.2.1; nextVar_mono hm (haEnv x)
      if hv : A.occursIn v = true then
        let cw := compileWire res.1.1 aEnv haEnv1 (σ v)
        let cEnv' : Nat → Nat := fun x => if x = v then cw.1.2.root else res.1.2.1 x
        let cTrees' : Nat → WireTree := fun x => if x = v then cw.1.2 else res.1.2.2 x
        refine ⟨(cw.1.1, cEnv', cTrees'), ?_, ?_, ?_⟩
        · rcases res.2.1 with ⟨m1, hm1, hl1, hs1⟩
          rcases cw.2.1 with ⟨m2, hm2, hl2, hs2⟩
          have hσv := formSize_subst_var_le σ A v hv
          refine ⟨m1 ++ m2, by simp only [hm2, hm1, List.append_assoc], ?_, ?_⟩
          · rw [List.length_append, List.length_cons, Nat.succ_mul]
            exact Nat.add_le_add hl1 (Nat.le_trans hl2 hσv)
          · intro d hd
            rcases List.mem_append.mp hd with h1 | h2
            · exact hs1 d h1
            · exact hs2 d h2
        · intro x
          dsimp only [cEnv']
          split
          · exact cw.2.2.1
          · let ⟨_, hm2, _, _⟩ := cw.2.1; exact nextVar_mono hm2 (res.2.2.1 x)
        · intro x hx hocc
          dsimp only [cEnv', cTrees']
          rcases Decidable.em (x = v) with hxv | hxv
          · subst hxv; simp only [↓reduceIte]; exact ⟨trivial, cw.2.2.2⟩
          · simp only [hxv, ↓reduceIte]
            have hx' : x ∈ vs := (List.mem_cons.mp hx).resolve_left hxv
            have hprev := res.2.2.2 x hx' hocc
            rcases cw.2.1 with ⟨m2, hm2, _, _⟩
            exact ⟨hprev.1, by rw [hm2]; exact hprev.2.append_right⟩
      else
        refine ⟨res.1, ?_, res.2.2.1, ?_⟩
        · rcases res.2.1 with ⟨m1, hm1, hl1, hs1⟩
          refine ⟨m1, hm1, ?_, hs1⟩
          rw [List.length_cons, Nat.succ_mul]; exact Nat.le_trans hl1 (Nat.le_add_right _ _)
        · intro x hx hocc
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hocc hv
          · exact res.2.2.2 x hx' hocc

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
  | v :: vs => by
      let res := allocMuxLayer hbase ea t ht cEnv pEnv hc hp vs
      let D := PForm.iteForm (PForm.var t).neg (PForm.var (cEnv v)) (PForm.var (pEnv v))
      have hDmax : D.maxVarSucc ≤ res.1.1.nextVar := by
        have hge : ea.nextVar ≤ res.1.1.nextVar := by
          rcases res.2.1 with ⟨m, hm, _, _⟩
          simp only [ExtAlloc.nextVar, hm, List.length_append]
          exact Nat.add_le_add_left (Nat.le_add_right _ _) _
        have ht' : t + 1 ≤ res.1.1.nextVar := Nat.le_trans ht hge
        have hc' : cEnv v + 1 ≤ res.1.1.nextVar := Nat.le_trans (hc v) hge
        have hp' : pEnv v + 1 ≤ res.1.1.nextVar := Nat.le_trans (hp v) hge
        have h0' : 0 ≤ res.1.1.nextVar := Nat.zero_le _
        simp only [D, PForm.iteForm, PForm.and, PForm.neg, PForm.maxVarSucc, Nat.max_le]
        exact ⟨⟨⟨⟨ht', h0'⟩, hc'⟩, ⟨⟨⟨ht', h0'⟩, h0'⟩, hp'⟩, h0'⟩, h0'⟩
      let al := res.1.1.alloc D hDmax
      let mEnv' : Nat → Nat := fun x => if x = v then al.2 else res.1.2 x
      refine ⟨(al.1, mEnv'), ?_, ?_, ?_⟩
      · rcases res.2.1 with ⟨m, hm, hlen, hs⟩
        refine ⟨m ++ [D], by simp only [al, ExtAlloc.alloc_defs, hm, List.append_assoc],
          by rw [List.length_append, List.length_singleton, hlen, List.length_cons], ?_⟩
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact hs d h1
        · rw [List.mem_singleton.mp h2]
          simp only [D, PForm.iteForm, PForm.and, PForm.neg, PForm.formSize]; decide
      · intro x
        dsimp only [mEnv']
        have hal : al.1.nextVar = res.1.1.nextVar + 1 := ExtAlloc.alloc_nextVar res.1.1 D hDmax
        split
        · change res.1.1.nextVar < al.1.nextVar; rw [hal]; exact Nat.lt_succ_self _
        · rw [hal]; exact Nat.lt_succ_of_lt (res.2.2.1 x)
      · intro x hx
        dsimp only [mEnv']
        rcases Decidable.em (x = v) with hxv | hxv
        · subst hxv
          simp only [↓reduceIte]
          refine ⟨res.1.1.defs.length, ?_, rfl, ?_⟩
          · simp only [al, ExtAlloc.alloc, List.length_append, List.length_singleton]
            exact Nat.lt_succ_self _
          · simp only [al, ExtAlloc.alloc, List.getElem_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem_cons_zero]
            rfl
        · simp only [hxv, ↓reduceIte]
          have hx' : x ∈ vs := (List.mem_cons.mp hx).resolve_left hxv
          rcases res.2.2.2 x hx' with ⟨j, hj, hw, hd⟩
          have hj' : j < al.1.defs.length := by
            simp only [al, ExtAlloc.alloc, List.length_append, List.length_singleton]
            exact Nat.lt_succ_of_lt hj
          exact ⟨j, hj', hw, by simp only [al, ExtAlloc.alloc, List.getElem_append_left hj]; exact hd⟩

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
  refine ⟨refsAux_nodup k (k + 1) _, ?_, ?_⟩
  · have h1 := refsAux_len_le k (k + 1) (steps.drop (k + 1))
    have h2 : (steps.drop (k + 1)).length ≤ steps.length := by
      rw [List.length_drop]; exact Nat.sub_le _ _
    dsimp only [refsForLine]; omega
  · intro p hp
    rcases Nat.lt_or_ge (k + 1) steps.length with hlt | hge
    · let ds := steps.drop (k + 1)
      have hget : ∀ idx (hidx : idx < ds.length),
          ds[idx]'hidx = steps.getD ((k + 1) + idx) (.axDN PForm.bot) := by
        intro idx hidx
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
    (k : Nat) (hk : k < steps.length)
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
  have hlinesLen : lines.length = steps.length := by
    dsimp only [lines]; rw [sfRun_length, List.length_nil, Nat.zero_add]
  have hLkMem : lines.getD k PForm.bot ∈ lines := by
    have hlt : k < lines.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hLkSz : (lines.getD k PForm.bot).formSize ≤ S :=
    formSize_getD_le_listFormSize lines k (by omega)
  have hLrSz : (lines.getD r PForm.bot).formSize ≤ S :=
    formSize_getD_le_listFormSize lines r (by omega)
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
        rw [hst] at hstepMatch
        have hik : i = k := hstepMatch.2
        have hspec := sfRun_step_spec steps hval r hr
        have hstepEq : steps[r]'hr = .subst i σ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some] at hst
          exact hst
        have hLrEq : lines.getD r PForm.bot = (lines.getD k PForm.bot).subst σ := by
          have h1 := hspec.2.1
          rw [hstepEq, SFStep.formula, hspec.2.2.2 i (hik ▸ hkr), hik] at h1
          exact h1
        let sc := allocSubstCands ea (plans r).mainEnv (hplansEnv r hkr hr) (lines.getD k PForm.bot) σ vs
        refine ⟨sc.1, ?_, sc.2.2.1, ?_⟩
        · rcases sc.2.1 with ⟨m, hm, hl, hs⟩
          refine ⟨m, hm, ?_, hs⟩
          have hsubSz : ((lines.getD k PForm.bot).subst σ).formSize ≤ S := by rw [← hLrEq]; exact hLrSz
          exact Nat.le_trans hl (Nat.mul_le_mul_left vs.length hsubSz)
        · intro v hv
          exact sc.2.2.2 v (hvsAll _ hLkMem v hv) hv
  -- Step B: compile testTree for lines.getD k at candEnv
  let tw := compileWire candRes.1.1 candRes.1.2.1 candRes.2.2.1 (lines.getD k PForm.bot)
  have hprev2 : ∀ v, prevEnv v < tw.1.1.nextVar := fun v =>
    let ⟨_, hm1, _, _⟩ := candRes.2.1; let ⟨_, hm2, _, _⟩ := tw.2.1
    nextVar_mono hm2 (nextVar_mono hm1 (hprev v))
  have hcand2 : ∀ v, candRes.1.2.1 v < tw.1.1.nextVar := fun v =>
    let ⟨_, hm2, _, _⟩ := tw.2.1; nextVar_mono hm2 (candRes.2.2.1 v)
  -- Step C: allocate MUX layer
  let mx := allocMuxLayer hbase tw.1.1 tw.1.2.root tw.2.2.1 candRes.1.2.1 prevEnv hcand2 hprev2 vs
  let entry : MuxEntry :=
    ⟨r, sl, candRes.1.2.1, candRes.1.2.2, tw.1.2, prevEnv, mx.1.2⟩
  refine ⟨(mx.1.1, mx.1.2, entry), ?_, mx.2.2.1, rfl, rfl, rfl, rfl, ?_⟩
  · rcases candRes.2.1 with ⟨m1, hm1, hl1, hs1⟩
    rcases tw.2.1 with ⟨m2, hm2, hl2, hs2⟩
    rcases mx.2.1 with ⟨m3, hm3, hl3, hs3⟩
    refine ⟨m1 ++ m2 ++ m3, by simp only [hm3, hm2, hm1, List.append_assoc], ?_, ?_⟩
    · rw [List.length_append, List.length_append]
      exact Nat.add_le_add (Nat.add_le_add hl1 (Nat.le_trans hl2 hLkSz)) (Nat.le_of_eq hl3)
    · intro d hd
      rcases List.mem_append.mp hd with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact Nat.le_trans (hs1 d h1) (by decide)
        · exact Nat.le_trans (hs2 d h2) (by decide)
      · exact hs3 d h3
  · rcases tw.2.1 with ⟨m2, hm2, _, _⟩
    rcases mx.2.1 with ⟨m3, hm3, _, _⟩
    refine ⟨hkr, hr, ?_, mx.2.2.2, ?_⟩
    · rw [hm3]; exact tw.2.2.2.append_right
    · dsimp only [entry]
      rw [hm3, hm2, List.append_assoc]
      exact candSpec_append_right _ candRes.2.2.2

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
  | (r, sl) :: rest, hnd, hrefs => by
      have hnd' := List.nodup_cons.mp hnd
      have hp0 := hrefs (r, sl) List.mem_cons_self
      let recRes := allocMuxChain hbase steps hval vs hvsAll plans k hk ea baseEnv hbaseEnv hplansEnv
        rest hnd'.2 (fun p hp => hrefs p (List.mem_cons_of_mem _ hp))
      have hplansEnv1 : ∀ r', k < r' → r' < steps.length → ∀ v, (plans r').mainEnv v < recRes.1.1.nextVar :=
        fun r' h1 h2 v => let ⟨_, hm, _, _⟩ := recRes.2.1; nextVar_mono hm (hplansEnv r' h1 h2 v)
      let step := allocOneMuxStep hbase steps hval vs hvsAll plans k hk recRes.1.1 recRes.1.2.1
        recRes.2.2.1 hplansEnv1 r sl hp0.1 hp0.2.1 hp0.2.2
      refine ⟨(step.1.1, step.1.2.1, step.1.2.2 :: recRes.1.2.2), ?_, step.2.2.1, ?_,
        by rw [List.length_cons, List.length_cons, recRes.2.2.2.2.1], ?_, ?_⟩
      · rcases recRes.2.1 with ⟨m1, hm1, hl1, hs1⟩
        rcases step.2.1 with ⟨m2, hm2, hl2, hs2⟩
        refine ⟨m1 ++ m2, by simp only [hm2, hm1, List.append_assoc], ?_, ?_⟩
        · rw [List.length_append, List.length_cons, Nat.succ_mul]
          exact Nat.add_le_add hl1 hl2
        · intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact hs1 d h1
          · exact hs2 d h2
      · rcases step.2.1 with ⟨m2, hm2, _, _⟩
        refine ⟨step.2.2.2.2.2.2.1, step.2.2.2.2.2.2.2, ?_, ?_⟩
        · intro e' he' hEq
          have hmem := recRes.2.2.2.2.2.1 e' he'
          rw [step.2.2.2.1, step.2.2.2.2.1] at hEq
          exact hnd'.1 (hEq ▸ hmem)
        · rw [step.2.2.2.2.2.1, hm2]
          exact recRes.2.2.2.1.append_right
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · rw [step.2.2.2.1, step.2.2.2.2.1]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (recRes.2.2.2.2.2.1 e he')
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨step.1.2.2, List.mem_cons_self, step.2.2.2.1, step.2.2.2.2.1⟩
        · rcases recRes.2.2.2.2.2.2 p hp' with ⟨e, he, h1, h2⟩
          exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩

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
  | k + 1, hk1, ea, hbaseEnv, plans, hInv => by
      have hk : k < steps.length := Nat.lt_of_succ_lt hk1
      have hlinesLen : (sfRun [] steps).length = steps.length := by
        rw [sfRun_length, List.length_nil, Nat.zero_add]
      have hLkSz : ((sfRun [] steps).getD k PForm.bot).formSize ≤ PForm.listFormSize (sfRun [] steps) :=
        formSize_getD_le_listFormSize (sfRun [] steps) k (hlinesLen ▸ hk)
      have hRefSpec := refsForLine_spec steps k
      have hPlansEnv : ∀ r, k < r → r < steps.length → ∀ v, (plans r).mainEnv v < ea.nextVar :=
        fun r h1 h2 v => (hInv r h1 h2).1 v
      let chRes := allocMuxChain hbase steps hval vs hvsAll plans k hk ea baseEnv hbaseEnv hPlansEnv
        (refsForLine steps k) hRefSpec.1 hRefSpec.2.2
      let cw := compileWire chRes.1.1 chRes.1.2.1 chRes.2.2.1 ((sfRun [] steps).getD k PForm.bot)
      let planK : LinePlan := ⟨chRes.1.2.1, cw.1.2, chRes.1.2.2⟩
      let plans' : Nat → LinePlan := fun i => if i = k then planK else plans i
      have hbaseEnv1 : ∀ v, baseEnv v < cw.1.1.nextVar := fun v =>
        let ⟨_, hm1, _, _⟩ := chRes.2.1; let ⟨_, hm2, _, _⟩ := cw.2.1
        nextVar_mono hm2 (nextVar_mono hm1 (hbaseEnv v))
      have hInv' : AllPlansValid base cw.1.1.defs steps (sfRun [] steps) vs plans' k := by
        rcases chRes.2.1 with ⟨m1, hm1, _, _⟩
        rcases cw.2.1 with ⟨m2, hm2, _, _⟩
        intro j hjk hjlt
        rcases Decidable.em (j = k) with rfl | hne
        · simp only [plans', ↓reduceIte, planK]
          refine ⟨fun v => nextVar_mono hm2 (chRes.2.2.1 v), cw.2.2.2, ?_,
            by rw [chRes.2.2.2.2.1]; exact hRefSpec.2.1, chRes.2.2.2.2.2.2⟩
          have hcv : ChainValid base cw.1.1.defs steps (sfRun [] steps) vs plans j
              chRes.1.2.1 chRes.1.2.2 := by rw [hm2]; exact chRes.2.2.2.1.append_right
          exact hcv.update_le (Nat.le_refl j)
        · have hjge : k + 1 ≤ j := Nat.lt_of_le_of_ne hjk (Ne.symm hne)
          have hOld := hInv j hjge hjlt
          simp only [plans', hne, ↓reduceIte]
          refine ⟨fun v => nextVar_mono hm2 (nextVar_mono hm1 (hOld.1 v)), ?_, ?_, hOld.2.2.2.1, hOld.2.2.2.2⟩
          · rw [hm2, hm1, List.append_assoc]; exact hOld.2.1.append_right
          · have hcv : ChainValid base cw.1.1.defs steps (sfRun [] steps) vs plans j
                (plans j).mainEnv (plans j).chain := by
              rw [hm2, hm1, List.append_assoc]; exact hOld.2.2.1.append_right
            exact hcv.update_le hjk
      let recRes := buildAllPlansLoop hbase steps hval vs hvsAll baseEnv k hk cw.1.1 hbaseEnv1 plans' hInv'
      refine ⟨recRes.1, ?_, ?_, recRes.2.2.2⟩
      · rcases chRes.2.1 with ⟨m1, hm1, hl1, hs1⟩
        rcases cw.2.1 with ⟨m2, hm2, hl2, hs2⟩
        rcases recRes.2.1 with ⟨m3, hm3, hl3, hs3⟩
        refine ⟨m1 ++ m2 ++ m3, by simp only [hm3, hm2, hm1, List.append_assoc], ?_, ?_⟩
        · have h1 : m1.length ≤ 2 * steps.length *
              (vs.length * PForm.listFormSize (sfRun [] steps) +
                PForm.listFormSize (sfRun [] steps) + vs.length) :=
            Nat.le_trans hl1 (Nat.mul_le_mul_right _ hRefSpec.2.1)
          have h2 : m2.length ≤ PForm.listFormSize (sfRun [] steps) := Nat.le_trans hl2 hLkSz
          rw [List.length_append, List.length_append, Nat.succ_mul k, Nat.add_comm (k * _)]
          exact Nat.add_le_add (Nat.add_le_add h1 h2) hl3
        · intro d hd
          rcases List.mem_append.mp hd with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hs1 d h1
            · exact Nat.le_trans (hs2 d h2) (by decide)
          · exact hs3 d h3
      · intro j hj1 hj2
        have hne : j ≠ k := Nat.ne_of_gt hj1
        have heq := recRes.2.2.1 j (Nat.le_of_succ_le hj1) hj2
        simp only [plans', hne, ↓reduceIte] at heq
        exact heq

/-! ### Phase 2: Forward `EF` Derivation Replay and MUX Chain Unpeeling -/

private abbrev EqMapInv {hyps : List PForm} (b : GFBuilder pformLang stdPFormRules hyps)
    (mEnv curEnv : Nat → Nat) (vs : List Nat) (eqMap : Nat → Nat) : Prop :=
  ∀ v ∈ vs, eqMap v < b.steps.length ∧
    b.lines.getD (eqMap v) pformLang.botForm = (PForm.var (mEnv v)).iff (PForm.var (curEnv v))

private abbrev GEqMapInv {hyps : List PForm} (b : GFBuilder pformLang stdPFormRules hyps)
    (G : PForm) (mEnv cEnv : Nat → Nat) (vs : List Nat) (gMap : Nat → Nat) : Prop :=
  ∀ v ∈ vs, gMap v < b.steps.length ∧
    b.lines.getD (gMap v) pformLang.botForm = G.imp ((PForm.var (mEnv v)).iff (PForm.var (cEnv v)))

private def initEqMap {hyps : List PForm} (b : GFBuilder pformLang stdPFormRules hyps)
    (mEnv : Nat → Nat) : (vs : List Nat) →
    { r : GFBuilder pformLang stdPFormRules hyps × (Nat → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ k < b.steps.length, r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
      EqMapInv r.1 mEnv mEnv vs r.2 ∧
      r.1.linesSize ≤ b.linesSize + wireSchemaMaxSize * vs.length }
  | [] =>
      ⟨(b, fun _ => 0), Nat.le_refl _, fun _ _ => rfl, (fun _ h => by cases h), Nat.le_add_right _ _⟩
  | v :: vs => by
      let recRes := initEqMap b mEnv vs
      let r1 := wirePushIffRefl recRes.1.1 (mEnv v)
      let eq' : Nat → Nat := fun x => if x = v then r1.1.2 else recRes.1.2 x
      refine ⟨(r1.1.1, eq'), Nat.le_trans recRes.2.1 r1.2.1,
        fun k hk => (r1.2.2.1 k (Nat.lt_of_lt_of_le hk recRes.2.1)).trans (recRes.2.2.1 k hk),
        ?_, le_add_chain2 recRes.2.2.2.2 r1.2.2.2.2.2 (by rw [List.length_cons, Nat.mul_succ])⟩
      intro x hx
      dsimp only [eq']
      rcases Decidable.em (x = v) with rfl | hne
      · simp only [↓reduceIte]; exact ⟨r1.2.2.2.1, r1.2.2.2.2.1⟩
      · simp only [hne, ↓reduceIte]
        have hprev := recRes.2.2.2.1 x ((List.mem_cons.mp hx).resolve_left hne)
        have hm := widx_mono_old r1 hprev.1
        exact ⟨hm.1, hm.2.trans hprev.2⟩

private def buildGuardedEqOne {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (t mv curV candV prevV iEq : Nat) (hiEq : iEq < b.steps.length)
    (hgEq : b.lines.getD iEq pformLang.botForm = (PForm.var mv).iff (PForm.var curV))
    (hmMux : (PForm.var curV).iff
      (PForm.iteForm (PForm.var t).neg (PForm.var candV) (PForm.var prevV)) ∈
      pefExtHyps base defs) :
    WIdx (pefExtHyps base defs) b
      ((PForm.var t).neg.imp ((PForm.var mv).iff (PForm.var candV))) wireNodeConst := by
  let rH := wirePushHyp b _ hmMux
  let σIT : Nat → PForm := fun v =>
    if v = 0 then PForm.var curV else if v = 1 then PForm.var t
    else if v = 2 then PForm.var candV else PForm.var prevV
  have hσIT : ∀ v, (σIT v).formSize ≤ 1 := fun v => by
    dsimp only [σIT]; split; rfl; split; rfl; split <;> rfl
  let rIT := wirePushSchema1 rH.1 wireIteNegTrue σIT (Nat.le_refl 1) hσIT wireIteNegTrue_le
    (rH.1.steps.length - 1) (by have := rH.2.1; omega) rH.2.2.2.1
  have mEq1 := wireRes_mono_old rH hiEq
  have mEq2 := wireRes_mono_old rIT mEq1.1
  let rL := wireLiftG rIT.1 (PForm.var t).neg ((PForm.var mv).iff (PForm.var curV)) iEq
    mEq2.1 (mEq2.2.trans (mEq1.2.trans hgEq))
  let σGT : Nat → PForm := fun v =>
    if v = 0 then (PForm.var t).neg else if v = 1 then PForm.var mv
    else if v = 2 then PForm.var curV else PForm.var candV
  have hσGT : ∀ v, (σGT v).formSize ≤ 3 := fun v => by
    dsimp only [σGT]
    split; · simp only [PForm.neg, PForm.formSize]; decide
    split; · simp only [PForm.formSize]; decide
    split <;> simp only [PForm.formSize] <;> decide
  have mIT := wireRes_mono_old rL (by have := rIT.2.1; omega : rIT.1.steps.length - 1 < rIT.1.steps.length)
  let rGT := wirePushSchema2 rL.1 wireGuardedTrans σGT (by decide : 1 ≤ 3) hσGT wireGuardedTrans_le
    (rL.1.steps.length - 1) (rIT.1.steps.length - 1) (by have := rL.2.1; omega) mIT.1
    rL.2.2.2.1 (mIT.2.trans rIT.2.2.2.1)
  refine ⟨(rGT.1, rGT.1.steps.length - 1),
    Nat.le_of_lt (Nat.lt_trans rH.2.1 (Nat.lt_trans rIT.2.1 (Nat.lt_trans rL.2.1 rGT.2.1))),
    fun k hk => ?_, by dsimp only; have := rGT.2.1; omega, rGT.2.2.2.1, ?_⟩
  · have k1 := wireRes_mono_old rH hk
    have k2 := wireRes_mono_old rIT k1.1
    have k3 := wireRes_mono_old rL k2.1
    have k4 := wireRes_mono_old rGT k3.1
    exact k4.2.trans (k3.2.trans (k2.2.trans k1.2))
  · dsimp only
    have hHs : rH.1.linesSize ≤ b.linesSize + 43 := rH.2.2.2.2
    have hLs : rL.1.linesSize ≤ rIT.1.linesSize + 43 := rL.2.2.2.2
    exact le_add_chain4 hHs rIT.2.2.2.2 hLs rGT.2.2.2.2 (by dsimp only [wireNodeConst]; omega)

private def buildGuardedEqMap {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (t : Nat) (mEnv curEnv cEnv pEnv eqMap : Nat → Nat) :
    (vs : List Nat) →
    EqMapInv b mEnv curEnv vs eqMap →
    MuxLayerDef base defs vs t cEnv pEnv curEnv →
    { r : GFBuilder pformLang stdPFormRules (pefExtHyps base defs) × (Nat → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ k < b.steps.length, r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
      GEqMapInv r.1 (PForm.var t).neg mEnv cEnv vs r.2 ∧
      r.1.linesSize ≤ b.linesSize + wireNodeConst * vs.length }
  | [], _, _ =>
      ⟨(b, fun _ => 0), Nat.le_refl _, fun _ _ => rfl, (fun _ h => by cases h), Nat.le_add_right _ _⟩
  | v :: vs, hEq, hMux => by
      let recRes := buildGuardedEqMap b t mEnv curEnv cEnv pEnv eqMap vs
        (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
        (fun x hx => hMux x (List.mem_cons_of_mem _ hx))
      have hEq0 := hEq v List.mem_cons_self
      have hiEq1 : eqMap v < recRes.1.1.steps.length := Nat.lt_of_lt_of_le hEq0.1 recRes.2.1
      have hgEq1 : recRes.1.1.lines.getD (eqMap v) pformLang.botForm =
          (PForm.var (mEnv v)).iff (PForm.var (curEnv v)) :=
        (recRes.2.2.1 _ hEq0.1).trans hEq0.2
      have hmMux : (PForm.var (curEnv v)).iff
          (PForm.iteForm (PForm.var t).neg (PForm.var (cEnv v)) (PForm.var (pEnv v))) ∈
          pefExtHyps base defs := by
        rcases hMux v List.mem_cons_self with ⟨j, hj, hw, hd⟩
        rw [hw, ← hd]; exact mem_pefExtHyps_getElem base defs j hj
      let r1 := buildGuardedEqOne recRes.1.1 t (mEnv v) (curEnv v) (cEnv v) (pEnv v)
        (eqMap v) hiEq1 hgEq1 hmMux
      let gMap' : Nat → Nat := fun x => if x = v then r1.1.2 else recRes.1.2 x
      refine ⟨(r1.1.1, gMap'), Nat.le_trans recRes.2.1 r1.2.1,
        fun k hk => (r1.2.2.1 k (Nat.lt_of_lt_of_le hk recRes.2.1)).trans (recRes.2.2.1 k hk),
        ?_, le_add_chain2 recRes.2.2.2.2 r1.2.2.2.2.2 (by rw [List.length_cons, Nat.mul_succ])⟩
      intro x hx
      dsimp only [gMap']
      rcases Decidable.em (x = v) with rfl | hne
      · simp only [↓reduceIte]; exact ⟨r1.2.2.2.1, r1.2.2.2.2.1⟩
      · simp only [hne, ↓reduceIte]
        have hprev := recRes.2.2.2.1 x ((List.mem_cons.mp hx).resolve_left hne)
        have hm := widx_mono_old r1 hprev.1
        exact ⟨hm.1, hm.2.trans hprev.2⟩

private def updateEqOne {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (t mv curV candV prevV iEq iT : Nat)
    (hiEq : iEq < b.steps.length) (hiT : iT < b.steps.length)
    (hgEq : b.lines.getD iEq pformLang.botForm = (PForm.var mv).iff (PForm.var curV))
    (hgT : b.lines.getD iT pformLang.botForm = PForm.var t)
    (hmMux : (PForm.var curV).iff
      (PForm.iteForm (PForm.var t).neg (PForm.var candV) (PForm.var prevV)) ∈
      pefExtHyps base defs) :
    WIdx (pefExtHyps base defs) b ((PForm.var mv).iff (PForm.var prevV)) wireNodeConst := by
  let rH := wirePushHyp b _ hmMux
  have mT := wireRes_mono_old rH hiT
  let σIF : Nat → PForm := fun v =>
    if v = 0 then PForm.var curV else if v = 1 then PForm.var t
    else if v = 2 then PForm.var candV else PForm.var prevV
  have hσIF : ∀ v, (σIF v).formSize ≤ 1 := fun v => by
    dsimp only [σIF]; split; rfl; split; rfl; split <;> rfl
  let rIF := wirePushSchema2 rH.1 wireIteNegFalse σIF (Nat.le_refl 1) hσIF wireIteNegFalse_le
    (rH.1.steps.length - 1) iT (by have := rH.2.1; omega) mT.1 rH.2.2.2.1 (mT.2.trans hgT)
  have mEq1 := wireRes_mono_old rH hiEq
  have mEq2 := wireRes_mono_old rIF mEq1.1
  let σTr : Nat → PForm := fun v =>
    if v = 0 then PForm.var mv else if v = 1 then PForm.var curV else PForm.var prevV
  have hσTr : ∀ v, (σTr v).formSize ≤ 1 := fun v => by
    dsimp only [σTr]; split; rfl; split <;> rfl
  let rTr := wirePushSchema2 rIF.1 wireIffTrans σTr (Nat.le_refl 1) hσTr wireIffTrans_le
    iEq (rIF.1.steps.length - 1) mEq2.1 (by have := rIF.2.1; omega)
    (mEq2.2.trans (mEq1.2.trans hgEq)) rIF.2.2.2.1
  refine ⟨(rTr.1, rTr.1.steps.length - 1),
    Nat.le_of_lt (Nat.lt_trans rH.2.1 (Nat.lt_trans rIF.2.1 rTr.2.1)),
    fun k hk => ?_, by dsimp only; have := rTr.2.1; omega, rTr.2.2.2.1, ?_⟩
  · have k1 := wireRes_mono_old rH hk
    have k2 := wireRes_mono_old rIF k1.1
    have k3 := wireRes_mono_old rTr k2.1
    exact k3.2.trans (k2.2.trans k1.2)
  · dsimp only
    have hHs : rH.1.linesSize ≤ b.linesSize + 43 := rH.2.2.2.2
    exact le_add_chain3 hHs rIF.2.2.2.2 rTr.2.2.2.2 (by dsimp only [wireNodeConst]; omega)

private def updateEqMap {base : Nat} {defs : List PForm}
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (t iT : Nat) (hiT : iT < b.steps.length) (hgT : b.lines.getD iT pformLang.botForm = PForm.var t)
    (mEnv curEnv cEnv pEnv eqMap : Nat → Nat) :
    (vs : List Nat) →
    EqMapInv b mEnv curEnv vs eqMap →
    MuxLayerDef base defs vs t cEnv pEnv curEnv →
    { r : GFBuilder pformLang stdPFormRules (pefExtHyps base defs) × (Nat → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ k < b.steps.length, r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
      EqMapInv r.1 mEnv pEnv vs r.2 ∧
      r.1.linesSize ≤ b.linesSize + wireNodeConst * vs.length }
  | [], _, _ =>
      ⟨(b, fun _ => 0), Nat.le_refl _, fun _ _ => rfl, (fun _ h => by cases h), Nat.le_add_right _ _⟩
  | v :: vs, hEq, hMux => by
      let recRes := updateEqMap b t iT hiT hgT mEnv curEnv cEnv pEnv eqMap vs
        (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
        (fun x hx => hMux x (List.mem_cons_of_mem _ hx))
      have hEq0 := hEq v List.mem_cons_self
      have hiEq1 : eqMap v < recRes.1.1.steps.length := Nat.lt_of_lt_of_le hEq0.1 recRes.2.1
      have hgEq1 : recRes.1.1.lines.getD (eqMap v) pformLang.botForm =
          (PForm.var (mEnv v)).iff (PForm.var (curEnv v)) :=
        (recRes.2.2.1 _ hEq0.1).trans hEq0.2
      have hiT1 : iT < recRes.1.1.steps.length := Nat.lt_of_lt_of_le hiT recRes.2.1
      have hgT1 : recRes.1.1.lines.getD iT pformLang.botForm = PForm.var t :=
        (recRes.2.2.1 _ hiT).trans hgT
      have hmMux : (PForm.var (curEnv v)).iff
          (PForm.iteForm (PForm.var t).neg (PForm.var (cEnv v)) (PForm.var (pEnv v))) ∈
          pefExtHyps base defs := by
        rcases hMux v List.mem_cons_self with ⟨j, hj, hw, hd⟩
        rw [hw, ← hd]; exact mem_pefExtHyps_getElem base defs j hj
      let r1 := updateEqOne recRes.1.1 t (mEnv v) (curEnv v) (cEnv v) (pEnv v)
        (eqMap v) iT hiEq1 hiT1 hgEq1 hgT1 hmMux
      let eq' : Nat → Nat := fun x => if x = v then r1.1.2 else recRes.1.2 x
      refine ⟨(r1.1.1, eq'), Nat.le_trans recRes.2.1 r1.2.1,
        fun k hk => (r1.2.2.1 k (Nat.lt_of_lt_of_le hk recRes.2.1)).trans (recRes.2.2.1 k hk),
        ?_, le_add_chain2 recRes.2.2.2.2 r1.2.2.2.2.2 (by rw [List.length_cons, Nat.mul_succ])⟩
      intro x hx
      dsimp only [eq']
      rcases Decidable.em (x = v) with rfl | hne
      · simp only [↓reduceIte]; exact ⟨r1.2.2.2.1, r1.2.2.2.2.1⟩
      · simp only [hne, ↓reduceIte]
        have hprev := recRes.2.2.2.1 x ((List.mem_cons.mp hx).resolve_left hne)
        have hm := widx_mono_old r1 hprev.1
        exact ⟨hm.1, hm.2.trans hprev.2⟩

private def unpeelOneMuxEntry {base : Nat} {defs : List PForm}
    (vs : List Nat) (Lk : PForm) (hLkVars : ∀ v, Lk.occursIn v = true → v ∈ vs)
    (mEnv curEnv : Nat → Nat) (mainTree : WireTree)
    (hMainMatch : mainTree.Matches base defs mEnv Lk)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (iMain : Nat) (hiMain : iMain < b.steps.length)
    (hgMain : b.lines.getD iMain pformLang.botForm = PForm.var mainTree.root)
    (eqMap : Nat → Nat) (hEq : EqMapInv b mEnv curEnv vs eqMap)
    (e : MuxEntry) (heCur : e.muxWires = curEnv)
    (heMatch : e.testTree.Matches base defs e.candEnv Lk)
    (heMux : MuxLayerDef base defs vs e.testTree.root e.candEnv e.prevEnv e.muxWires) :
    { r : GFBuilder pformLang stdPFormRules (pefExtHyps base defs) × Nat × (Nat → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ j < b.steps.length, r.1.lines.getD j pformLang.botForm = b.lines.getD j pformLang.botForm) ∧
      r.2.1 < r.1.steps.length ∧
      r.1.lines.getD r.2.1 pformLang.botForm = PForm.var e.testTree.root ∧
      EqMapInv r.1 mEnv e.prevEnv vs r.2.2 ∧
      r.1.linesSize ≤ b.linesSize + wireNodeConst * (2 * vs.length + Lk.formSize + 1) } := by
  have heMux' : MuxLayerDef base defs vs e.testTree.root e.candEnv e.prevEnv curEnv := by
    rwa [← heCur]
  let gRes := buildGuardedEqMap b e.testTree.root mEnv curEnv e.candEnv e.prevEnv eqMap vs hEq heMux'
  let G := (PForm.var e.testTree.root).neg
  have hG : G.formSize ≤ 3 := by simp only [G, PForm.neg, PForm.formSize]; decide
  let cRes := proveGuardedWireCongr G hG mEnv e.candEnv gRes.1.1 gRes.1.2 Lk mainTree e.testTree
    hMainMatch heMatch (fun v hv => gRes.2.2.2.1 v (hLkVars v hv))
  have hiMain1 : iMain < gRes.1.1.steps.length := Nat.lt_of_lt_of_le hiMain gRes.2.1
  have mMain := widx_mono_old cRes hiMain1
  let σF : Nat → PForm := fun v => if v = 0 then PForm.var mainTree.root else PForm.var e.testTree.root
  have hσF : ∀ v, (σF v).formSize ≤ 1 := fun v => by dsimp only [σF]; split <;> rfl
  let rF := wirePushSchema2 cRes.1.1 wireMuxFinish σF (Nat.le_refl 1) hσF wireMuxFinish_le
    cRes.1.2 iMain cRes.2.2.2.1 mMain.1 cRes.2.2.2.2.1
    (mMain.2.trans ((gRes.2.2.1 _ hiMain).trans hgMain))
  have hiT0 : rF.1.steps.length - 1 < rF.1.steps.length := by have := rF.2.1; omega
  have hEqF : EqMapInv rF.1 mEnv curEnv vs eqMap := by
    intro v hv
    have h0 := hEq v hv
    have h1 : eqMap v < gRes.1.1.steps.length := Nat.lt_of_lt_of_le h0.1 gRes.2.1
    have h2 := widx_mono_old cRes h1
    have h3 := wireRes_mono_old rF h2.1
    exact ⟨h3.1, h3.2.trans (h2.2.trans ((gRes.2.2.1 _ h0.1).trans h0.2))⟩
  let uRes := updateEqMap rF.1 e.testTree.root (rF.1.steps.length - 1) hiT0 rF.2.2.2.1
    mEnv curEnv e.candEnv e.prevEnv eqMap vs hEqF heMux'
  refine ⟨(uRes.1.1, rF.1.steps.length - 1, uRes.1.2),
    Nat.le_trans gRes.2.1 (Nat.le_trans cRes.2.1 (Nat.le_trans (Nat.le_of_lt rF.2.1) uRes.2.1)),
    fun j hj => ?_, Nat.lt_of_lt_of_le hiT0 uRes.2.1,
    (uRes.2.2.1 _ hiT0).trans rF.2.2.2.1, uRes.2.2.2.1, ?_⟩
  · have j1 : j < gRes.1.1.steps.length := Nat.lt_of_lt_of_le hj gRes.2.1
    have j2 := widx_mono_old cRes j1
    have j3 := wireRes_mono_old rF j2.1
    exact (uRes.2.2.1 j j3.1).trans (j3.2.trans (j2.2.trans (gRes.2.2.1 j hj)))
  · have hbound : wireNodeConst * vs.length + wireNodeConst * Lk.formSize +
        3 * wireSchemaMaxSize * 1 + wireNodeConst * vs.length ≤
        wireNodeConst * (2 * vs.length + Lk.formSize + 1) := by
      have h3 : 3 * wireSchemaMaxSize * 1 ≤ wireNodeConst := by dsimp only [wireNodeConst]; omega
      simp only [Nat.mul_add, Nat.mul_one, Nat.two_mul]; omega
    exact le_add_chain4 gRes.2.2.2.2 cRes.2.2.2.2.2 rF.2.2.2.2 uRes.2.2.2.2 hbound

private def updDMap (dmap : Nat → Nat → Bool → Nat) (k r : Nat) (sl : Bool) (val : Nat) :
    Nat → Nat → Bool → Nat :=
  fun k' r' sl' => if k' = k ∧ r' = r ∧ sl' = sl then val else dmap k' r' sl'

private theorem updDMap_ne_k (dmap : Nat → Nat → Bool → Nat) (k r : Nat) (sl : Bool) (val : Nat)
    {k' r' : Nat} {sl' : Bool} (h : k' ≠ k) :
    updDMap dmap k r sl val k' r' sl' = dmap k' r' sl' := by
  dsimp only [updDMap]; split
  · rename_i hc; exact False.elim (h hc.1)
  · rfl

private theorem updDMap_ne_pair (dmap : Nat → Nat → Bool → Nat) (k r : Nat) (sl : Bool) (val : Nat)
    {r' : Nat} {sl' : Bool} (h : (r, sl) ≠ (r', sl')) :
    updDMap dmap k r sl val k r' sl' = dmap k r' sl' := by
  dsimp only [updDMap]; split
  · rename_i hc; exact False.elim (h (Prod.ext hc.2.1.symm hc.2.2.symm))
  · rfl

private theorem updDMap_self (dmap : Nat → Nat → Bool → Nat) (k r : Nat) (sl : Bool) (val : Nat) :
    updDMap dmap k r sl val k r sl = val := by
  dsimp only [updDMap]; split
  · rfl
  · rename_i hc; exact False.elim (hc ⟨rfl, rfl, rfl⟩)

private def wireUnpeelMuxChain {base : Nat} {defs : List PForm}
    (steps : List SFStep) (lines : List PForm) (vs : List Nat) (plans : Nat → LinePlan)
    (k : Nat) (hLkVars : ∀ v, (lines.getD k PForm.bot).occursIn v = true → v ∈ vs)
    (mEnv : Nat → Nat) (mainTree : WireTree)
    (hMainMatch : mainTree.Matches base defs mEnv (lines.getD k PForm.bot))
    (ch : List MuxEntry) (curEnv : Nat → Nat)
    (hCh : ChainValid base defs steps lines vs plans k curEnv ch)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (iMain : Nat) (hiMain : iMain < b.steps.length)
    (hgMain : b.lines.getD iMain pformLang.botForm = PForm.var mainTree.root)
    (eqMap : Nat → Nat) (hEq : EqMapInv b mEnv curEnv vs eqMap)
    (dmap : Nat → Nat → Bool → Nat) :
    { r : GFBuilder pformLang stdPFormRules (pefExtHyps base defs) × (Nat → Nat → Bool → Nat) //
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
      match unpeelOneMuxEntry vs (lines.getD k PForm.bot) hLkVars mEnv curEnv mainTree
        hMainMatch b iMain hiMain hgMain eqMap hEq e hCh.1 hCh.2.1.2.2.1 hCh.2.1.2.2.2.1 with
      | ⟨(b1, iTest, eqMap1), hle1, hold1, hiT1, hgT1, hEq1, hsz1⟩ =>
        match wireUnpeelMuxChain steps lines vs plans k hLkVars mEnv mainTree hMainMatch
          rest e.prevEnv hCh.2.2.2 b1 iMain (Nat.lt_of_lt_of_le hiMain hle1)
          ((hold1 _ hiMain).trans hgMain) eqMap1 hEq1 (updDMap dmap k e.refStep e.slot iTest) with
        | ⟨(b2, dmap2), hle2, hold2, hneK2, hneP2, hmem2, hsz2⟩ =>
          ⟨(b2, dmap2), Nat.le_trans hle1 hle2,
            fun j hj => (hold2 j (Nat.lt_of_lt_of_le hj hle1)).trans (hold1 j hj),
            fun k' r' sl' hne => (hneK2 k' r' sl' hne).trans (updDMap_ne_k _ _ _ _ _ hne),
            fun r' sl' hneAll =>
              (hneP2 r' sl' (fun x hx => hneAll x (List.mem_cons_of_mem _ hx))).trans
                (updDMap_ne_pair _ _ _ _ _ (hneAll e List.mem_cons_self)),
            fun e' he' => by
              rcases List.mem_cons.mp he' with rfl | hrest
              · rw [(hneP2 e'.refStep e'.slot hCh.2.2.1).trans (updDMap_self _ _ _ _ _)]
                exact ⟨Nat.lt_of_lt_of_le hiT1 hle2, (hold2 _ hiT1).trans hgT1⟩
              · exact hmem2 e' hrest,
            le_add_chain2 hsz1 hsz2 (by rw [List.length_cons, Nat.succ_mul rest.length, Nat.add_comm])⟩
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
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (done : Nat) (dmap : Nat → Nat → Bool → Nat) : Prop :=
  ∀ k < done, ∀ e ∈ (plans k).chain,
    dmap k e.refStep e.slot < b.steps.length ∧
    b.lines.getD (dmap k e.refStep e.slot) pformLang.botForm = PForm.var e.testTree.root

private def runForwardStep {base : Nat} {defs : List PForm}
    (steps : List SFStep) (hval : sfStepsValid [] steps = true)
    (vs : List Nat) (hvsAll : ∀ φ ∈ sfRun [] steps, ∀ v, φ.occursIn v = true → v ∈ vs)
    (plans : Nat → LinePlan) (hPlans : AllPlansValid base defs steps (sfRun [] steps) vs plans 0)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base defs))
    (dmap : Nat → Nat → Bool → Nat) (k : Nat) (hk : k < steps.length)
    (hDMap : DMapValid plans b k dmap) :
    let S := PForm.listFormSize (sfRun [] steps)
    { r : GFBuilder pformLang stdPFormRules (pefExtHyps base defs) × Nat × (Nat → Nat → Bool → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ j < b.steps.length, r.1.lines.getD j pformLang.botForm = b.lines.getD j pformLang.botForm) ∧
      r.2.1 < r.1.steps.length ∧
      r.1.lines.getD r.2.1 pformLang.botForm = PForm.var (plans k).mainTree.root ∧
      DMapValid plans r.1 (k + 1) r.2.2 ∧
      r.1.linesSize ≤ b.linesSize +
        (wireAxConst * S + wireSchemaMaxSize * vs.length +
          2 * steps.length * (wireNodeConst * (2 * vs.length + S + 1))) } := by
  intro S
  have hlinesLen : (sfRun [] steps).length = steps.length := by
    rw [sfRun_length, List.length_nil, Nat.zero_add]
  have hspec := sfRun_step_spec steps hval k hk
  have hPlk := hPlans k (Nat.zero_le k) hk
  have hLkSz : ((sfRun [] steps).getD k PForm.bot).formSize ≤ S :=
    formSize_getD_le_listFormSize (sfRun [] steps) k (by omega)
  have hLkMem : (sfRun [] steps).getD k PForm.bot ∈ sfRun [] steps := by
    have hlt : k < (sfRun [] steps).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  -- Step 1: derive PForm.var (plans k).mainTree.root
  let mainRes : WIdx (pefExtHyps base defs) b (PForm.var (plans k).mainTree.root) (wireAxConst * S) := by
    cases hst : steps[k]'hk with
    | axK φ ψ =>
        have hEq : (sfRun [] steps).getD k PForm.bot = φ.imp (ψ.imp φ) := by
          have h1 := hspec.2.1; rw [hst] at h1; exact h1
        have hm := hPlk.2.1; rw [hEq] at hm
        let d := wireDeriveK (plans k).mainEnv b φ ψ (plans k).mainTree hm
        exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
          le_add_of_le d.2.2.2.2.2 (Nat.mul_le_mul_left _ (by rw [← hEq]; exact hLkSz))⟩
    | axS φ ψ χ =>
        have hEq : (sfRun [] steps).getD k PForm.bot = (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)) := by
          have h1 := hspec.2.1; rw [hst] at h1; exact h1
        have hm := hPlk.2.1; rw [hEq] at hm
        let d := wireDeriveS (plans k).mainEnv b φ ψ χ (plans k).mainTree hm
        exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
          le_add_of_le d.2.2.2.2.2 (Nat.mul_le_mul_left _ (by rw [← hEq]; exact hLkSz))⟩
    | axDN φ =>
        have hEq : (sfRun [] steps).getD k PForm.bot = φ.neg.neg.imp φ := by
          have h1 := hspec.2.1; rw [hst] at h1; exact h1
        have hm := hPlk.2.1; rw [hEq] at hm
        let d := wireDeriveDN (plans k).mainEnv b φ (plans k).mainTree hm
        exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
          le_add_of_le d.2.2.2.2.2 (Nat.mul_le_mul_left _ (by rw [← hEq]; exact hLkSz))⟩
    | mp i j =>
        have hv0 := hspec.1; rw [hst] at hv0
        simp only [SFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv0
        have hi : i < k := by have := hspec.2.2.1; omega
        have hj : j < k := by have := hspec.2.2.1; omega
        have hprevI := hspec.2.2.2 i hi
        have hprevJ := hspec.2.2.2 j hj
        have hstGetD : steps.getD k (.axDN PForm.bot) = .mp i j := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hst]
        cases hLi : (sfRun [] steps).getD i PForm.bot with
        | var _ => rw [hprevI, hLi] at hv0; cases hv0.2
        | bot => rw [hprevI, hLi] at hv0; cases hv0.2
        | imp α β =>
            rw [hprevI, hLi] at hv0
            have hLj : (sfRun [] steps).getD j PForm.bot = α := by
              rw [← hprevJ]; exact of_decide_eq_true hv0.2
            have hLk : (sfRun [] steps).getD k PForm.bot = β := by
              have h1 := hspec.2.1; rw [hst, SFStep.formula, hprevI, hLi] at h1; exact h1
            have hPli := hPlans i (Nat.zero_le i) (by omega)
            have hPlj := hPlans j (Nat.zero_le j) (by omega)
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
            have hdmI := hDMap i hi rImp.1 rImp.2.1
            have hdmJ := hDMap j hj rAnt.1 rAnt.2.1
            rw [rImp.2.2.1, rImp.2.2.2] at hdmI
            rw [rAnt.2.2.1, rAnt.2.2.2] at hdmJ
            have hmI : rImp.1.testTree.Matches base defs (plans k).mainEnv (α.imp β) := by
              rw [← hcEnvI, ← hLi]; exact hvI.2.2.1
            have hmJ : rAnt.1.testTree.Matches base defs (plans k).mainEnv α := by
              rw [← hcEnvJ, ← hLj]; exact hvJ.2.2.1
            have hmK : (plans k).mainTree.Matches base defs (plans k).mainEnv β := by
              rw [← hLk]; exact hPlk.2.1
            have hLiSz : (α.imp β).formSize ≤ S := by
              rw [← hLi]
              exact formSize_getD_le_listFormSize (sfRun [] steps) i (by rw [hlinesLen]; exact Nat.lt_trans hi hk)
            let d := wireDeriveMP (plans k).mainEnv b α β rImp.1.testTree rAnt.1.testTree
              (plans k).mainTree hmI hmJ hmK (dmap i k false) (dmap j k true)
              hdmI.1 hdmJ.1 hdmI.2 hdmJ.2
            exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
              le_add_of_le d.2.2.2.2.2 (Nat.mul_le_mul_left _ hLiSz)⟩
    | subst i σ =>
        have hv0 := hspec.1; rw [hst] at hv0
        have hi : i < k := by
          have hlt := of_decide_eq_true hv0; have := hspec.2.2.1; omega
        have hprevI := hspec.2.2.2 i hi
        have hLk : (sfRun [] steps).getD k PForm.bot = ((sfRun [] steps).getD i PForm.bot).subst σ := by
          have h1 := hspec.2.1; rw [hst, SFStep.formula, hprevI] at h1; exact h1
        have hstGetD : steps.getD k (.axDN PForm.bot) = .subst i σ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hst]
        have hPli := hPlans i (Nat.zero_le i) (by omega)
        have hexI := hPli.2.2.2.2 (k, false)
          (mem_refsForLine_of_step steps hi hk (by rw [hstGetD]; simp [refsForStep]))
        let rPrem := findMuxEntryOfExists k false (plans i).chain hexI
        have hvI := chainValid_mem_entry hPli.2.2.1 rPrem.1 rPrem.2.1
        have hSub := hvI.2.2.2.2; rw [rPrem.2.2.1, hstGetD] at hSub
        have hdmI := hDMap i hi rPrem.1 rPrem.2.1
        rw [rPrem.2.2.1, rPrem.2.2.2] at hdmI
        have hmK : (plans k).mainTree.Matches base defs (plans k).mainEnv
            (((sfRun [] steps).getD i PForm.bot).subst σ) := by
          rw [← hLk]; exact hPlk.2.1
        let d := wireDeriveSubst rPrem.1.candEnv (plans k).mainEnv σ rPrem.1.candTrees b
          ((sfRun [] steps).getD i PForm.bot) rPrem.1.testTree (plans k).mainTree
          hvI.2.2.1 hmK hSub (dmap i k false) hdmI.1 hdmI.2
        exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
          le_add_of_le d.2.2.2.2.2 (Nat.mul_le_mul_left _ (by rw [← hLk]; exact hLkSz))⟩
  -- Step 2: initEqMap + wireUnpeelMuxChain
  let eqInit := initEqMap mainRes.1.1 (plans k).mainEnv vs
  have hiMain1 : mainRes.1.2 < eqInit.1.1.steps.length := Nat.lt_of_lt_of_le mainRes.2.2.2.1 eqInit.2.1
  have hgMain1 : eqInit.1.1.lines.getD mainRes.1.2 pformLang.botForm = PForm.var (plans k).mainTree.root :=
    (eqInit.2.2.1 _ mainRes.2.2.2.1).trans mainRes.2.2.2.2.1
  let unp := wireUnpeelMuxChain steps (sfRun [] steps) vs plans k (hvsAll _ hLkMem)
    (plans k).mainEnv (plans k).mainTree hPlk.2.1 (plans k).chain (plans k).mainEnv hPlk.2.2.1
    eqInit.1.1 mainRes.1.2 hiMain1 hgMain1 eqInit.1.2 eqInit.2.2.2.1 dmap
  refine ⟨(unp.1.1, mainRes.1.2, unp.1.2),
    Nat.le_trans mainRes.2.1 (Nat.le_trans eqInit.2.1 unp.2.1),
    fun j hj => ?_, Nat.lt_of_lt_of_le hiMain1 unp.2.1,
    (unp.2.2.1 _ hiMain1).trans hgMain1, ?_, ?_⟩
  · have j1 := widx_mono_old mainRes hj
    have j2 : j < eqInit.1.1.steps.length := Nat.lt_of_lt_of_le j1.1 eqInit.2.1
    exact (unp.2.2.1 j j2).trans ((eqInit.2.2.1 j j1.1).trans j1.2)
  · intro k' hk' e he
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | rfl
    · have hne : k' ≠ k := by omega
      rw [unp.2.2.2.1 k' e.refStep e.slot hne]
      have h0 := hDMap k' hlt e he
      have j1 := widx_mono_old mainRes h0.1
      have j2 : dmap k' e.refStep e.slot < eqInit.1.1.steps.length := Nat.lt_of_lt_of_le j1.1 eqInit.2.1
      exact ⟨Nat.lt_of_lt_of_le j2 unp.2.1,
        (unp.2.2.1 _ j2).trans ((eqInit.2.2.1 _ j1.1).trans (j1.2.trans h0.2))⟩
    · exact unp.2.2.2.2.2.1 e he
  · have hChLen : (plans k).chain.length ≤ 2 * steps.length := hPlk.2.2.2.1
    have hmul : (plans k).chain.length *
        (wireNodeConst * (2 * vs.length + ((sfRun [] steps).getD k PForm.bot).formSize + 1)) ≤
        2 * steps.length * (wireNodeConst * (2 * vs.length + S + 1)) :=
      Nat.mul_le_mul hChLen (Nat.mul_le_mul_left wireNodeConst (by omega))
    exact le_add_chain3 mainRes.2.2.2.2.2 eqInit.2.2.2.2 unp.2.2.2.2.2.2 (by omega)

private def runForwardLoop {base : Nat} {defs : List PForm}
    (steps : List SFStep) (hval : sfStepsValid [] steps = true)
    (vs : List Nat) (hvsAll : ∀ φ ∈ sfRun [] steps, ∀ v, φ.occursIn v = true → v ∈ vs)
    (plans : Nat → LinePlan) (hPlans : AllPlansValid base defs steps (sfRun [] steps) vs plans 0) :
    (done : Nat) → (hdone : done ≤ steps.length) →
    let S := PForm.listFormSize (sfRun [] steps)
    { r : GFBuilder pformLang stdPFormRules (pefExtHyps base defs) × Nat × (Nat → Nat → Bool → Nat) //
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
  | k + 1, hk1 => by
      let prev := runForwardLoop steps hval vs hvsAll plans hPlans k (by omega)
      let st := runForwardStep steps hval vs hvsAll plans hPlans prev.1.1 prev.1.2.2 k
        (by omega) prev.2.1
      refine ⟨st.1, st.2.2.2.2.2.1, fun _ => ⟨st.2.2.2.1, st.2.2.2.2.1⟩, ?_⟩
      have h1 := prev.2.2.2
      have h2 := st.2.2.2.2.2.2
      exact Nat.le_trans h2 (by rw [Nat.succ_mul k]; exact Nat.add_le_add_right h1 _)

/-! ### Top-Level Dowd (1985) / Krajíček–Pudlák (1989) `SF ≤_p EF` Translation -/

/-- Explicit polynomial constant for the backwards-MUX `SF ≤_p EF` translation (`O(S^4)`). -/
def sfToEFConst : Nat :=
  20 * wireAxConst + 4000

private theorem gfBuilder_toDeriv_proofSize {hyps : List PForm} {goal : PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) (hne : b.steps ≠ [])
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
  have hS2 : S * S ≤ (S + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hS1 hS1
  have hS3 : S * S * S ≤ (S + 1) ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_two]; exact Nat.mul_le_mul (Nat.mul_le_mul hS1 hS1) hS1
  have hS4 : S * S * S * S ≤ (S + 1) ^ 4 := by rw [Nat.pow_succ]; exact Nat.mul_le_mul hS3 hS1
  have hPow1 : S ≤ (S + 1) ^ 4 := Nat.le_trans hS1 (Nat.le_trans (Nat.le_mul_of_pos_left (S + 1) (Nat.succ_pos S))
    (by rw [← Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)))
  have hPow2 : S * S ≤ (S + 1) ^ 4 := Nat.le_trans hS2 (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
  have hPow3 : S * S * S ≤ (S + 1) ^ 4 := Nat.le_trans hS3 (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
  have hSS : S ≤ S * S := Nat.le_mul_of_pos_left S h3
  have hSSS : S ≤ S * S * S := Nat.le_trans hSS (Nat.le_mul_of_pos_right _ h3)
  have hExt1 : vsLen * S + S + vsLen ≤ 3 * (S * S) := by have := Nat.mul_le_mul_right S h2; omega
  have hExt2 : 2 * s * (vsLen * S + S + vsLen) + S ≤ 7 * (S * S * S) := by
    have h2s := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) hExt1
    have h6 : 2 * S * (3 * (S * S)) = 6 * (S * S * S) := by
      rw [Nat.mul_assoc 2 S, Nat.mul_left_comm S 3, ← Nat.mul_assoc 2 3, Nat.mul_assoc S S S]
    omega
  have hExt3 : (s - 1) * (2 * s * (vsLen * S + S + vsLen) + S) ≤ 7 * (S * S * S * S) := by
    have hm := Nat.mul_le_mul (by omega : s - 1 ≤ S) hExt2
    have heq : S * (7 * (S * S * S)) = 7 * (S * S * S * S) := by
      rw [Nat.mul_left_comm, Nat.mul_comm S (S * S * S)]
    omega
  have hExtTot : 43 * (vsLen + S + (s - 1) * (2 * s * (vsLen * S + S + vsLen) + S)) ≤
      400 * (S + 1) ^ 4 := by
    have := Nat.mul_le_mul_left 43 (by omega :
      vsLen + S + (s - 1) * (2 * s * (vsLen * S + S + vsLen) + S) ≤ 9 * (S + 1) ^ 4)
    omega
  have hStep : wireAxConst * S + wireSchemaMaxSize * vsLen +
      2 * s * (wireNodeConst * (2 * vsLen + S + 1)) ≤ 10 * wireAxConst * (S * S) := by
    have h1a : wireAxConst * S ≤ wireAxConst * (S * S) := Nat.mul_le_mul_left _ hSS
    have h2a : wireSchemaMaxSize * vsLen ≤ wireAxConst * (S * S) :=
      Nat.le_trans (Nat.mul_le_mul (by dsimp only [wireAxConst, wireNodeConst]; omega) h2)
        (Nat.mul_le_mul_left _ hSS)
    have h3a : 2 * s * (wireNodeConst * (2 * vsLen + S + 1)) ≤ 8 * wireNodeConst * (S * S) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1)
        (Nat.mul_le_mul_left wireNodeConst (by omega : 2 * vsLen + S + 1 ≤ 4 * S))
      have heq : 2 * S * (wireNodeConst * (4 * S)) = 8 * wireNodeConst * (S * S) := by
        calc 2 * S * (wireNodeConst * (4 * S))
            = 2 * S * (4 * (wireNodeConst * S)) := by rw [Nat.mul_left_comm wireNodeConst 4 S]
          _ = (2 * S * 4) * (wireNodeConst * S) := by rw [← Nat.mul_assoc]
          _ = (2 * 4 * S) * (wireNodeConst * S) := by rw [Nat.mul_right_comm 2 S 4]
          _ = (8 * wireNodeConst) * (S * S) := by
                rw [Nat.mul_assoc 8 S, Nat.mul_left_comm S wireNodeConst S, ← Nat.mul_assoc]
      omega
    have h4a : 8 * wireNodeConst * (S * S) ≤ 8 * wireAxConst * (S * S) :=
      Nat.mul_le_mul_right _ (by dsimp only [wireAxConst]; omega)
    have h10 : wireAxConst * (S * S) + wireAxConst * (S * S) + 8 * wireAxConst * (S * S) =
        10 * wireAxConst * (S * S) := by rw [Nat.mul_assoc 8, Nat.mul_assoc 10]; omega
    omega
  have hLoop : s * (wireAxConst * S + wireSchemaMaxSize * vsLen +
      2 * s * (wireNodeConst * (2 * vsLen + S + 1))) ≤ 10 * wireAxConst * (S + 1) ^ 4 := by
    have heq : S * (10 * wireAxConst * (S * S)) = 10 * wireAxConst * (S * S * S) := by
      rw [Nat.mul_left_comm, Nat.mul_assoc S S S]
    exact Nat.le_trans (Nat.mul_le_mul h1 hStep) (by rw [heq]; exact Nat.mul_le_mul_left _ hPow3)
  have hUnr : wireNodeConst * S * S + (2 * wireSchemaMaxSize + 1) * S ≤
      2 * wireAxConst * (S + 1) ^ 4 := by
    have h1u : wireNodeConst * S * S ≤ wireAxConst * (S + 1) ^ 4 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul (by dsimp only [wireAxConst]; omega) hPow2
    have h2u : (2 * wireSchemaMaxSize + 1) * S ≤ wireAxConst * (S + 1) ^ 4 :=
      Nat.mul_le_mul (by dsimp only [wireAxConst, wireNodeConst]; omega) hPow1
    have h2e : wireAxConst * (S + 1) ^ 4 + wireAxConst * (S + 1) ^ 4 =
        2 * wireAxConst * (S + 1) ^ 4 := by rw [Nat.two_mul, Nat.add_mul]
    omega
  have hFin : 400 * (S + 1) ^ 4 + (10 * wireAxConst * (S + 1) ^ 4 + 2 * wireAxConst * (S + 1) ^ 4) ≤
      sfToEFConst * (S + 1) ^ 4 := by
    have := Nat.mul_le_mul_right ((S + 1) ^ 4) (by dsimp only [sfToEFConst]; omega :
      400 + 10 * wireAxConst + 2 * wireAxConst ≤ sfToEFConst)
    simp only [Nat.add_mul] at this; omega
  omega

private def sfToEFWithBound {goal : PForm} (π : SFDeriv goal) :
    { π' : PEFDeriv [] goal // π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4 } := by
  let lines := sfRun [] π.steps
  let S := PForm.listFormSize lines
  let base := maxVarOfLines lines
  have hbase : 1 ≤ base := maxVarOfLines_pos lines
  let vs := collectLinesVars lines
  have hlinesLen : lines.length = π.steps.length := by
    dsimp only [lines]; rw [sfRun_length, List.length_nil, Nat.zero_add]
  have hsPos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hLastLt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hsPos Nat.one_pos
  have hGoalMem : goal ∈ lines := by
    have hlt : π.steps.length - 1 < lines.length := hlinesLen ▸ hLastLt
    rw [← π.last_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hGoalLt : goal.maxVarSucc ≤ base := mem_maxVarOfLines hGoalMem
  have hvsLt : ∀ v ∈ vs, v < base := by
    intro v hv
    rcases List.mem_flatMap.mp hv with ⟨φ, hφ, hvp⟩
    have hocc : φ.occursIn v = true := by
      clear hφ hv
      induction φ with
      | var w =>
          have hw := List.mem_singleton.mp hvp; subst hw
          simp only [PForm.occursIn, decide_eq_true_eq]
      | bot => cases hvp
      | imp α β ih₁ ih₂ =>
          simp only [PForm.occursIn, Bool.or_eq_true]
          rcases List.mem_append.mp hvp with h1 | h2
          · exact Or.inl (ih₁ h1)
          · exact Or.inr (ih₂ h2)
    exact Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hocc) (mem_maxVarOfLines hφ)
  have hvsAll : ∀ φ ∈ lines, ∀ v, φ.occursIn v = true → v ∈ vs :=
    fun _ hφ _ hv => mem_collectLinesVars_of_mem hφ hv
  -- Phase 1A: base layer a^{(s-1)} and mainTree_{s-1}
  let ea0 : ExtAlloc base := ⟨[], trivial⟩
  let bEnvRes := allocBaseEnv hbase ea0 vs hvsLt
  let cwLast := compileWire bEnvRes.1.1 bEnvRes.1.2 bEnvRes.2.2.1 (lines.getD (π.steps.length - 1) PForm.bot)
  let planLast : LinePlan := ⟨bEnvRes.1.2, cwLast.1.2, []⟩
  let plans0 : Nat → LinePlan := fun i => if i = π.steps.length - 1 then planLast else defaultLinePlan
  have hbEnv1 : ∀ v, bEnvRes.1.2 v < cwLast.1.1.nextVar := fun v =>
    let ⟨_, hm, _, _⟩ := cwLast.2.1; nextVar_mono hm (bEnvRes.2.2.1 v)
  have hInv0 : AllPlansValid base cwLast.1.1.defs π.steps lines vs plans0 (π.steps.length - 1) := by
    intro k hk1 hk2
    have hkeq : k = π.steps.length - 1 := Nat.le_antisymm (Nat.le_pred_of_lt hk2) hk1
    subst hkeq; simp only [plans0, ↓reduceIte, planLast]
    refine ⟨hbEnv1, cwLast.2.2.2, trivial, Nat.zero_le _, ?_⟩
    intro p hp
    have hdrop : π.steps.drop (π.steps.length - 1 + 1) = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_eq (Nat.sub_add_cancel hsPos).symm)
    simp only [refsForLine, hdrop, refsAux] at hp; cases hp
  -- Phase 1B: backwards loop for k = s - 2 down to 0
  let pAll := buildAllPlansLoop hbase π.steps π.valid vs hvsAll bEnvRes.1.2
    (π.steps.length - 1) hLastLt cwLast.1.1 hbEnv1 plans0 hInv0
  let eaFinal := pAll.1.1
  let plans := pAll.1.2
  -- Phase 2: forward loop + goal unrolling
  let fwd := runForwardLoop π.steps π.valid vs hvsAll plans pAll.2.2.2 π.steps.length (Nat.le_refl _)
  have hLastPlan : plans (π.steps.length - 1) = planLast := by
    have h := pAll.2.2.1 (π.steps.length - 1) (Nat.le_refl _) hLastLt
    simp only [plans0, ↓reduceIte] at h; exact h
  have hLastMatch : (plans (π.steps.length - 1)).mainTree.Matches base eaFinal.defs
      (plans (π.steps.length - 1)).mainEnv goal :=
    Eq.mp (congrArg (fun φ => (plans (π.steps.length - 1)).mainTree.Matches base eaFinal.defs
      (plans (π.steps.length - 1)).mainEnv φ) π.last_eq)
      (pAll.2.2.2 (π.steps.length - 1) (Nat.zero_le _) hLastLt).2.1
  have hLastVars : ∀ v, goal.occursIn v = true →
      (PForm.var ((plans (π.steps.length - 1)).mainEnv v)).iff (PForm.var v) ∈
      pefExtHyps base eaFinal.defs := by
    intro v hv
    rw [hLastPlan]; dsimp only [planLast]
    rcases bEnvRes.2.2.2 v (hvsAll goal hGoalMem v hv) with ⟨j, hj, hw, hd⟩
    rcases cwLast.2.1 with ⟨m1, hm1, _, _⟩
    rcases pAll.2.1 with ⟨m2, hm2, _, _⟩
    have hj' : j < eaFinal.defs.length := by
      simp only [eaFinal, hm2, hm1, List.length_append]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    have hd' : eaFinal.defs[j]'hj' = PForm.var v := by
      simp only [eaFinal, hm2, hm1, List.append_assoc, List.getElem_append_left hj]; exact hd
    rw [hw, ← hd']; exact mem_pefExtHyps_getElem base eaFinal.defs j hj'
  let unr := unrollWireToFormula (plans (π.steps.length - 1)).mainEnv fwd.1.1 goal
    (plans (π.steps.length - 1)).mainTree hLastMatch hLastVars
  have hLastDerived := fwd.2.2.1 hsPos
  have mLast := widx_mono_old unr hLastDerived.1
  have hGoalPos : 1 ≤ goal.formSize := PForm.formSize_pos goal
  let fin := wireApplyIffMPRes unr.1.1 (PForm.var (plans (π.steps.length - 1)).mainTree.root) goal
    hGoalPos hGoalPos (Nat.le_refl _)
    unr.1.2 fwd.1.2.1 unr.2.2.2.1 mLast.1 unr.2.2.2.2.1 (mLast.2.trans hLastDerived.2)
  have hExtHypsEq : pefExtHyps base eaFinal.defs = pefExtHyps base eaFinal.defs ++ [] :=
    (List.append_nil _).symm
  have hFinNe : fin.1.steps ≠ [] := fun h => by
    have hlt := fin.2.1; rw [h] at hlt; exact Nat.not_lt_zero _ hlt
  let drv0 : GenFregeDeriv stdPFormRules (pefExtHyps base eaFinal.defs) goal :=
    fin.1.toDeriv hFinNe fin.2.2.2.1
  let drv : GenFregeDeriv stdPFormRules (pefExtHyps base eaFinal.defs ++ []) goal := hExtHypsEq ▸ drv0
  let π' : PEFDeriv [] goal :=
    ⟨base, eaFinal.defs, fun _ h => False.elim (by cases h), hGoalLt, eaFinal.extValid, drv⟩
  refine ⟨π', ?_⟩
  have hDefsB : eaFinal.defs.length ≤
      vs.length + S + (π.steps.length - 1) * (2 * π.steps.length * (vs.length * S + S + vs.length) + S) ∧
      ∀ d ∈ eaFinal.defs, d.formSize ≤ 17 := by
    rcases bEnvRes.2.1 with ⟨m0, hm0, hl0, hs0⟩
    rcases cwLast.2.1 with ⟨m1, hm1, hl1, hs1⟩
    rcases pAll.2.1 with ⟨m2, hm2, hl2, hs2⟩
    have hLastSz : (lines.getD (π.steps.length - 1) PForm.bot).formSize ≤ S :=
      formSize_getD_le_listFormSize lines (π.steps.length - 1) (hlinesLen ▸ hLastLt)
    have hDefEq : eaFinal.defs = m0 ++ m1 ++ m2 := by
      simp only [eaFinal, hm2, hm1, hm0, ea0, List.nil_append, List.append_assoc]
    refine ⟨by
      rw [hDefEq, List.length_append, List.length_append]
      exact Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq hl0) (Nat.le_trans hl1 hLastSz)) hl2, ?_⟩
    intro d hd; rw [hDefEq] at hd
    rcases List.mem_append.mp hd with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · exact Nat.le_trans (hs0 d h0) (by decide)
      · exact Nat.le_trans (hs1 d h1) (by decide)
    · exact hs2 d h2
  have hExtSz : PForm.listFormSize (pefExtHyps base eaFinal.defs) ≤
      43 * (vs.length + S + (π.steps.length - 1) *
        (2 * π.steps.length * (vs.length * S + S + vs.length) + S)) :=
    Nat.le_trans (pefExtHyps_listFormSize_le base eaFinal.defs 17 hDefsB.2)
      (Nat.mul_le_mul_left 43 hDefsB.1)
  have hGoalSz : goal.formSize ≤ S := by
    rw [← π.last_eq]; exact formSize_getD_le_listFormSize lines (π.steps.length - 1) (hlinesLen ▸ hLastLt)
  have hProofSz : drv.proofSize = fin.1.linesSize := by
    dsimp only [drv, drv0]; rw [eqRec_proofSize hExtHypsEq, gfBuilder_toDeriv_proofSize]
  have hBodySz : fin.1.linesSize ≤
      π.steps.length * (wireAxConst * S + wireSchemaMaxSize * vs.length +
        2 * π.steps.length * (wireNodeConst * (2 * vs.length + S + 1))) +
      wireNodeConst * S * S + (2 * wireSchemaMaxSize + 1) * S := by
    have h2 : unr.1.1.linesSize ≤ fwd.1.1.linesSize + wireNodeConst * S * S :=
      le_add_of_le unr.2.2.2.2.2 (Nat.mul_le_mul (Nat.mul_le_mul_left wireNodeConst hGoalSz) hGoalSz)
    have h3 : fin.1.linesSize ≤ unr.1.1.linesSize + (2 * wireSchemaMaxSize + 1) * S :=
      le_add_of_le fin.2.2.2.2 (Nat.mul_le_mul_left _ hGoalSz)
    exact Nat.le_trans h3 (Nat.add_le_add_right (Nat.le_trans h2 (Nat.add_le_add_right fwd.2.2.2 _)) _)
  have hArith := sfToEF_poly_arith π.steps.length vs.length S
    π.proofLines_le_proofSize (collectLinesVars_length_le lines) π.proofSize_pos
  dsimp only [PEFDeriv.proofSize, π']; rw [hProofSz]
  exact Nat.le_trans (Nat.add_le_add hExtSz hBodySz) hArith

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
