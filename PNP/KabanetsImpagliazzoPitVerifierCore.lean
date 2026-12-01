import PNP.KabanetsImpagliazzoPitUnSatCore

/-!
# PIT + Permanent-in-VP Verifier for `UNSAT`: `3-CNF`, Valiant Matrix, and Self-Reduction

This module builds the second half of the polynomial-time `BinaryMachine` witness verifier for
`unSatWord` assuming `circuitPITLang ∈ BM-P` and `Perm ∈ BitBoundedVP(ℤ)` (Kabanets–Impagliazzo
2004, Theorem 4.1 / Lemma 7.2):

1. **`FormulaTo3CNF`**: compiles `decodeFormula xs` into `formulaTo3CNF f` inside `ValPolyComp`
   (`valDecodeFormula`, `valCompileFormulaDAG` via two-pass RPN linearization + stack simulation,
   `valDagTo3CNF`).
2. **`PointwiseValiantMatrix`**: closed-form characterization `splicePrefix_entry_eq` of Valiant's
   `4 × 4` XOR-gadget splicing and `ValPolyComp` pointwise entry evaluator `valValiantVarMod`
   computing `intToModNat (2 ^ B) (flatMat (valiantMatrix Φ) idx)` without materializing an `N × N`
   matrix in `Val`.
3. **`ValPermDiffAndVerifier`**: `ValPolyComp` algebraic self-reduction residual builders
   (`valPermBaseDiff`, `valPermStepDiff`), `2 ^ B`-modular gate evaluator `valEvalCircuitModNat`,
   the combined verifier `valUnSatPitVerifier`, circuit sanitization for non-well-formed `InBitBoundedVP`
   witnesses, and full soundness/completeness proofs yielding `InBM_NP unSatWord`.
-/

namespace PNP.KabanetsImpagliazzoPitVerifierCore

open PNP
open PNP.SATCertificate
open PNP.BinaryMachine
open PNP.FiniteSearch
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.ValiantPermanentSelfReduce
open PNP.ValiantPermanentAssembly
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxCheck
open PNP.KabanetsImpagliazzoBmEvalCore
open PNP.KabanetsImpagliazzoPitUnSatCore

section FormulaTo3CNF

private theorem valFst_cons (x y : Val) : valFst (.cons x y) = x := rfl
private theorem valSnd_cons (x y : Val) : valSnd (.cons x y) = y := rfl

private theorem valNatMin_nat (a b : Nat) :
    (match valNatLt (.cons (natToVal a) (natToVal b)) with
     | .cons _ _ => natToVal a
     | .nil => natToVal b) = natToVal (min a b) := by
  rw [valNatLt_nat]
  by_cases h : a < b
  · simp [h, boolToVal, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, boolToVal, Nat.min_eq_right (Nat.le_of_not_lt h)]

/-- Decode `wordToVal xs` as `decodeFormula xs`, returning
`.cons .nil (.cons (natToVal n) (.cons (unaryVal n) (formulaToVal f)))` or `.nil`. -/
def valDecodeFormula (xs : Val) : Val :=
  match valParseUnary xs with
  | .nil => .nil
  | .cons _ p =>
      let nU := valFst p
      let body := valSnd p
      let nVal := valListLen nU
      match valDecodeBody nVal body with
      | .nil => .nil
      | .cons _ fVal => .cons .nil (.cons nVal (.cons nU fVal))

/-- `valDecodeFormula (wordToVal xs)` matches `SATCertificate.decodeFormula xs`. -/
theorem valDecodeFormula_word (xs : SATCertificate.Word) :
    valDecodeFormula (wordToVal xs) =
      optToVal (fun p : (n : Nat) × Formula n =>
        .cons (natToVal p.1) (.cons (unaryVal p.1) (formulaToVal p.2)))
        (decodeFormula xs) := by
  dsimp only [valDecodeFormula, decodeFormula]
  rw [valParseUnary_word]
  cases hpu : parseUnary xs with
  | none => simp [optToVal]
  | some p =>
      rcases p with ⟨n, tail⟩
      dsimp only [optToVal, valFst, valSnd, Bind.bind, Option.bind]
      rw [valListLen_eq, valSpineLen_unaryVal, valDecodeBody_word, rpnDecodeBody_eq_decodeBody]
      cases hdb : decodeBody n tail.length tail with
      | none => simp [optToVal]
      | some q =>
          rcases q with ⟨f, rest⟩
          cases rest with
          | nil => simp [optToVal]
          | cons _ _ => simp [optToVal]

/-- `valDecodeFormula` is `ValPolyComp`. -/
theorem vp_valDecodeFormula : ValPolyComp valDecodeFormula := by
  have hbody : ValPolyComp (fun a =>
      match valDecodeBody (valListLen (valFst (valFst a))) (valSnd (valFst a)) with
      | .nil => .nil
      | .cons _ fVal =>
          .cons .nil (.cons (valListLen (valFst (valFst a))) (.cons (valFst (valFst a)) fVal))) :=
    vp_opt_bind
      (vp_map2 vp_valDecodeBody (vp_comp vp_valListLen (vp_fstOf vp_fst)) (vp_sndOf vp_fst))
      (vp_pair (vp_const .nil)
        (vp_pair (vp_comp vp_valListLen (vp_fstOf vp_p2)) (vp_pair (vp_fstOf vp_p2) vp_fst)))
  exact (vp_opt_bind vp_valParseUnary hbody : ValPolyComp valDecodeFormula)

private def postOrderBranch (a : Val) : Val :=
  let tag := valFst a
  let resL := valFst (valSnd a)
  let resR := valFst (valSnd (valSnd a))
  match tag with
  | .nil => valAppend resR (.cons (.cons (.cons .nil .nil) .nil) .nil)
  | .cons _ _ =>
      valAppend resL (valAppend resR (.cons (.cons (.cons .nil (.cons .nil .nil)) .nil) .nil))

private theorem vp_postOrderBranch : ValPolyComp postOrderBranch := by
  let negTok : Val := .cons (.cons (.cons .nil .nil) .nil) .nil
  let andTok : Val := .cons (.cons (.cons .nil (.cons .nil .nil)) .nil) .nil
  have hneg : ValPolyComp (fun a => valAppend (valFst (valSnd (valSnd a))) negTok) :=
    vp_map2 vp_valAppend (vp_fstOf vp_t2) (vp_const negTok)
  have hand : ValPolyComp (fun a =>
      valAppend (valFst (valSnd a)) (valAppend (valFst (valSnd (valSnd a))) andTok)) :=
    vp_map2 vp_valAppend vp_p2 (vp_map2 vp_valAppend (vp_fstOf vp_t2) (vp_const andTok))
  exact (vp_ite vp_fst hand hneg : ValPolyComp postOrderBranch)

private theorem valTreeBound_mono {onNil onLeaf onBranch : Val → Val} {t ctx : Val} {M₁ M₂ : Nat}
    (hM : M₁ ≤ M₂) (hb : valTreeBound onNil onLeaf onBranch t ctx M₁) :
    valTreeBound onNil onLeaf onBranch t ctx M₂ := by
  match t with
  | .nil => exact le_trans hb hM
  | .cons .nil _ => exact le_trans hb hM
  | .cons (.cons _ _) _ =>
      exact ⟨le_trans hb.1 hM, valTreeBound_mono hM hb.2.1, valTreeBound_mono hM hb.2.2⟩

/-- Post-order linearization of `formulaToVal f` into RPN DAG-emitter tokens:
- `falsum`: `.nil`
- `var i`: `.cons .nil i`
- `neg`: `.cons (.cons .nil .nil) .nil`
- `and`: `.cons (.cons .nil (.cons .nil .nil)) .nil`. -/
def valFormulaPostOrder (fVal : Val) : Val :=
  valTreeRec
    (fun _ => .cons .nil .nil)
    (fun a => .cons (.cons .nil (valFst a)) .nil)
    postOrderBranch
    fVal .nil

private theorem valFormulaPostOrder_treeBound (t ctx : Val) :
    encSize (valTreeRec (fun _ => .cons .nil .nil) (fun a => .cons (.cons .nil (valFst a)) .nil)
      postOrderBranch t ctx) ≤ 14 * encSize t ∧
    valTreeBound (fun _ => .cons .nil .nil) (fun a => .cons (.cons .nil (valFst a)) .nil)
      postOrderBranch t ctx (14 * encSize t) := by
  match t with
  | .nil =>
      dsimp only [valTreeRec, valTreeBound, encSize]
      omega
  | .cons .nil p =>
      dsimp only [valTreeRec, valTreeBound, valFst, encSize]
      omega
  | .cons (.cons tag l) r =>
      have hl_lt : encSize l < encSize (.cons (.cons tag l) r) := by
        simp only [encSize]; have := encSize_pos tag; have := encSize_pos r; omega
      have hr_lt : encSize r < encSize (.cons (.cons tag l) r) := by
        simp only [encSize]; have := encSize_pos tag; have := encSize_pos l; omega
      obtain ⟨hszL, hbdL⟩ := valFormulaPostOrder_treeBound l ctx
      obtain ⟨hszR, hbdR⟩ := valFormulaPostOrder_treeBound r ctx
      have hnt : encSize (.cons (.cons (.cons .nil .nil) .nil) .nil) ≤ 11 := by decide
      have hat : encSize (.cons (.cons (.cons .nil (.cons .nil .nil)) .nil) .nil) ≤ 13 := by
        decide
      have hrec : valTreeRec (fun _ => .cons .nil .nil)
          (fun a => .cons (.cons .nil (valFst a)) .nil) postOrderBranch (.cons (.cons tag l) r) ctx =
          postOrderBranch (.cons tag
            (.cons (valTreeRec (fun _ => .cons .nil .nil) (fun a => .cons (.cons .nil (valFst a)) .nil)
                postOrderBranch l ctx)
              (.cons (valTreeRec (fun _ => .cons .nil .nil) (fun a => .cons (.cons .nil (valFst a)) .nil)
                  postOrderBranch r ctx) ctx))) := rfl
      have hsz : encSize (valTreeRec (fun _ => .cons .nil .nil)
          (fun a => .cons (.cons .nil (valFst a)) .nil) postOrderBranch (.cons (.cons tag l) r) ctx) ≤
          14 * encSize (.cons (.cons tag l) r) := by
        rw [hrec]
        dsimp only [postOrderBranch]
        simp only [valFst_cons, valSnd_cons]
        cases tag with
        | nil =>
            have ha := encSize_valAppend_le (valTreeRec (fun _ => .cons .nil .nil)
                (fun a => .cons (.cons .nil (valFst a)) .nil) postOrderBranch r ctx)
              (.cons (.cons (.cons .nil .nil) .nil) .nil)
            simp only [encSize] at hszL hszR hnt ha ⊢
            have := encSize_pos l
            omega
        | cons a b =>
            have ha1 := encSize_valAppend_le (valTreeRec (fun _ => .cons .nil .nil)
                (fun a => .cons (.cons .nil (valFst a)) .nil) postOrderBranch r ctx)
              (.cons (.cons (.cons .nil (.cons .nil .nil)) .nil) .nil)
            have ha2 := encSize_valAppend_le (valTreeRec (fun _ => .cons .nil .nil)
                (fun a => .cons (.cons .nil (valFst a)) .nil) postOrderBranch l ctx)
              (valAppend (valTreeRec (fun _ => .cons .nil .nil)
                  (fun a => .cons (.cons .nil (valFst a)) .nil) postOrderBranch r ctx)
                (.cons (.cons (.cons .nil (.cons .nil .nil)) .nil) .nil))
            simp only [encSize] at hszL hszR hat ha1 ha2 ⊢
            have := encSize_pos a; have := encSize_pos b
            omega
      have hleL : 14 * encSize l ≤ 14 * encSize (.cons (.cons tag l) r) := by omega
      have hleR : 14 * encSize r ≤ 14 * encSize (.cons (.cons tag l) r) := by omega
      exact ⟨hsz, ⟨hsz, valTreeBound_mono hleL hbdL, valTreeBound_mono hleR hbdR⟩⟩
termination_by encSize t

private theorem valFormulaPostOrder_size (fVal : Val) :
    encSize (valFormulaPostOrder fVal) ≤ 14 * encSize fVal :=
  (valFormulaPostOrder_treeBound fVal .nil).1

private theorem vp_valFormulaPostOrder : ValPolyComp valFormulaPostOrder := by
  have hL : ValPolyComp (fun a => .cons (.cons .nil (valFst a)) .nil) :=
    vp_pair (vp_pair (vp_const .nil) vp_fst) (vp_const .nil)
  refine vp_tree (vp_const (.cons .nil .nil)) hL vp_postOrderBranch
    ⟨14, 1, by decide, fun tv cv => ?_⟩ vp_id (vp_const .nil)
  exact valTreeBound_mono (by simp only [encSize, Nat.pow_one]; omega)
    (valFormulaPostOrder_treeBound tv cv).2

private def bGateToVal (g : BGate) : Val :=
  .cons (natToVal g.1) (.cons (natToVal g.2.1) (natToVal g.2.2))

private def dagStackStep (a : Val) : Val :=
  let tok := valFst a
  let st := valFst (valSnd a)
  let mVal := valSnd (valSnd a)
  let gs := valFst st
  let stk := valSnd st
  let wNext := valNatAdd (.cons mVal (valListLen gs))
  match tok with
  | .nil => .cons (.cons (.cons .nil (.cons .nil .nil)) gs) (.cons wNext stk)
  | .cons _ _ =>
      match valFst tok with
      | .nil => .cons gs (.cons (valSnd tok) stk)
      | .cons _ _ =>
          match valSnd (valFst tok) with
          | .nil =>
              let g := .cons (natToVal 2) (.cons (valFst stk) .nil)
              .cons (.cons g gs) (.cons wNext (valSnd stk))
          | .cons _ _ =>
              let g := .cons (natToVal 3) (.cons (valFst (valSnd stk)) (valFst stk))
              .cons (.cons g gs) (.cons wNext (valSnd (valSnd stk)))

private theorem vp_dagStackStep : ValPolyComp dagStackStep := by
  have hgs : ValPolyComp (fun a => valFst (valFst (valSnd a))) := vp_fstOf vp_p2
  have hstk : ValPolyComp (fun a => valSnd (valFst (valSnd a))) := vp_sndOf vp_p2
  have hw : ValPolyComp (fun a => valNatAdd (.cons (valSnd (valSnd a)) (valListLen (valFst (valFst (valSnd a)))))) :=
    vp_map2 vp_valNatAdd vp_t2 (vp_comp vp_valListLen hgs)
  have hFalse : ValPolyComp (fun a =>
      .cons (.cons (.cons .nil (.cons .nil .nil)) (valFst (valFst (valSnd a))))
        (.cons (valNatAdd (.cons (valSnd (valSnd a)) (valListLen (valFst (valFst (valSnd a))))))
          (valSnd (valFst (valSnd a))))) :=
    vp_pair (vp_pair (vp_const (.cons .nil (.cons .nil .nil))) hgs) (vp_pair hw hstk)
  have hVar : ValPolyComp (fun a =>
      .cons (valFst (valFst (valSnd a))) (.cons (valSnd (valFst a)) (valSnd (valFst (valSnd a))))) :=
    vp_pair hgs (vp_pair (vp_sndOf vp_fst) hstk)
  have hNeg : ValPolyComp (fun a =>
      .cons (.cons (.cons (natToVal 2) (.cons (valFst (valSnd (valFst (valSnd a)))) .nil))
          (valFst (valFst (valSnd a))))
        (.cons (valNatAdd (.cons (valSnd (valSnd a)) (valListLen (valFst (valFst (valSnd a))))))
          (valSnd (valSnd (valFst (valSnd a)))))) :=
    vp_pair (vp_pair (vp_pair (vp_const (natToVal 2)) (vp_pair (vp_fstOf hstk) (vp_const .nil))) hgs)
      (vp_pair hw (vp_sndOf hstk))
  have hAnd : ValPolyComp (fun a =>
      .cons (.cons (.cons (natToVal 3)
            (.cons (valFst (valSnd (valSnd (valFst (valSnd a))))) (valFst (valSnd (valFst (valSnd a))))))
          (valFst (valFst (valSnd a))))
        (.cons (valNatAdd (.cons (valSnd (valSnd a)) (valListLen (valFst (valFst (valSnd a))))))
          (valSnd (valSnd (valSnd (valFst (valSnd a))))))) :=
    vp_pair (vp_pair (vp_pair (vp_const (natToVal 3))
        (vp_pair (vp_fstOf (vp_sndOf hstk)) (vp_fstOf hstk))) hgs)
      (vp_pair hw (vp_sndOf (vp_sndOf hstk)))
  exact (vp_ite vp_fst
    (vp_ite (vp_fstOf vp_fst) (vp_ite (vp_sndOf (vp_fstOf vp_fst)) hAnd hNeg) hVar)
    hFalse : ValPolyComp dagStackStep)

/-- Compile `(mVal, fVal) = (natToVal m, formulaToVal f)` into
`.cons (listToVal bGateToVal dag.1) (natToVal dag.2)` matching `compileFormulaDAG [] f`. -/
def valCompileFormulaDAG (mVal fVal : Val) : Val :=
  let po := valFormulaPostOrder fVal
  let st := valFoldAux dagStackStep po .nil mVal
  .cons (valFst st) (valFst (valSnd st))

private theorem valRevAppend_revAppend (u v y : Val) :
    valRevAppend (valRevAppend u v) y = valRevAppend v (valRevAppend (valRev u) y) := by
  induction u generalizing v y with
  | nil => rfl
  | cons h t _ iht =>
      change valRevAppend (valRevAppend t (.cons h v)) y =
        valRevAppend v (valRevAppend (valRevAppend t (.cons h .nil)) y)
      rw [iht (.cons h v) y, iht (.cons h .nil) y]
      rfl

private theorem valAppend_nil_left (y : Val) : valAppend .nil y = y := rfl

private theorem valAppend_cons_left (h t y : Val) :
    valAppend (.cons h t) y = .cons h (valAppend t y) := by
  change valRevAppend (valRevAppend t (.cons h .nil)) y = .cons h (valRevAppend (valRev t) y)
  rw [valRevAppend_revAppend t (.cons h .nil) y]
  rfl

private theorem valAppend_assoc (a b c : Val) :
    valAppend (valAppend a b) c = valAppend a (valAppend b c) := by
  induction a with
  | nil => rfl
  | cons h t _ iht => rw [valAppend_cons_left, valAppend_cons_left, iht, valAppend_cons_left]

/-- `valCompileFormulaDAG (natToVal n) (formulaToVal f)` equals
`.cons (listToVal bGateToVal (compileFormulaDAG [] f).1) (natToVal (compileFormulaDAG [] f).2)`. -/
theorem valCompileFormulaDAG_eq {n : Nat} (f : Formula n) :
    valCompileFormulaDAG (natToVal n) (formulaToVal f) =
      .cons (listToVal bGateToVal (compileFormulaDAG [] f).1)
        (natToVal (compileFormulaDAG [] f).2) := by
  have hpo : ∀ (g : Formula n) (remToks : Val),
      ∀ (gs : List BGate) (stk : List Nat),
        valFoldAux dagStackStep
            (valAppend (valFormulaPostOrder (formulaToVal g)) remToks)
            (.cons (listToVal bGateToVal gs) (listToVal natToVal stk)) (natToVal n) =
          let r := compileFormulaDAG gs g
          valFoldAux dagStackStep remToks
            (.cons (listToVal bGateToVal r.1) (listToVal natToVal (r.2 :: stk))) (natToVal n) := by
    intro g; induction g with
    | falsum =>
        intro remToks gs stk
        change valFoldAux dagStackStep (valAppend (.cons .nil .nil) remToks)
            (.cons (listToVal bGateToVal gs) (listToVal natToVal stk)) (natToVal n) = _
        rw [valAppend_cons_left, valAppend_nil_left]
        dsimp only [valFoldAux, compileFormulaDAG]
        simp only [emitConst, emitGate, Bool.false_eq_true, ↓reduceIte]
        have hstep : dagStackStep (.cons .nil
            (.cons (.cons (listToVal bGateToVal gs) (listToVal natToVal stk)) (natToVal n))) =
            .cons (listToVal bGateToVal ((0, (0, 0)) :: gs))
              (listToVal natToVal ((n + gs.length) :: stk)) := by
          dsimp only [dagStackStep, valFst, valSnd]
          rw [valListLen_list, valNatAdd_nat]
          simp only [bGateToVal, listToVal, natToVal_zero]
        rw [hstep]
    | var i =>
        intro remToks gs stk
        change valFoldAux dagStackStep (valAppend (.cons (.cons .nil (natToVal i.val)) .nil) remToks)
            (.cons (listToVal bGateToVal gs) (listToVal natToVal stk)) (natToVal n) = _
        rw [valAppend_cons_left, valAppend_nil_left]
        dsimp only [valFoldAux, compileFormulaDAG]
        have hstep : dagStackStep (.cons (.cons .nil (natToVal i.val))
            (.cons (.cons (listToVal bGateToVal gs) (listToVal natToVal stk)) (natToVal n))) =
            .cons (listToVal bGateToVal gs) (listToVal natToVal (i.val :: stk)) := rfl
        rw [hstep]
    | neg g ih =>
        intro remToks gs stk
        have hpo_g : valFormulaPostOrder (formulaToVal (.neg g)) =
            valAppend (valFormulaPostOrder (formulaToVal g))
              (.cons (.cons (.cons .nil .nil) .nil) .nil) := rfl
        rw [hpo_g, valAppend_assoc, ih]
        rw [valAppend_cons_left, valAppend_nil_left]
        dsimp only [valFoldAux, compileFormulaDAG, emitNot, emitGate]
        have hstep : dagStackStep (.cons (.cons (.cons .nil .nil) .nil)
            (.cons (.cons (listToVal bGateToVal (compileFormulaDAG gs g).1)
              (listToVal natToVal ((compileFormulaDAG gs g).2 :: stk))) (natToVal n))) =
            .cons (listToVal bGateToVal ((2, ((compileFormulaDAG gs g).2, 0)) :: (compileFormulaDAG gs g).1))
              (listToVal natToVal ((n + (compileFormulaDAG gs g).1.length) :: stk)) := by
          dsimp only [dagStackStep, valFst, valSnd]
          rw [valListLen_list, valNatAdd_nat]
          simp only [bGateToVal, listToVal, natToVal_zero]
        rw [hstep]
    | conj g₁ g₂ ih₁ ih₂ =>
        intro remToks gs stk
        have hpo_g : valFormulaPostOrder (formulaToVal (.conj g₁ g₂)) =
            valAppend (valFormulaPostOrder (formulaToVal g₁))
              (valAppend (valFormulaPostOrder (formulaToVal g₂))
                (.cons (.cons (.cons .nil (.cons .nil .nil)) .nil) .nil)) := rfl
        rw [hpo_g, valAppend_assoc, ih₁, valAppend_assoc, ih₂]
        rw [valAppend_cons_left, valAppend_nil_left]
        dsimp only [valFoldAux, compileFormulaDAG, emitAnd, emitGate]
        have hstep : dagStackStep (.cons (.cons (.cons .nil (.cons .nil .nil)) .nil)
            (.cons (.cons (listToVal bGateToVal (compileFormulaDAG (compileFormulaDAG gs g₁).1 g₂).1)
              (listToVal natToVal ((compileFormulaDAG (compileFormulaDAG gs g₁).1 g₂).2 ::
                (compileFormulaDAG gs g₁).2 :: stk))) (natToVal n))) =
            .cons (listToVal bGateToVal ((3, ((compileFormulaDAG gs g₁).2,
                (compileFormulaDAG (compileFormulaDAG gs g₁).1 g₂).2)) ::
                (compileFormulaDAG (compileFormulaDAG gs g₁).1 g₂).1))
              (listToVal natToVal ((n + (compileFormulaDAG (compileFormulaDAG gs g₁).1 g₂).1.length) :: stk)) := by
          dsimp only [dagStackStep, valFst, valSnd]
          rw [valListLen_list, valNatAdd_nat]
          simp only [bGateToVal, listToVal]
        rw [hstep]
  have h0 := hpo f .nil [] []
  have happ_nil : ∀ v : Val, valAppend v .nil = v := by
    intro v; induction v with | nil => rfl | cons h t _ ih => rw [valAppend_cons_left, ih]
  rw [happ_nil] at h0
  have hpo_nonempty : ∀ (φ : Formula n), ∃ h t, valFormulaPostOrder (formulaToVal φ) = .cons h t := by
    intro φ; induction φ with
    | falsum => exact ⟨.nil, .nil, rfl⟩
    | var i => exact ⟨.cons .nil (natToVal i.val), .nil, rfl⟩
    | neg g ih =>
        rcases ih with ⟨h, t, hgt⟩
        have : valFormulaPostOrder (formulaToVal (.neg g)) =
            valAppend (valFormulaPostOrder (formulaToVal g))
              (.cons (.cons (.cons .nil .nil) .nil) .nil) := rfl
        rw [this, hgt, valAppend_cons_left]
        exact ⟨h, _, rfl⟩
    | conj g₁ g₂ ih₁ _ =>
        rcases ih₁ with ⟨h, t, hgt⟩
        have : valFormulaPostOrder (formulaToVal (.conj g₁ g₂)) =
            valAppend (valFormulaPostOrder (formulaToVal g₁))
              (valAppend (valFormulaPostOrder (formulaToVal g₂))
                (.cons (.cons (.cons .nil (.cons .nil .nil)) .nil) .nil)) := rfl
        rw [this, hgt, valAppend_cons_left]
        exact ⟨h, _, rfl⟩
  rcases hpo_nonempty f with ⟨htok, ttok, htok_eq⟩
  have hstart : valFoldAux dagStackStep (.cons htok ttok) .nil (natToVal n) =
      valFoldAux dagStackStep (.cons htok ttok) (.cons (listToVal bGateToVal []) (listToVal natToVal []))
        (natToVal n) := by
    dsimp only [valFoldAux]
    have hstep0 : dagStackStep (.cons htok (.cons .nil (natToVal n))) =
        dagStackStep (.cons htok (.cons (.cons .nil .nil) (natToVal n))) := by
      rcases htok with _ | ⟨_ | ⟨_, _ | ⟨_, _⟩⟩, _⟩ <;> rfl
    rw [hstep0]; rfl
  dsimp only [valCompileFormulaDAG]
  rw [htok_eq] at h0 ⊢
  rw [hstart, h0]
  rfl

private theorem valFoldBound_dagStack (mVal : Val) :
    ∀ (u st : Val) (B : Nat),
      valSpineLen (valFst st) + valSpineLen u ≤ B →
      ∀ (M : Nat),
        encSize st + (32 * (valSpineLen mVal + B) + 8 * encSize u + 40) * (valSpineLen u + 1) + 16 ≤ M →
        valFoldBound dagStackStep u st mVal M := by
  intro u; induction u with
  | nil =>
      intro st B _ M hM
      simp only [valFoldBound]
      omega
  | cons tok tl _ iht =>
      intro st B hinv M hM
      have hcur : encSize st ≤ M := by omega
      refine ⟨hcur, ?_⟩
      have hsp_st : encSize (valFst st) + encSize (valSnd st) ≤ encSize st + 1 := by
        cases st with | nil => simp [valFst, valSnd, encSize] | cons a b => simp [valFst, valSnd, encSize]; omega
      have hsp_stk1 : encSize (valFst (valSnd st)) + encSize (valSnd (valSnd st)) ≤ encSize (valSnd st) + 1 := by
        cases valSnd st with | nil => simp [valFst, valSnd, encSize] | cons a b => simp [valFst, valSnd, encSize]; omega
      have hsp_stk2 : encSize (valFst (valSnd (valSnd st))) + encSize (valSnd (valSnd (valSnd st))) ≤
          encSize (valSnd (valSnd st)) + 1 := by
        cases valSnd (valSnd st) with
        | nil => simp [valFst, valSnd, encSize]
        | cons a b => simp [valFst, valSnd, encSize]; omega
      have hw : valIsBits (valNatAdd (.cons mVal (valListLen (valFst st)))) ∧
          valSpineLen (valNatAdd (.cons mVal (valListLen (valFst st)))) ≤
            max (valSpineLen mVal) (valSpineLen (valListLen (valFst st))) + 1 :=
        valNatAdd_bits_and_len mVal (valListLen (valFst st))
      have hbl : valSpineLen (valListLen (valFst st)) ≤ valSpineLen (valFst st) := by
        rw [valListLen_eq, natToVal, valSpineLen_wordToVal]
        have hlen_le : ∀ k : Nat, SanthanamMA1LowerBound.bitLen k ≤ k := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ih =>
              cases k with
              | zero => simp [SanthanamMA1LowerBound.bitLen_zero]
              | succ m =>
                  have hk_eq : m.succ = m + 1 := rfl
                  rw [SanthanamMA1LowerBound.bitLen_div_two (Nat.succ_pos m), hk_eq]
                  have hdiv : (m + 1) / 2 ≤ m := by omega
                  have := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
                  omega
        rw [natBits_length]
        exact hlen_le _
      have hw_sz : encSize (valNatAdd (.cons mVal (valListLen (valFst st)))) ≤
          4 * (valSpineLen mVal + valSpineLen (valFst st) + 1) + 1 := by
        have h1 := encSize_of_valIsBits hw.1
        have h2 := hw.2
        have hmx : max (valSpineLen mVal) (valSpineLen (valListLen (valFst st))) ≤
            valSpineLen mVal + valSpineLen (valFst st) := Nat.max_le.mpr ⟨by omega, by omega⟩
        omega
      have htok_snd : encSize (valSnd tok) ≤ encSize tok := by
        cases tok with | nil => simp [valSnd, encSize] | cons a b => simp [valSnd, encSize]
      have htok_u : encSize tok ≤ encSize (Val.cons tok tl) := by simp only [encSize]; omega
      have htl_u : encSize tl ≤ encSize (Val.cons tok tl) := by simp only [encSize]; omega
      have h2_sz : encSize (natToVal 2) ≤ 9 := by
        rw [natToVal]; refine le_trans (encSize_wordToVal _) ?_
        rw [natBits_length, SanthanamMA1LowerBound.bitLen_div_two (by decide),
          SanthanamMA1LowerBound.bitLen_div_two (by decide)]
        simp [SanthanamMA1LowerBound.bitLen_zero]
      have h3_sz : encSize (natToVal 3) ≤ 9 := by
        rw [natToVal]; refine le_trans (encSize_wordToVal _) ?_
        rw [natBits_length, SanthanamMA1LowerBound.bitLen_div_two (by decide),
          SanthanamMA1LowerBound.bitLen_div_two (by decide)]
        simp [SanthanamMA1LowerBound.bitLen_zero]
      let st' := dagStackStep (.cons tok (.cons st mVal))
      have hsp_u : valSpineLen (Val.cons tok tl) = 1 + valSpineLen tl := rfl
      have hgs_B : valSpineLen (valFst st) ≤ B := by
        simp only [valSpineLen] at hinv; omega
      have hstep_inv : valSpineLen (valFst st') + valSpineLen tl ≤ B := by
        rw [hsp_u] at hinv
        rcases tok with _ | ⟨t1, t2⟩
        · have : st' = .cons (.cons (.cons .nil (.cons .nil .nil)) (valFst st))
              (.cons (valNatAdd (.cons mVal (valListLen (valFst st)))) (valSnd st)) := rfl
          rw [this, valFst_cons, valSpineLen]; omega
        · rcases t1 with _ | ⟨t1a, t1b⟩
          · have : st' = .cons (valFst st) (.cons t2 (valSnd st)) := rfl
            rw [this, valFst_cons]; omega
          · rcases t1b with _ | ⟨t1b1, t1b2⟩
            · have : st' = .cons (.cons (.cons (natToVal 2) (.cons (valFst (valSnd st)) .nil)) (valFst st))
                  (.cons (valNatAdd (.cons mVal (valListLen (valFst st)))) (valSnd (valSnd st))) := rfl
              rw [this, valFst_cons, valSpineLen]; omega
            · have : st' = .cons (.cons (.cons (natToVal 3)
                    (.cons (valFst (valSnd (valSnd st))) (valFst (valSnd st)))) (valFst st))
                  (.cons (valNatAdd (.cons mVal (valListLen (valFst st))))
                    (valSnd (valSnd (valSnd st)))) := rfl
              rw [this, valFst_cons, valSpineLen]; omega
      have hstep_sz : encSize st' ≤
          encSize st + 32 * (valSpineLen mVal + B) + 8 * encSize (Val.cons tok tl) + 40 := by
        rcases tok with _ | ⟨t1, t2⟩
        · have : st' = .cons (.cons (.cons .nil (.cons .nil .nil)) (valFst st))
              (.cons (valNatAdd (.cons mVal (valListLen (valFst st)))) (valSnd st)) := rfl
          rw [this]; simp only [encSize]; omega
        · rcases t1 with _ | ⟨t1a, t1b⟩
          · have : st' = .cons (valFst st) (.cons t2 (valSnd st)) := rfl
            rw [this]; simp only [encSize]
            have htok_t2 : encSize t2 ≤ encSize (Val.cons (.cons .nil t2) tl) := by
              simp only [encSize]; omega
            omega
          · rcases t1b with _ | ⟨t1b1, t1b2⟩
            · have : st' = .cons (.cons (.cons (natToVal 2) (.cons (valFst (valSnd st)) .nil)) (valFst st))
                  (.cons (valNatAdd (.cons mVal (valListLen (valFst st)))) (valSnd (valSnd st))) := rfl
              rw [this]; simp only [encSize]; omega
            · have : st' = .cons (.cons (.cons (natToVal 3)
                    (.cons (valFst (valSnd (valSnd st))) (valFst (valSnd st)))) (valFst st))
                  (.cons (valNatAdd (.cons mVal (valListLen (valFst st))))
                    (valSnd (valSnd (valSnd st)))) := rfl
              rw [this]; simp only [encSize]; omega
      apply iht st' B hstep_inv M
      have hmult : (32 * (valSpineLen mVal + B) + 8 * encSize tl + 40) * (valSpineLen tl + 1) ≤
          (32 * (valSpineLen mVal + B) + 8 * encSize (Val.cons tok tl) + 40) * (valSpineLen tl + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hsp_u] at hM
      have hring : (32 * (valSpineLen mVal + B) + 8 * encSize (Val.cons tok tl) + 40) * (1 + valSpineLen tl + 1) =
          (32 * (valSpineLen mVal + B) + 8 * encSize (Val.cons tok tl) + 40) * (valSpineLen tl + 1) +
          (32 * (valSpineLen mVal + B) + 8 * encSize (Val.cons tok tl) + 40) := by ring
      omega

/-- `valCompileFormulaDAG` is `ValPolyComp` on pairs `.cons mVal fVal`. -/
theorem vp_valCompileFormulaDAG :
    ValPolyComp (fun p => valCompileFormulaDAG (valFst p) (valSnd p)) := by
  have hfold : ValPolyComp (fun p =>
      valFoldAux dagStackStep (valFormulaPostOrder (valSnd p)) .nil (valFst p)) :=
    vp_fold vp_dagStackStep
      ⟨128, 2, by decide, fun x ac ct => by
        apply valFoldBound_dagStack ct x ac (valSpineLen (valFst ac) + valSpineLen x) le_rfl
        let N := encSize (Val.cons x (Val.cons ac ct))
        have h1 : encSize ac ≤ N := by dsimp only [N, encSize]; omega
        have h2 : encSize x ≤ N := by dsimp only [N, encSize]; omega
        have h3 : valSpineLen ct ≤ N := by have := valSpineLen_le_encSize ct; dsimp only [N, encSize]; omega
        have h4 : valSpineLen (valFst ac) + valSpineLen x ≤ N := by
          have ha : valSpineLen (valFst ac) ≤ encSize (valFst ac) := valSpineLen_le_encSize _
          have ha2 : encSize (valFst ac) ≤ encSize ac := by
            cases ac with | nil => simp [valFst, encSize] | cons a b => simp [valFst, encSize]; omega
          have hx : valSpineLen x ≤ encSize x := valSpineLen_le_encSize x
          dsimp only [N, encSize]; omega
        have h5 : valSpineLen x + 1 ≤ N := by
          have := valSpineLen_le_encSize x; dsimp only [N, encSize]; omega
        have hN5 : 5 ≤ N := by
          dsimp only [N, encSize]; have := encSize_pos x; have := encSize_pos ac; have := encSize_pos ct; omega
        change encSize ac +
            (32 * (valSpineLen ct + (valSpineLen (valFst ac) + valSpineLen x)) + 8 * encSize x + 40) *
              (valSpineLen x + 1) + 16 ≤ 128 * N ^ 2
        nlinarith⟩
      (vp_comp vp_valFormulaPostOrder vp_snd) (vp_const .nil) vp_fst
  unfold valCompileFormulaDAG
  exact vp_let hfold (vp_pair (vp_fstOf vp_fst) (vp_fstOf (vp_sndOf vp_fst)))

private def valWireFin (NVal uVal : Val) : Val :=
  match valNatLt (.cons uVal NVal) with
  | .cons _ _ => uVal
  | .nil => NVal

private theorem valWireFin_nat (N u : Nat) :
    valWireFin (natToVal N) (natToVal u) = natToVal (wireFin N u).val := by
  dsimp only [valWireFin, wireFin]
  rw [valNatMin_nat]

private theorem vp_valWireFin : ValPolyComp (fun p => valWireFin (valFst p) (valSnd p)) :=
  valPolyComp_congr (fun p => by
    dsimp only [valWireFin]
    cases valNatLt (.cons (valSnd p) (valFst p)) <;> rfl)
    (vp_ite (vp_map2 vp_valNatLt vp_snd vp_fst) vp_snd vp_fst)

private def valLit (vVal bVal : Val) : Val := .cons vVal bVal
private def valCl (l1 l2 l3 : Val) : Val := .cons l1 (.cons l2 l3)

private def valGateClauses3 (NVal idxVal g : Val) : Val :=
  let z := valWireFin NVal idxVal
  let op := valFst g
  let args := valSnd g
  let zF := valLit z .nil
  let zT := valLit z valTrue
  match op with
  | .nil => .cons (valCl zF zF zF) .nil
  | .cons _ _ =>
      match valNatEq (.cons op (natToVal 1)) with
      | .cons _ _ => .cons (valCl zT zT zT) .nil
      | .nil =>
          let u := valWireFin NVal (valFst args)
          match valNatEq (.cons op (natToVal 2)) with
          | .cons _ _ =>
              let uF := valLit u .nil
              let uT := valLit u valTrue
              .cons (valCl zF uF uF) (.cons (valCl zT uT uT) .nil)
          | .nil =>
              let v := valWireFin NVal (valSnd args)
              let uT := valLit u valTrue
              let vT := valLit v valTrue
              let uF := valLit u .nil
              let vF := valLit v .nil
              .cons (valCl zF uT uT) (.cons (valCl zF vT vT) (.cons (valCl zT uF vF) .nil))

private theorem vp_valGateClauses3 :
    ValPolyComp (fun a => valGateClauses3 (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hz : ValPolyComp (fun a => valWireFin (valFst a) (valFst (valSnd a))) :=
    vp_map2 vp_valWireFin vp_fst vp_p2
  have hu : ValPolyComp (fun a => valWireFin (valFst a) (valFst (valSnd (valSnd (valSnd a))))) :=
    vp_map2 vp_valWireFin vp_fst (vp_fstOf (vp_sndOf vp_t2))
  have hv : ValPolyComp (fun a => valWireFin (valFst a) (valSnd (valSnd (valSnd (valSnd a))))) :=
    vp_map2 vp_valWireFin vp_fst (vp_sndOf (vp_sndOf vp_t2))
  have hop := vp_fstOf vp_t2
  have hzF : ValPolyComp (fun a => valLit (valWireFin (valFst a) (valFst (valSnd a))) .nil) :=
    vp_pair hz (vp_const .nil)
  have hzT : ValPolyComp (fun a => valLit (valWireFin (valFst a) (valFst (valSnd a))) valTrue) :=
    vp_pair hz (vp_const valTrue)
  have hc0 := vp_pair (vp_pair hzF (vp_pair hzF hzF)) (vp_const .nil)
  have hc1 := vp_pair (vp_pair hzT (vp_pair hzT hzT)) (vp_const .nil)
  have huF := vp_pair hu (vp_const .nil)
  have huT := vp_pair hu (vp_const valTrue)
  have hvF := vp_pair hv (vp_const .nil)
  have hvT := vp_pair hv (vp_const valTrue)
  have hc2 := vp_pair (vp_pair hzF (vp_pair huF huF))
    (vp_pair (vp_pair hzT (vp_pair huT huT)) (vp_const .nil))
  have hc3 := vp_pair (vp_pair hzF (vp_pair huT huT))
    (vp_pair (vp_pair hzF (vp_pair hvT hvT))
      (vp_pair (vp_pair hzT (vp_pair huF hvF)) (vp_const .nil)))
  have h23 := vp_ite (vp_map2 vp_valNatEq hop (vp_const (natToVal 2))) hc2 hc3
  have h123 := vp_ite (vp_map2 vp_valNatEq hop (vp_const (natToVal 1))) hc1 h23
  refine valPolyComp_congr (fun a => ?_) (vp_ite hop h123 hc0)
  dsimp only [valGateClauses3, valLit, valCl, valTrue, boolToVal]
  cases valFst (valSnd (valSnd a)) with
  | nil => rfl
  | cons _ _ =>
      dsimp only
      cases valNatEq (.cons _ (natToVal 1)) with
      | cons _ _ => rfl
      | nil =>
          dsimp only
          cases valNatEq (.cons _ (natToVal 2)) <;> rfl

private def lit3ToVal {N : Nat} (l : Lit3 N) : Val :=
  .cons (natToVal l.1.val) (boolToVal l.2)

private def clause3ToVal {N : Nat} (c : Clause3 N) : Val :=
  .cons (lit3ToVal c.1) (.cons (lit3ToVal c.2.1) (lit3ToVal c.2.2))

private theorem valGateClauses3_eq (N idx : Nat) (g : BGate) :
    valGateClauses3 (natToVal N) (natToVal idx) (bGateToVal g) =
      listToVal clause3ToVal (gateClauses3 N idx g) := by
  dsimp only [valGateClauses3, bGateToVal, valFst, valSnd, gateClauses3]
  rw [valWireFin_nat]
  rcases g with ⟨op, ⟨u, v⟩⟩
  have hne_succ : ∀ k : Nat, natToVal (k + 1) ≠ .nil := fun k h => by
    have hb := natBits_pos (Nat.succ_pos k)
    simp [natToVal, hb, wordToVal] at h
  cases op with
  | zero =>
      simp only [natToVal_zero, valLit, valCl, lit3ToVal, clause3ToVal, listToVal, boolToVal]
  | succ op1 =>
      cases hval : natToVal (op1 + 1) with
      | nil => exact absurd hval (hne_succ op1)
      | cons _ _ =>
          dsimp only
          rw [← hval, valNatEq_nat]
          cases op1 with
          | zero => rfl
          | succ op2 =>
              simp only [boolToVal, valNatEq_nat, valWireFin_nat]
              cases op2 with
              | zero => rfl
              | succ _ =>
                  simp [boolToVal, lit3ToVal, clause3ToVal, listToVal, valLit, valCl, valTrue]

private def dagClausesStep (a : Val) : Val :=
  let g := valFst a
  let st := valFst (valSnd a)
  let NVal := valSnd (valSnd a)
  let idx := valFst st
  let acc := valSnd st
  .cons (valNatAdd (.cons idx (natToVal 1))) (valAppend acc (valGateClauses3 NVal idx g))

private theorem valGateClauses3_size (NVal idxVal g : Val) :
    encSize (valGateClauses3 NVal idxVal g) ≤ 12 * encSize NVal + 12 * encSize idxVal + 12 * encSize g + 48 := by
  have hwf : ∀ x y : Val, encSize (valWireFin x y) ≤ max (encSize x) (encSize y) := fun x y => by
    dsimp only [valWireFin]; cases valNatLt (.cons y x) <;> simp
  have h1 := hwf NVal idxVal
  have h2 := hwf NVal (valFst (valSnd g))
  have h3 := hwf NVal (valSnd (valSnd g))
  have hfp : encSize (valFst (valSnd g)) ≤ encSize g := by
    cases g with | nil => simp [valSnd, valFst, encSize] | cons a b =>
      cases b with | nil => simp [valSnd, valFst, encSize] | cons c d => simp [valSnd, valFst, encSize]; omega
  have hsp : encSize (valSnd (valSnd g)) ≤ encSize g := by
    cases g with | nil => simp [valSnd, encSize] | cons a b =>
      cases b with | nil => simp [valSnd, encSize] | cons c d => simp [valSnd, encSize]; omega
  have hl_f : ∀ x : Val, encSize (valLit x .nil) = encSize x + 2 := fun x => by
    simp [valLit, encSize]; omega
  have hl_t : ∀ x : Val, encSize (valLit x valTrue) = encSize x + 4 := fun x => by
    simp [valLit, valTrue, boolToVal, encSize]; omega
  have hcl : ∀ l1 l2 l3 : Val, encSize (valCl l1 l2 l3) = encSize l1 + encSize l2 + encSize l3 + 2 :=
    fun l1 l2 l3 => by simp [valCl, encSize]; omega
  dsimp only [valGateClauses3]
  cases valFst g with
  | nil =>
      rw [show encSize (.cons (valCl (valLit (valWireFin NVal idxVal) .nil)
          (valLit (valWireFin NVal idxVal) .nil) (valLit (valWireFin NVal idxVal) .nil)) .nil) =
          1 + encSize (valCl _ _ _) + 1 from rfl, hcl, hl_f]
      omega
  | cons _ _ =>
      dsimp only
      cases valNatEq (.cons _ (natToVal 1)) with
      | cons _ _ =>
          rw [show encSize (.cons (valCl (valLit (valWireFin NVal idxVal) valTrue)
              (valLit (valWireFin NVal idxVal) valTrue) (valLit (valWireFin NVal idxVal) valTrue)) .nil) =
              1 + encSize (valCl _ _ _) + 1 from rfl, hcl, hl_t]
          omega
      | nil =>
          dsimp only
          cases valNatEq (.cons _ (natToVal 2)) with
          | cons _ _ =>
              rw [show encSize (.cons (valCl (valLit (valWireFin NVal idxVal) .nil)
                    (valLit (valWireFin NVal (valFst (valSnd g))) .nil)
                    (valLit (valWireFin NVal (valFst (valSnd g))) .nil))
                  (.cons (valCl (valLit (valWireFin NVal idxVal) valTrue)
                    (valLit (valWireFin NVal (valFst (valSnd g))) valTrue)
                    (valLit (valWireFin NVal (valFst (valSnd g))) valTrue)) .nil)) =
                  1 + encSize (valCl _ _ _) + (1 + encSize (valCl _ _ _) + 1) from rfl,
                hcl, hcl, hl_f, hl_t, hl_f, hl_t]
              omega
          | nil =>
              rw [show encSize (.cons (valCl (valLit (valWireFin NVal idxVal) .nil)
                    (valLit (valWireFin NVal (valFst (valSnd g))) valTrue)
                    (valLit (valWireFin NVal (valFst (valSnd g))) valTrue))
                  (.cons (valCl (valLit (valWireFin NVal idxVal) .nil)
                    (valLit (valWireFin NVal (valSnd (valSnd g))) valTrue)
                    (valLit (valWireFin NVal (valSnd (valSnd g))) valTrue))
                  (.cons (valCl (valLit (valWireFin NVal idxVal) valTrue)
                    (valLit (valWireFin NVal (valFst (valSnd g))) .nil)
                    (valLit (valWireFin NVal (valSnd (valSnd g))) .nil)) .nil))) =
                  1 + encSize (valCl _ _ _) + (1 + encSize (valCl _ _ _) + (1 + encSize (valCl _ _ _) + 1))
                from rfl]
              simp only [hcl, hl_f, hl_t]
              omega

private theorem vp_dagClausesStep : ValPolyComp dagClausesStep :=
  vp_pair (vp_map2 vp_valNatAdd (vp_fstOf vp_p2) (vp_const (natToVal 1)))
    (vp_map2 vp_valAppend (vp_sndOf vp_p2)
      (vp_comp vp_valGateClauses3 (vp_pair vp_t2 (vp_pair (vp_fstOf vp_p2) vp_fst))))

/-- Compile `(mVal, gs, outVal) = (natToVal m, listToVal bGateToVal gs, natToVal out)` into
`listToVal clause3ToVal (dagTo3CNF m gs out)`. -/
def valDagTo3CNF (mVal gs outVal : Val) : Val :=
  let NVal := valNatAdd (.cons mVal (valListLen gs))
  let body := valSnd (valFoldAux dagClausesStep (valRev gs) (.cons mVal .nil) NVal)
  let top := valLit NVal valTrue
  let outL := valLit (valWireFin NVal outVal) valTrue
  valAppend body (.cons (valCl top top top) (.cons (valCl outL outL outL) .nil))

private theorem valFoldAux_append (step : Val → Val) (xs ys acc ctx : Val) :
    valFoldAux step (valAppend xs ys) acc ctx =
      valFoldAux step ys (valFoldAux step xs acc ctx) ctx := by
  induction xs generalizing acc with
  | nil => rfl
  | cons h t _ iht =>
      rw [valAppend_cons_left]
      exact iht (step (.cons h (.cons acc ctx)))

private theorem listToVal_append {α : Type} (enc : α → Val) (xs ys : List α) :
    listToVal enc (xs ++ ys) = valAppend (listToVal enc xs) (listToVal enc ys) :=
  (valAppend_list enc xs ys).symm

/-- `valDagTo3CNF` agrees exactly with `dagTo3CNF m gs out`. -/
theorem valDagTo3CNF_eq (m : Nat) (gs : List BGate) (out : Nat) :
    valDagTo3CNF (natToVal m) (listToVal bGateToVal gs) (natToVal out) =
      listToVal clause3ToVal (dagTo3CNF m gs out) := by
  have hfold : ∀ (xs : List BGate) (acc : ThreeCNF (m + gs.length + 1)),
      valFoldAux dagClausesStep (listToVal bGateToVal xs.reverse)
          (.cons (natToVal m) (listToVal clause3ToVal acc)) (natToVal (m + gs.length)) =
        .cons (natToVal (m + xs.length))
          (listToVal clause3ToVal (acc ++ dagGateClauses3 (m + gs.length) m xs)) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        simp only [List.reverse_nil, listToVal, valFoldAux, List.length_nil, Nat.add_zero,
          dagGateClauses3, List.append_nil]
    | cons g tl ih =>
        intro acc
        rw [List.reverse_cons, listToVal_append, valFoldAux_append, ih acc]
        dsimp only [listToVal, valFoldAux, dagClausesStep, valFst, valSnd]
        rw [valNatAdd_nat, valGateClauses3_eq, valAppend_list]
        simp only [List.length_cons, dagGateClauses3, List.append_assoc, Nat.add_assoc]
  dsimp only [valDagTo3CNF, dagTo3CNF]
  rw [valListLen_list, valNatAdd_nat, valRev_list]
  have h0 := hfold gs []
  dsimp only [listToVal] at h0
  rw [h0]
  dsimp only [valSnd, List.nil_append]
  have htop : valLit (natToVal (m + gs.length)) valTrue =
      lit3ToVal (wireFin (m + gs.length) (m + gs.length), true) := by
    have hw : (wireFin (m + gs.length) (m + gs.length)).val = m + gs.length := by
      simp [wireFin]
    simp [valLit, lit3ToVal, hw, valTrue]
  have hout : valLit (valWireFin (natToVal (m + gs.length)) (natToVal out)) valTrue =
      lit3ToVal (wireFin (m + gs.length) out, true) := by
    rw [valWireFin_nat]
    simp [valLit, lit3ToVal, valTrue]
  rw [htop, hout]
  rw [show (.cons (valCl (lit3ToVal (wireFin (m + gs.length) (m + gs.length), true))
        (lit3ToVal (wireFin (m + gs.length) (m + gs.length), true))
        (lit3ToVal (wireFin (m + gs.length) (m + gs.length), true)))
        (.cons (valCl (lit3ToVal (wireFin (m + gs.length) out, true))
          (lit3ToVal (wireFin (m + gs.length) out, true))
          (lit3ToVal (wireFin (m + gs.length) out, true))) .nil)) =
      listToVal clause3ToVal
        [((wireFin (m + gs.length) (m + gs.length), true),
          (wireFin (m + gs.length) (m + gs.length), true),
          (wireFin (m + gs.length) (m + gs.length), true)),
         ((wireFin (m + gs.length) out, true),
          (wireFin (m + gs.length) out, true),
          (wireFin (m + gs.length) out, true))] from rfl]
  exact valAppend_list _ _ _

private theorem valFoldBound_dagClauses (NVal : Val) (S : Nat) :
    ∀ (u st : Val) (M : Nat),
      encSize (valFst st) ≤ S →
      4 * (valSpineLen (valFst st) + 2 * valSpineLen u) + 9 ≤ S →
      encSize (valFst st) + encSize (valSnd st) +
        (16 * encSize NVal + 16 * S + 12 * encSize u + 64) * (valSpineLen u + 1) + 16 ≤ M →
      valFoldBound dagClausesStep u st NVal M := by
  intro u; induction u with
  | nil =>
      intro st M _ _ hM
      have hst : encSize st ≤ encSize (valFst st) + encSize (valSnd st) + 1 := by
        cases st with | nil => simp [valFst, valSnd, encSize] | cons a b => simp [valFst, valSnd, encSize]; omega
      simp only [valFoldBound]
      omega
  | cons g tl _ iht =>
      intro st M hS_st hS_sp hM
      have hst : encSize st ≤ encSize (valFst st) + encSize (valSnd st) + 1 := by
        cases st with | nil => simp [valFst, valSnd, encSize] | cons a b => simp [valFst, valSnd, encSize]; omega
      have hcur : encSize st ≤ M := by omega
      refine ⟨hcur, ?_⟩
      let idx := valFst st
      let acc := valSnd st
      have hadd := valNatAdd_bits_and_len idx (natToVal 1)
      have h1_len : valSpineLen (natToVal 1) = 1 := by
        have hb : natBits 1 = [true] := by rw [natBits_pos (by decide)]; simp [natBits_zero]
        simp [natToVal, hb, wordToVal, valSpineLen]
      rw [h1_len] at hadd
      have hmx : max (valSpineLen idx) 1 ≤ valSpineLen idx + 1 := Nat.max_le.mpr ⟨by omega, by omega⟩
      have hidx_len : valSpineLen (valNatAdd (.cons idx (natToVal 1))) ≤ valSpineLen idx + 2 := by omega
      have hidx_sz : encSize (valNatAdd (.cons idx (natToVal 1))) ≤ 4 * valSpineLen idx + 9 := by
        have := encSize_of_valIsBits hadd.1; omega
      have hg_sz : encSize g ≤ encSize (Val.cons g tl) := by simp only [encSize]; omega
      have htl_sz : encSize tl ≤ encSize (Val.cons g tl) := by simp only [encSize]; omega
      have hgc := valGateClauses3_size NVal idx g
      have happ := encSize_valAppend_le acc (valGateClauses3 NVal idx g)
      let st' := dagClausesStep (.cons g (.cons st NVal))
      have hst'_vals : valFst st' = valNatAdd (.cons idx (natToVal 1)) ∧
          valSnd st' = valAppend acc (valGateClauses3 NVal idx g) := ⟨rfl, rfl⟩
      have hsp_cons : valSpineLen (.cons g tl) = 1 + valSpineLen tl := rfl
      have hS_st' : encSize (valFst st') ≤ S := by
        rw [hst'_vals.1]
        dsimp only [idx] at hidx_sz ⊢
        simp only [valSpineLen] at hS_sp
        omega
      have hS_sp' : 4 * (valSpineLen (valFst st') + 2 * valSpineLen tl) + 9 ≤ S := by
        rw [hst'_vals.1]
        dsimp only [idx] at hidx_len ⊢
        rw [hsp_cons] at hS_sp
        omega
      apply iht st' M hS_st' hS_sp'
      rw [hst'_vals.2]
      have hidx_S : encSize idx ≤ S := hS_st
      have hpos_fst := encSize_pos (valFst st)
      have hacc_eq : encSize acc = encSize (valSnd st) := rfl
      have hmult : (16 * encSize NVal + 16 * S + 12 * encSize tl + 64) * (valSpineLen tl + 1) ≤
          (16 * encSize NVal + 16 * S + 12 * encSize (.cons g tl) + 64) * (valSpineLen tl + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hsp_cons] at hM
      have hring : (16 * encSize NVal + 16 * S + 12 * encSize (.cons g tl) + 64) * (1 + valSpineLen tl + 1) =
          (16 * encSize NVal + 16 * S + 12 * encSize (.cons g tl) + 64) * (valSpineLen tl + 1) +
          (16 * encSize NVal + 16 * S + 12 * encSize (.cons g tl) + 64) := by ring
      omega

/-- `valDagTo3CNF` is `ValPolyComp` on triples `.cons mVal (.cons gs outVal)`. -/
theorem vp_valDagTo3CNF :
    ValPolyComp (fun a => valDagTo3CNF (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hN : ValPolyComp (fun a => valNatAdd (.cons (valFst a) (valListLen (valFst (valSnd a))))) :=
    vp_map2 vp_valNatAdd vp_fst (vp_comp vp_valListLen (vp_fstOf vp_snd))
  have hfold : ValPolyComp (fun a =>
      valFoldAux dagClausesStep (valRev (valFst (valSnd a))) (.cons (valFst a) .nil)
        (valNatAdd (.cons (valFst a) (valListLen (valFst (valSnd a)))))) :=
    vp_fold vp_dagClausesStep
      ⟨512, 2, by decide, fun x ac ct => by
        let S := 5 * encSize (valFst ac) + 8 * encSize x + 9
        apply valFoldBound_dagClauses ct S x ac _
          (by have := valSpineLen_le_encSize (valFst ac); dsimp only [S]; omega)
          (by
            have h1 := valSpineLen_le_encSize (valFst ac)
            have h2 := valSpineLen_le_encSize x
            dsimp only [S]; omega)
        let N := encSize (Val.cons x (Val.cons ac ct))
        have hx : encSize x ≤ N := by dsimp only [N, encSize]; omega
        have ha : encSize ac ≤ N := by dsimp only [N, encSize]; omega
        have hc : encSize ct ≤ N := by dsimp only [N, encSize]; omega
        have hfa : encSize (valFst ac) ≤ N := by
          have : encSize (valFst ac) ≤ encSize ac := by
            cases ac with | nil => simp [valFst, encSize] | cons u v => simp [valFst, encSize]; omega
          omega
        have hsa : encSize (valSnd ac) ≤ N := by
          have : encSize (valSnd ac) ≤ encSize ac := by
            cases ac with | nil => simp [valSnd, encSize] | cons u v => simp [valSnd, encSize]
          omega
        have hN5 : 5 ≤ N := by
          dsimp only [N, encSize]; have := encSize_pos x; have := encSize_pos ac; have := encSize_pos ct; omega
        have hsp : valSpineLen x + 1 ≤ N := by
          have := valSpineLen_le_encSize x; dsimp only [N, encSize] at *; omega
        have hSN : S ≤ 15 * N := by dsimp only [S]; omega
        change encSize (valFst ac) + encSize (valSnd ac) +
            (16 * encSize ct + 16 * S + 12 * encSize x + 64) * (valSpineLen x + 1) + 16 ≤ 512 * N ^ 2
        nlinarith⟩
      (vp_comp vp_valRev (vp_fstOf vp_snd)) (vp_pair vp_fst (vp_const .nil)) hN
  dsimp only [valDagTo3CNF, valLit, valCl, valTrue]
  have hbody : ValPolyComp (fun a => valSnd (valFoldAux dagClausesStep (valRev (valFst (valSnd a)))
      (.cons (valFst a) .nil) (valNatAdd (.cons (valFst a) (valListLen (valFst (valSnd a))))))) :=
    vp_sndOf hfold
  have htop : ValPolyComp (fun a => .cons (valNatAdd (.cons (valFst a) (valListLen (valFst (valSnd a)))))
      (.cons .nil .nil)) :=
    vp_pair hN (vp_const (.cons .nil .nil))
  have houtL : ValPolyComp (fun a => .cons (valWireFin
      (valNatAdd (.cons (valFst a) (valListLen (valFst (valSnd a))))) (valSnd (valSnd a)))
      (.cons .nil .nil)) :=
    vp_pair (vp_map2 vp_valWireFin hN (vp_sndOf vp_snd)) (vp_const (.cons .nil .nil))
  exact vp_map2 vp_valAppend hbody
    (vp_pair (vp_pair htop (vp_pair htop htop))
      (vp_pair (vp_pair houtL (vp_pair houtL houtL)) (vp_const .nil)))

end FormulaTo3CNF

section PointwiseValiantMatrix

/-- Closed-form entry formula for Valiant's `r`-stage `4 × 4` XOR-gadget splicing
`splicePrefix B₀ A uFn cFn r i j`. -/
theorem splicePrefix_entry_eq (B₀ : Nat) (A : Fin B₀ → Fin B₀ → ℤ) (uFn cFn : Nat → Fin B₀) :
    ∀ (r : Nat) (i j : Fin (stageDim B₀ r)),
      splicePrefix B₀ A uFn cFn r i j =
        if hi : i.val < B₀ then
          if hj : j.val < B₀ then
            if (∃ k, k < r ∧ ((i.val = (uFn k).val ∧ j.val = (uFn k).val) ∨
                (i.val = (cFn k).val ∧ j.val = (cFn k).val))) then 0
            else A ⟨i.val, hi⟩ ⟨j.val, hj⟩
          else
            let d := j.val - B₀
            if (i.val = (uFn (d / 4)).val ∧ d % 4 = 3) ∨
               (i.val = (cFn (d / 4)).val ∧ d % 4 = 0) then 1 else 0
        else
          if _hj : j.val < B₀ then
            let d := i.val - B₀
            if (d % 4 = 0 ∧ j.val = (uFn (d / 4)).val) ∨
               (d % 4 = 3 ∧ j.val = (cFn (d / 4)).val) then 1 else 0
          else
            let dr := i.val - B₀
            let dc := j.val - B₀
            if dr / 4 = dc / 4 then
              xorP4 ⟨dr % 4, Nat.mod_lt _ (by decide)⟩ ⟨dc % 4, Nat.mod_lt _ (by decide)⟩
            else 0 := by
  have hfinSum_symm : ∀ (K : Nat) (x : Fin (K + 4)),
      finSumFinEquiv.symm x =
        if hx : x.val < K then .inl ⟨x.val, hx⟩ else .inr ⟨x.val - K, by omega⟩ := by
    intro K x
    by_cases hx : x.val < K
    · simp only [hx, ↓reduceDIte]
      exact (Equiv.symm_apply_eq finSumFinEquiv).mpr (by ext; simp [finSumFinEquiv_apply_left])
    · simp only [hx, ↓reduceDIte]
      exact (Equiv.symm_apply_eq finSumFinEquiv).mpr (by ext; simp [finSumFinEquiv_apply_right]; omega)
  intro r
  induction r with
  | zero =>
      intro i j
      have hi : i.val < B₀ := i.isLt
      have hj : j.val < B₀ := j.isLt
      simp only [splicePrefix, hi, hj, ↓reduceDIte, Nat.not_lt_zero, false_and, exists_false, ite_false]
      rfl
  | succ k ih =>
      intro i j
      rcases i with ⟨iv, hiv⟩
      rcases j with ⟨jv, hjv⟩
      have hK_fn : ∀ m, stageDim B₀ m = B₀ + 4 * m := by
        intro m; induction m with | zero => rfl | succ t ht => dsimp only [stageDim]; omega
      have hK := hK_fn k
      dsimp only [splicePrefix, spliceXorGadget]
      change spliceXorSum (splicePrefix B₀ A uFn cFn k) (embedBase k (uFn k)) (embedBase k (cFn k))
          (finSumFinEquiv.symm (⟨iv, hiv⟩ : Fin (stageDim B₀ k + 4)))
          (finSumFinEquiv.symm (⟨jv, hjv⟩ : Fin (stageDim B₀ k + 4))) = _
      rw [hfinSum_symm (stageDim B₀ k) ⟨iv, hiv⟩, hfinSum_symm (stageDim B₀ k) ⟨jv, hjv⟩]
      by_cases hiK : iv < stageDim B₀ k <;> by_cases hjK : jv < stageDim B₀ k
      · simp only [hiK, hjK, ↓reduceDIte, spliceXorSum]
        simp only [Fin.ext_iff, embedBase]
        rw [ih ⟨iv, hiK⟩ ⟨jv, hjK⟩]
        dsimp only
        by_cases hiB : iv < B₀ <;> by_cases hjB : jv < B₀
        · simp only [hiB, hjB, ↓reduceDIte]
          by_cases hk : (iv = (uFn k).val ∧ jv = (uFn k).val) ∨
              (iv = (cFn k).val ∧ jv = (cFn k).val)
          · have hex : ∃ m, m < k + 1 ∧ ((iv = (uFn m).val ∧ jv = (uFn m).val) ∨
                (iv = (cFn m).val ∧ jv = (cFn m).val)) := ⟨k, Nat.lt_succ_self k, hk⟩
            rw [ite_eq_left hk, ite_eq_left hex]
          · have hequiv : (∃ m, m < k + 1 ∧ ((iv = (uFn m).val ∧ jv = (uFn m).val) ∨
                  (iv = (cFn m).val ∧ jv = (cFn m).val))) ↔
                (∃ m, m < k ∧ ((iv = (uFn m).val ∧ jv = (uFn m).val) ∨
                  (iv = (cFn m).val ∧ jv = (cFn m).val))) := by
              constructor
              · rintro ⟨m, hm, hmc⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
                · exact ⟨m, hlt, hmc⟩
                · exact absurd hmc hk
              · rintro ⟨m, hm, hmc⟩; exact ⟨m, Nat.lt_succ_of_lt hm, hmc⟩
            simp only [hk, hequiv, ↓reduceIte]
        · simp only [hiB, hjB, ↓reduceDIte]
          have hne_u : ¬ (iv = (uFn k).val ∧ jv = (uFn k).val) := fun h =>
            hjB (h.2 ▸ (uFn k).isLt)
          have hne_c : ¬ (iv = (cFn k).val ∧ jv = (cFn k).val) := fun h =>
            hjB (h.2 ▸ (cFn k).isLt)
          simp [hne_u, hne_c]
        · simp only [hiB, hjB, ↓reduceDIte]
          have hne_u : ¬ (iv = (uFn k).val ∧ jv = (uFn k).val) := fun h =>
            hiB (h.1 ▸ (uFn k).isLt)
          have hne_c : ¬ (iv = (cFn k).val ∧ jv = (cFn k).val) := fun h =>
            hiB (h.1 ▸ (cFn k).isLt)
          simp [hne_u, hne_c]
        · simp only [hiB, hjB, ↓reduceDIte]
          have hne_u : ¬ (iv = (uFn k).val ∧ jv = (uFn k).val) := fun h =>
            hiB (h.1 ▸ (uFn k).isLt)
          have hne_c : ¬ (iv = (cFn k).val ∧ jv = (cFn k).val) := fun h =>
            hiB (h.1 ▸ (cFn k).isLt)
          simp [hne_u, hne_c]
      · simp only [hiK, hjK, ↓reduceDIte, spliceXorSum]
        have hjB : ¬ jv < B₀ := by omega
        have hjlt : jv < B₀ + 4 * k + 4 := by simpa [stageDim, hK] using hjv
        have hd_div : (jv - B₀) / 4 = k := by omega
        have hd_mod : (jv - B₀) % 4 = jv - stageDim B₀ k := by omega
        by_cases hiB : iv < B₀
        · simp only [hiB, hjB, ↓reduceDIte, Fin.ext_iff, embedBase, hd_div, hd_mod]
          rfl
        · simp only [hiB, hjB, ↓reduceDIte]
          have hne_u : (⟨iv, hiK⟩ : Fin (stageDim B₀ k)) ≠ embedBase k (uFn k) := fun h => by
            have hv := congrArg Fin.val h; change iv = (uFn k).val at hv
            exact hiB (hv ▸ (uFn k).isLt)
          have hne_c : (⟨iv, hiK⟩ : Fin (stageDim B₀ k)) ≠ embedBase k (cFn k) := fun h => by
            have hv := congrArg Fin.val h; change iv = (cFn k).val at hv
            exact hiB (hv ▸ (cFn k).isLt)
          have hdiv_ne : (iv - B₀) / 4 ≠ (jv - B₀) / 4 := by omega
          simp [hne_u, hne_c, hdiv_ne]
      · simp only [hiK, hjK, ↓reduceDIte, spliceXorSum]
        have hiB : ¬ iv < B₀ := by omega
        have hilt : iv < B₀ + 4 * k + 4 := by simpa [stageDim, hK] using hiv
        have hd_div : (iv - B₀) / 4 = k := by omega
        have hd_mod : (iv - B₀) % 4 = iv - stageDim B₀ k := by omega
        by_cases hjB : jv < B₀
        · simp only [hiB, hjB, ↓reduceDIte, Fin.ext_iff, embedBase, hd_div, hd_mod]
          rfl
        · simp only [hiB, hjB, ↓reduceDIte]
          have hne_u : (⟨jv, hjK⟩ : Fin (stageDim B₀ k)) ≠ embedBase k (uFn k) := fun h => by
            have hv := congrArg Fin.val h; change jv = (uFn k).val at hv
            exact hjB (hv ▸ (uFn k).isLt)
          have hne_c : (⟨jv, hjK⟩ : Fin (stageDim B₀ k)) ≠ embedBase k (cFn k) := fun h => by
            have hv := congrArg Fin.val h; change jv = (cFn k).val at hv
            exact hjB (hv ▸ (cFn k).isLt)
          have hdiv_ne : (iv - B₀) / 4 ≠ (jv - B₀) / 4 := by omega
          simp [hne_u, hne_c, hdiv_ne]
      · simp only [hiK, hjK, ↓reduceDIte, spliceXorSum]
        have hiB : ¬ iv < B₀ := by omega
        have hjB : ¬ jv < B₀ := by omega
        have hilt : iv < B₀ + 4 * k + 4 := by simpa [stageDim, hK] using hiv
        have hjlt : jv < B₀ + 4 * k + 4 := by simpa [stageDim, hK] using hjv
        have hd_div1 : (iv - B₀) / 4 = k := by omega
        have hd_div2 : (jv - B₀) / 4 = k := by omega
        have hm1 : (iv - B₀) % 4 = iv - stageDim B₀ k := by omega
        have hm2 : (jv - B₀) % 4 = jv - stageDim B₀ k := by omega
        simp only [hiB, hjB, ↓reduceDIte, hd_div1, hd_div2, ↓reduceIte]
        congr 1 <;> ext <;> simp [hm1, hm2]

private theorem valAndB_vp {p q : Val → Val} (hp : ValPolyComp p) (hq : ValPolyComp q) :
    ValPolyComp (fun a => valAnd (.cons (p a) (q a))) :=
  vp_map2 vp_valAnd hp hq

private theorem valOrB_vp {p q : Val → Val} (hp : ValPolyComp p) (hq : ValPolyComp q) :
    ValPolyComp (fun a => valOr (.cons (p a) (q a))) :=
  vp_map2 vp_valOr hp hq

private def valLitAt (phiVal kVal : Val) : Val :=
  let dm := valNatDivMod kVal (natToVal 3)
  let cIdx := valFst dm
  let rem := valSnd dm
  let dLit : Val := .cons .nil .nil
  let dCl : Val := .cons dLit (.cons dLit dLit)
  let cl := valListGetDN phiVal cIdx dCl
  match rem with
  | .nil => valFst cl
  | .cons _ _ =>
      match valNatEq (.cons rem (natToVal 1)) with
      | .cons _ _ => valFst (valSnd cl)
      | .nil => valSnd (valSnd cl)

private theorem valLitAt_eq {n : Nat} (hn : 0 < n) (Φ : ThreeCNF n) (k : Nat) (hk : k < 3 * Φ.length) :
    valLitAt (listToVal clause3ToVal Φ) (natToVal k) = lit3ToVal (litAt Φ ⟨k, hk⟩) := by
  let dLit : Lit3 n := (⟨0, hn⟩, false)
  let dCl : Clause3 n := (dLit, dLit, dLit)
  have hd_val : clause3ToVal dCl =
      .cons (.cons .nil .nil) (.cons (.cons .nil .nil) (.cons .nil .nil)) := by
    simp [dCl, dLit, clause3ToVal, lit3ToVal, natToVal_zero, boolToVal]
  have hdiv_lt : k / 3 < Φ.length := by omega
  have hget : Φ.getD (k / 3) dCl = Φ.get ⟨k / 3, hdiv_lt⟩ := by
    simp [List.getD_eq_getElem?_getD, hdiv_lt]
  dsimp only [valLitAt]
  rw [valNatDivMod_nat k (by decide : 0 < 3), valFst_cons, valSnd_cons, ← hd_val,
    valListGetDN_list clause3ToVal Φ (k / 3) dCl, hget]
  dsimp only [litAt]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · simp only [h0, natToVal_zero, clause3ToVal, valFst_cons]
  · have h1_ne : natToVal 1 ≠ .nil := by
      have hb := natBits_pos (by decide : 0 < 1)
      simp [natToVal, hb, wordToVal]
    have h1_c : ∃ x y, natToVal 1 = .cons x y := by
      cases hv : natToVal 1 with
      | nil => exact absurd hv h1_ne
      | cons x y => exact ⟨x, y, rfl⟩
    rcases h1_c with ⟨x, y, h1_eq⟩
    rw [h1]
    have hm1 : (match natToVal 1 with
        | .nil => valFst (clause3ToVal (Φ.get ⟨k / 3, hdiv_lt⟩))
        | .cons _ _ =>
            match valNatEq (.cons (natToVal 1) (natToVal 1)) with
            | .cons _ _ => valFst (valSnd (clause3ToVal (Φ.get ⟨k / 3, hdiv_lt⟩)))
            | .nil => valSnd (valSnd (clause3ToVal (Φ.get ⟨k / 3, hdiv_lt⟩)))) =
        valFst (valSnd (clause3ToVal (Φ.get ⟨k / 3, hdiv_lt⟩))) := by
      conv_lhs => rw [h1_eq]; dsimp only
      rw [← h1_eq, valNatEq_nat]
      simp [boolToVal]
    rw [hm1]
    simp [clause3ToVal, valFst_cons, valSnd_cons]
  · have h2_ne : natToVal 2 ≠ .nil := by
      have hb := natBits_pos (by decide : 0 < 2)
      simp [natToVal, hb, wordToVal]
    have h2_c : ∃ x y, natToVal 2 = .cons x y := by
      cases hv : natToVal 2 with
      | nil => exact absurd hv h2_ne
      | cons x y => exact ⟨x, y, rfl⟩
    rcases h2_c with ⟨x, y, h2_eq⟩
    rw [h2]
    have hm2 : (match natToVal 2 with
        | .nil => valFst (clause3ToVal (Φ.get ⟨k / 3, hdiv_lt⟩))
        | .cons _ _ =>
            match valNatEq (.cons (natToVal 2) (natToVal 1)) with
            | .cons _ _ => valFst (valSnd (clause3ToVal (Φ.get ⟨k / 3, hdiv_lt⟩)))
            | .nil => valSnd (valSnd (clause3ToVal (Φ.get ⟨k / 3, hdiv_lt⟩)))) =
        valSnd (valSnd (clause3ToVal (Φ.get ⟨k / 3, hdiv_lt⟩))) := by
      conv_lhs => rw [h2_eq]; dsimp only
      rw [← h2_eq, valNatEq_nat]
      simp [boolToVal]
    rw [hm2]
    simp [clause3ToVal, valSnd_cons]

private theorem vp_valLitAt : ValPolyComp (fun p => valLitAt (valFst p) (valSnd p)) := by
  have hdm : ValPolyComp (fun p => valNatDivMod (valSnd p) (natToVal 3)) :=
    vp_map2 vp_valNatDivMod vp_snd (vp_const (natToVal 3))
  let dLit : Val := .cons .nil .nil
  let dCl : Val := .cons dLit (.cons dLit dLit)
  have hcl : ValPolyComp (fun c => valListGetDN (valFst (valSnd c)) (valFst (valFst c)) dCl) :=
    vp_map3 vp_valListGetDN (vp_fstOf vp_snd) (vp_fstOf vp_fst) (vp_const dCl)
  have hb01 : ValPolyComp (fun c =>
      match valNatEq (.cons (valSnd (valFst c)) (natToVal 1)) with
      | .nil => valSnd (valSnd (valListGetDN (valFst (valSnd c)) (valFst (valFst c)) dCl))
      | .cons _ _ => valFst (valSnd (valListGetDN (valFst (valSnd c)) (valFst (valFst c)) dCl))) :=
    vp_ite (vp_map2 vp_valNatEq (vp_sndOf vp_fst) (vp_const (natToVal 1)))
      (vp_fstOf (vp_sndOf hcl)) (vp_sndOf (vp_sndOf hcl))
  have hbAll := vp_let hdm (vp_ite (vp_sndOf vp_fst) hb01 (vp_fstOf hcl))
  refine valPolyComp_congr (fun p => ?_) hbAll
  dsimp only [valLitAt]
  simp only [valFst_cons, valSnd_cons]
  cases valSnd (valNatDivMod (valSnd p) (natToVal 3)) with
  | nil => rfl
  | cons _ _ =>
      dsimp only
      cases valNatEq (.cons _ (natToVal 1)) <;> rfl

private def valXorP4 (r c : Val) : Val :=
  let cM1 := intToVal (-1)
  let c0 := intToVal 0
  let c1 := intToVal 1
  let c2 := intToVal 2
  let c3 := intToVal 3
  match valNatEq (.cons r (natToVal 0)) with
  | .cons _ _ =>
      match valNatEq (.cons c (natToVal 1)) with
      | .cons _ _ => c1
      | .nil =>
          match valOr (.cons (valNatEq (.cons c (natToVal 2))) (valNatEq (.cons c (natToVal 3)))) with
          | .cons _ _ => cM1
          | .nil => c0
  | .nil =>
      match valNatEq (.cons r (natToVal 1)) with
      | .cons _ _ =>
          match valNatEq (.cons c (natToVal 1)) with
          | .cons _ _ => cM1
          | .nil =>
              match valNatLt (.cons c (natToVal 4)) with
              | .cons _ _ => c1
              | .nil => c0
      | .nil =>
          match valNatEq (.cons r (natToVal 2)) with
          | .cons _ _ =>
              match valOr (.cons (valNatEq (.cons c (natToVal 1))) (valNatEq (.cons c (natToVal 2)))) with
              | .cons _ _ => c1
              | .nil =>
                  match valNatEq (.cons c (natToVal 3)) with
                  | .cons _ _ => c2
                  | .nil => c0
          | .nil =>
              match valNatEq (.cons c (natToVal 1)) with
              | .cons _ _ => c1
              | .nil =>
                  match valNatEq (.cons c (natToVal 2)) with
                  | .cons _ _ => c3
                  | .nil => c0

private theorem valXorP4_eq (r c : Fin 4) :
    valXorP4 (natToVal r.val) (natToVal c.val) = intToVal (xorP4 r c) := by
  dsimp only [valXorP4]
  fin_cases r <;> fin_cases c <;> (
    dsimp only
    simp only [valNatEq_nat, valNatLt_nat]
    simp only [valOr_bool]
    simp [boolToVal, xorP4])

private theorem vp_valXorP4 : ValPolyComp (fun p => valXorP4 (valFst p) (valSnd p)) := by
  let cM1 := intToVal (-1)
  let c0 := intToVal 0
  let c1 := intToVal 1
  let c2 := intToVal 2
  let c3 := intToVal 3
  let eqR : Nat → Val → Val := fun k p => valNatEq (.cons (valFst p) (natToVal k))
  let eqC : Nat → Val → Val := fun k p => valNatEq (.cons (valSnd p) (natToVal k))
  have hEqR : ∀ k, ValPolyComp (eqR k) := fun k => vp_map2 vp_valNatEq vp_fst (vp_const (natToVal k))
  have hEqC : ∀ k, ValPolyComp (eqC k) := fun k => vp_map2 vp_valNatEq vp_snd (vp_const (natToVal k))
  have b0 : ValPolyComp (fun p =>
      match eqC 1 p with
      | .nil => match valOr (.cons (eqC 2 p) (eqC 3 p)) with | .nil => c0 | .cons _ _ => cM1
      | .cons _ _ => c1) :=
    vp_ite (hEqC 1) (vp_const c1)
      (vp_ite (valOrB_vp (hEqC 2) (hEqC 3)) (vp_const cM1) (vp_const c0))
  have b1 : ValPolyComp (fun p =>
      match eqC 1 p with
      | .nil => match valNatLt (.cons (valSnd p) (natToVal 4)) with | .nil => c0 | .cons _ _ => c1
      | .cons _ _ => cM1) :=
    vp_ite (hEqC 1) (vp_const cM1)
      (vp_ite (vp_map2 vp_valNatLt vp_snd (vp_const (natToVal 4))) (vp_const c1) (vp_const c0))
  have b2 : ValPolyComp (fun p =>
      match valOr (.cons (eqC 1 p) (eqC 2 p)) with
      | .nil => match eqC 3 p with | .nil => c0 | .cons _ _ => c2
      | .cons _ _ => c1) :=
    vp_ite (valOrB_vp (hEqC 1) (hEqC 2)) (vp_const c1)
      (vp_ite (hEqC 3) (vp_const c2) (vp_const c0))
  have b3 : ValPolyComp (fun p =>
      match eqC 1 p with
      | .nil => match eqC 2 p with | .nil => c0 | .cons _ _ => c3
      | .cons _ _ => c1) :=
    vp_ite (hEqC 1) (vp_const c1) (vp_ite (hEqC 2) (vp_const c3) (vp_const c0))
  have ball := vp_ite (hEqR 0) b0 (vp_ite (hEqR 1) b1 (vp_ite (hEqR 2) b2 b3))
  refine valPolyComp_congr (fun p => ?_) ball
  dsimp only [valXorP4, eqR, eqC]
  cases valNatEq (.cons (valFst p) (natToVal 0)) with
  | cons _ _ =>
      dsimp only
      cases valNatEq (.cons (valSnd p) (natToVal 1)) with
      | cons _ _ => rfl
      | nil => dsimp only; cases valOr _ <;> rfl
  | nil =>
      dsimp only
      cases valNatEq (.cons (valFst p) (natToVal 1)) with
      | cons _ _ =>
          dsimp only
          cases valNatEq (.cons (valSnd p) (natToVal 1)) with
          | cons _ _ => rfl
          | nil => dsimp only; cases valNatLt _ <;> rfl
      | nil =>
          dsimp only
          cases valNatEq (.cons (valFst p) (natToVal 2)) with
          | cons _ _ =>
              dsimp only
              cases valOr _ with
              | cons _ _ => rfl
              | nil => dsimp only; cases valNatEq _ <;> rfl
          | nil =>
              dsimp only
              cases valNatEq (.cons (valSnd p) (natToVal 1)) with
              | cons _ _ => rfl
              | nil => dsimp only; cases valNatEq _ <;> rfl

private def valClauseMat4 (r c : Val) : Val :=
  let c0 := intToVal 0
  let c1 := intToVal 1
  match valNatEq (.cons r (natToVal 0)) with
  | .cons _ _ =>
      match valNatEq (.cons c (natToVal 3)) with | .cons _ _ => c1 | .nil => c0
  | .nil =>
      match valNatEq (.cons r (natToVal 1)) with
      | .cons _ _ =>
          match valOr (.cons (valNatEq (.cons c (natToVal 0))) (valNatEq (.cons c (natToVal 3)))) with
          | .cons _ _ => c1 | .nil => c0
      | .nil =>
          match valNatEq (.cons r (natToVal 2)) with
          | .cons _ _ =>
              match valOr (.cons (valNatEq (.cons c (natToVal 0)))
                  (valOr (.cons (valNatEq (.cons c (natToVal 1))) (valNatEq (.cons c (natToVal 3)))))) with
              | .cons _ _ => c1 | .nil => c0
          | .nil =>
              match valNatLt (.cons c (natToVal 3)) with | .cons _ _ => c1 | .nil => c0

private theorem valClauseMat4_eq (r c : Fin 4) :
    valClauseMat4 (natToVal r.val) (natToVal c.val) = intToVal (clauseMat4 r c) := by
  dsimp only [valClauseMat4]
  fin_cases r <;> fin_cases c <;> (
    dsimp only
    simp only [valNatEq_nat, valNatLt_nat]
    simp only [valOr_bool]
    simp [boolToVal, clauseMat4])

private theorem vp_valClauseMat4 : ValPolyComp (fun p => valClauseMat4 (valFst p) (valSnd p)) := by
  let c0 := intToVal 0
  let c1 := intToVal 1
  let eqR : Nat → Val → Val := fun k p => valNatEq (.cons (valFst p) (natToVal k))
  let eqC : Nat → Val → Val := fun k p => valNatEq (.cons (valSnd p) (natToVal k))
  have hEqR : ∀ k, ValPolyComp (eqR k) := fun k => vp_map2 vp_valNatEq vp_fst (vp_const (natToVal k))
  have hEqC : ∀ k, ValPolyComp (eqC k) := fun k => vp_map2 vp_valNatEq vp_snd (vp_const (natToVal k))
  have b0 := vp_ite (hEqC 3) (vp_const c1) (vp_const c0)
  have b1 := vp_ite (valOrB_vp (hEqC 0) (hEqC 3)) (vp_const c1) (vp_const c0)
  have b2 := vp_ite (valOrB_vp (hEqC 0) (valOrB_vp (hEqC 1) (hEqC 3))) (vp_const c1) (vp_const c0)
  have b3 := vp_ite (vp_map2 vp_valNatLt vp_snd (vp_const (natToVal 3))) (vp_const c1) (vp_const c0)
  have ball := vp_ite (hEqR 0) b0 (vp_ite (hEqR 1) b1 (vp_ite (hEqR 2) b2 b3))
  refine valPolyComp_congr (fun p => ?_) ball
  dsimp only [valClauseMat4, eqR, eqC]
  cases valNatEq (.cons (valFst p) (natToVal 0)) with
  | cons _ _ => dsimp only; cases valNatEq _ <;> rfl
  | nil =>
      dsimp only
      cases valNatEq (.cons (valFst p) (natToVal 1)) with
      | cons _ _ => dsimp only; cases valOr _ <;> rfl
      | nil =>
          dsimp only
          cases valNatEq (.cons (valFst p) (natToVal 2)) with
          | cons _ _ => dsimp only; cases valOr _ <;> rfl
          | nil => dsimp only; cases valNatLt _ <;> rfl

private def valVarRawEntry (TVal r c : Val) : Val :=
  let c0 := intToVal 0
  let c1 := intToVal 1
  let twoT := valNatAdd (.cons TVal TVal)
  let T1 := valNatAdd (.cons TVal (natToVal 1))
  let r1 := valNatAdd (.cons r (natToVal 1))
  match r with
  | .nil =>
      match valOr (.cons (valNatEq (.cons c (natToVal 1))) (valNatEq (.cons c T1))) with
      | .cons _ _ => c1 | .nil => c0
  | .cons _ _ =>
      match valNatLt (.cons r TVal) with
      | .cons _ _ =>
          match valOr (.cons (valNatEq (.cons c r)) (valNatEq (.cons c r1))) with
          | .cons _ _ => c1 | .nil => c0
      | .nil =>
          match valNatEq (.cons r TVal) with
          | .cons _ _ =>
              match valOr (.cons (valNatEq (.cons c TVal)) (valNatEq (.cons c .nil))) with
              | .cons _ _ => c1 | .nil => c0
          | .nil =>
              match valNatLt (.cons r twoT) with
              | .cons _ _ =>
                  match valOr (.cons (valNatEq (.cons c r)) (valNatEq (.cons c r1))) with
                  | .cons _ _ => c1 | .nil => c0
              | .nil =>
                  match valOr (.cons (valNatEq (.cons c twoT)) (valNatEq (.cons c .nil))) with
                  | .cons _ _ => c1 | .nil => c0

private theorem valVarRawEntry_eq (m : Nat) (r c : Fin (blockDim m)) :
    valVarRawEntry (natToVal (trackLen m)) (natToVal r.val) (natToVal c.val) =
      intToVal (varRawMatrix m r c) := by
  dsimp only [valVarRawEntry, varRawMatrix]
  rw [valNatAdd_nat, valNatAdd_nat, valNatAdd_nat]
  have h2t : trackLen m + trackLen m = 2 * trackLen m := by omega
  rw [h2t]
  have hEqNil : ∀ x : Nat, valNatEq (.cons (natToVal x) .nil) = boolToVal (decide (x = 0)) := fun x => by
    rw [← natToVal_zero, valNatEq_nat]
  rcases hr0 : r.val with _ | rv
  · simp only [natToVal_zero, valNatEq_nat]
    simp only [valOr_bool]
    simp only [boolToVal]
    by_cases hc : c.val = 1 ∨ c.val = trackLen m + 1
    · rcases hc with hc | hc <;> simp [hc]
    · rw [not_or] at hc; simp [hc.1, hc.2]
  · have hr_ne0 : natToVal (rv + 1) ≠ .nil := by
      have hb := natBits_pos (Nat.succ_pos rv); simp [natToVal, hb, wordToVal]
    cases hv : natToVal (rv + 1) with
    | nil => exact absurd hv hr_ne0
    | cons _ _ =>
        dsimp only
        rw [← hv, valNatLt_nat]
        by_cases hlt1 : rv + 1 < trackLen m
        · simp only [show ¬ rv + 1 = 0 by omega, ↓reduceIte, hlt1, decide_true, boolToVal]
          simp only [valNatEq_nat]
          simp only [valOr_bool]
          simp only [boolToVal]
          by_cases hc : c.val = rv + 1 ∨ c.val = rv + 1 + 1
          · rcases hc with hc | hc <;> simp [hc]
          · rw [not_or] at hc; simp [hc.1, hc.2]
        · simp only [show ¬ rv + 1 = 0 by omega, ↓reduceIte, hlt1, decide_false, boolToVal]
          by_cases heqT : rv + 1 = trackLen m
          · rw [valNatEq_nat]
            simp only [heqT, decide_true, boolToVal, ↓reduceIte]
            simp only [valNatEq_nat, hEqNil]
            simp only [valOr_bool]
            simp only [boolToVal]
            by_cases hc : c.val = trackLen m ∨ c.val = 0
            · rcases hc with hc | hc <;> simp [hc]
            · rw [not_or] at hc; simp [hc.1, hc.2]
          · rw [valNatEq_nat]
            simp only [heqT, decide_false, boolToVal, ↓reduceIte, valNatLt_nat]
            by_cases hlt2 : rv + 1 < 2 * trackLen m
            · simp only [hlt2, decide_true]
              simp only [valNatEq_nat]
              simp only [valOr_bool]
              simp only [boolToVal]
              by_cases hc : c.val = rv + 1 ∨ c.val = rv + 1 + 1
              · rcases hc with hc | hc <;> simp [hc]
              · rw [not_or] at hc; simp [hc.1, hc.2]
            · simp only [hlt2, decide_false]
              simp only [valNatEq_nat, hEqNil]
              simp only [valOr_bool]
              simp only [boolToVal]
              by_cases hc : c.val = 2 * trackLen m ∨ c.val = 0
              · rcases hc with hc | hc <;> simp [hc]
              · rw [not_or] at hc; simp [hc.1, hc.2]

private theorem vp_valVarRawEntry :
    ValPolyComp (fun a => valVarRawEntry (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  let c0 := intToVal 0
  let c1 := intToVal 1
  have hT := vp_fst
  have hr := vp_p2
  have hc := vp_t2
  have h2T := vp_map2 vp_valNatAdd hT hT
  have hT1 := vp_map2 vp_valNatAdd hT (vp_const (natToVal 1))
  have hr1 := vp_map2 vp_valNatAdd hr (vp_const (natToVal 1))
  have b0 := vp_ite (valOrB_vp (vp_map2 vp_valNatEq hc (vp_const (natToVal 1))) (vp_map2 vp_valNatEq hc hT1))
    (vp_const c1) (vp_const c0)
  have b1 := vp_ite (valOrB_vp (vp_map2 vp_valNatEq hc hr) (vp_map2 vp_valNatEq hc hr1))
    (vp_const c1) (vp_const c0)
  have b2 := vp_ite (valOrB_vp (vp_map2 vp_valNatEq hc hT) (vp_map2 vp_valNatEq hc (vp_const .nil)))
    (vp_const c1) (vp_const c0)
  have b3 := vp_ite (valOrB_vp (vp_map2 vp_valNatEq hc h2T) (vp_map2 vp_valNatEq hc (vp_const .nil)))
    (vp_const c1) (vp_const c0)
  have hnest := vp_ite (vp_map2 vp_valNatLt hr hT) b1
    (vp_ite (vp_map2 vp_valNatEq hr hT) b2
      (vp_ite (vp_map2 vp_valNatLt hr h2T) b1 b3))
  refine valPolyComp_congr (fun a => ?_) (vp_ite hr hnest b0)
  dsimp only [valVarRawEntry]
  cases valFst (valSnd a) with
  | nil => dsimp only; cases valOr _ <;> rfl
  | cons _ _ =>
      dsimp only
      cases valNatLt (.cons _ (valFst a)) with
      | cons _ _ => dsimp only; cases valOr _ <;> rfl
      | nil =>
          dsimp only
          cases valNatEq (.cons _ (valFst a)) with
          | cons _ _ => dsimp only; cases valOr _ <;> rfl
          | nil =>
              dsimp only
              cases valNatLt (.cons _ (valNatAdd (.cons (valFst a) (valFst a)))) <;>
                dsimp only <;> cases valOr _ <;> rfl

private def valTrackLen (mVal : Val) : Val :=
  valNatAdd (.cons (valNatMul (.cons (natToVal 3) mVal)) (natToVal 2))

private theorem valTrackLen_nat (m : Nat) : valTrackLen (natToVal m) = natToVal (trackLen m) := by
  dsimp only [valTrackLen, trackLen]
  rw [valNatMul_nat, valNatAdd_nat]

private theorem vp_valTrackLen : ValPolyComp valTrackLen :=
  vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul (vp_const (natToVal 3)) vp_id) (vp_const (natToVal 2))

private def valBlockDim (mVal : Val) : Val :=
  valNatAdd (.cons (valNatMul (.cons (natToVal 6) mVal)) (natToVal 5))

private theorem valBlockDim_nat (m : Nat) : valBlockDim (natToVal m) = natToVal (blockDim m) := by
  dsimp only [valBlockDim, blockDim, trackLen]
  rw [valNatMul_nat, valNatAdd_nat]
  congr 1; omega

private theorem vp_valBlockDim : ValPolyComp valBlockDim :=
  vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul (vp_const (natToVal 6)) vp_id) (vp_const (natToVal 5))

private def valValiantBaseDim (nVal mVal : Val) : Val :=
  let SVal := valBlockDim mVal
  let nPlusM1 := valNatAdd (.cons (valNatAdd (.cons nVal mVal)) (natToVal 1))
  valNatMul (.cons SVal nPlusM1)

private theorem valValiantBaseDim_nat (n m : Nat) :
    valValiantBaseDim (natToVal n) (natToVal m) = natToVal (valiantBaseDim n m) := by
  dsimp only [valValiantBaseDim, valiantBaseDim]
  rw [valBlockDim_nat, valNatAdd_nat, valNatAdd_nat, valNatMul_nat]

private theorem vp_valValiantBaseDim :
    ValPolyComp (fun p => valValiantBaseDim (valFst p) (valSnd p)) :=
  vp_map2 vp_valNatMul (vp_comp vp_valBlockDim vp_snd)
    (vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd vp_fst vp_snd) (vp_const (natToVal 1)))

private def valBaseMatEntry (nVal mVal r c : Val) : Val :=
  let TVal := valTrackLen mVal
  let SVal := valBlockDim mVal
  let dmr := valNatDivMod r SVal
  let dmc := valNatDivMod c SVal
  let blkR := valFst dmr
  let offR := valSnd dmr
  let blkC := valFst dmc
  let offC := valSnd dmc
  let c0 := intToVal 0
  let c1 := intToVal 1
  match valNatEq (.cons blkR blkC) with
  | .nil => c0
  | .cons _ _ =>
      match valNatLt (.cons blkR nVal) with
      | .cons _ _ => valVarRawEntry TVal offR offC
      | .nil =>
          match valNatLt (.cons blkR (valNatAdd (.cons nVal mVal))) with
          | .cons _ _ =>
              match valAnd (.cons (valNatLt (.cons offR (natToVal 4))) (valNatLt (.cons offC (natToVal 4)))) with
              | .cons _ _ => valClauseMat4 offR offC
              | .nil =>
                  match valNatEq (.cons offR offC) with
                  | .cons _ _ => c1 | .nil => c0
          | .nil =>
              match valNatEq (.cons offR offC) with
              | .cons _ _ => c1 | .nil => c0

private theorem valBaseMatEntry_eq {n : Nat} (Φ : ThreeCNF n) (r c : Fin (valiantBaseDim n Φ.length)) :
    valBaseMatEntry (natToVal n) (natToVal Φ.length) (natToVal r.val) (natToVal c.val) =
      intToVal (valiantBaseMatrix Φ r c) := by
  have hS : 0 < blockDim Φ.length := by dsimp [blockDim, trackLen]; omega
  have hr_blk : r.val / blockDim Φ.length < n + Φ.length + 1 :=
    Nat.div_lt_of_lt_mul (by simpa [valiantBaseDim, Nat.mul_comm] using r.isLt)
  have hc_blk : c.val / blockDim Φ.length < n + Φ.length + 1 :=
    Nat.div_lt_of_lt_mul (by simpa [valiantBaseDim, Nat.mul_comm] using c.isLt)
  have hr_bf : r = blockFin (blockDim Φ.length) (n + Φ.length + 1)
      ⟨r.val / blockDim Φ.length, hr_blk⟩ ⟨r.val % blockDim Φ.length, Nat.mod_lt _ hS⟩ :=
    Fin.ext (by rw [blockFin_val]; exact (Nat.div_add_mod r.val _).symm)
  have hc_bf : c = blockFin (blockDim Φ.length) (n + Φ.length + 1)
      ⟨c.val / blockDim Φ.length, hc_blk⟩ ⟨c.val % blockDim Φ.length, Nat.mod_lt _ hS⟩ :=
    Fin.ext (by rw [blockFin_val]; exact (Nat.div_add_mod c.val _).symm)
  dsimp only [valBaseMatEntry, valiantBaseMatrix]
  conv_rhs => rw [hr_bf, hc_bf, stackBlocks_blockFin hS]
  rw [valTrackLen_nat, valBlockDim_nat, valNatDivMod_nat r.val hS, valNatDivMod_nat c.val hS,
    valFst_cons, valSnd_cons, valFst_cons, valSnd_cons, valNatEq_nat]
  by_cases hbc : r.val / blockDim Φ.length = c.val / blockDim Φ.length
  · have hbe : (⟨r.val / blockDim Φ.length, hr_blk⟩ : Fin (n + Φ.length + 1)) =
        ⟨c.val / blockDim Φ.length, hc_blk⟩ := Fin.ext hbc
    rw [ite_eq_left hbe]
    simp only [decide_eq_true hbc, boolToVal]
    by_cases hn : r.val / blockDim Φ.length < n
    · simp only [valNatLt_nat, hn, decide_true, boolToVal, ↓reduceIte]
      exact valVarRawEntry_eq Φ.length ⟨r.val % blockDim Φ.length, Nat.mod_lt _ hS⟩
        ⟨c.val % blockDim Φ.length, Nat.mod_lt _ hS⟩
    · simp only [valNatLt_nat, hn, decide_false, boolToVal, ↓reduceIte, valNatAdd_nat]
      by_cases hnm : r.val / blockDim Φ.length < n + Φ.length
      · simp only [hnm, decide_true, ↓reduceIte, clauseBlockMatrix]
        by_cases hr4 : r.val % blockDim Φ.length < 4 <;> by_cases hc4 : c.val % blockDim Φ.length < 4
        · have hAnd := valAnd_bool true true
          simp only [boolToVal, Bool.and_self] at hAnd
          simp only [hr4, hc4, decide_true, ↓reduceDIte, hAnd]
          exact valClauseMat4_eq ⟨_, hr4⟩ ⟨_, hc4⟩
        · have hAnd := valAnd_bool true false
          simp only [boolToVal, Bool.and_false] at hAnd
          simp only [hr4, hc4, decide_true, decide_false, ↓reduceDIte, hAnd, valNatEq_nat]
          have hne : r.val % blockDim Φ.length ≠ c.val % blockDim Φ.length := by omega
          simp [hne, boolToVal]
        · have hAnd := valAnd_bool false true
          simp only [boolToVal, Bool.false_and] at hAnd
          simp only [hr4, hc4, decide_false, decide_true, ↓reduceDIte, hAnd, valNatEq_nat]
          have hne : r.val % blockDim Φ.length ≠ c.val % blockDim Φ.length := by omega
          simp [hne, Fin.ext_iff, boolToVal]
        · have hAnd := valAnd_bool false false
          simp only [boolToVal, Bool.and_self] at hAnd
          simp only [hr4, hc4, decide_false, ↓reduceDIte, hAnd, valNatEq_nat]
          by_cases hrc : r.val % blockDim Φ.length = c.val % blockDim Φ.length
          · simp [hrc, boolToVal]
          · simp [hrc, Fin.ext_iff, boolToVal]
      · simp only [hnm, decide_false, boolToVal, ↓reduceIte, valNatEq_nat]
        by_cases hrc : r.val % blockDim Φ.length = c.val % blockDim Φ.length
        · simp [hrc]
        · simp [hrc, Fin.ext_iff]
  · have hbe : (⟨r.val / blockDim Φ.length, hr_blk⟩ : Fin (n + Φ.length + 1)) ≠
        ⟨c.val / blockDim Φ.length, hc_blk⟩ := fun h => hbc (congrArg Fin.val h)
    rw [ite_eq_right hbe]
    simp only [hbc, decide_false, boolToVal]

private theorem vp_valBaseMatEntry :
    ValPolyComp (fun a => valBaseMatEntry (valFst a) (valFst (valSnd a))
      (valFst (valSnd (valSnd a))) (valSnd (valSnd (valSnd a)))) := by
  let c0 := intToVal 0
  let c1 := intToVal 1
  have hn := vp_fst
  have hm := vp_p2
  have hr := vp_p3
  have hc := vp_t3
  have hT := vp_comp vp_valTrackLen hm
  have hS := vp_comp vp_valBlockDim hm
  have hdmr := vp_map2 vp_valNatDivMod hr hS
  have hdmc := vp_map2 vp_valNatDivMod hc hS
  have hblkR := vp_fstOf hdmr
  have hoffR := vp_sndOf hdmr
  have hblkC := vp_fstOf hdmc
  have hoffC := vp_sndOf hdmc
  have heqOff := vp_ite (vp_map2 vp_valNatEq hoffR hoffC) (vp_const c1) (vp_const c0)
  have hcl4 := vp_map2 vp_valClauseMat4 hoffR hoffC
  have hand4 := valAndB_vp
    (vp_map2 vp_valNatLt hoffR (vp_const (natToVal 4)))
    (vp_map2 vp_valNatLt hoffC (vp_const (natToVal 4)))
  have hclause := vp_ite hand4 hcl4 heqOff
  have hvar := vp_map3 vp_valVarRawEntry hT hoffR hoffC
  have hnm := vp_map2 vp_valNatAdd hn hm
  have hbody := vp_ite (vp_map2 vp_valNatLt hblkR hn) hvar
    (vp_ite (vp_map2 vp_valNatLt hblkR hnm) hclause heqOff)
  have ball := vp_ite (vp_map2 vp_valNatEq hblkR hblkC) hbody (vp_const c0)
  refine valPolyComp_congr (fun a => ?_) ball
  dsimp only [valBaseMatEntry]
  simp only [valFst_cons, valSnd_cons]
  cases valNatEq (.cons (valFst (valNatDivMod (valFst (valSnd (valSnd a))) (valBlockDim (valFst (valSnd a)))))
      (valFst (valNatDivMod (valSnd (valSnd (valSnd a))) (valBlockDim (valFst (valSnd a)))))) with
  | nil => rfl
  | cons _ _ =>
      dsimp only
      cases valNatLt (.cons _ (valFst a)) with
      | cons _ _ => rfl
      | nil =>
          dsimp only
          cases valNatLt (.cons _ (valNatAdd (.cons (valFst a) (valFst (valSnd a))))) with
          | nil => dsimp only; cases valNatEq _ <;> rfl
          | cons _ _ =>
              dsimp only
              cases valAnd _ with
              | cons _ _ => rfl
              | nil => dsimp only; cases valNatEq _ <;> rfl

private def valUFn (mVal phiVal kVal : Val) : Val :=
  let TVal := valTrackLen mVal
  let SVal := valBlockDim mVal
  let litPair := valLitAt phiVal kVal
  let v := valFst litPair
  let pol := valSnd litPair
  let base := valNatMul (.cons SVal v)
  let off := match pol with
    | .nil => valNatAdd (.cons (natToVal 1) kVal)
    | .cons _ _ => valNatAdd (.cons (valNatAdd (.cons TVal (natToVal 1))) kVal)
  valNatAdd (.cons base off)

private theorem valUFn_eq {n : Nat} (hn : 0 < n) (Φ : ThreeCNF n) (k : Nat) (hk : k < 3 * Φ.length) :
    valUFn (natToVal Φ.length) (listToVal clause3ToVal Φ) (natToVal k) =
      natToVal (valiantUFn Φ k).val := by
  dsimp only [valUFn, valiantUFn]
  rw [dite_eq_left hk, blockFin_val, valTrackLen_nat, valBlockDim_nat, valLitAt_eq hn Φ k hk]
  dsimp only [lit3ToVal, valFst_cons, valSnd_cons]
  rw [valNatMul_nat]
  cases hpol : (litAt Φ ⟨k, hk⟩).2 <;>
    simp [boolToVal, valNatAdd_nat, Nat.add_assoc]

private theorem vp_valUFn :
    ValPolyComp (fun a => valUFn (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hm := vp_fst
  have hphi := vp_p2
  have hk := vp_t2
  have hT := vp_comp vp_valTrackLen hm
  have hS := vp_comp vp_valBlockDim hm
  have hlit := vp_map2 vp_valLitAt hphi hk
  have hv := vp_fstOf hlit
  have hpol := vp_sndOf hlit
  have hbase := vp_map2 vp_valNatMul hS hv
  have hoffF := vp_map2 vp_valNatAdd (vp_const (natToVal 1)) hk
  have hoffT := vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd hT (vp_const (natToVal 1))) hk
  have hoff := vp_ite hpol hoffT hoffF
  have ball := vp_map2 vp_valNatAdd hbase hoff
  refine valPolyComp_congr (fun a => ?_) ball
  dsimp only [valUFn]
  simp only [valFst_cons, valSnd_cons]
  cases valSnd (valLitAt (valFst (valSnd a)) (valSnd (valSnd a))) <;> rfl

private def valCFn (nVal mVal kVal : Val) : Val :=
  let SVal := valBlockDim mVal
  let dm := valNatDivMod kVal (natToVal 3)
  valNatAdd (.cons (valNatMul (.cons SVal (valNatAdd (.cons nVal (valFst dm))))) (valSnd dm))

private theorem valCFn_eq {n : Nat} (Φ : ThreeCNF n) (k : Nat) (hk : k < 3 * Φ.length) :
    valCFn (natToVal n) (natToVal Φ.length) (natToVal k) = natToVal (valiantCFn Φ k).val := by
  dsimp only [valCFn, valiantCFn]
  rw [dite_eq_left hk, blockFin_val, valBlockDim_nat, valNatDivMod_nat k (by decide : 0 < 3),
    valFst_cons, valSnd_cons, valNatAdd_nat, valNatMul_nat, valNatAdd_nat]

private theorem vp_valCFn :
    ValPolyComp (fun a => valCFn (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hS := vp_comp vp_valBlockDim vp_p2
  have hdm := vp_map2 vp_valNatDivMod vp_t2 (vp_const (natToVal 3))
  exact vp_map2 vp_valNatAdd
    (vp_map2 vp_valNatMul hS (vp_map2 vp_valNatAdd vp_fst (vp_fstOf hdm)))
    (vp_sndOf hdm)

private def valIsPinnedDiag (nVal mVal phiVal ivVal : Val) : Val :=
  let TVal := valTrackLen mVal
  let threeM := valNatMul (.cons (natToVal 3) mVal)
  let SVal := valBlockDim mVal
  let dm := valNatDivMod ivVal SVal
  let blk := valFst dm
  let off := valSnd dm
  let isC := valAnd (.cons (valNatLe (.cons nVal blk))
    (valAnd (.cons (valNatLt (.cons blk (valNatAdd (.cons nVal mVal))))
      (valNatLt (.cons off (natToVal 3))))))
  let cFalse := match valAnd (.cons (valNatLe (.cons (natToVal 1) off))
      (valNatLe (.cons off threeM))) with
    | .nil => .nil
    | .cons _ _ =>
        let k := valNatSub (.cons off (natToVal 1))
        let litPair := valLitAt phiVal k
        valAnd (.cons (valNatEq (.cons (valFst litPair) blk)) (valNot (valSnd litPair)))
  let T1 := valNatAdd (.cons TVal (natToVal 1))
  let T1_3M := valNatAdd (.cons TVal threeM)
  let cTrue := match valAnd (.cons (valNatLe (.cons T1 off))
      (valNatLe (.cons off T1_3M))) with
    | .nil => .nil
    | .cons _ _ =>
        let k := valNatSub (.cons off T1)
        let litPair := valLitAt phiVal k
        valAnd (.cons (valNatEq (.cons (valFst litPair) blk)) (valSnd litPair))
  let isU := valAnd (.cons (valNatLt (.cons blk nVal)) (valOr (.cons cFalse cTrue)))
  valOr (.cons isC isU)

private theorem valIsPinnedDiag_iff {n : Nat} (hn : 0 < n) (Φ : ThreeCNF n)
    (iv : Nat) (hiv : iv < valiantBaseDim n Φ.length) :
    valIsPinnedDiag (natToVal n) (natToVal Φ.length) (listToVal clause3ToVal Φ) (natToVal iv) =
      boolToVal (decide (∃ k, k < 3 * Φ.length ∧
        (iv = (valiantUFn Φ k).val ∨ iv = (valiantCFn Φ k).val))) := by
  have hS : 0 < blockDim Φ.length := by dsimp [blockDim, trackLen]; omega
  set S := blockDim Φ.length
  set T := trackLen Φ.length
  set blk := iv / S
  set off := iv % S
  have hdiv : iv = S * blk + off := (Nat.mul_add_div hS |> fun _ => (Nat.div_add_mod iv S).symm)
  have hoff_lt : off < S := Nat.mod_lt iv hS
  have hblk_lt : blk < n + Φ.length + 1 :=
    Nat.div_lt_of_lt_mul (by simpa [valiantBaseDim, Nat.mul_comm] using hiv)
  have hC_iff : (n ≤ blk ∧ blk < n + Φ.length ∧ off < 3) ↔
      ∃ k, k < 3 * Φ.length ∧ iv = (valiantCFn Φ k).val := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨3 * (blk - n) + off, by omega, ?_⟩
      dsimp only [valiantCFn]
      rw [dite_eq_left (by omega : 3 * (blk - n) + off < 3 * Φ.length), blockFin_val]
      dsimp only
      have hd : (3 * (blk - n) + off) / 3 = blk - n := by omega
      have hm : (3 * (blk - n) + off) % 3 = off := by omega
      rw [hd, hm]
      have : n + (blk - n) = blk := by omega
      rw [this]; exact hdiv
    · rintro ⟨k, hk, hEq⟩
      dsimp only [valiantCFn] at hEq
      rw [dite_eq_left hk, blockFin_val] at hEq
      dsimp only at hEq
      have hdm : blk = n + k / 3 ∧ off = k % 3 := by
        have h2 : k % 3 < S := by dsimp [S, blockDim, trackLen]; omega
        have he := congrArg (fun x => x / S) hEq
        have hm := congrArg (fun x => x % S) hEq
        rw [Nat.mul_add_div hS, Nat.div_eq_of_lt h2, Nat.add_zero] at he
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2] at hm
        exact ⟨he, hm⟩
      rcases hdm with ⟨hblk_eq, hoff_eq⟩
      rw [hblk_eq, hoff_eq]
      exact ⟨by omega, by omega, Nat.mod_lt _ (by decide)⟩
  have hU_iff : (blk < n ∧
      ((∃ hlt : off - 1 < 3 * Φ.length, 1 ≤ off ∧ off ≤ 3 * Φ.length ∧
          (litAt Φ ⟨off - 1, hlt⟩).1.val = blk ∧ (litAt Φ ⟨off - 1, hlt⟩).2 = false) ∨
       (∃ hlt : off - (T + 1) < 3 * Φ.length, T + 1 ≤ off ∧ off ≤ T + 3 * Φ.length ∧
          (litAt Φ ⟨off - (T + 1), hlt⟩).1.val = blk ∧ (litAt Φ ⟨off - (T + 1), hlt⟩).2 = true))) ↔
      ∃ k, k < 3 * Φ.length ∧ iv = (valiantUFn Φ k).val := by
    constructor
    · rintro ⟨_, ⟨hlt, h1, h2, hv, hp⟩ | ⟨hlt, h1, h2, hv, hp⟩⟩
      · refine ⟨off - 1, hlt, ?_⟩
        dsimp only [valiantUFn]
        rw [dite_eq_left hlt, blockFin_val]
        dsimp only
        rw [hv, hp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have : 1 + (off - 1) = off := by omega
        rw [this]; exact hdiv
      · refine ⟨off - (T + 1), hlt, ?_⟩
        dsimp only [valiantUFn]
        rw [dite_eq_left hlt, blockFin_val]
        dsimp only
        rw [hv, hp]
        simp only [↓reduceIte]
        have : T + 1 + (off - (T + 1)) = off := by omega
        rw [this]; exact hdiv
    · rintro ⟨k, hk, hEq⟩
      dsimp only [valiantUFn] at hEq
      rw [dite_eq_left hk, blockFin_val] at hEq
      dsimp only at hEq
      have ho_lt : (if (litAt Φ ⟨k, hk⟩).2 then T + 1 + k else 1 + k) < S := by
        split_ifs <;> dsimp [S, blockDim, T, trackLen] <;> omega
      have hblk_u : blk = (litAt Φ ⟨k, hk⟩).1.val := by
        have := congrArg (fun x => x / S) hEq
        rw [Nat.mul_add_div hS, Nat.div_eq_of_lt ho_lt, Nat.add_zero] at this
        exact this
      have hoff_u : off = if (litAt Φ ⟨k, hk⟩).2 then T + 1 + k else 1 + k := by
        have := congrArg (fun x => x % S) hEq
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ho_lt] at this
        exact this
      refine ⟨hblk_u ▸ (litAt Φ ⟨k, hk⟩).1.isLt, ?_⟩
      cases hpol : (litAt Φ ⟨k, hk⟩).2
      · left
        simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hoff_u
        have hoff_eq : off = 1 + k := hoff_u
        have hlt1 : off - 1 < 3 * Φ.length := by omega
        have hke : (⟨off - 1, hlt1⟩ : Fin (3 * Φ.length)) = ⟨k, hk⟩ := by
          apply Fin.ext; dsimp only; omega
        exact ⟨hlt1, by omega, by omega, hke ▸ hblk_u.symm, hke ▸ hpol⟩
      · right
        simp only [hpol, ↓reduceIte] at hoff_u
        have hoff_eq : off = trackLen Φ.length + 1 + k := hoff_u
        have hlt1 : off - (T + 1) < 3 * Φ.length := by dsimp only [T]; omega
        have hke : (⟨off - (T + 1), hlt1⟩ : Fin (3 * Φ.length)) = ⟨k, hk⟩ := by
          apply Fin.ext; dsimp only [T]; omega
        exact ⟨hlt1, by dsimp only [T]; omega, by dsimp only [T]; omega, hke ▸ hblk_u.symm, hke ▸ hpol⟩
  dsimp only [valIsPinnedDiag]
  rw [valTrackLen_nat, valBlockDim_nat, valNatMul_nat, valNatDivMod_nat iv hS, valFst_cons, valSnd_cons,
    valNatLe_nat, valNatAdd_nat, valNatLt_nat, valNatLt_nat, valAnd_bool, valAnd_bool,
    valNatLe_nat, valNatLe_nat, valAnd_bool, valNatAdd_nat, valNatAdd_nat, valNatLe_nat, valNatLe_nat,
    valAnd_bool, valNatLt_nat]
  have hcf_val :
      (match boolToVal (decide (1 ≤ off) && decide (off ≤ 3 * Φ.length)) with
       | .nil => .nil
       | .cons _ _ =>
           let k := valNatSub (.cons (natToVal off) (natToVal 1))
           let litPair := valLitAt (listToVal clause3ToVal Φ) k
           valAnd (.cons (valNatEq (.cons (valFst litPair) (natToVal blk))) (valNot (valSnd litPair)))) =
      boolToVal (decide (∃ hlt : off - 1 < 3 * Φ.length, 1 ≤ off ∧ off ≤ 3 * Φ.length ∧
        (litAt Φ ⟨off - 1, hlt⟩).1.val = blk ∧ (litAt Φ ⟨off - 1, hlt⟩).2 = false)) := by
    by_cases h12 : 1 ≤ off ∧ off ≤ 3 * Φ.length
    · have hlt : off - 1 < 3 * Φ.length := by omega
      simp only [h12.1, h12.2, decide_true, Bool.and_self, boolToVal]
      rw [valNatSub_nat, valLitAt_eq hn Φ (off - 1) hlt]
      dsimp only [lit3ToVal, valFst_cons, valSnd_cons]
      rw [valNatEq_nat, valNot_bool, valAnd_bool]
      by_cases hv : (litAt Φ ⟨off - 1, hlt⟩).1.val = blk <;> cases hp : (litAt Φ ⟨off - 1, hlt⟩).2 <;>
        simp [hv, hp, hlt, boolToVal]
    · have hbf : (decide (1 ≤ off) && decide (off ≤ 3 * Φ.length)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        exact not_and_or.mp h12
      rw [hbf]
      have hnex : ¬ (∃ hlt : off - 1 < 3 * Φ.length, 1 ≤ off ∧ off ≤ 3 * Φ.length ∧
          (litAt Φ ⟨off - 1, hlt⟩).1.val = blk ∧ (litAt Φ ⟨off - 1, hlt⟩).2 = false) := by
        rintro ⟨_, h1, h2, _⟩; exact h12 ⟨h1, h2⟩
      rw [decide_eq_false hnex]; rfl
  have hct_val :
      (match boolToVal (decide (T + 1 ≤ off) && decide (off ≤ T + 3 * Φ.length)) with
       | .nil => .nil
       | .cons _ _ =>
           let k := valNatSub (.cons (natToVal off) (natToVal (T + 1)))
           let litPair := valLitAt (listToVal clause3ToVal Φ) k
           valAnd (.cons (valNatEq (.cons (valFst litPair) (natToVal blk))) (valSnd litPair))) =
      boolToVal (decide (∃ hlt : off - (T + 1) < 3 * Φ.length, T + 1 ≤ off ∧ off ≤ T + 3 * Φ.length ∧
        (litAt Φ ⟨off - (T + 1), hlt⟩).1.val = blk ∧ (litAt Φ ⟨off - (T + 1), hlt⟩).2 = true)) := by
    by_cases h12 : T + 1 ≤ off ∧ off ≤ T + 3 * Φ.length
    · have hlt : off - (T + 1) < 3 * Φ.length := by omega
      simp only [h12.1, h12.2, decide_true, Bool.and_self, boolToVal]
      rw [valNatSub_nat, valLitAt_eq hn Φ (off - (T + 1)) hlt]
      dsimp only [lit3ToVal, valFst_cons, valSnd_cons]
      rw [valNatEq_nat, valAnd_bool]
      by_cases hv : (litAt Φ ⟨off - (T + 1), hlt⟩).1.val = blk <;> cases hp : (litAt Φ ⟨off - (T + 1), hlt⟩).2 <;>
        simp [hv, hp, hlt, boolToVal]
    · have hbf : (decide (T + 1 ≤ off) && decide (off ≤ T + 3 * Φ.length)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        exact not_and_or.mp h12
      rw [hbf]
      have hnex : ¬ (∃ hlt : off - (T + 1) < 3 * Φ.length, T + 1 ≤ off ∧ off ≤ T + 3 * Φ.length ∧
          (litAt Φ ⟨off - (T + 1), hlt⟩).1.val = blk ∧ (litAt Φ ⟨off - (T + 1), hlt⟩).2 = true) := by
        rintro ⟨_, h1, h2, _⟩; exact h12 ⟨h1, h2⟩
      rw [decide_eq_false hnex]; rfl
  change valOr (.cons (boolToVal _) (valAnd (.cons (boolToVal (decide (blk < n))) (valOr (.cons _ _))))) = _
  rw [hcf_val, hct_val, valOr_bool, valAnd_bool, valOr_bool]
  congr 1
  have bool_eq_of_iff : ∀ {a b : Bool}, (a = true ↔ b = true) → a = b := fun {a b} h => by
    cases a <;> cases b <;> simp_all
  refine bool_eq_of_iff ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (hc | ⟨hn_b, hf | ht⟩)
    · obtain ⟨k, hk, he⟩ := hC_iff.mp hc; exact ⟨k, hk, Or.inr he⟩
    · obtain ⟨k, hk, he⟩ := hU_iff.mp ⟨hn_b, Or.inl hf⟩; exact ⟨k, hk, Or.inl he⟩
    · obtain ⟨k, hk, he⟩ := hU_iff.mp ⟨hn_b, Or.inr ht⟩; exact ⟨k, hk, Or.inl he⟩
  · rintro ⟨k, hk, hu | hc⟩
    · rcases hU_iff.mpr ⟨k, hk, hu⟩ with ⟨hn_b, hf | ht⟩
      · exact Or.inr ⟨hn_b, Or.inl hf⟩
      · exact Or.inr ⟨hn_b, Or.inr ht⟩
    · exact Or.inl (hC_iff.mpr ⟨k, hk, hc⟩)

private theorem vp_valIsPinnedDiag :
    ValPolyComp (fun a => valIsPinnedDiag (valFst a) (valFst (valSnd a))
      (valFst (valSnd (valSnd a))) (valSnd (valSnd (valSnd a)))) := by
  have hn := vp_fst
  have hm := vp_p2
  have hphi := vp_p3
  have hiv := vp_t3
  have hT := vp_comp vp_valTrackLen hm
  have h3m := vp_map2 vp_valNatMul (vp_const (natToVal 3)) hm
  have hS := vp_comp vp_valBlockDim hm
  have hdm := vp_map2 vp_valNatDivMod hiv hS
  have hblk := vp_fstOf hdm
  have hoff := vp_sndOf hdm
  have hisC := valAndB_vp (vp_map2 vp_valNatLe hn hblk)
    (valAndB_vp (vp_map2 vp_valNatLt hblk (vp_map2 vp_valNatAdd hn hm))
      (vp_map2 vp_valNatLt hoff (vp_const (natToVal 3))))
  have hkF := vp_map2 vp_valNatSub hoff (vp_const (natToVal 1))
  have hlitF := vp_map2 vp_valLitAt hphi hkF
  have hbF_val := valAndB_vp (vp_map2 vp_valNatEq (vp_fstOf hlitF) hblk) (vp_comp vp_valNot (vp_sndOf hlitF))
  have hcFalse := vp_ite
    (valAndB_vp (vp_map2 vp_valNatLe (vp_const (natToVal 1)) hoff) (vp_map2 vp_valNatLe hoff h3m))
    hbF_val (vp_const .nil)
  have hT1 := vp_map2 vp_valNatAdd hT (vp_const (natToVal 1))
  have hT1_3m := vp_map2 vp_valNatAdd hT h3m
  have hkT := vp_map2 vp_valNatSub hoff hT1
  have hlitT := vp_map2 vp_valLitAt hphi hkT
  have hbT_val := valAndB_vp (vp_map2 vp_valNatEq (vp_fstOf hlitT) hblk) (vp_sndOf hlitT)
  have hcTrue := vp_ite
    (valAndB_vp (vp_map2 vp_valNatLe hT1 hoff) (vp_map2 vp_valNatLe hoff hT1_3m))
    hbT_val (vp_const .nil)
  have hisU := valAndB_vp (vp_map2 vp_valNatLt hblk hn) (valOrB_vp hcFalse hcTrue)
  refine valPolyComp_congr (fun a => ?_) (valOrB_vp hisC hisU)
  dsimp only [valIsPinnedDiag]
  simp only [valFst_cons, valSnd_cons]
  rfl

private def valValiantEntry (nVal mVal phiVal r c : Val) : Val :=
  let B0 := valValiantBaseDim nVal mVal
  let c0 := intToVal 0
  let c1 := intToVal 1
  match valNatLt (.cons r B0) with
  | .cons _ _ =>
      match valNatLt (.cons c B0) with
      | .cons _ _ =>
          match valAnd (.cons (valNatEq (.cons r c)) (valIsPinnedDiag nVal mVal phiVal r)) with
          | .cons _ _ => c0
          | .nil => valBaseMatEntry nVal mVal r c
      | .nil =>
          let d := valNatSub (.cons c B0)
          let dm := valNatDivMod d (natToVal 4)
          let k := valFst dm
          let rem := valSnd dm
          let cond := valOr (.cons
            (valAnd (.cons (valNatEq (.cons r (valUFn mVal phiVal k))) (valNatEq (.cons rem (natToVal 3)))))
            (valAnd (.cons (valNatEq (.cons r (valCFn nVal mVal k))) (valNatEq (.cons rem .nil)))))
          match cond with | .cons _ _ => c1 | .nil => c0
  | .nil =>
      match valNatLt (.cons c B0) with
      | .cons _ _ =>
          let d := valNatSub (.cons r B0)
          let dm := valNatDivMod d (natToVal 4)
          let k := valFst dm
          let rem := valSnd dm
          let cond := valOr (.cons
            (valAnd (.cons (valNatEq (.cons rem .nil)) (valNatEq (.cons c (valUFn mVal phiVal k)))))
            (valAnd (.cons (valNatEq (.cons rem (natToVal 3))) (valNatEq (.cons c (valCFn nVal mVal k))))))
          match cond with | .cons _ _ => c1 | .nil => c0
      | .nil =>
          let dr := valNatSub (.cons r B0)
          let dc := valNatSub (.cons c B0)
          let dmr := valNatDivMod dr (natToVal 4)
          let dmc := valNatDivMod dc (natToVal 4)
          match valNatEq (.cons (valFst dmr) (valFst dmc)) with
          | .cons _ _ => valXorP4 (valSnd dmr) (valSnd dmc)
          | .nil => c0

private theorem valValiantEntry_eq {n : Nat} (hn : 0 < n) (Φ : ThreeCNF n)
    (r c : Fin (valiantDim n Φ.length)) :
    valValiantEntry (natToVal n) (natToVal Φ.length) (listToVal clause3ToVal Φ)
      (natToVal r.val) (natToVal c.val) = intToVal (valiantMatrix Φ r c) := by
  have hdim : valiantDim n Φ.length = valiantBaseDim n Φ.length + 4 * (3 * Φ.length) := by
    dsimp [valiantDim]
    clear r c; induction 3 * Φ.length with | zero => rfl | succ m hm => dsimp [stageDim]; omega
  dsimp only [valValiantEntry, valiantMatrix]
  rw [splicePrefix_entry_eq, valValiantBaseDim_nat, valNatLt_nat, valNatLt_nat]
  by_cases hrB : r.val < valiantBaseDim n Φ.length <;> by_cases hcB : c.val < valiantBaseDim n Φ.length
  · simp only [hrB, hcB, decide_true, ↓reduceDIte, boolToVal]
    rw [valNatEq_nat, valIsPinnedDiag_iff hn Φ r.val hrB, valAnd_bool]
    have hpin_iff :
        (r.val = c.val ∧ ∃ k < 3 * Φ.length, r.val = (valiantUFn Φ k).val ∨ r.val = (valiantCFn Φ k).val) ↔
        ∃ k < 3 * Φ.length, (r.val = (valiantUFn Φ k).val ∧ c.val = (valiantUFn Φ k).val) ∨
          (r.val = (valiantCFn Φ k).val ∧ c.val = (valiantCFn Φ k).val) := by
      constructor
      · rintro ⟨hrc, k, hk, hu | hc⟩
        · exact ⟨k, hk, Or.inl ⟨hu, hrc ▸ hu⟩⟩
        · exact ⟨k, hk, Or.inr ⟨hc, hrc ▸ hc⟩⟩
      · rintro ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨h1.trans h2.symm, k, hk, Or.inl h1⟩
        · exact ⟨h1.trans h2.symm, k, hk, Or.inr h1⟩
    by_cases hpin : r.val = c.val ∧ ∃ k < 3 * Φ.length,
        r.val = (valiantUFn Φ k).val ∨ r.val = (valiantCFn Φ k).val
    · have h1 : (decide (r.val = c.val) &&
          decide (∃ k < 3 * Φ.length, r.val = (valiantUFn Φ k).val ∨ r.val = (valiantCFn Φ k).val)) = true := by
        rw [decide_eq_true hpin.1, decide_eq_true hpin.2]; rfl
      rw [h1, ite_eq_left (hpin_iff.mp hpin)]; rfl
    · have h1 : (decide (r.val = c.val) &&
          decide (∃ k < 3 * Φ.length, r.val = (valiantUFn Φ k).val ∨ r.val = (valiantCFn Φ k).val)) = false := by
        by_contra htr
        have ht := Bool.eq_true_of_not_eq_false htr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact hpin ht
      rw [h1, ite_eq_right (fun h => hpin (hpin_iff.mpr h))]
      exact valBaseMatEntry_eq Φ ⟨r.val, hrB⟩ ⟨c.val, hcB⟩
  · have hlt : (c.val - valiantBaseDim n Φ.length) / 4 < 3 * Φ.length := by
      have := c.isLt; omega
    simp only [hrB, hcB, decide_true, decide_false, ↓reduceDIte, boolToVal]
    rw [valNatSub_nat, valNatDivMod_nat _ (by decide : 0 < 4), valFst_cons, valSnd_cons,
      valUFn_eq hn Φ _ hlt, valCFn_eq Φ _ hlt, valNatEq_nat, valNatEq_nat, valNatEq_nat,
      ← natToVal_zero, valNatEq_nat, valAnd_bool, valAnd_bool, valOr_bool]
    by_cases hcond : (r.val = (valiantUFn Φ ((c.val - valiantBaseDim n Φ.length) / 4)).val ∧
        (c.val - valiantBaseDim n Φ.length) % 4 = 3) ∨
        (r.val = (valiantCFn Φ ((c.val - valiantBaseDim n Φ.length) / 4)).val ∧
        (c.val - valiantBaseDim n Φ.length) % 4 = 0)
    · have ht : ((decide (r.val = (valiantUFn Φ ((c.val - valiantBaseDim n Φ.length) / 4)).val) &&
          decide ((c.val - valiantBaseDim n Φ.length) % 4 = 3)) ||
          (decide (r.val = (valiantCFn Φ ((c.val - valiantBaseDim n Φ.length) / 4)).val) &&
          decide ((c.val - valiantBaseDim n Φ.length) % 4 = 0))) = true := by
        simp [hcond]
      rw [ht, ite_eq_left hcond]; rfl
    · have hf : ((decide (r.val = (valiantUFn Φ ((c.val - valiantBaseDim n Φ.length) / 4)).val) &&
          decide ((c.val - valiantBaseDim n Φ.length) % 4 = 3)) ||
          (decide (r.val = (valiantCFn Φ ((c.val - valiantBaseDim n Φ.length) / 4)).val) &&
          decide ((c.val - valiantBaseDim n Φ.length) % 4 = 0))) = false := by
        by_contra htr
        have := Bool.eq_true_of_not_eq_false htr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
        exact hcond this
      rw [hf, ite_eq_right hcond]; rfl
  · have hlt : (r.val - valiantBaseDim n Φ.length) / 4 < 3 * Φ.length := by
      have := r.isLt; omega
    simp only [hrB, hcB, decide_true, decide_false, ↓reduceDIte, boolToVal]
    rw [valNatSub_nat, valNatDivMod_nat _ (by decide : 0 < 4), valFst_cons, valSnd_cons,
      valUFn_eq hn Φ _ hlt, valCFn_eq Φ _ hlt, ← natToVal_zero, valNatEq_nat, valNatEq_nat,
      valNatEq_nat, valNatEq_nat, valAnd_bool, valAnd_bool, valOr_bool]
    by_cases hcond : ((r.val - valiantBaseDim n Φ.length) % 4 = 0 ∧
        c.val = (valiantUFn Φ ((r.val - valiantBaseDim n Φ.length) / 4)).val) ∨
        ((r.val - valiantBaseDim n Φ.length) % 4 = 3 ∧
        c.val = (valiantCFn Φ ((r.val - valiantBaseDim n Φ.length) / 4)).val)
    · have ht : ((decide ((r.val - valiantBaseDim n Φ.length) % 4 = 0) &&
          decide (c.val = (valiantUFn Φ ((r.val - valiantBaseDim n Φ.length) / 4)).val)) ||
          (decide ((r.val - valiantBaseDim n Φ.length) % 4 = 3) &&
          decide (c.val = (valiantCFn Φ ((r.val - valiantBaseDim n Φ.length) / 4)).val))) = true := by
        simp [hcond]
      rw [ht, ite_eq_left hcond]; rfl
    · have hf : ((decide ((r.val - valiantBaseDim n Φ.length) % 4 = 0) &&
          decide (c.val = (valiantUFn Φ ((r.val - valiantBaseDim n Φ.length) / 4)).val)) ||
          (decide ((r.val - valiantBaseDim n Φ.length) % 4 = 3) &&
          decide (c.val = (valiantCFn Φ ((r.val - valiantBaseDim n Φ.length) / 4)).val))) = false := by
        by_contra htr
        have := Bool.eq_true_of_not_eq_false htr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
        exact hcond this
      rw [hf, ite_eq_right hcond]; rfl
  · simp only [hrB, hcB, decide_false, ↓reduceDIte, boolToVal]
    rw [valNatSub_nat, valNatSub_nat, valNatDivMod_nat _ (by decide : 0 < 4),
      valNatDivMod_nat _ (by decide : 0 < 4), valFst_cons, valSnd_cons, valFst_cons, valSnd_cons,
      valNatEq_nat]
    by_cases heq : (r.val - valiantBaseDim n Φ.length) / 4 = (c.val - valiantBaseDim n Φ.length) / 4
    · simp only [heq, decide_true, boolToVal, ↓reduceIte]
      exact valXorP4_eq ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩
    · simp only [heq, decide_false, boolToVal, ↓reduceIte]

private theorem vp_valValiantEntry :
    ValPolyComp (fun a => valValiantEntry (valFst a) (valFst (valSnd a)) (valFst (valSnd (valSnd a)))
      (valFst (valSnd (valSnd (valSnd a)))) (valSnd (valSnd (valSnd (valSnd a))))) := by
  let c0 := intToVal 0
  let c1 := intToVal 1
  have hn := vp_fst
  have hm := vp_p2
  have hphi := vp_p3
  have hr := vp_p4
  have hc := vp_t4
  have hB0 := vp_map2 vp_valValiantBaseDim hn hm
  have hrB := vp_map2 vp_valNatLt hr hB0
  have hcB := vp_map2 vp_valNatLt hc hB0
  have hBase := vp_comp vp_valBaseMatEntry (vp_pair hn (vp_pair hm (vp_pair hr hc)))
  have hPin := vp_comp vp_valIsPinnedDiag (vp_pair hn (vp_pair hm (vp_pair hphi hr)))
  have bTT := vp_ite (valAndB_vp (vp_map2 vp_valNatEq hr hc) hPin) (vp_const c0) hBase
  have hdC := vp_map2 vp_valNatSub hc hB0
  have hdmC := vp_map2 vp_valNatDivMod hdC (vp_const (natToVal 4))
  have hkC := vp_fstOf hdmC
  have hremC := vp_sndOf hdmC
  have huC := vp_map3 vp_valUFn hm hphi hkC
  have hcC := vp_map3 vp_valCFn hn hm hkC
  have bTF := vp_ite
    (valOrB_vp (valAndB_vp (vp_map2 vp_valNatEq hr huC) (vp_map2 vp_valNatEq hremC (vp_const (natToVal 3))))
      (valAndB_vp (vp_map2 vp_valNatEq hr hcC) (vp_map2 vp_valNatEq hremC (vp_const .nil))))
    (vp_const c1) (vp_const c0)
  have hdR := vp_map2 vp_valNatSub hr hB0
  have hdmR := vp_map2 vp_valNatDivMod hdR (vp_const (natToVal 4))
  have hkR := vp_fstOf hdmR
  have hremR := vp_sndOf hdmR
  have huR := vp_map3 vp_valUFn hm hphi hkR
  have hcR := vp_map3 vp_valCFn hn hm hkR
  have bFT := vp_ite
    (valOrB_vp (valAndB_vp (vp_map2 vp_valNatEq hremR (vp_const .nil)) (vp_map2 vp_valNatEq hc huR))
      (valAndB_vp (vp_map2 vp_valNatEq hremR (vp_const (natToVal 3))) (vp_map2 vp_valNatEq hc hcR)))
    (vp_const c1) (vp_const c0)
  have bFF := vp_ite (vp_map2 vp_valNatEq (vp_fstOf hdmR) (vp_fstOf hdmC))
    (vp_map2 vp_valXorP4 (vp_sndOf hdmR) (vp_sndOf hdmC)) (vp_const c0)
  have ball := vp_ite hrB (vp_ite hcB bTT bTF) (vp_ite hcB bFT bFF)
  refine valPolyComp_congr (fun a => ?_) ball
  dsimp only [valValiantEntry]
  simp only [valFst_cons, valSnd_cons]
  cases valNatLt (.cons (valFst (valSnd (valSnd (valSnd a))))
      (valValiantBaseDim (valFst a) (valFst (valSnd a)))) with
  | cons _ _ =>
      dsimp only
      cases valNatLt (.cons (valSnd (valSnd (valSnd (valSnd a))))
          (valValiantBaseDim (valFst a) (valFst (valSnd a)))) with
      | cons _ _ => dsimp only; cases valAnd _ <;> rfl
      | nil => dsimp only; cases valOr _ <;> rfl
  | nil =>
      dsimp only
      cases valNatLt (.cons (valSnd (valSnd (valSnd (valSnd a))))
          (valValiantBaseDim (valFst a) (valFst (valSnd a)))) with
      | cons _ _ => dsimp only; cases valOr _ <;> rfl
      | nil => dsimp only; cases valNatEq _ <;> rfl

private def valiantVarModStep (a : Val) : Val :=
  let acc := valFst (valSnd a)
  let ctx := valSnd (valSnd a)
  let idx := valFst acc
  let revOut := valSnd acc
  let BU := valFst ctx
  let NVal := valFst (valSnd ctx)
  let nVal := valFst (valSnd (valSnd ctx))
  let mVal := valFst (valSnd (valSnd (valSnd ctx)))
  let phiVal := valSnd (valSnd (valSnd (valSnd ctx)))
  let dm := valNatDivMod idx NVal
  let r := valFst dm
  let c := valSnd dm
  let ent := valValiantEntry nVal mVal phiVal r c
  let modEnt := valIntToModPow2 BU (valPow2Nat BU) ent
  .cons (valNatAdd (.cons idx (natToVal 1))) (.cons modEnt revOut)

private theorem vp_valiantVarModStep : ValPolyComp valiantVarModStep := by
  have hacc := vp_p2
  have hctx := vp_t2
  have hidx := vp_fstOf hacc
  have hrev := vp_sndOf hacc
  have hBU := vp_fstOf hctx
  have htp := vp_comp vp_valPow2Nat hBU
  have hN := vp_fstOf (vp_sndOf hctx)
  have hn := vp_fstOf (vp_sndOf (vp_sndOf hctx))
  have hm := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf hctx)))
  have hphi := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hctx)))
  have hdm := vp_map2 vp_valNatDivMod hidx hN
  have hent := vp_comp vp_valValiantEntry
    (vp_pair hn (vp_pair hm (vp_pair hphi (vp_pair (vp_fstOf hdm) (vp_sndOf hdm)))))
  have hmod := vp_map3 vp_valIntToModPow2 hBU htp hent
  exact vp_pair (vp_map2 vp_valNatAdd hidx (vp_const (natToVal 1))) (vp_pair hmod hrev)

private theorem valSpineLen_valAppend (u v : Val) :
    valSpineLen (valAppend u v) = valSpineLen u + valSpineLen v := by
  induction u with
  | nil => rw [valAppend_nil_left, valSpineLen]; omega
  | cons _ _ _ ih => rw [valAppend_cons_left, valSpineLen, valSpineLen, ih]; omega

private theorem valUnaryMulConst_spine (c : Nat) (u : Val) :
    valSpineLen (valUnaryMulConst c u) = c * valSpineLen u := by
  induction c with
  | zero => simp [valUnaryMulConst, valSpineLen]
  | succ c ih =>
      dsimp only [valUnaryMulConst]
      rw [valSpineLen_valAppend, ih, Nat.succ_mul]
      omega

private theorem vp_valUnaryMulConst (c : Nat) : ValPolyComp (valUnaryMulConst c) := by
  induction c with
  | zero => exact vp_const .nil
  | succ _ ih => exact vp_map2 vp_valAppend vp_id ih

private def valValiantDimU (nU phiVal : Val) : Val :=
  let mU := valReplicateBy phiVal .nil
  let S_U := valAppend (valUnaryMulConst 6 mU)
    (.cons .nil (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil)))))
  let nM1_U := valAppend nU (valAppend mU (.cons .nil .nil))
  let B0_U := valUnaryMul S_U nM1_U
  valAppend B0_U (valUnaryMulConst 12 mU)

private theorem valValiantDimU_spine {n : Nat} (Φ : ThreeCNF n) :
    valSpineLen (valValiantDimU (unaryVal n) (listToVal clause3ToVal Φ)) =
      valiantDim n Φ.length := by
  dsimp only [valValiantDimU, valiantDim, valiantBaseDim, blockDim, trackLen]
  simp only [valSpineLen_valAppend, valUnaryMul_spine, valUnaryMulConst_spine,
    valReplicateBy_nil, valSpineLen_listToVal, valSpineLen_unaryVal, valSpineLen]
  have hs : ∀ K r, stageDim K r = K + 4 * r := fun K r => by
    induction r with | zero => rfl | succ t ht => dsimp [stageDim]; omega
  rw [hs]
  ring

private theorem vp_valValiantDimU : ValPolyComp (fun p => valValiantDimU (valFst p) (valSnd p)) := by
  have hmU := vp_map2 vp_valReplicateBy vp_snd (vp_const .nil)
  have hS_U := vp_map2 vp_valAppend (vp_comp (vp_valUnaryMulConst 6) hmU)
    (vp_const (.cons .nil (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil))))))
  have hnM1_U := vp_map2 vp_valAppend vp_fst (vp_map2 vp_valAppend hmU (vp_const (.cons .nil .nil)))
  have hB0_U := vp_map2 vp_valUnaryMul hS_U hnM1_U
  exact vp_map2 vp_valAppend hB0_U (vp_comp (vp_valUnaryMulConst 12) hmU)

/-- Compute Valiant's `N × N` flattened matrix `intToModNat (2 ^ B) (flatMat (valiantMatrix Φ) idx)`
pointwise in `ValPolyComp`, returning `listToVal natToVal (List.ofFn ...)`. -/
def valValiantVarMod (nU nVal phiVal : Val) : Val :=
  let mVal := valListLen phiVal
  let N_U := valValiantDimU nU phiVal
  let NVal := valListLen N_U
  let N2_U := valUnaryMul N_U N_U
  let BU := valAppend N2_U (valAppend (valUnaryMulConst 2 N_U) (.cons .nil .nil))
  let ctx := .cons BU (.cons NVal (.cons nVal (.cons mVal phiVal)))
  valRev (valSnd (valFoldAux valiantVarModStep N2_U (.cons .nil .nil) ctx))

/-- `valValiantVarMod` produces the exact flattened modular Valiant matrix for `Φ : ThreeCNF n` (`0 < n`). -/
theorem valValiantVarMod_eq {n : Nat} (hn : 0 < n) (Φ : ThreeCNF n) :
    let N := valiantDim n Φ.length
    let M := 2 ^ (N * N + 2 * N + 1)
    let varMod : Fin (N * N) → Nat := fun idx => intToModNat M (flatMat (valiantMatrix Φ) idx)
    valValiantVarMod (unaryVal n) (natToVal n) (listToVal clause3ToVal Φ) =
      listToVal natToVal (List.ofFn varMod) := by
  intro N M varMod
  let phiVal := listToVal clause3ToVal Φ
  let N_U := valValiantDimU (unaryVal n) phiVal
  let N2_U := valUnaryMul N_U N_U
  let BU := valAppend N2_U (valAppend (valUnaryMulConst 2 N_U) (.cons .nil .nil))
  have hNU_sp : valSpineLen N_U = N := valValiantDimU_spine Φ
  have hNVal : valListLen N_U = natToVal N := by rw [valListLen_eq, hNU_sp]
  have hN2_sp : valSpineLen N2_U = N * N := by
    dsimp only [N2_U]; rw [valUnaryMul_spine, hNU_sp]
  have hBU_sp : valSpineLen BU = N * N + 2 * N + 1 := by
    dsimp only [BU]; rw [valSpineLen_valAppend, hN2_sp, valSpineLen_valAppend,
      valUnaryMulConst_spine, hNU_sp]
    simp [valSpineLen]; omega
  have htwoPow : valPow2Nat BU = natToVal M := by
    rw [← valPow2Nat_unary (N * N + 2 * N + 1)]
    dsimp only [valPow2Nat]
    rw [valReplicateBy_nil, valReplicateBy_nil, hBU_sp, valSpineLen_unaryVal]
  have hfold_un : ∀ (u acc ctx : Val),
      valFoldAux valiantVarModStep u acc ctx =
        valFoldAux valiantVarModStep (unaryVal (valSpineLen u)) acc ctx := by
    intro u; induction u with
    | nil => intro _ _; rfl
    | cons hd t _ iht =>
        intro acc ctx
        have hstep : valiantVarModStep (.cons hd (.cons acc ctx)) =
            valiantVarModStep (.cons .nil (.cons acc ctx)) := rfl
        rw [show valFoldAux valiantVarModStep (.cons hd t) acc ctx =
            valFoldAux valiantVarModStep t (valiantVarModStep (.cons hd (.cons acc ctx))) ctx from rfl]
        rw [hstep, iht]
        simp only [valSpineLen, Nat.add_comm 1 (valSpineLen t), unaryVal, valFoldAux]
  let ctx := Val.cons BU (.cons (natToVal N) (.cons (natToVal n) (.cons (natToVal Φ.length) phiVal)))
  let entry : Nat → Nat := fun q =>
    if hq : q < N * N then intToModNat M (flatMat (valiantMatrix Φ) ⟨q, hq⟩) else 0
  have hloop : ∀ (k len : Nat) (revOut : List Nat), k + len ≤ N * N →
      valFoldAux valiantVarModStep (unaryVal k)
          (.cons (natToVal len) (listToVal natToVal revOut)) ctx =
        .cons (natToVal (len + k))
          (listToVal natToVal (((List.range k).map fun t => entry (len + t)).reverse ++ revOut)) := by
    intro k; induction k with
    | zero =>
        intro len revOut _
        simp [unaryVal, valFoldAux]
    | succ k ih =>
        intro len revOut hle
        have hlt : len < N * N := by omega
        have hN_pos : 0 < N := one_le_valiantDim n Φ.length
        let idxFin : Fin (N * N) := ⟨len, hlt⟩
        have hr_lt : len / N < N := Nat.div_lt_of_lt_mul hlt
        have hc_lt : len % N < N := Nat.mod_lt len hN_pos
        have hstep_eq : valiantVarModStep (.cons .nil
            (.cons (.cons (natToVal len) (listToVal natToVal revOut)) ctx)) =
            .cons (natToVal (len + 1))
              (listToVal natToVal (entry len :: revOut)) := by
          dsimp only [valiantVarModStep, ctx, valFst_cons, valSnd_cons]
          rw [valNatAdd_nat, valNatDivMod_nat len hN_pos, valFst_cons, valSnd_cons, htwoPow]
          have hent : valValiantEntry (natToVal n) (natToVal Φ.length) phiVal
              (natToVal (len / N)) (natToVal (len % N)) =
              intToVal (flatMat (valiantMatrix Φ) idxFin) :=
            valValiantEntry_eq hn Φ ⟨len / N, hr_lt⟩ ⟨len % N, hc_lt⟩
          rw [hent]
          have hmod : valIntToModPow2 BU (natToVal M) (intToVal (flatMat (valiantMatrix Φ) idxFin)) =
              natToVal (intToModNat M (flatMat (valiantMatrix Φ) idxFin)) := by
            have htk_eq : ∀ z : ℤ, valTakeBy BU (valToBits (valSnd (intToVal z))) =
                valTakeBy (unaryVal (N * N + 2 * N + 1)) (valToBits (valSnd (intToVal z))) := fun z => by
              dsimp only [intToVal, valSnd]
              rw [valToBits_nat]
              change valTakeBy BU (wordToVal (natBits z.natAbs)) =
                valTakeBy (unaryVal (N * N + 2 * N + 1)) (wordToVal (natBits z.natAbs))
              rw [valTakeBy_word, valTakeBy_word, hBU_sp, valSpineLen_unaryVal]
            have h1 : valIntToModPow2 BU (natToVal M) (intToVal (flatMat (valiantMatrix Φ) idxFin)) =
                valIntToModPow2 (unaryVal (N * N + 2 * N + 1)) (natToVal M)
                  (intToVal (flatMat (valiantMatrix Φ) idxFin)) := by
              dsimp only [valIntToModPow2, valNatModPow2]
              rw [htk_eq]
            rw [h1]
            exact valIntToModPow2_spec (N * N + 2 * N + 1) _
          rw [hmod]
          have hentry_len : entry len = intToModNat M (flatMat (valiantMatrix Φ) idxFin) :=
            dite_eq_left hlt
          rw [hentry_len]
          rfl
        change valFoldAux valiantVarModStep (unaryVal k)
            (valiantVarModStep (.cons .nil (.cons (.cons (natToVal len) (listToVal natToVal revOut)) ctx))) ctx = _
        rw [hstep_eq, ih (len + 1) _ (by omega), show len + 1 + k = len + (k + 1) by omega]
        refine congrArg (fun l : List Nat => Val.cons (natToVal (len + (k + 1))) (listToVal natToVal l)) ?_
        rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        have hmap_eq2 : (List.range k).map (fun t => entry (len + 1 + t)) =
            ((List.range k).map Nat.succ).map fun x => entry (len + x) := by
          rw [List.map_map]
          apply List.map_congr_left; intro t _
          dsimp only [Function.comp_def]
          congr 1; omega
        rw [hmap_eq2]
        rfl
  dsimp only [valValiantVarMod]
  rw [valListLen_list]
  change valRev (valSnd (valFoldAux valiantVarModStep N2_U (.cons .nil .nil)
    (.cons BU (.cons (valListLen N_U) (.cons (natToVal n) (.cons (natToVal Φ.length) phiVal)))))) = _
  rw [hNVal, hfold_un, hN2_sp,
    show (.cons .nil .nil : Val) = .cons (natToVal 0) (listToVal natToVal []) by simp [natToVal_zero, listToVal]]
  have h0 := hloop (N * N) 0 [] (by omega)
  change valRev (valSnd (valFoldAux valiantVarModStep (unaryVal (N * N))
    (.cons (natToVal 0) (listToVal natToVal [])) ctx)) = _
  rw [h0, valSnd_cons, valRev_list, List.append_nil, List.reverse_reverse]
  congr 1
  apply List.ext_getElem
  · simp [List.length_ofFn]
  · intro i hi1 _
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, Nat.zero_add]
    have hi_lt : i < N * N := by simp at hi1; exact hi1
    exact dite_eq_left hi_lt

private theorem encSize_valIntToModPow2_pow_le (u zVal : Val) :
    encSize (valIntToModPow2 u (valPow2Nat u) zVal) ≤ 4 * encSize u + 9 := by
  have htp := valPow2Nat_bits_and_len u
  have him := valIntToModPow2_bits_and_len u (valPow2Nat u) zVal htp.2
  have he := encSize_of_valIsBits him.1
  have hsp := valSpineLen_le_encSize u
  omega

private theorem valFoldBound_varMod (ctx : Val) (S : Nat) :
    ∀ (u st : Val) (M : Nat),
      encSize (valFst st) ≤ S →
      4 * (valSpineLen (valFst st) + 2 * valSpineLen u) + 9 ≤ S →
      encSize (valFst st) + encSize (valSnd st) +
        (S + 8 * encSize ctx + 24) * (valSpineLen u + 1) + 16 ≤ M →
      valFoldBound valiantVarModStep u st ctx M := by
  intro u; induction u with
  | nil =>
      intro st M _ _ hM
      have hst : encSize st ≤ encSize (valFst st) + encSize (valSnd st) + 1 := by
        cases st with | nil => simp [valFst, valSnd, encSize] | cons a b => simp [valFst, valSnd, encSize]; omega
      simp only [valFoldBound]; omega
  | cons x tl _ iht =>
      intro st M hS_st hS_sp hM
      have hst : encSize st ≤ encSize (valFst st) + encSize (valSnd st) + 1 := by
        cases st with | nil => simp [valFst, valSnd, encSize] | cons a b => simp [valFst, valSnd, encSize]; omega
      have hcur : encSize st ≤ M := by omega
      refine ⟨hcur, ?_⟩
      let idx := valFst st
      let revOut := valSnd st
      have hadd := valNatAdd_bits_and_len idx (natToVal 1)
      have h1_len : valSpineLen (natToVal 1) = 1 := by
        have hb : natBits 1 = [true] := by rw [natBits_pos (by decide)]; simp [natBits_zero]
        simp [natToVal, hb, wordToVal, valSpineLen]
      rw [h1_len] at hadd
      have hmx : max (valSpineLen idx) 1 ≤ valSpineLen idx + 1 := Nat.max_le.mpr ⟨by omega, by omega⟩
      have hidx_len : valSpineLen (valNatAdd (.cons idx (natToVal 1))) ≤ valSpineLen idx + 2 := by omega
      have hidx_sz : encSize (valNatAdd (.cons idx (natToVal 1))) ≤ 4 * valSpineLen idx + 9 := by
        have := encSize_of_valIsBits hadd.1; omega
      have hmod_sz := encSize_valIntToModPow2_pow_le (valFst ctx)
        (valValiantEntry (valFst (valSnd (valSnd ctx)))
          (valFst (valSnd (valSnd (valSnd ctx))))
          (valSnd (valSnd (valSnd (valSnd ctx))))
          (valFst (valNatDivMod idx (valFst (valSnd ctx))))
          (valSnd (valNatDivMod idx (valFst (valSnd ctx)))))
      have hBU_ctx : encSize (valFst ctx) ≤ encSize ctx := by
        cases ctx with | nil => simp [valFst, encSize] | cons a b => simp [valFst, encSize]; omega
      let st' := valiantVarModStep (.cons x (.cons st ctx))
      have hst'_vals : valFst st' = valNatAdd (.cons idx (natToVal 1)) ∧
          valSnd st' = .cons (valIntToModPow2 (valFst ctx) (valPow2Nat (valFst ctx))
            (valValiantEntry (valFst (valSnd (valSnd ctx)))
              (valFst (valSnd (valSnd (valSnd ctx))))
              (valSnd (valSnd (valSnd (valSnd ctx))))
              (valFst (valNatDivMod idx (valFst (valSnd ctx))))
              (valSnd (valNatDivMod idx (valFst (valSnd ctx)))))) revOut := ⟨rfl, rfl⟩
      have hsp_cons : valSpineLen (.cons x tl) = 1 + valSpineLen tl := rfl
      have hS_st' : encSize (valFst st') ≤ S := by
        rw [hst'_vals.1]; dsimp only [idx] at hidx_sz ⊢; simp only [valSpineLen] at hS_sp; omega
      have hS_sp' : 4 * (valSpineLen (valFst st') + 2 * valSpineLen tl) + 9 ≤ S := by
        rw [hst'_vals.1]; dsimp only [idx] at hidx_len ⊢; rw [hsp_cons] at hS_sp; omega
      apply iht st' M hS_st' hS_sp'
      rw [hst'_vals.2]
      have hsnd_sz : encSize (.cons (valIntToModPow2 (valFst ctx) (valPow2Nat (valFst ctx))
          (valValiantEntry (valFst (valSnd (valSnd ctx)))
            (valFst (valSnd (valSnd (valSnd ctx))))
            (valSnd (valSnd (valSnd (valSnd ctx))))
            (valFst (valNatDivMod idx (valFst (valSnd ctx))))
            (valSnd (valNatDivMod idx (valFst (valSnd ctx)))))) revOut) ≤
          1 + (4 * encSize ctx + 9) + encSize (valSnd st) := by
        dsimp only [revOut]; simp only [encSize]; omega
      rw [hsp_cons] at hM
      have hring : (S + 8 * encSize ctx + 24) * (1 + valSpineLen tl + 1) =
          (S + 8 * encSize ctx + 24) * (valSpineLen tl + 1) + (S + 8 * encSize ctx + 24) := by ring
      omega

/-- `valValiantVarMod` is `ValPolyComp` on triples `.cons nU (.cons nVal phiVal)`. -/
theorem vp_valValiantVarMod :
    ValPolyComp (fun a => valValiantVarMod (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hnU := vp_fst
  have hnVal := vp_p2
  have hphi := vp_t2
  have hmVal := vp_comp vp_valListLen hphi
  have hNU := vp_map2 vp_valValiantDimU hnU hphi
  have hNVal := vp_comp vp_valListLen hNU
  have hN2U := vp_map2 vp_valUnaryMul hNU hNU
  have hBU := vp_map2 vp_valAppend hN2U (vp_map2 vp_valAppend (vp_comp (vp_valUnaryMulConst 2) hNU)
    (vp_const (.cons .nil .nil)))
  have hctx := vp_pair hBU (vp_pair hNVal (vp_pair hnVal (vp_pair hmVal hphi)))
  have hfold := vp_fold vp_valiantVarModStep
    ⟨128, 2, by decide, fun x ac ct => by
      let S := 5 * encSize (valFst ac) + 8 * encSize x + 9
      apply valFoldBound_varMod ct S x ac _
        (by have := valSpineLen_le_encSize (valFst ac); dsimp only [S]; omega)
        (by
          have := valSpineLen_le_encSize (valFst ac)
          have := valSpineLen_le_encSize x
          dsimp only [S]; omega)
      let N := encSize (Val.cons x (Val.cons ac ct))
      have hx : encSize x ≤ N := by dsimp only [N, encSize]; omega
      have ha : encSize ac ≤ N := by dsimp only [N, encSize]; omega
      have hc : encSize ct ≤ N := by dsimp only [N, encSize]; omega
      have hfa : encSize (valFst ac) ≤ N := by
        have : encSize (valFst ac) ≤ encSize ac := by
          cases ac with | nil => simp [valFst, encSize] | cons u v => simp [valFst, encSize]; omega
        omega
      have hsa : encSize (valSnd ac) ≤ N := by
        have : encSize (valSnd ac) ≤ encSize ac := by
          cases ac with | nil => simp [valSnd, encSize] | cons u v => simp [valSnd, encSize]
        omega
      have hN5 : 5 ≤ N := by
        dsimp only [N, encSize]; have := encSize_pos x; have := encSize_pos ac; have := encSize_pos ct; omega
      have hsp : valSpineLen x + 1 ≤ N := by
        have := valSpineLen_le_encSize x; dsimp only [N, encSize] at *; omega
      have hSN : S ≤ 15 * N := by dsimp only [S]; omega
      change encSize (valFst ac) + encSize (valSnd ac) +
          (S + 8 * encSize ct + 24) * (valSpineLen x + 1) + 16 ≤ 128 * N ^ 2
      nlinarith⟩
    hN2U (vp_const (.cons .nil .nil)) hctx
  exact vp_comp vp_valRev (vp_sndOf hfold)

end PointwiseValiantMatrix

/-! ## Section 3: Algebraic Self-Reduction Residuals, Modular Circuit Evaluation, and `PIT` Certificate Checking -/

section ValPermDiffAndVerifier

/-- Total `Val` decoder matching `OptimalProofSystems.unpackPairProof`: returns `.nil` (`none`)
or `.cons .nil (.cons (wordToVal x) (wordToVal π))` (`some (x, π)`). -/
def valUnpackPairProof (z : Val) : Val :=
  match valParseUnary z with
  | .nil => .nil
  | .cons _ p =>
      let nU := valFst p
      let rest := valSnd p
      match valNatLe (.cons (valListLen nU) (valListLen rest)) with
      | .nil => .nil
      | .cons _ _ => .cons .nil (.cons (valTakeBy nU rest) (valDropBy nU rest))

/-- `valUnpackPairProof (wordToVal z)` agrees exactly with `unpackPairProof z`. -/
theorem valUnpackPairProof_word (z : SATCertificate.Word) :
    valUnpackPairProof (wordToVal z) =
      optToVal (fun p : SATCertificate.Word × SATCertificate.Word =>
        .cons (wordToVal p.1) (wordToVal p.2))
        (OptimalProofSystems.unpackPairProof z) := by
  dsimp only [valUnpackPairProof, OptimalProofSystems.unpackPairProof]
  rw [valParseUnary_word]
  cases hpu : parseUnary z with
  | none => simp [optToVal]
  | some p =>
      rcases p with ⟨n, rest⟩
      dsimp only [optToVal, valFst, valSnd, Bind.bind, Option.bind]
      rw [valListLen_eq, valSpineLen_unaryVal, valListLen_word, valNatLe_nat]
      by_cases hle : n ≤ rest.length
      · simp only [hle, decide_true, boolToVal, ↓reduceIte]
        rw [valTakeBy_word, valDropBy_word, valSpineLen_unaryVal]
      · simp [hle, boolToVal]

/-- `valUnpackPairProof` is `ValPolyComp`. -/
theorem vp_valUnpackPairProof : ValPolyComp valUnpackPairProof := by
  have hTail : ValPolyComp (fun a =>
      let nU := valFst (valFst a)
      let rest := valSnd (valFst a)
      match valNatLe (.cons (valListLen nU) (valListLen rest)) with
      | .nil => .nil
      | .cons _ _ => .cons .nil (.cons (valTakeBy nU rest) (valDropBy nU rest))) :=
    vp_ite (vp_map2 vp_valNatLe (vp_comp vp_valListLen (vp_fstOf vp_fst))
        (vp_comp vp_valListLen (vp_sndOf vp_fst)))
      (vp_pair (vp_const .nil)
        (vp_pair (vp_map2 vp_valTakeBy (vp_fstOf vp_fst) (vp_sndOf vp_fst))
          (vp_map2 vp_valDropBy (vp_fstOf vp_fst) (vp_sndOf vp_fst))))
      (vp_const .nil)
  exact (vp_opt_bind vp_valParseUnary hTail : ValPolyComp valUnpackPairProof)

/-- Encoding size upper bound for `natToVal 1`. -/
theorem encSize_natToVal_one_le : encSize (natToVal 1) ≤ 9 := by
  have hb : natBits 1 = [true] := by rw [natBits_pos (by decide)]; simp [natBits_zero]
  simp [natToVal, hb, wordToVal, boolToVal, encSize]

/-- Spine length of `natToVal 1`. -/
theorem valSpineLen_natToVal_one_eq : valSpineLen (natToVal 1) = 1 := by
  have hb : natBits 1 = [true] := by rw [natBits_pos (by decide)]; simp [natBits_zero]
  simp [natToVal, hb, wordToVal, valSpineLen]

private def valRemapWire (off idx w : Val) : Val :=
  match valNatLt (.cons w idx) with
  | .cons _ _ => valNatAdd (.cons off w)
  | .nil => .nil

private theorem valRemapWire_nat (off idx w : Nat) :
    valRemapWire (natToVal off) (natToVal idx) (natToVal w) =
      natToVal (remapWireAt off idx w) := by
  dsimp only [valRemapWire, remapWireAt]
  rw [valNatLt_nat]
  by_cases h : w < idx
  · simp only [h, decide_true, boolToVal, ↓reduceIte, valNatAdd_nat]
  · simp [h, boolToVal, natToVal_zero]

private theorem vp_valRemapWire :
    ValPolyComp (fun a => valRemapWire (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  refine valPolyComp_congr (fun a => ?_)
    (vp_ite (vp_map2 vp_valNatLt vp_t2 vp_p2) (vp_map2 vp_valNatAdd vp_fst vp_t2) (vp_const .nil))
  dsimp only [valRemapWire]
  cases valNatLt (.cons (valSnd (valSnd a)) (valFst (valSnd a))) <;> rfl

private def valMinorEntryIdx (kVal jVal vVal : Val) : Val :=
  let dm := valNatDivMod vVal kVal
  let r1 := valNatAdd (.cons (valFst dm) (natToVal 1))
  let c0 := valSnd dm
  let c1 := match valNatLt (.cons c0 jVal) with
    | .cons _ _ => c0
    | .nil => valNatAdd (.cons c0 (natToVal 1))
  let k1 := valNatAdd (.cons kVal (natToVal 1))
  valNatAdd (.cons (valNatMul (.cons k1 r1)) c1)

private theorem valMinorEntryIdx_nat {k : Nat} (hk : 1 ≤ k) (j : Fin (k + 1)) (v : Fin (k * k)) :
    valMinorEntryIdx (natToVal k) (natToVal j.val) (natToVal v.val) =
      natToVal (minorEntryIdx k j v).val := by
  dsimp only [valMinorEntryIdx, minorEntryIdx, matEntryIdx, matRow, matCol, Fin.succAbove]
  rw [valNatDivMod_nat v.val hk, valFst_cons, valSnd_cons, valNatAdd_nat, valNatLt_nat]
  by_cases hc : v.val % k < j.val
  · have hlt : (⟨v.val % k, Nat.mod_lt v.val hk⟩ : Fin k).castSucc < j := hc
    simp only [hc, decide_true, boolToVal, hlt, ↓reduceIte, valNatAdd_nat, valNatMul_nat]
    dsimp only [Fin.val_succ, Fin.val_castSucc]; congr 1; ring
  · have hnl : ¬ (⟨v.val % k, Nat.mod_lt v.val hk⟩ : Fin k).castSucc < j := hc
    simp only [hc, decide_false, boolToVal, hnl, ↓reduceIte, valNatAdd_nat, valNatMul_nat]
    dsimp only [Fin.val_succ]; congr 1; ring

private theorem vp_valMinorEntryIdx :
    ValPolyComp (fun a => valMinorEntryIdx (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hdm := vp_map2 vp_valNatDivMod vp_t2 vp_fst
  have hr1 := vp_map2 vp_valNatAdd (vp_fstOf hdm) (vp_const (natToVal 1))
  have hc0 := vp_sndOf hdm
  have hc1 := vp_ite (vp_map2 vp_valNatLt hc0 vp_p2) hc0
    (vp_map2 vp_valNatAdd hc0 (vp_const (natToVal 1)))
  have hk1 := vp_map2 vp_valNatAdd vp_fst (vp_const (natToVal 1))
  refine valPolyComp_congr (fun a => ?_)
    (vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul hk1 hr1) hc1)
  dsimp only [valMinorEntryIdx]
  simp only [valFst_cons, valSnd_cons]
  cases valNatLt (.cons (valSnd (valNatDivMod (valSnd (valSnd a)) (valFst a)))
    (valFst (valSnd a))) <;> rfl

/-- Shift variable indices and remap wire indices inside a single encoded `AlgGate`. -/
def valShiftGate (g idx mode off kVal jVal : Val) : Val :=
  let tag := valFst g
  let pay := valSnd g
  match tag with
  | .nil => g
  | .cons _ t1 =>
      match t1 with
      | .nil =>
          let v' := match mode with
            | .nil => pay
            | .cons _ _ => valMinorEntryIdx kVal jVal pay
          .cons tag v'
      | .cons _ t2 =>
          match t2 with
          | .nil =>
              .cons tag (.cons (valRemapWire off idx (valFst pay))
                (valRemapWire off idx (valSnd pay)))
          | .cons _ _ =>
              .cons tag (.cons (valRemapWire off idx (valFst pay))
                (valRemapWire off idx (valSnd pay)))

/-- `valShiftGate` is `ValPolyComp`. -/
theorem vp_valShiftGate :
    ValPolyComp (fun a => valShiftGate (valFst a) (valFst (valSnd a)) (valFst (valSnd (valSnd a)))
      (valFst (valSnd (valSnd (valSnd a)))) (valFst (valSnd (valSnd (valSnd (valSnd a)))))
      (valSnd (valSnd (valSnd (valSnd (valSnd a)))))) := by
  have hg := vp_fst
  have hidx := vp_p2
  have hmode := vp_p3
  have hoff := vp_p4
  have hk := vp_fstOf vp_t4
  have hj := vp_sndOf vp_t4
  have htag := vp_fstOf hg
  have hpay := vp_sndOf hg
  have hVar := vp_pair htag
    (vp_ite hmode (vp_map3 vp_valMinorEntryIdx hk hj hpay) hpay)
  have hBin := vp_pair htag
    (vp_pair (vp_map3 vp_valRemapWire hoff hidx (vp_fstOf hpay))
      (vp_map3 vp_valRemapWire hoff hidx (vp_sndOf hpay)))
  have b1 := vp_ite (vp_sndOf htag) (vp_ite (vp_sndOf (vp_sndOf htag)) hBin hBin) hVar
  have ball := vp_ite htag b1 hg
  refine valPolyComp_congr (fun a => ?_) ball
  dsimp only [valShiftGate]
  simp only [valFst_cons, valSnd_cons]
  cases valFst (valFst a) with
  | nil => rfl
  | cons u1 t1 =>
      cases t1 with
      | nil => cases valFst (valSnd (valSnd a)) <;> rfl
      | cons u2 t2 => cases t2 <;> rfl

private theorem valShiftGate_eq_id {n : Nat} (g : AlgGate ℤ n) (off idx : Nat) :
    valShiftGate (algGateToVal g) (natToVal idx) .nil (natToVal off) .nil .nil =
      algGateToVal (match g with
        | .const c => .const c
        | .var v => .var v
        | .add i j => .add (remapWireAt off idx i) (remapWireAt off idx j)
        | .mul i j => .mul (remapWireAt off idx i) (remapWireAt off idx j)) := by
  cases g with
  | const c => rfl
  | var v => rfl
  | add i j =>
      dsimp only [valShiftGate, algGateToVal, valFst, valSnd]
      rw [valRemapWire_nat, valRemapWire_nat]
  | mul i j =>
      dsimp only [valShiftGate, algGateToVal, valFst, valSnd]
      rw [valRemapWire_nat, valRemapWire_nat]

private theorem valShiftGate_eq_minor {k : Nat} (hk : 1 ≤ k) (j : Fin (k + 1))
    (g : AlgGate ℤ (k * k)) (off idx : Nat) :
    valShiftGate (algGateToVal g) (natToVal idx) valTrue (natToVal off) (natToVal k) (natToVal j.val) =
      algGateToVal (match g with
        | .const c => .const c
        | .var v => .var (minorEntryIdx k j v)
        | .add i l => .add (remapWireAt off idx i) (remapWireAt off idx l)
        | .mul i l => .mul (remapWireAt off idx i) (remapWireAt off idx l)) := by
  cases g with
  | const c => rfl
  | var v =>
      dsimp only [valShiftGate, algGateToVal, valFst, valSnd, valTrue, boolToVal]
      rw [valMinorEntryIdx_nat hk j v]
  | add i l =>
      dsimp only [valShiftGate, algGateToVal, valFst, valSnd]
      rw [valRemapWire_nat, valRemapWire_nat]
  | mul i l =>
      dsimp only [valShiftGate, algGateToVal, valFst, valSnd]
      rw [valRemapWire_nat, valRemapWire_nat]

private def mapVarShiftRevStep (a : Val) : Val :=
  let g := valFst a
  let acc := valFst (valSnd a)
  let ctx := valSnd (valSnd a)
  let idx := valFst acc
  let rev := valSnd acc
  let mode := valFst ctx
  let off := valFst (valSnd ctx)
  let kVal := valFst (valSnd (valSnd ctx))
  let jVal := valSnd (valSnd (valSnd ctx))
  .cons (valNatAdd (.cons idx (natToVal 1))) (.cons (valShiftGate g idx mode off kVal jVal) rev)

private theorem vp_mapVarShiftRevStep : ValPolyComp mapVarShiftRevStep := by
  have hg := vp_fst
  have hacc := vp_p2
  have hctx := vp_t2
  have hidx := vp_fstOf hacc
  have hrev := vp_sndOf hacc
  have hmode := vp_fstOf hctx
  have hoff := vp_fstOf (vp_sndOf hctx)
  have hk := vp_fstOf (vp_sndOf (vp_sndOf hctx))
  have hj := vp_sndOf (vp_sndOf (vp_sndOf hctx))
  have hsg := vp_comp vp_valShiftGate
    (vp_pair hg (vp_pair hidx (vp_pair hmode (vp_pair hoff (vp_pair hk hj)))))
  exact vp_pair (vp_map2 vp_valNatAdd hidx (vp_const (natToVal 1))) (vp_pair hsg hrev)

/-- Reversed-accumulator gate list remapper for `mapVarShiftGates`. -/
def valMapVarShiftGatesRev (mode off kVal jVal gs revAcc : Val) : Val :=
  valSnd (valFoldAux mapVarShiftRevStep gs (.cons .nil revAcc)
    (.cons mode (.cons off (.cons kVal jVal))))

private theorem valFoldBound_mapVarShift (ctx : Val) (cg kg S : Nat) (_hcg : 1 ≤ cg)
    (hsg_sz : ∀ a : Val, encSize (valShiftGate (valFst a) (valFst (valSnd a)) (valFst (valSnd (valSnd a)))
      (valFst (valSnd (valSnd (valSnd a)))) (valFst (valSnd (valSnd (valSnd (valSnd a)))))
      (valSnd (valSnd (valSnd (valSnd (valSnd a)))))) ≤ cg * encSize a ^ kg) :
    ∀ (u st : Val) (M : Nat),
      encSize (valFst st) ≤ S →
      4 * (valSpineLen (valFst st) + 2 * valSpineLen u) + 9 ≤ S →
      encSize (valFst st) + encSize (valSnd st) +
        (cg * (encSize u + S + encSize ctx + 16) ^ kg + 4 * encSize u + S + 8) *
          (valSpineLen u + 1) + 8 ≤ M →
      valFoldBound mapVarShiftRevStep u st ctx M := by
  intro u; induction u with
  | nil =>
      intro st M _ _ hM
      have hst : encSize st ≤ encSize (valFst st) + encSize (valSnd st) + 1 := by
        cases st with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
      simp only [valFoldBound]; omega
  | cons h tl _ iht =>
      intro st M hS_st hS_sp hM
      have hst : encSize st ≤ encSize (valFst st) + encSize (valSnd st) + 1 := by
        cases st with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
      have hcur : encSize st ≤ M := by omega
      refine ⟨hcur, ?_⟩
      let idx := valFst st
      let rev := valSnd st
      have hadd := valNatAdd_bits_and_len idx (natToVal 1)
      rw [valSpineLen_natToVal_one_eq] at hadd
      have hmx : max (valSpineLen idx) 1 ≤ valSpineLen idx + 1 := Nat.max_le.mpr ⟨by omega, by omega⟩
      have hidx_len : valSpineLen (valNatAdd (.cons idx (natToVal 1))) ≤ valSpineLen idx + 2 := by omega
      have hidx_sz : encSize (valNatAdd (.cons idx (natToVal 1))) ≤ 4 * valSpineLen idx + 9 := by
        have := encSize_of_valIsBits hadd.1; omega
      have hsp_cons : valSpineLen (.cons h tl) = 1 + valSpineLen tl := rfl
      have hctx_parts : encSize (valFst ctx) + encSize (valFst (valSnd ctx)) +
          encSize (valFst (valSnd (valSnd ctx))) + encSize (valSnd (valSnd (valSnd ctx))) ≤
          encSize ctx + 4 := by
        cases ctx with
        | nil => simp [valFst, valSnd, encSize]
        | cons _ c1 =>
            cases c1 with
            | nil => simp [valFst, valSnd, encSize]; omega
            | cons _ c2 =>
                cases c2 with
                | nil => simp [valFst, valSnd, encSize]; omega
                | cons _ _ => simp [valFst, valSnd, encSize]; omega
      let arg := Val.cons h (.cons idx (.cons (valFst ctx) (.cons (valFst (valSnd ctx))
        (.cons (valFst (valSnd (valSnd ctx))) (valSnd (valSnd (valSnd ctx)))))))
      have hh_sz : encSize h ≤ encSize (.cons h tl) := by simp [encSize]; omega
      have harg_eq : encSize arg = 5 + encSize h + encSize idx + encSize (valFst ctx) +
          encSize (valFst (valSnd ctx)) + encSize (valFst (valSnd (valSnd ctx))) +
          encSize (valSnd (valSnd (valSnd ctx))) := by
        simp only [arg, encSize]; ring
      have harg_sz : encSize arg ≤ encSize (.cons h tl) + S + encSize ctx + 16 := by
        have : encSize idx ≤ S := hS_st
        omega
      have hsg_le : encSize (valShiftGate h idx (valFst ctx) (valFst (valSnd ctx))
          (valFst (valSnd (valSnd ctx))) (valSnd (valSnd (valSnd ctx)))) ≤
          cg * (encSize (.cons h tl) + S + encSize ctx + 16) ^ kg := by
        have h1 := hsg_sz arg
        dsimp only [arg, valFst_cons, valSnd_cons] at h1
        exact le_trans h1 (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left harg_sz kg))
      let st' := mapVarShiftRevStep (.cons h (.cons st ctx))
      have hst'_vals : valFst st' = valNatAdd (.cons idx (natToVal 1)) ∧
          valSnd st' = .cons (valShiftGate h idx (valFst ctx) (valFst (valSnd ctx))
            (valFst (valSnd (valSnd ctx))) (valSnd (valSnd (valSnd ctx)))) rev := ⟨rfl, rfl⟩
      have hS_st' : encSize (valFst st') ≤ S := by
        rw [hst'_vals.1]; dsimp only [idx] at hidx_sz ⊢; simp only [valSpineLen] at hS_sp; omega
      have hS_sp' : 4 * (valSpineLen (valFst st') + 2 * valSpineLen tl) + 9 ≤ S := by
        rw [hst'_vals.1]; dsimp only [idx] at hidx_len ⊢; rw [hsp_cons] at hS_sp; omega
      apply iht st' M hS_st' hS_sp'
      have htl_sz : encSize tl ≤ encSize (.cons h tl) := by simp [encSize]
      have hpow_mono : cg * (encSize tl + S + encSize ctx + 16) ^ kg ≤
          cg * (encSize (.cons h tl) + S + encSize ctx + 16) ^ kg :=
        Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) kg)
      set C1 := cg * (encSize tl + S + encSize ctx + 16) ^ kg + 4 * encSize tl + S + 8
      set C2 := cg * (encSize (.cons h tl) + S + encSize ctx + 16) ^ kg + 4 * encSize (.cons h tl) + S + 8
      have hC12 : C1 ≤ C2 := by dsimp only [C1, C2]; omega
      have hmul12 : C1 * (valSpineLen tl + 1) ≤ C2 * (valSpineLen tl + 1) :=
        Nat.mul_le_mul_right _ hC12
      rw [hsp_cons] at hM
      have hring : C2 * (1 + valSpineLen tl + 1) = C2 * (valSpineLen tl + 1) + C2 := by ring
      have hsnd_eq : encSize (valSnd st') = 1 + encSize (valShiftGate h idx (valFst ctx) (valFst (valSnd ctx))
          (valFst (valSnd (valSnd ctx))) (valSnd (valSnd (valSnd ctx)))) + encSize (valSnd st) := by
        rw [hst'_vals.2]; rfl
      have hsnd_sz : encSize (valSnd st') ≤
          1 + cg * (encSize (.cons h tl) + S + encSize ctx + 16) ^ kg + encSize (valSnd st) := by
        omega
      have hpos_cons : 1 ≤ encSize (.cons h tl) := encSize_pos _
      have hpos_fst : 1 ≤ encSize (valFst st) := encSize_pos _
      have hstep_comb : encSize (valFst st') + encSize (valSnd st') + C1 * (valSpineLen tl + 1) + 8 ≤
          encSize (valFst st) + encSize (valSnd st) + C2 * (1 + valSpineLen tl + 1) + 8 := by
        calc encSize (valFst st') + encSize (valSnd st') + C1 * (valSpineLen tl + 1) + 8
            ≤ S + (1 + cg * (encSize (.cons h tl) + S + encSize ctx + 16) ^ kg + encSize (valSnd st)) +
                C2 * (valSpineLen tl + 1) + 8 := by omega
          _ ≤ encSize (valFst st) + encSize (valSnd st) + C2 * (valSpineLen tl + 1) +
                (cg * (encSize (.cons h tl) + S + encSize ctx + 16) ^ kg + 4 * encSize (.cons h tl) + S + 8) + 8 := by
              omega
          _ = encSize (valFst st) + encSize (valSnd st) + C2 * (1 + valSpineLen tl + 1) + 8 := by
              rw [hring]; dsimp only [C2]; ring
      exact le_trans hstep_comb hM

/-- `valMapVarShiftGatesRev` is `ValPolyComp`. -/
theorem vp_valMapVarShiftGatesRev :
    ValPolyComp (fun a => valMapVarShiftGatesRev (valFst a) (valFst (valSnd a))
      (valFst (valSnd (valSnd a))) (valFst (valSnd (valSnd (valSnd a))))
      (valFst (valSnd (valSnd (valSnd (valSnd a)))))
      (valSnd (valSnd (valSnd (valSnd (valSnd a)))))) := by
  obtain ⟨cg, kg, hcg, hsg_sz⟩ := valPolyComp_size_le vp_valShiftGate
  have hfold := vp_fold vp_mapVarShiftRevStep
    ⟨cg * 32 ^ kg + 64, kg + 2, by nlinarith [Nat.one_le_pow kg 32 (by decide)],
      fun x ac ct => by
        let S := 4 * encSize (valFst ac) + 8 * encSize x + 9
        apply valFoldBound_mapVarShift ct cg kg S hcg hsg_sz x ac _
          (by dsimp only [S]; omega)
          (by have := valSpineLen_le_encSize (valFst ac); have := valSpineLen_le_encSize x; dsimp only [S]; omega)
        let N := encSize (Val.cons x (Val.cons ac ct))
        have hx : encSize x ≤ N := by dsimp only [N, encSize]; omega
        have ha : encSize ac ≤ N := by dsimp only [N, encSize]; omega
        have hc : encSize ct ≤ N := by dsimp only [N, encSize]; omega
        have hfa : encSize (valFst ac) ≤ N := by
          cases ac with
          | nil => simpa [valFst] using ha
          | cons _ _ => simp only [valFst]; simp only [encSize] at ha; omega
        have hsa : encSize (valSnd ac) ≤ N := by
          cases ac with
          | nil => simpa [valSnd] using ha
          | cons _ _ => simp only [valSnd]; simp only [encSize] at ha; omega
        have hN5 : 5 ≤ N := by
          dsimp only [N, encSize]; have := encSize_pos x; have := encSize_pos ac; have := encSize_pos ct; omega
        have hSN : S ≤ 15 * N := by dsimp only [S]; omega
        have harg : encSize x + S + encSize ct + 16 ≤ 32 * N := by omega
        have hpow_g : cg * (encSize x + S + encSize ct + 16) ^ kg ≤ cg * 32 ^ kg * N ^ kg := by
          calc cg * (encSize x + S + encSize ct + 16) ^ kg ≤ cg * (32 * N) ^ kg :=
                Nat.mul_le_mul_left cg (Nat.pow_le_pow_left harg kg)
            _ = cg * 32 ^ kg * N ^ kg := by rw [Nat.mul_pow, Nat.mul_assoc]
        have hx1 : encSize x + 1 ≤ N := by
          dsimp only [N, encSize]; have := encSize_pos (.cons ac ct); omega
        have hsp : valSpineLen x + 1 ≤ N := by have := valSpineLen_le_encSize x; omega
        have hN1 : 1 ≤ N := by omega
        have hNk2 : N ^ (kg + 1) ≤ N ^ (kg + 2) := Nat.pow_le_pow_right hN1 (by omega)
        have h1 : (cg * 32 ^ kg * N ^ kg + 4 * N + 15 * N + 8) * N ≤
            (cg * 32 ^ kg + 28) * N ^ (kg + 2) := by
          have hq : cg * 32 ^ kg * N ^ kg + 4 * N + 15 * N + 8 ≤ (cg * 32 ^ kg + 28) * N ^ (kg + 1) := by
            have hNle : N ≤ N ^ (kg + 1) := by
              simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (by omega : 1 ≤ kg + 1)
            have h1le : 1 ≤ N ^ (kg + 1) := Nat.one_le_pow _ _ hN1
            have hpowle : N ^ kg ≤ N ^ (kg + 1) := Nat.pow_le_pow_right hN1 (by omega)
            have hmulle : cg * 32 ^ kg * N ^ kg ≤ cg * 32 ^ kg * N ^ (kg + 1) :=
              Nat.mul_le_mul_left (cg * 32 ^ kg) hpowle
            have hring_q : cg * 32 ^ kg * N ^ (kg + 1) + 28 * N ^ (kg + 1) =
                (cg * 32 ^ kg + 28) * N ^ (kg + 1) := by ring
            omega
          calc (cg * 32 ^ kg * N ^ kg + 4 * N + 15 * N + 8) * N
              ≤ ((cg * 32 ^ kg + 28) * N ^ (kg + 1)) * N := Nat.mul_le_mul_right N hq
            _ = (cg * 32 ^ kg + 28) * N ^ (kg + 2) := by rw [Nat.mul_assoc, ← Nat.pow_succ]
        have h2 : encSize (valFst ac) + encSize (valSnd ac) + 8 ≤ 10 * N ^ (kg + 2) := by
          have : 1 ≤ N ^ (kg + 2) := Nat.one_le_pow _ _ hN1
          have : N ≤ N ^ (kg + 2) := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (by omega : 1 ≤ kg + 2)
          omega
        change encSize (valFst ac) + encSize (valSnd ac) +
            (cg * (encSize x + S + encSize ct + 16) ^ kg + 4 * encSize x + S + 8) *
              (valSpineLen x + 1) + 8 ≤
            (cg * 32 ^ kg + 64) * N ^ (kg + 2)
        have hleft_mul : (cg * (encSize x + S + encSize ct + 16) ^ kg + 4 * encSize x + S + 8) *
              (valSpineLen x + 1) ≤
            (cg * 32 ^ kg * N ^ kg + 4 * N + 15 * N + 8) * N :=
          Nat.mul_le_mul (by omega) hsp
        have : (cg * 32 ^ kg + 28) * N ^ (kg + 2) + 10 * N ^ (kg + 2) ≤ (cg * 32 ^ kg + 64) * N ^ (kg + 2) := by
          nlinarith [Nat.one_le_pow (kg + 2) N hN1]
        omega⟩
    (vp_fstOf vp_t4) (vp_pair (vp_const .nil) (vp_sndOf vp_t4))
    (vp_pair vp_fst (vp_pair vp_p2 (vp_pair vp_p3 vp_p4)))
  exact valPolyComp_congr (fun _ => rfl) (vp_sndOf hfold)

/-- `valMapVarShiftGatesRev` with identity mode on `k` variables matches `mapVarShiftGates id`. -/
theorem valMapVarShiftGatesRev_eq_id_k {k : Nat} (gs : List (AlgGate ℤ k))
    (off : Nat) (revAcc : List (AlgGate ℤ k)) :
    valMapVarShiftGatesRev .nil (natToVal off) .nil .nil (listToVal algGateToVal gs)
        (listToVal algGateToVal revAcc) =
      listToVal algGateToVal ((mapVarShiftGates id off 0 gs).reverse ++ revAcc) := by
  have hgen : ∀ (l : List (AlgGate ℤ k)) (idx : Nat) (acc : List (AlgGate ℤ k)),
      valSnd (valFoldAux mapVarShiftRevStep (listToVal algGateToVal l)
          (.cons (natToVal idx) (listToVal algGateToVal acc))
          (.cons .nil (.cons (natToVal off) (.cons .nil .nil)))) =
        listToVal algGateToVal ((mapVarShiftGates id off idx l).reverse ++ acc) := by
    intro l; induction l with
    | nil => intro idx acc; simp [listToVal, valFoldAux, valSnd, mapVarShiftGates]
    | cons g tl ih =>
        intro idx acc
        dsimp only [listToVal, valFoldAux, mapVarShiftGates]
        have hstep : mapVarShiftRevStep (.cons (algGateToVal g)
            (.cons (.cons (natToVal idx) (listToVal algGateToVal acc))
              (.cons .nil (.cons (natToVal off) (.cons .nil .nil))))) =
            .cons (natToVal (idx + 1)) (listToVal algGateToVal
              ((match g with
                | .const c => .const c
                | .var v => .var v
                | .add i j => .add (remapWireAt off idx i) (remapWireAt off idx j)
                | .mul i j => .mul (remapWireAt off idx i) (remapWireAt off idx j)) :: acc)) := by
          dsimp only [mapVarShiftRevStep, valFst_cons, valSnd_cons]
          rw [valNatAdd_nat, valShiftGate_eq_id]
          rfl
        rw [hstep, ih (idx + 1)]
        simp [List.reverse_cons, List.append_assoc]
        cases g <;> rfl
  simpa only [valMapVarShiftGatesRev, ← natToVal_zero] using hgen gs 0 revAcc

/-- `valMapVarShiftGatesRev` with identity mode matches `mapVarShiftGates id`. -/
theorem valMapVarShiftGatesRev_eq_id (gs : List (AlgGate ℤ 1))
    (off : Nat) (revAcc : List (AlgGate ℤ 1)) :
    valMapVarShiftGatesRev .nil (natToVal off) .nil .nil (listToVal algGateToVal gs)
        (listToVal algGateToVal revAcc) =
      listToVal algGateToVal ((mapVarShiftGates id off 0 gs).reverse ++ revAcc) :=
  valMapVarShiftGatesRev_eq_id_k gs off revAcc

/-- `valMapVarShiftGatesRev` with minor mode matches `mapVarShiftGates (minorEntryIdx k j)`. -/
theorem valMapVarShiftGatesRev_eq_minor {k : Nat} (hk : 1 ≤ k) (j : Fin (k + 1))
    (gs : List (AlgGate ℤ (k * k))) (off : Nat) (revAcc : List (AlgGate ℤ ((k + 1) * (k + 1)))) :
    valMapVarShiftGatesRev valTrue (natToVal off) (natToVal k) (natToVal j.val)
        (listToVal algGateToVal gs) (listToVal algGateToVal revAcc) =
      listToVal algGateToVal ((mapVarShiftGates (minorEntryIdx k j) off 0 gs).reverse ++ revAcc) := by
  have hgen : ∀ (l : List (AlgGate ℤ (k * k))) (idx : Nat)
      (acc : List (AlgGate ℤ ((k + 1) * (k + 1)))),
      valSnd (valFoldAux mapVarShiftRevStep (listToVal algGateToVal l)
          (.cons (natToVal idx) (listToVal algGateToVal acc))
          (.cons valTrue (.cons (natToVal off) (.cons (natToVal k) (natToVal j.val))))) =
        listToVal algGateToVal ((mapVarShiftGates (minorEntryIdx k j) off idx l).reverse ++ acc) := by
    intro l; induction l with
    | nil => intro idx acc; simp [listToVal, valFoldAux, valSnd, mapVarShiftGates]
    | cons g tl ih =>
        intro idx acc
        dsimp only [listToVal, valFoldAux, mapVarShiftGates]
        have hstep : mapVarShiftRevStep (.cons (algGateToVal g)
            (.cons (.cons (natToVal idx) (listToVal algGateToVal acc))
              (.cons valTrue (.cons (natToVal off) (.cons (natToVal k) (natToVal j.val)))))) =
            .cons (natToVal (idx + 1)) (listToVal algGateToVal
              ((match g with
                | .const c => .const c
                | .var v => .var (minorEntryIdx k j v)
                | .add i j' => .add (remapWireAt off idx i) (remapWireAt off idx j')
                | .mul i j' => .mul (remapWireAt off idx i) (remapWireAt off idx j')) :: acc)) := by
          dsimp only [mapVarShiftRevStep, valFst_cons, valSnd_cons]
          rw [valNatAdd_nat, valShiftGate_eq_minor hk j g off idx]
          rfl
        rw [hstep, ih (idx + 1)]
        simp [List.reverse_cons, List.append_assoc]
        cases g <;> rfl
  simpa only [valMapVarShiftGatesRev, ← natToVal_zero] using hgen gs 0 revAcc

/-- Encoding size bound for `valMapVarShiftGatesRev` as a function of `revAcc`. -/
theorem encSize_mapVarShiftGatesRev_add (mode off kVal jVal gs revAcc : Val) :
    encSize (valMapVarShiftGatesRev mode off kVal jVal gs revAcc) ≤
      encSize revAcc + encSize (valMapVarShiftGatesRev mode off kVal jVal gs .nil) := by
  have hgen : ∀ (u idx r1 r2 : Val),
      encSize (valSnd (valFoldAux mapVarShiftRevStep u (.cons idx r1)
          (.cons mode (.cons off (.cons kVal jVal))))) + 1 =
        encSize r1 + encSize (valSnd (valFoldAux mapVarShiftRevStep u (.cons idx r2)
          (.cons mode (.cons off (.cons kVal jVal))))) - (encSize r2 - 1) := by
    intro u; induction u with
    | nil =>
        intro idx r1 r2
        have hr2 := encSize_pos r2
        simp only [valFoldAux, valSnd_cons]; omega
    | cons h t _ iht =>
        intro idx r1 r2
        dsimp only [valFoldAux, mapVarShiftRevStep, valFst_cons, valSnd_cons]
        have ih := iht (valNatAdd (.cons idx (natToVal 1)))
          (.cons (valShiftGate h idx mode off kVal jVal) r1)
          (.cons (valShiftGate h idx mode off kVal jVal) r2)
        have h1 : encSize (.cons (valShiftGate h idx mode off kVal jVal) r1) =
            1 + encSize (valShiftGate h idx mode off kVal jVal) + encSize r1 := rfl
        have h2 : encSize (.cons (valShiftGate h idx mode off kVal jVal) r2) =
            1 + encSize (valShiftGate h idx mode off kVal jVal) + encSize r2 := rfl
        have hr2 := encSize_pos r2
        omega
  have h0 := hgen gs .nil revAcc .nil
  have hnil : encSize Val.nil = 1 := rfl
  dsimp only [valMapVarShiftGatesRev]
  omega

/-- Length of `mapVarShiftGates` equals the source gate list length. -/
theorem mapVarShiftGates_length_eq {R : Type} {k n : Nat} (varMap : Fin k → Fin n)
    (off idx : Nat) (gs : List (AlgGate R k)) :
    (mapVarShiftGates varMap off idx gs).length = gs.length := by
  induction gs generalizing idx with
  | nil => simp [mapVarShiftGates]
  | cons _ tl ih => simp only [mapVarShiftGates, List.length_cons, ih]

/-- Construct `algCircuitToVal (permBaseDiff C₁)` inside `ValPolyComp` from `algCircuitToVal C₁`. -/
def valPermBaseDiff (c1Val : Val) : Val :=
  let gs := valFst (valSnd c1Val)
  let out := valSnd (valSnd c1Val)
  let revBase : Val := listToVal (algGateToVal (n := 1))
    [.var ⟨0, by decide⟩, .const (-1), .const 1, .const 0]
  let revBody := valMapVarShiftGatesRev .nil (natToVal 4) .nil .nil gs revBase
  let len4 := valNatAdd (.cons (natToVal 4) (valListLen gs))
  let outW := match valNatLt (.cons out (valListLen gs)) with
    | .cons _ _ => valNatAdd (.cons (natToVal 4) out)
    | .nil => .nil
  let gNeg := .cons (.cons .nil (.cons .nil (.cons .nil .nil))) (.cons (natToVal 2) (natToVal 3))
  let gAdd := .cons (.cons .nil (.cons .nil .nil)) (.cons outW len4)
  let gates := valRev (.cons gAdd (.cons gNeg revBody))
  let finalOut := valNatAdd (.cons len4 (natToVal 1))
  .cons (natToVal 1) (.cons gates finalOut)

/-- `valPermBaseDiff (algCircuitToVal C₁) = algCircuitToVal (permBaseDiff C₁)`. -/
theorem valPermBaseDiff_eq (C₁ : AlgCircuit ℤ 1) :
    valPermBaseDiff (algCircuitToVal C₁) = algCircuitToVal (permBaseDiff C₁) := by
  dsimp only [valPermBaseDiff, algCircuitToVal, valFst, valSnd]
  rw [valMapVarShiftGatesRev_eq_id C₁.gates 4
    [.var ⟨0, by decide⟩, .const (-1), .const 1, .const 0],
    valListLen_list, valNatAdd_nat, valNatLt_nat, valNatAdd_nat]
  have hfin : ∀ w : Nat,
      (if C₁.out < C₁.gates.length then 4 + C₁.out else 0) = w →
      Val.cons (natToVal 1) (.cons (valRev (.cons (algGateToVal (n := 1) (.add w (4 + C₁.gates.length)))
          (.cons (algGateToVal (n := 1) (.mul 2 3))
            (listToVal algGateToVal ((mapVarShiftGates id 4 0 C₁.gates).reverse ++
              [.var ⟨0, by decide⟩, .const (-1), .const 1, .const 0])))))
          (natToVal (4 + C₁.gates.length + 1))) =
        algCircuitToVal (permBaseDiff C₁) := by
    intro w hw
    have hrev_eq :
        Val.cons (algGateToVal (n := 1) (.add w (4 + C₁.gates.length)))
          (.cons (algGateToVal (n := 1) (.mul 2 3))
            (listToVal algGateToVal ((mapVarShiftGates id 4 0 C₁.gates).reverse ++
              [.var ⟨0, by decide⟩, .const (-1), .const 1, .const 0]))) =
        listToVal algGateToVal (([AlgGate.const 0, .const 1, .const (-1), .var ⟨0, by decide⟩] ++
          mapVarShiftGates id 4 0 C₁.gates ++
          [AlgGate.mul 2 3, AlgGate.add w (4 + C₁.gates.length)]).reverse) := by
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.append_assoc, List.cons_append]
      rfl
    rw [hrev_eq, valRev_list, List.reverse_reverse]
    dsimp only [algCircuitToVal, permBaseDiff, AlgBuilder.init, AlgBuilder.emitVar,
      AlgBuilder.emitSub, AlgBuilder.emitNeg, AlgBuilder.emitAdd, AlgBuilder.push,
      AlgBuilder.toCircuit, embedRevarCircuit]
    simp only [List.length_append, List.length_cons, List.length_nil,
      mapVarShiftGates_length_eq]
    rw [hw]
    congr 2
    congr 1; simp [List.append_assoc]
  by_cases h : C₁.out < C₁.gates.length
  · have h' := hfin (4 + C₁.out) (by simp [h])
    simp only [algGateToVal] at h'
    simp only [h, decide_true, boolToVal, valNatAdd_nat]
    exact h'
  · have h' := hfin 0 (by simp [h])
    simp only [natToVal_zero, algGateToVal] at h'
    simp only [h, decide_false, boolToVal, valNatAdd_nat]
    exact h'

/-- `valPermBaseDiff` is `ValPolyComp`. -/
theorem vp_valPermBaseDiff : ValPolyComp valPermBaseDiff := by
  let hgs := vp_fstOf vp_snd
  let hout := vp_sndOf vp_snd
  let revBase : Val := listToVal (algGateToVal (n := 1))
    [.var ⟨0, by decide⟩, .const (-1), .const 1, .const 0]
  let hrevBody := vp_comp vp_valMapVarShiftGatesRev
    (vp_pair (vp_const .nil) (vp_pair (vp_const (natToVal 4))
      (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) (vp_pair hgs (vp_const revBase))))))
  let hlen4 := vp_map2 vp_valNatAdd (vp_const (natToVal 4)) (vp_comp vp_valListLen hgs)
  let houtW := vp_ite (vp_map2 vp_valNatLt hout (vp_comp vp_valListLen hgs))
    (vp_map2 vp_valNatAdd (vp_const (natToVal 4)) hout) (vp_const .nil)
  let hgNeg := vp_const (Val.cons (.cons .nil (.cons .nil (.cons .nil .nil)))
    (.cons (natToVal 2) (natToVal 3)))
  let hgAdd := vp_pair (vp_const (.cons .nil (.cons .nil .nil))) (vp_pair houtW hlen4)
  let hgates := vp_comp vp_valRev (vp_pair hgAdd (vp_pair hgNeg hrevBody))
  let hfinOut := vp_map2 vp_valNatAdd hlen4 (vp_const (natToVal 1))
  refine valPolyComp_congr (fun a => ?_)
    (vp_pair (vp_const (natToVal 1)) (vp_pair hgates hfinOut))
  dsimp only [valPermBaseDiff, revBase, hgs, hout, hrevBody, hlen4, houtW, hgNeg, hgAdd, hgates,
    hfinOut]
  simp only [valFst_cons, valSnd_cons]
  cases valNatLt (.cons (valSnd (valSnd a)) (valListLen (valFst (valSnd a)))) <;> rfl

end ValPermDiffAndVerifier

end PNP.KabanetsImpagliazzoPitVerifierCore
