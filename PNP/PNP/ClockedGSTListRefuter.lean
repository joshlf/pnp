import PNP.ClockedGSTTableauEmitter

/-!
# Clocked `BinaryMachine` Candidate-List GST Refuter

This module builds the polynomial-time clocked `BinaryMachine` candidate-list refuter for
Gutfreund–Shaltiel–Ta-Shma (`CCC 2005` / `SICOMP 2007`) uniform SAT refutation on top of
`PNP.ClockedGSTRefuterCore` and `PNP.ClockedGSTTableauEmitter`:

1. **Polynomial-Size Cook–Levin Tableau Emitter (`clEmitBlock`, `clEmitBlock_exec`):**
   Bounds the encoded bit-length of the direct stack-free Cook–Levin tableau formula
   `clFormula p m T` (`clFormula_encode_length_le`) and assembles the end-to-end
   polynomial-time `BinaryMachine` emitter `clEmitBlock p Tc Tk`.
2. **Word-Valued Output & Choice-Free Prefix-Free List Codec (`evaluateWord`,
   `packWords`, `unpackWords`):** Packages any `Block 1` tape transducer into a halting
   word-valued `BinaryMachine` evaluator (`evaluateWord_transducerProg_pad`) and proves
   choice-free injective pure-Boolean list framing (`unpackWords_packWords`,
   `packWords_injective`).
3. **Explicit Three-Candidate Defect Extraction & Constructive Candidate List
   (`defect_yields_explicit_member_of_three`, `clRefuterCandidates`,
   `clRefuterCandidates_complete`):** Proves explicit 3-candidate local-defect witness
   extraction and polynomial-length completeness of `clRefuterCandidates w m`.
4. **Clocked `BinaryMachine` Candidate-List GST Refuter (`gstListFromWordBlock`,
   `gstListRefuterProg`, `ClockedCandidateListRefuter`,
   `gst_clocked_candidate_list_refuter`):** Constructs an explicit polynomial-time
   `BinaryMachine` that compiles `clDefectFormulaWord w m`, runs `clDefectVarCount w m`
   rounds of downward self-reduction, and writes `packWords (clRefuterCandidates w m)`
   directly onto the output tape from unary `1^m`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ClockedGSTRefuter

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.UniformSATRefuter hiding Word
open PNP.WindowCollapseAndMetaComplexity hiding Word
open PNP.FramedCallLayout (blanks)
open PNP.ClockedGSTTableauEmitter
open PNP.ClockedGSTRefuter hiding Word

/-- Polynomial coefficient bounding `(encodeFormula (clFormula p m T)).length` by
`clOutPolyConst p * (m + T + 3) ^ 4`. -/
def clOutPolyConst (p : Program) : Nat :=
  let K0 := relListSize (clInitStateExprs p) + relListSize (clStepTransExprs p) +
    relListSize (clSymCellExprs p) + (clAcceptExpr p).size + 60
  (10 * K0 + 200) * (clQ p + 35)

private theorem conjStream_relList_length_le {N rb R i j : Nat} {es : List RelExpr}
    (hb : ∀ e ∈ es, e.InBounds N rb R i j) :
    (conjStream (es.map (RelExpr.toFormula N rb R i j))).length ≤ relListSize es * (N + 12) := by
  induction es with
  | nil => simp [conjStream, relListSize]
  | cons e es ih =>
      have h1 := relExprBody_length_le (hb e List.mem_cons_self)
      have he1 : 1 ≤ e.size := by cases e <;> simp only [RelExpr.size] <;> omega
      have h2 := ih fun e' hm => hb e' (List.mem_cons_of_mem e hm)
      change ([true, false] ++ SATCertificate.encodeBody (e.toFormula N rb R i j) ++
          conjStream (es.map (RelExpr.toFormula N rb R i j))).length ≤
        (e.size + relListSize es) * (N + 12)
      rw [List.length_append, List.length_append, List.length_cons, List.length_cons,
        List.length_nil, encodeBody_toFormula_of_inBounds (hb e List.mem_cons_self),
        Nat.add_mul e.size (relListSize es)]
      have hmul : e.size * (N + 4) + 2 ≤ e.size * (N + 12) := by
        rw [Nat.mul_add e.size N 4, Nat.mul_add e.size N 12]; omega
      clear * - h1 h2 hmul; omega

private theorem conjStream_curSym_length_le (p : Program) (m T rb s : Nat) :
    (conjStream [clCurSymConstraint p m T rb s]).length ≤ (4 * clW m T + 6) * (clVarCount p m T + 12) := by
  let N := clVarCount p m T; let W := clW m T
  have hmk : ∀ v : Nat, (SATCertificate.encodeBody (mkVar (N := N) v)).length ≤ N + 4 := fun v => by
    dsimp only [mkVar]; split
    · simp only [SATCertificate.encodeBody, SATCertificate.unary, List.length_append,
        List.length_cons, List.length_nil, List.length_replicate]; omega
    · simp only [SATCertificate.encodeBody, List.length_cons, List.length_nil]; omega
  have hds : ∀ l : List (Formula N), (∀ d ∈ l, (SATCertificate.encodeBody d).length ≤ 2 * N + 10) →
      (disjStream l).length ≤ l.length * (2 * N + 20) := fun l hl => by
    induction l with
    | nil => simp [disjStream]
    | cons d ds ih =>
        have h1 := hl d List.mem_cons_self; have h2 := ih fun d' hd => hl d' (List.mem_cons_of_mem d hd)
        change ([false, true, true, false, false, true] ++ SATCertificate.encodeBody d ++
            [false, true] ++ disjStream ds).length ≤ (ds.length + 1) * (2 * N + 20)
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.succ_mul] at *; omega
  have hds_l := hds ((List.range W).map fun j => Formula.conj (mkVar (rb + clQ p + 9 + 4 * j))
      (mkVar (rb + clQ p + 10 + 4 * j + s))) (fun d hd => by
    rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
    simp only [SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil]
    have ha := hmk (rb + clQ p + 9 + 4 * j); have hb := hmk (rb + clQ p + 10 + 4 * j + s); omega)
  rw [List.length_map, List.length_range, Nat.mul_add W (2 * N) 20, Nat.mul_left_comm W 2 N,
    ← Nat.mul_assoc 2 W N, Nat.mul_comm W 20] at hds_l
  have ha := hmk (rb + clQ p + s)
  have hW2 : 2 ≤ clW m T := by simp only [clW]; omega
  have h42 : 4 * (clW m T * clVarCount p m T) = 2 * (2 * clW m T * clVarCount p m T) := by
    rw [← Nat.mul_assoc 4, show (4 : Nat) = 2 * 2 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
  have hcalc : (4 * clW m T + 6) * (clVarCount p m T + 12) =
      2 * (2 * clW m T * clVarCount p m T) + 48 * clW m T + 6 * clVarCount p m T + 72 := by
    rw [Nat.add_mul (4 * clW m T) 6, Nat.mul_add (4 * clW m T), Nat.mul_add 6,
      Nat.mul_assoc 4 (clW m T) (clVarCount p m T), Nat.mul_assoc 4 (clW m T) 12, h42]; omega
  dsimp only [W, N] at hds_l ha ⊢
  simp only [conjStream, List.flatMap_cons, List.flatMap_nil, List.append_nil, clCurSymConstraint,
    iffF, disjF, SATCertificate.encodeBody, encodeBody_bigDisj, List.length_append,
    List.length_cons, List.length_nil, hcalc]
  clear * - ha hds_l hW2; omega

private theorem conjStream_rel_le {N rb R i j : Nat} {e : RelExpr} (hb : e.InBounds N rb R i j) :
    (SATCertificate.encodeBody (e.toFormula N rb R i j)).length + 2 ≤ e.size * (N + 12) := by
  rw [encodeBody_toFormula_of_inBounds hb]
  have h1 := relExprBody_length_le hb
  have he1 : 1 ≤ e.size := by cases e <;> simp only [RelExpr.size] <;> omega
  rw [Nat.mul_add e.size N 4] at h1; rw [Nat.mul_add e.size N 12]; clear * - h1 he1; omega

private theorem conjStream_range_es_le {N rb R K : Nat} (fI fJ : Nat → Nat) {es : List RelExpr}
    (hb : ∀ c < K, ∀ e ∈ es, e.InBounds N rb R (fI c) (fJ c)) :
    (conjStream ((List.range K).flatMap fun c =>
      es.map (RelExpr.toFormula N rb R (fI c) (fJ c)))).length ≤
      K * relListSize es * (N + 12) := by
  rw [conjStream_flatMap]
  induction K with
  | zero => simp
  | succ K ih =>
      have h1 := conjStream_relList_length_le (hb K (Nat.lt_succ_self K))
      have h2 := ih fun c hc => hb c (Nat.lt_succ_of_lt hc)
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, Nat.succ_mul]
      rw [Nat.add_mul (K * relListSize es) (relListSize es)]; omega

private theorem conjStream_range_1_le {N rb R K : Nat} (fI fJ : Nat → Nat) {e : RelExpr}
    (hb : ∀ c < K, e.InBounds N rb R (fI c) (fJ c)) :
    (conjStream ((List.range K).map fun c => e.toFormula N rb R (fI c) (fJ c))).length ≤
      K * e.size * (N + 12) := by
  induction K with
  | zero => simp [conjStream]
  | succ K ih =>
      have h1 : (conjStream [e.toFormula N rb R (fI K) (fJ K)]).length ≤ e.size * (N + 12) := by
        simp only [conjStream, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.length_append, List.length_cons, List.length_nil]
        have := conjStream_rel_le (hb K (Nat.lt_succ_self K)); omega
      have h2 := ih fun c hc => hb c (Nat.lt_succ_of_lt hc)
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, conjStream_append,
        List.length_append, Nat.succ_mul, Nat.add_mul (K * e.size) e.size]
      omega

private theorem conjStream_single_rel_le {N rb R i j K : Nat} {e : RelExpr}
    (hb : e.InBounds N rb R i j) (hsz : e.size ≤ K) :
    (conjStream [e.toFormula N rb R i j]).length ≤ K * (N + 12) := by
  simp only [conjStream, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_cons, List.length_nil]
  have h1 := conjStream_rel_le hb
  have hmul := Nat.mul_le_mul_right (N + 12) hsz
  omega

/-- Polynomial bit-length upper bound `(encodeFormula (clFormula p m T)).length ≤
clOutPolyConst p * (m + T + 3) ^ 4`. -/
theorem clFormula_encode_length_le (p : Program) (m T : Nat) :
    (SATCertificate.encodeFormula (clFormula p m T)).length ≤ clOutPolyConst p * (m + T + 3) ^ 4 := by
  let U := m + T + 3; let N := clVarCount p m T; let R := clStride p m T
  let K0 := relListSize (clInitStateExprs p) + relListSize (clStepTransExprs p) +
    relListSize (clSymCellExprs p) + (clAcceptExpr p).size + 60
  have hU3 : 3 ≤ U := by dsimp only [U]; omega
  have hUU2 : U ≤ U ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left U (by omega)
  have h1U2 : 1 ≤ U ^ 2 := Nat.le_trans (by omega) hUU2
  have hWU : clW m T ≤ 2 * U := by simp only [clW, U]; omega
  have hRU : R ≤ (clQ p + 12) * U := by
    have hq : clQ p + 9 + 4 * clW m T ≤ clQ p * 3 + 9 + 8 * U := by
      have := Nat.le_mul_of_pos_right (clQ p) (by decide : 0 < 3); dsimp only [U, clW]; omega
    have hqu := Nat.mul_le_mul_left (clQ p) hU3
    rw [Nat.add_mul (clQ p) 12]; dsimp only [R, clStride, U] at hq hqu ⊢; omega
  have hNU2 : N ≤ (clQ p + 13) * U ^ 2 := by
    have htr := Nat.mul_le_mul (by dsimp only [U]; omega : T + 1 ≤ U) hRU
    rw [Nat.mul_left_comm U (clQ p + 12) U, ← Nat.pow_two] at htr
    dsimp only [N, R, clVarCount] at htr ⊢; rw [Nat.add_mul (clQ p + 12) 1, Nat.one_mul]; omega
  have hN12 : N + 12 ≤ (clQ p + 35) * U ^ 2 := by
    rw [Nat.add_mul (clQ p + 13) 22]; have := Nat.mul_le_mul_left 22 h1U2; omega
  have hInit : (conjStream (clInitConstraints p m T)).length ≤ K0 * U * (N + 12) := by
    have hibN : ∀ j < clW m T, ∀ e ∈ clInitSymNoneExprs p,
        e.InBounds N m R 0 j := fun _ hj => cl_initSymNone_inBounds p hj
    have h1 := conjStream_relList_length_le (cl_initState_inBounds p m T)
    have h2 := conjStream_range_1_le (N := N) (rb := m) (R := R) (K := T) (fun _ => 0) (fun j => j)
      (e := clInitHeadFalseExpr p) (fun _ _ => (cl_initHead_inBounds p (by simp only [clW]; omega)).1)
    have h3 := conjStream_single_rel_le (cl_initHead_inBounds p (m := m) (T := T) (j := T)
      (by simp only [clW]; omega)).2 (by rw [show (clInitHeadTrueExpr p).size = 1 from rfl])
    have h4 := conjStream_range_1_le (N := N) (rb := m) (R := R) (K := T + m + 1) (fun _ => 0)
      (fun k => T + 1 + k) (e := clInitHeadFalseExpr p)
      (fun _ _ => (cl_initHead_inBounds p (by simp only [clW]; omega)).1)
    have h5 := conjStream_range_es_le (N := N) (rb := m) (R := R) (K := T) (fun _ => 0) (fun j => j)
      (es := clInitSymNoneExprs p) (fun j hj => hibN j (by simp only [clW]; omega))
    have h6 := conjStream_range_es_le (N := N) (rb := m) (R := R) (K := m) (fun i => i)
      (fun i => T + i) (es := clInitSymVarExprs p) (fun _ hi => cl_initSymVar_inBounds p hi)
    have h7 := conjStream_range_es_le (N := N) (rb := m) (R := R) (K := T + 2) (fun _ => 0)
      (fun k => T + m + k) (es := clInitSymNoneExprs p) (fun k _ => hibN _ (by simp only [clW]; omega))
    rw [show (clInitHeadFalseExpr p).size = 2 from rfl] at h2 h4
    rw [show relListSize (clInitSymNoneExprs p) = 5 from rfl] at h5 h7
    rw [show relListSize (clInitSymVarExprs p) = 34 from rfl] at h6
    have hle : relListSize (clInitStateExprs p) + (T * 2 + (1 + ((T + m + 1) * 2 +
        (T * 5 + (m * 34 + (T + 2) * 5))))) ≤ K0 * U := by
      have hKU := Nat.mul_le_mul_right U (by dsimp only [K0]; omega : relListSize (clInitStateExprs p) + 40 ≤ K0)
      have hy1 := Nat.le_mul_of_pos_right (relListSize (clInitStateExprs p)) (by omega : 0 < U)
      rw [Nat.add_mul] at hKU; dsimp only [U] at hy1 hKU ⊢; omega
    have h17 := Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3
      (Nat.add_le_add h4 (Nat.add_le_add h5 (Nat.add_le_add h6 h7)))))
    dsimp only [N, R] at h17 ⊢; repeat rw [← Nat.add_mul] at h17
    simp only [clInitConstraints, conjStream_append, List.length_append]
    exact Nat.le_trans (by clear * - h17; omega) (Nat.mul_le_mul_right (clVarCount p m T + 12) hle)
  have hRow1 : ∀ t < T,
      (conjStream (clRowStepConstraints p m T t)).length ≤ (3 * K0 + 130) * U * (N + 12) := fun t ht => by
    let rb := m + t * R
    have hcs := fun s => conjStream_curSym_length_le p m T rb s
    have hst := conjStream_relList_length_le (cl_stepTrans_inBounds p (m := m) ht)
    have hhz := conjStream_single_rel_le (cl_headStep_inBounds p (m := m) (T := T) (k := 0) ht (by omega)).1
      (by rw [show (clHeadZeroExpr p).size = 33 from rfl])
    have hhm := conjStream_range_1_le (N := N) (rb := rb) (R := R) (K := 2 * T + m) (fun _ => 0)
      (fun k => k) (e := clHeadMidExpr p) (fun _ hk => (cl_headStep_inBounds p ht hk).2.1)
    have hhl := conjStream_single_rel_le (cl_headStep_inBounds p (m := m) (T := T) (k := 0) ht (by omega)).2.2
      (by rw [show (clHeadLastExpr p).size = 33 from rfl])
    have hsc := conjStream_range_es_le (N := N) (rb := rb) (R := R) (K := clW m T) (fun _ => 0)
      (fun j => j) (es := clSymCellExprs p) (fun _ hj => cl_symCell_inBounds p ht hj)
    rw [show (clHeadMidExpr p).size = 47 from rfl] at hhm
    have hsc_u := Nat.mul_le_mul hWU (by dsimp only [K0]; omega : relListSize (clSymCellExprs p) ≤ K0)
    rw [Nat.mul_assoc 2 U K0, Nat.mul_comm U K0] at hsc_u
    have hst_u := Nat.le_trans (by dsimp only [K0]; omega : relListSize (clStepTransExprs p) ≤ K0)
      (Nat.le_mul_of_pos_right K0 (by omega : 0 < U))
    have hc_le : 3 * (4 * clW m T + 6) + (relListSize (clStepTransExprs p) + (33 + ((2 * T + m) * 47 +
        (33 + clW m T * relListSize (clSymCellExprs p))))) ≤ (3 * K0 + 130) * U := by
      rw [Nat.add_mul (3 * K0) 130, Nat.mul_assoc 3 K0 U]; dsimp only [U] at hWU hsc_u hst_u ⊢; omega
    have hcs012 : (conjStream [clCurSymConstraint p m T rb 0, clCurSymConstraint p m T rb 1,
        clCurSymConstraint p m T rb 2]).length ≤ 3 * (4 * clW m T + 6) * (N + 12) := by
      have hsp : conjStream [clCurSymConstraint p m T rb 0, clCurSymConstraint p m T rb 1,
          clCurSymConstraint p m T rb 2] = conjStream [clCurSymConstraint p m T rb 0] ++
          (conjStream [clCurSymConstraint p m T rb 1] ++
            conjStream [clCurSymConstraint p m T rb 2]) := by
        rw [← conjStream_append, ← conjStream_append]; rfl
      have h0 := hcs 0; have h1 := hcs 1; have h2 := hcs 2
      rw [hsp, List.length_append, List.length_append, Nat.mul_assoc 3]
      dsimp only [N]; clear * - h0 h1 h2; omega
    have h8 := Nat.add_le_add hcs012 (Nat.add_le_add hst (Nat.add_le_add hhz (Nat.add_le_add hhm
      (Nat.add_le_add hhl hsc))))
    dsimp only [N, R, rb] at h8 ⊢; repeat rw [← Nat.add_mul] at h8
    simp only [clRowStepConstraints, conjStream_append, List.length_append]
    exact Nat.le_trans (by clear * - h8; omega) (Nat.mul_le_mul_right (clVarCount p m T + 12) hc_le)
  have hRows : (conjStream ((List.range T).flatMap (clRowStepConstraints p m T))).length ≤
      (3 * K0 + 130) * U ^ 2 * (N + 12) := by
    rw [conjStream_flatMap]
    suffices h : ∀ M ≤ T, ((List.range M).flatMap fun t => conjStream (clRowStepConstraints p m T t)).length ≤
        M * ((3 * K0 + 130) * U * (N + 12)) by
      have h2 := Nat.mul_le_mul_right ((3 * K0 + 130) * U * (N + 12)) (by dsimp [U]; omega : T ≤ U)
      rw [Nat.mul_comm U ((3 * K0 + 130) * U * (N + 12)), Nat.mul_assoc ((3 * K0 + 130) * U),
        Nat.mul_comm (N + 12) U, ← Nat.mul_assoc ((3 * K0 + 130) * U),
        Nat.mul_assoc (3 * K0 + 130) U U, ← Nat.pow_two U] at h2
      exact Nat.le_trans (h T le_rfl) h2
    intro M hM; induction M with
    | zero => simp
    | succ M ih =>
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append]
        rw [Nat.succ_mul M]
        have h1 := ih (by omega); have h2 := hRow1 M (by omega)
        clear * - h1 h2; omega
  have hFin_c := conjStream_curSym_length_le p m T (m + T * R) 2
  have hAcc := conjStream_single_rel_le (cl_accept_inBounds p m T) (le_rfl : (clAcceptExpr p).size ≤ _)
  have hInit2 := Nat.le_trans hInit (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K0 hUU2))
  have hFin2 : (conjStream [clCurSymConstraint p m T (m + T * R) 2,
      (clAcceptExpr p).toFormula N (m + T * R) R 0 0]).length ≤ (K0 + 20) * U ^ 2 * (N + 12) := by
    have hsp : conjStream [clCurSymConstraint p m T (m + T * R) 2,
        (clAcceptExpr p).toFormula N (m + T * R) R 0 0] =
        conjStream [clCurSymConstraint p m T (m + T * R) 2] ++
        conjStream [(clAcceptExpr p).toFormula N (m + T * R) R 0 0] := by
      rw [← conjStream_append]; rfl
    rw [hsp, List.length_append]
    dsimp only [N, R] at hFin_c hAcc ⊢
    have hm1 := Nat.mul_le_mul_right (clVarCount p m T + 12)
      (Nat.le_trans (by omega : 4 * clW m T + 6 ≤ 20 * U) (Nat.mul_le_mul_left 20 hUU2))
    have hm2 := Nat.mul_le_mul_right (clVarCount p m T + 12) (Nat.le_trans
      (by dsimp only [K0]; omega : (clAcceptExpr p).size ≤ K0) (Nat.le_mul_of_pos_right K0 h1U2))
    rw [Nat.add_mul K0 20, Nat.add_mul (K0 * U ^ 2)]; clear * - hFin_c hAcc hm1 hm2; omega
  have hUn : N + 5 ≤ U ^ 2 * (N + 12) := by
    have := Nat.le_mul_of_pos_left (N + 12) h1U2; omega
  have hTot_N : (SATCertificate.encodeFormula (clFormula p m T)).length ≤
      (10 * K0 + 200) * U ^ 2 * (N + 12) := by
    rw [SATCertificate.encodeFormula, clFormula, encodeBody_bigConj, clConstraints,
      List.length_append, List.length_append, SATCertificate.unary_length,
      conjStream_append, conjStream_append, List.length_append, List.length_append]
    simp only [List.length_cons, List.length_nil]
    have h2 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hInit2 hRows) hFin2) hUn
    dsimp only [N, R] at h2 ⊢
    rw [← Nat.add_mul _ _ (clVarCount p m T + 12), ← Nat.add_mul _ _ (clVarCount p m T + 12),
      ← Nat.add_mul _ _ (clVarCount p m T + 12)] at h2
    have hm : K0 * U ^ 2 + (3 * K0 + 130) * U ^ 2 + (K0 + 20) * U ^ 2 + U ^ 2 ≤
        (10 * K0 + 200) * U ^ 2 := by
      have h1 := Nat.mul_le_mul_right (U ^ 2)
        (by omega : K0 + (3 * K0 + 130) + (K0 + 20) + 1 ≤ 10 * K0 + 200)
      rw [Nat.add_mul (K0 + (3 * K0 + 130) + (K0 + 20)) 1, Nat.one_mul,
        Nat.add_mul (K0 + (3 * K0 + 130)) (K0 + 20), Nat.add_mul K0 (3 * K0 + 130)] at h1
      exact h1
    exact Nat.le_trans (by clear * - h2; omega) (Nat.mul_le_mul_right (clVarCount p m T + 12) hm)
  have hMulU4 : (10 * K0 + 200) * U ^ 2 * ((clQ p + 35) * U ^ 2) = clOutPolyConst p * U ^ 4 := by
    dsimp only [clOutPolyConst]; rw [Nat.mul_assoc (10 * K0 + 200) (U ^ 2), Nat.mul_left_comm (U ^ 2),
      ← Nat.mul_assoc (10 * K0 + 200), show U ^ 2 * U ^ 2 = U ^ 4 by
        rw [show (4 : Nat) = 2 + 2 by rfl, Nat.pow_add]]
  exact Nat.le_trans hTot_N (by rw [← hMulU4]; exact Nat.mul_le_mul_left ((10 * K0 + 200) * U ^ 2) hN12)

/-- Explicit polynomial-time `Block 1` Cook–Levin compiler turning `[xs]` (`m = xs.length`)
into `[xs, encodeFormula (clFormula p m (Tc * (m + 1) ^ Tk))]`. -/
def clEmitBlock (p : Program) (Tc Tk : Nat) : Block 1 :=
  (clSetupBlock p Tc Tk).seq ((clEmitBodyBlock p).seq (dropMiddleFields 1 7))

/-- `clEmitBlock p Tc Tk` has strictly positive state count. -/
@[simp] theorem clEmitBlock_len_pos (p : Program) (Tc Tk : Nat) :
    0 < (clEmitBlock p Tc Tk).len := by
  unfold clEmitBlock; exact Nat.add_pos_left (clSetupBlock_len_pos p Tc Tk) _

/-- Intermediate polynomial scale factor for `clEmitBlock p Tc Tk`. -/
def clEmitScaleConst (p : Program) (Tc : Nat) : Nat :=
  (clQ p + 45) * (Tc + 3) + clOutPolyConst p * (Tc + 3) ^ 4 + 10

/-- Polynomial step constant bounding `clEmitBlock p Tc Tk`. -/
def clEmitConst (p : Program) (Tc Tk : Nat) : Nat :=
  (OptimalProofSystems.pushPolyUnaryCost Tc Tk + 500) * (clEmitScaleConst p Tc) ^ (2 * Tk + 4) +
    (clEmitBodyCost p + 300) * (clEmitScaleConst p Tc) ^ 5

/-- Polynomial step degree bounding `clEmitBlock p Tc Tk`. -/
def clEmitDeg (Tk : Nat) : Nat :=
  (Tk + 1) * (2 * Tk + 4) + 20 * Tk + 20

/-- Polynomial-time correctness theorem for `clEmitBlock pTarget Tc Tk`: starting from
`[xs]`, produces `[xs, encodeFormula (clFormula pTarget |xs| (Tc * (|xs| + 1)^Tk))]` in at most
`clEmitConst pTarget Tc Tk * (|xs| + 1) ^ clEmitDeg Tk` transitions. -/
theorem clEmitBlock_exec (pTarget : Program) (Tc Tk : Nat)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (clEmitBlock pTarget Tc Tk) p base exits) (xs : Word) (M : Nat) :
    let m := xs.length
    let T := Tc * (m + 1) ^ Tk
    ∃ t M', t ≤ clEmitConst pTarget Tc Tk * (m + 1) ^ clEmitDeg Tk ∧
      Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M) t
        (exits 0, [], none,
          encodeFields [xs, SATCertificate.encodeFormula (clFormula pTarget m T)] ++ blanks M') := by
  dsimp only; let m := xs.length; let T := Tc * (m + 1) ^ Tk; let regs := clSetupRegs pTarget T xs
  let F := fieldsCost regs; let OutMax := (SATCertificate.encodeFormula (clFormula pTarget m T)).length
  let S := F + OutMax + 10; let S_s := F + m + 12; let out := SATCertificate.encodeFormula (clFormula pTarget m T)
  have h1m : 1 ≤ m + 1 := Nat.succ_pos m
  have hTk1 := Nat.pow_le_pow_right h1m (by omega : Tk ≤ Tk + 1)
  have h1Tk := Nat.one_le_pow (Tk + 1) (m + 1) h1m
  have hU_le : m + T + 3 ≤ (Tc + 3) * (m + 1) ^ (Tk + 1) := by
    have hTc := Nat.mul_le_mul_left Tc hTk1
    have hmp := Nat.le_self_pow (Nat.add_one_ne_zero Tk) (m + 1)
    rw [Nat.add_mul Tc 3, Nat.add_mul 1 2, Nat.one_mul]; omega
  have hF_le : F ≤ (clQ pTarget + 31) * (m + T + 3) := by
    have hfc : F = m + m + T + (T + m + 1) + (T + 2) + (2 * T + m) + (2 * T + m + 2) +
        (clQ pTarget + 9 + 4 * (2 * T + m + 2)) + 16 := by simp only [F, regs, clSetupRegs_fc, clStride, clW, m]
    have hQ := Nat.le_mul_of_pos_right (clQ pTarget) (by omega : 0 < m + T + 3)
    rw [Nat.add_mul (clQ pTarget) 31, show 31 * (m + T + 3) = 31 * m + 31 * T + 93 by omega]
    clear * - hfc hQ; omega
  have hFU := Nat.mul_assoc (clQ pTarget + 31) (Tc + 3) ((m + 1) ^ (Tk + 1)) ▸
    Nat.le_trans hF_le (Nat.mul_le_mul_left _ hU_le)
  have hSs_le : S_s ≤ clEmitScaleConst pTarget Tc * (m + 1) ^ (Tk + 1) := by
    have hp11 := Nat.le_self_pow (Nat.add_one_ne_zero Tk) (m + 1)
    have h11 := Nat.le_mul_of_pos_right 11 h1Tk
    have hm12 := Nat.le_trans (by clear * - hp11 h11; omega : m + 12 ≤ 12 * (m + 1) ^ (Tk + 1))
      (Nat.mul_le_mul_right _ (by omega : 12 ≤ 14 * (Tc + 3)))
    have hsum : S_s ≤ (clQ pTarget + 45) * (Tc + 3) * (m + 1) ^ (Tk + 1) := by
      dsimp only [S_s]
      rw [show clQ pTarget + 45 = clQ pTarget + 31 + 14 by omega, Nat.add_mul, Nat.add_mul]
      omega
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by dsimp only [clEmitScaleConst]; omega))
  have hOut_le : OutMax ≤ clOutPolyConst pTarget * (Tc + 3) ^ 4 * (m + 1) ^ (4 * Tk + 4) := by
    have h1 := Nat.le_trans (clFormula_encode_length_le pTarget m T)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU_le 4))
    rw [Nat.mul_pow, ← Nat.pow_mul, show (Tk + 1) * 4 = 4 * Tk + 4 by omega, ← Nat.mul_assoc] at h1
    exact h1
  have hS_le : S ≤ clEmitScaleConst pTarget Tc * (m + 1) ^ (4 * Tk + 4) := by
    have hF4 := Nat.le_trans hFU
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1m (by omega : Tk + 1 ≤ 4 * Tk + 4)))
    have h1pow := Nat.one_le_pow (4 * Tk + 4) (m + 1) h1m
    have h45 := Nat.mul_le_mul_right ((m + 1) ^ (4 * Tk + 4))
      (Nat.mul_le_mul_right (Tc + 3) (by omega : clQ pTarget + 31 ≤ clQ pTarget + 45))
    dsimp only [S, clEmitScaleConst]
    rw [Nat.add_mul _ 10, Nat.add_mul ((clQ pTarget + 45) * (Tc + 3))]; clear * - hF4 hOut_le h1pow h45; omega
  have h10 : 10 ≤ S := by dsimp only [S]; omega
  unfold clEmitBlock at h
  refine step_fs_mono ?_ (step_fs_seq (Nat.add_pos_left (clEmitBodyBlock_len_pos pTarget) _) h
    [xs] (regs ++ [[]]) [xs, out] M ((OptimalProofSystems.pushPolyUnaryCost Tc Tk + 500) * S_s ^ (2 * Tk + 4))
    (clEmitBodyCost pTarget * S ^ 5 + 300 * S ^ 5) (fun hi => clSetupBlock_exec pTarget Tc Tk hi xs M)
    fun M1 h1 => step_fs_seq (dropMiddleFields_len_pos 1 7) h1 (regs ++ [[]]) (regs ++ [out]) [xs, out] M1
      (clEmitBodyCost pTarget * S ^ 5) (300 * S ^ 5)
      (fun hi => clEmitBodyBlock_exec pTarget m T F OutMax regs rfl rfl rfl rfl rfl rfl rfl rfl
        p _ _ regs [] M1 rfl le_rfl (by simp only [List.length_nil, Nat.zero_add]; exact le_rfl) hi)
      fun M2 hi => by
        have hdrop := dropMiddleFields_exec [xs] rfl out 7 regs.tail rfl M2 hi
        rw [show [xs] ++ regs.tail ++ [out] = regs ++ [out] from rfl,
          show fieldsCost [xs] + fieldsCost regs.tail = F by dsimp only [F, regs]; rw [← fc_app]; rfl] at hdrop
        obtain ⟨t3, M3, ht3, e3⟩ := hdrop
        have hm1 := Nat.mul_le_mul (by dsimp [S]; omega : F + 2 ≤ 2 * S)
          (by dsimp [S]; omega : 8 * F + 6 * OutMax + 24 ≤ 17 * S)
        rw [Nat.mul_assoc 2 S, Nat.mul_left_comm S 17, ← Nat.mul_assoc 2 17, ← Nat.pow_two] at hm1
        have h3 := Nat.le_trans (by have := s_le_sq h10; have := s_sq_le_cube h10; dsimp [S] at *; omega :
            8 * (2 * F + (F + 2) * (8 * F + 6 * OutMax + 24) + 1) ≤ 300 * S ^ 3)
          (Nat.mul_le_mul_left 300 (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5)))
        exact ⟨t3, M3, Nat.le_trans ht3 h3, e3⟩)
  have hp1 := Nat.pow_le_pow_left hSs_le (2 * Tk + 4); rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
  have ht1_b := Nat.mul_le_mul_left (OptimalProofSystems.pushPolyUnaryCost Tc Tk + 500)
    (Nat.le_trans hp1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1m
      (by dsimp only [clEmitDeg]; omega : (Tk + 1) * (2 * Tk + 4) ≤ clEmitDeg Tk))))
  have hp2 := Nat.pow_le_pow_left hS_le 5; rw [Nat.mul_pow, ← Nat.pow_mul] at hp2
  have ht23_b := Nat.mul_le_mul_left (clEmitBodyCost pTarget + 300)
    (Nat.le_trans hp2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1m
      (by dsimp only [clEmitDeg]; omega : (4 * Tk + 4) * 5 ≤ clEmitDeg Tk))))
  rw [← Nat.mul_assoc] at ht1_b; rw [← Nat.mul_assoc] at ht23_b
  have hsum := Nat.add_le_add ht1_b ht23_b
  rw [Nat.add_mul (clEmitBodyCost pTarget) 300 (S ^ 5)] at hsum
  dsimp only [clEmitConst, m] at hsum ⊢
  rw [Nat.add_mul ((OptimalProofSystems.pushPolyUnaryCost Tc Tk + 500) *
    clEmitScaleConst pTarget Tc ^ (2 * Tk + 4))]
  exact hsum

/-! ## Section 4: Word-Valued Output, Choice-Free List Codec, and Clocked GST List Refuter

Packages any `Block 1` tape transducer into a halting word-valued `BinaryMachine` evaluator
(`evaluateWord`), defines a choice-free prefix-free Boolean encoding `packWords` / `unpackWords`
for candidate lists, and constructs an explicit polynomial-time clocked `BinaryMachine`
(`gstListRefuterProg w`) that maps unary `1^m` to `packWords (clRefuterCandidates w m)` via
Cook–Levin defect compilation and `clDefectVarCount w m`-round downward self-reduction. -/

/-! ### Section 4A: Word-Valued `BinaryMachine` Evaluation -/

/-- Read contiguous binary bits from a right tape list up to the first blank (`none`). -/
def readWordRight : List Symbol → Word
  | [] => []
  | none :: _ => []
  | some b :: rs => b :: readWordRight rs

/-- Read the binary output word written at and immediately to the right of the tape head. -/
def readHeadAndRight (t : TapeData) : Word :=
  match t.2.1 with
  | none => []
  | some b => b :: readWordRight t.2.2

/-- Reading a right tape consisting purely of `w.map some` recovers `w`. -/
@[simp] theorem readWordRight_map_some (w : Word) : readWordRight (w.map some) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, readWordRight, ih]

/-- Reading the initial tape configuration of word `w` recovers `w`. -/
@[simp] theorem readHeadAndRight_initial (w : Word) : readHeadAndRight (initial w).2 = w := by
  cases w with
  | nil => rfl
  | cons b bs => simp only [initial, List.map_cons, List.head?_cons, Option.getD_some,
      List.tail_cons, readHeadAndRight, readWordRight_map_some]

private theorem readWordRight_eq_of_getI {r1 r2 : List Symbol}
    (h : ∀ i : Nat, r1.getI i = r2.getI i) : readWordRight r1 = readWordRight r2 := by
  induction r1 generalizing r2 with
  | nil =>
      have h0 := h 0
      cases r2 with
      | nil => rfl
      | cons s rs =>
          cases s with
          | none => rfl
          | some b => simp [List.getI] at h0
  | cons s1 rs1 ih =>
      cases s1 with
      | none =>
          have h0 := h 0
          cases r2 with
          | nil => rfl
          | cons s2 rs2 =>
              cases s2 with
              | none => rfl
              | some b => simp [List.getI] at h0
      | some b1 =>
          have h0 := h 0
          cases r2 with
          | nil => simp [List.getI] at h0
          | cons s2 rs2 =>
              cases s2 with
              | none => simp [List.getI] at h0
              | some b2 =>
                  have h0' : some b1 = some b2 := by simpa [List.getI] using h0
                  injection h0' with hb; subst hb
                  simp only [readWordRight]
                  exact congrArg (b1 :: ·) (ih fun i => by simpa [List.getI] using h (i + 1))

/-- Two finite right-tape lists representing the same `Turing.ListBlank` have identical leading
binary output words. -/
theorem readWordRight_eq_of_mk_eq {r1 r2 : List Symbol}
    (h : Turing.ListBlank.mk r1 = Turing.ListBlank.mk r2) :
    readWordRight r1 = readWordRight r2 :=
  readWordRight_eq_of_getI fun i => by
    have hi := congrArg (fun lb => lb.nth i) h
    simpa only [Turing.ListBlank.nth_mk] using hi

/-- Two `TapeData` values representing the same infinite `Turing.Tape Symbol` expose the exact
same binary word at and to the right of the head. -/
theorem readHeadAndRight_eq_of_toTape_eq {t1 t2 : TapeData} (h : toTape t1 = toTape t2) :
    readHeadAndRight t1 = readHeadAndRight t2 := by
  have hh : t1.2.1 = t2.2.1 := congrArg Turing.Tape.head h
  have hr : Turing.ListBlank.mk t1.2.2 = Turing.ListBlank.mk t2.2.2 := congrArg Turing.Tape.right h
  unfold readHeadAndRight
  rw [hh, readWordRight_eq_of_mk_eq hr]

/-- Word-valued halt observation of a `BinaryMachine` configuration: returns `some w` (reading from
the tape head up to the first blank) when `step p c = none`, and `none` if `p` has not halted. -/
def haltWord (p : Program) (c : Config) : Option Word :=
  match step p c with
  | none => some (readHeadAndRight c.2)
  | some _ => none

/-- Fuel-bounded word-valued execution of a `BinaryMachine.Program` on `input`: runs for at most
`fuel` transitions and reads the output word starting at the tape head upon halting. -/
def evaluateWord (p : Program) (input : Word) (fuel : Nat) : Option Word :=
  haltWord p (boundedRun p fuel (initial input)).1

/-- Generalized transducer evaluation theorem permitting `pad x.length` explicit trailing blank
cells on entry to block `B` and an arbitrary step bound `bound : Nat → Nat`, while still starting
`transducerProg B` from `BinaryMachine.initial x`. -/
theorem transducerProg_eval_pad {B : Block 1} (hB_pos : 0 < B.len) (f : Word → Word)
    (pad bound : Nat → Nat) (x : Word)
    (hrun : ∀ {p base exits}, Installed B p base exits →
      ∃ t M', t ≤ bound x.length ∧
        Executes (step p) (base, [], none, encodeFields [x] ++ blanks (pad x.length))
          t (exits 0, [], none, encodeFields [f x] ++ blanks M')) :
    ∃ t ≤ bound x.length + 2, ∃ final : Config,
      Executes (step (transducerProg B)) (initial x) t final ∧
      step (transducerProg B) final = none ∧
      toTape final.2 = toTape (initial (f x)).2 := by
  set p := transducerProg B
  let haltBlock : Block 0 := ⟨1, fun _ _ => [constRow 0 0], fun _ _ => rfl⟩
  have hinst : Installed ((enterFieldBlock.seq (B.seq (Block.atom 2))).seq haltBlock) p 0 Fin.elim0 := by
    unfold p transducerProg; exact Installed.toProgram _
  have iLeft := hinst.seq_left (Or.inr (by decide : 0 < haltBlock.len))
  have iHalt := hinst.seq_right
  have iEnt := iLeft.seq_left (Or.inl (by decide))
  have iRest := iLeft.seq_right
  have iB := iRest.seq_left (Or.inl (by decide))
  have iAtom := iRest.seq_right
  simp only [Nat.zero_add, enterFieldBlock_len] at iB iRest iAtom
  have s0 := enterFieldBlock_exec iEnt x
  rw [exits1_app, entry_seq, entry_of_pos hB_pos] at s0
  simp only [Nat.zero_add, enterFieldBlock_len] at s0
  obtain ⟨tB, M', htB, hexB⟩ := hrun iB
  have hpad : toConfig (1, [], none, encodeFields [x] ++ blanks (pad x.length)) =
      toConfig (1, [], none, x.map some) := by
    have hrep : encodeFields [x] ++ blanks (pad x.length) =
        x.map some ++ List.replicate (pad x.length + 1) none := by
      simp only [encodeFields, blanks, List.append_assoc, List.singleton_append, List.replicate_succ]
    rw [hrep]
    simpa using PNP.BinaryTapeCongruence.padding 1 [] (x.map some) none 0 (pad x.length + 1)
  obtain ⟨c1, hex1, hcfg1⟩ := PNP.BinaryTapeCongruence.executes p hexB hpad
  have hex_at : exits1 (entry (Block.atom 2) (1 + B.len)
      (exits1 (entry haltBlock (enterFieldBlock.seq (B.seq (Block.atom 2))).len Fin.elim0))) 0 =
      1 + B.len := by simp [exits1, entry]
  rw [hex_at] at hcfg1
  set td_out : TapeData := ([], none, encodeFields [f x] ++ blanks M')
  have s2 := Block.atom_exec iAtom (t := td_out) (t' := right td_out) rfl
  obtain ⟨c2, hex2, hcfg2⟩ := PNP.BinaryTapeCongruence.executes p s2 hcfg1
  have hlbl2 : c2.1 = 1 + (B.len + 1) := by
    have hl := PNP.BinaryTapeCongruence.label_eq hcfg2
    simp only [exits1_app, entry, haltBlock, Block.atom_len] at hl
    simpa [Nat.add_assoc] using hl.symm
  have hstep_halt : step p c2 = none := by
    have hq_row := iHalt.2.2 0 (by decide)
    have hq_c2 : c2.1 = 0 + (enterFieldBlock.seq (B.seq (Block.atom 2))).len + 0 := by
      simp [enterFieldBlock_len, hlbl2, Nat.add_assoc]
    rw [← hq_c2] at hq_row
    simp only [step, lookup, hq_row, Option.bind_some, haltBlock, List.getElem?_cons_zero,
      constRow_get, action]
    cases c2.2.2.1 <;> simp [haltBlock]
  have hright_tape : toTape (right td_out) = toTape (initial (f x)).2 := by
    have hnone_l : Turing.ListBlank.mk [none] = Turing.ListBlank.mk ([] : List Symbol) := by
      simpa using PNP.BinaryTapeCongruence.listBlank_append ([] : List Symbol) 1
    dsimp only [td_out, right, encodeFields, blanks, initial]
    cases f x with
    | nil =>
        simp only [List.map_nil, List.nil_append, List.singleton_append, List.head?_cons,
          Option.getD_some, Option.getD_none, List.tail_cons, List.head?_nil, List.tail_nil,
          toTape, Turing.Tape.mk']
        rw [hnone_l]
        simpa using PNP.BinaryTapeCongruence.listBlank_append ([] : List Symbol) M'
    | cons b bs =>
        simp only [List.map_cons, List.cons_append, List.singleton_append, List.append_assoc,
          List.nil_append, List.head?_cons, Option.getD_some, List.tail_cons, toTape,
          Turing.Tape.mk']
        have hr_eq : bs.map some ++ none :: List.replicate M' none =
            bs.map some ++ List.replicate (M' + 1) none := by simp [List.replicate_succ]
        rw [hr_eq, hnone_l, PNP.BinaryTapeCongruence.listBlank_append (bs.map some) (M' + 1)]
  have ht_eq : toTape c2.2 = toTape (initial (f x)).2 := by
    have ht1 : toTape c2.2 = toTape (right td_out) := by injection hcfg2 with _ ht; exact ht.symm
    exact ht1.trans hright_tape
  exact ⟨1 + (tB + 1), by omega, c2, execComp s0 (execComp hex1 hex2), hstep_halt, ht_eq⟩

/-- `evaluateWord` soundness for `transducerProg B` with explicit entry blank padding:
for any `fuel ≥ bound x.length + 2`, `evaluateWord (transducerProg B) x fuel = some (f x)`. -/
theorem evaluateWord_transducerProg_pad {B : Block 1} (hB_pos : 0 < B.len) (f : Word → Word)
    (pad bound : Nat → Nat) (x : Word)
    (hrun : ∀ {p base exits}, Installed B p base exits →
      ∃ t M', t ≤ bound x.length ∧
        Executes (step p) (base, [], none, encodeFields [x] ++ blanks (pad x.length))
          t (exits 0, [], none, encodeFields [f x] ++ blanks M'))
    {fuel : Nat} (hfuel : bound x.length + 2 ≤ fuel) :
    evaluateWord (transducerProg B) x fuel = some (f x) := by
  obtain ⟨t, ht, final, hex, hhalt, htape⟩ := transducerProg_eval_pad hB_pos f pad bound x hrun
  have hrun_eq : boundedRun (transducerProg B) fuel (initial x) = (final, t) := by
    rw [boundedRun_eq]
    exact run_of_executes_to_halt _ hex hhalt fuel (Nat.le_trans ht hfuel)
  simp only [evaluateWord, hrun_eq, haltWord, hhalt, readHeadAndRight_eq_of_toTape_eq htape,
    readHeadAndRight_initial]

/-- `evaluateWord` soundness for `transducerProg B` with zero initial padding. -/
theorem evaluateWord_transducerProg {B : Block 1} (hB_pos : 0 < B.len) (f : Word → Word)
    (bound : Nat → Nat)
    (hrun : ∀ {p base exits} (M : Nat), Installed B p base exits →
      ∀ x : Word, ∃ t M', t ≤ bound x.length ∧
        Executes (step p) (base, [], none, encodeFields [x] ++ blanks M)
          t (exits 0, [], none, encodeFields [f x] ++ blanks M'))
    (x : Word) {fuel : Nat} (hfuel : bound x.length + 2 ≤ fuel) :
    evaluateWord (transducerProg B) x fuel = some (f x) :=
  evaluateWord_transducerProg_pad hB_pos f (fun _ => 0) bound x (fun hi => hrun 0 hi x) hfuel

/-! ### Section 4B: Pure-`Bool` Prefix-Free Word-List Codec (`packWords` / `unpackWords`) -/

/-- Prefix-free encoding of a single binary word: maps each bit `b` to `[true, b]` and appends a
terminating sentinel `false`. -/
def encodeWordBits (w : Word) : Word :=
  w.flatMap (fun b => [true, b]) ++ [false]

/-- Length of `encodeWordBits w` is exactly `2 * w.length + 1`. -/
@[simp] theorem encodeWordBits_length (w : Word) : (encodeWordBits w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [encodeWordBits, List.flatMap_cons, List.cons_append, List.nil_append,
        List.length_cons] at ih ⊢
      omega

/-- Body prefix of `packWords`: prefixes each encoded word with `true` without the final list
terminator `false`. -/
def packWordsBody : List Word → Word
  | [] => []
  | w :: ws => true :: encodeWordBits w ++ packWordsBody ws

/-- `packWordsBody` distributes over list concatenation. -/
@[simp] theorem packWordsBody_append (a b : List Word) :
    packWordsBody (a ++ b) = packWordsBody a ++ packWordsBody b := by
  induction a with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append, packWordsBody, ih, List.append_assoc]

/-- Prefix-free Boolean encoding of a list of binary words: prefixes each encoded word with `true`
and terminates the list with a trailing `false`. -/
def packWords (ws : List Word) : Word :=
  packWordsBody ws ++ [false]

/-- Encoding the empty list produces `[false]`. -/
@[simp] theorem packWords_nil : packWords [] = [false] := rfl

/-- Unfolding equation for `packWords` on a nonempty list `w :: ws`. -/
theorem packWords_cons (w : Word) (ws : List Word) :
    packWords (w :: ws) = true :: encodeWordBits w ++ packWords ws := by
  simp only [packWords, packWordsBody, List.cons_append, List.append_assoc]

/-- Length bound on `packWordsBody ws` when every element has length at most `B`. -/
theorem packWordsBody_length_le (ws : List Word) (B : Nat) (h : ∀ w ∈ ws, w.length ≤ B) :
    (packWordsBody ws).length ≤ ws.length * (2 * B + 2) := by
  induction ws with
  | nil => simp [packWordsBody]
  | cons w ws ih =>
      have hw := h w List.mem_cons_self
      have hws := ih fun u hu => h u (List.mem_cons_of_mem w hu)
      simp only [packWordsBody, List.cons_append, List.length_cons, List.length_append,
        encodeWordBits_length]
      rw [Nat.succ_mul ws.length]
      omega

/-- Length bound on `packWords ws` when every element has length at most `B`. -/
theorem packWords_length_le (ws : List Word) (B : Nat) (h : ∀ w ∈ ws, w.length ≤ B) :
    (packWords ws).length ≤ ws.length * (2 * B + 2) + 1 := by
  have hb := packWordsBody_length_le ws B h
  simp only [packWords, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Auxiliary prefix decoder for `encodeWordBits`, returning the decoded word and unconsumed tail. -/
def unpackWordBitsAux : Word → Option (Word × Word)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: [] => none
  | true :: b :: rest =>
      match unpackWordBitsAux rest with
      | none => none
      | some (w, rem) => some (b :: w, rem)

/-- Fuel-bounded decoder for `packWords`. -/
def unpackWordsAux : Nat → Word → Option (List Word)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: [] => some []
  | _ + 1, false :: _ :: _ => none
  | fuel + 1, true :: rest =>
      match unpackWordBitsAux rest with
      | none => none
      | some (w, rem) =>
          match unpackWordsAux fuel rem with
          | none => none
          | some ws => some (w :: ws)

/-- Total computable decoder inverting `packWords`. -/
def unpackWords (xs : Word) : Option (List Word) :=
  unpackWordsAux (xs.length + 1) xs

/-- `unpackWordBitsAux` recovers `(w, rest)` from `encodeWordBits w ++ rest`. -/
@[simp] theorem unpackWordBitsAux_encodeWordBits (w rest : Word) :
    unpackWordBitsAux (encodeWordBits w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [encodeWordBits, List.flatMap_cons, List.cons_append, List.nil_append,
        List.append_assoc, unpackWordBitsAux] at ih ⊢
      rw [ih]

private theorem unpackWordsAux_packWords (ws : List Word) :
    ∀ fuel : Nat, ws.length < fuel → unpackWordsAux fuel (packWords ws) = some ws := by
  induction ws with
  | nil =>
      intro fuel hf
      rcases fuel with _ | fuel
      · exact absurd hf (Nat.not_lt_zero _)
      · rfl
  | cons w ws ih =>
      intro fuel hf
      rcases fuel with _ | fuel
      · exact absurd hf (Nat.not_lt_zero _)
      · rw [packWords_cons]
        simp only [List.cons_append, unpackWordsAux, unpackWordBitsAux_encodeWordBits]
        rw [ih fuel (Nat.lt_of_succ_lt_succ hf)]

private theorem length_le_packWords_length (ws : List Word) : ws.length < (packWords ws).length := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
      rw [packWords_cons, List.cons_append, List.length_cons, List.length_cons, List.length_append]
      exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih) (Nat.succ_le_succ (Nat.le_add_left _ _))

/-- Exact left-inverse property: `unpackWords (packWords ws) = some ws` for every word list `ws`. -/
@[simp] theorem unpackWords_packWords (ws : List Word) :
    unpackWords (packWords ws) = some ws :=
  unpackWordsAux_packWords ws ((packWords ws).length + 1)
    (Nat.lt_succ_of_lt (length_le_packWords_length ws))

/-- Injectivity of `packWords`. -/
theorem packWords_injective {ws₁ ws₂ : List Word} (h : packWords ws₁ = packWords ws₂) :
    ws₁ = ws₂ := by
  have h1 := congrArg unpackWords h
  simp only [unpackWords_packWords, Option.some.injEq] at h1
  exact h1

/-! ### Section 4C: Cook–Levin Defect Formula and Constructive GST Candidate List -/

/-- Number of Boolean variables in the Cook–Levin local-defect formula for candidate `w` at
input length `m`. -/
abbrev clDefectVarCount (w m : Nat) : Nat :=
  clVarCount (defectRecognizerProg w) m (defectRecCap w m)

/-- Direct Cook–Levin formula satisfiable iff candidate `w` has a local defect of length `m`. -/
abbrev clDefectFormula (w m : Nat) : Formula (clDefectVarCount w m) :=
  clFormula (defectRecognizerProg w) m (defectRecCap w m)

/-- Canonical bit encoding of `clDefectFormula w m`. -/
def clDefectFormulaWord (w m : Nat) : Word :=
  SATCertificate.encodeFormula (clDefectFormula w m)

/-- Polynomial leading coefficient bounding `(clDefectFormulaWord w m).length`. -/
def clDefectLenConst (w : Nat) : Nat :=
  clOutPolyConst (defectRecognizerProg w) * (defectRecognizerConst w + 5) ^ 4

/-- Polynomial degree bounding `(clDefectFormulaWord w m).length` as a function of `m + 1`. -/
def clDefectLenDeg (w : Nat) : Nat :=
  4 * clockedPairDeg w + 4

/-- Polynomial bit-length upper bound for `clDefectFormulaWord w m`. -/
theorem clDefectFormulaWord_length_le (w m : Nat) :
    (clDefectFormulaWord w m).length ≤ clDefectLenConst w * (m + 1) ^ clDefectLenDeg w := by
  have h1 := clFormula_encode_length_le (defectRecognizerProg w) m (defectRecCap w m)
  have h1m : 1 ≤ m + 1 := Nat.succ_pos m
  have hTk1 := Nat.pow_le_pow_right h1m (by omega : clockedPairDeg w ≤ clockedPairDeg w + 1)
  have hmp := Nat.le_self_pow (Nat.add_one_ne_zero (clockedPairDeg w)) (m + 1)
  have h1p := Nat.one_le_pow (clockedPairDeg w + 1) (m + 1) h1m
  have hU : m + defectRecCap w m + 3 ≤ (defectRecognizerConst w + 5) * (m + 1) ^ (clockedPairDeg w + 1) := by
    have hTc := Nat.mul_le_mul_left (defectRecognizerConst w + 2) hTk1
    dsimp only [defectRecCap]
    rw [show defectRecognizerConst w + 5 = (defectRecognizerConst w + 2) + 3 by omega,
      Nat.add_mul (defectRecognizerConst w + 2) 3,
      show 3 * (m + 1) ^ (clockedPairDeg w + 1) =
        (m + 1) ^ (clockedPairDeg w + 1) + 2 * (m + 1) ^ (clockedPairDeg w + 1) by omega]
    clear * - hTc hmp h1p; omega
  have h4 := Nat.mul_le_mul_left (clOutPolyConst (defectRecognizerProg w)) (Nat.pow_le_pow_left hU 4)
  rw [Nat.mul_pow, ← Nat.pow_mul, show (clockedPairDeg w + 1) * 4 = clDefectLenDeg w by
    dsimp only [clDefectLenDeg]; omega, ← Nat.mul_assoc] at h4
  exact Nat.le_trans h1 h4

/-- Variable-count lower bound `clDefectVarCount w m + 2 < (clDefectFormulaWord w m).length`. -/
theorem clDefectVarCount_add_two_lt_length (w m : Nat) :
    clDefectVarCount w m + 2 < (clDefectFormulaWord w m).length := by
  have hb := SATCertificate.encodeBody_length_ge_two (clDefectFormula w m)
  simp only [clDefectFormulaWord, SATCertificate.encodeFormula, List.length_append,
    SATCertificate.unary_length]
  omega

/-- Lower bound `4 * m ≤ clDefectVarCount w m` (so even 4x bit-level restriction stays within
`(clDefectFormulaWord w m).length`). -/
theorem four_mul_le_clDefectVarCount (w m : Nat) : 4 * m ≤ clDefectVarCount w m := by
  have hstride : 4 * m ≤ clStride (defectRecognizerProg w) m (defectRecCap w m) := by
    simp only [clStride, clW]; omega
  have h1 : clStride (defectRecognizerProg w) m (defectRecCap w m) ≤
      (defectRecCap w m + 1) * clStride (defectRecognizerProg w) m (defectRecCap w m) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  simp only [clDefectVarCount, clVarCount]; omega

/-- Semantic equivalence: `clDefectFormulaWord w m` is satisfiable iff candidate `w` has a local
defect on some `m`-bit word `xs`. -/
theorem satWord_clDefectFormulaWord_iff (w m : Nat) :
    satWord (clDefectFormulaWord w m) = true ↔
      ∃ xs : Word, xs.length = m ∧ hasLocalDefect w xs = true := by
  simp only [clDefectFormulaWord, satWord_encodeFormula_iff, clDefectFormula, clDefectVarCount]
  rw [clFormula_satisfiable_iff]
  refine exists_congr fun xs => and_congr_right fun hxs => ?_
  rw [← hxs, defectRecognizerProg_spec w xs]
  simp only [Option.some.injEq]

/-- Explicit polynomial-size GST refuter candidate list computed by the clocked `BinaryMachine`
for candidate `w` at defect length `m`: runs `clDefectVarCount w m` rounds of downward
self-reduction on `clDefectFormulaWord w m`, then appends `x = assign.take m` and both bit-level
1-variable restrictions `SATUniversalSearch.restrictWord false x` and
`SATUniversalSearch.restrictWord true x`. -/
def clRefuterCandidates (w m : Nat) : List Word :=
  let φ := clDefectFormulaWord w m
  let res := selfReduceWord w (clDefectVarCount w m) φ
  let x := res.1.take m
  res.2 ++ [x, SATUniversalSearch.restrictWord false x, SATUniversalSearch.restrictWord true x]

/-- Exact candidate count `(clRefuterCandidates w m).length = clDefectVarCount w m + 3`. -/
theorem clRefuterCandidates_length (w m : Nat) :
    (clRefuterCandidates w m).length = clDefectVarCount w m + 3 := by
  simp only [clRefuterCandidates, List.length_append, selfReduceWord_visited_length,
    List.length_cons, List.length_nil]

/-- The candidate list has at most `(clDefectFormulaWord w m).length` entries. -/
theorem clRefuterCandidates_length_le (w m : Nat) :
    (clRefuterCandidates w m).length ≤ (clDefectFormulaWord w m).length := by
  rw [clRefuterCandidates_length]
  have := clDefectVarCount_add_two_lt_length w m
  omega

/-- Every word in `UniformSATRefuter.defectCandidates x` belongs to the unconditional 3-element
list `[x, SATUniversalSearch.restrictWord false x, SATUniversalSearch.restrictWord true x]`. -/
theorem defectCandidates_subset_searchTriple (x y : Word) (hy : y ∈ defectCandidates x) :
    y ∈ [x, SATUniversalSearch.restrictWord false x, SATUniversalSearch.restrictWord true x] := by
  rw [defectCandidates_eq] at hy
  rcases hev : evalFormulaNat x 0 with _ | b0 <;> rw [hev] at hy
  · simp only [List.mem_singleton] at hy; subst hy; exact List.mem_cons_self
  · dsimp only at hy
    by_cases hhd : (x.head? == some true) = true
    · simp only [hhd, ↓reduceIte] at hy
      have hhd_eq : x.head? = some true := by simpa using hhd
      rw [refuterRestrict_eq_searchRestrict hev hhd_eq false,
        refuterRestrict_eq_searchRestrict hev hhd_eq true] at hy
      exact hy
    · simp only [hhd, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hy
      subst hy; exact List.mem_cons_self

/-- Every candidate word emitted by `clRefuterCandidates w m` has bit-length at most
`(clDefectFormulaWord w m).length`. -/
theorem clRefuterCandidates_mem_length_le (w m : Nat) :
    ∀ y ∈ clRefuterCandidates w m, y.length ≤ (clDefectFormulaWord w m).length := by
  intro y hy
  simp only [clRefuterCandidates, clDefectFormulaWord, selfReduceWord_encodeFormula,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  have hlt := clDefectVarCount_add_two_lt_length w m
  have h4m := four_mul_le_clDefectVarCount w m
  have htake : ((candidateSelfReduce w (clDefectFormula w m)).1.take m).length ≤ m :=
    List.length_take_le _ _
  rcases hy with hvis | rfl | rfl | rfl
  · exact Nat.le_of_lt (candidateSelfReduce_visited_length_lt w (clDefectFormula w m) y hvis)
  · simp only [clDefectFormulaWord] at hlt ⊢; omega
  · have hr := searchRestrictWord_length_le false ((candidateSelfReduce w (clDefectFormula w m)).1.take m)
    simp only [clDefectFormulaWord] at hlt ⊢; omega
  · have hr := searchRestrictWord_length_le true ((candidateSelfReduce w (clDefectFormula w m)).1.take m)
    simp only [clDefectFormulaWord] at hlt ⊢; omega

/-- Explicit 3-candidate local-defect extraction: whenever `hasLocalDefect w xs = true`,
either `w` errs on `xs` directly, or `xs = SATCertificate.encodeFormula f` for an
`(n + 1)`-variable formula `f` and `w` errs on at least one of its two 1-bit restrictions
`f.restrict false` or `f.restrict true`. -/
theorem defect_yields_explicit_member_of_three {w : Nat} {xs : Word}
    (hdef : hasLocalDefect w xs = true) :
    CodedClockedFamily.run w xs ≠ some (satWord xs) ∨
      ∃ (n : Nat) (f : Formula (n + 1)), xs = SATCertificate.encodeFormula f ∧
        (CodedClockedFamily.run w (SATCertificate.encodeFormula (f.restrict false)) ≠
          some (satWord (SATCertificate.encodeFormula (f.restrict false))) ∨
         CodedClockedFamily.run w (SATCertificate.encodeFormula (f.restrict true)) ≠
          some (satWord (SATCertificate.encodeFormula (f.restrict true)))) := by
  rcases (hasLocalDefect_iff w xs).mp hdef with ⟨hnone, hne⟩ | ⟨n, f, hd, hlt⟩
  · exact Or.inl (by rwa [satWord_malformed hnone])
  · obtain rfl := SATCertificate.decodeFormula_sound hd
    cases n with
    | zero =>
        refine Or.inl fun hrun => ?_
        have hok : LocalCorrectness.localTest (candidateRun w) f = true :=
          (LocalCorrectness.localTest_zero_iff (candidateRun w) f).mpr
            (by simpa [candidateRun, satWord_encodeFormula, sat] using hrun)
        rw [hok] at hlt; cases hlt
    | succ n =>
        if h0 : CodedClockedFamily.run w (SATCertificate.encodeFormula f) =
            some (satWord (SATCertificate.encodeFormula f)) then
          if hf : CodedClockedFamily.run w (SATCertificate.encodeFormula (f.restrict false)) =
              some (satWord (SATCertificate.encodeFormula (f.restrict false))) then
            if ht : CodedClockedFamily.run w (SATCertificate.encodeFormula (f.restrict true)) =
                some (satWord (SATCertificate.encodeFormula (f.restrict true))) then
              have hok : LocalCorrectness.localTest (candidateRun w) f = true :=
                (LocalCorrectness.localTest_succ_iff (candidateRun w) n f).mpr
                  ⟨sat (f.restrict false), sat (f.restrict true),
                    by simpa [candidateRun] using hf, by simpa [candidateRun] using ht,
                    by simpa [candidateRun, sat] using h0⟩
              rw [hok] at hlt; cases hlt
            else exact Or.inr ⟨n, f, rfl, Or.inr ht⟩
          else exact Or.inr ⟨n, f, rfl, Or.inl hf⟩
        else exact Or.inl h0

private theorem defect_triple_mem_cf {w : Nat} {x : Word} (hdef : hasLocalDefect w x = true) :
    ∃ y ∈ [x, SATUniversalSearch.restrictWord false x, SATUniversalSearch.restrictWord true x],
      CodedClockedFamily.run w y ≠ some (satWord y) := by
  rcases defect_yields_explicit_member_of_three hdef with h0 | ⟨n, f, rfl, h1 | h2⟩
  · exact ⟨x, List.mem_cons_self, h0⟩
  · refine ⟨SATCertificate.encodeFormula (f.restrict false), ?_, h1⟩
    rw [SATUniversalSearch.restrictWord_encodeFormula f false]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · refine ⟨SATCertificate.encodeFormula (f.restrict true), ?_, h2⟩
    rw [SATUniversalSearch.restrictWord_encodeFormula f true]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem clRefuter_complete_aux {w m T : Nat} (p : Program)
    (hspec : ∀ xs : Word, xs.length = m →
      BinaryMachine.evaluate p xs T = some (hasLocalDefect w xs))
    (hdef : ∃ xs : Word, xs.length = m ∧ hasLocalDefect w xs = true) :
    let φ := SATCertificate.encodeFormula (clFormula p m T)
    let res := selfReduceWord w (clVarCount p m T) φ
    let x := res.1.take m
    ∃ y ∈ res.2 ++ [x, SATUniversalSearch.restrictWord false x,
      SATUniversalSearch.restrictWord true x],
      CodedClockedFamily.run w y ≠ some (satWord y) := by
  have hsatF : FiniteSearch.Satisfiable (clFormula p m T) := by
    rw [clFormula_satisfiable_iff]
    obtain ⟨xs, hxs, hd⟩ := hdef
    exact ⟨xs, hxs, by rw [hspec xs hxs, hd]⟩
  have hsatW : satWord (SATCertificate.encodeFormula (clFormula p m T)) = true :=
    (satWord_encodeFormula_iff (clFormula p m T)).mpr hsatF
  rw [satWord_encodeFormula] at hsatW
  dsimp only
  rw [selfReduceWord_encodeFormula]
  rcases selfReduce_dichotomy w (clFormula p m T) hsatW with heval | ⟨y, hy, _, hne⟩
  · have hfn : lookupBits (candidateSelfReduce w (clFormula p m T)).1 =
        (fun i : Fin (clVarCount p m T) =>
          (candidateSelfReduce w (clFormula p m T)).1.getD i.1 false) :=
      funext fun i => by simp [lookupBits, List.getD_eq_getElem?_getD]
    have heval' : (clFormula p m T).eval
        (fun i => (candidateSelfReduce w (clFormula p m T)).1.getD i.1 false) = true := by
      rw [← hfn]; exact heval
    obtain ⟨htake, hev_m⟩ := clFormula_eval_extract_take
      (candidateSelfReduce_assign_length w (clFormula p m T)) heval'
    have hdef_take : hasLocalDefect w
        ((candidateSelfReduce w (clFormula p m T)).1.take m) = true := by
      rw [hspec _ htake] at hev_m
      exact Option.some.inj hev_m
    obtain ⟨y, hy, hne⟩ := defect_triple_mem_cf hdef_take
    exact ⟨y, List.mem_append_right _ hy, hne⟩
  · exact ⟨y, List.mem_append_left _ hy, hne⟩

/-- Completeness of `clRefuterCandidates w m`: whenever candidate `w` has a local defect at length
`m`, `clRefuterCandidates w m` contains an explicit word `y` of length at most
`(clDefectFormulaWord w m).length` on which `CodedClockedFamily.run w y ≠ some (satWord y)`. -/
theorem clRefuterCandidates_complete {w m : Nat}
    (hdef : ∃ xs : Word, xs.length = m ∧ hasLocalDefect w xs = true) :
    ∃ y ∈ clRefuterCandidates w m,
      y.length ≤ (clDefectFormulaWord w m).length ∧
        CodedClockedFamily.run w y ≠ some (satWord y) := by
  obtain ⟨y, hy, hne⟩ := clRefuter_complete_aux (p := defectRecognizerProg w) (T := defectRecCap w m)
    (fun xs hxs => by rw [← hxs]; exact defectRecognizerProg_spec w xs) hdef
  have hmem : y ∈ clRefuterCandidates w m := hy
  exact ⟨y, hmem, clRefuterCandidates_mem_length_le w m y hmem, hne⟩

/-! ### Section 4D: Streaming DFAs and Explicit Polynomial-Time `gstListFromWordBlock` -/

/-- Relocatable `Block 1` wrapper running `SATUniversalSearch.streamTransduceWord stepFn k_mid`
at field offset `k_pre` while preserving all prefix fields. -/
def streamTransduceAt {K : Nat} (k_pre k_mid : Nat)
    (stepFn : Fin K → Bool → Fin K × Word) : Block 1 :=
  SATUniversalSearch.acrossFields1 k_pre
    ((SATUniversalSearch.streamTransduceWord stepFn k_mid).retarget (fun _ => 0))

/-- `streamTransduceAt` has strictly positive state count. -/
@[simp] theorem streamTransduceAt_len_pos {K : Nat} (k_pre k_mid : Nat)
    (stepFn : Fin K → Bool → Fin K × Word) :
    0 < (streamTransduceAt k_pre k_mid stepFn).len := by
  unfold streamTransduceAt
  rw [SATUniversalSearch.acrossFields1_len]
  exact Nat.add_pos_right _ (Nat.add_pos_left
    (by simp only [Block.retarget_len, SATUniversalSearch.streamTransduceWord, Block.seq_len,
      Block.atom_len]; omega) _)

/-- Coarse linear-time step wrapper for `pushFieldIrred k` under tape-size cap `S`. -/
theorem gs_push_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (ws : List Word) {k S : Nat} (hk : ws.length = k) (hF : fieldsCost ws ≤ S)
    (h : Installed (pushFieldIrred k) p base exits) (M : Nat) :
    ∃ t M', t ≤ 3 * S + 2 ∧
      Executes (step p) (base, [], none, encodeFields ws ++ blanks M) t
        (exits 0, [], none, encodeFields (ws ++ [[]]) ++ blanks M') := by
  obtain ⟨t, M', ht, hex⟩ := pushFieldIrred_exec ws hk h [] M
  exact ⟨t, M', by clear * - ht hF; omega, hex⟩

private theorem gs_const_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (ws : List Word) (w cs out : Word) {k S : Nat} (hk : ws.length = k)
    (hF : fieldsCost (ws ++ [w]) ≤ S) (hcs : cs.length ≤ S) (hout : w ++ cs = out)
    (h : Installed (appendConstIrred k cs) p base exits) (M : Nat) :
    ∃ t M', t ≤ 7 * S + 5 ∧
      Executes (step p) (base, [], none, encodeFields (ws ++ [w]) ++ blanks M) t
        (exits 0, [], none, encodeFields (ws ++ [out]) ++ blanks M') := by
  subst hout; obtain ⟨t, M', ht, hex⟩ := appendConstIrred_exec ws w cs hk h [] M
  have h1 : fieldsCost ws ≤ S := by rw [fc_app] at hF; omega
  have h2 : w.length ≤ S := by rw [fc_app, fc_cons] at hF; omega
  exact ⟨t, M', by clear * - ht h1 h2 hcs; omega, hex⟩

/-- Coarse quadratic-time step wrapper for `mapScanIrred k_pre k_mid f` under tape-size cap `S`. -/
theorem gs_scan_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (pre mid : List Word) (f : Bool → Word) (w dst out : Word)
    {k_pre k_mid S : Nat} (hp : pre.length = k_pre) (hm : mid.length = k_mid)
    (hmb : max (f false).length (f true).length + 1 ≤ 5) (hS : 12 ≤ S)
    (hF : fieldsCost (pre ++ (w :: (mid ++ [dst]))) ≤ S) (hout : dst ++ w.flatMap f = out)
    (h : Installed (mapScanIrred k_pre k_mid f) p base exits) (M : Nat) :
    ∃ t M', t ≤ 25 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ (w :: (mid ++ [dst]))) ++ blanks M) t
        (exits 0, [], none, encodeFields (pre ++ (w :: (mid ++ [out]))) ++ blanks M') := by
  subst hout; obtain ⟨t, M', ht, hex⟩ := mapScanIrred_exec pre mid f w dst hp hm h [] M
  have h1 : fieldsCost pre ≤ S := by simp only [fc_app] at hF; omega
  have h2 : w.length ≤ S := by simp only [fc_app, fc_cons] at hF; omega
  have h3 : fieldsCost mid ≤ S := by simp only [fc_app, fc_cons] at hF; omega
  have h4 : dst.length ≤ S := by simp only [fc_app, fc_cons, fieldsCost] at hF; omega
  set mb := max (f false).length (f true).length + 1
  change t ≤ 2 * fieldsCost pre + (w.length + 1) *
      (2 * w.length + 2 * fieldsCost mid + 2 * (dst.length + w.length * mb) + 3 * mb + 16) at ht
  have hinner : 2 * w.length + 2 * fieldsCost mid + 2 * (dst.length + w.length * mb) + 3 * mb + 16 ≤
      16 * S + 31 := by
    have hwm := Nat.mul_le_mul h2 hmb; clear * - h2 h3 h4 hmb hwm; omega
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right h2 1) hinner
  have hsq : 2 * S + (S + 1) * (16 * S + 31) ≤ 25 * S ^ 2 := by
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS
    have heq : 2 * S + (S + 1) * (16 * S + 31) = 16 * (S * S) + 49 * S + 31 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm S 16 S]; omega
    rw [heq, Nat.pow_two]; omega
  exact ⟨t, M', by clear * - ht h1 hmul hsq; omega, hex⟩

/-- Coarse quadratic-time step wrapper for `streamTransduceAt k_pre k_mid stepFn` under cap `S`. -/
theorem gs_stream_exec {p : Program} {K : Nat} (hK : 0 < K)
    (stepFn : Fin K → Bool → Fin K × Word) {mB : Nat}
    (hmB : ∀ (s : Fin K) (b : Bool), (stepFn s b).2.length ≤ mB) (hmB4 : mB ≤ 4)
    (pre mid : List Word) (src acc out : Word) {k_pre k_mid S : Nat}
    (hp : pre.length = k_pre) (hm : mid.length = k_mid) (hS : 12 ≤ S)
    (hF : fieldsCost (pre ++ (src :: (mid ++ [acc]))) ≤ S)
    (hout : (src.foldl (streamFoldStep stepFn) (⟨0, hK⟩, acc)).2 = out)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (streamTransduceAt k_pre k_mid stepFn) p base exits) (M : Nat) :
    ∃ t M', t ≤ 25 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ (src :: (mid ++ [acc]))) ++ blanks M) t
        (exits 0, [], none, encodeFields (pre ++ (src :: (mid ++ [out]))) ++ blanks M') := by
  subst hp; subst hm; subst hout
  unfold streamTransduceAt at h
  have h1 : fieldsCost pre ≤ S := by simp only [fc_app] at hF; omega
  have h2 : src.length ≤ S := by simp only [fc_app, fc_cons] at hF; omega
  have h3 : fieldsCost mid ≤ S := by simp only [fc_app, fc_cons] at hF; omega
  have h4 : acc.length ≤ S := by simp only [fc_app, fc_cons, fieldsCost] at hF; omega
  obtain ⟨t, R', ht, ⟨M', rfl⟩, hex⟩ := SATUniversalSearch.acrossFields1_exists pre h
    (L := []) (R := encodeFields (src :: (mid ++ [acc])) ++ blanks M)
    (P := fun R' => ∃ M', R' = encodeFields
      (src :: (mid ++ [(src.foldl (streamFoldStep stepFn) (⟨0, hK⟩, acc)).2])) ++ blanks M')
    (Bnd := (src.length + 1) * (2 * src.length + 2 * fieldsCost mid +
      2 * (acc.length + src.length * (mB + 1)) + 3 * (mB + 1) + 16))
    (fun hi => by
      obtain ⟨ts, Ms, hts, exs⟩ :=
        SATUniversalSearch.streamTransduceWord_exec hK stepFn mid hmB hi.retarget src acc
          (SATUniversalSearch.leftStack pre []) M
      have hposS : 0 < ((SATUniversalSearch.streamTransduceWord stepFn mid.length).retarget
          (fun _ : Fin K => (0 : Fin 1))).len := by
        simp only [Block.retarget_len, SATUniversalSearch.streamTransduceWord, Block.seq_len,
          Block.atom_len]; omega
      exact ⟨ts, _, hts, ⟨Ms, rfl⟩, by rw [entry_of_pos hposS]; exact exs⟩)
  have hposA : 0 < (SATUniversalSearch.acrossFields1 pre.length
      ((SATUniversalSearch.streamTransduceWord stepFn mid.length).retarget (fun _ => 0))).len :=
    streamTransduceAt_len_pos pre.length mid.length stepFn
  rw [entry_of_pos hposA, ef_app, ef_app] at hex
  have hinner : 2 * src.length + 2 * fieldsCost mid +
      2 * (acc.length + src.length * (mB + 1)) + 3 * (mB + 1) + 16 ≤ 16 * S + 31 := by
    have hwm := Nat.mul_le_mul h2 (by omega : mB + 1 ≤ 5); clear * - h2 h3 h4 hmB4 hwm; omega
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right h2 1) hinner
  have hsq : 2 * S + (S + 1) * (16 * S + 31) ≤ 25 * S ^ 2 := by
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS
    have heq : 2 * S + (S + 1) * (16 * S + 31) = 16 * (S * S) + 49 * S + 31 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm S 16 S]; omega
    rw [heq, Nat.pow_two]; omega
  exact ⟨t, M', by clear * - ht h1 hmul hsq; omega, hex⟩

private theorem gs_restrict_exec {p : Program} (b : Bool) (pre : List Word) (q : Word)
    {k S : Nat} (hk : pre.length = k) (hS : 12 ≤ S)
    (hF : fieldsCost (pre ++ [q]) ≤ S) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (SATUniversalSearch.acrossFields1 k (restrictQueryBlock b)) p base exits)
    (M : Nat) :
    ∃ t M', t ≤ 250 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [q]) ++ blanks M) t
        (exits 0, [], none,
          encodeFields (pre ++ [SATUniversalSearch.restrictWord b q]) ++ blanks M') := by
  subst hk
  have h1 : fieldsCost pre ≤ S := by rw [fc_app] at hF; omega
  have h2 : q.length ≤ S := by rw [fc_app, fc_cons] at hF; omega
  obtain ⟨t, R', ht, ⟨M', rfl⟩, hex⟩ := SATUniversalSearch.acrossFields1_exists pre h
    (L := []) (R := encodeFields [q] ++ blanks M)
    (P := fun R' => ∃ M', R' = encodeFields [SATUniversalSearch.restrictWord b q] ++ blanks M')
    (Bnd := 80 * (q.length + 5) ^ 2)
    (fun hi => by
      obtain ⟨tr, Mr, htr, exr⟩ := restrictQueryBlock_exec b hi q (SATUniversalSearch.leftStack pre []) M
      exact ⟨tr, _, htr, ⟨Mr, rfl⟩, by rw [entry_of_pos (restrictQueryBlock_len_pos b)]; exact exr⟩)
  have hpos : 0 < (SATUniversalSearch.acrossFields1 pre.length (restrictQueryBlock b)).len := by
    rw [SATUniversalSearch.acrossFields1_len]
    exact Nat.add_pos_right _ (Nat.add_pos_left (restrictQueryBlock_len_pos b) _)
  rw [entry_of_pos hpos, ef_app, ef_app] at hex
  have hq5 : (q.length + 5) ^ 2 ≤ 3 * S ^ 2 := by
    have hle : q.length + 5 ≤ S + 5 := by omega
    have hsq := Nat.pow_le_pow_left hle 2
    have h3s : (S + 5) ^ 2 ≤ 3 * S ^ 2 := by
      have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS
      rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      clear * - hss hS; omega
    exact Nat.le_trans hsq h3s
  have hlin : 2 * S ≤ S ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_trans (by omega) (Nat.mul_le_mul_right S hS)
  exact ⟨t, M', by clear * - ht h1 hq5 hlin; omega, hex⟩

/-- Coarse quadratic-time step wrapper for `dropMiddleFields k_pre k_drop` under tape-size cap `S`. -/
theorem gs_drop_exec {p : Program} (pre mid : List Word) (out : Word)
    {k_pre k_drop S : Nat} (hp : pre.length = k_pre) (hm : mid.length = k_drop)
    (hS : 12 ≤ S) (hF : fieldsCost (pre ++ mid ++ [out]) ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (dropMiddleFields k_pre k_drop) p base exits) (M : Nat) :
    ∃ t M', t ≤ (k_drop + 1) * 30 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ mid ++ [out]) ++ blanks M) t
        (exits 0, [], none, encodeFields (pre ++ [out]) ++ blanks M') := by
  obtain ⟨t, M', ht, hex⟩ := dropMiddleFields_exec pre hp out k_drop mid hm M h
  have h1 : fieldsCost pre + fieldsCost mid ≤ S := by simp only [fc_app] at hF; omega
  have h2 : out.length ≤ S := by simp only [fc_app, fc_cons] at hF; omega
  set F0 := fieldsCost pre + fieldsCost mid
  have hmul := Nat.mul_le_mul (by omega : F0 + 2 ≤ S + 2)
    (by omega : 8 * F0 + 6 * out.length + 24 ≤ 14 * S + 24)
  have hsq : 2 * F0 + (F0 + 2) * (8 * F0 + 6 * out.length + 24) + 1 ≤ 30 * S ^ 2 := by
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS
    have heq : (S + 2) * (14 * S + 24) = 14 * (S * S) + 52 * S + 48 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm S 14 S]; omega
    rw [Nat.pow_two]; clear * - h1 hmul hss heq hS; omega
  have hkd := Nat.mul_le_mul_left (k_drop + 1) hsq
  rw [← Nat.mul_assoc] at hkd
  exact ⟨t, M', Nat.le_trans ht hkd, hex⟩

/-- 2-state DFA copying the leading `true` run of a `SATCertificate.unary n ++ body` formula word. -/
def unaryPrefixStep : Fin 2 → Bool → Fin 2 × Word
  | ⟨0, _⟩, true => (⟨0, by decide⟩, [true])
  | ⟨0, _⟩, false => (⟨1, by decide⟩, [])
  | ⟨_ + 1, _⟩, _ => (⟨1, by decide⟩, [])

/-- `unaryPrefixStep` extracts `List.replicate n true` from `SATCertificate.unary n ++ body`. -/
theorem foldl_unaryPrefixStep (n : Nat) (body acc : Word) :
    ((SATCertificate.unary n ++ body).foldl (streamFoldStep unaryPrefixStep)
      (⟨0, by decide⟩, acc)).2 = acc ++ List.replicate n true := by
  have hdead : ∀ (xs acc : Word),
      (xs.foldl (streamFoldStep unaryPrefixStep) (⟨1, by decide⟩, acc)).2 = acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons b bs ih => intro acc; simpa [streamFoldStep, unaryPrefixStep] using ih acc
  induction n generalizing acc with
  | zero =>
      simp only [SATCertificate.unary, List.replicate_zero, List.nil_append, List.cons_append,
        List.foldl_cons, streamFoldStep, unaryPrefixStep, List.append_nil, hdead]
  | succ n ih =>
      simp only [SATCertificate.unary, List.replicate_succ, List.cons_append, List.foldl_cons,
        streamFoldStep, unaryPrefixStep]
      simpa only [SATCertificate.unary, List.append_assoc, List.singleton_append] using
        ih (acc ++ [true])

/-- 3-state DFA decoding the first `encodeWordBits`-encoded word from `encodeWordBits a ++ rest`. -/
def extractFirstStep : Fin 3 → Bool → Fin 3 × Word
  | ⟨0, _⟩, true => (⟨1, by decide⟩, [])
  | ⟨0, _⟩, false => (⟨2, by decide⟩, [])
  | ⟨1, _⟩, b => (⟨0, by decide⟩, [b])
  | ⟨_ + 2, _⟩, _ => (⟨2, by decide⟩, [])

/-- `extractFirstStep` extracts `a` from `encodeWordBits a ++ rest`. -/
theorem foldl_extractFirstStep (a rest acc : Word) :
    ((encodeWordBits a ++ rest).foldl (streamFoldStep extractFirstStep)
      (⟨0, by decide⟩, acc)).2 = acc ++ a := by
  have hdead : ∀ (xs acc : Word),
      (xs.foldl (streamFoldStep extractFirstStep) (⟨2, by decide⟩, acc)).2 = acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons b bs ih => intro acc; simpa [streamFoldStep, extractFirstStep] using ih acc
  induction a generalizing acc with
  | nil =>
      simp only [encodeWordBits, List.flatMap_nil, List.nil_append, List.cons_append,
        List.foldl_cons, streamFoldStep, extractFirstStep, List.append_nil, hdead]
  | cons b bs ih =>
      simp only [encodeWordBits, List.flatMap_cons, List.cons_append, List.nil_append,
        List.append_assoc, List.foldl_cons, streamFoldStep, extractFirstStep]
      simpa only [encodeWordBits, List.append_assoc, List.singleton_append] using ih (acc ++ [b])

/-- 3-state DFA copying the raw bit-pairs `a.flatMap (fun b => [true, b])` of the first
`encodeWordBits`-encoded word (omitting its terminating `false`). -/
def extractFirstRawStep : Fin 3 → Bool → Fin 3 × Word
  | ⟨0, _⟩, true => (⟨1, by decide⟩, [true])
  | ⟨0, _⟩, false => (⟨2, by decide⟩, [])
  | ⟨1, _⟩, b => (⟨0, by decide⟩, [b])
  | ⟨_ + 2, _⟩, _ => (⟨2, by decide⟩, [])

/-- `extractFirstRawStep` extracts `a.flatMap (fun b => [true, b])` from `encodeWordBits a ++ rest`. -/
theorem foldl_extractFirstRawStep (a rest acc : Word) :
    ((encodeWordBits a ++ rest).foldl (streamFoldStep extractFirstRawStep)
      (⟨0, by decide⟩, acc)).2 = acc ++ a.flatMap (fun b => [true, b]) := by
  have hdead : ∀ (xs acc : Word),
      (xs.foldl (streamFoldStep extractFirstRawStep) (⟨2, by decide⟩, acc)).2 = acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons b bs ih => intro acc; simpa [streamFoldStep, extractFirstRawStep] using ih acc
  induction a generalizing acc with
  | nil =>
      simp only [encodeWordBits, List.flatMap_nil, List.nil_append, List.cons_append,
        List.foldl_cons, streamFoldStep, extractFirstRawStep, List.append_nil, hdead]
  | cons b bs ih =>
      simp only [encodeWordBits, List.flatMap_cons, List.cons_append, List.nil_append,
        List.append_assoc, List.foldl_cons, streamFoldStep, extractFirstRawStep]
      simpa only [encodeWordBits, List.append_assoc, List.cons_append, List.nil_append] using
        ih (acc ++ [true] ++ [b])

/-- 5-state DFA skipping `encodeWordBits a` and decoding the second word `b` from
`encodeWordBits a ++ encodeWordBits b ++ rest`. -/
def extractSecondStep : Fin 5 → Bool → Fin 5 × Word
  | ⟨0, _⟩, true => (⟨1, by decide⟩, [])
  | ⟨0, _⟩, false => (⟨2, by decide⟩, [])
  | ⟨1, _⟩, _ => (⟨0, by decide⟩, [])
  | ⟨2, _⟩, true => (⟨3, by decide⟩, [])
  | ⟨2, _⟩, false => (⟨4, by decide⟩, [])
  | ⟨3, _⟩, b => (⟨2, by decide⟩, [b])
  | ⟨_ + 4, _⟩, _ => (⟨4, by decide⟩, [])

/-- `extractSecondStep` extracts `b` from `encodeWordBits a ++ encodeWordBits b ++ rest`. -/
theorem foldl_extractSecondStep (a b rest acc : Word) :
    ((encodeWordBits a ++ encodeWordBits b ++ rest).foldl (streamFoldStep extractSecondStep)
      (⟨0, by decide⟩, acc)).2 = acc ++ b := by
  have hdead : ∀ (xs acc : Word),
      (xs.foldl (streamFoldStep extractSecondStep) (⟨4, by decide⟩, acc)).2 = acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons c cs ih => intro acc; simpa [streamFoldStep, extractSecondStep] using ih acc
  have h2 : ∀ (u r acc : Word),
      ((encodeWordBits u ++ r).foldl (streamFoldStep extractSecondStep) (⟨2, by decide⟩, acc)).2 =
        acc ++ u := by
    intro u; induction u with
    | nil =>
        intro r acc
        simp only [encodeWordBits, List.flatMap_nil, List.nil_append, List.cons_append,
          List.foldl_cons, streamFoldStep, extractSecondStep, List.append_nil, hdead]
    | cons c cs ih =>
        intro r acc
        simp only [encodeWordBits, List.flatMap_cons, List.cons_append, List.nil_append,
          List.append_assoc, List.foldl_cons, streamFoldStep, extractSecondStep]
        simpa only [encodeWordBits, List.append_assoc, List.singleton_append] using ih r (acc ++ [c])
  have h1 : ∀ (u r acc : Word),
      (encodeWordBits u ++ r).foldl (streamFoldStep extractSecondStep) (⟨0, by decide⟩, acc) =
        r.foldl (streamFoldStep extractSecondStep) (⟨2, by decide⟩, acc) := by
    intro u; induction u with
    | nil =>
        intro r acc
        simp only [encodeWordBits, List.flatMap_nil, List.nil_append, List.cons_append,
          List.foldl_cons, streamFoldStep, extractSecondStep, List.append_nil]
    | cons c cs ih =>
        intro r acc
        simp only [encodeWordBits, List.flatMap_cons, List.cons_append, List.nil_append,
          List.append_assoc, List.foldl_cons, streamFoldStep, extractSecondStep, List.append_nil]
        simpa only [encodeWordBits, List.append_assoc, List.singleton_append] using ih r acc
  rw [List.append_assoc, h1 a (encodeWordBits b ++ rest) acc, h2 b rest acc]

/-- 5-state DFA skipping `encodeWordBits a ++ encodeWordBits b` and copying the trailing suffix
`rest` verbatim. -/
def extractThirdRawStep : Fin 5 → Bool → Fin 5 × Word
  | ⟨0, _⟩, true => (⟨1, by decide⟩, [])
  | ⟨0, _⟩, false => (⟨2, by decide⟩, [])
  | ⟨1, _⟩, _ => (⟨0, by decide⟩, [])
  | ⟨2, _⟩, true => (⟨3, by decide⟩, [])
  | ⟨2, _⟩, false => (⟨4, by decide⟩, [])
  | ⟨3, _⟩, _ => (⟨2, by decide⟩, [])
  | ⟨_ + 4, _⟩, b => (⟨4, by decide⟩, [b])

/-- `extractThirdRawStep` extracts `rest` verbatim from `encodeWordBits a ++ encodeWordBits b ++ rest`. -/
theorem foldl_extractThirdRawStep (a b rest acc : Word) :
    ((encodeWordBits a ++ encodeWordBits b ++ rest).foldl (streamFoldStep extractThirdRawStep)
      (⟨0, by decide⟩, acc)).2 = acc ++ rest := by
  have hcopy : ∀ (xs acc : Word),
      (xs.foldl (streamFoldStep extractThirdRawStep) (⟨4, by decide⟩, acc)).2 = acc ++ xs := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons c cs ih =>
        intro acc
        simp only [List.foldl_cons, streamFoldStep, extractThirdRawStep]
        simpa only [List.append_assoc, List.singleton_append] using ih (acc ++ [c])
  have h2 : ∀ (u r acc : Word),
      (encodeWordBits u ++ r).foldl (streamFoldStep extractThirdRawStep) (⟨2, by decide⟩, acc) =
        r.foldl (streamFoldStep extractThirdRawStep) (⟨4, by decide⟩, acc) := by
    intro u; induction u with
    | nil =>
        intro r acc
        simp only [encodeWordBits, List.flatMap_nil, List.nil_append, List.cons_append,
          List.foldl_cons, streamFoldStep, extractThirdRawStep, List.append_nil]
    | cons c cs ih =>
        intro r acc
        simp only [encodeWordBits, List.flatMap_cons, List.cons_append, List.nil_append,
          List.append_assoc, List.foldl_cons, streamFoldStep, extractThirdRawStep, List.append_nil]
        simpa only [encodeWordBits, List.append_assoc, List.singleton_append] using ih r acc
  have h1 : ∀ (u r acc : Word),
      (encodeWordBits u ++ r).foldl (streamFoldStep extractThirdRawStep) (⟨0, by decide⟩, acc) =
        r.foldl (streamFoldStep extractThirdRawStep) (⟨2, by decide⟩, acc) := by
    intro u; induction u with
    | nil =>
        intro r acc
        simp only [encodeWordBits, List.flatMap_nil, List.nil_append, List.cons_append,
          List.foldl_cons, streamFoldStep, extractThirdRawStep, List.append_nil]
    | cons c cs ih =>
        intro r acc
        simp only [encodeWordBits, List.flatMap_cons, List.cons_append, List.nil_append,
          List.append_assoc, List.foldl_cons, streamFoldStep, extractThirdRawStep, List.append_nil]
        simpa only [encodeWordBits, List.append_assoc, List.singleton_append] using ih r acc
  rw [List.append_assoc, h1 a (encodeWordBits b ++ rest) acc, h2 b rest acc, hcopy rest acc]

/-- Encodes a self-reduction loop state `(assign, cur, vis)` into a single tape field. -/
def packSRState (assign cur : Word) (vis : List Word) : Word :=
  encodeWordBits assign ++ encodeWordBits cur ++ packWordsBody vis

/-- Pure single-round downward self-reduction step on `(assign, cur, vis)`: appends the chosen bit
to `assign` iff `recAssign = true`, always records `q0 = restrictWord false cur` in `vis`. -/
def srPureStep (w : Nat) (recAssign : Bool) (st : Word × Word × List Word) :
    Word × Word × List Word :=
  let q0 := SATUniversalSearch.restrictWord false st.2.1
  if CodedClockedFamily.run w q0 == some true then
    (if recAssign then st.1 ++ [false] else st.1, q0, st.2.2 ++ [q0])
  else
    (if recAssign then st.1 ++ [true] else st.1,
     SATUniversalSearch.restrictWord true st.2.1,
     st.2.2 ++ [q0])

private theorem srPureStep_false_iter (w : Nat) :
    ∀ {n : Nat} (f : Formula n) (a : Word) (vis : List Word),
      ∃ curEnd : Word,
        (srPureStep w false)^[n] (a, SATCertificate.encodeFormula f, vis) =
          (a, curEnd, vis ++ (candidateSelfReduce w f).2) := by
  intro n; induction n with
  | zero => intro f a vis; exact ⟨SATCertificate.encodeFormula f, by simp [candidateSelfReduce]⟩
  | succ n ih =>
      intro f a vis
      rw [Function.iterate_succ_apply]
      dsimp only [srPureStep, candidateSelfReduce]
      rw [SATUniversalSearch.restrictWord_encodeFormula f false,
        SATUniversalSearch.restrictWord_encodeFormula f true]
      by_cases hr : (CodedClockedFamily.run w (SATCertificate.encodeFormula (f.restrict false)) ==
          some true) = true
      · simp only [hr, ↓reduceIte, Bool.false_eq_true]
        obtain ⟨ce, hce⟩ := ih (f.restrict false) a (vis ++ [SATCertificate.encodeFormula (f.restrict false)])
        exact ⟨ce, by simpa only [List.append_assoc, List.singleton_append] using hce⟩
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨ce, hce⟩ := ih (f.restrict true) a (vis ++ [SATCertificate.encodeFormula (f.restrict false)])
        exact ⟨ce, by simpa only [List.append_assoc, List.singleton_append] using hce⟩

private theorem srPureStep_true_iter (w : Nat) :
    ∀ (k : Nat) {n : Nat}, k ≤ n → ∀ (f : Formula n) (a : Word) (vis : List Word),
      ∃ (g : Formula (n - k)),
        (SATCertificate.encodeFormula g).length ≤ (SATCertificate.encodeFormula f).length ∧
        (srPureStep w true)^[k] (a, SATCertificate.encodeFormula f, vis) =
          (a ++ (candidateSelfReduce w f).1.take k,
           SATCertificate.encodeFormula g,
           vis ++ (candidateSelfReduce w f).2.take k) ∧
        (candidateSelfReduce w f).2 =
          (candidateSelfReduce w f).2.take k ++ (candidateSelfReduce w g).2 := by
  intro k; induction k with
  | zero =>
      intro n _ f a vis
      exact ⟨f, le_rfl, by simp, by simp⟩
  | succ k ih =>
      intro n _hk f a vis
      rcases n with _ | n
      · omega
      · rw [Nat.succ_sub_succ, Function.iterate_succ_apply]
        dsimp only [srPureStep, candidateSelfReduce]
        rw [SATUniversalSearch.restrictWord_encodeFormula f false,
          SATUniversalSearch.restrictWord_encodeFormula f true]
        by_cases hr : (CodedClockedFamily.run w (SATCertificate.encodeFormula (f.restrict false)) ==
            some true) = true
        · simp only [hr, ↓reduceIte]
          obtain ⟨g, hglen, hiter, hvis⟩ :=
            ih (by omega : k ≤ n) (f.restrict false) (a ++ [false])
              (vis ++ [SATCertificate.encodeFormula (f.restrict false)])
          refine ⟨g, Nat.le_trans hglen (Nat.le_of_lt (encodeFormula_restrict_length_lt f false)),
            by simpa only [List.take_succ_cons, List.append_assoc, List.singleton_append] using hiter,
            ?_⟩
          simpa only [List.take_succ_cons, List.cons_append] using
            congrArg (SATCertificate.encodeFormula (f.restrict false) :: ·) hvis
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨g, hglen, hiter, hvis⟩ :=
            ih (by omega : k ≤ n) (f.restrict true) (a ++ [true])
              (vis ++ [SATCertificate.encodeFormula (f.restrict false)])
          refine ⟨g, Nat.le_trans hglen (Nat.le_of_lt (encodeFormula_restrict_length_lt f true)),
            by simpa only [List.take_succ_cons, List.append_assoc, List.singleton_append] using hiter,
            ?_⟩
          simpa only [List.take_succ_cons, List.cons_append] using
            congrArg (SATCertificate.encodeFormula (f.restrict false) :: ·) hvis

private theorem srPureStep_step_preserves {w : Nat} (recAssign : Bool) {k : Nat}
    (g : Formula (k + 1)) (a : Word) (vis : List Word) :
    ∃ (g' : Formula k),
      (SATCertificate.encodeFormula g').length < (SATCertificate.encodeFormula g).length ∧
      srPureStep w recAssign (a, SATCertificate.encodeFormula g, vis) =
        (if recAssign then
          a ++ [!(CodedClockedFamily.run w (SATCertificate.encodeFormula (g.restrict false)) == some true)]
         else a,
         SATCertificate.encodeFormula g',
         vis ++ [SATCertificate.encodeFormula (g.restrict false)]) := by
  dsimp only [srPureStep]
  rw [SATUniversalSearch.restrictWord_encodeFormula g false,
    SATUniversalSearch.restrictWord_encodeFormula g true]
  by_cases hr : (CodedClockedFamily.run w (SATCertificate.encodeFormula (g.restrict false)) ==
      some true) = true
  · exact ⟨g.restrict false, encodeFormula_restrict_length_lt g false, by simp [hr]⟩
  · exact ⟨g.restrict true, encodeFormula_restrict_length_lt g true, by simp [hr]⟩

/-- Append `encodeWordBits w` (`w.flatMap (fun b => [true, b]) ++ [false]`) from field `k_pre`
onto the trailing field `k_dst = k_pre + k_mid + 1`. -/
def appendBareEncodedBlock (k_pre k_mid k_dst : Nat) : Block 1 :=
  (mapScanIrred k_pre k_mid (fun b => [true, b])).seq (appendConstIrred k_dst [false])

/-- `appendBareEncodedBlock` has strictly positive state count. -/
@[simp] theorem appendBareEncodedBlock_len_pos (k_pre k_mid k_dst : Nat) :
    0 < (appendBareEncodedBlock k_pre k_mid k_dst).len := by
  unfold appendBareEncodedBlock; exact Nat.add_pos_left (mapScanIrred_len_pos _ _ _) _

private theorem appendBareEncodedBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (pre mid : List Word) (w dst : Word) {k_pre k_mid k_dst S : Nat}
    (hp : pre.length = k_pre) (hm : mid.length = k_mid) (hd : k_dst = k_pre + k_mid + 1)
    (hS : 12 ≤ S) (hF : fieldsCost (pre ++ [w] ++ mid ++ [dst ++ encodeWordBits w]) ≤ S)
    (h : Installed (appendBareEncodedBlock k_pre k_mid k_dst) p base exits) (M : Nat) :
    ∃ t M', t ≤ 30 * S ^ 2 ∧
      Executes (step p)
        (base, [], none, encodeFields (pre ++ [w] ++ mid ++ [dst]) ++ blanks M) t
        (exits 0, [], none,
          encodeFields (pre ++ [w] ++ mid ++ [dst ++ encodeWordBits w]) ++ blanks M') := by
  subst hp; subst hm; subst hd
  have hlin : 7 * S + 5 ≤ S ^ 2 := by
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS; rw [Nat.pow_two]; omega
  let mid1 := dst ++ w.flatMap (fun b => [true, b])
  have hfc0 : fieldsCost (pre ++ [w] ++ mid ++ [dst]) ≤ S := by
    simp only [fc_app, fc_cons, fc_nil, List.length_append, encodeWordBits_length] at hF ⊢; omega
  have hfc1 : fieldsCost (pre ++ [w] ++ mid ++ [mid1]) ≤ S := by
    simp only [fc_app, fc_cons, fc_nil, mid1, List.length_append, encodeWordBits,
      List.length_cons, List.length_nil] at hF ⊢; omega
  have h1_eq : pre ++ (w :: (mid ++ [dst])) = pre ++ [w] ++ mid ++ [dst] := by
    simp [List.append_assoc]
  have h2_eq : pre ++ (w :: (mid ++ [mid1])) = pre ++ [w] ++ mid ++ [mid1] := by
    simp [List.append_assoc]
  have hlen_pre : (pre ++ [w] ++ mid).length = pre.length + mid.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  unfold appendBareEncodedBlock at h
  refine step_fs_mono (by clear * - hlin; omega)
    (step_fs_seq (appendConstIrred_len_pos _ _) h
      (pre ++ [w] ++ mid ++ [dst]) (pre ++ [w] ++ mid ++ [mid1])
      (pre ++ [w] ++ mid ++ [dst ++ encodeWordBits w]) M (25 * S ^ 2) (7 * S + 5)
      (fun hi => by
        rw [← h1_eq, ← h2_eq]
        exact gs_scan_exec pre mid (fun b => [true, b]) w dst mid1 rfl rfl (by decide) hS
          (by rw [h1_eq]; exact hfc0) rfl hi M)
      (fun M1 hi => gs_const_exec (pre ++ [w] ++ mid) mid1 [false] (dst ++ encodeWordBits w)
        hlen_pre hfc1 (by simp; omega) (by simp [mid1, encodeWordBits, List.append_assoc]) hi M1))

attribute [irreducible] appendBareEncodedBlock

/-- Append `true :: encodeWordBits w` from field `k_pre` onto trailing field `k_dst`. -/
def appendTaggedWordBlock (k_pre k_mid k_dst : Nat) : Block 1 :=
  (appendConstIrred k_dst [true]).seq (appendBareEncodedBlock k_pre k_mid k_dst)

/-- `appendTaggedWordBlock` has strictly positive state count. -/
@[simp] theorem appendTaggedWordBlock_len_pos (k_pre k_mid k_dst : Nat) :
    0 < (appendTaggedWordBlock k_pre k_mid k_dst).len := by
  unfold appendTaggedWordBlock; exact Nat.add_pos_left (appendConstIrred_len_pos _ _) _

private theorem appendTaggedWordBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (pre mid : List Word) (w dst : Word) {k_pre k_mid k_dst S : Nat}
    (hp : pre.length = k_pre) (hm : mid.length = k_mid) (hd : k_dst = k_pre + k_mid + 1)
    (hS : 12 ≤ S)
    (hF : fieldsCost (pre ++ [w] ++ mid ++ [dst ++ (true :: encodeWordBits w)]) ≤ S)
    (h : Installed (appendTaggedWordBlock k_pre k_mid k_dst) p base exits) (M : Nat) :
    ∃ t M', t ≤ 35 * S ^ 2 ∧
      Executes (step p)
        (base, [], none, encodeFields (pre ++ [w] ++ mid ++ [dst]) ++ blanks M) t
        (exits 0, [], none,
          encodeFields (pre ++ [w] ++ mid ++ [dst ++ (true :: encodeWordBits w)]) ++ blanks M') := by
  subst hp; subst hm; subst hd
  have hlin : 7 * S + 5 ≤ S ^ 2 := by
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS; rw [Nat.pow_two]; omega
  have hfc0 : fieldsCost (pre ++ [w] ++ mid ++ [dst]) ≤ S := by
    simp only [fc_app, fc_cons, fc_nil, List.length_append, List.length_cons] at hF ⊢; omega
  have hlen_pre : (pre ++ [w] ++ mid).length = pre.length + mid.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have heq_out : (dst ++ [true]) ++ encodeWordBits w = dst ++ (true :: encodeWordBits w) := by
    simp [List.append_assoc]
  unfold appendTaggedWordBlock at h
  refine step_fs_mono (by clear * - hlin; omega)
    (step_fs_seq (appendBareEncodedBlock_len_pos _ _ _) h
      (pre ++ [w] ++ mid ++ [dst]) (pre ++ [w] ++ mid ++ [dst ++ [true]])
      (pre ++ [w] ++ mid ++ [dst ++ (true :: encodeWordBits w)]) M (7 * S + 5) (30 * S ^ 2)
      (fun hi => gs_const_exec (pre ++ [w] ++ mid) dst [true] (dst ++ [true]) hlen_pre hfc0
        (by simp; omega) rfl hi M)
      (fun M1 hi => by
        rw [← heq_out]
        exact appendBareEncodedBlock_exec pre mid w (dst ++ [true]) rfl rfl rfl hS
          (by rw [heq_out]; exact hF) hi M1))

attribute [irreducible] appendTaggedWordBlock

/-- Push a copy of field `k_src` onto the right end `k_dst = k_src + k_mid + 1` and apply
`restrictQueryBlock b` to it in place. -/
def copyAndRestrictBlock (b : Bool) (k_src k_mid k_dst : Nat) : Block 1 :=
  (pushFieldIrred k_dst).seq <|
    (mapScanIrred k_src k_mid (fun c => [c])).seq
      (SATUniversalSearch.acrossFields1 k_dst (restrictQueryBlock b))

/-- `copyAndRestrictBlock` has strictly positive state count. -/
@[simp] theorem copyAndRestrictBlock_len_pos (b : Bool) (k_src k_mid k_dst : Nat) :
    0 < (copyAndRestrictBlock b k_src k_mid k_dst).len := by
  unfold copyAndRestrictBlock; exact Nat.add_pos_left (pushFieldIrred_len_pos _) _

private theorem copyAndRestrictBlock_exec (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (pre mid : List Word) (w : Word) {k_src k_mid k_dst S : Nat}
    (hp : pre.length = k_src) (hm : mid.length = k_mid) (hd : k_dst = k_src + k_mid + 1)
    (hS : 12 ≤ S)
    (hF : fieldsCost (pre ++ [w] ++ mid) + w.length + 4 ≤ S)
    (h : Installed (copyAndRestrictBlock b k_src k_mid k_dst) p base exits) (M : Nat) :
    ∃ t M', t ≤ 300 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [w] ++ mid) ++ blanks M) t
        (exits 0, [], none,
          encodeFields (pre ++ [w] ++ mid ++ [SATUniversalSearch.restrictWord b w]) ++ blanks M') := by
  subst hp; subst hm; subst hd
  have hlin : 3 * S + 2 ≤ S ^ 2 := by
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS; rw [Nat.pow_two]; omega
  have hlen_all : (pre ++ [w] ++ mid).length = pre.length + mid.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hfc0 : fieldsCost (pre ++ [w] ++ mid) ≤ S := by omega
  have hfc_nil : fieldsCost (pre ++ (w :: (mid ++ [[]]))) ≤ S := by
    simp only [fc_app, fc_cons, fc_nil, List.length_nil] at hF ⊢; omega
  have hfc_w : fieldsCost (pre ++ [w] ++ mid ++ [w]) ≤ S := by
    simp only [fc_app, fc_cons, fc_nil] at hF ⊢; omega
  have hac_pos : 0 < (SATUniversalSearch.acrossFields1 (pre.length + mid.length + 1)
      (restrictQueryBlock b)).len := by
    rw [SATUniversalSearch.acrossFields1_len]
    exact Nat.add_pos_right _ (Nat.add_pos_left (restrictQueryBlock_len_pos b) _)
  unfold copyAndRestrictBlock at h
  refine step_fs_mono (by clear * - hlin; omega)
    (step_fs_seq (Nat.add_pos_left (mapScanIrred_len_pos _ _ _) _) h
      (pre ++ [w] ++ mid) (pre ++ [w] ++ mid ++ [[]])
      (pre ++ [w] ++ mid ++ [SATUniversalSearch.restrictWord b w]) M
      (3 * S + 2) (25 * S ^ 2 + 250 * S ^ 2)
      (fun hi => gs_push_exec (pre ++ [w] ++ mid) hlen_all hfc0 hi M)
      (fun M1 h1 => step_fs_seq hac_pos h1
        (pre ++ [w] ++ mid ++ [[]]) (pre ++ [w] ++ mid ++ [w])
        (pre ++ [w] ++ mid ++ [SATUniversalSearch.restrictWord b w]) M1 (25 * S ^ 2) (250 * S ^ 2)
        (fun hi => by
          have heq1 : pre ++ (w :: (mid ++ [[]])) = pre ++ [w] ++ mid ++ [[]] := by
            simp [List.append_assoc]
          have heq2 : pre ++ (w :: (mid ++ [w])) = pre ++ [w] ++ mid ++ [w] := by
            simp [List.append_assoc]
          rw [← heq1, ← heq2]
          exact gs_scan_exec pre mid (fun c => [c]) w [] w rfl rfl (by decide) hS hfc_nil
            (by simp) hi M1)
        (fun M2 hi => gs_restrict_exec b (pre ++ [w] ++ mid) w hlen_all hS hfc_w hi M2)))

attribute [irreducible] copyAndRestrictBlock

/-- True-branch continuation of `srStepBlock w recAssign` (`CodedClockedFamily.run w q0 = some true`):
updates `S` on `[xs, φ, ctrM, ctrN, S, cur, q0]` with `bit = false` and `nextCur = q0`. -/
def srStepTrueBranch (recAssign : Bool) : Block 1 :=
  (pushFieldIrred 7).seq <|
    (streamTransduceAt 4 2 extractFirstRawStep).seq <|
      (appendConstIrred 7 (if recAssign then [true, false, false] else [false])).seq <|
        (appendBareEncodedBlock 6 0 7).seq <|
          (streamTransduceAt 4 2 extractThirdRawStep).seq <|
            (appendTaggedWordBlock 6 0 7).seq <|
              dropMiddleFields 4 3

/-- `srStepTrueBranch recAssign` has strictly positive state count. -/
@[simp] theorem srStepTrueBranch_len_pos (recAssign : Bool) :
    0 < (srStepTrueBranch recAssign).len := by
  unfold srStepTrueBranch; exact Nat.add_pos_left (pushFieldIrred_len_pos 7) _

/-- False-branch continuation of `srStepBlock w recAssign` (`CodedClockedFamily.run w q0 ≠ some true`):
computes `q1 = restrictWord true cur` and updates `S` with `bit = true` and `nextCur = q1`. -/
def srStepFalseBranch (recAssign : Bool) : Block 1 :=
  (copyAndRestrictBlock true 5 1 7).seq <|
    (pushFieldIrred 8).seq <|
      (streamTransduceAt 4 3 extractFirstRawStep).seq <|
        (appendConstIrred 8 (if recAssign then [true, true, false] else [false])).seq <|
          (appendBareEncodedBlock 7 0 8).seq <|
            (streamTransduceAt 4 3 extractThirdRawStep).seq <|
              (appendTaggedWordBlock 6 1 8).seq <|
                dropMiddleFields 4 4

/-- `srStepFalseBranch recAssign` has strictly positive state count. -/
@[simp] theorem srStepFalseBranch_len_pos (recAssign : Bool) :
    0 < (srStepFalseBranch recAssign).len := by
  unfold srStepFalseBranch; exact Nat.add_pos_left (copyAndRestrictBlock_len_pos _ _ _ _) _

/-- Single downward self-reduction step block on 5-field tape `[xs, φ, ctrM, ctrN, S]`: extracts
`cur`, computes `q0 = restrictWord false cur`, queries `CodedClockedFamily.run w q0`, and updates
`S` to `packSRState` of `srPureStep w recAssign (assign, cur, vis)`. -/
def srStepBlock (w : Nat) (recAssign : Bool) : Block 1 :=
  (pushFieldIrred 5).seq <|
    (streamTransduceAt 4 0 extractSecondStep).seq <|
      (copyAndRestrictBlock false 5 0 6).seq <|
        ((evalClockedPairBlock 6 w).retarget (fun i : Fin 3 => if i = 2 then 1 else 0)).seq2
          (srStepFalseBranch recAssign)
          (srStepTrueBranch recAssign)

/-- `srStepBlock w recAssign` has strictly positive state count. -/
@[simp] theorem srStepBlock_len_pos (w : Nat) (recAssign : Bool) :
    0 < (srStepBlock w recAssign).len := by
  unfold srStepBlock; exact Nat.add_pos_left (pushFieldIrred_len_pos 5) _

private theorem srStepTrueBranch_exec (recAssign : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (h : Installed (srStepTrueBranch recAssign) p base exits)
    (regs : List Word) (hregs : regs.length = 4) (assign cur q0 : Word) (vis : List Word)
    (S_cap : Nat) (hS12 : 12 ≤ S_cap)
    (hF : fieldsCost (regs ++ [packSRState assign cur vis, cur, q0]) +
      (packSRState (if recAssign then assign ++ [false] else assign) q0 (vis ++ [q0])).length + 10 ≤ S_cap)
    (M : Nat) :
    ∃ t M', t ≤ 300 * S_cap ^ 2 ∧
      Executes (step p)
        (base, [], none, encodeFields (regs ++ [packSRState assign cur vis, cur, q0]) ++ blanks M) t
        (exits 0, [], none,
          encodeFields (regs ++ [packSRState (if recAssign then assign ++ [false] else assign) q0
            (vis ++ [q0])]) ++ blanks M') := by
  set S0 := packSRState assign cur vis
  set a' := if recAssign then assign ++ [false] else assign
  let cBit : Word := if recAssign then [true, false, false] else [false]
  let p1 := assign.flatMap (fun b => [true, b])
  let p2 := p1 ++ cBit
  let p3 := p2 ++ encodeWordBits q0
  let p4 := p3 ++ packWordsBody vis
  let p5 := p4 ++ (true :: encodeWordBits q0)
  have hp2_eq : p2 = encodeWordBits a' := by
    cases recAssign <;> simp [p2, p1, cBit, a', encodeWordBits, List.flatMap_append, List.append_assoc]
  have hp5_eq : p5 = packSRState a' q0 (vis ++ [q0]) := by
    simp only [p5, p4, p3, hp2_eq, packSRState, packWordsBody_append, packWordsBody,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  have hfc_w : ∀ w : Word, w.length ≤ p5.length →
      fieldsCost (regs ++ [S0, cur, q0, w]) ≤ S_cap := fun w hw => by
    rw [hp5_eq] at hw
    have : fieldsCost (regs ++ [S0, cur, q0, w]) = fieldsCost (regs ++ [S0, cur, q0]) + w.length + 2 := by
      simp only [fc_app, fc_cons, fc_nil]; omega
    omega
  have hlen_m : p1.length ≤ p5.length ∧ p2.length ≤ p5.length ∧ p3.length ≤ p5.length ∧
      p4.length ≤ p5.length := by
    simp only [p5, p4, p3, p2, List.length_append, List.length_cons, List.length_nil]; omega
  have hlin : 3 * S_cap + 2 ≤ S_cap ^ 2 ∧ 7 * S_cap + 5 ≤ S_cap ^ 2 := by
    have hss : 12 * S_cap ≤ S_cap * S_cap := Nat.mul_le_mul_right S_cap hS12
    rw [Nat.pow_two]; omega
  have hmB1 : ∀ (s : Fin 3) (b : Bool), (extractFirstRawStep s b).2.length ≤ 1 := by
    intro s b; fin_cases s <;> cases b <;> decide
  have hmB3 : ∀ (s : Fin 5) (b : Bool), (extractThirdRawStep s b).2.length ≤ 1 := by
    intro s b; fin_cases s <;> cases b <;> decide
  unfold srStepTrueBranch at h
  rw [← hp5_eq]
  refine step_fs_mono (by clear * - hlin; omega)
    (step_fs_seq (Nat.add_pos_left (streamTransduceAt_len_pos 4 2 _) _) h
      (regs ++ [S0, cur, q0]) (regs ++ [S0, cur, q0, []]) (regs ++ [p5]) M (3 * S_cap + 2)
      (25 * S_cap ^ 2 + ((7 * S_cap + 5) + (30 * S_cap ^ 2 +
        (25 * S_cap ^ 2 + (35 * S_cap ^ 2 + 120 * S_cap ^ 2)))))
      (fun hi => by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          gs_push_exec (S := S_cap) (regs ++ [S0, cur, q0]) (by simp [hregs]) (by omega) hi M)
      fun M1 h1 => step_fs_seq (Nat.add_pos_left (appendConstIrred_len_pos 7 _) _) h1
        (regs ++ [S0, cur, q0, []]) (regs ++ [S0, cur, q0, p1]) (regs ++ [p5]) M1 (25 * S_cap ^ 2) _
        (fun hi => by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            gs_stream_exec (by decide) extractFirstRawStep hmB1 (by decide)
              regs [cur, q0] S0 [] p1 hregs rfl hS12 (by simpa [List.append_assoc] using hfc_w [] (by simp))
              (by simpa [S0, packSRState, List.append_assoc] using
                foldl_extractFirstRawStep assign (encodeWordBits cur ++ packWordsBody vis) []) hi M1)
        fun M2 h2 => step_fs_seq (Nat.add_pos_left (appendBareEncodedBlock_len_pos 6 0 7) _) h2
          (regs ++ [S0, cur, q0, p1]) (regs ++ [S0, cur, q0, p2]) (regs ++ [p5]) M2 (7 * S_cap + 5) _
          (fun hi => by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using
              gs_const_exec (regs ++ [S0, cur, q0]) p1 cBit p2
                (by simp [hregs]) (by simpa [List.append_assoc] using hfc_w p1 hlen_m.1)
                (by cases recAssign <;> simp [cBit] <;> omega) rfl hi M2)
          fun M3 h3 => step_fs_seq (Nat.add_pos_left (streamTransduceAt_len_pos 4 2 _) _) h3
            (regs ++ [S0, cur, q0, p2]) (regs ++ [S0, cur, q0, p3]) (regs ++ [p5]) M3 (30 * S_cap ^ 2) _
            (fun hi => by
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                appendBareEncodedBlock_exec (regs ++ [S0, cur]) [] q0 p2
                  (by simp [hregs]) rfl rfl hS12 (by simpa [List.append_assoc] using hfc_w p3 hlen_m.2.2.1) hi M3)
            fun M4 h4 => step_fs_seq (Nat.add_pos_left (appendTaggedWordBlock_len_pos 6 0 7) _) h4
              (regs ++ [S0, cur, q0, p3]) (regs ++ [S0, cur, q0, p4]) (regs ++ [p5]) M4 (25 * S_cap ^ 2) _
              (fun hi => by
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                  gs_stream_exec (by decide) extractThirdRawStep hmB3 (by decide)
                    regs [cur, q0] S0 p3 p4 hregs rfl hS12
                    (by simpa [List.append_assoc] using hfc_w p3 hlen_m.2.2.1)
                    (by simpa [S0, packSRState] using
                      foldl_extractThirdRawStep assign cur (packWordsBody vis) p3) hi M4)
              fun M5 h5 => step_fs_seq (dropMiddleFields_len_pos 4 3) h5
                (regs ++ [S0, cur, q0, p4]) (regs ++ [S0, cur, q0, p5]) (regs ++ [p5]) M5
                (35 * S_cap ^ 2) (120 * S_cap ^ 2)
                (fun hi => by
                  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                    appendTaggedWordBlock_exec (regs ++ [S0, cur]) [] q0 p4
                      (by simp [hregs]) rfl rfl hS12 (by simpa [List.append_assoc] using hfc_w p5 le_rfl) hi M5)
                fun M6 hi => by
                  simpa only [List.append_assoc, List.cons_append, List.nil_append,
                    List.length_cons, List.length_nil] using
                    gs_drop_exec regs [S0, cur, q0] p5 hregs rfl hS12
                      (by simpa [List.append_assoc] using hfc_w p5 le_rfl) hi M6)

private theorem srStepFalseBranch_exec (recAssign : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (h : Installed (srStepFalseBranch recAssign) p base exits)
    (regs : List Word) (hregs : regs.length = 4) (assign cur q0 : Word) (vis : List Word)
    (S_cap : Nat) (hS12 : 12 ≤ S_cap)
    (hF : fieldsCost (regs ++ [packSRState assign cur vis, cur, q0]) +
      (SATUniversalSearch.restrictWord true cur).length + cur.length +
      (packSRState (if recAssign then assign ++ [true] else assign)
        (SATUniversalSearch.restrictWord true cur) (vis ++ [q0])).length + 20 ≤ S_cap)
    (M : Nat) :
    ∃ t M', t ≤ 600 * S_cap ^ 2 ∧
      Executes (step p)
        (base, [], none, encodeFields (regs ++ [packSRState assign cur vis, cur, q0]) ++ blanks M) t
        (exits 0, [], none,
          encodeFields (regs ++ [packSRState (if recAssign then assign ++ [true] else assign)
            (SATUniversalSearch.restrictWord true cur) (vis ++ [q0])]) ++ blanks M') := by
  set S0 := packSRState assign cur vis
  set q1 := SATUniversalSearch.restrictWord true cur
  set a' := if recAssign then assign ++ [true] else assign
  let cBit : Word := if recAssign then [true, true, false] else [false]
  let p1 := assign.flatMap (fun b => [true, b])
  let p2 := p1 ++ cBit
  let p3 := p2 ++ encodeWordBits q1
  let p4 := p3 ++ packWordsBody vis
  let p5 := p4 ++ (true :: encodeWordBits q0)
  have hp2_eq : p2 = encodeWordBits a' := by
    cases recAssign <;> simp [p2, p1, cBit, a', encodeWordBits, List.flatMap_append, List.append_assoc]
  have hp5_eq : p5 = packSRState a' q1 (vis ++ [q0]) := by
    simp only [p5, p4, p3, hp2_eq, packSRState, packWordsBody_append, packWordsBody,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  have hfc_q1 : fieldsCost (regs ++ [S0, cur, q0, q1]) ≤ S_cap := by
    have : fieldsCost (regs ++ [S0, cur, q0, q1]) =
        fieldsCost (regs ++ [S0, cur, q0]) + q1.length + 2 := by
      simp only [fc_app, fc_cons, fc_nil]; omega
    omega
  have hfc_w : ∀ w : Word, w.length ≤ p5.length →
      fieldsCost (regs ++ [S0, cur, q0, q1, w]) ≤ S_cap := fun w hw => by
    rw [hp5_eq] at hw
    have : fieldsCost (regs ++ [S0, cur, q0, q1, w]) =
        fieldsCost (regs ++ [S0, cur, q0]) + q1.length + 2 + w.length + 2 := by
      simp only [fc_app, fc_cons, fc_nil]; omega
    omega
  have hlen_m : p1.length ≤ p5.length ∧ p2.length ≤ p5.length ∧ p3.length ≤ p5.length ∧
      p4.length ≤ p5.length := by
    simp only [p5, p4, p3, p2, List.length_append, List.length_cons, List.length_nil]; omega
  have hlin : 3 * S_cap + 2 ≤ S_cap ^ 2 ∧ 7 * S_cap + 5 ≤ S_cap ^ 2 := by
    have hss : 12 * S_cap ≤ S_cap * S_cap := Nat.mul_le_mul_right S_cap hS12
    rw [Nat.pow_two]; omega
  have hmB1 : ∀ (s : Fin 3) (b : Bool), (extractFirstRawStep s b).2.length ≤ 1 := by
    intro s b; fin_cases s <;> cases b <;> decide
  have hmB3 : ∀ (s : Fin 5) (b : Bool), (extractThirdRawStep s b).2.length ≤ 1 := by
    intro s b; fin_cases s <;> cases b <;> decide
  unfold srStepFalseBranch at h
  rw [← hp5_eq]
  refine step_fs_mono (by clear * - hlin; omega)
    (step_fs_seq (Nat.add_pos_left (pushFieldIrred_len_pos 8) _) h
      (regs ++ [S0, cur, q0]) (regs ++ [S0, cur, q0, q1]) (regs ++ [p5]) M (300 * S_cap ^ 2)
      ((3 * S_cap + 2) + (25 * S_cap ^ 2 + ((7 * S_cap + 5) + (30 * S_cap ^ 2 +
        (25 * S_cap ^ 2 + (35 * S_cap ^ 2 + 150 * S_cap ^ 2))))))
      (fun hi => by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          copyAndRestrictBlock_exec true (regs ++ [S0]) [q0] cur
            (by simp [hregs]) rfl rfl hS12 (by simpa [List.append_assoc] using (by omega :
              fieldsCost (regs ++ [S0, cur, q0]) + cur.length + 4 ≤ S_cap)) hi M)
      fun M1 h1 => step_fs_seq (Nat.add_pos_left (streamTransduceAt_len_pos 4 3 _) _) h1
        (regs ++ [S0, cur, q0, q1]) (regs ++ [S0, cur, q0, q1, []]) (regs ++ [p5]) M1 (3 * S_cap + 2) _
        (fun hi => by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            gs_push_exec (S := S_cap) (regs ++ [S0, cur, q0, q1]) (by simp [hregs]) hfc_q1 hi M1)
        fun M2 h2 => step_fs_seq (Nat.add_pos_left (appendConstIrred_len_pos 8 _) _) h2
          (regs ++ [S0, cur, q0, q1, []]) (regs ++ [S0, cur, q0, q1, p1]) (regs ++ [p5]) M2 (25 * S_cap ^ 2) _
          (fun hi => by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using
              gs_stream_exec (by decide) extractFirstRawStep hmB1 (by decide)
                regs [cur, q0, q1] S0 [] p1 hregs rfl hS12 (by simpa [List.append_assoc] using hfc_w [] (by simp))
                (by simpa [S0, packSRState, List.append_assoc] using
                  foldl_extractFirstRawStep assign (encodeWordBits cur ++ packWordsBody vis) []) hi M2)
          fun M3 h3 => step_fs_seq (Nat.add_pos_left (appendBareEncodedBlock_len_pos 7 0 8) _) h3
            (regs ++ [S0, cur, q0, q1, p1]) (regs ++ [S0, cur, q0, q1, p2]) (regs ++ [p5]) M3 (7 * S_cap + 5) _
            (fun hi => by
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                gs_const_exec (regs ++ [S0, cur, q0, q1]) p1 cBit p2
                  (by simp [hregs]) (by simpa [List.append_assoc] using hfc_w p1 hlen_m.1)
                  (by cases recAssign <;> simp [cBit] <;> omega) rfl hi M3)
            fun M4 h4 => step_fs_seq (Nat.add_pos_left (streamTransduceAt_len_pos 4 3 _) _) h4
              (regs ++ [S0, cur, q0, q1, p2]) (regs ++ [S0, cur, q0, q1, p3]) (regs ++ [p5]) M4
              (30 * S_cap ^ 2) _
              (fun hi => by
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                  appendBareEncodedBlock_exec (regs ++ [S0, cur, q0]) [] q1 p2 (by simp [hregs])
                    rfl rfl hS12 (by simpa [List.append_assoc] using hfc_w p3 hlen_m.2.2.1) hi M4)
              fun M5 h5 => step_fs_seq (Nat.add_pos_left (appendTaggedWordBlock_len_pos 6 1 8) _) h5
                (regs ++ [S0, cur, q0, q1, p3]) (regs ++ [S0, cur, q0, q1, p4]) (regs ++ [p5]) M5
                (25 * S_cap ^ 2) _
                (fun hi => by
                  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                    gs_stream_exec (by decide) extractThirdRawStep hmB3 (by decide)
                      regs [cur, q0, q1] S0 p3 p4 hregs rfl hS12
                      (by simpa [List.append_assoc] using hfc_w p3 hlen_m.2.2.1)
                      (by simpa [S0, packSRState] using
                        foldl_extractThirdRawStep assign cur (packWordsBody vis) p3) hi M5)
                fun M6 h6 => step_fs_seq (dropMiddleFields_len_pos 4 4) h6
                  (regs ++ [S0, cur, q0, q1, p4]) (regs ++ [S0, cur, q0, q1, p5]) (regs ++ [p5]) M6
                  (35 * S_cap ^ 2) (150 * S_cap ^ 2)
                  (fun hi => by
                    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                      appendTaggedWordBlock_exec (regs ++ [S0, cur]) [q1] q0 p4
                        (by simp [hregs]) rfl rfl hS12 (by simpa [List.append_assoc] using hfc_w p5 le_rfl) hi M6)
                  fun M7 hi => by
                    simpa only [List.append_assoc, List.cons_append, List.nil_append,
                      List.length_cons, List.length_nil] using
                      gs_drop_exec regs [S0, cur, q0, q1] p5 hregs rfl hS12
                        (by simpa [List.append_assoc] using hfc_w p5 le_rfl) hi M7)

private theorem clockedPairDeg_ge_two (w : Nat) : 2 ≤ clockedPairDeg w := by
  dsimp only [clockedPairDeg, singleCodeDeg]; omega

private theorem srStepBlock_exec (w : Nat) (recAssign : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (h : Installed (srStepBlock w recAssign) p base exits)
    (regs : List Word) (hregs : regs.length = 4) (assign cur : Word) (vis : List Word)
    (F OutMax L : Nat) (hF : fieldsCost regs ≤ F)
    (hS0 : (packSRState assign cur vis).length ≤ OutMax)
    (hcur : cur.length ≤ L)
    (hq0_le : (SATUniversalSearch.restrictWord false cur).length ≤ L)
    (hq1_le : (SATUniversalSearch.restrictWord true cur).length ≤ L)
    (hS1 : (packSRState (srPureStep w recAssign (assign, cur, vis)).1
      (srPureStep w recAssign (assign, cur, vis)).2.1
      (srPureStep w recAssign (assign, cur, vis)).2.2).length ≤ OutMax)
    (M : Nat) :
    let S_cap := F + 2 * OutMax + 4 * L + 50
    let st' := srPureStep w recAssign (assign, cur, vis)
    ∃ t M', t ≤ (clockedPairConst w + 950) * S_cap ^ clockedPairDeg w ∧
      Executes (step p) (base, [], none, encodeFields (regs ++ [packSRState assign cur vis]) ++ blanks M) t
        (exits 0, [], none, encodeFields (regs ++ [packSRState st'.1 st'.2.1 st'.2.2]) ++ blanks M') := by
  dsimp only
  set S0 := packSRState assign cur vis
  set q0 := SATUniversalSearch.restrictWord false cur
  set S_cap := F + 2 * OutMax + 4 * L + 50
  set st' := srPureStep w recAssign (assign, cur, vis)
  have hS12 : 12 ≤ S_cap := by dsimp [S_cap]; omega
  have hdeg2 : 2 ≤ clockedPairDeg w := clockedPairDeg_ge_two w
  have hsq_pow : S_cap ^ 2 ≤ S_cap ^ clockedPairDeg w := Nat.pow_le_pow_right (by omega) hdeg2
  have hlin : 3 * S_cap + 2 ≤ S_cap ^ 2 := by
    have hss : 12 * S_cap ≤ S_cap * S_cap := Nat.mul_le_mul_right S_cap hS12
    rw [Nat.pow_two]; omega
  have hmB2 : ∀ (s : Fin 5) (b : Bool), (extractSecondStep s b).2.length ≤ 1 := by
    intro s b; fin_cases s <;> cases b <;> decide
  have hbr_pos : 0 < (((evalClockedPairBlock 6 w).retarget
      (fun i : Fin 3 => if i = 2 then (1 : Fin 2) else 0)).seq2
      (srStepFalseBranch recAssign) (srStepTrueBranch recAssign)).len := by
    simp only [Block.seq2_len, Block.retarget_len]
    exact Nat.add_pos_left (Nat.add_pos_left (evalClockedPairBlock_len_pos 6 w) _) _
  unfold srStepBlock at h
  refine step_fs_mono ?_ (step_fs_seq (Nat.add_pos_left (streamTransduceAt_len_pos 4 0 _) _) h
    (regs ++ [S0]) (regs ++ [S0, []]) (regs ++ [packSRState st'.1 st'.2.1 st'.2.2]) M
    (3 * S_cap + 2)
    (25 * S_cap ^ 2 + (300 * S_cap ^ 2 + (clockedPairConst w * S_cap ^ clockedPairDeg w + 600 * S_cap ^ 2)))
    (fun hi => by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gs_push_exec (S := S_cap) (regs ++ [S0]) (by simp [hregs])
          (by simp only [fc_app, fc_cons, fc_nil, S_cap]; omega) hi M)
    fun M1 h1 => step_fs_seq (Nat.add_pos_left (copyAndRestrictBlock_len_pos _ _ _ _) _) h1
      (regs ++ [S0, []]) (regs ++ [S0, cur]) (regs ++ [packSRState st'.1 st'.2.1 st'.2.2]) M1
      (25 * S_cap ^ 2) _
      (fun hi => by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          gs_stream_exec (by decide) extractSecondStep hmB2 (by decide)
            regs [] S0 [] cur hregs rfl hS12
            (by simp only [fc_app, fc_cons, fc_nil, List.length_nil, S_cap]; omega)
            (by simpa [S0, packSRState] using foldl_extractSecondStep assign cur (packWordsBody vis) [])
            hi M1)
      fun M2 h2 => step_fs_seq hbr_pos h2
        (regs ++ [S0, cur]) (regs ++ [S0, cur, q0]) (regs ++ [packSRState st'.1 st'.2.1 st'.2.2]) M2
        (300 * S_cap ^ 2) _
        (fun hi => by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            copyAndRestrictBlock_exec false (regs ++ [S0]) [] cur
              (by simp [hregs]) rfl rfl hS12
              (by simp only [fc_app, fc_cons, fc_nil, S_cap]; omega) hi M2)
        fun M3 i6 => by
          obtain ⟨iEval, iF, iT⟩ := s2p i6
          obtain ⟨t6, M6, ht6, e6⟩ := evalClockedPairBlock_exec 6 w iEval.retarget (regs ++ [S0, cur])
            (by simp [hregs]) q0 M3
          have ht6_cap : t6 ≤ clockedPairConst w * S_cap ^ clockedPairDeg w := by
            have harg : fieldsCost (regs ++ [S0, cur]) + q0.length + 1 ≤ S_cap := by
              simp only [fc_app, fc_cons, fc_nil, S_cap]; omega
            exact Nat.le_trans ht6 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
          simp only [List.append_assoc, List.cons_append, List.nil_append] at e6
          by_cases hrun : (CodedClockedFamily.run w q0 == some true) = true
          · have hrun_eq : CodedClockedFamily.run w q0 = some true := by simpa using hrun
            have hex_i : (if optBoolExit (CodedClockedFamily.run w q0) = 2 then (1 : Fin 2) else 0) = 1 := by
              rw [hrun_eq]; rfl
            simp only [hex_i, exits2_one, entry_of_pos (srStepTrueBranch_len_pos recAssign)] at e6
            have hS1' : (packSRState (if recAssign then assign ++ [false] else assign) q0 (vis ++ [q0])).length ≤
                OutMax := by simpa [st', srPureStep, q0, hrun] using hS1
            obtain ⟨t7, M7, ht7, e7⟩ := srStepTrueBranch_exec recAssign iT regs hregs assign cur q0 vis S_cap hS12
              (by simp only [fc_app, fc_cons, fc_nil, S_cap]
                  dsimp only [S0] at hS0; omega) M6
            have hst_eq : st' = (if recAssign then assign ++ [false] else assign, q0, vis ++ [q0]) := by
              simp [st', srPureStep, q0, hrun]
            rw [hst_eq]
            exact ⟨t6 + t7, M7, by clear * - ht6_cap ht7; omega, execComp e6 e7⟩
          · have hex_i : (if optBoolExit (CodedClockedFamily.run w q0) = 2 then (1 : Fin 2) else 0) = 0 := by
              rcases hr : CodedClockedFamily.run w q0 with _ | false | true
              · rfl
              · rfl
              · simp [hr] at hrun
            simp only [hex_i, exits2_zero, entry_of_pos (srStepFalseBranch_len_pos recAssign)] at e6
            have hS1' : (packSRState (if recAssign then assign ++ [true] else assign)
                (SATUniversalSearch.restrictWord true cur) (vis ++ [q0])).length ≤ OutMax := by
              simpa [st', srPureStep, q0, hrun] using hS1
            obtain ⟨t7, M7, ht7, e7⟩ := srStepFalseBranch_exec recAssign iF regs hregs assign cur q0 vis S_cap hS12
              (by simp only [fc_app, fc_cons, fc_nil, S_cap]
                  dsimp only [S0] at hS0; omega) M6
            have hst_eq : st' = (if recAssign then assign ++ [true] else assign,
                SATUniversalSearch.restrictWord true cur, vis ++ [q0]) := by
              simp [st', srPureStep, q0, hrun]
            rw [hst_eq]
            exact ⟨t6 + t7, M7, by clear * - ht6_cap ht7; omega, execComp e6 e7⟩)
  rw [Nat.add_mul]
  have h950 := Nat.mul_le_mul_left 950 hsq_pow
  clear * - hlin h950; omega

attribute [irreducible] srStepTrueBranch srStepFalseBranch srStepBlock

/-- Finalization block turning `[xs, φ, ctrM, ctrN, S]` (after both self-reduction stages) into
`[xs, packWords (clRefuterCandidates w xs.length)]`. -/
def gstFinalizeBlock : Block 1 :=
  (pushFieldIrred 5).seq <|
    (streamTransduceAt 4 0 extractFirstStep).seq <|
      (copyAndRestrictBlock false 5 0 6).seq <|
        (copyAndRestrictBlock true 5 1 7).seq <|
          (pushFieldIrred 8).seq <|
            (streamTransduceAt 4 3 extractThirdRawStep).seq <|
              (appendTaggedWordBlock 5 2 8).seq <|
                (appendTaggedWordBlock 6 1 8).seq <|
                  (appendTaggedWordBlock 7 0 8).seq <|
                    (appendConstIrred 8 [false]).seq <|
                      dropMiddleFields 1 7

/-- `gstFinalizeBlock` has strictly positive state count. -/
@[simp] theorem gstFinalizeBlock_len_pos : 0 < gstFinalizeBlock.len := by
  unfold gstFinalizeBlock; exact Nat.add_pos_left (pushFieldIrred_len_pos 5) _

private theorem gstFinalizeBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed gstFinalizeBlock p base exits)
    (xs φ ctrM ctrN cand0 curEnd : Word) (vis : List Word)
    (S_cap : Nat) (hS12 : 12 ≤ S_cap)
    (hF : fieldsCost [xs, φ, ctrM, ctrN, packSRState cand0 curEnd vis] +
      2 * cand0.length + (SATUniversalSearch.restrictWord false cand0).length +
      (SATUniversalSearch.restrictWord true cand0).length +
      (packWords (vis ++ [cand0, SATUniversalSearch.restrictWord false cand0,
        SATUniversalSearch.restrictWord true cand0])).length + 30 ≤ S_cap)
    (M : Nat) :
    ∃ t M', t ≤ 1050 * S_cap ^ 2 ∧
      Executes (step p)
        (base, [], none,
          encodeFields [xs, φ, ctrM, ctrN, packSRState cand0 curEnd vis] ++ blanks M) t
        (exits 0, [], none,
          encodeFields [xs, packWords (vis ++ [cand0,
            SATUniversalSearch.restrictWord false cand0,
            SATUniversalSearch.restrictWord true cand0])] ++ blanks M') := by
  set S0 := packSRState cand0 curEnd vis
  set r0 := SATUniversalSearch.restrictWord false cand0
  set r1 := SATUniversalSearch.restrictWord true cand0
  let o1 := packWordsBody vis
  let o2 := o1 ++ (true :: encodeWordBits cand0)
  let o3 := o2 ++ (true :: encodeWordBits r0)
  let o4 := o3 ++ (true :: encodeWordBits r1)
  let o5 := o4 ++ [false]
  have ho5_eq : o5 = packWords (vis ++ [cand0, r0, r1]) := by
    simp only [o5, o4, o3, o2, o1, packWords, packWordsBody_append, packWordsBody,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  have hlen_o : o1.length ≤ o5.length ∧ o2.length ≤ o5.length ∧ o3.length ≤ o5.length ∧
      o4.length ≤ o5.length := by
    simp only [o5, o4, o3, o2, List.length_append, List.length_cons, List.length_nil]; omega
  have hfc_o : ∀ w : Word, w.length ≤ o5.length →
      fieldsCost [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, w] ≤ S_cap := fun w hw => by
    rw [ho5_eq] at hw
    simp only [fc_cons, fc_nil] at hF ⊢; omega
  have hlin : 3 * S_cap + 2 ≤ S_cap ^ 2 ∧ 7 * S_cap + 5 ≤ S_cap ^ 2 := by
    have hss : 12 * S_cap ≤ S_cap * S_cap := Nat.mul_le_mul_right S_cap hS12
    rw [Nat.pow_two]; omega
  have hmB1 : ∀ (s : Fin 3) (b : Bool), (extractFirstStep s b).2.length ≤ 1 := by
    intro s b; fin_cases s <;> cases b <;> decide
  have hmB3 : ∀ (s : Fin 5) (b : Bool), (extractThirdRawStep s b).2.length ≤ 1 := by
    intro s b; fin_cases s <;> cases b <;> decide
  unfold gstFinalizeBlock at h
  rw [← ho5_eq]
  refine step_fs_mono (by clear * - hlin; omega)
    (step_fs_seq (Nat.add_pos_left (streamTransduceAt_len_pos 4 0 _) _) h
      [xs, φ, ctrM, ctrN, S0] [xs, φ, ctrM, ctrN, S0, []] [xs, o5] M (3 * S_cap + 2)
      (25 * S_cap ^ 2 + (300 * S_cap ^ 2 + (300 * S_cap ^ 2 + ((3 * S_cap + 2) +
        (25 * S_cap ^ 2 + (35 * S_cap ^ 2 + (35 * S_cap ^ 2 + (35 * S_cap ^ 2 +
          ((7 * S_cap + 5) + 240 * S_cap ^ 2)))))))))
      (fun hi => by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          gs_push_exec (S := S_cap) [xs, φ, ctrM, ctrN, S0] rfl (by omega) hi M)
      fun M1 h1 => step_fs_seq (Nat.add_pos_left (copyAndRestrictBlock_len_pos _ _ _ _) _) h1
        [xs, φ, ctrM, ctrN, S0, []] [xs, φ, ctrM, ctrN, S0, cand0] [xs, o5] M1 (25 * S_cap ^ 2) _
        (fun hi => by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            gs_stream_exec (by decide) extractFirstStep hmB1 (by decide)
              [xs, φ, ctrM, ctrN] [] S0 [] cand0 rfl rfl hS12
              (by simp only [List.append_assoc, List.cons_append, List.nil_append, fc_cons, fc_nil,
                    List.length_nil] at hF ⊢; omega)
              (by simpa [S0, packSRState, List.append_assoc] using
                foldl_extractFirstStep cand0 (encodeWordBits curEnd ++ packWordsBody vis) []) hi M1)
        fun M2 h2 => step_fs_seq (Nat.add_pos_left (copyAndRestrictBlock_len_pos _ _ _ _) _) h2
          [xs, φ, ctrM, ctrN, S0, cand0] [xs, φ, ctrM, ctrN, S0, cand0, r0] [xs, o5] M2
          (300 * S_cap ^ 2) _
          (fun hi => by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using
              copyAndRestrictBlock_exec false [xs, φ, ctrM, ctrN, S0] [] cand0 rfl rfl rfl hS12
                (by simp only [List.append_assoc, List.cons_append, List.nil_append, fc_cons, fc_nil] at hF ⊢
                    omega) hi M2)
          fun M3 h3 => step_fs_seq (Nat.add_pos_left (pushFieldIrred_len_pos 8) _) h3
            [xs, φ, ctrM, ctrN, S0, cand0, r0] [xs, φ, ctrM, ctrN, S0, cand0, r0, r1] [xs, o5] M3
            (300 * S_cap ^ 2) _
            (fun hi => by
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                copyAndRestrictBlock_exec true [xs, φ, ctrM, ctrN, S0] [r0] cand0 rfl rfl rfl hS12
                  (by simp only [List.append_assoc, List.cons_append, List.nil_append, fc_cons, fc_nil] at hF ⊢
                      omega) hi M3)
            fun M4 h4 => step_fs_seq (Nat.add_pos_left (streamTransduceAt_len_pos 4 3 _) _) h4
              [xs, φ, ctrM, ctrN, S0, cand0, r0, r1] [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, []]
              [xs, o5] M4 (3 * S_cap + 2) _
              (fun hi => by
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                  gs_push_exec (S := S_cap) [xs, φ, ctrM, ctrN, S0, cand0, r0, r1] rfl
                    (by simp only [fc_cons, fc_nil] at hF ⊢; omega) hi M4)
              fun M5 h5 => step_fs_seq (Nat.add_pos_left (appendTaggedWordBlock_len_pos 5 2 8) _) h5
                [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, []] [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, o1]
                [xs, o5] M5 (25 * S_cap ^ 2) _
                (fun hi => by
                  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                    gs_stream_exec (by decide) extractThirdRawStep hmB3 (by decide)
                      [xs, φ, ctrM, ctrN] [cand0, r0, r1] S0 [] o1 rfl rfl hS12
                      (by simpa using hfc_o [] (by simp))
                      (by simpa [S0, packSRState, o1] using
                        foldl_extractThirdRawStep cand0 curEnd (packWordsBody vis) []) hi M5)
                fun M6 h6 => step_fs_seq (Nat.add_pos_left (appendTaggedWordBlock_len_pos 6 1 8) _) h6
                  [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, o1] [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, o2]
                  [xs, o5] M6 (35 * S_cap ^ 2) _
                  (fun hi => by
                    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                      appendTaggedWordBlock_exec [xs, φ, ctrM, ctrN, S0] [r0, r1] cand0 o1
                        rfl rfl rfl hS12 (by simpa using hfc_o o2 hlen_o.2.1) hi M6)
                  fun M7 h7 => step_fs_seq (Nat.add_pos_left (appendTaggedWordBlock_len_pos 7 0 8) _) h7
                    [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, o2] [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, o3]
                    [xs, o5] M7 (35 * S_cap ^ 2) _
                    (fun hi => by
                      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                        appendTaggedWordBlock_exec [xs, φ, ctrM, ctrN, S0, cand0] [r1] r0 o2
                          rfl rfl rfl hS12 (by simpa using hfc_o o3 hlen_o.2.2.1) hi M7)
                    fun M8 h8 => step_fs_seq (Nat.add_pos_left (appendConstIrred_len_pos 8 _) _) h8
                      [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, o3] [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, o4]
                      [xs, o5] M8 (35 * S_cap ^ 2) _
                      (fun hi => by
                        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                          appendTaggedWordBlock_exec [xs, φ, ctrM, ctrN, S0, cand0, r0] [] r1 o3
                            rfl rfl rfl hS12 (by simpa using hfc_o o4 hlen_o.2.2.2) hi M8)
                      fun M9 h9 => step_fs_seq (dropMiddleFields_len_pos 1 7) h9
                        [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, o4]
                        [xs, φ, ctrM, ctrN, S0, cand0, r0, r1, o5] [xs, o5] M9
                        (7 * S_cap + 5) (240 * S_cap ^ 2)
                        (fun hi => by
                          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                            gs_const_exec [xs, φ, ctrM, ctrN, S0, cand0, r0, r1] o4 [false] o5
                              rfl (by simpa using hfc_o o4 hlen_o.2.2.2) (by simp; omega) rfl hi M9)
                        fun M10 hi => by
                          simpa only [List.append_assoc, List.cons_append, List.nil_append,
                            List.length_cons, List.length_nil] using
                            gs_drop_exec [xs] [φ, ctrM, ctrN, S0, cand0, r0, r1] o5
                              rfl rfl hS12 (by simpa using hfc_o o5 le_rfl) hi M10)

attribute [irreducible] gstFinalizeBlock

/-- Setup block between `clEmitBlock` and the two-stage self-reduction loop: turns `[xs, φ]` into
`[xs, φ, 1^m, 1^N, packSRState [] φ []]`. -/
def gstInitSRBlock : Block 1 :=
  (pushFieldIrred 2).seq <|
    (mapScanIrred 0 1 (fun _ => [true])).seq <|
      (pushFieldIrred 3).seq <|
        (streamTransduceAt 1 1 unaryPrefixStep).seq <|
          (pushFieldIrred 4).seq <|
            (appendConstIrred 4 [false]).seq <|
              appendBareEncodedBlock 1 2 4

/-- `gstInitSRBlock` has strictly positive state count. -/
@[simp] theorem gstInitSRBlock_len_pos : 0 < gstInitSRBlock.len := by
  unfold gstInitSRBlock; exact Nat.add_pos_left (pushFieldIrred_len_pos 2) _

private theorem gstInitSRBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed gstInitSRBlock p base exits) (xs : Word) {N : Nat} (f : Formula N)
    (S_cap : Nat) (hS12 : 12 ≤ S_cap)
    (hF : fieldsCost [xs, SATCertificate.encodeFormula f, List.replicate xs.length true,
      List.replicate N true, packSRState [] (SATCertificate.encodeFormula f) []] + 10 ≤ S_cap)
    (M : Nat) :
    ∃ t M', t ≤ 100 * S_cap ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields [xs, SATCertificate.encodeFormula f] ++ blanks M) t
        (exits 0, [], none,
          encodeFields [xs, SATCertificate.encodeFormula f, List.replicate xs.length true,
            List.replicate N true, packSRState [] (SATCertificate.encodeFormula f) []] ++ blanks M') := by
  set φ := SATCertificate.encodeFormula f
  set uM := List.replicate xs.length true
  set uN := List.replicate N true
  let s1 : Word := [false]
  let s3 : Word := s1 ++ encodeWordBits φ
  have hs3_eq : s3 = packSRState [] φ [] := by
    simp only [s3, s1, packSRState, encodeWordBits, packWordsBody, List.flatMap_nil,
      List.nil_append, List.append_nil, List.append_assoc]
  have hfc_all : fieldsCost [xs, φ, uM, uN, s3] ≤ S_cap := by rw [hs3_eq]; omega
  have hflat_m : xs.flatMap (fun _ => [true]) = uM := by
    dsimp only [uM]; clear * -
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [List.replicate_succ, ih]
  have hlin : 3 * S_cap + 2 ≤ S_cap ^ 2 ∧ 7 * S_cap + 5 ≤ S_cap ^ 2 := by
    have hss : 12 * S_cap ≤ S_cap * S_cap := Nat.mul_le_mul_right S_cap hS12
    rw [Nat.pow_two]; omega
  have hmB : ∀ (s : Fin 2) (b : Bool), (unaryPrefixStep s b).2.length ≤ 1 := by
    intro s b; fin_cases s <;> cases b <;> decide
  unfold gstInitSRBlock at h
  rw [← hs3_eq]
  refine step_fs_mono (by clear * - hlin; omega)
    (step_fs_seq (Nat.add_pos_left (mapScanIrred_len_pos 0 1 _) _) h
      [xs, φ] [xs, φ, []] [xs, φ, uM, uN, s3] M (3 * S_cap + 2)
      (25 * S_cap ^ 2 + ((3 * S_cap + 2) + (25 * S_cap ^ 2 +
        ((3 * S_cap + 2) + ((7 * S_cap + 5) + 30 * S_cap ^ 2)))))
      (fun hi => by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          gs_push_exec (S := S_cap) [xs, φ] rfl (by simp only [fc_cons, fc_nil] at hfc_all ⊢; omega) hi M)
      fun M1 h1 => step_fs_seq (Nat.add_pos_left (pushFieldIrred_len_pos 3) _) h1
        [xs, φ, []] [xs, φ, uM] [xs, φ, uM, uN, s3] M1 (25 * S_cap ^ 2) _
        (fun hi => by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            gs_scan_exec [] [φ] (fun _ => [true]) xs [] uM rfl rfl (by decide) hS12
              (by simp only [List.nil_append, List.cons_append, fc_cons, fc_nil, List.length_nil] at hfc_all ⊢
                  omega)
              (by simpa using hflat_m) hi M1)
        fun M2 h2 => step_fs_seq (Nat.add_pos_left (streamTransduceAt_len_pos 1 1 _) _) h2
          [xs, φ, uM] [xs, φ, uM, []] [xs, φ, uM, uN, s3] M2 (3 * S_cap + 2) _
          (fun hi => by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using
              gs_push_exec (S := S_cap) [xs, φ, uM] rfl
                (by simp only [fc_cons, fc_nil] at hfc_all ⊢; omega) hi M2)
          fun M3 h3 => step_fs_seq (Nat.add_pos_left (pushFieldIrred_len_pos 4) _) h3
            [xs, φ, uM, []] [xs, φ, uM, uN] [xs, φ, uM, uN, s3] M3 (25 * S_cap ^ 2) _
            (fun hi => by
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                gs_stream_exec (by decide) unaryPrefixStep hmB (by decide)
                  [xs] [uM] φ [] uN rfl rfl hS12
                  (by simp only [List.cons_append, List.nil_append, fc_cons, fc_nil, List.length_nil] at hfc_all ⊢
                      omega)
                  (by simpa [φ, SATCertificate.encodeFormula, uN] using
                    foldl_unaryPrefixStep N (encodeBody f) []) hi M3)
            fun M4 h4 => step_fs_seq (Nat.add_pos_left (appendConstIrred_len_pos 4 _) _) h4
              [xs, φ, uM, uN] [xs, φ, uM, uN, []] [xs, φ, uM, uN, s3] M4 (3 * S_cap + 2) _
              (fun hi => by
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                  gs_push_exec (S := S_cap) [xs, φ, uM, uN] rfl
                    (by simp only [fc_cons, fc_nil] at hfc_all ⊢; omega) hi M4)
              fun M5 h5 => step_fs_seq (appendBareEncodedBlock_len_pos 1 2 4) h5
                [xs, φ, uM, uN, []] [xs, φ, uM, uN, s1] [xs, φ, uM, uN, s3] M5
                (7 * S_cap + 5) (30 * S_cap ^ 2)
                (fun hi => by
                  have hfc_nil : fieldsCost ([xs, φ, uM, uN] ++ [[]]) ≤ S_cap := by
                    simp only [List.cons_append, List.nil_append, fc_cons, fc_nil,
                      List.length_nil] at hfc_all ⊢; omega
                  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                    gs_const_exec [xs, φ, uM, uN] [] [false] s1 rfl hfc_nil
                      (by simp; omega) rfl hi M5)
                fun M6 hi => by
                  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                    appendBareEncodedBlock_exec [xs] [uM, uN] φ s1 rfl rfl rfl hS12
                      (by simpa using hfc_all) hi M6)

attribute [irreducible] gstInitSRBlock

/-- Core polynomial-time GST refuter `Block 1` preserving its input word `xs` (`m = xs.length`):
transforms `[xs]` into `[xs, packWords (clRefuterCandidates w xs.length)]`. Shared directly by
both the candidate-list refuter (`gstListBlock`) and the single-formula refuter (`singleGSTBlock`). -/
def gstListFromWordBlock (w : Nat) : Block 1 :=
  (clEmitBlock (defectRecognizerProg w) (defectRecognizerConst w + 2) (clockedPairDeg w)).seq <|
    gstInitSRBlock.seq <|
      (forResetBlock 2 ((srStepBlock w true).seq
        (SATUniversalSearch.acrossFields1 3
          (OptimalProofSystems.unaryDecInPlaceBlock.retarget (fun _ => 0))))).seq <|
        (forResetBlock 3 (srStepBlock w false)).seq <|
          gstFinalizeBlock

/-- `gstListFromWordBlock w` has strictly positive state count. -/
@[simp] theorem gstListFromWordBlock_len_pos (w : Nat) : 0 < (gstListFromWordBlock w).len := by
  unfold gstListFromWordBlock
  exact Nat.add_pos_left (clEmitBlock_len_pos _ _ _) _

/-- Intermediate polynomial scale constant for `gstListFromWordBlock w`. -/
def gstListScaleConst (w : Nat) : Nat :=
  40 * clDefectLenConst w + 200

/-- Polynomial step constant bounding `gstListFromWordBlock w` on any input `xs` of length `m`. -/
def gstListFromWordConst (w : Nat) : Nat :=
  clEmitConst (defectRecognizerProg w) (defectRecognizerConst w + 2) (clockedPairDeg w) +
    (clockedPairConst w + 2500) * (gstListScaleConst w) ^ (2 * clockedPairDeg w + 2)

/-- Polynomial step degree bounding `gstListFromWordBlock w` as a function of `xs.length + 1`. -/
def gstListFromWordDeg (w : Nat) : Nat :=
  clEmitDeg (clockedPairDeg w) + (2 * clDefectLenDeg w + 1) * (2 * clockedPairDeg w + 2)

private theorem encodeFormula_cast {a b : Nat} (h : a = b) (g : Formula a) :
    SATCertificate.encodeFormula (h ▸ g) = SATCertificate.encodeFormula g := by
  subst h; rfl

private theorem gst_tail_arith_bound {t2 t3 t4 t5 m N F_reg S_cap C D : Nat}
    (hS12 : 12 ≤ S_cap) (hmN : m ≤ N) (hD : 2 ≤ D) (hFS : F_reg ≤ S_cap) (hN2 : N + 2 ≤ S_cap)
    (ht2 : t2 ≤ 100 * S_cap ^ 2)
    (ht3 : t3 ≤ (m + 1) * (4 * F_reg + ((C + 950) * S_cap ^ D + (4 * F_reg + 10)) + 24) +
      5 * F_reg + 6)
    (ht4 : t4 ≤ (N - m + 1) * (4 * F_reg + (C + 950) * S_cap ^ D + 24) + 5 * F_reg + 6)
    (ht5 : t5 ≤ 1050 * S_cap ^ 2) :
    t2 + t3 + t4 + t5 ≤ (C + 2500) * S_cap ^ (D + 1) := by
  have h1S : 1 ≤ S_cap := by omega
  have hsq : S_cap ^ 2 ≤ S_cap ^ D := Nat.pow_le_pow_right h1S hD
  have hD1 : 1 ≤ S_cap ^ D := Nat.one_le_pow _ _ h1S
  have hS_pow : S_cap ≤ S_cap ^ D := Nat.le_self_pow (by omega : D ≠ 0) S_cap
  set C0 := C + 950
  set P0 := S_cap ^ D
  have hlin_p : 4 * F_reg + 10 ≤ 5 * P0 := by dsimp [P0]; omega
  have hlin2 : 4 * F_reg + 24 ≤ 6 * P0 := by dsimp [P0]; omega
  have hlin3 : 5 * F_reg + 6 ≤ 6 * P0 := by dsimp [P0]; omega
  have hstep1 : 4 * F_reg + (C0 * P0 + (4 * F_reg + 10)) + 24 ≤ (C0 + 12) * P0 := by
    rw [Nat.add_mul C0 12 P0]; omega
  have hstep2 : 4 * F_reg + C0 * P0 + 24 ≤ (C0 + 12) * P0 := by
    rw [Nat.add_mul C0 12 P0]; omega
  have ht3' : t3 ≤ (m + 1) * ((C0 + 12) * P0) + 6 * P0 := by
    have hm := Nat.mul_le_mul_left (m + 1) hstep1; omega
  have ht4' : t4 ≤ (N - m + 1) * ((C0 + 12) * P0) + 6 * P0 := by
    have hm := Nat.mul_le_mul_left (N - m + 1) hstep2; omega
  have ht34 : t3 + t4 ≤ (N + 2) * ((C0 + 12) * P0) + 12 * P0 := by
    have hmn : m + 1 + (N - m + 1) = N + 2 := by omega
    have hdist : (m + 1) * ((C0 + 12) * P0) + (N - m + 1) * ((C0 + 12) * P0) =
        (N + 2) * ((C0 + 12) * P0) := by rw [← Nat.add_mul, hmn]
    omega
  have hP0_succ : P0 * S_cap = S_cap ^ (D + 1) := (Nat.pow_succ S_cap D).symm
  have hP0_le : P0 ≤ S_cap ^ (D + 1) := by
    rw [← hP0_succ]; exact Nat.le_mul_of_pos_right P0 (by omega)
  have hmul_N2 : (N + 2) * ((C0 + 12) * P0) ≤ (C0 + 12) * S_cap ^ (D + 1) := by
    have hm1 := Nat.mul_le_mul_right ((C0 + 12) * P0) hN2
    rw [Nat.mul_left_comm S_cap (C0 + 12) P0, Nat.mul_comm S_cap P0, hP0_succ] at hm1
    exact hm1
  have ht2' : t2 ≤ 100 * S_cap ^ (D + 1) :=
    Nat.le_trans ht2 (Nat.mul_le_mul_left 100 (Nat.le_trans hsq hP0_le))
  have ht5' : t5 ≤ 1050 * S_cap ^ (D + 1) :=
    Nat.le_trans ht5 (Nat.mul_le_mul_left 1050 (Nat.le_trans hsq hP0_le))
  have h12P : 12 * P0 ≤ 12 * S_cap ^ (D + 1) := Nat.mul_le_mul_left 12 hP0_le
  have hcoeff : 100 + (C0 + 12 + 12) + 1050 ≤ C + 2500 := by dsimp [C0]; omega
  have hmul_c := Nat.mul_le_mul_right (S_cap ^ (D + 1)) hcoeff
  rw [Nat.add_mul (100 + (C0 + 12 + 12)) 1050, Nat.add_mul 100 (C0 + 12 + 12),
    Nat.add_mul (C0 + 12) 12] at hmul_c
  omega

private theorem srPureStep_two_stage (w m : Nat) {n : Nat} (hm : m ≤ n) (f : Formula n) :
    ∃ curEnd : Word,
      (srPureStep w false)^[n - m]
          ((srPureStep w true)^[m] ([], SATCertificate.encodeFormula f, [])) =
        ((candidateSelfReduce w f).1.take m, curEnd, (candidateSelfReduce w f).2) := by
  obtain ⟨g, _, h1, hvis⟩ := srPureStep_true_iter w m hm f [] []
  obtain ⟨curEnd, h2⟩ := srPureStep_false_iter w g
    ((candidateSelfReduce w f).1.take m) ((candidateSelfReduce w f).2.take m)
  simp only [List.nil_append] at h1
  exact ⟨curEnd, by rw [h1, h2, ← hvis]⟩

private theorem clRefuterCandidates_eq_cand (w m : Nat) :
    let res := candidateSelfReduce w (clDefectFormula w m)
    let x := res.1.take m
    res.2 ++ [x, SATUniversalSearch.restrictWord false x,
      SATUniversalSearch.restrictWord true x] = clRefuterCandidates w m := by
  simp only [clRefuterCandidates, clDefectFormulaWord, selfReduceWord_encodeFormula]

private theorem gstSRAndFinalize_exec (w : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (gstInitSRBlock.seq <|
      (forResetBlock 2 ((srStepBlock w true).seq
        (SATUniversalSearch.acrossFields1 3
          (OptimalProofSystems.unaryDecInPlaceBlock.retarget (fun _ => 0))))).seq <|
        (forResetBlock 3 (srStepBlock w false)).seq <|
          gstFinalizeBlock) p base exits)
    (xs : Word) {N : Nat} (f : Formula N) (h4m : 4 * xs.length ≤ N) (M : Nat) :
    let φ := SATCertificate.encodeFormula f
    let L := φ.length
    let S_cap := (4 * L + 20) + 2 * ((N + 4) * (2 * L + 4) + 20) + 4 * L + 50
    let res := candidateSelfReduce w f
    let cand0 := res.1.take xs.length
    ∃ t M', t ≤ (clockedPairConst w + 2500) * S_cap ^ (clockedPairDeg w + 1) ∧
      Executes (step p) (base, [], none, encodeFields [xs, φ] ++ blanks M) t
        (exits 0, [], none, encodeFields [xs, packWords (res.2 ++ [cand0,
          SATUniversalSearch.restrictWord false cand0,
          SATUniversalSearch.restrictWord true cand0])] ++ blanks M') := by
  dsimp only
  let m := xs.length
  let φ := SATCertificate.encodeFormula f
  let L := φ.length
  let F_reg := 4 * L + 20
  let OutMax := (N + 4) * (2 * L + 4) + 20
  let S_cap := F_reg + 2 * OutMax + 4 * L + 50
  have hS12 : 12 ≤ S_cap := by dsimp [S_cap]; omega
  have hmN : m ≤ N := by dsimp [m]; omega
  have hNL : N + 2 < L := by
    have hb := SATCertificate.encodeBody_length_ge_two f
    simp only [L, φ, SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]
    omega
  have hdeg2 : 2 ≤ clockedPairDeg w := clockedPairDeg_ge_two w
  have hpack_le : ∀ (a c : Word) (vs : List Word), a.length ≤ m → c.length ≤ L →
      vs.length ≤ N → (∀ y ∈ vs, y.length ≤ L) → (packSRState a c vs).length ≤ OutMax := by
    intro a c vs ha hc hvl hvy
    have hp := packWordsBody_length_le vs L hvy
    have hvN := Nat.mul_le_mul_right (2 * L + 2) hvl
    have hmul : N * (2 * L + 2) ≤ N * (2 * L + 4) := Nat.mul_le_mul_left N (by omega)
    have hOut_eq : OutMax = N * (2 * L + 4) + 4 * (2 * L + 4) + 20 := by
      dsimp only [OutMax]; rw [Nat.add_mul]
    simp only [packSRState, List.length_append, encodeWordBits_length]
    clear * - ha hc hp hvN hmul hOut_eq hmN hNL; omega
  have hfc_regs : ∀ (cM cN : Word), cM.length = m → cN.length = N →
      fieldsCost [xs, φ, cM, cN] ≤ F_reg := fun cM cN hM hN => by
    simp only [fc_cons, fc_nil, F_reg, L, m]; omega
  have hS0_le : (packSRState [] φ []).length ≤ OutMax :=
    hpack_le [] φ [] (Nat.zero_le m) le_rfl (Nat.zero_le N) (fun _ hy => by cases hy)
  obtain ⟨t2, M2, ht2, e2⟩ := gstInitSRBlock_exec (sl h) xs f S_cap hS12
    (by
      have hr := hfc_regs (List.replicate m true) (List.replicate N true) (by simp) (by simp)
      simp only [fc_cons, fc_nil] at hr ⊢
      dsimp only [S_cap, F_reg, m, φ] at hr hS0_le ⊢; omega) M
  have i3 := h.seq_right
  have hbody1_pos : 0 < ((srStepBlock w true).seq
      (SATUniversalSearch.acrossFields1 3
        (OptimalProofSystems.unaryDecInPlaceBlock.retarget (fun _ => 0)))).len :=
    Nat.add_pos_left (srStepBlock_len_pos w true) _
  have hp3 : 0 < ((forResetBlock 2 ((srStepBlock w true).seq
      (SATUniversalSearch.acrossFields1 3
        (OptimalProofSystems.unaryDecInPlaceBlock.retarget (fun _ => 0))))).seq <|
        (forResetBlock 3 (srStepBlock w false)).seq <|
          gstFinalizeBlock).len := Nat.add_pos_left (forResetBlock_len_pos 2 _) _
  rw [exits1_app, entry_of_pos hp3] at e2
  -- Stage 1: m rounds of srStepBlock w true + decrement field 3 (ctrN)
  let P₁ (regs : List Word) (out : Word) : Prop :=
    ∃ (ctrM ctrN : Word) (k : Nat) (_ : k ≤ m) (g : Formula (N - k)),
      regs = [xs, φ, ctrM, ctrN] ∧ ctrM.length = m ∧ ctrM.countP id = m - k ∧
      ctrN.length = N ∧ ctrN.countP id = N - k ∧
      let st := (srPureStep w true)^[k] ([], φ, [])
      st.1.length = k ∧ st.2.1 = SATCertificate.encodeFormula g ∧
      (SATCertificate.encodeFormula g).length ≤ L ∧
      st.2.2.length = k ∧ (∀ y ∈ st.2.2, y.length ≤ L) ∧
      out = packSRState st.1 st.2.1 st.2.2
  have hP1_init : P₁ [xs, φ, List.replicate m true, List.replicate N true] (packSRState [] φ []) := by
    refine ⟨List.replicate m true, List.replicate N true, 0, Nat.zero_le m,
      f, rfl, by simp, ?_, by simp, ?_,
      rfl, rfl, le_rfl, rfl, (fun _ hy => nomatch hy), rfl⟩
    · simp only [Nat.sub_zero]; clear * -
      induction m with | zero => rfl | succ m ih => simp [List.replicate_succ, ih]
    · simp only [Nat.sub_zero]; clear * -
      induction N with | zero => rfl | succ N ih => simp [List.replicate_succ, ih]
  have hdec3_pos : 0 < (SATUniversalSearch.acrossFields1 3
      (OptimalProofSystems.unaryDecInPlaceBlock.retarget (fun _ => 0))).len := by
    rw [SATUniversalSearch.acrossFields1_len]
    exact Nat.add_pos_right _ (by simp [OptimalProofSystems.unaryDecInPlaceBlock_len_pos])
  obtain ⟨t3, M3, r1_mid, r1_end, out1, ht3, hr1_len, hr1_z, hP1_end, hr1_eq, hF1_end, hOut1_end, e3⟩ :=
    forResetBlock_exec 2 hbody1_pos (sl i3) P₁ F_reg OutMax
      ((clockedPairConst w + 950) * S_cap ^ clockedPairDeg w + (4 * F_reg + 10))
      (fun regs out M_s b_sub ex_sub hk hP hF_s hOut_s hpos_c hiBody => by
        obtain ⟨ctrM, ctrN, k, hkm, g, rfl, hMl, hMc, hNl, hNc, ha_l, hc_eq, hgl, hv_l, hv_y, rfl⟩ := hP
        have hkm_lt : k < m := by simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpos_c; omega
        have hNk_eq : N - k = N - (k + 1) + 1 := by omega
        let g1 : Formula (N - (k + 1) + 1) := hNk_eq ▸ g
        have hg1_enc : SATCertificate.encodeFormula g1 = SATCertificate.encodeFormula g :=
          encodeFormula_cast hNk_eq g
        set st := (srPureStep w true)^[k] ([], φ, [])
        have hst_cur : st.2.1 = SATCertificate.encodeFormula g1 := hc_eq.trans hg1_enc.symm
        obtain ⟨g', hg'_lt, hstep_eq⟩ := srPureStep_step_preserves (w := w) true g1 st.1 st.2.2
        have hst_next : srPureStep w true st = (srPureStep w true)^[k + 1] ([], φ, []) := by
          rw [Function.iterate_succ_apply']
        have hq0_len : (SATUniversalSearch.restrictWord false st.2.1).length ≤ L := by
          rw [hst_cur, SATUniversalSearch.restrictWord_encodeFormula]
          exact Nat.le_trans (Nat.le_of_lt (encodeFormula_restrict_length_lt g1 false)) (hg1_enc ▸ hgl)
        have hq1_len : (SATUniversalSearch.restrictWord true st.2.1).length ≤ L := by
          rw [hst_cur, SATUniversalSearch.restrictWord_encodeFormula]
          exact Nat.le_trans (Nat.le_of_lt (encodeFormula_restrict_length_lt g1 true)) (hg1_enc ▸ hgl)
        have hst'_eq : srPureStep w true (st.1, st.2.1, st.2.2) =
            (st.1 ++ [!(CodedClockedFamily.run w (SATCertificate.encodeFormula (g1.restrict false)) ==
              some true)], SATCertificate.encodeFormula g',
              st.2.2 ++ [SATCertificate.encodeFormula (g1.restrict false)]) := by
          rw [hst_cur]; exact hstep_eq
        have hg'_leL : (SATCertificate.encodeFormula g').length ≤ L :=
          Nat.le_trans (Nat.le_of_lt hg'_lt) (hg1_enc ▸ hgl)
        have hq0_leL : (SATCertificate.encodeFormula (g1.restrict false)).length ≤ L :=
          Nat.le_trans (Nat.le_of_lt (encodeFormula_restrict_length_lt g1 false)) (hg1_enc ▸ hgl)
        have hS1_out : (packSRState (srPureStep w true (st.1, st.2.1, st.2.2)).1
            (srPureStep w true (st.1, st.2.1, st.2.2)).2.1
            (srPureStep w true (st.1, st.2.1, st.2.2)).2.2).length ≤ OutMax := by
          rw [hst'_eq]
          refine hpack_le _ _ _ (by simp [ha_l]; omega) hg'_leL (by simp [hv_l]; omega) ?_
          intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hv_y y hy
          · exact hq0_leL
        obtain ⟨ts1, Ms1, hts1, es1⟩ := srStepBlock_exec w true (sl hiBody) [xs, φ, ctrM, ctrN] rfl
          st.1 st.2.1 st.2.2 F_reg OutMax L hF_s hOut_s (by rw [hc_eq]; exact hgl) hq0_len hq1_len
          hS1_out M_s
        rw [exits1_app, entry_of_pos hdec3_pos] at es1
        set st' := srPureStep w true (st.1, st.2.1, st.2.2)
        have hpos_N : 0 < ctrN.countP id := by omega
        obtain ⟨ts2, R2, hts2, ⟨ctrN', hN'l, hN'c, hR2⟩, es2⟩ :=
          SATUniversalSearch.acrossFields1_exists [xs, φ, ctrM] hiBody.seq_right
            (L := []) (R := encodeFields [ctrN, packSRState st'.1 st'.2.1 st'.2.2] ++ blanks Ms1)
            (P := fun R' => ∃ ctrN' : Word, ctrN'.length = ctrN.length ∧
              ctrN'.countP id + 1 = ctrN.countP id ∧
              R' = encodeFields [ctrN', packSRState st'.1 st'.2.1 st'.2.2] ++ blanks Ms1)
            (Bnd := 2 * ctrN.length + 6)
            (fun hiD => by
              obtain ⟨od, td, htd, hld, hcd, exd⟩ :=
                (OptimalProofSystems.unaryDecInPlaceBlock_exec hiD.retarget ctrN
                  (SATUniversalSearch.leftStack [xs, φ, ctrM] [])
                  (encodeFields [packSRState st'.1 st'.2.1 st'.2.2] ++ blanks Ms1)).2 hpos_N
              refine ⟨td, _, htd, ⟨od, hld, hcd, rfl⟩, ?_⟩
              rw [entry_of_pos (by simp [OptimalProofSystems.unaryDecInPlaceBlock_len_pos])]
              simpa [encodeFields, List.append_assoc] using exd)
        dsimp only [List.length_cons, List.length_nil] at es2
        rw [entry_of_pos hdec3_pos, ef_app, hR2, ef_app] at es2
        have hts2_b : ts2 ≤ 4 * F_reg + 10 := by
          have hfc3 : fieldsCost [xs, φ, ctrM] + ctrN.length ≤ F_reg := by
            simp only [fc_cons, fc_nil] at hF_s ⊢; omega
          clear * - hts2 hfc3; omega
        change ts1 ≤ (clockedPairConst w + 950) * S_cap ^ clockedPairDeg w at hts1
        refine ⟨ts1 + ts2, Ms1, [xs, φ, ctrM, ctrN'], packSRState st'.1 st'.2.1 st'.2.2, rfl,
          by clear * - hts1 hts2_b; omega, rfl, hfc_regs ctrM ctrN' hMl (hN'l.trans hNl), hS1_out,
          fun ctrM' hM'l hM'c => ?_, ?_⟩
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hM'l hM'c
          have hiter : (srPureStep w true)^[k + 1] ([], φ, []) = st' := by
            rw [Function.iterate_succ_apply']
          refine ⟨ctrM', ctrN', k + 1, by omega, g', rfl, hM'l.trans hMl, by omega,
            hN'l.trans hNl, by omega, ?_, ?_, hg'_leL, ?_, ?_, ?_⟩
          · rw [hiter, hst'_eq]; simp [ha_l]
          · rw [hiter, hst'_eq]
          · rw [hiter, hst'_eq]; simp [hv_l]
          · rw [hiter, hst'_eq]; intro y hy
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hv_y y hy
            · exact hq0_leL
          · rw [hiter]
        · exact execComp es1 (by simpa [List.cons_append, List.nil_append] using es2))
      m [xs, φ, List.replicate m true, List.replicate N true] (packSRState [] φ []) M2 (by simp)
      hP1_init (hfc_regs _ _ (by simp) (by simp)) hS0_le
      (by simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          clear * -; induction m with | zero => rfl | succ m ih => simp [List.replicate_succ, ih])
  -- Unpack Stage 1 end state
  obtain ⟨ctrM_1, ctrN_1, k1, hk1_le, g_m, hr1_mid_eq, hM1l, hM1c, hN1l, hN1c, ha1_l, hc1_eq, hg_m_l,
    hv1_l, hv1_y, hout1_eq⟩ := hP1_end
  have hk1_eq : k1 = m := by
    have hz := hr1_z (by rw [hr1_mid_eq]; simp)
    simp only [hr1_mid_eq, List.getElem_cons_succ, List.getElem_cons_zero] at hz
    omega
  subst hk1_eq
  have hr1_end_eq : r1_end = [xs, φ, List.replicate m true, ctrN_1] := by
    rw [hr1_eq, hr1_mid_eq]; simp [List.set]
  rw [hr1_end_eq] at e3
  set st₁ := (srPureStep w true)^[m] ([], φ, [])
  have i4 := i3.seq_right
  have hp4 : 0 < ((forResetBlock 3 (srStepBlock w false)).seq gstFinalizeBlock).len :=
    Nat.add_pos_left (forResetBlock_len_pos 3 _) _
  rw [exits1_app, entry_of_pos hp4] at e3
  -- Stage 2: (N - m) rounds of srStepBlock w false on field 3 (ctrN)
  let P₂ (regs : List Word) (out : Word) : Prop :=
    ∃ (ctrN : Word) (j : Nat) (_ : j ≤ N - m) (g : Formula (N - m - j)),
      regs = [xs, φ, List.replicate m true, ctrN] ∧ ctrN.length = N ∧
      ctrN.countP id = (N - m) - j ∧
      let st := (srPureStep w false)^[j] st₁
      st.1 = st₁.1 ∧ st.2.1 = SATCertificate.encodeFormula g ∧
      (SATCertificate.encodeFormula g).length ≤ L ∧
      st.2.2.length = m + j ∧ (∀ y ∈ st.2.2, y.length ≤ L) ∧
      out = packSRState st.1 st.2.1 st.2.2
  have hP2_init : P₂ [xs, φ, List.replicate m true, ctrN_1] out1 :=
    ⟨ctrN_1, 0, Nat.zero_le _, (show N - m - 0 = N - m from Nat.sub_zero _) ▸ g_m,
      rfl, hN1l, by omega, rfl, hc1_eq, hg_m_l, by simpa using hv1_l, hv1_y, hout1_eq⟩
  obtain ⟨t4, M4, r2_mid, r2_end, out2, ht4, hr2_len, hr2_z, hP2_end, hr2_eq, hF2_end, hOut2_end, e4⟩ :=
    forResetBlock_exec 3 (srStepBlock_len_pos w false) (sl i4) P₂ F_reg OutMax
      ((clockedPairConst w + 950) * S_cap ^ clockedPairDeg w)
      (fun regs out M_s b_sub ex_sub hk hP hF_s hOut_s hpos_c hiBody => by
        obtain ⟨ctrN, j, hj, g, rfl, hNl, hNc, ha_eq, hc_eq, hgl, hv_l, hv_y, rfl⟩ := hP
        have hj_lt : j < N - m := by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpos_c; omega
        have hNj_eq : N - m - j = N - m - (j + 1) + 1 := by omega
        let g1 : Formula (N - m - (j + 1) + 1) := hNj_eq ▸ g
        have hg1_enc : SATCertificate.encodeFormula g1 = SATCertificate.encodeFormula g :=
          encodeFormula_cast hNj_eq g
        set st := (srPureStep w false)^[j] st₁
        have hst_cur : st.2.1 = SATCertificate.encodeFormula g1 := hc_eq.trans hg1_enc.symm
        obtain ⟨g', hg'_lt, hstep_eq⟩ := srPureStep_step_preserves (w := w) false g1 st.1 st.2.2
        have hq0_len : (SATUniversalSearch.restrictWord false st.2.1).length ≤ L := by
          rw [hst_cur, SATUniversalSearch.restrictWord_encodeFormula]
          exact Nat.le_trans (Nat.le_of_lt (encodeFormula_restrict_length_lt g1 false)) (hg1_enc ▸ hgl)
        have hq1_len : (SATUniversalSearch.restrictWord true st.2.1).length ≤ L := by
          rw [hst_cur, SATUniversalSearch.restrictWord_encodeFormula]
          exact Nat.le_trans (Nat.le_of_lt (encodeFormula_restrict_length_lt g1 true)) (hg1_enc ▸ hgl)
        have hst'_eq : srPureStep w false (st.1, st.2.1, st.2.2) =
            (st.1, SATCertificate.encodeFormula g',
              st.2.2 ++ [SATCertificate.encodeFormula (g1.restrict false)]) := by
          rw [hst_cur]; simpa using hstep_eq
        have hg'_leL : (SATCertificate.encodeFormula g').length ≤ L :=
          Nat.le_trans (Nat.le_of_lt hg'_lt) (hg1_enc ▸ hgl)
        have hq0_leL : (SATCertificate.encodeFormula (g1.restrict false)).length ≤ L :=
          Nat.le_trans (Nat.le_of_lt (encodeFormula_restrict_length_lt g1 false)) (hg1_enc ▸ hgl)
        have hS1_out : (packSRState (srPureStep w false (st.1, st.2.1, st.2.2)).1
            (srPureStep w false (st.1, st.2.1, st.2.2)).2.1
            (srPureStep w false (st.1, st.2.1, st.2.2)).2.2).length ≤ OutMax := by
          rw [hst'_eq]
          refine hpack_le _ _ _ (by rw [ha_eq, ha1_l]) hg'_leL (by simp [hv_l]; omega) ?_
          intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hv_y y hy
          · exact hq0_leL
        obtain ⟨ts1, Ms1, hts1, es1⟩ := srStepBlock_exec w false hiBody
          [xs, φ, List.replicate m true, ctrN] rfl st.1 st.2.1 st.2.2 F_reg OutMax L hF_s hOut_s
          (by rw [hc_eq]; exact hgl) hq0_len hq1_len hS1_out M_s
        set st' := srPureStep w false (st.1, st.2.1, st.2.2)
        refine ⟨ts1, Ms1, [xs, φ, List.replicate m true, ctrN],
          packSRState st'.1 st'.2.1 st'.2.2, rfl, hts1, rfl, hF_s, hS1_out,
          fun ctrN' hN'l hN'c => ?_, es1⟩
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hN'l hN'c
        refine ⟨ctrN', j + 1, by omega, g', rfl, hN'l.trans hNl, by omega, ?_, ?_, hg'_leL, ?_, ?_, ?_⟩
        · have : (srPureStep w false)^[j + 1] st₁ = st' := by rw [Function.iterate_succ_apply']
          rw [this, hst'_eq]; exact ha_eq
        · have : (srPureStep w false)^[j + 1] st₁ = st' := by rw [Function.iterate_succ_apply']
          rw [this, hst'_eq]
        · have : (srPureStep w false)^[j + 1] st₁ = st' := by rw [Function.iterate_succ_apply']
          rw [this, hst'_eq]; simp [hv_l]; omega
        · have : (srPureStep w false)^[j + 1] st₁ = st' := by rw [Function.iterate_succ_apply']
          rw [this, hst'_eq]; intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hv_y y hy
          · exact hq0_leL
        · have : (srPureStep w false)^[j + 1] st₁ = st' := by rw [Function.iterate_succ_apply']
          rw [this])
      (N - m) [xs, φ, List.replicate m true, ctrN_1] out1 M3 (by simp)
      hP2_init (hfc_regs _ ctrN_1 (by simp) hN1l) hOut1_end
      (by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact hN1c)
  obtain ⟨ctrN_2, j2, hj2_le, g_end, hr2_mid_eq, hN2l, hN2c, _, _, _, _, _, hout2_eq⟩ := hP2_end
  have hj2_eq : j2 = N - m := by
    have hz := hr2_z (by rw [hr2_mid_eq]; simp)
    simp only [hr2_mid_eq, List.getElem_cons_succ, List.getElem_cons_zero] at hz
    omega
  subst hj2_eq
  have hr2_end_eq : r2_end = [xs, φ, List.replicate m true, List.replicate N true] := by
    rw [hr2_eq, hr2_mid_eq]; simp [List.set, hN1l]
  rw [hr2_end_eq] at e4
  -- Match Stage 2 end state with selfReduceWord w N φ
  obtain ⟨curEnd, hst2_full⟩ := srPureStep_two_stage w m hmN f
  have hout2_pack : out2 = packSRState ((candidateSelfReduce w f).1.take m) curEnd
      (candidateSelfReduce w f).2 := by
    rw [hout2_eq]
    exact congrArg (fun st => packSRState st.1 st.2.1 st.2.2) hst2_full
  -- Stage 3: Finalize into [xs, packWords (clRefuterCandidates w m)]
  rw [exits1_app, entry_of_pos gstFinalizeBlock_len_pos, hout2_pack] at e4
  let cand0 := (candidateSelfReduce w f).1.take m
  have hcand0_len : cand0.length ≤ m := List.length_take_le _ _
  have hr0_len : (SATUniversalSearch.restrictWord false cand0).length ≤ 4 * m :=
    Nat.le_trans (searchRestrictWord_length_le false cand0) (Nat.mul_le_mul_left 4 hcand0_len)
  have hr1_len : (SATUniversalSearch.restrictWord true cand0).length ≤ 4 * m :=
    Nat.le_trans (searchRestrictWord_length_le true cand0) (Nat.mul_le_mul_left 4 hcand0_len)
  let cands := (candidateSelfReduce w f).2 ++ [cand0,
      SATUniversalSearch.restrictWord false cand0,
      SATUniversalSearch.restrictWord true cand0]
  have hcands_len : cands.length = N + 3 := by
    simp only [cands, List.length_append, candidateSelfReduce_visited_length,
      List.length_cons, List.length_nil]
  have hcands_mem : ∀ y ∈ cands, y.length ≤ L := by
    intro y hy
    simp only [cands, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with hvis | rfl | rfl | rfl
    · exact Nat.le_of_lt (candidateSelfReduce_visited_length_lt w f y hvis)
    · omega
    · omega
    · omega
  have hpack_cand_len : (packWords cands).length ≤ OutMax := by
    have hp := packWords_length_le cands L hcands_mem
    rw [hcands_len] at hp
    have hmul : (N + 3) * (2 * L + 2) ≤ (N + 4) * (2 * L + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    dsimp only [OutMax] at hmul ⊢; omega
  have hfin_F : fieldsCost [xs, φ, List.replicate m true, List.replicate N true,
      packSRState cand0 curEnd (candidateSelfReduce w f).2] + 2 * cand0.length +
      (SATUniversalSearch.restrictWord false cand0).length +
      (SATUniversalSearch.restrictWord true cand0).length +
      (packWords cands).length + 30 ≤ S_cap := by
    have hr := hfc_regs (List.replicate m true) (List.replicate N true) (by simp) (by simp)
    have ho2 : (packSRState cand0 curEnd (candidateSelfReduce w f).2).length ≤ OutMax := by
      rw [← hout2_pack]; exact hOut2_end
    simp only [fc_cons, fc_nil] at hr ⊢
    clear * - hr ho2 hpack_cand_len hcand0_len hr0_len hr1_len h4m hNL hmN
    dsimp only [S_cap]; omega
  obtain ⟨t5, M5, ht5, e5⟩ := gstFinalizeBlock_exec i4.seq_right xs φ
    (List.replicate m true) (List.replicate N true) cand0 curEnd (candidateSelfReduce w f).2
    S_cap hS12 hfin_F M4
  have htail_cap : t2 + t3 + t4 + t5 ≤ (clockedPairConst w + 2500) * S_cap ^ (clockedPairDeg w + 1) :=
    gst_tail_arith_bound hS12 hmN hdeg2 (by dsimp [S_cap]; omega) (by dsimp [S_cap, F_reg]; omega)
      ht2 ht3 ht4 ht5
  exact ⟨t2 + t3 + t4 + t5, M5, htail_cap, execComp (execComp (execComp e2 e3) e4) e5⟩

/-- Polynomial-time correctness theorem for `gstListFromWordBlock w`: for any input word `xs`
(`m = xs.length`), produces `[xs, packWords (clRefuterCandidates w m)]` in at most
`gstListFromWordConst w * (m + 1) ^ gstListFromWordDeg w` transitions. -/
theorem gstListFromWordBlock_exec (w : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (gstListFromWordBlock w) p base exits) (xs : Word) (M : Nat) :
    ∃ t M', t ≤ gstListFromWordConst w * (xs.length + 1) ^ gstListFromWordDeg w ∧
      Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M) t
        (exits 0, [], none,
          encodeFields [xs, packWords (clRefuterCandidates w xs.length)] ++ blanks M') := by
  let m := xs.length
  let N := clDefectVarCount w m
  let L := (clDefectFormulaWord w m).length
  let S_cap := (4 * L + 20) + 2 * ((N + 4) * (2 * L + 4) + 20) + 4 * L + 50
  have h1m : 1 ≤ m + 1 := Nat.succ_pos m
  have hNL : N + 2 < L := clDefectVarCount_add_two_lt_length w m
  have hL_poly : L ≤ clDefectLenConst w * (m + 1) ^ clDefectLenDeg w :=
    clDefectFormulaWord_length_le w m
  have hS_poly : S_cap ≤ (gstListScaleConst w) ^ 2 * (m + 1) ^ (2 * clDefectLenDeg w) := by
    have hL2 : L ^ 2 ≤ (clDefectLenConst w) ^ 2 * (m + 1) ^ (2 * clDefectLenDeg w) := by
      have h1 := Nat.pow_le_pow_left hL_poly 2
      rw [Nat.mul_pow, ← Nat.pow_mul,
        show clDefectLenDeg w * 2 = 2 * clDefectLenDeg w by omega] at h1
      exact h1
    have hLL : L ≤ L ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left L (by omega)
    have hOut_L : (N + 4) * (2 * L + 4) + 20 ≤ 3 * L ^ 2 + 12 * L + 36 := by
      have hm1 := Nat.mul_le_mul (by omega : N + 4 ≤ L + 2) (le_rfl : 2 * L + 4 ≤ 2 * L + 4)
      have heq : (L + 2) * (2 * L + 4) = 2 * (L * L) + 8 * L + 8 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm L 2 L]; omega
      rw [Nat.pow_two]; clear * - hm1 heq; omega
    have hS_L2 : S_cap ≤ 40 * L ^ 2 + 200 := by
      dsimp only [S_cap]; clear * - hOut_L hLL; omega
    have h1_2d : 1 ≤ (m + 1) ^ (2 * clDefectLenDeg w) := Nat.one_le_pow _ _ h1m
    have h40C : 40 * (clDefectLenConst w) ^ 2 + 200 ≤ (gstListScaleConst w) ^ 2 := by
      dsimp only [gstListScaleConst]
      rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add,
        Nat.mul_assoc 40, Nat.mul_left_comm (clDefectLenConst w) 40]
      omega
    have hm40 := Nat.mul_le_mul_left 40 hL2; rw [← Nat.mul_assoc] at hm40
    have hsum := Nat.add_le_add hm40 (Nat.mul_le_mul_left 200 h1_2d)
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hS_L2 (Nat.le_trans hsum (Nat.mul_le_mul_right _ h40C))
  unfold gstListFromWordBlock at h
  obtain ⟨t1, M1, ht1, e1⟩ := clEmitBlock_exec (defectRecognizerProg w)
    (defectRecognizerConst w + 2) (clockedPairDeg w) (sl h) xs M
  have hp2 : 0 < (gstInitSRBlock.seq <|
      (forResetBlock 2 ((srStepBlock w true).seq
        (SATUniversalSearch.acrossFields1 3
          (OptimalProofSystems.unaryDecInPlaceBlock.retarget (fun _ => 0))))).seq <|
        (forResetBlock 3 (srStepBlock w false)).seq <|
          gstFinalizeBlock).len := Nat.add_pos_left gstInitSRBlock_len_pos _
  rw [exits1_app, entry_of_pos hp2] at e1
  obtain ⟨tTail, M5, htail_cap, eTail⟩ := gstSRAndFinalize_exec w h.seq_right xs
    (clDefectFormula w xs.length) (four_mul_le_clDefectVarCount w xs.length) M1
  rw [clRefuterCandidates_eq_cand w xs.length] at eTail
  have hS_pow_poly : S_cap ^ (clockedPairDeg w + 1) ≤
      (gstListScaleConst w) ^ (2 * clockedPairDeg w + 2) * (m + 1) ^ gstListFromWordDeg w := by
    have h1 := Nat.pow_le_pow_left hS_poly (clockedPairDeg w + 1)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      show 2 * (clockedPairDeg w + 1) = 2 * clockedPairDeg w + 2 by omega] at h1
    refine Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1m ?_))
    have hdeg_le : 2 * clDefectLenDeg w * (clockedPairDeg w + 1) ≤
        (2 * clDefectLenDeg w + 1) * (2 * clockedPairDeg w + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    dsimp only [gstListFromWordDeg]; omega
  have ht1_poly : t1 ≤ clEmitConst (defectRecognizerProg w) (defectRecognizerConst w + 2)
      (clockedPairDeg w) * (m + 1) ^ gstListFromWordDeg w :=
    Nat.le_trans ht1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1m (by
      dsimp only [gstListFromWordDeg]; omega)))
  have htail_poly : tTail ≤
      (clockedPairConst w + 2500) * (gstListScaleConst w) ^ (2 * clockedPairDeg w + 2) *
        (m + 1) ^ gstListFromWordDeg w := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans htail_cap (Nat.mul_le_mul_left _ hS_pow_poly)
  refine ⟨t1 + tTail, M5, ?_, execComp e1 eTail⟩
  dsimp only [gstListFromWordConst, m] at ht1_poly htail_poly ⊢
  rw [Nat.add_mul]
  clear * - ht1_poly htail_poly; omega

attribute [irreducible] gstListFromWordBlock

/-- Standalone `Block 1` GST candidate-list refuter: turns `[xs]` into
`[packWords (clRefuterCandidates w xs.length)]`. -/
def gstListBlock (w : Nat) : Block 1 :=
  (gstListFromWordBlock w).seq (dropMiddleFields 0 1)

/-- `gstListBlock w` has strictly positive state count. -/
@[simp] theorem gstListBlock_len_pos (w : Nat) : 0 < (gstListBlock w).len := by
  unfold gstListBlock; exact Nat.add_pos_left (gstListFromWordBlock_len_pos w) _

/-- Polynomial step constant bounding `gstListRefuterProg w` on input `1^m`. -/
def gstListConst (w : Nat) : Nat :=
  gstListFromWordConst w + 120 * (gstListScaleConst w) ^ 4 + 20

/-- Polynomial step degree bounding `gstListRefuterProg w` as a function of `m + 1`. -/
def gstListDeg (w : Nat) : Nat :=
  gstListFromWordDeg w + 4 * clDefectLenDeg w + 2

/-- Polynomial-time clocked `BinaryMachine.Program` computing `packWords (clRefuterCandidates w m)`
from unary input `List.replicate m true`. -/
def gstListRefuterProg (w : Nat) : Program :=
  transducerProg (gstListBlock w)

/-- Explicit polynomial-time execution specification for `gstListBlock w`: on any word `xs` of
length `m`, outputs `[packWords (clRefuterCandidates w m)]` in at most
`gstListConst w * (m + 1) ^ gstListDeg w` steps. -/
theorem gstListBlock_exec (w : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (gstListBlock w) p base exits) (xs : Word) (M : Nat) :
    ∃ t M', t ≤ (gstListConst w - 2) * (xs.length + 1) ^ gstListDeg w ∧
      Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M) t
        (exits 0, [], none,
          encodeFields [packWords (clRefuterCandidates w xs.length)] ++ blanks M') := by
  let m := xs.length
  let L := (clDefectFormulaWord w m).length
  let out := packWords (clRefuterCandidates w m)
  let S_cap := 4 * L ^ 2 + 4 * L + 40
  have hS12 : 12 ≤ S_cap := by dsimp [S_cap]; omega
  have h1m : 1 ≤ m + 1 := Nat.succ_pos m
  have hL_poly : L ≤ clDefectLenConst w * (m + 1) ^ clDefectLenDeg w :=
    clDefectFormulaWord_length_le w m
  have hNL := clDefectVarCount_add_two_lt_length w m
  have h4m := four_mul_le_clDefectVarCount w m
  have hout_le : out.length ≤ 2 * L ^ 2 + 2 * L + 1 := by
    have hp := packWords_length_le (clRefuterCandidates w m) L (clRefuterCandidates_mem_length_le w m)
    have hcl := clRefuterCandidates_length_le w m
    have hm1 := Nat.mul_le_mul_right (2 * L + 2) hcl
    have heq : L * (2 * L + 2) = 2 * L ^ 2 + 2 * L := by
      rw [Nat.pow_two, Nat.mul_add, Nat.mul_left_comm L 2 L, Nat.mul_comm L 2]
    dsimp only [out, L] at hp hm1 heq ⊢; omega
  have hF_drop : fieldsCost ([] ++ [xs] ++ [out]) ≤ S_cap := by
    simp only [List.nil_append, List.cons_append, fc_cons, fc_nil, S_cap]
    dsimp only [L, m] at hNL h4m hout_le ⊢
    clear * - hout_le hNL h4m; omega
  unfold gstListBlock at h
  obtain ⟨t1, M1, ht1, e1⟩ := gstListFromWordBlock_exec w (sl h) xs M
  rw [exits1_app, entry_of_pos (dropMiddleFields_len_pos 0 1)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := gs_drop_exec [] [xs] out rfl rfl hS12 hF_drop h.seq_right M1
  simp only [List.length_cons, List.length_nil] at ht2
  have hS_poly : S_cap ≤ (gstListScaleConst w) ^ 2 * (m + 1) ^ (2 * clDefectLenDeg w) := by
    have hL2 : L ^ 2 ≤ (clDefectLenConst w) ^ 2 * (m + 1) ^ (2 * clDefectLenDeg w) := by
      have h1 := Nat.pow_le_pow_left hL_poly 2
      rw [Nat.mul_pow, ← Nat.pow_mul, show clDefectLenDeg w * 2 = 2 * clDefectLenDeg w by omega] at h1
      exact h1
    have hLL : L ≤ L ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left L (by dsimp [L]; omega)
    have h1_2d : 1 ≤ (m + 1) ^ (2 * clDefectLenDeg w) := Nat.one_le_pow _ _ h1m
    have h8C : 8 * (clDefectLenConst w) ^ 2 + 40 ≤ (gstListScaleConst w) ^ 2 := by
      dsimp only [gstListScaleConst]
      rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add,
        Nat.mul_assoc 40, Nat.mul_left_comm (clDefectLenConst w) 40]
      omega
    have hm8 := Nat.mul_le_mul_left 8 hL2; rw [← Nat.mul_assoc] at hm8
    have hm40 := Nat.mul_le_mul_left 40 h1_2d
    have hsum := Nat.add_le_add hm8 hm40; rw [← Nat.add_mul] at hsum
    exact Nat.le_trans (by dsimp [S_cap]; omega) (Nat.le_trans hsum (Nat.mul_le_mul_right _ h8C))
  have ht2_poly : t2 ≤ 60 * (gstListScaleConst w) ^ 4 * (m + 1) ^ gstListDeg w := by
    have hsq := Nat.pow_le_pow_left hS_poly 2
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      show 2 * 2 = 4 by decide, show 2 * clDefectLenDeg w * 2 = 4 * clDefectLenDeg w by omega] at hsq
    have hmul := Nat.mul_le_mul_left 60 hsq; rw [← Nat.mul_assoc] at hmul
    exact Nat.le_trans ht2 (Nat.le_trans hmul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1m (by
      dsimp only [gstListDeg]; omega))))
  have ht1_poly : t1 ≤ gstListFromWordConst w * (m + 1) ^ gstListDeg w :=
    Nat.le_trans ht1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1m (by
      dsimp only [gstListDeg]; omega)))
  refine ⟨t1 + t2, M2, ?_, execComp e1 (by simpa only [List.nil_append, List.cons_append] using e2)⟩
  have hsub : gstListFromWordConst w + 60 * (gstListScaleConst w) ^ 4 ≤ gstListConst w - 2 := by
    dsimp only [gstListConst]; omega
  have hcomb := Nat.add_le_add ht1_poly ht2_poly
  rw [← Nat.add_mul] at hcomb
  exact Nat.le_trans hcomb (Nat.mul_le_mul_right _ hsub)

/-- End-to-end polynomial-time correctness theorem for `gstListRefuterProg w`: on unary input
`List.replicate m true`, halts within `gstListConst w * (m + 1) ^ gstListDeg w` transitions and
writes `packWords (clRefuterCandidates w m)` directly onto the output tape. -/
theorem gstListRefuterProg_eval (w m : Nat) :
    evaluateWord (gstListRefuterProg w) (List.replicate m true)
      (gstListConst w * (m + 1) ^ gstListDeg w) =
      some (packWords (clRefuterCandidates w m)) := by
  have h1m : 1 ≤ (m + 1) ^ gstListDeg w := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have h2le : 2 ≤ gstListConst w := by dsimp [gstListConst]; omega
  have hfuel : (gstListConst w - 2) * ((List.replicate m true).length + 1) ^ gstListDeg w + 2 ≤
      gstListConst w * (m + 1) ^ gstListDeg w := by
    simp only [List.length_replicate]
    have hadd : (gstListConst w - 2) * (m + 1) ^ gstListDeg w + 2 * (m + 1) ^ gstListDeg w =
        gstListConst w * (m + 1) ^ gstListDeg w := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h2le]
    omega
  unfold gstListRefuterProg
  simpa only [List.length_replicate] using
    evaluateWord_transducerProg (gstListBlock_len_pos w)
      (fun x => packWords (clRefuterCandidates w x.length))
      (fun n => (gstListConst w - 2) * (n + 1) ^ gstListDeg w)
      (fun M hi x => gstListBlock_exec w hi x M) (List.replicate m true) hfuel

/-- Witness structure for a polynomial-time clocked `BinaryMachine` candidate-list refuter
targeting clocked SAT solver candidate `w`: packages an explicit halting `BinaryMachine.Program`
`refuter`, polynomial runtime `cR * (m + 1) ^ kR`, polynomial candidate length bound
`cL * (m + 1) ^ kL`, and completeness whenever `w` has a local defect at length `m`. -/
structure ClockedCandidateListRefuter (w : Nat) where
  refuter : Program
  cR : Nat
  kR : Nat
  cL : Nat
  kL : Nat
  eval_sound : ∀ m : Nat, ∃ ws : List Word,
    evaluateWord refuter (List.replicate m true) (cR * (m + 1) ^ kR) = some (packWords ws) ∧
    (∀ y ∈ ws, y.length ≤ cL * (m + 1) ^ kL) ∧
    ((∃ xs : Word, xs.length = m ∧ hasLocalDefect w xs = true) →
      ∃ y ∈ ws, CodedClockedFamily.run w y ≠ some (satWord y))

/-- **Clocked Candidate-List GST Refuter (`gst_clocked_candidate_list_refuter`):**
Every clocked candidate solver `w` admits an explicit polynomial-time `BinaryMachine` refuter
(`gstListRefuterProg w`) computing `packWords (clRefuterCandidates w m)` from unary `1^m` in
`gstListConst w * (m + 1) ^ gstListDeg w` steps, containing a polynomial-length counterexample
whenever `w` has a local defect of length `m`. -/
def gst_clocked_candidate_list_refuter (w : Nat) : ClockedCandidateListRefuter w where
  refuter := gstListRefuterProg w
  cR := gstListConst w
  kR := gstListDeg w
  cL := clDefectLenConst w
  kL := clDefectLenDeg w
  eval_sound := fun m =>
    ⟨clRefuterCandidates w m, gstListRefuterProg_eval w m,
      fun y hy => Nat.le_trans (clRefuterCandidates_mem_length_le w m y hy)
        (clDefectFormulaWord_length_le w m),
      fun hdef => by
        obtain ⟨y, hy, _, hne⟩ := clRefuterCandidates_complete hdef
        exact ⟨y, hy, hne⟩⟩

end PNP.ClockedGSTRefuter
