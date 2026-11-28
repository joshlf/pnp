import PNP.ClockedAlternationCookLevinCompiler

/-!
# Clocked Binary-Machine Tableau Compiler and Word-Level SAT Self-Reduction

This module builds on `PNP.ClockedAlternationCookLevinCompiler` to construct the full streaming
Cook–Levin tableau compiler and word-level SAT self-reduction machinery in polynomial-time
clocked `BinaryMachine.Program`s (`InBM_P`, choice-free):

1. **Streaming Tableau Compiler (`sbCompileTableau`, `sb_compileTableau`,
   `bmTableauCompileBound_poly`):** Emits `bmTableauWord p x m T` bit-for-bit in quintic time.
2. **Clean Subroutine Simulation & Order/Arithmetic Helpers (`sbCleanSim`, `sbWordLexLt`,
   `sbPrefixVarCount`):** Deterministically invokes any clocked `BinaryMachine.Program` inside
   larger `StackBlock`s (cleaning registers `0..10`), compares words lexicographically, and
   computes `(prefixVarCount S, 2 ^ prefixVarCount S)`.
3. **Word-Level Formula Restriction & Zero-Variable Evaluation (`wordRestrictBody`,
   `sbWordRestrictBody`, `evalFormula0Body`, `sbEvalFormula0`):** Streaming syntactic variable
   restriction and RPN evaluation directly on `SATCertificate.encodeBody` bitstrings.
4. **Raw-Packet Lookup, Formula Evaluation & Downward Self-Reduction (`bmEvalRawFormula_inBM_P`,
   `bmSelfReduceEval_inBM_P`, `bmCheckPacketPair_inBM_P`):** Complete polynomial-time clocked
   verifiers powering `PNP.ClockedAlternationKannan`.
-/

namespace PNP.ClockedAlternationSelfReduce

open PNP.BinaryMachine (Program)
open PNP.OptimalProofSystems (pairProof unpackPairProof)
open PNP.ClockedAlternationCore
open PNP.ClockedAlternationHierarchy
open PNP.ClockedAlternationEvaluators
open PNP.ClockedAlternationPureTables
open PNP.ClockedAlternationCookLevin
open PNP.ClockedAlternationCookLevinCompiler

/-! ## Section 1: Streaming Cook–Levin Tableau Compiler (`sbCompileTableau`) -/

private theorem tabSliceEnv_upd_other {p : Program} {x : Word} {m T t : Nat} {st : SBState 16}
    (env : TabSliceEnv p x m T t st) {r : Fin 16} (hr : r = rX ∨ r = rRem ∨ r = rAcc) (w : Word) :
    TabSliceEnv p x m T t (sbUpd st r w) := by
  have hne : ∀ q : Fin 16, q ≠ rX → q ≠ rRem → q ≠ rAcc → q ≠ r := by
    intro q h0 h1 h2; rcases hr with rfl | rfl | rfl <;> assumption
  exact ⟨by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.hm],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.ht],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.hw],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.hf],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.hbase],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.hdown],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.hidx],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.hsubdn],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.hsubix],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.htbl],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.haux],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.hsbit],
    by rw [sbUpd_ne _ (hne _ (by decide) (by decide) (by decide)), env.hscr]⟩

private theorem tabSliceEnv_upd_base {p : Program} {x : Word} {m T t t' : Nat} {st : SBState 16}
    (env : TabSliceEnv p x m T t st) :
    TabSliceEnv p x m T t' (sbUpd st rBase (List.replicate (sliceBase m (bmTabFrame p x.length m T) t') true)) :=
  ⟨by rw [sbUpd_ne _ (by decide), env.hm], by rw [sbUpd_ne _ (by decide), env.ht],
   by rw [sbUpd_ne _ (by decide), env.hw], by rw [sbUpd_ne _ (by decide), env.hf],
   sbUpd_self _ _ _, by rw [sbUpd_ne _ (by decide), env.hdown],
   by rw [sbUpd_ne _ (by decide), env.hidx], by rw [sbUpd_ne _ (by decide), env.hsubdn],
   by rw [sbUpd_ne _ (by decide), env.hsubix], by rw [sbUpd_ne _ (by decide), env.htbl],
   by rw [sbUpd_ne _ (by decide), env.haux], by rw [sbUpd_ne _ (by decide), env.hsbit],
   by rw [sbUpd_ne _ (by decide), env.hscr]⟩

private def sbTabSetup (p : Program) : StackBlock 16 1 :=
  sbSeq1 (sbCopyWord 16 rT rW rScr)
    (sbSeq1 (sbCopyWord 16 rT rW rScr)
      (sbSeq1 (sbPushLenOnes 16 rX rW rScr)
        (sbSeq1 (sbCopyWord 16 rM rW rScr)
          (sbSeq1 (sbPushWord 16 rW [true, true])
            (sbSeq1 (sbPushWord 16 rF (List.replicate (2 * bmTabQ p + 9) true))
              (sbSeq1 (sbCopyWord 16 rW rF rScr)
                (sbSeq1 (sbCopyWord 16 rW rF rScr)
                  (sbSeq1 (sbCopyWord 16 rW rF rScr)
                    (sbCopyWord 16 rM rBase rScr)))))))))

private def sbEmitVarUnary : StackBlock 16 1 :=
  let step := sbSeq1 (sbCopyWord 16 rF rAcc rScr) (sbRet 1)
  sbSeq1 (sbCopyWord 16 rM rAcc rScr)
    (sbSeq1 (sbCopyWord 16 rT rRem rScr)
      (sbSeq1 (.push rRem true)
        (sbSeq1 (.loop (sbIfPop rRem (sbRet 0) step step))
          (.push rAcc false))))

private def sbEmitStepsLoop (p : Program) : StackBlock 16 1 :=
  let step := sbSeq1 (sbEmitConst [true, false])
    (sbSeq1 (sbEmitStepSlice p) (sbSeq1 (sbCopyWord 16 rF rBase rScr) (sbRet 1)))
  sbSeq1 (sbCopyWord 16 rT rRem rScr)
    (sbSeq1 (.loop (sbIfPop rRem (sbRet 0) step step))
      (sbEmitConst [false, true, false, false]))

private def sbTabBody (p : Program) : StackBlock 16 1 :=
  sbSeq1 (sbEmitConst [true, false, true, false])
    (sbSeq1 (sbEmitInitSlice p)
      (sbSeq1 (sbEmitStepsLoop p) (sbEmitAcceptSlice p)))

private def sbTabFinish : StackBlock 16 1 :=
  sbSeq1 (sbClear 16 rX)
    (sbSeq1 (sbClear 16 rM)
      (sbSeq1 (sbClear 16 rT)
        (sbSeq1 (sbClear 16 rW)
          (sbSeq1 (sbClear 16 rF)
            (sbSeq1 (sbClear 16 rBase) (sbRevInto 16 rAcc rX))))))

/-- Streaming 16-register `StackBlock` Cook–Levin tableau compiler. Given input word `x` in
register `0`, unary witness length `m` in register `1`, unary clock `T` in register `2`, and empty
registers `3..15`, writes `bmTableauWord p x m T` to register `0` and leaves registers `1..15`
empty. -/
def sbCompileTableau (p : Program) : StackBlock 16 1 :=
  sbSeq1 (sbTabSetup p) (sbSeq1 sbEmitVarUnary (sbSeq1 (sbTabBody p) sbTabFinish))

/-- Explicit step-count bound for `sbCompileTableau p` on input length `nx`, witness length `m`,
and clock bound `T`. -/
def bmTableauCompileBound (p : Program) (nx m T : Nat) : Nat :=
  (T + 2) * (bmStepSliceBound p nx m T + 10 * bmTabFrame p nx m T + 30) +
    3 * (15000 * (bmTabQ p + 4) ^ 2 * (T + nx + m + 2) ^ 4) +
    100 * bmTabN p nx m T + 500

/-- Exact correctness and polynomial step bound for `sbCompileTableau p`: starting from
`(r0 = x, r1 = 1^m, r2 = 1^T)` with registers `3..15` empty, it terminates with
`r0 = bmTableauWord p x m T` and registers `1..15` empty in at most
`bmTableauCompileBound p x.length m T` stack-block steps. -/
theorem sb_compileTableau (p : Program) (x : Word) (m T : Nat) (st : SBState 16)
    (hx : st ⟨0, by decide⟩ = x) (hm : st ⟨1, by decide⟩ = List.replicate m true)
    (ht : st ⟨2, by decide⟩ = List.replicate T true)
    (hrest : ∀ r : Fin 16, r ≠ ⟨0, by decide⟩ → r ≠ ⟨1, by decide⟩ → r ≠ ⟨2, by decide⟩ →
      st r = []) :
    SB (sbCompileTableau p) st 0 (sbUpd (fun _ => []) ⟨0, by decide⟩ (bmTableauWord p x m T))
      (bmTableauCompileBound p x.length m T) := by
  let W := bmTabW x.length m T
  let F := bmTabFrame p x.length m T
  let N := bmTabN p x.length m T
  let Q := bmTabQ p
  have hhr : ∀ r : Fin 16, r ≠ rX → r ≠ rM → r ≠ rT → st r = [] := hrest
  have hx' : st rX = x := hx
  have hm' : st rM = List.replicate m true := hm
  have ht' : st rT = List.replicate T true := ht
  have hF_le_N : F ≤ N := by
    have h1 : 1 * F ≤ (T + 1) * F := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at h1; dsimp only [N, bmTabN]; exact le_trans h1 (Nat.le_add_left _ _)
  have hW_le_F : W ≤ F := by dsimp only [F, bmTabFrame, W]; omega
  have hQ_le_F : Q ≤ F := by dsimp only [F, bmTabFrame, Q]; omega
  have hSum_le_W : x.length + m + T ≤ W := by dsimp only [W, bmTabW]; omega
  have hBase_le_N : sliceBase m F T ≤ N := by
    have h1 : T * F ≤ (T + 1) * F := Nat.mul_le_mul_right _ (by omega)
    dsimp only [sliceBase, N, bmTabN, F] at h1 ⊢; omega
  have hTF_le_N : (T + 1) * F ≤ N := by dsimp only [N, bmTabN, F]; omega
  have hT_le_N : T + 1 ≤ N := by
    have hF_pos : 1 ≤ F := by dsimp only [F, bmTabFrame]; omega
    exact le_trans (by have := Nat.mul_le_mul_left (T + 1) hF_pos; rwa [Nat.mul_one] at this) hTF_le_N
  -- Phase 1: setup geometry registers rW, rF, rBase.
  have eW1 := sb_copyWord (by decide : rT ≠ rW) (by decide : rT ≠ rScr) (by decide : rW ≠ rScr)
    st (hhr rScr (by decide) (by decide) (by decide))
  rw [ht', hhr rW (by decide) (by decide) (by decide), List.length_replicate, List.append_nil] at eW1
  have eW2 := sb_copyWord (by decide : rT ≠ rW) (by decide : rT ≠ rScr) (by decide : rW ≠ rScr)
    (sbUpd st rW (List.replicate T true))
    (by rw [sbUpd_ne _ (by decide), hhr rScr (by decide) (by decide) (by decide)])
  rw [sbUpd_ne _ (by decide), ht', sbUpd_self, sbUpd_override,
    List.length_replicate, ← List.replicate_add] at eW2
  have eW3 := sb_pushLenOnes (by decide : rX ≠ rW) (by decide : rX ≠ rScr) (by decide : rW ≠ rScr)
    (sbUpd st rW (List.replicate (T + T) true))
    (by rw [sbUpd_ne _ (by decide), hhr rScr (by decide) (by decide) (by decide)])
  rw [sbUpd_ne _ (by decide), hx', sbUpd_self, sbUpd_override, ← List.replicate_add] at eW3
  have eW4 := sb_copyWord (by decide : rM ≠ rW) (by decide : rM ≠ rScr) (by decide : rW ≠ rScr)
    (sbUpd st rW (List.replicate (x.length + (T + T)) true))
    (by rw [sbUpd_ne _ (by decide), hhr rScr (by decide) (by decide) (by decide)])
  rw [sbUpd_ne _ (by decide), hm', sbUpd_self, sbUpd_override,
    List.length_replicate, ← List.replicate_add] at eW4
  have eW5 := sb_pushWord rW [true, true] (sbUpd st rW (List.replicate (m + (x.length + (T + T))) true))
  rw [sbUpd_self, sbUpd_override,
    show [true, true] ++ List.replicate (m + (x.length + (T + T))) true = List.replicate W true by
      dsimp only [W, bmTabW]
      rw [show 2 * T + x.length + m + 2 = (m + (x.length + (T + T))) + 1 + 1 by omega]; rfl] at eW5
  let sW := sbUpd st rW (List.replicate W true)
  have eF0 := sb_pushWord rF (List.replicate (2 * Q + 9) true) sW
  rw [show sW rF = [] by dsimp only [sW]; rw [sbUpd_ne _ (by decide), hhr rF (by decide) (by decide) (by decide)],
    List.append_nil, List.length_replicate] at eF0
  have hscr_sW : ∀ w, (sbUpd sW rF w) rScr = [] := fun _ => by
    dsimp only [sW]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hhr rScr (by decide) (by decide) (by decide)]
  have eF1 := sb_copyWord (by decide : rW ≠ rF) (by decide : rW ≠ rScr) (by decide : rF ≠ rScr)
    (sbUpd sW rF (List.replicate (2 * Q + 9) true)) (hscr_sW _)
  rw [sbUpd_ne _ (by decide), show sW rW = List.replicate W true from sbUpd_self _ _ _,
    sbUpd_self, sbUpd_override, List.length_replicate, ← List.replicate_add] at eF1
  have eF2 := sb_copyWord (by decide : rW ≠ rF) (by decide : rW ≠ rScr) (by decide : rF ≠ rScr)
    (sbUpd sW rF (List.replicate (W + (2 * Q + 9)) true)) (hscr_sW _)
  rw [sbUpd_ne _ (by decide), show sW rW = List.replicate W true from sbUpd_self _ _ _,
    sbUpd_self, sbUpd_override, List.length_replicate, ← List.replicate_add] at eF2
  have eF3 := sb_copyWord (by decide : rW ≠ rF) (by decide : rW ≠ rScr) (by decide : rF ≠ rScr)
    (sbUpd sW rF (List.replicate (W + (W + (2 * Q + 9))) true)) (hscr_sW _)
  rw [sbUpd_ne _ (by decide), show sW rW = List.replicate W true from sbUpd_self _ _ _,
    sbUpd_self, sbUpd_override, List.length_replicate, ← List.replicate_add,
    show W + (W + (W + (2 * Q + 9))) = F by dsimp only [F, bmTabFrame, W, Q]; omega] at eF3
  let sF := sbUpd sW rF (List.replicate F true)
  have eB0 := sb_copyWord (by decide : rM ≠ rBase) (by decide : rM ≠ rScr) (by decide : rBase ≠ rScr) sF
    (hscr_sW _)
  rw [show sF rM = List.replicate m true by
      dsimp only [sF, sW]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hm'],
    show sF rBase = [] by
      dsimp only [sF, sW]
      rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hhr rBase (by decide) (by decide) (by decide)],
    List.length_replicate, List.append_nil] at eB0
  let s1 := sbUpd sF rBase (List.replicate m true)
  have eSetup : SB (sbTabSetup p) st 0 s1 (40 * N + 200) :=
    sb_weaken (sb_seq1 eW1 (sb_seq1 eW2 (sb_seq1 eW3 (sb_seq1 eW4 (sb_seq1 eW5
      (sb_seq1 eF0 (sb_seq1 eF1 (sb_seq1 eF2 (sb_seq1 eF3 eB0)))))))))
      (by simp only [List.length_cons, List.length_nil]; omega)
  have hs1_other : ∀ r : Fin 16, r ≠ rX → r ≠ rM → r ≠ rT → r ≠ rW → r ≠ rF → r ≠ rBase → s1 r = [] := by
    intro r h0 h1 h2 h3 h4 h5
    dsimp only [s1, sF, sW]; rw [sbUpd_ne _ h5, sbUpd_ne _ h4, sbUpd_ne _ h3, hhr r h0 h1 h2]
  have hs1_x : s1 rX = x := by
    dsimp only [s1, sF, sW]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hx']
  have hs1_m : s1 rM = List.replicate m true := by
    dsimp only [s1, sF, sW]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hm']
  have hs1_t : s1 rT = List.replicate T true := by
    dsimp only [s1, sF, sW]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), ht']
  have hs1_w : s1 rW = List.replicate W true := by
    dsimp only [s1, sF, sW]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
  have hs1_f : s1 rF = List.replicate F true := by dsimp only [s1, sF]; rw [sbUpd_ne _ (by decide), sbUpd_self]
  have hs1_b : s1 rBase = List.replicate m true := sbUpd_self _ _ _
  have env0 : TabSliceEnv p x m T 0 s1 :=
    ⟨hs1_m, hs1_t, hs1_w, hs1_f, by simpa [sliceBase] using hs1_b,
      hs1_other rDown (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs1_other rIdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs1_other rSubDn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs1_other rSubIx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs1_other rTbl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs1_other rAux (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs1_other rSBit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs1_other rScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  -- Phase 2: emit unary(N) onto rAcc.
  have hAddF : ∀ (n accN : Nat) (s : SBState 16), s rF = List.replicate F true → s rScr = [] →
      s rRem = List.replicate n true → s rAcc = List.replicate accN true →
      SB (.loop (sbIfPop rRem (sbRet 0) (sbSeq1 (sbCopyWord 16 rF rAcc rScr) (sbRet 1))
          (sbSeq1 (sbCopyWord 16 rF rAcc rScr) (sbRet 1))))
        s 0 (sbUpd (sbUpd s rRem []) rAcc (List.replicate (n * F + accN) true)) (n * (7 * F + 7) + 2) := by
    intro n; induction n with
    | zero =>
        intro accN s _ _ hr ha
        have heq : sbUpd (sbUpd s rRem []) rAcc (List.replicate (0 * F + accN) true) = s := by
          funext r; dsimp only [sbUpd]; by_cases h1 : r = rAcc; · subst h1; simp [ha]
          by_cases h2 : r = rRem; · subst h2; simp [h1, hr]
          simp [h1, h2]
        rw [heq]; exact sb_weaken (sb_loop_exit (sb_ifPop_empty hr (sb_ret 0 s))) (by simp)
    | succ n ih =>
        intro accN s hf hs hr ha
        let s' := sbUpd s rRem (List.replicate n true)
        have ec := sb_copyWord (by decide : rF ≠ rAcc) (by decide : rF ≠ rScr) (by decide : rAcc ≠ rScr) s'
          (by dsimp only [s']; rw [sbUpd_ne _ (by decide), hs])
        rw [show s' rF = List.replicate F true by dsimp only [s']; rw [sbUpd_ne _ (by decide), hf],
          show s' rAcc = List.replicate accN true by dsimp only [s']; rw [sbUpd_ne _ (by decide), ha],
          List.length_replicate, ← List.replicate_add] at ec
        have hrec := ih (F + accN) (sbUpd s' rAcc (List.replicate (F + accN) true))
          (by dsimp only [s']; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hf])
          (by dsimp only [s']; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hs])
          (by dsimp only [s']; rw [sbUpd_ne _ (by decide), sbUpd_self]) (sbUpd_self _ _ _)
        have heq : sbUpd (sbUpd (sbUpd s' rAcc (List.replicate (F + accN) true)) rRem []) rAcc
            (List.replicate (n * F + (F + accN)) true) =
            sbUpd (sbUpd s rRem []) rAcc (List.replicate ((n + 1) * F + accN) true) := by
          funext r; dsimp only [s', sbUpd]; by_cases h1 : r = rAcc
          · subst h1; simp [Nat.add_mul, Nat.add_assoc]
          by_cases h2 : r = rRem; · subst h2; simp [h1]
          simp [h1, h2]
        rw [heq] at hrec
        exact sb_weaken (sb_loop_step
          (sb_ifPop_true (by rw [hr, List.replicate_succ] : s rRem = true :: List.replicate n true)
            (sb_seq1 ec (sb_ret (1 : Fin 2) _))) hrec)
          (by simp only [Nat.add_mul, Nat.one_mul]; omega)
  have eU1 := sb_copyWord (by decide : rM ≠ rAcc) (by decide : rM ≠ rScr) (by decide : rAcc ≠ rScr) s1 env0.hscr
  rw [hs1_m, hs1_other rAcc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    List.length_replicate, List.append_nil] at eU1
  have eU2 := sb_copyWord (by decide : rT ≠ rRem) (by decide : rT ≠ rScr) (by decide : rRem ≠ rScr)
    (sbUpd s1 rAcc (List.replicate m true)) (by rw [sbUpd_ne _ (by decide), env0.hscr])
  rw [sbUpd_ne _ (by decide), hs1_t, sbUpd_ne _ (by decide),
    hs1_other rRem (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    List.length_replicate, List.append_nil] at eU2
  have eU3 := sb_push rRem true (sbUpd (sbUpd s1 rAcc (List.replicate m true)) rRem (List.replicate T true))
  rw [sbUpd_self, sbUpd_override, ← List.replicate_succ] at eU3
  have eU4 := hAddF (T + 1) m (sbUpd (sbUpd s1 rAcc (List.replicate m true)) rRem (List.replicate (T + 1) true))
    (by rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hs1_f])
    (by rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env0.hscr]) (sbUpd_self _ _ _)
    (by rw [sbUpd_ne _ (by decide), sbUpd_self])
  have eU5 := sb_push rAcc false (sbUpd (sbUpd (sbUpd (sbUpd s1 rAcc (List.replicate m true))
    rRem (List.replicate (T + 1) true)) rRem []) rAcc (List.replicate ((T + 1) * F + m) true))
  let u0 := SATCertificate.unary (bmTableauVarCount p x m T)
  rw [show sbUpd (sbUpd (sbUpd (sbUpd (sbUpd s1 rAcc (List.replicate m true))
      rRem (List.replicate (T + 1) true)) rRem []) rAcc (List.replicate ((T + 1) * F + m) true)) rAcc
      (false :: (sbUpd (sbUpd (sbUpd (sbUpd s1 rAcc (List.replicate m true))
      rRem (List.replicate (T + 1) true)) rRem []) rAcc (List.replicate ((T + 1) * F + m) true)) rAcc) =
      sbUpd s1 rAcc u0.reverse by
    funext r; dsimp only [u0, sbUpd]; by_cases h1 : r = rAcc
    · subst h1; simp [SATCertificate.unary, bmTableauVarCount, F, List.reverse_append,
        List.reverse_replicate, Nat.add_comm]
    by_cases h2 : r = rRem
    · subst h2; simp [h1, hs1_other rRem (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [h1, h2]] at eU5
  have hB1 : (T + 1) * (7 * F + 7) ≤ 14 * N := by rw [Nat.mul_add]; nlinarith
  have eUnary : SB sbEmitVarUnary s1 0 (sbUpd s1 rAcc u0.reverse) (30 * N + 30) :=
    sb_weaken (sb_seq1 eU1 (sb_seq1 eU2 (sb_seq1 eU3 (sb_seq1 eU4 eU5)))) (by omega)
  -- Phase 3: emit body (conj headers, init slice, T step slices via rRem, accept slice).
  have eHdr := emits_const [true, false, true, false] s1 u0.reverse
  rw [← List.reverse_append] at eHdr
  have eInit := emits_initSlice p x m T s1 hs1_x env0 (u0 ++ [true, false, true, false]).reverse
  rw [← List.reverse_append] at eInit
  let wPre := u0 ++ [true, false, true, false] ++ encInitSliceWord p x m T
  have hStepLoop : ∀ (n off : Nat) (s : SBState 16), off + n = T →
      TabSliceEnv p x m T off s → s rRem = List.replicate n true →
      SB (.loop (sbIfPop rRem (sbRet 0)
            (sbSeq1 (sbEmitConst [true, false])
              (sbSeq1 (sbEmitStepSlice p) (sbSeq1 (sbCopyWord 16 rF rBase rScr) (sbRet 1))))
            (sbSeq1 (sbEmitConst [true, false])
              (sbSeq1 (sbEmitStepSlice p) (sbSeq1 (sbCopyWord 16 rF rBase rScr) (sbRet 1))))))
        s 0 (sbUpd (sbUpd (sbUpd s rRem []) rBase (List.replicate (sliceBase m F T) true)) rAcc
          ((encAndPrefixWord ((List.range n).map fun k => encStepSliceWord p x.length m T (off + k))).reverse
            ++ s rAcc))
        (n * (bmStepSliceBound p x.length m T + 7 * F + 10) + 2) := by
    intro n; induction n with
    | zero =>
        intro off s hsum envS hrem
        have heq : sbUpd (sbUpd (sbUpd s rRem []) rBase (List.replicate (sliceBase m F T) true)) rAcc
            ((encAndPrefixWord ((List.range 0).map fun k =>
              encStepSliceWord p x.length m T (off + k))).reverse ++ s rAcc) = s := by
          funext r; dsimp only [sbUpd]; by_cases h1 : r = rAcc; · subst h1; simp [encAndPrefixWord]
          by_cases h2 : r = rBase; · subst h2; simp [h1, envS.hbase, show off = T by omega, F]
          by_cases h3 : r = rRem; · subst h3; simp [h1, h2, hrem]
          simp [h1, h2, h3]
        rw [heq]; exact sb_weaken (sb_loop_exit (sb_ifPop_empty hrem (sb_ret 0 s))) (by simp)
    | succ n ih =>
        intro off s hsum envS hrem
        let s' := sbUpd s rRem (List.replicate n true)
        have envS' : TabSliceEnv p x m T off s' := tabSliceEnv_upd_other envS (Or.inr (Or.inl rfl)) _
        have eC := emits_const [true, false] s' (s rAcc)
        rw [show sbUpd s' rAcc (s rAcc) = s' by
          dsimp only [s']; rw [← sbUpd_ne s (by decide : rAcc ≠ rRem) (List.replicate n true),
            sbUpd_eq_self]] at eC
        have eS := emits_stepSlice p x m T off (by omega) s' envS' ([true, false].reverse ++ s rAcc)
        let sA := sbUpd s' rAcc
          ((encStepSliceWord p x.length m T off).reverse ++ ([true, false].reverse ++ s rAcc))
        have eB := sb_copyWord (by decide : rF ≠ rBase) (by decide : rF ≠ rScr) (by decide : rBase ≠ rScr) sA
          (by dsimp only [sA]; rw [sbUpd_ne _ (by decide), envS'.hscr])
        rw [show sA rF = List.replicate F true by dsimp only [sA]; rw [sbUpd_ne _ (by decide), envS'.hf],
          show sA rBase = List.replicate (sliceBase m F off) true by
            dsimp only [sA]; rw [sbUpd_ne _ (by decide), envS'.hbase],
          List.length_replicate, ← List.replicate_add, Nat.add_comm F, ← sliceBase_succ] at eB
        let sN := sbUpd sA rBase (List.replicate (sliceBase m F (off + 1)) true)
        have envN : TabSliceEnv p x m T (off + 1) sN :=
          tabSliceEnv_upd_base (tabSliceEnv_upd_other envS' (Or.inr (Or.inr rfl)) _)
        have hrec := ih (off + 1) sN (by omega) envN
          (by dsimp only [sN, sA, s']; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self])
        have heq : sbUpd (sbUpd (sbUpd sN rRem []) rBase (List.replicate (sliceBase m F T) true)) rAcc
            ((encAndPrefixWord ((List.range n).map fun k =>
              encStepSliceWord p x.length m T (off + 1 + k))).reverse ++ sN rAcc) =
            sbUpd (sbUpd (sbUpd s rRem []) rBase (List.replicate (sliceBase m F T) true)) rAcc
            ((encAndPrefixWord ((List.range (n + 1)).map fun k =>
              encStepSliceWord p x.length m T (off + k))).reverse ++ s rAcc) := by
          funext r; dsimp only [sN, sA, s', sbUpd]; by_cases h1 : r = rAcc
          · subst h1; simp only [ite_true, (by decide : rAcc ≠ rBase), ite_false]
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [encAndPrefixWord, Function.comp_def, Nat.add_zero, List.reverse_append, List.append_assoc]
            congr 1; congr 1; congr 1; apply List.map_congr_left; intro k _; congr 1; omega
          by_cases h2 : r = rBase; · subst h2; simp [h1]
          by_cases h3 : r = rRem; · subst h3; simp [h1, h2]
          simp [h1, h2, h3]
        rw [heq] at hrec
        exact sb_weaken (sb_loop_step
          (sb_ifPop_true (by rw [hrem, List.replicate_succ] : s rRem = true :: List.replicate n true)
            (sb_seq1 eC (sb_seq1 eS (sb_seq1 eB (sb_ret (1 : Fin 2) sN))))) hrec)
          (by simp only [Nat.add_mul, Nat.one_mul, List.length_cons, List.length_nil]; omega)
  have eRm := sb_copyWord (by decide : rT ≠ rRem) (by decide : rT ≠ rScr) (by decide : rRem ≠ rScr)
    (sbUpd s1 rAcc wPre.reverse) (by rw [sbUpd_ne _ (by decide), env0.hscr])
  rw [sbUpd_ne _ (by decide), hs1_t, sbUpd_ne _ (by decide),
    hs1_other rRem (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    List.length_replicate, List.append_nil] at eRm
  let sLp0 := sbUpd (sbUpd s1 rAcc wPre.reverse) rRem (List.replicate T true)
  have envLp0 : TabSliceEnv p x m T 0 sLp0 :=
    tabSliceEnv_upd_other (tabSliceEnv_upd_other env0 (Or.inr (Or.inr rfl)) _) (Or.inr (Or.inl rfl)) _
  have eLp := hStepLoop T 0 sLp0 (Nat.zero_add T) envLp0 (sbUpd_self _ _ _)
  let sEnd := sbUpd s1 rBase (List.replicate (sliceBase m F T) true)
  let stepsWs := (List.range T).map fun t => encStepSliceWord p x.length m T t
  have heqLp : sbUpd (sbUpd (sbUpd sLp0 rRem []) rBase (List.replicate (sliceBase m F T) true)) rAcc
      ((encAndPrefixWord ((List.range T).map fun k =>
        encStepSliceWord p x.length m T (0 + k))).reverse ++ sLp0 rAcc) =
      sbUpd sEnd rAcc ((wPre ++ encAndPrefixWord stepsWs).reverse) := by
    funext r; dsimp only [sEnd, sLp0, stepsWs, sbUpd]; by_cases h1 : r = rAcc
    · subst h1; simp [(by decide : rAcc ≠ rRem), List.reverse_append]
    by_cases h2 : r = rBase; · subst h2; simp [h1]
    by_cases h3 : r = rRem
    · subst h3; simp [h1, h2, hs1_other rRem (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [h1, h2, h3]
  rw [heqLp] at eLp
  have eEnd := emits_const [false, true, false, false] sEnd (wPre ++ encAndPrefixWord stepsWs).reverse
  rw [← List.reverse_append,
    show (wPre ++ encAndPrefixWord stepsWs) ++ [false, true, false, false] = wPre ++ encAndListWord stepsWs by
      rw [List.append_assoc, ← encAndListWord_eq_prefix]] at eEnd
  have envT : TabSliceEnv p x m T T sEnd := tabSliceEnv_upd_base env0
  have eAcc := emits_acceptSlice p x m T sEnd envT (wPre ++ encAndListWord stepsWs).reverse
  rw [← List.reverse_append] at eAcc
  have hWordEq : wPre ++ encAndListWord stepsWs ++ encAcceptSliceWord p x.length m T = bmTableauWord p x m T := by
    simp [wPre, u0, stepsWs, bmTableauWord, bmTableauBodyWord, SATCertificate.encConjBody, List.append_assoc]
  rw [hWordEq] at eAcc
  let sA0 := sbUpd sEnd rAcc (bmTableauWord p x m T).reverse
  have hB2 : T * (bmStepSliceBound p x.length m T + 7 * F + 10) + 2 * bmStepSliceBound p x.length m T ≤
      (T + 2) * (bmStepSliceBound p x.length m T + 10 * F + 30) := by nlinarith
  have eBody : SB (sbTabBody p) (sbUpd s1 rAcc u0.reverse) 0 sA0
      ((T + 2) * (bmStepSliceBound p x.length m T + 10 * F + 30) + 10 * N + 30) :=
    sb_weaken (sb_seq1 eHdr (sb_seq1 eInit (sb_seq1 (sb_seq1 eRm (sb_seq1 eLp eEnd)) eAcc)))
      (by simp only [List.length_cons, List.length_nil]; omega)
  -- Phase 4: clear working registers and reverse rAcc into rX.
  have eC1 := sb_clear rX sA0
  have eC2 := sb_clear rM (sbUpd sA0 rX [])
  have eC3 := sb_clear rT (sbUpd (sbUpd sA0 rX []) rM [])
  have eC4 := sb_clear rW (sbUpd (sbUpd (sbUpd sA0 rX []) rM []) rT [])
  have eC5 := sb_clear rF (sbUpd (sbUpd (sbUpd (sbUpd sA0 rX []) rM []) rT []) rW [])
  have eC6 := sb_clear rBase (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd sA0 rX []) rM []) rT []) rW []) rF [])
  let sClr := sbUpd (fun _ => []) rAcc (bmTableauWord p x m T).reverse
  have hClrEq : sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd sA0 rX []) rM []) rT []) rW []) rF []) rBase [] = sClr := by
    funext r; dsimp only [sClr, sA0, sEnd, sbUpd]
    by_cases h5 : r = rBase; · subst h5; simp [(by decide : rBase ≠ rAcc)]
    by_cases h4 : r = rF; · subst h4; simp [h5, (by decide : rF ≠ rAcc)]
    by_cases h3 : r = rW; · subst h3; simp [h5, h4, (by decide : rW ≠ rAcc)]
    by_cases h2 : r = rT; · subst h2; simp [h5, h4, h3, (by decide : rT ≠ rAcc)]
    by_cases h1 : r = rM; · subst h1; simp [h5, h4, h3, h2, (by decide : rM ≠ rAcc)]
    by_cases h0 : r = rX; · subst h0; simp [h5, h4, h3, h2, h1, (by decide : rX ≠ rAcc)]
    by_cases ha : r = rAcc; · subst ha; simp [h5, h4, h3, h2, h1, h0]
    simp [h5, h4, h3, h2, h1, h0, ha, hs1_other r h0 h1 h2 h3 h4 h5]
  rw [hClrEq] at eC6
  have eRev := sb_revInto (by decide : rAcc ≠ rX) sClr
  rw [show sbUpd (sbUpd sClr rAcc []) rX ((sClr rAcc).reverse ++ sClr rX) =
      sbUpd (fun _ => []) rX (bmTableauWord p x m T) by
    funext r; dsimp only [sClr, sbUpd]; by_cases h0 : r = rX; · subst h0; simp [(by decide : rX ≠ rAcc)]
    by_cases ha : r = rAcc; · subst ha; simp [h0]
    simp [h0, ha],
    show (sClr rAcc).length = (bmTableauWord p x m T).length by
      dsimp only [sClr]; rw [sbUpd_self, List.length_reverse]] at eRev
  have hClrLen : (sA0 rX).length = x.length ∧ (sbUpd sA0 rX [] rM).length = m ∧
      (sbUpd (sbUpd sA0 rX []) rM [] rT).length = T ∧
      (sbUpd (sbUpd (sbUpd sA0 rX []) rM []) rT [] rW).length = W ∧
      (sbUpd (sbUpd (sbUpd (sbUpd sA0 rX []) rM []) rT []) rW [] rF).length = F ∧
      (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd sA0 rX []) rM []) rT []) rW []) rF [] rBase).length = sliceBase m F T := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [sA0, sEnd]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hs1_x]
    · dsimp only [sA0, sEnd]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        hs1_m, List.length_replicate]
    · dsimp only [sA0, sEnd]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        sbUpd_ne _ (by decide), hs1_t, List.length_replicate]
    · dsimp only [sA0, sEnd]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hs1_w, List.length_replicate]
    · dsimp only [sA0, sEnd]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hs1_f, List.length_replicate]
    · dsimp only [sA0, sEnd]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self, List.length_replicate]
  have hLen := bmTableauWord_length_le p x m T
  have eFin : SB sbTabFinish
      sA0 0 (sbUpd (fun _ => []) rX (bmTableauWord p x m T))
      (20 * N + 3 * (15000 * (Q + 4) ^ 2 * (T + x.length + m + 2) ^ 4) + 30) :=
    sb_weaken (sb_seq1 eC1 (sb_seq1 eC2 (sb_seq1 eC3 (sb_seq1 eC4 (sb_seq1 eC5 (sb_seq1 eC6 eRev))))))
      (by rw [hClrLen.1, hClrLen.2.1, hClrLen.2.2.1, hClrLen.2.2.2.1, hClrLen.2.2.2.2.1, hClrLen.2.2.2.2.2]
          dsimp only [Q] at *; omega)
  exact sb_weaken (sb_seq1 eSetup (sb_seq1 eUnary (sb_seq1 eBody eFin)))
    (by dsimp only [bmTableauCompileBound, W, F, N, Q]; omega)

/-- Quintic polynomial bound on `bmTableauCompileBound p nx m T` in `nx + m + T + 2`. -/
theorem bmTableauCompileBound_poly (p : Program) :
    ∃ c : Nat, ∀ nx m T : Nat,
      bmTableauCompileBound p nx m T ≤ c * (nx + m + T + 2) ^ 5 := by
  let Q := bmTabQ p
  let A := 2 * Q + 17
  let B := (1200 * Q + 6000) * A ^ 2 + (tabTransWord p).length + 70000 * A + 20000
  refine ⟨B + 10 * A + 30 + 45000 * (Q + 4) ^ 2 + 100 * A + 500, fun nx m T => ?_⟩
  let S := nx + m + T + 2
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS2 : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right S hS1
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS4 : S ^ 3 ≤ S ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS5 : S ^ 4 ≤ S ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS4_pos : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS1
  have hS5_pos : 1 ≤ S ^ 5 := Nat.one_le_pow 5 S hS1
  have hW : bmTabW nx m T ≤ 2 * S := by dsimp only [bmTabW, S]; omega
  have hF0 : bmTabFrame p nx m T ≤ (2 * Q + 15) * S := by
    have hQ1 : 2 * Q + 9 ≤ (2 * Q + 9) * S := Nat.le_mul_of_pos_right _ hS1
    have h3W : 3 * bmTabW nx m T ≤ 6 * S := by omega
    have hsum : (2 * Q + 9) * S + 6 * S = (2 * Q + 15) * S := by rw [← Nat.add_mul]
    dsimp only [bmTabFrame, Q] at hQ1 hsum ⊢; omega
  have hF : bmTabFrame p nx m T ≤ A * S := le_trans hF0 (Nat.mul_le_mul_right S (by dsimp only [A]; omega))
  have hN : bmTabN p nx m T ≤ A * S ^ 2 := by
    have hT1 : T + 1 ≤ S := by dsimp only [S]; omega
    have h1 : (T + 1) * bmTabFrame p nx m T ≤ S * ((2 * Q + 15) * S) := Nat.mul_le_mul hT1 hF0
    have h2 : S * ((2 * Q + 15) * S) = (2 * Q + 15) * S ^ 2 := by
      rw [Nat.mul_left_comm, ← Nat.pow_two]
    have hmS2 : m ≤ S ^ 2 := le_trans (by dsimp only [S]; omega) hS2
    have hA : S ^ 2 + (2 * Q + 15) * S ^ 2 ≤ A * S ^ 2 := by
      have : S ^ 2 + (2 * Q + 15) * S ^ 2 = (2 * Q + 16) * S ^ 2 := by
        rw [show S ^ 2 + (2 * Q + 15) * S ^ 2 = 1 * S ^ 2 + (2 * Q + 15) * S ^ 2 by rw [Nat.one_mul],
          ← Nat.add_mul]; congr 1; omega
      rw [this]; exact Nat.mul_le_mul_right _ (by dsimp only [A]; omega)
    dsimp only [bmTabN]; omega
  have hN2 : (bmTabN p nx m T) ^ 2 ≤ A ^ 2 * S ^ 4 := by
    calc (bmTabN p nx m T) ^ 2 ≤ (A * S ^ 2) ^ 2 := Nat.pow_le_pow_left hN 2
      _ = A ^ 2 * (S ^ 2) ^ 2 := Nat.mul_pow A (S ^ 2) 2
      _ = A ^ 2 * S ^ 4 := by rw [← Nat.pow_mul]
  have hStep : bmStepSliceBound p nx m T ≤ B * S ^ 4 := by
    have h1 : (1200 * Q + 6000) * (bmTabN p nx m T) ^ 2 ≤ ((1200 * Q + 6000) * A ^ 2) * S ^ 4 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hN2
    have h2 : (tabTransWord p).length ≤ (tabTransWord p).length * S ^ 4 :=
      Nat.le_mul_of_pos_right _ hS4_pos
    have hN4 : bmTabN p nx m T ≤ A * S ^ 4 := le_trans hN (Nat.mul_le_mul_left A (le_trans hS3 hS4))
    have h3 : 70000 * bmTabN p nx m T ≤ (70000 * A) * S ^ 4 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hN4
    have h4 : 20000 ≤ 20000 * S ^ 4 := Nat.le_mul_of_pos_right _ hS4_pos
    have hB : B * S ^ 4 = ((1200 * Q + 6000) * A ^ 2) * S ^ 4 + (tabTransWord p).length * S ^ 4 +
        (70000 * A) * S ^ 4 + 20000 * S ^ 4 := by
      dsimp only [B]; simp only [Nat.add_mul]
    dsimp only [bmStepSliceBound, Q] at h1 hB ⊢; omega
  have hT2 : T + 2 ≤ S := by dsimp only [S]; omega
  have hTerm1 : (T + 2) * (bmStepSliceBound p nx m T + 10 * bmTabFrame p nx m T + 30) ≤
      (B + 10 * A + 30) * S ^ 5 := by
    have hF4 : 10 * bmTabFrame p nx m T ≤ (10 * A) * S ^ 4 := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 10 (le_trans hF (Nat.mul_le_mul_left A (le_trans hS2 (le_trans hS3 hS4))))
    have h30 : 30 ≤ 30 * S ^ 4 := Nat.le_mul_of_pos_right _ hS4_pos
    have hIn : bmStepSliceBound p nx m T + 10 * bmTabFrame p nx m T + 30 ≤ (B + 10 * A + 30) * S ^ 4 := by
      simp only [Nat.add_mul]; omega
    calc (T + 2) * (bmStepSliceBound p nx m T + 10 * bmTabFrame p nx m T + 30)
        ≤ S * ((B + 10 * A + 30) * S ^ 4) := Nat.mul_le_mul hT2 hIn
      _ = (B + 10 * A + 30) * (S ^ 4 * S) := by rw [Nat.mul_left_comm, Nat.mul_comm S (S ^ 4)]
      _ = (B + 10 * A + 30) * S ^ 5 := by rw [← Nat.pow_succ]
  have hTerm2 : 3 * (15000 * (Q + 4) ^ 2 * (T + nx + m + 2) ^ 4) ≤ 45000 * (Q + 4) ^ 2 * S ^ 5 := by
    rw [show T + nx + m + 2 = S by dsimp only [S]; omega]
    have h1 : 45000 * (Q + 4) ^ 2 * S ^ 4 ≤ 45000 * (Q + 4) ^ 2 * S ^ 5 :=
      Nat.mul_le_mul_left _ hS5
    have h2 : 3 * (15000 * (Q + 4) ^ 2 * S ^ 4) = 45000 * (Q + 4) ^ 2 * S ^ 4 := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  have hTerm3 : 100 * bmTabN p nx m T + 500 ≤ (100 * A + 500) * S ^ 5 := by
    have hN5 : 100 * bmTabN p nx m T ≤ (100 * A) * S ^ 5 := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 100 (le_trans hN (Nat.mul_le_mul_left A (le_trans hS3 (le_trans hS4 hS5))))
    have h500 : 500 ≤ 500 * S ^ 5 := Nat.le_mul_of_pos_right _ hS5_pos
    rw [Nat.add_mul]; omega
  dsimp only [bmTableauCompileBound, Q, S] at hTerm1 hTerm2 hTerm3 ⊢
  simp only [Nat.add_mul] at hTerm1 hTerm2 hTerm3 ⊢
  omega

/-! ## Section 2: Clean Simulation, Arithmetic/Order Helpers, and Word-Level Self-Reduction -/

private theorem stackExec_reg_len_le {k m : Nat} {B : StackBlock k m}
    {regs regs' : List Word} {q : Fin m} {s pk : Nat}
    (hex : StackExec k B regs q regs' s pk) :
    ∀ i : Fin k, (regs'.getD i.val []).length ≤ (regs.getD i.val []).length + s := by
  induction hex with
  | nop regs => intro i; omega
  | push r b regs hlen =>
      intro i
      by_cases h : r.val = i.val
      · have hi : i.val < regs.length := hlen ▸ i.isLt
        simp only [List.getD_eq_getElem?_getD, h, List.getElem?_set_self hi,
          List.getElem?_eq_getElem hi, Option.getD_some, List.length_cons]
        omega
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]; omega
  | pop_empty _ _ _ _ => intro i; omega
  | pop_cons r regs hlen c tl hcons =>
      intro i
      by_cases h : r.val = i.val
      · have hi : i.val < regs.length := hlen ▸ i.isLt
        have hr : r.val < regs.length := hlen ▸ r.isLt
        simp only [List.getD_eq_getElem?_getD, h, List.getElem?_set_self hi,
          List.getElem?_eq_getElem hi, Option.getD_some]
        have heq : regs[i.val]'hi = regs[r.val]'hr := by congr 1; exact h.symm
        rw [heq, hcons, List.length_cons]; omega
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]; omega
  | retarget _ _ _ _ _ _ _ _ ih => exact ih
  | seq _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      intro i; have h1 := ih1 i; have h2 := ih2 i; omega
  | loop_exit _ _ _ _ _ _ ih => exact ih
  | loop_step _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      intro i; have h1 := ih1 i; have h2 := ih2 i; omega

/-- Every register's length increases by at most the step bound `bd` of an `SB` judgment. -/
theorem sb_reg_len_le {k m : Nat} {B : StackBlock k m} {st st' : SBState k}
    {q : Fin m} {bd : Nat} (h : SB B st q st' bd) (i : Fin k) :
    (st' i).length ≤ (st i).length + bd := by
  obtain ⟨s, pk, hs, hex⟩ := h
  have h1 := stackExec_reg_len_le hex i
  have hget : ∀ f : SBState k, (List.ofFn f).getD i.val [] = f i := fun f => by
    simp [List.getD_eq_getElem?_getD]
  rw [hget st', hget st] at h1
  omega

private def sbClear11 (k : Nat) : StackBlock (k + 11) 1 :=
  let n := k + 11
  sbSeq1 (sbClear n ⟨0, by omega⟩) (sbSeq1 (sbClear n ⟨1, by omega⟩)
    (sbSeq1 (sbClear n ⟨2, by omega⟩) (sbSeq1 (sbClear n ⟨3, by omega⟩)
      (sbSeq1 (sbClear n ⟨4, by omega⟩) (sbSeq1 (sbClear n ⟨5, by omega⟩)
        (sbSeq1 (sbClear n ⟨6, by omega⟩) (sbSeq1 (sbClear n ⟨7, by omega⟩)
          (sbSeq1 (sbClear n ⟨8, by omega⟩) (sbSeq1 (sbClear n ⟨9, by omega⟩)
            (sbClear n ⟨10, by omega⟩))))))))))

private theorem sb_clear11 {k : Nat} (st : SBState (k + 11)) {M : Nat}
    (hM : ∀ i : Fin (k + 11), i.val ≤ 10 → (st i).length ≤ M) :
    SB (sbClear11 k) st 0 (fun i => if i.val ≤ 10 then [] else st i) (22 * M + 22) := by
  let n := k + 11
  let step := fun (j : Nat) (hj : j < n) (s : SBState n) => sbUpd s ⟨j, hj⟩ []
  let s0 := step 0 (by omega) st
  let s1 := step 1 (by omega) s0
  let s2 := step 2 (by omega) s1
  let s3 := step 3 (by omega) s2
  let s4 := step 4 (by omega) s3
  let s5 := step 5 (by omega) s4
  let s6 := step 6 (by omega) s5
  let s7 := step 7 (by omega) s6
  let s8 := step 8 (by omega) s7
  let s9 := step 9 (by omega) s8
  let s10 := step 10 (by omega) s9
  have hle : ∀ (s : SBState n) (r : Fin n) (i : Fin n),
      (sbUpd s r [] i).length ≤ (s i).length := fun s r i => by
    dsimp only [sbUpd]; split <;> simp
  have b0 : (st ⟨0, by omega⟩).length ≤ M := hM _ (by simp)
  have b1 : (s0 ⟨1, by omega⟩).length ≤ M := le_trans (hle ..) (hM _ (by simp))
  have b2 : (s1 ⟨2, by omega⟩).length ≤ M := le_trans (hle ..) (le_trans (hle ..) (hM _ (by simp)))
  have b3 : (s2 ⟨3, by omega⟩).length ≤ M :=
    le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (hM _ (by simp))))
  have b4 : (s3 ⟨4, by omega⟩).length ≤ M :=
    le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (hM _ (by simp)))))
  have b5 : (s4 ⟨5, by omega⟩).length ≤ M :=
    le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..)
      (le_trans (hle ..) (le_trans (hle ..) (hM _ (by simp))))))
  have b6 : (s5 ⟨6, by omega⟩).length ≤ M :=
    le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..)
      (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (hM _ (by simp)))))))
  have b7 : (s6 ⟨7, by omega⟩).length ≤ M :=
    le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..)
      (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (hM _ (by simp))))))))
  have b8 : (s7 ⟨8, by omega⟩).length ≤ M :=
    le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..)
      (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (hM _ (by simp)))))))))
  have b9 : (s8 ⟨9, by omega⟩).length ≤ M :=
    le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..)
      (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (hM _ (by simp))))))))))
  have b10 : (s9 ⟨10, by omega⟩).length ≤ M :=
    le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..)
      (le_trans (hle ..) (le_trans (hle ..) (le_trans (hle ..)
        (le_trans (hle ..) (le_trans (hle ..) (hM _ (by simp)))))))))))
  have hfin : s10 = fun i : Fin n => if i.val ≤ 10 then [] else st i := by
    funext ⟨v, hv⟩
    dsimp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, step, sbUpd]
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨
        v = 10 ∨ 11 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp
    · have hne : ∀ (j : Nat) (hj : j < n), j ≤ 10 → (⟨v, hv⟩ : Fin n) ≠ ⟨j, hj⟩ := fun j hj hle h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [show ¬(v ≤ 10) by omega, show v ≠ 0 by omega, show v ≠ 1 by omega,
        hne 2 (by omega) (by omega), hne 3 (by omega) (by omega), hne 4 (by omega) (by omega),
        hne 5 (by omega) (by omega), hne 6 (by omega) (by omega), hne 7 (by omega) (by omega),
        hne 8 (by omega) (by omega), hne 9 (by omega) (by omega), hne 10 (by omega) (by omega)]
  have hall : SB (sbClear11 k) st 0 s10 (22 * M + 22) :=
    sb_weaken (sb_seq1 (sb_clear ⟨0, by omega⟩ st) (sb_seq1 (sb_clear ⟨1, by omega⟩ s0)
      (sb_seq1 (sb_clear ⟨2, by omega⟩ s1) (sb_seq1 (sb_clear ⟨3, by omega⟩ s2)
        (sb_seq1 (sb_clear ⟨4, by omega⟩ s3) (sb_seq1 (sb_clear ⟨5, by omega⟩ s4)
          (sb_seq1 (sb_clear ⟨6, by omega⟩ s5) (sb_seq1 (sb_clear ⟨7, by omega⟩ s6)
            (sb_seq1 (sb_clear ⟨8, by omega⟩ s7) (sb_seq1 (sb_clear ⟨9, by omega⟩ s8)
              (sb_clear ⟨10, by omega⟩ s9))))))))))) (by omega)
  rwa [hfin] at hall

/-- Simulates clocked `BinaryMachine.Program` `p` on register `0` via `sbClockedSim` and then
deterministically clears scratch registers `0..10`, preserving registers `≥ 11` verbatim. -/
def sbCleanSim (p : Program) (ct kt k : Nat) (flip : Bool) : StackBlock (k + 11) 2 :=
  sbSeq2 (sbClockedSim p ct kt k flip)
    (sbSeq1 (sbClear11 k) (sbRet 0))
    (sbSeq1 (sbClear11 k) (sbRet 1))

/-- Polynomial constant factor for `sbCleanSim p ct kt`. -/
def cleanSimConst (p : Program) (ct kt : Nat) : Nat :=
  24 * (26 * kt + 16 * ct + (ct + 1) * (2 * p.length + 18) + 60) + 100

/-- Deterministic specification for `sbCleanSim`: runs `p` for `ct * (|pkt| + 2)^kt` steps,
exits `1` iff `xor (bmEvaluate p pkt fuel == some true) flip`, clears registers `0..10`, and
preserves registers `≥ 11` unchanged. -/
theorem sb_cleanSim {p : Program} {ct kt k : Nat} (flip : Bool)
    (pkt : Word) (st : SBState (k + 11))
    (h0 : st ⟨0, by omega⟩ = pkt)
    (hclr : ∀ i : Fin (k + 11), 1 ≤ i.val → i.val ≤ 10 → st i = []) :
    let fuel := ct * (pkt.length + 2) ^ kt
    let ans := xor (bmEvaluate p pkt fuel == some true) flip
    SB (sbCleanSim p ct kt k flip) st (if ans then 1 else 0)
      (fun i => if i.val ≤ 10 then [] else st i)
      (cleanSimConst p ct kt * (pkt.length + 2) ^ (kt + 1)) := by
  intro fuel ans
  let A := 26 * kt + 16 * ct + (ct + 1) * (2 * p.length + 18) + 60
  let B := A * (pkt.length + 2) ^ (kt + 1)
  obtain ⟨st', hsim, hpres⟩ := sb_clockedSim (p := p) (ct := ct) (kt := kt) (k := k) flip pkt st h0 hclr
  have hM : ∀ i : Fin (k + 11), i.val ≤ 10 → (st' i).length ≤ pkt.length + B := by
    intro i hi
    have h1 := sb_reg_len_le hsim i
    by_cases h0i : i.val = 0
    · have hfi : i = ⟨0, by omega⟩ := Fin.ext h0i
      have hsi : st i = pkt := by rw [hfi, h0]
      rw [hsi] at h1; exact h1
    · rw [hclr i (by omega) hi, List.length_nil] at h1; dsimp only [B, A] at *; omega
  have hcl := sb_clear11 st' hM
  have hstEq : (fun i : Fin (k + 11) => if i.val ≤ 10 then [] else st' i) =
      (fun i : Fin (k + 11) => if i.val ≤ 10 then [] else st i) := by
    funext i; by_cases h : i.val ≤ 10
    · simp [h]
    · simp [h, hpres i (by omega)]
  rw [hstEq] at hcl
  have hpow : pkt.length + 2 ≤ (pkt.length + 2) ^ (kt + 1) := by
    have h1 : 1 ≤ (pkt.length + 2) ^ kt := Nat.one_le_pow kt _ (by omega)
    rw [Nat.pow_succ]; exact le_trans (by rw [Nat.one_mul]) (Nat.mul_le_mul_right _ h1)
  have hbd : B + (22 * (pkt.length + B) + 22 + 1) ≤
      cleanSimConst p ct kt * (pkt.length + 2) ^ (kt + 1) := by
    have hP : 1 ≤ (pkt.length + 2) ^ (kt + 1) := by omega
    have h1 : 23 * B = (23 * A) * (pkt.length + 2) ^ (kt + 1) := by
      dsimp only [B]; rw [Nat.mul_assoc]
    have h2 : 22 * pkt.length + 23 ≤ 100 * (pkt.length + 2) ^ (kt + 1) := by omega
    have hC : cleanSimConst p ct kt * (pkt.length + 2) ^ (kt + 1) =
        (24 * A) * (pkt.length + 2) ^ (kt + 1) + 100 * (pkt.length + 2) ^ (kt + 1) := by
      dsimp only [cleanSimConst, A]; rw [Nat.add_mul]
    have h23_24 : (23 * A) * (pkt.length + 2) ^ (kt + 1) ≤ (24 * A) * (pkt.length + 2) ^ (kt + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  dsimp only [ans, fuel] at hsim ⊢
  by_cases hans : ((bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true) ^^ flip) = true
  · simp only [hans, ↓reduceIte] at hsim ⊢
    exact sb_weaken (sb_seq2_1 hsim (sb_seq1 hcl (sb_ret (1 : Fin 2) _))) hbd
  · simp only [hans] at hsim ⊢
    exact sb_weaken (sb_seq2_0 hsim (sb_seq1 hcl (sb_ret (0 : Fin 2) _))) hbd

/-! ### Lexicographic Comparison (`sbWordLexLt`) and Prefix Variable Count (`sbPrefixVarCount`) -/

/-- Destructive strict lexicographic comparator matching `KannanTheorem.wordLexLt`: exits `1` iff
`wordLexLt (st rA) (st rB) = true`, clearing `rA`, `rB`, and `rRes` to `[]`. -/
def sbWordLexLt (k : Nat) (rA rB rRes : Fin k) : StackBlock k 2 :=
  let body : StackBlock k 2 :=
    sbIfPop rA (sbRet 0)
      (sbIfPop rB (sbRet 0) (sbRet 1) (sbSeq1 (.push rRes true) (sbRet 0)))
      (sbIfPop rB (sbRet 0) (sbRet 0) (sbRet 1))
  sbSeq1 (.loop body)
    (sbSeq1 (sbClear k rA)
      (sbSeq1 (sbClear k rB) (sbIfPop rRes (sbRet 0) (sbRet 0) (sbRet 1))))

/-- Exact specification for `sbWordLexLt`: returns exit `1` iff `KannanTheorem.wordLexLt` holds,
clearing `(rA, rB, rRes)` in linear time. -/
theorem sb_wordLexLt {k : Nat} {rA rB rRes : Fin k}
    (hAB : rA ≠ rB) (hAR : rA ≠ rRes) (hBR : rB ≠ rRes)
    (st : SBState k) (hres : st rRes = []) :
    SB (sbWordLexLt k rA rB rRes) st (if KannanTheorem.wordLexLt (st rA) (st rB) then 1 else 0)
      (sbUpd (sbUpd (sbUpd st rA []) rB []) rRes [])
      (6 * ((st rA).length + (st rB).length) + 12) := by
  let body : StackBlock k 2 :=
    sbIfPop rA (sbRet 0)
      (sbIfPop rB (sbRet 0) (sbRet 1) (sbSeq1 (.push rRes true) (sbRet 0)))
      (sbIfPop rB (sbRet 0) (sbRet 0) (sbRet 1))
  have hloop : ∀ (u v : Word) (s : SBState k), s rA = u → s rB = v → s rRes = [] →
      ∃ u' v', u'.length ≤ u.length ∧ v'.length ≤ v.length ∧
        SB (.loop body) s 0
          (sbUpd (sbUpd (sbUpd s rA u') rB v') rRes (if KannanTheorem.wordLexLt u v then [true] else []))
          (4 * (u.length + v.length) + 4) := by
    intro u; induction u with
    | nil =>
        intro v s hu hv hr
        refine ⟨[], v, le_rfl, le_rfl, ?_⟩
        have heq : sbUpd (sbUpd (sbUpd s rA []) rB v) rRes [] = s := by
          funext r; dsimp only [sbUpd]
          by_cases h1 : r = rRes; · subst h1; simp [hr]
          by_cases h2 : r = rB; · subst h2; simp [h1, hv]
          by_cases h3 : r = rA; · subst h3; simp [h1, h2, hu]
          simp [h1, h2, h3]
        simp only [KannanTheorem.wordLexLt, Bool.false_eq_true, ↓reduceIte, heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hu (sb_ret 0 s))) (by omega)
    | cons a us ih =>
        intro v s hu hv hr
        cases v with
        | nil =>
            refine ⟨us, [], by simp, le_rfl, ?_⟩
            have heq : sbUpd (sbUpd (sbUpd s rA us) rB []) rRes [] = sbUpd s rA us := by
              funext r; dsimp only [sbUpd]
              by_cases h1 : r = rRes; · subst h1; simp [hAR.symm, hr]
              by_cases h2 : r = rB; · subst h2; simp [h1, hAB.symm, hv]
              by_cases h3 : r = rA; · subst h3; simp [h1, h2]
              simp [h1, h2, h3]
            simp only [KannanTheorem.wordLexLt, Bool.false_eq_true, ↓reduceIte, heq]
            cases a
            · exact sb_weaken (sb_loop_exit (sb_ifPop_false hu
                (sb_ifPop_empty (by rw [sbUpd_ne _ hAB.symm, hv]) (sb_ret 0 _)))) (by simp)
            · exact sb_weaken (sb_loop_exit (sb_ifPop_true hu
                (sb_ifPop_empty (by rw [sbUpd_ne _ hAB.symm, hv]) (sb_ret 0 _)))) (by simp)
        | cons b vs =>
            let s1 := sbUpd s rA us
            let s2 := sbUpd s1 rB vs
            have hs1B : s1 rB = b :: vs := by dsimp only [s1]; rw [sbUpd_ne _ hAB.symm, hv]
            cases a <;> cases b
            · obtain ⟨u', v', hu', hv', hrec⟩ := ih vs s2 (by dsimp only [s2, s1]; rw [sbUpd_ne _ hAB, sbUpd_self])
                (sbUpd_self _ _ _) (by dsimp only [s2, s1]; rw [sbUpd_ne _ hBR.symm, sbUpd_ne _ hAR.symm, hr])
              refine ⟨u', v', by simp; omega, by simp; omega, ?_⟩
              have heq : sbUpd (sbUpd (sbUpd s2 rA u') rB v') rRes
                    (if KannanTheorem.wordLexLt us vs then [true] else []) =
                  sbUpd (sbUpd (sbUpd s rA u') rB v') rRes
                    (if KannanTheorem.wordLexLt us vs then [true] else []) := by
                funext r; dsimp only [s2, s1, sbUpd]
                by_cases h1 : r = rRes; · subst h1; simp
                by_cases h2 : r = rB; · subst h2; simp [h1]
                by_cases h3 : r = rA; · subst h3; simp [h1, h2]
                simp [h1, h2, h3]
              rw [heq] at hrec
              exact sb_weaken (sb_loop_step
                (sb_ifPop_false hu (sb_ifPop_false hs1B (sb_ret (1 : Fin 2) s2))) hrec) (by simp; omega)
            · refine ⟨us, vs, by simp, by simp, ?_⟩
              simp only [KannanTheorem.wordLexLt, ↓reduceIte]
              have ep := sb_push rRes true s2
              rw [show s2 rRes = [] by dsimp only [s2, s1]; rw [sbUpd_ne _ hBR.symm, sbUpd_ne _ hAR.symm, hr]] at ep
              exact sb_weaken (sb_loop_exit (sb_ifPop_false hu (sb_ifPop_true hs1B
                (sb_seq1 ep (sb_ret 0 _))))) (by simp)
            · refine ⟨us, vs, by simp, by simp, ?_⟩
              simp only [KannanTheorem.wordLexLt, Bool.false_eq_true, ↓reduceIte]
              have heq : sbUpd (sbUpd (sbUpd s rA us) rB vs) rRes [] = s2 := by
                funext r; dsimp only [s2, s1, sbUpd]
                by_cases h1 : r = rRes; · subst h1; simp [hBR.symm, hAR.symm, hr]
                by_cases h2 : r = rB; · subst h2; simp [h1]
                by_cases h3 : r = rA; · subst h3; simp [h1, h2]
                simp [h1, h2, h3]
              rw [heq]
              exact sb_weaken (sb_loop_exit (sb_ifPop_true hu (sb_ifPop_false hs1B (sb_ret 0 s2))))
                (by simp)
            · obtain ⟨u', v', hu', hv', hrec⟩ := ih vs s2 (by dsimp only [s2, s1]; rw [sbUpd_ne _ hAB, sbUpd_self])
                (sbUpd_self _ _ _) (by dsimp only [s2, s1]; rw [sbUpd_ne _ hBR.symm, sbUpd_ne _ hAR.symm, hr])
              refine ⟨u', v', by simp; omega, by simp; omega, ?_⟩
              have heq : sbUpd (sbUpd (sbUpd s2 rA u') rB v') rRes
                    (if KannanTheorem.wordLexLt us vs then [true] else []) =
                  sbUpd (sbUpd (sbUpd s rA u') rB v') rRes
                    (if KannanTheorem.wordLexLt us vs then [true] else []) := by
                funext r; dsimp only [s2, s1, sbUpd]
                by_cases h1 : r = rRes; · subst h1; simp
                by_cases h2 : r = rB; · subst h2; simp [h1]
                by_cases h3 : r = rA; · subst h3; simp [h1, h2]
                simp [h1, h2, h3]
              rw [heq] at hrec
              exact sb_weaken (sb_loop_step
                (sb_ifPop_true hu (sb_ifPop_true hs1B (sb_ret (1 : Fin 2) s2))) hrec) (by simp; omega)
  obtain ⟨u', v', hu', hv', eL⟩ := hloop (st rA) (st rB) st rfl rfl hres
  let wRes := if KannanTheorem.wordLexLt (st rA) (st rB) then [true] else []
  let sMid := sbUpd (sbUpd (sbUpd st rA u') rB v') rRes wRes
  have eCA := sb_clear rA sMid
  rw [show sMid rA = u' by dsimp only [sMid]; rw [sbUpd_ne _ hAR, sbUpd_ne _ hAB, sbUpd_self]] at eCA
  have eCB := sb_clear rB (sbUpd sMid rA [])
  rw [show (sbUpd sMid rA []) rB = v' by
    dsimp only [sMid]; rw [sbUpd_ne _ hAB.symm, sbUpd_ne _ hBR, sbUpd_self]] at eCB
  have hPreEq : sbUpd (sbUpd sMid rA []) rB [] = sbUpd (sbUpd (sbUpd st rA []) rB []) rRes wRes := by
    funext r; dsimp only [sMid, sbUpd]
    by_cases h1 : r = rB; · subst h1; simp [hBR]
    by_cases h2 : r = rA; · subst h2; simp [h1, hAR]
    by_cases h3 : r = rRes; · subst h3; simp [h1, h2]
    simp [h1, h2, h3]
  rw [hPreEq] at eCB
  dsimp only [sMid, wRes] at eCA eCB eL
  cases hlt : KannanTheorem.wordLexLt (st rA) (st rB)
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at eCA eCB eL ⊢
    have hpop : (sbUpd (sbUpd (sbUpd st rA []) rB []) rRes []) rRes = [] := sbUpd_self _ _ _
    exact sb_weaken (sb_seq1 eL (sb_seq1 eCA (sb_seq1 eCB
      (sb_ifPop_empty hpop (sb_ret (0 : Fin 2) _))))) (by omega)
  · simp only [hlt, ↓reduceIte] at eCA eCB eL ⊢
    have hpop : (sbUpd (sbUpd (sbUpd st rA []) rB []) rRes [true]) rRes = true :: [] := sbUpd_self _ _ _
    exact sb_weaken (sb_seq1 eL (sb_seq1 eCA (sb_seq1 eCB
      (by
        have h1 : SB (sbIfPop rRes (sbRet 0) (sbRet 0) (sbRet 1))
            (sbUpd (sbUpd (sbUpd st rA []) rB []) rRes [true]) 1
            (sbUpd (sbUpd (sbUpd (sbUpd st rA []) rB []) rRes [true]) rRes []) 2 :=
          sb_ifPop_true hpop (sb_ret (1 : Fin 2) _)
        rw [sbUpd_override] at h1
        exact h1)))) (by omega)

/-- Computes unary `m = KannanTheorem.prefixVarCount S` in `rM` and unary `2 ^ m` in `rPow2`
from unary `S` in `rS`, preserving `rS` and restoring all scratch registers to `[]`. -/
def sbPrefixVarCount (k : Nat) (rS rM rPow2 rA rB rScr rErr : Fin k) : StackBlock k 1 :=
  let body : StackBlock k 2 :=
    sbSeq1 (sbCopyWord k rPow2 rA rScr)
      (sbSeq1 (sbCopyWord k rS rB rScr)
        (sbSeq2 (sbLtLen k rA rB rErr)
          (sbSeq1 (.push rM true) (sbSeq1 (sbDoubleUnary k rPow2 rScr) (sbRet 1)))
          (sbRet 0)))
  sbSeq1 (.push rS true)
    (sbSeq1 (.push rPow2 true)
      (sbSeq1 (.loop body) (sbIfPop rS .nop .nop .nop)))

/-- Exact specification and quadratic step bound for `sbPrefixVarCount`. -/
theorem sb_prefixVarCount {k : Nat} {rS rM rPow2 rA rB rScr rErr : Fin k}
    (h12 : rS ≠ rM) (h13 : rS ≠ rPow2) (h14 : rS ≠ rA) (h15 : rS ≠ rB)
    (h16 : rS ≠ rScr) (h17 : rS ≠ rErr)
    (h23 : rM ≠ rPow2) (h24 : rM ≠ rA) (h25 : rM ≠ rB) (h26 : rM ≠ rScr) (h27 : rM ≠ rErr)
    (h34 : rPow2 ≠ rA) (h35 : rPow2 ≠ rB) (h36 : rPow2 ≠ rScr) (h37 : rPow2 ≠ rErr)
    (h45 : rA ≠ rB) (h46 : rA ≠ rScr) (h47 : rA ≠ rErr)
    (h56 : rB ≠ rScr) (h57 : rB ≠ rErr) (h67 : rScr ≠ rErr)
    (S : Nat) (st : SBState k)
    (hS : st rS = List.replicate S true) (hM : st rM = []) (hP : st rPow2 = [])
    (hA : st rA = []) (hB : st rB = []) (hSc : st rScr = []) (hEr : st rErr = []) :
    let m := KannanTheorem.prefixVarCount S
    SB (sbPrefixVarCount k rS rM rPow2 rA rB rScr rErr) st 0
      (sbUpd (sbUpd st rM (List.replicate m true)) rPow2 (List.replicate (2 ^ m) true))
      ((S + 2) * (60 * S + 80) + 10) := by
  intro m
  have hm_spec := KannanTheorem.prefixVarCount_spec S
  have hm_ge : S + 1 ≤ 2 ^ m := hm_spec.1
  have hm_le : 2 ^ m ≤ 2 * S + 1 := hm_spec.2.1
  have hm_min : ∀ r < m, 2 ^ r < S + 1 := fun r hr => by
    by_contra hge; exact absurd (hm_spec.2.2 r (by omega)) (by omega)
  have hm_le_S : m ≤ S + 1 := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    by_cases h0 : m = 0; · omega
    have hlt := hm_min (m - 1) (by omega)
    have h2 : m - 1 < 2 ^ (m - 1) := Nat.lt_two_pow_self
    omega
  let body : StackBlock k 2 :=
    sbSeq1 (sbCopyWord k rPow2 rA rScr)
      (sbSeq1 (sbCopyWord k rS rB rScr)
        (sbSeq2 (sbLtLen k rA rB rErr)
          (sbSeq1 (.push rM true) (sbSeq1 (sbDoubleUnary k rPow2 rScr) (sbRet 1)))
          (sbRet 0)))
  have hloop : ∀ (rem acc : Nat) (s : SBState k), acc + rem = m →
      s rS = List.replicate (S + 1) true →
      s rM = List.replicate acc true → s rPow2 = List.replicate (2 ^ acc) true →
      s rA = [] → s rB = [] → s rScr = [] → s rErr = [] →
      SB (.loop body) s 0
        (sbUpd (sbUpd s rM (List.replicate m true)) rPow2 (List.replicate (2 ^ m) true))
        ((rem + 1) * (60 * S + 80)) := by
    intro rem; induction rem with
    | zero =>
        intro acc s hacc hs hm hp ha hb hsc her
        have hacc_eq : acc = m := by omega
        subst hacc_eq
        have e1 := sb_copyWord h34 h36 h46 s hsc
        rw [hp, ha, List.length_replicate, List.append_nil] at e1
        let s1 := sbUpd s rA (List.replicate (2 ^ m) true)
        have e2 := sb_copyWord h15 h16 h56 s1 (by dsimp only [s1]; rw [sbUpd_ne _ h46.symm, hsc])
        rw [show s1 rS = List.replicate (S + 1) true by dsimp only [s1]; rw [sbUpd_ne _ h14, hs],
          show s1 rB = [] by dsimp only [s1]; rw [sbUpd_ne _ h45.symm, hb],
          List.length_replicate, List.append_nil] at e2
        let s2 := sbUpd s1 rB (List.replicate (S + 1) true)
        have e3 := sb_ltLen h45 h47 h57 s2
          (by dsimp only [s2, s1]; rw [sbUpd_ne _ h57.symm, sbUpd_ne _ h47.symm, her])
        rw [show s2 rA = List.replicate (2 ^ m) true by dsimp only [s2, s1]; rw [sbUpd_ne _ h45, sbUpd_self],
          show s2 rB = List.replicate (S + 1) true from sbUpd_self _ _ _,
          List.length_replicate, List.length_replicate] at e3
        simp only [show ¬(2 ^ m < S + 1) by omega, ↓reduceIte] at e3
        have hs2_eq : sbUpd (sbUpd (sbUpd s2 rA []) rB []) rErr [] = s := by
          funext r; dsimp only [s2, s1, sbUpd]
          by_cases h1 : r = rErr; · subst h1; simp [her]
          by_cases h2 : r = rB; · subst h2; simp [h1, hb]
          by_cases h3 : r = rA; · subst h3; simp [h1, h2, ha]
          simp [h1, h2, h3]
        rw [hs2_eq] at e3
        have hfin : sbUpd (sbUpd s rM (List.replicate m true)) rPow2 (List.replicate (2 ^ m) true) = s := by
          funext r; dsimp only [sbUpd]
          by_cases h1 : r = rPow2; · subst h1; simp [hp]
          by_cases h2 : r = rM; · subst h2; simp [h1, hm]
          simp [h1, h2]
        rw [hfin]
        exact sb_weaken (sb_loop_exit (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 e3 (sb_ret (0 : Fin 2) s)))))
          (by omega)
    | succ rem ih =>
        intro acc s hacc hs hm hp ha hb hsc her
        have hlt : 2 ^ acc < S + 1 := hm_min acc (by omega)
        have e1 := sb_copyWord h34 h36 h46 s hsc
        rw [hp, ha, List.length_replicate, List.append_nil] at e1
        let s1 := sbUpd s rA (List.replicate (2 ^ acc) true)
        have e2 := sb_copyWord h15 h16 h56 s1 (by dsimp only [s1]; rw [sbUpd_ne _ h46.symm, hsc])
        rw [show s1 rS = List.replicate (S + 1) true by dsimp only [s1]; rw [sbUpd_ne _ h14, hs],
          show s1 rB = [] by dsimp only [s1]; rw [sbUpd_ne _ h45.symm, hb],
          List.length_replicate, List.append_nil] at e2
        let s2 := sbUpd s1 rB (List.replicate (S + 1) true)
        have e3 := sb_ltLen h45 h47 h57 s2
          (by dsimp only [s2, s1]; rw [sbUpd_ne _ h57.symm, sbUpd_ne _ h47.symm, her])
        rw [show s2 rA = List.replicate (2 ^ acc) true by dsimp only [s2, s1]; rw [sbUpd_ne _ h45, sbUpd_self],
          show s2 rB = List.replicate (S + 1) true from sbUpd_self _ _ _,
          List.length_replicate, List.length_replicate] at e3
        simp only [hlt, ↓reduceIte] at e3
        have hs2_eq : sbUpd (sbUpd (sbUpd s2 rA []) rB []) rErr [] = s := by
          funext r; dsimp only [s2, s1, sbUpd]
          by_cases h1 : r = rErr; · subst h1; simp [her]
          by_cases h2 : r = rB; · subst h2; simp [h1, hb]
          by_cases h3 : r = rA; · subst h3; simp [h1, h2, ha]
          simp [h1, h2, h3]
        rw [hs2_eq] at e3
        have e4 := sb_push rM true s
        rw [hm, ← List.replicate_succ] at e4
        let s4 := sbUpd s rM (List.replicate (acc + 1) true)
        have e5 := sb_doubleUnary h36 s4 (by dsimp only [s4]; rw [sbUpd_ne _ h26.symm, hsc])
        rw [show s4 rPow2 = List.replicate (2 ^ acc) true by dsimp only [s4]; rw [sbUpd_ne _ h23.symm, hp],
          List.length_replicate, show 2 * 2 ^ acc = 2 ^ (acc + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at e5
        let s5 := sbUpd s4 rPow2 (List.replicate (2 ^ (acc + 1)) true)
        have hrec := ih (acc + 1) s5 (by omega)
          (by dsimp only [s5, s4]; rw [sbUpd_ne _ h13, sbUpd_ne _ h12, hs])
          (by dsimp only [s5, s4]; rw [sbUpd_ne _ h23, sbUpd_self]) (sbUpd_self _ _ _)
          (by dsimp only [s5, s4]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h24.symm, ha])
          (by dsimp only [s5, s4]; rw [sbUpd_ne _ h35.symm, sbUpd_ne _ h25.symm, hb])
          (by dsimp only [s5, s4]; rw [sbUpd_ne _ h36.symm, sbUpd_ne _ h26.symm, hsc])
          (by dsimp only [s5, s4]; rw [sbUpd_ne _ h37.symm, sbUpd_ne _ h27.symm, her])
        have hfin : sbUpd (sbUpd s5 rM (List.replicate m true)) rPow2 (List.replicate (2 ^ m) true) =
            sbUpd (sbUpd s rM (List.replicate m true)) rPow2 (List.replicate (2 ^ m) true) := by
          funext r; dsimp only [s5, s4, sbUpd]
          by_cases h1 : r = rPow2; · subst h1; simp
          by_cases h2 : r = rM; · subst h2; simp [h1]
          simp [h1, h2]
        rw [hfin] at hrec
        have hmul : (rem + 1 + 1) * (60 * S + 80) = (rem + 1) * (60 * S + 80) + (60 * S + 80) := by
          rw [Nat.add_mul, Nat.one_mul]
        exact sb_weaken (sb_loop_step
          (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 e3 (sb_seq1 e4 (sb_seq1 e5 (sb_ret (1 : Fin 2) s5)))))) hrec)
          (by omega)
  have eP1 := sb_push rS true st
  rw [hS, ← List.replicate_succ] at eP1
  let s1 := sbUpd st rS (List.replicate (S + 1) true)
  have eP2 := sb_push rPow2 true s1
  rw [show s1 rPow2 = [] by dsimp only [s1]; rw [sbUpd_ne _ h13.symm, hP]] at eP2
  let s2 := sbUpd s1 rPow2 [true]
  have eLp := hloop m 0 s2 (Nat.zero_add m)
    (by dsimp only [s2, s1]; rw [sbUpd_ne _ h13, sbUpd_self])
    (by dsimp only [s2, s1]; rw [sbUpd_ne _ h23, sbUpd_ne _ h12.symm, hM]; rfl)
    (sbUpd_self _ _ _)
    (by dsimp only [s2, s1]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h14.symm, hA])
    (by dsimp only [s2, s1]; rw [sbUpd_ne _ h35.symm, sbUpd_ne _ h15.symm, hB])
    (by dsimp only [s2, s1]; rw [sbUpd_ne _ h36.symm, sbUpd_ne _ h16.symm, hSc])
    (by dsimp only [s2, s1]; rw [sbUpd_ne _ h37.symm, sbUpd_ne _ h17.symm, hEr])
  let s3 := sbUpd (sbUpd s2 rM (List.replicate m true)) rPow2 (List.replicate (2 ^ m) true)
  have hpopS : s3 rS = true :: List.replicate S true := by
    dsimp only [s3, s2, s1]; rw [sbUpd_ne _ h13, sbUpd_ne _ h12, sbUpd_ne _ h13, sbUpd_self, List.replicate_succ]
  have hfin : sbUpd s3 rS (List.replicate S true) =
      sbUpd (sbUpd st rM (List.replicate m true)) rPow2 (List.replicate (2 ^ m) true) := by
    funext r; dsimp only [s3, s2, s1, sbUpd]
    by_cases h1 : r = rS; · subst h1; simp [h13, h12, hS]
    by_cases h2 : r = rPow2; · subst h2; simp [h1]
    by_cases h3 : r = rM; · subst h3; simp [h1, h2]
    simp [h1, h2, h3]
  have hm1 : (m + 1) * (60 * S + 80) ≤ (S + 2) * (60 * S + 80) := Nat.mul_le_mul_right _ (by omega)
  exact sb_weaken (sb_seq1 eP1 (sb_seq1 eP2 (sb_seq1 eLp
    (by rw [← hfin]; exact sb_ifPop_true hpopS (sb_nop _))))) (by omega)

/-! ### Word-Level Formula Restriction (`wordRestrictBody`, `sbWordRestrictBody`) -/

/-- Helper: `SATCertificate.parseUnary w = some (j, tail)` implies `w = unary j ++ tail`. -/
private theorem parseUnary_eq_append {w : Word} {j : Nat} {tail : Word}
    (h : SATCertificate.parseUnary w = some (j, tail)) :
    w = SATCertificate.unary j ++ tail := by
  induction w generalizing j with
  | nil => simp [SATCertificate.parseUnary] at h
  | cons b tl ih =>
      cases b
      · simp [SATCertificate.parseUnary] at h; rcases h with ⟨rfl, rfl⟩; rfl
      · simp only [SATCertificate.parseUnary, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨j', t'⟩, htl, hpair⟩
        cases hpair
        have := ih htl
        simp [SATCertificate.unary, List.replicate_succ, this]

/-- Linear streaming restriction of a `SATCertificate.encodeBody` bitstring: substitutes `b` for
variable `0` (`1110 ↦ 0100` if `b` else `00`) and decrements every higher variable index by `1`
(`1111 ++ unary j ↦ 111 ++ unary j`). Returns `none` on malformed token streams. -/
def wordRestrictBody (b : Bool) : Word → Option Word
  | [] => some []
  | false :: false :: rest => (wordRestrictBody b rest).map (false :: false :: ·)
  | false :: true :: rest => (wordRestrictBody b rest).map (false :: true :: ·)
  | true :: false :: rest => (wordRestrictBody b rest).map (true :: false :: ·)
  | true :: true :: true :: false :: rest =>
      (wordRestrictBody b rest).map ((if b then [false, true, false, false] else [false, false]) ++ ·)
  | true :: true :: true :: true :: rest =>
      match hp : SATCertificate.parseUnary rest with
      | none => none
      | some (j, tail) =>
          have : tail.length ≤ rest.length + 1 + 1 + 1 := by
            have h := congrArg List.length (parseUnary_eq_append hp)
            simp only [SATCertificate.unary, List.length_append, List.length_replicate,
              List.length_cons, List.length_nil] at h
            omega
          (wordRestrictBody b tail).map ([true, true, true] ++ SATCertificate.unary j ++ ·)
  | _ => none
termination_by w => w.length

/-- `wordRestrictBody b` preserves exact formula encoding on `f.restrict b`. -/
theorem wordRestrictBody_encodeBody {n : Nat} (f : FiniteSearch.Formula (n + 1))
    (b : Bool) (rest : Word) :
    wordRestrictBody b (SATCertificate.encodeBody f ++ rest) =
      (wordRestrictBody b rest).map (SATCertificate.encodeBody (f.restrict b) ++ ·) := by
  induction f generalizing rest with
  | falsum =>
      simp [SATCertificate.encodeBody, FiniteSearch.Formula.restrict, wordRestrictBody]
  | neg g ih =>
      simp only [SATCertificate.encodeBody, FiniteSearch.Formula.restrict,
        List.cons_append, List.nil_append, wordRestrictBody, ih]
      cases wordRestrictBody b rest <;> rfl
  | conj g₁ g₂ ih₁ ih₂ =>
      simp only [SATCertificate.encodeBody, FiniteSearch.Formula.restrict, List.append_assoc,
        List.cons_append, List.nil_append, wordRestrictBody, ih₁, ih₂]
      cases wordRestrictBody b rest <;> simp
  | var i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [SATCertificate.encodeBody, FiniteSearch.Formula.restrict, Fin.cases_zero,
          Fin.val_zero, SATCertificate.unary, List.replicate_zero, List.nil_append,
          List.cons_append, wordRestrictBody]
        cases b <;> cases wordRestrictBody _ rest <;> rfl
      · simp only [SATCertificate.encodeBody, FiniteSearch.Formula.restrict, Fin.cases_succ,
          Fin.val_succ, SATCertificate.unary, List.replicate_succ, List.cons_append,
          List.nil_append, List.append_assoc, wordRestrictBody]
        have hp := SATCertificate.parseUnary_append j.val rest
        simp only [SATCertificate.unary, List.append_assoc, List.singleton_append] at hp
        rw [hp]

/-- `wordRestrictBody b` never increases word length. -/
theorem wordRestrictBody_length_le (b : Bool) :
    ∀ (w w' : Word), wordRestrictBody b w = some w' → w'.length ≤ w.length := by
  intro w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ L ih =>
      intro w' h
      match w with
      | [] => simp [wordRestrictBody] at h; subst h; simp
      | [false] | [true] | [true, true] | [true, true, false] | [true, true, true] =>
          simp [wordRestrictBody] at h
      | false :: false :: rest =>
          simp only [wordRestrictBody, Option.map_eq_some_iff] at h
          rcases h with ⟨r', hr', rfl⟩
          have hrec := ih rest.length (by simp at hlen; omega) rest rfl r' hr'
          simp only [List.length_cons] at hlen ⊢; omega
      | false :: true :: rest =>
          simp only [wordRestrictBody, Option.map_eq_some_iff] at h
          rcases h with ⟨r', hr', rfl⟩
          have hrec := ih rest.length (by simp at hlen; omega) rest rfl r' hr'
          simp only [List.length_cons] at hlen ⊢; omega
      | true :: false :: rest =>
          simp only [wordRestrictBody, Option.map_eq_some_iff] at h
          rcases h with ⟨r', hr', rfl⟩
          have hrec := ih rest.length (by simp at hlen; omega) rest rfl r' hr'
          simp only [List.length_cons] at hlen ⊢; omega
      | true :: true :: false :: _ =>
          simp [wordRestrictBody] at h
      | true :: true :: true :: false :: rest =>
          simp only [wordRestrictBody, Option.map_eq_some_iff] at h
          rcases h with ⟨r', hr', rfl⟩
          have hrec := ih rest.length (by simp at hlen; omega) rest rfl r' hr'
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_append, List.length_cons,
            List.length_nil] at hlen ⊢ <;> omega
      | true :: true :: true :: true :: rest =>
          simp only [wordRestrictBody] at h
          split at h
          · cases h
          · rename_i j tail hp
            simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨r', hr', rfl⟩
            have happ := parseUnary_eq_append hp
            have hlt : tail.length < L := by
              have := congrArg List.length happ
              simp [SATCertificate.unary] at this hlen; omega
            have hrec := ih tail.length hlt tail rfl r' hr'
            have hlen_r := congrArg List.length happ
            simp only [SATCertificate.unary, List.length_append, List.length_replicate,
              List.length_cons, List.length_nil] at hlen hlen_r ⊢; omega

/-- Linear-time `StackBlock` streaming transducer computing `wordRestrictBody b`:
exits `1` with `rOut = w'` when `wordRestrictBody b (st rIn) = some w'`, or exits `0` with
`rOut = []` on malformed input; always clears `rIn`, `rScr`, and `rFlag` to `[]`. -/
def sbWordRestrictBody (k : Nat) (b : Bool) (rIn rOut rScr rFlag : Fin k) : StackBlock k 2 :=
  let pushVar0 := sbPushWord k rScr (if b then [false, false, true, false] else [false, false])
  let scanVar :=
    sbSeq1 (sbPushWord k rScr [true, true, true])
      (sbSeq1 (.loop (sbIfPop rIn (sbRet 0) (sbSeq1 (.push rScr false) (sbRet 0))
          (sbSeq1 (.push rScr true) (sbRet 1))))
        (sbIfPop rScr (sbRet 0) (sbSeq1 (.push rScr false) (sbRet 1)) (sbRet 0)))
  let body : StackBlock k 2 :=
    sbIfPop rIn (sbSeq1 (.push rFlag true) (sbRet 0))
      (sbIfPop rIn (sbRet 0)
        (sbSeq1 (sbPushWord k rScr [false, false]) (sbRet 1))
        (sbSeq1 (sbPushWord k rScr [true, false]) (sbRet 1)))
      (sbIfPop rIn (sbRet 0)
        (sbSeq1 (sbPushWord k rScr [false, true]) (sbRet 1))
        (sbIfPop rIn (sbRet 0) (sbRet 0)
          (sbIfPop rIn (sbRet 0) (sbSeq1 pushVar0 (sbRet 1)) scanVar)))
  sbSeq1 (.loop body)
    (sbIfPop rFlag
      (sbSeq1 (sbClear k rIn) (sbSeq1 (sbClear k rScr) (sbRet 0)))
      (sbSeq1 (sbClear k rIn) (sbSeq1 (sbClear k rScr) (sbRet 0)))
      (sbSeq1 (sbRevInto k rScr rOut) (sbRet 1)))

/-- Exact linear-time specification for `sbWordRestrictBody`. -/
theorem sb_wordRestrictBody {k : Nat} (b : Bool) {rIn rOut rScr rFlag : Fin k}
    (h12 : rIn ≠ rOut) (h13 : rIn ≠ rScr) (h14 : rIn ≠ rFlag)
    (h23 : rOut ≠ rScr) (h24 : rOut ≠ rFlag) (h34 : rScr ≠ rFlag)
    (st : SBState k) (hout : st rOut = []) (hscr : st rScr = []) (hflg : st rFlag = []) :
    match wordRestrictBody b (st rIn) with
    | some w' =>
        SB (sbWordRestrictBody k b rIn rOut rScr rFlag) st 1
          (sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rOut w') rScr []) rFlag [])
          (14 * (st rIn).length + 20)
    | none =>
        SB (sbWordRestrictBody k b rIn rOut rScr rFlag) st 0
          (sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rOut []) rScr []) rFlag [])
          (14 * (st rIn).length + 20) := by
  let pushVar0 := sbPushWord k rScr (if b then [false, false, true, false] else [false, false])
  let scanLoop := (sbIfPop rIn (sbRet 0) (sbSeq1 (.push rScr false) (sbRet 0))
    (sbSeq1 (.push rScr true) (sbRet 1))).loop
  let scanVar : StackBlock k 2 := sbSeq1 (sbPushWord k rScr [true, true, true])
    (sbSeq1 scanLoop (sbIfPop rScr (sbRet 0) (sbSeq1 (.push rScr false) (sbRet 1)) (sbRet 0)))
  let body : StackBlock k 2 :=
    sbIfPop rIn (sbSeq1 (.push rFlag true) (sbRet 0))
      (sbIfPop rIn (sbRet 0)
        (sbSeq1 (sbPushWord k rScr [false, false]) (sbRet 1))
        (sbSeq1 (sbPushWord k rScr [true, false]) (sbRet 1)))
      (sbIfPop rIn (sbRet 0)
        (sbSeq1 (sbPushWord k rScr [false, true]) (sbRet 1))
        (sbIfPop rIn (sbRet 0) (sbRet 0)
          (sbIfPop rIn (sbRet 0) (sbSeq1 pushVar0 (sbRet 1)) scanVar)))
  -- Inner loop helper for scanning a unary index in rIn onto rScr.
  have hScan : ∀ (w acc : Word) (s : SBState k), s rIn = w → s rScr = acc →
      match SATCertificate.parseUnary w with
      | some (j, tail) =>
          SB scanLoop s 0
            (sbUpd (sbUpd s rIn tail) rScr (false :: List.replicate j true ++ acc))
            (3 * (j + 1) + 2)
      | none =>
          SB scanLoop s 0 (sbUpd (sbUpd s rIn []) rScr (List.replicate w.length true ++ acc))
            (3 * w.length + 2) := by
    intro w; induction w with
    | nil =>
        intro acc s hi hs
        simp only [SATCertificate.parseUnary, List.length_nil, List.replicate_zero, List.nil_append]
        have heq : sbUpd (sbUpd s rIn []) rScr acc = s := by
          funext r; dsimp only [sbUpd]; by_cases h1 : r = rScr; · subst h1; simp [hs]
          by_cases h2 : r = rIn; · subst h2; simp [h1, hi]
          simp [h1, h2]
        rw [heq]; exact sb_weaken (sb_loop_exit (sb_ifPop_empty hi (sb_ret 0 s))) (by omega)
    | cons c tl ih =>
        intro acc s hi hs
        cases c
        · simp only [SATCertificate.parseUnary, List.replicate_zero]
          let s1 := sbUpd s rIn tl
          have ep := sb_push rScr false s1
          rw [show s1 rScr = acc by dsimp only [s1]; rw [sbUpd_ne _ h13.symm, hs]] at ep
          exact sb_weaken (sb_loop_exit (sb_ifPop_false hi (sb_seq1 ep (sb_ret 0 _)))) (by omega)
        · let s1 := sbUpd s rIn tl
          have ep := sb_push rScr true s1
          rw [show s1 rScr = acc by dsimp only [s1]; rw [sbUpd_ne _ h13.symm, hs]] at ep
          let s2 := sbUpd s1 rScr (true :: acc)
          have hrec := ih (true :: acc) s2 (by dsimp only [s2, s1]; rw [sbUpd_ne _ h13, sbUpd_self])
            (sbUpd_self _ _ _)
          cases hp : SATCertificate.parseUnary tl with
          | none =>
              simp only [SATCertificate.parseUnary, hp, Option.map_none] at hrec ⊢
              have heq : sbUpd (sbUpd s2 rIn []) rScr (List.replicate tl.length true ++ true :: acc) =
                  sbUpd (sbUpd s rIn []) rScr (List.replicate (tl.length + 1) true ++ acc) := by
                funext r; dsimp only [s2, s1, sbUpd]
                by_cases h1 : r = rScr
                · subst h1
                  simp only [ite_true]
                  rw [show List.replicate tl.length true ++ true :: acc =
                      (List.replicate tl.length true ++ [true]) ++ acc by simp [List.append_assoc],
                    ← List.replicate_succ']
                by_cases h2 : r = rIn; · subst h2; simp [h1]
                simp [h1, h2]
              rw [heq] at hrec
              exact sb_weaken (sb_loop_step (sb_ifPop_true hi (sb_seq1 ep (sb_ret (1 : Fin 2) s2))) hrec)
                (by simp; omega)
          | some jt =>
              rcases jt with ⟨j, tail⟩
              simp only [SATCertificate.parseUnary, hp, Option.map_some] at hrec ⊢
              have heq : sbUpd (sbUpd s2 rIn tail) rScr (false :: List.replicate j true ++ true :: acc) =
                  sbUpd (sbUpd s rIn tail) rScr (false :: List.replicate (j + 1) true ++ acc) := by
                funext r; dsimp only [s2, s1, sbUpd]
                by_cases h1 : r = rScr
                · subst h1
                  simp only [ite_true]
                  rw [show false :: List.replicate j true ++ true :: acc =
                      false :: ((List.replicate j true ++ [true]) ++ acc) by simp [List.append_assoc],
                    ← List.replicate_succ', List.cons_append]
                by_cases h2 : r = rIn; · subst h2; simp [h1]
                simp [h1, h2]
              rw [heq] at hrec
              exact sb_weaken (sb_loop_step (sb_ifPop_true hi (sb_seq1 ep (sb_ret (1 : Fin 2) s2))) hrec)
                (by omega)
  -- Outer loop helper by strong induction on |w|.
  have hLoop : ∀ (L : Nat) (w acc : Word) (s : SBState k), w.length = L →
      s rIn = w → s rScr = acc → s rFlag = [] →
      match wordRestrictBody b w with
      | some w' =>
          SB (.loop body) s 0 (sbUpd (sbUpd (sbUpd s rIn []) rScr (w'.reverse ++ acc)) rFlag [true])
            (9 * w.length + 4)
      | none =>
          ∃ u' a', u'.length ≤ w.length ∧ a'.length ≤ w.length + acc.length ∧
            SB (.loop body) s 0 (sbUpd (sbUpd s rIn u') rScr a') (9 * w.length + 4) := by
    intro L; induction L using Nat.strong_induction_on with
    | _ L ih =>
        intro w acc s hL hi hs hf
        have hstep_tok : ∀ (c1 c2 : Bool) (rest : Word) (tok : Word),
            w = c1 :: c2 :: rest → tok.length = 2 →
            (∀ s1 : SBState k, s1 = sbUpd (sbUpd s rIn rest) rScr (tok.reverse ++ acc) →
              SB body s 1 s1 6) →
            wordRestrictBody b w = (wordRestrictBody b rest).map (tok ++ ·) →
            match wordRestrictBody b w with
            | some w' =>
                SB (.loop body) s 0 (sbUpd (sbUpd (sbUpd s rIn []) rScr (w'.reverse ++ acc)) rFlag [true])
                  (9 * w.length + 4)
            | none =>
                ∃ u' a', u'.length ≤ w.length ∧ a'.length ≤ w.length + acc.length ∧
                  SB (.loop body) s 0 (sbUpd (sbUpd s rIn u') rScr a') (9 * w.length + 4) := by
          intro c1 c2 rest tok hw htok hb1 hwr
          let s1 := sbUpd (sbUpd s rIn rest) rScr (tok.reverse ++ acc)
          have hrec := ih rest.length (by rw [hw] at hL; simp at hL; omega) rest (tok.reverse ++ acc) s1
            rfl (by dsimp only [s1]; rw [sbUpd_ne _ h13, sbUpd_self]) (sbUpd_self _ _ _)
            (by dsimp only [s1]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h14.symm, hf])
          rw [hwr]
          cases hrest : wordRestrictBody b rest with
          | none =>
              simp only [hrest, Option.map_none] at hrec ⊢
              obtain ⟨u', a', hu', ha', eR⟩ := hrec
              refine ⟨u', a', by rw [hw]; simp; omega, by rw [hw]; simp [htok] at ha' ⊢; omega, ?_⟩
              have heq : sbUpd (sbUpd s1 rIn u') rScr a' = sbUpd (sbUpd s rIn u') rScr a' := by
                funext r; dsimp only [s1, sbUpd]; by_cases h1 : r = rScr; · subst h1; simp
                by_cases h2 : r = rIn; · subst h2; simp [h1]
                simp [h1, h2]
              rw [heq] at eR
              exact sb_weaken (sb_loop_step (hb1 s1 rfl) eR) (by rw [hw]; simp; omega)
          | some r' =>
              simp only [hrest, Option.map_some] at hrec ⊢
              have heq : sbUpd (sbUpd (sbUpd s1 rIn []) rScr (r'.reverse ++ (tok.reverse ++ acc))) rFlag [true] =
                  sbUpd (sbUpd (sbUpd s rIn []) rScr ((tok ++ r').reverse ++ acc)) rFlag [true] := by
                funext r; dsimp only [s1, sbUpd]
                by_cases h1 : r = rFlag; · subst h1; simp
                by_cases h2 : r = rScr; · subst h2; simp [h1, List.reverse_append, List.append_assoc]
                by_cases h3 : r = rIn; · subst h3; simp [h1, h2]
                simp [h1, h2, h3]
              rw [heq] at hrec
              exact sb_weaken (sb_loop_step (hb1 s1 rfl) hrec) (by rw [hw]; simp; omega)
        match w with
        | [] =>
            simp only [wordRestrictBody, List.reverse_nil, List.nil_append, List.length_nil]
            have ep := sb_push rFlag true s; rw [hf] at ep
            have heq : sbUpd (sbUpd (sbUpd s rIn []) rScr acc) rFlag [true] = sbUpd s rFlag [true] := by
              funext r; dsimp only [sbUpd]
              by_cases h1 : r = rFlag; · subst h1; simp
              by_cases h2 : r = rScr; · subst h2; simp [h1, hs]
              by_cases h3 : r = rIn; · subst h3; simp [h1, h2, hi]
              simp [h1, h2, h3]
            rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_empty hi (sb_seq1 ep (sb_ret 0 _)))) (by omega)
        | [false] =>
            simp only [wordRestrictBody]
            refine ⟨[], acc, by simp, by simp, ?_⟩
            have heq : sbUpd (sbUpd s rIn []) rScr acc = sbUpd s rIn [] := by
              funext r; dsimp only [sbUpd]; by_cases h1 : r = rScr; · subst h1; simp [h13.symm, hs]
              by_cases h2 : r = rIn; · subst h2; simp [h1]
              simp [h1, h2]
            rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_false hi (sb_ifPop_empty (sbUpd_self _ _ _) (sb_ret 0 _))))
              (by simp)
        | [true] =>
            simp only [wordRestrictBody]
            refine ⟨[], acc, by simp, by simp, ?_⟩
            have heq : sbUpd (sbUpd s rIn []) rScr acc = sbUpd s rIn [] := by
              funext r; dsimp only [sbUpd]; by_cases h1 : r = rScr; · subst h1; simp [h13.symm, hs]
              by_cases h2 : r = rIn; · subst h2; simp [h1]
              simp [h1, h2]
            rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_true hi (sb_ifPop_empty (sbUpd_self _ _ _) (sb_ret 0 _))))
              (by simp)
        | false :: false :: rest =>
            exact hstep_tok false false rest [false, false] rfl rfl (fun s1 hs1 => by
              subst hs1
              have ep := sb_pushWord rScr [false, false] (sbUpd s rIn rest)
              rw [sbUpd_ne _ h13.symm, hs] at ep
              exact sb_weaken (sb_ifPop_false hi (sb_ifPop_false (sbUpd_self _ _ _)
                (by rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) _)))) (by simp))
              (by simp [wordRestrictBody])
        | false :: true :: rest =>
            exact hstep_tok false true rest [false, true] rfl rfl (fun s1 hs1 => by
              subst hs1
              have ep := sb_pushWord rScr [true, false] (sbUpd s rIn rest)
              rw [sbUpd_ne _ h13.symm, hs] at ep
              exact sb_weaken (sb_ifPop_false hi (sb_ifPop_true (sbUpd_self _ _ _)
                (by rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) _)))) (by simp))
              (by simp [wordRestrictBody])
        | true :: false :: rest =>
            exact hstep_tok true false rest [true, false] rfl rfl (fun s1 hs1 => by
              subst hs1
              have ep := sb_pushWord rScr [false, true] (sbUpd s rIn rest)
              rw [sbUpd_ne _ h13.symm, hs] at ep
              exact sb_weaken (sb_ifPop_true hi (sb_ifPop_false (sbUpd_self _ _ _)
                (by rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) _)))) (by simp))
              (by simp [wordRestrictBody])
        | [true, true] =>
            simp only [wordRestrictBody]
            refine ⟨[], acc, by simp, by simp, ?_⟩
            have heq : sbUpd (sbUpd s rIn []) rScr acc = sbUpd s rIn [] := by
              funext r; dsimp only [sbUpd]; by_cases h1 : r = rScr; · subst h1; simp [h13.symm, hs]
              by_cases h2 : r = rIn; · subst h2; simp [h1]
              simp [h1, h2]
            rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_true hi (sb_ifPop_true (sbUpd_self _ _ _)
              (by rw [sbUpd_override]; exact sb_ifPop_empty (sbUpd_self _ _ _) (sb_ret 0 _))))) (by simp)
        | true :: true :: false :: rest =>
            simp only [wordRestrictBody]
            refine ⟨rest, acc, by simp; omega, by simp, ?_⟩
            have heq : sbUpd (sbUpd s rIn rest) rScr acc = sbUpd s rIn rest := by
              funext r; dsimp only [sbUpd]; by_cases h1 : r = rScr; · subst h1; simp [h13.symm, hs]
              by_cases h2 : r = rIn; · subst h2; simp [h1]
              simp [h1, h2]
            rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_true hi (sb_ifPop_true (sbUpd_self _ _ _) (by
              rw [sbUpd_override]
              exact sb_ifPop_false (sbUpd_self _ _ _) (by rw [sbUpd_override]; exact sb_ret 0 _))))) (by simp)
        | [true, true, true] =>
            simp only [wordRestrictBody]
            refine ⟨[], acc, by simp, by simp, ?_⟩
            have heq : sbUpd (sbUpd s rIn []) rScr acc = sbUpd s rIn [] := by
              funext r; dsimp only [sbUpd]; by_cases h1 : r = rScr; · subst h1; simp [h13.symm, hs]
              by_cases h2 : r = rIn; · subst h2; simp [h1]
              simp [h1, h2]
            rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_true hi (sb_ifPop_true (sbUpd_self _ _ _) (by
              rw [sbUpd_override]
              exact sb_ifPop_true (sbUpd_self _ _ _) (by
                rw [sbUpd_override]; exact sb_ifPop_empty (sbUpd_self _ _ _) (sb_ret 0 _)))))) (by simp)
        | true :: true :: true :: false :: rest =>
            let tok := if b then [false, true, false, false] else [false, false]
            let s1 := sbUpd (sbUpd s rIn rest) rScr (tok.reverse ++ acc)
            have ep := sb_pushWord rScr (if b then [false, false, true, false] else [false, false])
              (sbUpd s rIn rest)
            rw [sbUpd_ne _ h13.symm, hs,
              show (if b then [false, false, true, false] else [false, false]) ++ acc = tok.reverse ++ acc by
                cases b <;> rfl] at ep
            have hb1 : SB body s 1 s1 10 :=
              sb_weaken (sb_ifPop_true hi (sb_ifPop_true (sbUpd_self _ _ _) (by
                rw [sbUpd_override]
                exact sb_ifPop_true (sbUpd_self _ _ _) (by
                  rw [sbUpd_override]
                  exact sb_ifPop_false (sbUpd_self _ _ _) (by
                    rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) s1))))))
                (by cases b <;> simp)
            have hrec := ih rest.length (by simp at hL; omega) rest (tok.reverse ++ acc) s1
              rfl (by dsimp only [s1]; rw [sbUpd_ne _ h13, sbUpd_self]) (sbUpd_self _ _ _)
              (by dsimp only [s1]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h14.symm, hf])
            simp only [wordRestrictBody]
            cases hrest : wordRestrictBody b rest with
            | none =>
                simp only [hrest, Option.map_none] at hrec ⊢
                obtain ⟨u', a', hu', ha', eR⟩ := hrec
                refine ⟨u', a', by simp; omega, by cases b <;> simp [tok] at ha' ⊢ <;> omega, ?_⟩
                have heq : sbUpd (sbUpd s1 rIn u') rScr a' = sbUpd (sbUpd s rIn u') rScr a' := by
                  funext r; dsimp only [s1, sbUpd]; by_cases h1 : r = rScr; · subst h1; simp
                  by_cases h2 : r = rIn; · subst h2; simp [h1]
                  simp [h1, h2]
                rw [heq] at eR
                exact sb_weaken (sb_loop_step hb1 eR) (by simp; omega)
            | some r' =>
                simp only [hrest, Option.map_some] at hrec ⊢
                have heq : sbUpd (sbUpd (sbUpd s1 rIn []) rScr (r'.reverse ++ (tok.reverse ++ acc))) rFlag [true] =
                    sbUpd (sbUpd (sbUpd s rIn []) rScr ((tok ++ r').reverse ++ acc)) rFlag [true] := by
                  funext r; dsimp only [s1, sbUpd]
                  by_cases h1 : r = rFlag; · subst h1; simp
                  by_cases h2 : r = rScr; · subst h2; simp [h1, List.reverse_append, List.append_assoc]
                  by_cases h3 : r = rIn; · subst h3; simp [h1, h2]
                  simp [h1, h2, h3]
                rw [heq] at hrec
                exact sb_weaken (sb_loop_step hb1 hrec) (by simp; omega)
        | true :: true :: true :: true :: rest =>
            let sP := sbUpd s rIn rest
            have eP3 := sb_pushWord rScr [true, true, true] sP
            rw [show sP rScr = acc by dsimp only [sP]; rw [sbUpd_ne _ h13.symm, hs]] at eP3
            let sP2 := sbUpd sP rScr ([true, true, true] ++ acc)
            have hSc := hScan rest ([true, true, true] ++ acc) sP2
              (by dsimp only [sP2, sP]; rw [sbUpd_ne _ h13, sbUpd_self]) (sbUpd_self _ _ _)
            simp only [wordRestrictBody]
            cases hp : SATCertificate.parseUnary rest with
            | none =>
                simp only [hp] at hSc ⊢
                let sEnd := sbUpd (sbUpd sP2 rIn []) rScr
                  (List.replicate rest.length true ++ ([true, true, true] ++ acc))
                have hpopT : sEnd rScr = true :: (List.replicate rest.length true ++ [true, true] ++ acc) := by
                  dsimp only [sEnd]; rw [sbUpd_self]
                  rw [show List.replicate rest.length true ++ ([true, true, true] ++ acc) =
                      (List.replicate rest.length true ++ [true]) ++ ([true, true] ++ acc) by
                        simp [List.append_assoc],
                    ← List.replicate_succ', List.replicate_succ, List.cons_append, List.append_assoc]
                refine ⟨[], List.replicate rest.length true ++ [true, true] ++ acc, by simp,
                  by simp only [List.length_append, List.length_replicate, List.length_cons,
                    List.length_nil]; omega, ?_⟩
                have heq : sbUpd sEnd rScr (List.replicate rest.length true ++ [true, true] ++ acc) =
                    sbUpd (sbUpd s rIn []) rScr (List.replicate rest.length true ++ [true, true] ++ acc) := by
                  funext r; dsimp only [sEnd, sP2, sP, sbUpd]
                  by_cases h1 : r = rScr; · subst h1; simp
                  by_cases h2 : r = rIn; · subst h2; simp [h1]
                  simp [h1, h2]
                have eSc : SB scanVar sP 0 (sbUpd (sbUpd s rIn []) rScr
                    (List.replicate rest.length true ++ [true, true] ++ acc))
                    (4 + (3 * rest.length + 2) + 2) := by
                  have h1 : SB (sbIfPop rScr (sbRet 0) (sbSeq1 (.push rScr false) (sbRet 1))
                      (sbRet 0)) sEnd 0
                      (sbUpd sEnd rScr (List.replicate rest.length true ++ [true, true] ++ acc)) 2 :=
                    sb_ifPop_true hpopT (sb_ret (0 : Fin 2) _)
                  rw [heq] at h1
                  exact sb_weaken (sb_seq1 eP3 (sb_seq1 hSc h1)) (by simp; omega)
                exact sb_weaken (sb_loop_exit (sb_ifPop_true hi (sb_ifPop_true (sbUpd_self _ _ _) (by
                  rw [sbUpd_override]
                  exact sb_ifPop_true (sbUpd_self _ _ _) (by
                    rw [sbUpd_override]
                    exact sb_ifPop_true (sbUpd_self _ _ _) (by rw [sbUpd_override]; exact eSc))))))
                  (by simp; omega)
            | some jt =>
                rcases jt with ⟨j, tail⟩
                simp only [hp] at hSc ⊢
                have happ := parseUnary_eq_append hp
                have hlen_rest : rest.length = j + 1 + tail.length := by
                  have := congrArg List.length happ; simp [SATCertificate.unary] at this; omega
                let tok := [true, true, true] ++ SATCertificate.unary j
                let suf := List.replicate j true ++ ([true, true, true] ++ acc)
                have htok_rev : false :: suf = tok.reverse ++ acc := by
                  simp [suf, tok, SATCertificate.unary, List.reverse_append,
                    List.reverse_replicate, List.append_assoc]
                let sEnd := sbUpd (sbUpd sP2 rIn tail) rScr (false :: suf)
                have hpopF : sEnd rScr = false :: suf := sbUpd_self _ _ _
                let s1 := sbUpd (sbUpd s rIn tail) rScr (tok.reverse ++ acc)
                have ePushBack := sb_push rScr false (sbUpd sEnd rScr suf)
                rw [sbUpd_self, sbUpd_override, htok_rev] at ePushBack
                have hsEnd_eq : sbUpd (sbUpd (sbUpd sP2 rIn tail) rScr suf)
                    rScr (tok.reverse ++ acc) = s1 := by
                  funext r; dsimp only [sP2, sP, s1, sbUpd]
                  by_cases h1 : r = rScr; · subst h1; simp
                  by_cases h2 : r = rIn; · subst h2; simp [h1]
                  simp [h1, h2]
                rw [hsEnd_eq] at ePushBack
                have hb1 : SB body s 1 s1 (3 * j + 16) :=
                  sb_weaken (sb_ifPop_true hi (sb_ifPop_true (sbUpd_self _ _ _) (by
                    rw [sbUpd_override]
                    exact sb_ifPop_true (sbUpd_self _ _ _) (by
                      rw [sbUpd_override]
                      exact sb_ifPop_true (sbUpd_self _ _ _) (by
                        rw [sbUpd_override]
                        exact sb_seq1 eP3 (sb_seq1 hSc (sb_ifPop_false hpopF
                          (by rw [sbUpd_override]; exact sb_seq1 ePushBack (sb_ret (1 : Fin 2) s1)))))))))
                    (by simp; omega)
                have hrec := ih tail.length (by simp at hL; omega) tail (tok.reverse ++ acc) s1
                  rfl (by dsimp only [s1]; rw [sbUpd_ne _ h13, sbUpd_self]) (sbUpd_self _ _ _)
                  (by dsimp only [s1]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h14.symm, hf])
                cases htl : wordRestrictBody b tail with
                | none =>
                    simp only [htl, Option.map_none] at hrec ⊢
                    obtain ⟨u', a', hu', ha', eR⟩ := hrec
                    refine ⟨u', a', by simp; omega,
                      by simp [tok, SATCertificate.unary] at ha' ⊢; omega, ?_⟩
                    have heq : sbUpd (sbUpd s1 rIn u') rScr a' = sbUpd (sbUpd s rIn u') rScr a' := by
                      funext r; dsimp only [s1, sbUpd]; by_cases h1 : r = rScr; · subst h1; simp
                      by_cases h2 : r = rIn; · subst h2; simp [h1]
                      simp [h1, h2]
                    rw [heq] at eR
                    exact sb_weaken (sb_loop_step hb1 eR) (by simp; omega)
                | some r' =>
                    simp only [htl, Option.map_some] at hrec ⊢
                    have heq : sbUpd (sbUpd (sbUpd s1 rIn []) rScr (r'.reverse ++ (tok.reverse ++ acc))) rFlag [true] =
                        sbUpd (sbUpd (sbUpd s rIn []) rScr ((tok ++ r').reverse ++ acc)) rFlag [true] := by
                      funext r; dsimp only [s1, sbUpd]
                      by_cases h1 : r = rFlag; · subst h1; simp
                      by_cases h2 : r = rScr; · subst h2; simp [h1, List.reverse_append, List.append_assoc]
                      by_cases h3 : r = rIn; · subst h3; simp [h1, h2]
                      simp [h1, h2, h3]
                    rw [heq] at hrec
                    exact sb_weaken (sb_loop_step hb1 hrec) (by simp; omega)
  have eMain := hLoop (st rIn).length (st rIn) [] st rfl rfl hscr hflg
  cases hwr : wordRestrictBody b (st rIn) with
  | none =>
      simp only [hwr] at eMain ⊢
      obtain ⟨u', a', hu', ha', eL⟩ := eMain
      simp only [List.length_nil, Nat.add_zero] at ha'
      let s1 := sbUpd (sbUpd st rIn u') rScr a'
      have hpop : s1 rFlag = [] := by dsimp only [s1]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h14.symm, hflg]
      have eCI := sb_clear rIn s1
      rw [show s1 rIn = u' by dsimp only [s1]; rw [sbUpd_ne _ h13, sbUpd_self]] at eCI
      have eCS := sb_clear rScr (sbUpd s1 rIn [])
      rw [show (sbUpd s1 rIn []) rScr = a' by dsimp only [s1]; rw [sbUpd_ne _ h13.symm, sbUpd_self]] at eCS
      have hfin : sbUpd (sbUpd s1 rIn []) rScr [] =
          sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rOut []) rScr []) rFlag [] := by
        funext r; dsimp only [s1, sbUpd]
        by_cases h1 : r = rFlag; · subst h1; simp [h34.symm, h14.symm, hflg]
        by_cases h2 : r = rScr; · subst h2; simp [h1]
        by_cases h3 : r = rOut; · subst h3; simp [h1, h2, h12.symm, hout]
        by_cases h4 : r = rIn; · subst h4; simp [h1, h2, h3]
        simp [h1, h2, h3, h4]
      rw [hfin] at eCS
      exact sb_weaken (sb_seq1 eL (sb_ifPop_empty hpop (sb_seq1 eCI (sb_seq1 eCS (sb_ret (0 : Fin 2) _)))))
        (by omega)
  | some w' =>
      simp only [hwr, List.append_nil] at eMain ⊢
      have hlen_w' := wordRestrictBody_length_le b (st rIn) w' hwr
      let s1 := sbUpd (sbUpd (sbUpd st rIn []) rScr w'.reverse) rFlag [true]
      have hpop : s1 rFlag = true :: [] := sbUpd_self _ _ _
      let s2 := sbUpd s1 rFlag []
      have eRev := sb_revInto h23.symm s2
      rw [show s2 rScr = w'.reverse by dsimp only [s2, s1]; rw [sbUpd_ne _ h34, sbUpd_ne _ h34, sbUpd_self],
        show s2 rOut = [] by
          dsimp only [s2, s1]; rw [sbUpd_ne _ h24, sbUpd_ne _ h24, sbUpd_ne _ h23, sbUpd_ne _ h12.symm, hout],
        List.reverse_reverse, List.length_reverse, List.append_nil] at eRev
      have hfin : sbUpd (sbUpd s2 rScr []) rOut w' =
          sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rOut w') rScr []) rFlag [] := by
        funext r; dsimp only [s2, s1, sbUpd]
        by_cases h1 : r = rFlag; · subst h1; simp [h24.symm, h34.symm]
        by_cases h2 : r = rScr; · subst h2; simp [h1, h23.symm]
        by_cases h3 : r = rOut; · subst h3; simp [h1, h2]
        by_cases h4 : r = rIn; · subst h4; simp [h1, h2, h3]
        simp [h1, h2, h3, h4]
      rw [hfin] at eRev
      exact sb_weaken (sb_seq1 eMain (sb_ifPop_true hpop (sb_seq1 eRev (sb_ret (1 : Fin 2) _))))
        (by omega)

/-! ### Zero-Variable Formula Evaluator (`evalFormula0Body`, `sbEvalFormula0`) -/

/-- Scans a zero-variable formula body (`00 = ⊥`, `01 = ¬`, `10 = ∧`) into a 2-bit opcode list,
returning `none` on any `11` opcode or trailing odd bit. -/
def lex0Body : Word → Option (List (Bool × Bool))
  | [] => some []
  | false :: false :: rest => (lex0Body rest).map ((false, false) :: ·)
  | false :: true :: rest => (lex0Body rest).map ((false, true) :: ·)
  | true :: false :: rest => (lex0Body rest).map ((true, false) :: ·)
  | _ => none

/-- Evaluates a reversed zero-variable opcode list (RPN) using a Boolean value stack. -/
def evalRpn0 : List (Bool × Bool) → Word → Option Word
  | [], stk => some stk
  | (false, false) :: ts, stk => evalRpn0 ts (false :: stk)
  | (false, true) :: ts, a :: stk => evalRpn0 ts ((!a) :: stk)
  | (true, false) :: ts, a :: b :: stk => evalRpn0 ts ((a && b) :: stk)
  | _, _ => none

/-- Evaluates a raw zero-variable formula body bitstring to `Bool`. -/
def evalFormula0Body (w : Word) : Bool :=
  match lex0Body w with
  | none => false
  | some ts => evalRpn0 ts.reverse [] == some [true]

private def toks0 : FiniteSearch.Formula 0 → List (Bool × Bool)
  | .var i => Fin.elim0 i
  | .falsum => [(false, false)]
  | .neg g => (false, true) :: toks0 g
  | .conj g₁ g₂ => (true, false) :: toks0 g₁ ++ toks0 g₂

private theorem lex0Body_encodeBody (f : FiniteSearch.Formula 0) (rest : Word) :
    lex0Body (SATCertificate.encodeBody f ++ rest) = (lex0Body rest).map (toks0 f ++ ·) := by
  induction f generalizing rest with
  | var i => exact Fin.elim0 i
  | falsum => simp [SATCertificate.encodeBody, toks0, lex0Body]
  | neg g ih =>
      simp only [SATCertificate.encodeBody, toks0, List.cons_append, List.nil_append, lex0Body, ih]
      cases lex0Body rest <;> rfl
  | conj g₁ g₂ ih₁ ih₂ =>
      simp only [SATCertificate.encodeBody, toks0, List.append_assoc, List.cons_append,
        List.nil_append, lex0Body, ih₁, ih₂]
      cases lex0Body rest <;> simp

private theorem evalRpn0_toks0 (f : FiniteSearch.Formula 0) (ts : List (Bool × Bool)) (stk : Word) :
    evalRpn0 ((toks0 f).reverse ++ ts) stk = evalRpn0 ts (f.eval Fin.elim0 :: stk) := by
  induction f generalizing ts stk with
  | var i => exact Fin.elim0 i
  | falsum => rfl
  | neg g ih =>
      simp only [toks0, List.reverse_cons, List.append_assoc, List.singleton_append,
        ih, evalRpn0, FiniteSearch.Formula.eval]
  | conj g₁ g₂ ih₁ ih₂ =>
      simp only [toks0, List.reverse_cons, List.reverse_append, List.append_assoc,
        List.singleton_append, ih₂, ih₁, evalRpn0, FiniteSearch.Formula.eval]

/-- On any encoded `Formula 0`, `evalFormula0Body` matches `Formula.eval Fin.elim0`. -/
theorem evalFormula0Body_encodeBody (f : FiniteSearch.Formula 0) :
    evalFormula0Body (SATCertificate.encodeBody f) = f.eval Fin.elim0 := by
  have hl := lex0Body_encodeBody f []
  simp only [List.append_nil, lex0Body, Option.map_some] at hl
  have he := evalRpn0_toks0 f [] []
  simp only [List.append_nil, evalRpn0] at he
  simp only [evalFormula0Body, hl, he]
  cases f.eval Fin.elim0 <;> rfl

/-- Linear-time `StackBlock` evaluator for zero-variable formula bodies: exits `1` iff
`evalFormula0Body (st rIn) = true`, clearing `(rIn, rTok, rVal, rFlag)` to `[]`. -/
def sbEvalFormula0 (k : Nat) (rIn rTok rVal rFlag : Fin k) : StackBlock k 2 :=
  let clrAll := sbSeq1 (sbClear k rIn) (sbSeq1 (sbClear k rTok) (sbClear k rVal))
  let lexBody : StackBlock k 2 :=
    sbIfPop rIn (sbSeq1 (.push rFlag true) (sbRet 0))
      (sbIfPop rIn (sbRet 0)
        (sbSeq1 (sbPushWord k rTok [false, false]) (sbRet 1))
        (sbSeq1 (sbPushWord k rTok [false, true]) (sbRet 1)))
      (sbIfPop rIn (sbRet 0)
        (sbSeq1 (sbPushWord k rTok [true, false]) (sbRet 1))
        (sbRet 0))
  let rpnBody : StackBlock k 2 :=
    sbIfPop rTok (sbSeq1 (.push rFlag true) (sbRet 0))
      (sbIfPop rTok (sbRet 0)
        (sbSeq1 (.push rVal false) (sbRet 1))
        (sbIfPop rVal (sbRet 0)
          (sbSeq1 (.push rVal true) (sbRet 1))
          (sbSeq1 (.push rVal false) (sbRet 1))))
      (sbIfPop rTok (sbRet 0)
        (sbIfPop rVal (sbRet 0)
          (sbIfPop rVal (sbRet 0)
            (sbSeq1 (.push rVal false) (sbRet 1))
            (sbSeq1 (.push rVal false) (sbRet 1)))
          (sbIfPop rVal (sbRet 0)
            (sbSeq1 (.push rVal false) (sbRet 1))
            (sbSeq1 (.push rVal true) (sbRet 1))))
        (sbRet 0))
  let checkVal : StackBlock k 2 :=
    sbIfPop rVal (sbRet 0) (sbSeq1 (sbClear k rVal) (sbRet 0))
      (sbIfPop rVal (sbRet 1) (sbSeq1 (sbClear k rVal) (sbRet 0)) (sbSeq1 (sbClear k rVal) (sbRet 0)))
  sbSeq1 (.loop lexBody)
    (sbIfPop rFlag (sbSeq1 clrAll (sbRet 0)) (sbSeq1 clrAll (sbRet 0))
      (sbSeq1 (.loop rpnBody)
        (sbIfPop rFlag (sbSeq1 clrAll (sbRet 0)) (sbSeq1 clrAll (sbRet 0)) checkVal)))

private def flatToks0 : List (Bool × Bool) → Word
  | [] => []
  | (a, b) :: ts => a :: b :: flatToks0 ts

private theorem flatToks0_append (u v : List (Bool × Bool)) :
    flatToks0 (u ++ v) = flatToks0 u ++ flatToks0 v := by
  induction u with
  | nil => rfl
  | cons p tl ih => rcases p with ⟨a, b⟩; simp [flatToks0, ih]

private theorem flatToks0_length (u : List (Bool × Bool)) :
    (flatToks0 u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons p tl ih => rcases p with ⟨a, b⟩; simp [flatToks0, ih]; omega

/-- Exact linear-time specification for `sbEvalFormula0`. -/
theorem sb_evalFormula0 {k : Nat} {rIn rTok rVal rFlag : Fin k}
    (h12 : rIn ≠ rTok) (h13 : rIn ≠ rVal) (h14 : rIn ≠ rFlag)
    (h23 : rTok ≠ rVal) (h24 : rTok ≠ rFlag) (h34 : rVal ≠ rFlag)
    (st : SBState k) (htok : st rTok = []) (hval : st rVal = []) (hflg : st rFlag = []) :
    SB (sbEvalFormula0 k rIn rTok rVal rFlag) st (if evalFormula0Body (st rIn) then 1 else 0)
      (sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal []) rFlag [])
      (20 * (st rIn).length + 30) := by
  let clrAll := sbSeq1 (sbClear k rIn) (sbSeq1 (sbClear k rTok) (sbClear k rVal))
  let lexBody : StackBlock k 2 :=
    sbIfPop rIn (sbSeq1 (.push rFlag true) (sbRet 0))
      (sbIfPop rIn (sbRet 0)
        (sbSeq1 (sbPushWord k rTok [false, false]) (sbRet 1))
        (sbSeq1 (sbPushWord k rTok [false, true]) (sbRet 1)))
      (sbIfPop rIn (sbRet 0)
        (sbSeq1 (sbPushWord k rTok [true, false]) (sbRet 1))
        (sbRet 0))
  let rpnBody : StackBlock k 2 :=
    sbIfPop rTok (sbSeq1 (.push rFlag true) (sbRet 0))
      (sbIfPop rTok (sbRet 0)
        (sbSeq1 (.push rVal false) (sbRet 1))
        (sbIfPop rVal (sbRet 0)
          (sbSeq1 (.push rVal true) (sbRet 1))
          (sbSeq1 (.push rVal false) (sbRet 1))))
      (sbIfPop rTok (sbRet 0)
        (sbIfPop rVal (sbRet 0)
          (sbIfPop rVal (sbRet 0)
            (sbSeq1 (.push rVal false) (sbRet 1))
            (sbSeq1 (.push rVal false) (sbRet 1)))
          (sbIfPop rVal (sbRet 0)
            (sbSeq1 (.push rVal false) (sbRet 1))
            (sbSeq1 (.push rVal true) (sbRet 1))))
        (sbRet 0))
  have hClr : ∀ (s : SBState k) (u t v : Word), s rIn = u → s rTok = t → s rVal = v →
      SB clrAll s 0 (sbUpd (sbUpd (sbUpd s rIn []) rTok []) rVal [])
        (2 * (u.length + t.length + v.length) + 6) := by
    intro s u t v hu ht hv
    have e1 := sb_clear rIn s; rw [hu] at e1
    have e2 := sb_clear rTok (sbUpd s rIn []); rw [sbUpd_ne _ h12.symm, ht] at e2
    have e3 := sb_clear rVal (sbUpd (sbUpd s rIn []) rTok [])
    rw [sbUpd_ne _ h23.symm, sbUpd_ne _ h13.symm, hv] at e3
    exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 e3)) (by omega)
  have hLex : ∀ (L : Nat) (w : Word) (acc : List (Bool × Bool)) (s : SBState k), w.length = L →
      s rIn = w → s rTok = flatToks0 acc → s rFlag = [] →
      match lex0Body w with
      | some ts =>
          ts.length * 2 = w.length ∧
          SB (.loop lexBody) s 0
            (sbUpd (sbUpd (sbUpd s rIn []) rTok (flatToks0 (ts.reverse ++ acc))) rFlag [true])
            (4 * w.length + 4)
      | none =>
          ∃ u' t', u'.length ≤ w.length ∧ t'.length ≤ w.length + 2 * acc.length ∧
            SB (.loop lexBody) s 0 (sbUpd (sbUpd s rIn u') rTok t') (4 * w.length + 4) := by
    intro L; induction L using Nat.strong_induction_on with
    | _ L ih =>
        intro w acc s hL hi ht hf
        match w with
        | [] =>
            simp only [lex0Body, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul]
            refine ⟨trivial, ?_⟩
            have ep := sb_push rFlag true s; rw [hf] at ep
            have heq : sbUpd (sbUpd (sbUpd s rIn []) rTok (flatToks0 acc)) rFlag [true] = sbUpd s rFlag [true] := by
              funext r; dsimp only [sbUpd]
              by_cases h1 : r = rFlag; · subst h1; simp
              by_cases h2 : r = rTok; · subst h2; simp [h1, ht]
              by_cases h3 : r = rIn; · subst h3; simp [h1, h2, hi]
              simp [h1, h2, h3]
            rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_empty hi (sb_seq1 ep (sb_ret 0 _)))) (by omega)
        | [false] =>
            simp only [lex0Body]; refine ⟨[], flatToks0 acc, by simp, by simp [flatToks0_length], ?_⟩
            have heq : sbUpd (sbUpd s rIn []) rTok (flatToks0 acc) = sbUpd s rIn [] := by
              funext r; dsimp only [sbUpd]; by_cases h1 : r = rTok; · subst h1; simp [h12.symm, ht]
              by_cases h2 : r = rIn; · subst h2; simp [h1]
              simp [h1, h2]
            rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_false hi (sb_ifPop_empty (sbUpd_self _ _ _) (sb_ret 0 _))))
              (by simp)
        | [true] =>
            simp only [lex0Body]; refine ⟨[], flatToks0 acc, by simp, by simp [flatToks0_length], ?_⟩
            have heq : sbUpd (sbUpd s rIn []) rTok (flatToks0 acc) = sbUpd s rIn [] := by
              funext r; dsimp only [sbUpd]; by_cases h1 : r = rTok; · subst h1; simp [h12.symm, ht]
              by_cases h2 : r = rIn; · subst h2; simp [h1]
              simp [h1, h2]
            rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_true hi (sb_ifPop_empty (sbUpd_self _ _ _) (sb_ret 0 _))))
              (by simp)
        | true :: true :: rest =>
            simp only [lex0Body]; refine ⟨rest, flatToks0 acc, by simp; omega, by simp [flatToks0_length], ?_⟩
            have heq : sbUpd (sbUpd s rIn rest) rTok (flatToks0 acc) = sbUpd s rIn rest := by
              funext r; dsimp only [sbUpd]; by_cases h1 : r = rTok; · subst h1; simp [h12.symm, ht]
              by_cases h2 : r = rIn; · subst h2; simp [h1]
              simp [h1, h2]
            rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_true hi (sb_ifPop_true (sbUpd_self _ _ _)
              (by rw [sbUpd_override]; exact sb_ret 0 _)))) (by simp)
        | false :: false :: rest | false :: true :: rest | true :: false :: rest =>
            have hgo : ∀ (a b : Bool),
                SB lexBody s 1 (sbUpd (sbUpd s rIn rest) rTok (flatToks0 ((a, b) :: acc))) 6 →
                match (lex0Body rest).map ((a, b) :: ·) with
                | some ts =>
                    ts.length * 2 = rest.length + 2 ∧
                    SB (.loop lexBody) s 0
                      (sbUpd (sbUpd (sbUpd s rIn []) rTok (flatToks0 (ts.reverse ++ acc))) rFlag [true])
                      (4 * (rest.length + 2) + 4)
                | none =>
                    ∃ u' t', u'.length ≤ rest.length + 2 ∧ t'.length ≤ rest.length + 2 + 2 * acc.length ∧
                      SB (.loop lexBody) s 0 (sbUpd (sbUpd s rIn u') rTok t') (4 * (rest.length + 2) + 4) := by
              intro a b hb1
              let s1 := sbUpd (sbUpd s rIn rest) rTok (flatToks0 ((a, b) :: acc))
              have hrec := ih rest.length (by simp at hL; omega) rest ((a, b) :: acc) s1
                rfl (by dsimp only [s1]; rw [sbUpd_ne _ h12, sbUpd_self]) (sbUpd_self _ _ _)
                (by dsimp only [s1]; rw [sbUpd_ne _ h24.symm, sbUpd_ne _ h14.symm, hf])
              cases hrl : lex0Body rest with
              | none =>
                  simp only [hrl, Option.map_none] at hrec ⊢
                  obtain ⟨u', t', hu', ht', eR⟩ := hrec
                  refine ⟨u', t', by omega, by simp at ht'; omega, ?_⟩
                  have heq : sbUpd (sbUpd s1 rIn u') rTok t' = sbUpd (sbUpd s rIn u') rTok t' := by
                    funext r; dsimp only [s1, sbUpd]; by_cases h1 : r = rTok; · subst h1; simp
                    by_cases h2 : r = rIn; · subst h2; simp [h1]
                    simp [h1, h2]
                  rw [heq] at eR
                  exact sb_weaken (sb_loop_step hb1 eR) (by omega)
              | some ts =>
                  simp only [hrl, Option.map_some] at hrec ⊢
                  obtain ⟨htl, eR⟩ := hrec
                  refine ⟨by simp; omega, ?_⟩
                  have heq : sbUpd (sbUpd (sbUpd s1 rIn []) rTok
                        (flatToks0 (ts.reverse ++ (a, b) :: acc))) rFlag [true] =
                      sbUpd (sbUpd (sbUpd s rIn []) rTok
                        (flatToks0 (((a, b) :: ts).reverse ++ acc))) rFlag [true] := by
                    funext r; dsimp only [s1, sbUpd]
                    by_cases h1 : r = rFlag; · subst h1; simp
                    by_cases h2 : r = rTok; · subst h2; simp [h1, List.reverse_cons, List.append_assoc]
                    by_cases h3 : r = rIn; · subst h3; simp [h1, h2]
                    simp [h1, h2, h3]
                  rw [heq] at eR
                  exact sb_weaken (sb_loop_step hb1 eR) (by omega)
            all_goals
              first
              | (have ep := sb_pushWord rTok [false, false] (sbUpd s rIn rest)
                 rw [sbUpd_ne _ h12.symm, ht] at ep
                 simpa [lex0Body] using hgo false false (sb_weaken (sb_ifPop_false hi (sb_ifPop_false (sbUpd_self _ _ _)
                   (by rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) _)))) (by simp)))
              | (have ep := sb_pushWord rTok [false, true] (sbUpd s rIn rest)
                 rw [sbUpd_ne _ h12.symm, ht] at ep
                 simpa [lex0Body] using hgo false true (sb_weaken (sb_ifPop_false hi (sb_ifPop_true (sbUpd_self _ _ _)
                   (by rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) _)))) (by simp)))
              | (have ep := sb_pushWord rTok [true, false] (sbUpd s rIn rest)
                 rw [sbUpd_ne _ h12.symm, ht] at ep
                 simpa [lex0Body] using hgo true false (sb_weaken (sb_ifPop_true hi (sb_ifPop_false (sbUpd_self _ _ _)
                   (by rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) _)))) (by simp)))
  have hRpn : ∀ (ts : List (Bool × Bool)) (stk : Word) (s : SBState k),
      s rTok = flatToks0 ts → s rVal = stk → s rFlag = [] →
      match evalRpn0 ts stk with
      | some stk' =>
          stk'.length ≤ ts.length + stk.length ∧
          SB (.loop rpnBody) s 0 (sbUpd (sbUpd (sbUpd s rTok []) rVal stk') rFlag [true])
            (6 * ts.length + 4)
      | none =>
          ∃ t' v', t'.length ≤ 2 * ts.length ∧ v'.length ≤ ts.length + stk.length ∧
            SB (.loop rpnBody) s 0 (sbUpd (sbUpd s rTok t') rVal v') (6 * ts.length + 4) := by
    intro ts; induction ts with
    | nil =>
        intro stk s ht hv hf
        simp only [evalRpn0, List.length_nil, Nat.zero_add]
        refine ⟨le_rfl, ?_⟩
        have ep := sb_push rFlag true s; rw [hf] at ep
        have heq : sbUpd (sbUpd (sbUpd s rTok []) rVal stk) rFlag [true] = sbUpd s rFlag [true] := by
          funext r; dsimp only [sbUpd]; by_cases h1 : r = rFlag; · subst h1; simp
          by_cases h2 : r = rVal; · subst h2; simp [h1, hv]
          by_cases h3 : r = rTok; · subst h3; simp [h1, h2, ht, flatToks0]
          simp [h1, h2, h3]
        rw [heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty ht (sb_seq1 ep (sb_ret 0 _)))) (by omega)
    | cons p ts ih =>
        intro stk s ht hv hf
        rcases p with ⟨a, b⟩
        cases a <;> cases b
        · -- (false, false): push false
          let s1 := sbUpd (sbUpd s rTok (flatToks0 ts)) rVal (false :: stk)
          have ep := sb_push rVal false (sbUpd s rTok (flatToks0 ts))
          rw [sbUpd_ne _ h23.symm, hv] at ep
          have hb1 : SB rpnBody s 1 s1 6 :=
            sb_weaken (sb_ifPop_false ht (sb_ifPop_false (sbUpd_self _ _ _)
              (by rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) _)))) (by omega)
          have hrec := ih (false :: stk) s1 (by dsimp only [s1]; rw [sbUpd_ne _ h23, sbUpd_self])
            (sbUpd_self _ _ _) (by dsimp only [s1]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h24.symm, hf])
          simp only [evalRpn0]
          cases he : evalRpn0 ts (false :: stk) with
          | none =>
              simp only [he] at hrec ⊢
              obtain ⟨t', v', ht', hv', eR⟩ := hrec
              refine ⟨t', v', by simp; omega, by simp at hv' ⊢; omega, ?_⟩
              have heq : sbUpd (sbUpd s1 rTok t') rVal v' = sbUpd (sbUpd s rTok t') rVal v' := by
                funext r; dsimp only [s1, sbUpd]; by_cases h1 : r = rVal; · subst h1; simp
                by_cases h2 : r = rTok; · subst h2; simp [h1]
                simp [h1, h2]
              rw [heq] at eR
              exact sb_weaken (sb_loop_step hb1 eR) (by simp; omega)
          | some stk' =>
              simp only [he] at hrec ⊢
              obtain ⟨hsk, eR⟩ := hrec
              refine ⟨by simp at hsk ⊢; omega, ?_⟩
              have heq : sbUpd (sbUpd (sbUpd s1 rTok []) rVal stk') rFlag [true] =
                  sbUpd (sbUpd (sbUpd s rTok []) rVal stk') rFlag [true] := by
                funext r; dsimp only [s1, sbUpd]; by_cases h1 : r = rFlag; · subst h1; simp
                by_cases h2 : r = rVal; · subst h2; simp [h1]
                by_cases h3 : r = rTok; · subst h3; simp [h1, h2]
                simp [h1, h2, h3]
              rw [heq] at eR
              exact sb_weaken (sb_loop_step hb1 eR) (by simp; omega)
        · -- (false, true): neg
          cases stk with
          | nil =>
              simp only [evalRpn0]
              refine ⟨flatToks0 ts, [], by simp [flatToks0_length], by simp, ?_⟩
              have heq : sbUpd (sbUpd s rTok (flatToks0 ts)) rVal [] = sbUpd s rTok (flatToks0 ts) := by
                funext r; dsimp only [sbUpd]; by_cases h1 : r = rVal; · subst h1; simp [h23.symm, hv]
                by_cases h2 : r = rTok; · subst h2; simp [h1]
                simp [h1, h2]
              rw [heq]
              exact sb_weaken (sb_loop_exit (sb_ifPop_false ht (sb_ifPop_true (sbUpd_self _ _ _)
                (by rw [sbUpd_override]
                    exact sb_ifPop_empty (by rw [sbUpd_ne _ h23.symm, hv]) (sb_ret 0 _))))) (by simp)
          | cons v0 stk =>
              let s1 := sbUpd (sbUpd s rTok (flatToks0 ts)) rVal ((!v0) :: stk)
              have hb1 : SB rpnBody s 1 s1 6 := by
                cases v0
                · have ep := sb_push rVal true (sbUpd (sbUpd s rTok (flatToks0 ts)) rVal stk)
                  rw [sbUpd_self, sbUpd_override] at ep
                  exact sb_weaken (sb_ifPop_false ht (sb_ifPop_true (sbUpd_self _ _ _)
                    (by rw [sbUpd_override]
                        exact sb_ifPop_false (by rw [sbUpd_ne _ h23.symm, hv])
                          (sb_seq1 ep (sb_ret (1 : Fin 2) _))))) (by simp)
                · have ep := sb_push rVal false (sbUpd (sbUpd s rTok (flatToks0 ts)) rVal stk)
                  rw [sbUpd_self, sbUpd_override] at ep
                  exact sb_weaken (sb_ifPop_false ht (sb_ifPop_true (sbUpd_self _ _ _)
                    (by rw [sbUpd_override]
                        exact sb_ifPop_true (by rw [sbUpd_ne _ h23.symm, hv])
                          (sb_seq1 ep (sb_ret (1 : Fin 2) _))))) (by simp)
              have hrec := ih ((!v0) :: stk) s1 (by dsimp only [s1]; rw [sbUpd_ne _ h23, sbUpd_self])
                (sbUpd_self _ _ _) (by dsimp only [s1]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h24.symm, hf])
              simp only [evalRpn0]
              cases he : evalRpn0 ts ((!v0) :: stk) with
              | none =>
                  simp only [he] at hrec ⊢
                  obtain ⟨t', v', ht', hv', eR⟩ := hrec
                  refine ⟨t', v', by simp; omega, by simp only [List.length_cons] at hv' ⊢; omega, ?_⟩
                  have heq : sbUpd (sbUpd s1 rTok t') rVal v' = sbUpd (sbUpd s rTok t') rVal v' := by
                    funext r; dsimp only [s1, sbUpd]; by_cases h1 : r = rVal; · subst h1; simp
                    by_cases h2 : r = rTok; · subst h2; simp [h1]
                    simp [h1, h2]
                  rw [heq] at eR
                  exact sb_weaken (sb_loop_step hb1 eR) (by simp; omega)
              | some stk' =>
                  simp only [he] at hrec ⊢
                  obtain ⟨hsk, eR⟩ := hrec
                  refine ⟨by simp only [List.length_cons] at hsk ⊢; omega, ?_⟩
                  have heq : sbUpd (sbUpd (sbUpd s1 rTok []) rVal stk') rFlag [true] =
                      sbUpd (sbUpd (sbUpd s rTok []) rVal stk') rFlag [true] := by
                    funext r; dsimp only [s1, sbUpd]; by_cases h1 : r = rFlag; · subst h1; simp
                    by_cases h2 : r = rVal; · subst h2; simp [h1]
                    by_cases h3 : r = rTok; · subst h3; simp [h1, h2]
                    simp [h1, h2, h3]
                  rw [heq] at eR
                  exact sb_weaken (sb_loop_step hb1 eR) (by simp; omega)
        · -- (true, false): conj
          cases stk with
          | nil =>
              simp only [evalRpn0]
              refine ⟨flatToks0 ts, [], by simp [flatToks0_length], by simp, ?_⟩
              have heq : sbUpd (sbUpd s rTok (flatToks0 ts)) rVal [] = sbUpd s rTok (flatToks0 ts) := by
                funext r; dsimp only [sbUpd]; by_cases h1 : r = rVal; · subst h1; simp [h23.symm, hv]
                by_cases h2 : r = rTok; · subst h2; simp [h1]
                simp [h1, h2]
              rw [heq]
              exact sb_weaken (sb_loop_exit (sb_ifPop_true ht (sb_ifPop_false (sbUpd_self _ _ _)
                (by rw [sbUpd_override]
                    exact sb_ifPop_empty (by rw [sbUpd_ne _ h23.symm, hv]) (sb_ret 0 _))))) (by simp)
          | cons v0 stk1 =>
              cases stk1 with
              | nil =>
                  simp only [evalRpn0]
                  refine ⟨flatToks0 ts, [], by simp [flatToks0_length], by simp, ?_⟩
                  cases v0
                  · exact sb_weaken (sb_loop_exit (sb_ifPop_true ht (sb_ifPop_false (sbUpd_self _ _ _)
                      (by rw [sbUpd_override]
                          exact sb_ifPop_false (by rw [sbUpd_ne _ h23.symm, hv])
                            (sb_ifPop_empty (sbUpd_self _ _ _) (sb_ret 0 _)))))) (by simp; omega)
                  · exact sb_weaken (sb_loop_exit (sb_ifPop_true ht (sb_ifPop_false (sbUpd_self _ _ _)
                      (by rw [sbUpd_override]
                          exact sb_ifPop_true (by rw [sbUpd_ne _ h23.symm, hv])
                            (sb_ifPop_empty (sbUpd_self _ _ _) (sb_ret 0 _)))))) (by simp; omega)
              | cons v1 stk =>
                  let s1 := sbUpd (sbUpd s rTok (flatToks0 ts)) rVal ((v0 && v1) :: stk)
                  have hb1 : SB rpnBody s 1 s1 6 := by
                    have ep := sb_push rVal (v0 && v1) (sbUpd (sbUpd s rTok (flatToks0 ts)) rVal stk)
                    rw [sbUpd_self, sbUpd_override] at ep
                    cases v0 <;> cases v1
                    · exact sb_weaken (sb_ifPop_true ht (sb_ifPop_false (sbUpd_self _ _ _)
                        (by rw [sbUpd_override]
                            exact sb_ifPop_false (by rw [sbUpd_ne _ h23.symm, hv])
                              (sb_ifPop_false (sbUpd_self _ _ _)
                                (by rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) _)))))) (by simp)
                    · exact sb_weaken (sb_ifPop_true ht (sb_ifPop_false (sbUpd_self _ _ _)
                        (by rw [sbUpd_override]
                            exact sb_ifPop_false (by rw [sbUpd_ne _ h23.symm, hv])
                              (sb_ifPop_true (sbUpd_self _ _ _)
                                (by rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) _)))))) (by simp)
                    · exact sb_weaken (sb_ifPop_true ht (sb_ifPop_false (sbUpd_self _ _ _)
                        (by rw [sbUpd_override]
                            exact sb_ifPop_true (by rw [sbUpd_ne _ h23.symm, hv])
                              (sb_ifPop_false (sbUpd_self _ _ _)
                                (by rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) _)))))) (by simp)
                    · exact sb_weaken (sb_ifPop_true ht (sb_ifPop_false (sbUpd_self _ _ _)
                        (by rw [sbUpd_override]
                            exact sb_ifPop_true (by rw [sbUpd_ne _ h23.symm, hv])
                              (sb_ifPop_true (sbUpd_self _ _ _)
                                (by rw [sbUpd_override]; exact sb_seq1 ep (sb_ret (1 : Fin 2) _)))))) (by simp)
                  have hrec := ih ((v0 && v1) :: stk) s1 (by dsimp only [s1]; rw [sbUpd_ne _ h23, sbUpd_self])
                    (sbUpd_self _ _ _) (by dsimp only [s1]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h24.symm, hf])
                  simp only [evalRpn0]
                  cases he : evalRpn0 ts ((v0 && v1) :: stk) with
                  | none =>
                      simp only [he] at hrec ⊢
                      obtain ⟨t', v', ht', hv', eR⟩ := hrec
                      refine ⟨t', v', by simp; omega, by simp only [List.length_cons] at hv' ⊢; omega, ?_⟩
                      have heq : sbUpd (sbUpd s1 rTok t') rVal v' = sbUpd (sbUpd s rTok t') rVal v' := by
                        funext r; dsimp only [s1, sbUpd]; by_cases h1 : r = rVal; · subst h1; simp
                        by_cases h2 : r = rTok; · subst h2; simp [h1]
                        simp [h1, h2]
                      rw [heq] at eR
                      exact sb_weaken (sb_loop_step hb1 eR) (by simp; omega)
                  | some stk' =>
                      simp only [he] at hrec ⊢
                      obtain ⟨hsk, eR⟩ := hrec
                      refine ⟨by simp only [List.length_cons] at hsk ⊢; omega, ?_⟩
                      have heq : sbUpd (sbUpd (sbUpd s1 rTok []) rVal stk') rFlag [true] =
                          sbUpd (sbUpd (sbUpd s rTok []) rVal stk') rFlag [true] := by
                        funext r; dsimp only [s1, sbUpd]; by_cases h1 : r = rFlag; · subst h1; simp
                        by_cases h2 : r = rVal; · subst h2; simp [h1]
                        by_cases h3 : r = rTok; · subst h3; simp [h1, h2]
                        simp [h1, h2, h3]
                      rw [heq] at eR
                      exact sb_weaken (sb_loop_step hb1 eR) (by simp; omega)
        · -- (true, true): invalid opcode
          simp only [evalRpn0]
          refine ⟨flatToks0 ts, stk, by simp [flatToks0_length], by simp, ?_⟩
          have heq : sbUpd (sbUpd s rTok (flatToks0 ts)) rVal stk = sbUpd s rTok (flatToks0 ts) := by
            funext r; dsimp only [sbUpd]; by_cases h1 : r = rVal; · subst h1; simp [h23.symm, hv]
            by_cases h2 : r = rTok; · subst h2; simp [h1]
            simp [h1, h2]
          rw [heq]
          exact sb_weaken (sb_loop_exit (sb_ifPop_true ht (sb_ifPop_true (sbUpd_self _ _ _)
            (by rw [sbUpd_override]; exact sb_ret 0 _)))) (by simp)
  have eLex := hLex (st rIn).length (st rIn) [] st rfl rfl (by simpa [flatToks0] using htok) hflg
  cases hl : lex0Body (st rIn) with
  | none =>
      simp only [evalFormula0Body, hl, Bool.false_eq_true, ↓reduceIte] at eLex ⊢
      obtain ⟨u', t', hu', ht', eL⟩ := eLex
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at ht'
      let s1 := sbUpd (sbUpd st rIn u') rTok t'
      have hpop : s1 rFlag = [] := by dsimp only [s1]; rw [sbUpd_ne _ h24.symm, sbUpd_ne _ h14.symm, hflg]
      have eC := hClr s1 u' t' [] (by dsimp only [s1]; rw [sbUpd_ne _ h12, sbUpd_self])
        (sbUpd_self _ _ _) (by dsimp only [s1]; rw [sbUpd_ne _ h23.symm, sbUpd_ne _ h13.symm, hval])
      have hfin : sbUpd (sbUpd (sbUpd s1 rIn []) rTok []) rVal [] =
          sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal []) rFlag [] := by
        funext r; dsimp only [s1, sbUpd]
        by_cases h1 : r = rFlag; · subst h1; simp [h34.symm, h24.symm, h14.symm, hflg]
        by_cases h2 : r = rVal; · subst h2; simp [h1]
        by_cases h3 : r = rTok; · subst h3; simp [h1, h2]
        by_cases h4 : r = rIn; · subst h4; simp [h1, h2, h3]
        simp [h1, h2, h3, h4]
      rw [hfin] at eC
      exact sb_weaken (sb_seq1 eL (sb_ifPop_empty hpop (sb_seq1 eC (sb_ret (0 : Fin 2) _)))) (by simp; omega)
  | some ts =>
      simp only [evalFormula0Body, hl, List.append_nil] at eLex ⊢
      obtain ⟨htlen, eL⟩ := eLex
      let s1 := sbUpd (sbUpd (sbUpd st rIn []) rTok (flatToks0 ts.reverse)) rFlag [true]
      have hpop1 : s1 rFlag = true :: [] := sbUpd_self _ _ _
      let s2 := sbUpd s1 rFlag []
      have eRpn := hRpn ts.reverse [] s2
        (by dsimp only [s2, s1]; rw [sbUpd_ne _ h24, sbUpd_ne _ h24, sbUpd_self])
        (by dsimp only [s2, s1]; rw [sbUpd_ne _ h34, sbUpd_ne _ h34, sbUpd_ne _ h23.symm, sbUpd_ne _ h13.symm, hval])
        (sbUpd_self _ _ _)
      have hts_rev : ts.reverse.length = ts.length := List.length_reverse
      cases hrpn : evalRpn0 ts.reverse [] with
      | none =>
          simp only [hrpn, beq_iff_eq, reduceCtorEq, ↓reduceIte] at eRpn ⊢
          obtain ⟨t', v', ht', hv', eR⟩ := eRpn
          simp only [hts_rev, List.length_nil, Nat.add_zero] at ht' hv' eR
          let s3 := sbUpd (sbUpd s2 rTok t') rVal v'
          have hpop2 : s3 rFlag = [] := by
            dsimp only [s3, s2]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h24.symm, sbUpd_self]
          have eC := hClr s3 [] t' v'
            (by dsimp only [s3, s2, s1]; rw [sbUpd_ne _ h13, sbUpd_ne _ h12, sbUpd_ne _ h14, sbUpd_ne _ h14,
              sbUpd_ne _ h12, sbUpd_self])
            (by dsimp only [s3]; rw [sbUpd_ne _ h23, sbUpd_self]) (sbUpd_self _ _ _)
          have hfin : sbUpd (sbUpd (sbUpd s3 rIn []) rTok []) rVal [] =
              sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal []) rFlag [] := by
            funext r; dsimp only [s3, s2, s1, sbUpd]
            by_cases h1 : r = rFlag; · subst h1; simp [h34.symm, h24.symm, h14.symm]
            by_cases h2 : r = rVal; · subst h2; simp [h1]
            by_cases h3 : r = rTok; · subst h3; simp [h1, h2]
            by_cases h4 : r = rIn; · subst h4; simp [h1, h2, h3]
            simp [h1, h2, h3, h4]
          rw [hfin] at eC
          exact sb_weaken (sb_seq1 eL (sb_ifPop_true hpop1
            (sb_seq1 eR (sb_ifPop_empty hpop2 (sb_seq1 eC (sb_ret (0 : Fin 2) _)))))) (by simp; omega)
      | some stk' =>
          simp only [hrpn] at eRpn ⊢
          obtain ⟨hsk, eR⟩ := eRpn
          simp only [hts_rev, List.length_nil, Nat.add_zero] at hsk eR
          let s3 := sbUpd (sbUpd (sbUpd s2 rTok []) rVal stk') rFlag [true]
          have hpop2 : s3 rFlag = true :: [] := sbUpd_self _ _ _
          let s4 := sbUpd s3 rFlag []
          have hs4_eq : s4 = sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal stk') rFlag [] := by
            funext r; dsimp only [s4, s3, s2, s1, sbUpd]
            by_cases h1 : r = rFlag; · subst h1; simp
            by_cases h2 : r = rVal; · subst h2; simp [h1]
            by_cases h3 : r = rTok; · subst h3; simp [h1, h2]
            by_cases h4 : r = rIn; · subst h4; simp [h1, h2, h3]
            simp [h1, h2, h3, h4]
          have hfin_upd : ∀ w : Word,
              sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal w) rFlag []) rVal [] =
              sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal []) rFlag [] := fun w => by
            funext r; dsimp only [sbUpd]
            by_cases h1 : r = rFlag; · subst h1; simp [h34.symm]
            by_cases h2 : r = rVal; · subst h2; simp [h1]
            simp [h1, h2]
          let checkVal : StackBlock k 2 :=
            sbIfPop rVal (sbRet 0) (sbSeq1 (sbClear k rVal) (sbRet 0))
              (sbIfPop rVal (sbRet 1) (sbSeq1 (sbClear k rVal) (sbRet 0)) (sbSeq1 (sbClear k rVal) (sbRet 0)))
          cases stk' with
          | nil =>
              simp only [beq_iff_eq, Option.some.injEq, reduceCtorEq, ↓reduceIte]
              have hpopV : s4 rVal = [] := by rw [hs4_eq, sbUpd_ne _ h34, sbUpd_self]
              have eChk : SB checkVal s4 0 (sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal []) rFlag []) 2 := by
                rw [← hs4_eq]; exact sb_ifPop_empty hpopV (sb_ret (0 : Fin 2) s4)
              exact sb_weaken (sb_seq1 eL (sb_ifPop_true hpop1 (sb_seq1 eR (sb_ifPop_true hpop2 eChk))))
                (by omega)
          | cons b0 tl =>
              have hpopV : s4 rVal = b0 :: tl := by rw [hs4_eq, sbUpd_ne _ h34, sbUpd_self]
              cases b0
              · simp only [beq_iff_eq, Option.some.injEq, List.cons.injEq, Bool.false_eq_true, false_and, ↓reduceIte]
                have eC := sb_clear rVal (sbUpd s4 rVal tl)
                have htlEq : sbUpd s4 rVal tl =
                    sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal tl) rFlag [] := by
                  rw [hs4_eq, sbUpd_comm _ h34, sbUpd_override, sbUpd_comm _ h34.symm]
                rw [sbUpd_self, htlEq, hfin_upd] at eC
                have eChk : SB checkVal s4 0 (sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal []) rFlag [])
                    (1 + (2 * tl.length + 2 + 1)) :=
                  sb_ifPop_false hpopV (sb_seq1 (by rw [htlEq]; exact eC) (sb_ret (0 : Fin 2) _))
                exact sb_weaken (sb_seq1 eL (sb_ifPop_true hpop1 (sb_seq1 eR (sb_ifPop_true hpop2 eChk))))
                  (by simp at hsk; omega)
              · cases tl with
                | nil =>
                    simp only [beq_self_eq_true, ↓reduceIte]
                    have eChk : SB checkVal s4 1
                        (sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal []) rFlag []) 3 := by
                      have h1 : SB checkVal s4 1 (sbUpd s4 rVal []) 3 :=
                        sb_ifPop_true hpopV (sb_ifPop_empty (sbUpd_self _ _ _) (sb_ret (1 : Fin 2) _))
                      rw [show sbUpd s4 rVal [] = sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal []) rFlag [] by
                        rw [hs4_eq, sbUpd_comm _ h34, sbUpd_override, sbUpd_comm _ h34.symm]] at h1
                      exact h1
                    exact sb_weaken (sb_seq1 eL (sb_ifPop_true hpop1 (sb_seq1 eR (sb_ifPop_true hpop2 eChk))))
                      (by omega)
                | cons b1 tl2 =>
                    simp only [beq_iff_eq, Option.some.injEq, List.cons.injEq, List.cons_ne_nil, and_false, ↓reduceIte]
                    have eC := sb_clear rVal (sbUpd (sbUpd s4 rVal (b1 :: tl2)) rVal tl2)
                    have htl2Eq : sbUpd (sbUpd s4 rVal (b1 :: tl2)) rVal tl2 =
                        sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal tl2) rFlag [] := by
                      rw [sbUpd_override, hs4_eq, sbUpd_comm _ h34, sbUpd_override, sbUpd_comm _ h34.symm]
                    rw [sbUpd_self, htl2Eq, hfin_upd] at eC
                    cases b1
                    · have eChk : SB checkVal s4 0 (sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal []) rFlag [])
                          (1 + (1 + (2 * tl2.length + 2 + 1))) :=
                        sb_ifPop_true hpopV (sb_ifPop_false (sbUpd_self _ _ _)
                          (sb_seq1 (by rw [htl2Eq]; exact eC) (sb_ret (0 : Fin 2) _)))
                      exact sb_weaken (sb_seq1 eL (sb_ifPop_true hpop1 (sb_seq1 eR (sb_ifPop_true hpop2 eChk))))
                        (by simp at hsk; omega)
                    · have eChk : SB checkVal s4 0 (sbUpd (sbUpd (sbUpd (sbUpd st rIn []) rTok []) rVal []) rFlag [])
                          (1 + (1 + (2 * tl2.length + 2 + 1))) :=
                        sb_ifPop_true hpopV (sb_ifPop_true (sbUpd_self _ _ _)
                          (sb_seq1 (by rw [htl2Eq]; exact eC) (sb_ret (0 : Fin 2) _)))
                      exact sb_weaken (sb_seq1 eL (sb_ifPop_true hpop1 (sb_seq1 eR (sb_ifPop_true hpop2 eChk))))
                        (by simp at hsk; omega)

/-! ## Section 4: Raw-Packet Lookup, Formula Evaluation, and Downward Self-Reduction -/

/-- Soundness of `unpackPairProof`: recovering the exact `pairProof a b` word. -/
theorem unpackPairProof_sound {z a b : Word} (h : unpackPairProof z = some (a, b)) :
    z = pairProof a b := by
  unfold unpackPairProof at h
  cases hp : SATCertificate.parseUnary z with
  | none => simp [hp] at h
  | some pr =>
      rcases pr with ⟨n, rest⟩
      simp only [hp, Bind.bind, Option.bind] at h
      split at h
      · rename_i hle
        cases h
        have hz := SATCertificate.parseUnary_sound hp
        have htake : (rest.take n).length = n := List.length_take_of_le hle
        simp only [pairProof, htake, List.append_assoc, List.take_append_drop]
        exact hz
      · cases h

/-! ### Raw Circuit-Packet Lookup (`bmRawPacketLookup`, `bmRawPacketEval`, `sbRawPacketLookup`) -/

/-- Skip `j` unary-length-prefixed entries from raw packet tail `xs`. -/
def bmRawPacketSkip : Nat → Word → Option Word
  | 0, xs => some xs
  | j + 1, xs =>
      match SATCertificate.parseUnary xs with
      | none => none
      | some (len, tail) =>
          if len ≤ tail.length then bmRawPacketSkip j (tail.drop len) else none

/-- Extract the `idx`-th unary-length-prefixed circuit encoding from raw packet `pkt`
after its unary entry-count header. -/
def bmRawPacketLookup (pkt : Word) (idx : Nat) : Option Word :=
  match SATCertificate.parseUnary pkt with
  | none => none
  | some (_, tail) =>
      match bmRawPacketSkip idx tail with
      | none => none
      | some rest =>
          match SATCertificate.parseUnary rest with
          | none => none
          | some (len, after) =>
              if len ≤ after.length then some (after.take len) else none

/-- Evaluate the `|w|`-th circuit stored in raw packet `pkt` on input word `w`, returning `false`
on lookup failure or malformed circuit encoding. -/
def bmRawPacketEval (pkt w : Word) : Bool :=
  match bmRawPacketLookup pkt w.length with
  | none => false
  | some cWord => evalPurePacket (bmTuple2 cWord w)

private theorem bmRawPacketSkip_length_le :
    ∀ (j : Nat) (xs rest : Word), bmRawPacketSkip j xs = some rest → rest.length ≤ xs.length := by
  intro j; induction j with
  | zero => intro xs rest hr; cases hr; exact le_rfl
  | succ j ih =>
      intro xs rest hr; simp only [bmRawPacketSkip] at hr
      cases hp : SATCertificate.parseUnary xs with
      | none => simp [hp] at hr
      | some pr =>
          rcases pr with ⟨len, tail⟩; simp only [hp] at hr; split at hr
          · have hlt : tail.length ≤ xs.length := by
              have := congrArg List.length (parseUnary_eq_append hp)
              simp [SATCertificate.unary] at this; omega
            have hd : (tail.drop len).length ≤ tail.length := by simp
            exact le_trans (ih _ _ hr) (le_trans hd hlt)
          · cases hr

/-- Every entry extracted by `bmRawPacketLookup` is no longer than the source packet. -/
theorem bmRawPacketLookup_length_le {pkt w : Word} {idx : Nat}
    (h : bmRawPacketLookup pkt idx = some w) : w.length ≤ pkt.length := by
  simp only [bmRawPacketLookup] at h
  cases hp1 : SATCertificate.parseUnary pkt with
  | none => simp [hp1] at h
  | some p1 =>
      rcases p1 with ⟨_, tail⟩; simp only [hp1] at h
      cases hs : bmRawPacketSkip idx tail with
      | none => simp [hs] at h
      | some rest =>
          simp only [hs] at h
          cases hp2 : SATCertificate.parseUnary rest with
          | none => simp [hp2] at h
          | some p2 =>
              rcases p2 with ⟨len, after⟩; simp only [hp2] at h; split at h
              · cases h
                have hpkt := congrArg List.length (parseUnary_eq_append hp1)
                have hrest := congrArg List.length (parseUnary_eq_append hp2)
                have hsk := bmRawPacketSkip_length_le idx tail rest hs
                simp [SATCertificate.unary] at hpkt hrest
                have htk : (after.take len).length ≤ after.length := by simp
                omega
              · cases h

private theorem bmRawPacketSkip_flatMap (Cs : List OracleCircuit.Circuit) :
    ∀ (idx : Nat) (hidx : idx < Cs.length),
      ∃ rest : Word,
        bmRawPacketSkip idx (Cs.flatMap fun C =>
          let w := OracleCircuit.encode C; OracleCircuit.unary w.length ++ w) =
          some (SATCertificate.unary (OracleCircuit.encode Cs[idx]).length ++
            OracleCircuit.encode Cs[idx] ++ rest) := by
  induction Cs with
  | nil => intro idx hidx; cases hidx
  | cons C tl ih =>
      intro idx hidx
      cases idx with
      | zero =>
          refine ⟨tl.flatMap (fun D => let w := OracleCircuit.encode D
            OracleCircuit.unary w.length ++ w), ?_⟩
          simp [bmRawPacketSkip, OracleCircuit.unary, SATCertificate.unary, List.append_assoc]
      | succ j =>
          have hj : j < tl.length := Nat.lt_of_succ_lt_succ hidx
          let w := OracleCircuit.encode C
          let tailEntries := tl.flatMap fun D =>
            let u := OracleCircuit.encode D; OracleCircuit.unary u.length ++ u
          have hflat : ((C :: tl).flatMap fun D =>
              let u := OracleCircuit.encode D; OracleCircuit.unary u.length ++ u) =
              SATCertificate.unary w.length ++ (w ++ tailEntries) := by
            simp [w, tailEntries, OracleCircuit.unary, SATCertificate.unary, List.append_assoc]
          rw [hflat]
          simp only [bmRawPacketSkip, SATCertificate.parseUnary_append]
          have hle : w.length ≤ (w ++ tailEntries).length := by simp
          simp only [hle, ↓reduceIte, List.drop_left]
          exact ih j hj

/-- Looking up index `idx < Cs.length` in `encodeCircuitPacket Cs` recovers `OracleCircuit.encode Cs[idx]`. -/
theorem bmRawPacketLookup_encodeCircuitPacket (Cs : List OracleCircuit.Circuit)
    {idx : Nat} (hidx : idx < Cs.length) :
    bmRawPacketLookup (ConstructiveKarpLipton.encodeCircuitPacket Cs) idx =
      some (OracleCircuit.encode Cs[idx]) := by
  unfold bmRawPacketLookup ConstructiveKarpLipton.encodeCircuitPacket
  have hu : OracleCircuit.unary Cs.length = SATCertificate.unary Cs.length := rfl
  rw [hu, SATCertificate.parseUnary_append]
  dsimp only
  obtain ⟨rest, hskip⟩ := bmRawPacketSkip_flatMap Cs idx hidx
  rw [hskip]; dsimp only
  rw [List.append_assoc, SATCertificate.parseUnary_append]
  dsimp only
  have hle : (OracleCircuit.encode Cs[idx]).length ≤ (OracleCircuit.encode Cs[idx] ++ rest).length := by
    simp
  simp only [hle, ↓reduceIte, List.take_left]

/-- On `encodeCircuitPacket Cs`, `bmRawPacketEval` evaluates the well-formed `|w|`-th circuit on `w`. -/
theorem bmRawPacketEval_encodeCircuitPacket (Cs : List OracleCircuit.Circuit) (w : Word)
    (hidx : w.length < Cs.length) (hwf : Cs[w.length].WellFormed) :
    bmRawPacketEval (ConstructiveKarpLipton.encodeCircuitPacket Cs) w =
      ConstructiveKarpLipton.evalPure Cs[w.length] w := by
  simp only [bmRawPacketEval, bmRawPacketLookup_encodeCircuitPacket Cs hidx,
    evalPurePacket_bmTuple2, hwf, ↓reduceIte]

private def sbClear5 (k : Nat) (r1 r2 r3 r4 r5 : Fin k) : StackBlock k 1 :=
  sbSeq1 (sbClear k r1) (sbSeq1 (sbClear k r2)
    (sbSeq1 (sbClear k r3) (sbSeq1 (sbClear k r4) (sbClear k r5))))

private theorem sb_clear5 {k : Nat} {r1 r2 r3 r4 r5 : Fin k}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4) (h15 : r1 ≠ r5)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h25 : r2 ≠ r5)
    (h34 : r3 ≠ r4) (h35 : r3 ≠ r5) (h45 : r4 ≠ r5)
    (s : SBState k) {M : Nat}
    (hm1 : (s r1).length ≤ M) (hm2 : (s r2).length ≤ M) (hm3 : (s r3).length ≤ M)
    (hm4 : (s r4).length ≤ M) (hm5 : (s r5).length ≤ M) :
    SB (sbClear5 k r1 r2 r3 r4 r5) s 0
      (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd s r1 []) r2 []) r3 []) r4 []) r5 [])
      (10 * M + 15) := by
  have e1 := sb_clear r1 s
  let s1 := sbUpd s r1 []
  have e2 := sb_clear r2 s1
  rw [show s1 r2 = s r2 by dsimp only [s1]; rw [sbUpd_ne _ h12.symm]] at e2
  let s2 := sbUpd s1 r2 []
  have e3 := sb_clear r3 s2
  rw [show s2 r3 = s r3 by dsimp only [s2, s1]; rw [sbUpd_ne _ h23.symm, sbUpd_ne _ h13.symm]] at e3
  let s3 := sbUpd s2 r3 []
  have e4 := sb_clear r4 s3
  rw [show s3 r4 = s r4 by
    dsimp only [s3, s2, s1]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h24.symm, sbUpd_ne _ h14.symm]] at e4
  let s4 := sbUpd s3 r4 []
  have e5 := sb_clear r5 s4
  rw [show s4 r5 = s r5 by
    dsimp only [s4, s3, s2, s1]
    rw [sbUpd_ne _ h45.symm, sbUpd_ne _ h35.symm, sbUpd_ne _ h25.symm, sbUpd_ne _ h15.symm]] at e5
  exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 e5)))) (by omega)

/-- Linear-time `StackBlock` raw circuit-packet lookup computing `bmRawPacketLookup (st rPkt) |st rIdx|`.
Exits `1` with `rOut = w` on `some w`, or exits `0` with `rOut = []` on `none`, always clearing
`rPkt`, `rIdx`, `rTmp`, and `rErr` to `[]` and preserving all other registers. -/
def sbRawPacketLookup (k : Nat) (rPkt rIdx rOut rTmp rErr : Fin k) : StackBlock k 2 :=
  let failClear : StackBlock k 2 := sbSeq1 (sbClear5 k rPkt rIdx rOut rTmp rErr) (sbRet 0)
  let dropLen : StackBlock k 1 :=
    .loop (sbIfPop rTmp (sbRet 0)
      (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0)) (sbRet 1) (sbRet 1))
      (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0)) (sbRet 1) (sbRet 1)))
  let skipOne : StackBlock k 2 :=
    sbSeq2 (sbParseUnary k rPkt rTmp rErr)
      (sbSeq1 dropLen (sbIfPop rErr (sbRet 1)
        (sbSeq1 (.push rErr true) (sbRet 0)) (sbSeq1 (.push rErr true) (sbRet 0))))
      (sbSeq1 (.push rErr true) (sbRet 0))
  let skipLoop : StackBlock k 1 :=
    .loop (sbIfPop rIdx (sbRet 0) skipOne skipOne)
  let copyLen : StackBlock k 1 :=
    .loop (sbIfPop rOut (sbRet 0)
      (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0))
        (sbSeq1 (.push rTmp false) (sbRet 1)) (sbSeq1 (.push rTmp true) (sbRet 1)))
      (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0))
        (sbSeq1 (.push rTmp false) (sbRet 1)) (sbSeq1 (.push rTmp true) (sbRet 1))))
  let readTarget : StackBlock k 2 :=
    sbSeq2 (sbParseUnary k rPkt rOut rErr)
      (sbSeq1 copyLen (sbIfPop rErr
        (sbSeq1 (sbClear k rPkt) (sbSeq1 (sbRevInto k rTmp rOut) (sbRet 1)))
        failClear failClear))
      failClear
  sbSeq2 (sbParseUnary k rPkt rTmp rErr)
    (sbSeq1 (sbClear k rTmp)
      (sbSeq1 skipLoop (sbIfPop rErr readTarget failClear failClear)))
    failClear

/-- Linear-time deterministic specification for `sbRawPacketLookup`. -/
theorem sb_rawPacketLookup {k : Nat} {rPkt rIdx rOut rTmp rErr : Fin k}
    (h12 : rPkt ≠ rIdx) (h13 : rPkt ≠ rOut) (h14 : rPkt ≠ rTmp) (h15 : rPkt ≠ rErr)
    (h23 : rIdx ≠ rOut) (h24 : rIdx ≠ rTmp) (h25 : rIdx ≠ rErr)
    (h34 : rOut ≠ rTmp) (h35 : rOut ≠ rErr) (h45 : rTmp ≠ rErr)
    (st : SBState k) (hout : st rOut = []) (htmp : st rTmp = []) (herr : st rErr = []) :
    let clearSt := sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st rPkt []) rIdx []) rOut []) rTmp []) rErr []
    match bmRawPacketLookup (st rPkt) (st rIdx).length with
    | none =>
        SB (sbRawPacketLookup k rPkt rIdx rOut rTmp rErr) st 0 clearSt
          (150 * (st rPkt).length + 200 * (st rIdx).length + 300)
    | some w =>
        SB (sbRawPacketLookup k rPkt rIdx rOut rTmp rErr) st 1
          (sbUpd clearSt rOut w)
          (150 * (st rPkt).length + 200 * (st rIdx).length + 300) := by
  intro clearSt
  let failClear : StackBlock k 2 := sbSeq1 (sbClear5 k rPkt rIdx rOut rTmp rErr) (sbRet 0)
  let dropLen : StackBlock k 1 :=
    .loop (sbIfPop rTmp (sbRet 0)
      (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0)) (sbRet 1) (sbRet 1))
      (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0)) (sbRet 1) (sbRet 1)))
  let skipOne : StackBlock k 2 :=
    sbSeq2 (sbParseUnary k rPkt rTmp rErr)
      (sbSeq1 dropLen (sbIfPop rErr (sbRet 1)
        (sbSeq1 (.push rErr true) (sbRet 0)) (sbSeq1 (.push rErr true) (sbRet 0))))
      (sbSeq1 (.push rErr true) (sbRet 0))
  let skipLoop : StackBlock k 1 :=
    .loop (sbIfPop rIdx (sbRet 0) skipOne skipOne)
  let copyLen : StackBlock k 1 :=
    .loop (sbIfPop rOut (sbRet 0)
      (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0))
        (sbSeq1 (.push rTmp false) (sbRet 1)) (sbSeq1 (.push rTmp true) (sbRet 1)))
      (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0))
        (sbSeq1 (.push rTmp false) (sbRet 1)) (sbSeq1 (.push rTmp true) (sbRet 1))))
  let readTarget : StackBlock k 2 :=
    sbSeq2 (sbParseUnary k rPkt rOut rErr)
      (sbSeq1 copyLen (sbIfPop rErr
        (sbSeq1 (sbClear k rPkt) (sbSeq1 (sbRevInto k rTmp rOut) (sbRet 1)))
        failClear failClear))
      failClear
  have hclearEq : ∀ s : SBState k,
      (∀ r, r ≠ rPkt → r ≠ rIdx → r ≠ rOut → r ≠ rTmp → r ≠ rErr → s r = st r) →
      sbUpd (sbUpd (sbUpd (sbUpd (sbUpd s rPkt []) rIdx []) rOut []) rTmp []) rErr [] = clearSt := by
    intro s hs; funext r; dsimp only [clearSt, sbUpd]
    by_cases h5 : r = rErr; · subst h5; simp
    by_cases h4 : r = rTmp; · subst h4; simp [h5]
    by_cases h3 : r = rOut; · subst h3; simp [h5, h4]
    by_cases h2 : r = rIdx; · subst h2; simp [h5, h4, h3]
    by_cases h1 : r = rPkt; · subst h1; simp [h5, h4, h3, h2]
    simp [h5, h4, h3, h2, h1, hs r h1 h2 h3 h4 h5]
  have eFail : ∀ (s : SBState k) (M : Nat),
      (∀ r, r ≠ rPkt → r ≠ rIdx → r ≠ rOut → r ≠ rTmp → r ≠ rErr → s r = st r) →
      (s rPkt).length ≤ M → (s rIdx).length ≤ M → (s rOut).length ≤ M →
      (s rTmp).length ≤ M → (s rErr).length ≤ M →
      SB failClear s 0 clearSt (10 * M + 16) := by
    intro s M hs hm1 hm2 hm3 hm4 hm5
    have ec := sb_clear5 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 s hm1 hm2 hm3 hm4 hm5
    rw [hclearEq s hs] at ec
    exact sb_weaken (sb_seq1 ec (sb_ret (0 : Fin 2) clearSt)) (by omega)
  -- Helper for `dropLen`.
  have hDrop : ∀ (len : Nat) (xs : Word) (s : SBState k),
      s rTmp = List.replicate len true → s rPkt = xs → s rErr = [] →
      if len ≤ xs.length then
        SB dropLen s 0 (sbUpd (sbUpd s rTmp []) rPkt (xs.drop len)) (3 * len + 2)
      else
        ∃ s' eTl, SB dropLen s 0 s' (3 * xs.length + 5) ∧ s' rErr = true :: eTl ∧
          ∀ r, r ≠ rPkt → r ≠ rTmp → r ≠ rErr → s' r = s r := by
    intro len; induction len with
    | zero =>
        intro xs s ht hp _
        simp only [Nat.zero_le, ↓reduceIte, List.drop_zero]
        have heq : sbUpd (sbUpd s rTmp []) rPkt xs = s := by
          funext r; dsimp only [sbUpd]
          by_cases h1 : r = rPkt; · subst h1; simp [hp]
          by_cases h2 : r = rTmp; · subst h2; simp [h1, ht]
          simp [h1, h2]
        rw [heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty ht (sb_ret (0 : Fin 2) s))) (by omega)
    | succ len ih =>
        intro xs s ht hp he
        have ht' : s rTmp = true :: List.replicate len true := by
          simpa [List.replicate_succ] using ht
        cases xs with
        | nil =>
            rw [ite_eq_right_iff.mpr (by simp)]
            let s1 := sbUpd s rTmp (List.replicate len true)
            have hp1 : s1 rPkt = [] := by dsimp only [s1]; rw [sbUpd_ne _ h14, hp]
            have he1 : s1 rErr = [] := by dsimp only [s1]; rw [sbUpd_ne _ h45.symm, he]
            have ep := sb_push rErr true s1
            rw [he1] at ep
            refine ⟨sbUpd s1 rErr [true], [],
              sb_weaken (sb_loop_exit (sb_ifPop_true ht' (sb_ifPop_empty hp1
                (sb_seq1 ep (sb_ret (0 : Fin 2) _))))) (by omega),
              sbUpd_self _ _ _,
              fun r h1 h2 h3 => by dsimp only [s1]; rw [sbUpd_ne _ h3, sbUpd_ne _ h2]⟩
        | cons b tl =>
            let s1 := sbUpd (sbUpd s rTmp (List.replicate len true)) rPkt tl
            have hstep : SB (sbIfPop rTmp (sbRet (0 : Fin 2))
                (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0)) (sbRet 1) (sbRet 1))
                (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0)) (sbRet 1) (sbRet 1)))
                s 1 s1 3 := by
              have hp1 : (sbUpd s rTmp (List.replicate len true)) rPkt = b :: tl := by
                rw [sbUpd_ne _ h14, hp]
              cases b
              · exact sb_ifPop_true ht' (sb_ifPop_false hp1 (sb_ret (1 : Fin 2) s1))
              · exact sb_ifPop_true ht' (sb_ifPop_true hp1 (sb_ret (1 : Fin 2) s1))
            have hrec := ih tl s1 (by dsimp only [s1]; rw [sbUpd_ne _ h14.symm, sbUpd_self])
              (sbUpd_self _ _ _) (by dsimp only [s1]; rw [sbUpd_ne _ h15.symm, sbUpd_ne _ h45.symm, he])
            by_cases hle : len ≤ tl.length
            · have hle' : len + 1 ≤ (b :: tl).length := by simp; omega
              simp only [hle, hle', ↓reduceIte, List.drop_succ_cons] at hrec ⊢
              have heq : sbUpd (sbUpd s1 rTmp []) rPkt (tl.drop len) =
                  sbUpd (sbUpd s rTmp []) rPkt (tl.drop len) := by
                funext r; dsimp only [s1, sbUpd]
                by_cases h1 : r = rPkt; · subst h1; simp
                by_cases h2 : r = rTmp; · subst h2; simp [h1]
                simp [h1, h2]
              rw [heq] at hrec
              exact sb_weaken (sb_loop_step hstep hrec) (by omega)
            · have hle' : ¬(len + 1 ≤ (b :: tl).length) := by simp; omega
              simp only [hle, hle', ↓reduceIte] at hrec ⊢
              obtain ⟨s', eTl, hs', he', hpr'⟩ := hrec
              refine ⟨s', eTl, sb_weaken (sb_loop_step hstep hs') (by simp; omega), he',
                fun r h1 h2 h3 => by
                  rw [hpr' r h1 h2 h3]; dsimp only [s1]; rw [sbUpd_ne _ h1, sbUpd_ne _ h2]⟩
  -- Helper for `skipLoop`.
  have hSkip : ∀ (idxW xs : Word) (s : SBState k),
      s rIdx = idxW → s rPkt = xs → s rTmp = [] → s rErr = [] →
      match bmRawPacketSkip idxW.length xs with
      | some rest =>
          SB skipLoop s 0 (sbUpd (sbUpd s rIdx []) rPkt rest) (9 * xs.length + 14 * idxW.length + 3)
      | none =>
          ∃ s' eTl, SB skipLoop s 0 s' (9 * xs.length + 14 * idxW.length + 15) ∧ s' rErr = true :: eTl ∧
            ∀ r, r ≠ rPkt → r ≠ rIdx → r ≠ rTmp → r ≠ rErr → s' r = s r := by
    intro idxW; induction idxW with
    | nil =>
        intro xs s hi hp _ _
        simp only [List.length_nil, bmRawPacketSkip]
        have heq : sbUpd (sbUpd s rIdx []) rPkt xs = s := by
          funext r; dsimp only [sbUpd]
          by_cases h1 : r = rPkt; · subst h1; simp [hp]
          by_cases h2 : r = rIdx; · subst h2; simp [h1, hi]
          simp [h1, h2]
        rw [heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hi (sb_ret (0 : Fin 2) s))) (by omega)
    | cons b idxTl ih =>
        intro xs s hi hp ht he
        simp only [List.length_cons, bmRawPacketSkip]
        let s1 := sbUpd s rIdx idxTl
        have hs1p : s1 rPkt = xs := by dsimp only [s1]; rw [sbUpd_ne _ h12, hp]
        have hs1t : s1 rTmp = [] := by dsimp only [s1]; rw [sbUpd_ne _ h24.symm, ht]
        have hs1e : s1 rErr = [] := by dsimp only [s1]; rw [sbUpd_ne _ h25.symm, he]
        have hpopIdx : ∀ {q : Fin 2} {sEnd : SBState k} {bd : Nat},
            SB skipOne s1 q sEnd bd →
            SB (sbIfPop rIdx (sbRet 0) skipOne skipOne) s q sEnd (bd + 1) := fun hso => by
          cases b
          · exact sb_weaken (sb_ifPop_false hi hso) (by omega)
          · exact sb_weaken (sb_ifPop_true hi hso) (by omega)
        cases hpu : SATCertificate.parseUnary xs with
        | none =>
            obtain ⟨s2, ep, hpr2⟩ := sb_parseUnary_none h14 h15 h45 s1 (by rw [hs1p]; exact hpu) hs1e
            rw [hs1p] at ep
            have ePush := sb_push rErr true s2
            have eOne : SB skipOne s1 0 (sbUpd s2 rErr (true :: s2 rErr)) (4 * xs.length + 7) :=
              sb_weaken (sb_seq2_1 ep (sb_seq1 ePush (sb_ret (0 : Fin 2) _))) (by omega)
            refine ⟨sbUpd s2 rErr (true :: s2 rErr), s2 rErr,
              sb_weaken (sb_loop_exit (hpopIdx eOne)) (by omega), sbUpd_self _ _ _,
              fun r h1 h2 h3 h4 => by
                rw [sbUpd_ne _ h4, hpr2 r h1 h3 h4]; dsimp only [s1]; rw [sbUpd_ne _ h2]⟩
        | some pr =>
            rcases pr with ⟨len, tail⟩
            have hxs := parseUnary_eq_append hpu
            have hlen_xs : xs.length = len + 1 + tail.length := by
              have := congrArg List.length hxs; simp [SATCertificate.unary] at this; omega
            have ep := sb_parseUnary_some h14 h15 h45 s1 (by rw [hs1p]; exact hxs) hs1e
            rw [hs1t, List.append_nil] at ep
            let s2 := sbUpd (sbUpd s1 rPkt tail) rTmp (List.replicate len true)
            have hD := hDrop len tail s2 (sbUpd_self _ _ _)
              (by dsimp only [s2]; rw [sbUpd_ne _ h14, sbUpd_self])
              (by dsimp only [s2]; rw [sbUpd_ne _ h45.symm, sbUpd_ne _ h15.symm, hs1e])
            by_cases hle : len ≤ tail.length
            · simp only [hle, ↓reduceIte] at hD ⊢
              let s3 := sbUpd (sbUpd s2 rTmp []) rPkt (tail.drop len)
              have hs3e : s3 rErr = [] := by
                dsimp only [s3, s2]
                rw [sbUpd_ne _ h15.symm, sbUpd_ne _ h45.symm, sbUpd_ne _ h45.symm,
                  sbUpd_ne _ h15.symm, hs1e]
              have eOne : SB skipOne s1 1 s3 (7 * len + 9) :=
                sb_weaken (sb_seq2_0 ep (sb_seq1 hD (sb_ifPop_empty hs3e (sb_ret (1 : Fin 2) s3))))
                  (by omega)
              have hrec := ih (tail.drop len) s3
                (by dsimp only [s3, s2, s1]
                    rw [sbUpd_ne _ h12.symm, sbUpd_ne _ h24, sbUpd_ne _ h24, sbUpd_ne _ h12.symm,
                      sbUpd_self])
                (sbUpd_self _ _ _)
                (by dsimp only [s3]; rw [sbUpd_ne _ h14.symm, sbUpd_self])
                hs3e
              have hdropLen : (tail.drop len).length = tail.length - len := List.length_drop
              cases hbm : bmRawPacketSkip idxTl.length (tail.drop len) with
              | some rest =>
                  simp only [hbm] at hrec ⊢
                  have heq : sbUpd (sbUpd s3 rIdx []) rPkt rest = sbUpd (sbUpd s rIdx []) rPkt rest := by
                    funext r; dsimp only [s3, s2, s1, sbUpd]
                    by_cases h1 : r = rPkt; · subst h1; simp
                    by_cases h2 : r = rIdx; · subst h2; simp [h1]
                    by_cases h3 : r = rTmp; · subst h3; simp [h1, h2, ht]
                    simp [h1, h2, h3]
                  rw [heq] at hrec
                  exact sb_weaken (sb_loop_step (hpopIdx eOne) hrec) (by omega)
              | none =>
                  simp only [hbm] at hrec ⊢
                  obtain ⟨s', eTl, hs', he', hpr'⟩ := hrec
                  refine ⟨s', eTl, sb_weaken (sb_loop_step (hpopIdx eOne) hs') (by omega), he',
                    fun r h1 h2 h3 h4 => by
                      rw [hpr' r h1 h2 h3 h4]
                      dsimp only [s3, s2, s1]
                      rw [sbUpd_ne _ h1, sbUpd_ne _ h3, sbUpd_ne _ h3, sbUpd_ne _ h1, sbUpd_ne _ h2]⟩
            · simp only [hle, ↓reduceIte] at hD ⊢
              obtain ⟨s3, eTl, hs3, he3, hpr3⟩ := hD
              have ePush := sb_push rErr true (sbUpd s3 rErr eTl)
              rw [sbUpd_self] at ePush
              have eOne : SB skipOne s1 0 (sbUpd (sbUpd s3 rErr eTl) rErr (true :: eTl))
                  (4 * len + 3 * tail.length + 14) :=
                sb_weaken (sb_seq2_0 ep (sb_seq1 hs3 (sb_ifPop_true he3
                  (sb_seq1 ePush (sb_ret (0 : Fin 2) _))))) (by omega)
              refine ⟨sbUpd (sbUpd s3 rErr eTl) rErr (true :: eTl), eTl,
                sb_weaken (sb_loop_exit (hpopIdx eOne)) (by omega), sbUpd_self _ _ _,
                fun r h1 h2 h3 h4 => by
                  rw [sbUpd_ne _ h4, sbUpd_ne _ h4, hpr3 r h1 h3 h4]
                  dsimp only [s2, s1]; rw [sbUpd_ne _ h3, sbUpd_ne _ h1, sbUpd_ne _ h2]⟩
  -- Helper for `copyLen`.
  have hCopy : ∀ (len : Nat) (xs acc : Word) (s : SBState k),
      s rOut = List.replicate len true → s rPkt = xs → s rTmp = acc → s rErr = [] →
      if len ≤ xs.length then
        SB copyLen s 0 (sbUpd (sbUpd (sbUpd s rOut []) rPkt (xs.drop len)) rTmp ((xs.take len).reverse ++ acc))
          (4 * len + 2)
      else
        ∃ s' eTl, SB copyLen s 0 s' (4 * xs.length + 5) ∧ s' rErr = true :: eTl ∧
          ∀ r, r ≠ rPkt → r ≠ rOut → r ≠ rTmp → r ≠ rErr → s' r = s r := by
    intro len; induction len with
    | zero =>
        intro xs acc s ho hp ht _
        simp only [Nat.zero_le, ↓reduceIte, List.drop_zero, List.take_zero, List.reverse_nil,
          List.nil_append]
        have heq : sbUpd (sbUpd (sbUpd s rOut []) rPkt xs) rTmp acc = s := by
          funext r; dsimp only [sbUpd]
          by_cases h1 : r = rTmp; · subst h1; simp [ht]
          by_cases h2 : r = rPkt; · subst h2; simp [h1, hp]
          by_cases h3 : r = rOut; · subst h3; simp [h1, h2, ho]
          simp [h1, h2, h3]
        rw [heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty ho (sb_ret (0 : Fin 2) s))) (by omega)
    | succ len ih =>
        intro xs acc s ho hp ht he
        have ho' : s rOut = true :: List.replicate len true := by
          simpa [List.replicate_succ] using ho
        cases xs with
        | nil =>
            rw [ite_eq_right_iff.mpr (by simp)]
            let s1 := sbUpd s rOut (List.replicate len true)
            have hp1 : s1 rPkt = [] := by dsimp only [s1]; rw [sbUpd_ne _ h13, hp]
            have he1 : s1 rErr = [] := by dsimp only [s1]; rw [sbUpd_ne _ h35.symm, he]
            have ep := sb_push rErr true s1
            rw [he1] at ep
            refine ⟨sbUpd s1 rErr [true], [],
              sb_weaken (sb_loop_exit (sb_ifPop_true ho' (sb_ifPop_empty hp1
                (sb_seq1 ep (sb_ret (0 : Fin 2) _))))) (by omega),
              sbUpd_self _ _ _,
              fun r _ h2 _ h4 => by dsimp only [s1]; rw [sbUpd_ne _ h4, sbUpd_ne _ h2]⟩
        | cons b tl =>
            let s1 := sbUpd (sbUpd s rOut (List.replicate len true)) rPkt tl
            let s2 := sbUpd s1 rTmp (b :: acc)
            have hstep : SB (sbIfPop rOut (sbRet (0 : Fin 2))
                (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0))
                  (sbSeq1 (.push rTmp false) (sbRet 1)) (sbSeq1 (.push rTmp true) (sbRet 1)))
                (sbIfPop rPkt (sbSeq1 (.push rErr true) (sbRet 0))
                  (sbSeq1 (.push rTmp false) (sbRet 1)) (sbSeq1 (.push rTmp true) (sbRet 1))))
                s 1 s2 4 := by
              have hp1 : (sbUpd s rOut (List.replicate len true)) rPkt = b :: tl := by
                rw [sbUpd_ne _ h13, hp]
              have ht1 : s1 rTmp = acc := by
                dsimp only [s1]; rw [sbUpd_ne _ h14.symm, sbUpd_ne _ h34.symm, ht]
              have ep := sb_push rTmp b s1
              rw [ht1] at ep
              cases b
              · exact sb_ifPop_true ho' (sb_ifPop_false hp1 (sb_seq1 ep (sb_ret (1 : Fin 2) s2)))
              · exact sb_ifPop_true ho' (sb_ifPop_true hp1 (sb_seq1 ep (sb_ret (1 : Fin 2) s2)))
            have hrec := ih tl (b :: acc) s2
              (by dsimp only [s2, s1]; rw [sbUpd_ne _ h34, sbUpd_ne _ h13.symm, sbUpd_self])
              (by dsimp only [s2, s1]; rw [sbUpd_ne _ h14, sbUpd_self])
              (sbUpd_self _ _ _)
              (by dsimp only [s2, s1]
                  rw [sbUpd_ne _ h45.symm, sbUpd_ne _ h15.symm, sbUpd_ne _ h35.symm, he])
            by_cases hle : len ≤ tl.length
            · have hle' : len + 1 ≤ (b :: tl).length := by simp; omega
              simp only [hle, hle', ↓reduceIte, List.drop_succ_cons, List.take_succ_cons] at hrec ⊢
              have heq : sbUpd (sbUpd (sbUpd s2 rOut []) rPkt (tl.drop len)) rTmp
                    ((tl.take len).reverse ++ (b :: acc)) =
                  sbUpd (sbUpd (sbUpd s rOut []) rPkt (tl.drop len)) rTmp
                    ((b :: tl.take len).reverse ++ acc) := by
                funext r; dsimp only [s2, s1, sbUpd]
                by_cases h1 : r = rTmp; · subst h1; simp [List.reverse_cons, List.append_assoc]
                by_cases h2 : r = rPkt; · subst h2; simp [h1]
                by_cases h3 : r = rOut; · subst h3; simp [h1, h2]
                simp [h1, h2, h3]
              rw [heq] at hrec
              exact sb_weaken (sb_loop_step hstep hrec) (by omega)
            · have hle' : ¬(len + 1 ≤ (b :: tl).length) := by simp; omega
              simp only [hle, hle', ↓reduceIte] at hrec ⊢
              obtain ⟨s', eTl, hs', he', hpr'⟩ := hrec
              refine ⟨s', eTl, sb_weaken (sb_loop_step hstep hs') (by simp; omega), he',
                fun r h1 h2 h3 h4 => by
                  rw [hpr' r h1 h2 h3 h4]; dsimp only [s2, s1]
                  rw [sbUpd_ne _ h3, sbUpd_ne _ h1, sbUpd_ne _ h2]⟩
  -- Assemble the full `sbRawPacketLookup` execution.
  simp only [bmRawPacketLookup]
  cases hpu0 : SATCertificate.parseUnary (st rPkt) with
  | none =>
      obtain ⟨s1, ep0, hpr0⟩ := sb_parseUnary_none h14 h15 h45 st hpu0 herr
      let M := 5 * (st rPkt).length + (st rIdx).length + 5
      have ef := eFail s1 M (fun r h1 h2 h3 h4 h5 => hpr0 r h1 h4 h5)
        (by have := sb_reg_len_le ep0 rPkt; omega)
        (by rw [hpr0 rIdx h12.symm h24 h25]; omega)
        (by rw [hpr0 rOut h13.symm h34 h35, hout]; simp)
        (by have := sb_reg_len_le ep0 rTmp; rw [htmp] at this; simp at this; omega)
        (by have := sb_reg_len_le ep0 rErr; rw [herr] at this; simp at this; omega)
      exact sb_weaken (sb_seq2_1 ep0 ef) (by omega)
  | some p0 =>
      rcases p0 with ⟨cnt, tail0⟩
      have hpkt0 := parseUnary_eq_append hpu0
      have hlen0 : (st rPkt).length = cnt + 1 + tail0.length := by
        have := congrArg List.length hpkt0; simp [SATCertificate.unary] at this; omega
      have ep0 := sb_parseUnary_some h14 h15 h45 st hpkt0 herr
      rw [htmp, List.append_nil] at ep0
      let s1 := sbUpd (sbUpd st rPkt tail0) rTmp (List.replicate cnt true)
      have eClrT := sb_clear rTmp s1
      rw [show s1 rTmp = List.replicate cnt true from sbUpd_self _ _ _, List.length_replicate] at eClrT
      have hs2_eq : sbUpd s1 rTmp [] = sbUpd st rPkt tail0 := by
        funext r; dsimp only [s1, sbUpd]
        by_cases h1 : r = rTmp; · subst h1; simp [h14.symm, htmp]
        simp [h1]
      rw [hs2_eq] at eClrT
      let s2' := sbUpd st rPkt tail0
      have hSk := hSkip (st rIdx) tail0 s2'
        (by dsimp only [s2']; rw [sbUpd_ne _ h12.symm]) (sbUpd_self _ _ _)
        (by dsimp only [s2']; rw [sbUpd_ne _ h14.symm, htmp])
        (by dsimp only [s2']; rw [sbUpd_ne _ h15.symm, herr])
      cases hbm : bmRawPacketSkip (st rIdx).length tail0 with
      | none =>
          simp only [hbm] at hSk ⊢
          obtain ⟨s3, eTl, eSk, he3, hpr3⟩ := hSk
          let s4 := sbUpd s3 rErr eTl
          let M := 10 * (st rPkt).length + 15 * (st rIdx).length + 20
          have hb_s3 : ∀ r, (s3 r).length ≤ (s2' r).length + (9 * tail0.length + 14 * (st rIdx).length + 15) :=
            sb_reg_len_le eSk
          have ef := eFail s4 M
            (fun r h1 h2 h3 h4 h5 => by
              dsimp only [s4]; rw [sbUpd_ne _ h5, hpr3 r h1 h2 h4 h5]
              dsimp only [s2']; rw [sbUpd_ne _ h1])
            (by dsimp only [s4]; rw [sbUpd_ne _ h15]
                have := hb_s3 rPkt; dsimp only [s2'] at this; rw [sbUpd_self] at this; omega)
            (by dsimp only [s4]; rw [sbUpd_ne _ h25]
                have := hb_s3 rIdx; dsimp only [s2'] at this; rw [sbUpd_ne _ h12.symm] at this; omega)
            (by dsimp only [s4]; rw [sbUpd_ne _ h35, hpr3 rOut h13.symm h23.symm h34 h35]
                dsimp only [s2']; rw [sbUpd_ne _ h13.symm, hout]; simp)
            (by dsimp only [s4]; rw [sbUpd_ne _ h45]
                have := hb_s3 rTmp; dsimp only [s2'] at this
                rw [sbUpd_ne _ h14.symm, htmp] at this; simp at this; omega)
            (by dsimp only [s4]; rw [sbUpd_self]
                have := hb_s3 rErr; rw [he3] at this; dsimp only [s2'] at this
                rw [sbUpd_ne _ h15.symm, herr] at this; simp at this; omega)
          exact sb_weaken (sb_seq2_0 ep0 (sb_seq1 eClrT (sb_seq1 eSk (sb_ifPop_true he3 ef))))
            (by omega)
      | some rest =>
          simp only [hbm] at hSk ⊢
          have hrest_le : rest.length ≤ tail0.length := bmRawPacketSkip_length_le _ _ _ hbm
          let s3 := sbUpd (sbUpd s2' rIdx []) rPkt rest
          have hs3e : s3 rErr = [] := by
            dsimp only [s3, s2']; rw [sbUpd_ne _ h15.symm, sbUpd_ne _ h25.symm, sbUpd_ne _ h15.symm, herr]
          have hs3o : s3 rOut = [] := by
            dsimp only [s3, s2']; rw [sbUpd_ne _ h13.symm, sbUpd_ne _ h23.symm, sbUpd_ne _ h13.symm, hout]
          have hs3t : s3 rTmp = [] := by
            dsimp only [s3, s2']; rw [sbUpd_ne _ h14.symm, sbUpd_ne _ h24.symm, sbUpd_ne _ h14.symm, htmp]
          cases hpu1 : SATCertificate.parseUnary rest with
          | none =>
              obtain ⟨s4, ep1, hpr1⟩ := sb_parseUnary_none h13 h15 h35 s3
                (by dsimp only [s3]; rw [sbUpd_self]; exact hpu1) hs3e
              rw [show s3 rPkt = rest from sbUpd_self _ _ _] at ep1
              let M := 5 * rest.length + 5
              have hb4 := sb_reg_len_le ep1
              have ef := eFail s4 M
                (fun r h1 h2 h3 h4 h5 => by
                  rw [hpr1 r h1 h3 h5]; dsimp only [s3, s2']; rw [sbUpd_ne _ h1, sbUpd_ne _ h2, sbUpd_ne _ h1])
                (by have := hb4 rPkt; dsimp only [s3] at this; rw [sbUpd_self] at this; omega)
                (by rw [hpr1 rIdx h12.symm h23 h25]; dsimp only [s3]; rw [sbUpd_ne _ h12.symm, sbUpd_self]; simp)
                (by have := hb4 rOut; rw [hs3o] at this; simp at this; omega)
                (by rw [hpr1 rTmp h14.symm h34.symm h45, hs3t]; simp)
                (by have := hb4 rErr; rw [hs3e] at this; simp at this; omega)
              exact sb_weaken (sb_seq2_0 ep0 (sb_seq1 eClrT (sb_seq1 hSk
                (sb_ifPop_empty hs3e (sb_seq2_1 ep1 ef))))) (by omega)
          | some p1 =>
              rcases p1 with ⟨len, after⟩
              have hrest := parseUnary_eq_append hpu1
              have hlen1 : rest.length = len + 1 + after.length := by
                have := congrArg List.length hrest; simp [SATCertificate.unary] at this; omega
              have ep1 := sb_parseUnary_some h13 h15 h35 s3
                (by dsimp only [s3]; rw [sbUpd_self]; exact hrest) hs3e
              rw [hs3o, List.append_nil] at ep1
              let s4 := sbUpd (sbUpd s3 rPkt after) rOut (List.replicate len true)
              have hCp := hCopy len after [] s4 (sbUpd_self _ _ _)
                (by dsimp only [s4]; rw [sbUpd_ne _ h13, sbUpd_self])
                (by dsimp only [s4]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h14.symm, hs3t])
                (by dsimp only [s4]; rw [sbUpd_ne _ h35.symm, sbUpd_ne _ h15.symm, hs3e])
              by_cases hle : len ≤ after.length
              · simp only [hle, ↓reduceIte, List.append_nil] at hCp ⊢
                let s5 := sbUpd (sbUpd (sbUpd s4 rOut []) rPkt (after.drop len)) rTmp (after.take len).reverse
                have hs5e : s5 rErr = [] := by
                  dsimp only [s5, s4]
                  rw [sbUpd_ne _ h45.symm, sbUpd_ne _ h15.symm, sbUpd_ne _ h35.symm,
                    sbUpd_ne _ h35.symm, sbUpd_ne _ h15.symm, hs3e]
                have eClrP := sb_clear rPkt s5
                rw [show s5 rPkt = after.drop len by dsimp only [s5]; rw [sbUpd_ne _ h14, sbUpd_self]] at eClrP
                let s6 := sbUpd s5 rPkt []
                have eRev := sb_revInto h34.symm s6
                rw [show s6 rTmp = (after.take len).reverse by
                      dsimp only [s6, s5]; rw [sbUpd_ne _ h14.symm, sbUpd_self],
                  show s6 rOut = [] by
                      dsimp only [s6, s5]
                      rw [sbUpd_ne _ h13.symm, sbUpd_ne _ h34, sbUpd_ne _ h13.symm, sbUpd_self],
                  List.reverse_reverse, List.append_nil, List.length_reverse] at eRev
                have hfin : sbUpd (sbUpd s6 rTmp []) rOut (after.take len) =
                    sbUpd clearSt rOut (after.take len) := by
                  funext r; dsimp only [s6, s5, s4, s3, s2', clearSt, sbUpd]
                  by_cases h3 : r = rOut; · subst h3; simp
                  by_cases h5 : r = rErr; · subst h5; simp [h3, herr, h45.symm, h15.symm, h25.symm]
                  by_cases h4 : r = rTmp; · subst h4; simp [h3, h5]
                  by_cases h1 : r = rPkt; · subst h1; simp [h3, h5, h4]
                  by_cases h2 : r = rIdx; · subst h2; simp [h3, h5, h4, h1]
                  simp [h3, h5, h4, h1, h2]
                rw [hfin] at eRev
                have htk_le : (after.take len).length ≤ after.length := by simp
                have hdp_le : (after.drop len).length ≤ after.length := by simp
                exact sb_weaken (sb_seq2_0 ep0 (sb_seq1 eClrT (sb_seq1 hSk
                  (sb_ifPop_empty hs3e (sb_seq2_0 ep1 (sb_seq1 hCp
                    (sb_ifPop_empty hs5e (sb_seq1 eClrP (sb_seq1 eRev (sb_ret (1 : Fin 2) _))))))))))
                  (by omega)
              · simp only [hle, ↓reduceIte] at hCp ⊢
                obtain ⟨s5, eTl, eCp, he5, hpr5⟩ := hCp
                let s6 := sbUpd s5 rErr eTl
                let M := 5 * rest.length + 5
                have hb5 := sb_reg_len_le eCp
                have ef := eFail s6 M
                  (fun r h1 h2 h3 h4 h5 => by
                    dsimp only [s6]; rw [sbUpd_ne _ h5, hpr5 r h1 h3 h4 h5]
                    dsimp only [s4, s3, s2']
                    rw [sbUpd_ne _ h3, sbUpd_ne _ h1, sbUpd_ne _ h1, sbUpd_ne _ h2, sbUpd_ne _ h1])
                  (by dsimp only [s6]; rw [sbUpd_ne _ h15]
                      have := hb5 rPkt; dsimp only [s4] at this; rw [sbUpd_ne _ h13, sbUpd_self] at this; omega)
                  (by dsimp only [s6]; rw [sbUpd_ne _ h25, hpr5 rIdx h12.symm h23 h24 h25]
                      dsimp only [s4, s3]
                      rw [sbUpd_ne _ h23, sbUpd_ne _ h12.symm, sbUpd_ne _ h12.symm, sbUpd_self]; simp)
                  (by dsimp only [s6]; rw [sbUpd_ne _ h35]
                      have := hb5 rOut; dsimp only [s4] at this; rw [sbUpd_self] at this; simp at this; omega)
                  (by dsimp only [s6]; rw [sbUpd_ne _ h45]
                      have := hb5 rTmp; dsimp only [s4] at this
                      rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h14.symm, hs3t] at this; simp at this; omega)
                  (by dsimp only [s6]; rw [sbUpd_self]
                      have := hb5 rErr; rw [he5] at this; dsimp only [s4] at this
                      rw [sbUpd_ne _ h35.symm, sbUpd_ne _ h15.symm, hs3e] at this; simp at this; omega)
                exact sb_weaken (sb_seq2_0 ep0 (sb_seq1 eClrT (sb_seq1 hSk
                  (sb_ifPop_empty hs3e (sb_seq2_0 ep1 (sb_seq1 eCp (sb_ifPop_true he5 ef)))))))
                  (by omega)

/-! ### Raw-Word Formula Evaluation (`bmEvalRawFormula`, `bmEvalRawFormula_inBM_P`) -/

/-- Iterative raw-word restriction and evaluation loop: restricts `cur` by `n` successive bits of
`w` (defaulting to `false` past the end of `w`), then evaluates the resulting 0-variable body. -/
def bmEvalRawLoop : Nat → Word → Word → Bool
  | 0, _, cur => evalFormula0Body cur
  | n + 1, w, cur =>
      let (b, w') := match w with | [] => (false, []) | bit :: tl => (bit, tl)
      match wordRestrictBody b cur with
      | none => false
      | some cur' => bmEvalRawLoop n w' cur'

/-- Raw-word formula evaluator: parses unary variable count `n` from `f_raw`, restricts the body
`n` times along `z_wit`, and evaluates the resulting zero-variable formula body. -/
def bmEvalRawFormula (f_raw z_wit : Word) : Bool :=
  match SATCertificate.parseUnary f_raw with
  | none => false
  | some (n, body) => bmEvalRawLoop n z_wit body

/-- Single-word packet encoding `(f_raw, z_wit)` for `bmEvalRawFormula`. -/
def bmEvalRawFormulaPacket (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (f_raw, z_wit) => bmEvalRawFormula f_raw z_wit

private theorem wordAssignment_nil_eq_cons_false :
    ∀ {n : Nat},
      (ConstructiveKarpLipton.wordAssignment ([] : Word) : Fin (n + 1) → Bool) =
      ConstructiveKarpLipton.wordAssignment [false] := by
  intro n; funext i; refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [ConstructiveKarpLipton.wordAssignment, OracleCircuit.lookup]

/-- Exact agreement of `bmEvalRawFormula` with `Formula.eval` on encoded formulas. -/
theorem bmEvalRawFormula_encodeFormula {n : Nat} (f : FiniteSearch.Formula n) (w : Word) :
    bmEvalRawFormula (SATCertificate.encodeFormula f) w =
      f.eval (ConstructiveKarpLipton.wordAssignment w) := by
  have hloop : ∀ (m : Nat) (g : FiniteSearch.Formula m) (z : Word),
      bmEvalRawLoop m z (SATCertificate.encodeBody g) =
        g.eval (ConstructiveKarpLipton.wordAssignment z) := by
    intro m; induction m with
    | zero =>
        intro g z
        have heq : (ConstructiveKarpLipton.wordAssignment z : Fin 0 → Bool) = Fin.elim0 :=
          funext fun i => Fin.elim0 i
        rw [heq]; exact evalFormula0Body_encodeBody g
    | succ m ih =>
        intro g z
        have hwr : ∀ b : Bool,
            wordRestrictBody b (SATCertificate.encodeBody g) =
              some (SATCertificate.encodeBody (g.restrict b)) := fun b => by
          have := wordRestrictBody_encodeBody g b []
          simpa [wordRestrictBody] using this
        cases z with
        | nil =>
            simp only [bmEvalRawLoop, hwr false, ih]
            rw [FiniteSearch.Formula.eval_restrict, wordAssignment_nil_eq_cons_false]
            congr 1; funext i; refine Fin.cases ?_ (fun j => ?_) i <;>
              simp [ConstructiveKarpLipton.wordAssignment, OracleCircuit.lookup, FiniteSearch.extend]
        | cons b tl =>
            simp only [bmEvalRawLoop, hwr b, ih]
            rw [FiniteSearch.Formula.eval_restrict]
            congr 1; funext i; refine Fin.cases ?_ (fun j => ?_) i <;>
              simp [ConstructiveKarpLipton.wordAssignment, OracleCircuit.lookup, FiniteSearch.extend]
  unfold bmEvalRawFormula SATCertificate.encodeFormula
  rw [SATCertificate.parseUnary_append]
  exact hloop n f w

private def unlex0 (ts : List (Bool × Bool)) : Word :=
  ts.flatMap fun (a, b) => [a, b]

private theorem lex0Body_unlex0 : ∀ (w : Word) (ts : List (Bool × Bool)),
    lex0Body w = some ts → w = unlex0 ts := by
  intro w
  suffices h : ∀ (L : Nat) (u : Word), u.length = L →
      ∀ ts, lex0Body u = some ts → u = unlex0 ts from h w.length w rfl
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro u hu ts hlex
      match u with
      | [] => simp [lex0Body] at hlex; subst hlex; rfl
      | false :: false :: rest =>
          simp only [lex0Body, Option.map_eq_some_iff] at hlex
          rcases hlex with ⟨ts', hts', rfl⟩
          simp [unlex0, ih rest.length (by simp at hu; omega) rest rfl ts' hts']
      | false :: true :: rest =>
          simp only [lex0Body, Option.map_eq_some_iff] at hlex
          rcases hlex with ⟨ts', hts', rfl⟩
          simp [unlex0, ih rest.length (by simp at hu; omega) rest rfl ts' hts']
      | true :: false :: rest =>
          simp only [lex0Body, Option.map_eq_some_iff] at hlex
          rcases hlex with ⟨ts', hts', rfl⟩
          simp [unlex0, ih rest.length (by simp at hu; omega) rest rfl ts' hts']
      | [false] | [true] | true :: true :: _ => simp [lex0Body] at hlex

private def parseRpn0 :
    List (Bool × Bool) → List (FiniteSearch.Formula 0) → Option (List (FiniteSearch.Formula 0))
  | [], fstk => some fstk
  | (false, false) :: ts, fstk => parseRpn0 ts (.falsum :: fstk)
  | (false, true) :: ts, f :: fstk => parseRpn0 ts (.neg f :: fstk)
  | (true, false) :: ts, f1 :: f2 :: fstk => parseRpn0 ts (.conj f1 f2 :: fstk)
  | _, _ => none

private theorem evalRpn0_parseRpn0 (ts : List (Bool × Bool)) :
    ∀ fstk : List (FiniteSearch.Formula 0),
      evalRpn0 ts (fstk.map (·.eval Fin.elim0)) =
        (parseRpn0 ts fstk).map (·.map (·.eval Fin.elim0)) := by
  induction ts with
  | nil => intro fstk; rfl
  | cons tok tl ih =>
      intro fstk; rcases tok with ⟨a, b⟩; cases a <;> cases b
      · exact ih (.falsum :: fstk)
      · cases fstk with | nil => rfl | cons f rest => exact ih (.neg f :: rest)
      · cases fstk with
        | nil => rfl
        | cons f1 rest => cases rest with | nil => rfl | cons f2 rest2 => exact ih (.conj f1 f2 :: rest2)
      · rfl

private theorem parseRpn0_encode (ts : List (Bool × Bool)) :
    ∀ fstk fstk' : List (FiniteSearch.Formula 0),
      parseRpn0 ts fstk = some fstk' →
      (fstk'.map SATCertificate.encodeBody).flatten =
        unlex0 ts.reverse ++ (fstk.map SATCertificate.encodeBody).flatten := by
  induction ts with
  | nil => intro fstk fstk' h; cases h; rfl
  | cons tok tl ih =>
      intro fstk fstk' h; rcases tok with ⟨a, b⟩; cases a <;> cases b
      · simp only [ih (.falsum :: fstk) fstk' h, List.reverse_cons, unlex0, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.flatten_cons,
          SATCertificate.encodeBody, List.append_assoc]
      · cases fstk with | nil => cases h | cons f rest =>
          simp only [ih (.neg f :: rest) fstk' h, List.reverse_cons, unlex0, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.flatten_cons,
            SATCertificate.encodeBody, List.append_assoc]
      · cases fstk with | nil => cases h | cons f1 rest =>
          cases rest with | nil => cases h | cons f2 rest2 =>
            simp only [ih (.conj f1 f2 :: rest2) fstk' h, List.reverse_cons, unlex0, List.flatMap_append,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.flatten_cons,
              SATCertificate.encodeBody, List.append_assoc]
      · cases h

private theorem evalFormula0Body_eq_true_imp_exists {w : Word} (h : evalFormula0Body w = true) :
    ∃ ψ : FiniteSearch.Formula 0, w = SATCertificate.encodeBody ψ ∧ ψ.eval Fin.elim0 = true := by
  unfold evalFormula0Body at h
  cases hlex : lex0Body w with
  | none => simp [hlex] at h
  | some ts =>
      simp only [hlex, beq_iff_eq] at h
      have hev := evalRpn0_parseRpn0 ts.reverse []
      simp only [List.map_nil] at hev; rw [h] at hev
      cases hp : parseRpn0 ts.reverse [] with
      | none => simp [hp] at hev
      | some fstk =>
          simp only [hp, Option.map_some, Option.some.injEq] at hev
          cases fstk with
          | nil => simp at hev
          | cons ψ tl =>
              cases tl with
              | cons _ _ => simp at hev
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hev
                  have henc := parseRpn0_encode ts.reverse [] [ψ] hp
                  simp only [List.reverse_reverse, List.map_cons, List.map_nil, List.flatten_cons,
                    List.flatten_nil, List.append_nil] at henc
                  exact ⟨ψ, (lex0Body_unlex0 w ts hlex).trans henc.symm, hev.symm⟩

private theorem wordRestrictBody_eq_some_nil {b : Bool} {rest : Word}
    (h : wordRestrictBody b rest = some []) : rest = [] := by
  match rest with
  | [] => rfl
  | [false] | [true] | [true, true] | [true, true, true]
  | false :: false :: _ | false :: true :: _ | true :: false :: _
  | true :: true :: false :: _ =>
      simp [wordRestrictBody] at h
  | true :: true :: true :: false :: _ =>
      cases b <;> simp [wordRestrictBody] at h
  | true :: true :: true :: true :: r4 =>
      simp only [wordRestrictBody] at h
      split at h
      · cases h
      · simp at h

private theorem wordRestrictBody_pullback :
    ∀ (L : Nat) (w : Word), w.length = L →
      ∀ (n : Nat) (b : Bool) (g : FiniteSearch.Formula n) (rest' : Word),
        wordRestrictBody b w = some (SATCertificate.encodeBody g ++ rest') →
        ∃ (f : FiniteSearch.Formula (n + 1)) (rest : Word),
          w = SATCertificate.encodeBody f ++ rest ∧
          f.restrict b = g ∧ wordRestrictBody b rest = some rest' := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro w hL n b g rest' hwr
      match w with
      | [] =>
          simp only [wordRestrictBody, Option.some.injEq] at hwr
          have hge := SATCertificate.encodeBody_length_ge_two g
          have := congrArg List.length hwr; simp at this; omega
      | [false] | [true] | [true, true] | [true, true, true] | true :: true :: false :: _ =>
          simp [wordRestrictBody] at hwr
      | false :: false :: tl =>
          simp only [wordRestrictBody, Option.map_eq_some_iff] at hwr
          rcases hwr with ⟨r', hr', heq⟩
          cases g with
          | falsum =>
              simp only [SATCertificate.encodeBody, List.cons_append, List.nil_append,
                List.cons.injEq, true_and] at heq
              subst heq; exact ⟨.falsum, tl, rfl, rfl, hr'⟩
          | _ => simp [SATCertificate.encodeBody] at heq
      | false :: true :: tl =>
          simp only [wordRestrictBody, Option.map_eq_some_iff] at hwr
          rcases hwr with ⟨r', hr', heq⟩
          cases g with
          | neg g1 =>
              simp only [SATCertificate.encodeBody, List.cons_append, List.nil_append,
                List.cons.injEq, true_and] at heq
              subst heq
              obtain ⟨f1, rest, htl, hf1, hrest⟩ :=
                ih tl.length (by simp at hL; omega) tl rfl n b g1 rest' hr'
              exact ⟨.neg f1, rest, by simp [SATCertificate.encodeBody, htl],
                by simp [FiniteSearch.Formula.restrict, hf1], hrest⟩
          | _ => simp [SATCertificate.encodeBody] at heq
      | true :: false :: tl =>
          simp only [wordRestrictBody, Option.map_eq_some_iff] at hwr
          rcases hwr with ⟨r', hr', heq⟩
          cases g with
          | conj g1 g2 =>
              simp only [SATCertificate.encodeBody, List.append_assoc, List.cons_append,
                List.nil_append, List.cons.injEq, true_and] at heq
              subst heq
              obtain ⟨f1, rest1, htl, hf1, hrest1⟩ :=
                ih tl.length (by simp at hL; omega) tl rfl n b g1 (SATCertificate.encodeBody g2 ++ rest') hr'
              have hle1 : rest1.length < L := by
                have := congrArg List.length htl; simp at hL this; omega
              obtain ⟨f2, rest, hr1, hf2, hrest⟩ :=
                ih rest1.length hle1 rest1 rfl n b g2 rest' hrest1
              exact ⟨.conj f1 f2, rest,
                by simp [SATCertificate.encodeBody, htl, hr1, List.append_assoc],
                by simp [FiniteSearch.Formula.restrict, hf1, hf2], hrest⟩
          | _ => simp [SATCertificate.encodeBody] at heq
      | true :: true :: true :: false :: tl =>
          simp only [wordRestrictBody, Option.map_eq_some_iff] at hwr
          rcases hwr with ⟨r', hr', heq⟩
          cases b with
          | false =>
              cases g with
              | falsum =>
                  simp only [Bool.false_eq_true, ↓reduceIte, SATCertificate.encodeBody,
                    List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
                  subst heq
                  exact ⟨.var ⟨0, Nat.zero_lt_succ n⟩, tl,
                    by simp [SATCertificate.encodeBody, SATCertificate.unary], rfl, hr'⟩
              | _ => simp [SATCertificate.encodeBody] at heq
          | true =>
              cases g with
              | neg g1 =>
                  cases g1 with
                  | falsum =>
                      simp only [↓reduceIte, SATCertificate.encodeBody, List.cons_append,
                        List.nil_append, List.cons.injEq, true_and] at heq
                      subst heq
                      exact ⟨.var ⟨0, Nat.zero_lt_succ n⟩, tl,
                        by simp [SATCertificate.encodeBody, SATCertificate.unary], rfl, hr'⟩
                  | _ => simp [SATCertificate.encodeBody] at heq
              | _ => simp [SATCertificate.encodeBody] at heq
      | true :: true :: true :: true :: tl =>
          simp only [wordRestrictBody] at hwr
          split at hwr
          · cases hwr
          · rename_i j tail hp
            simp only [Option.map_eq_some_iff] at hwr
            rcases hwr with ⟨r', hr', heq⟩
            cases g with
            | var i =>
                simp only [SATCertificate.encodeBody, List.cons_append,
                  List.nil_append, List.cons.injEq, true_and] at heq
                have hpu_l := congrArg SATCertificate.parseUnary heq
                rw [SATCertificate.parseUnary_append, SATCertificate.parseUnary_append] at hpu_l
                cases hpu_l
                have htl := parseUnary_eq_append hp
                refine ⟨.var ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, tail, ?_, rfl, hr'⟩
                simp [SATCertificate.encodeBody, SATCertificate.unary, List.replicate_succ, htl]
            | _ => simp [SATCertificate.encodeBody] at heq

/-- **Pullback Soundness of `bmEvalRawFormula`:** Whenever `bmEvalRawFormula f_raw w = true`,
`f_raw` is the exact canonical encoding `SATCertificate.encodeFormula ψ` of some well-typed
formula `ψ` satisfied by `wordAssignment w`. -/
theorem bmEvalRawFormula_eq_true_imp_exists {f_raw w : Word}
    (h : bmEvalRawFormula f_raw w = true) :
    ∃ (n : Nat) (ψ : FiniteSearch.Formula n),
      f_raw = SATCertificate.encodeFormula ψ ∧
      ψ.eval (ConstructiveKarpLipton.wordAssignment w) = true := by
  have hloop : ∀ (n : Nat) (z cur : Word), bmEvalRawLoop n z cur = true →
      ∃ ψ : FiniteSearch.Formula n, cur = SATCertificate.encodeBody ψ ∧
        ψ.eval (ConstructiveKarpLipton.wordAssignment z) = true := by
    intro n; induction n with
    | zero =>
        intro z cur hc
        obtain ⟨ψ, hcur, hev⟩ := evalFormula0Body_eq_true_imp_exists hc
        refine ⟨ψ, hcur, ?_⟩
        have hz : (ConstructiveKarpLipton.wordAssignment z : Fin 0 → Bool) = Fin.elim0 :=
          funext fun i => Fin.elim0 i
        rw [hz]; exact hev
    | succ n ih =>
        intro z cur hc
        simp only [bmEvalRawLoop] at hc
        have hstep : ∀ (b : Bool) (z' : Word),
            (match wordRestrictBody b cur with
             | none => false
             | some cur' => bmEvalRawLoop n z' cur') = true →
            ∃ ψ : FiniteSearch.Formula (n + 1), cur = SATCertificate.encodeBody ψ ∧
              ψ.eval (FiniteSearch.extend b (ConstructiveKarpLipton.wordAssignment z')) = true := by
          intro b z' hm
          cases hwr : wordRestrictBody b cur with
          | none => simp [hwr] at hm
          | some cur' =>
              simp only [hwr] at hm
              obtain ⟨g, hcur', hgev⟩ := ih z' cur' hm
              rw [hcur', ← List.append_nil (SATCertificate.encodeBody g)] at hwr
              obtain ⟨ψ, rest, hcur, hres, hrest⟩ :=
                wordRestrictBody_pullback cur.length cur rfl n b g [] hwr
              have hnil := wordRestrictBody_eq_some_nil hrest
              subst hnil; rw [List.append_nil] at hcur
              refine ⟨ψ, hcur, ?_⟩
              rw [← FiniteSearch.Formula.eval_restrict, hres]; exact hgev
        cases z with
        | nil =>
            obtain ⟨ψ, hcur, hev⟩ := hstep false [] hc
            refine ⟨ψ, hcur, ?_⟩
            have hwa : (ConstructiveKarpLipton.wordAssignment ([] : Word) : Fin (n + 1) → Bool) =
                FiniteSearch.extend false (ConstructiveKarpLipton.wordAssignment ([] : Word)) := by
              funext i; refine Fin.cases ?_ (fun j => ?_) i <;>
                simp [ConstructiveKarpLipton.wordAssignment, OracleCircuit.lookup, FiniteSearch.extend]
            rw [hwa]; exact hev
        | cons b tl =>
            obtain ⟨ψ, hcur, hev⟩ := hstep b tl hc
            refine ⟨ψ, hcur, ?_⟩
            have hwa : (ConstructiveKarpLipton.wordAssignment (b :: tl) : Fin (n + 1) → Bool) =
                FiniteSearch.extend b (ConstructiveKarpLipton.wordAssignment tl) := by
              funext i; refine Fin.cases ?_ (fun j => ?_) i <;>
                simp [ConstructiveKarpLipton.wordAssignment, OracleCircuit.lookup, FiniteSearch.extend]
            rw [hwa]; exact hev
  unfold bmEvalRawFormula at h
  cases hp : SATCertificate.parseUnary f_raw with
  | none => simp [hp] at h
  | some nb =>
      rcases nb with ⟨n, body⟩
      simp only [hp] at h
      obtain ⟨ψ, hbody, hev⟩ := hloop n w body h
      exact ⟨n, ψ, (parseUnary_eq_append hp).trans (by rw [hbody]; rfl), hev⟩

private def sbEvalRawFormula : StackBlock 8 2 :=
  let stepWithBit (b : Bool) : StackBlock 8 2 :=
    sbSeq2 (sbWordRestrictBody 8 b 1 5 6 7)
      (sbSeq1 (.push 3 true) (sbRet 0))
      (sbSeq1 (sbRevInto 8 5 6) (sbSeq1 (sbRevInto 8 6 1) (sbRet 1)))
  let loopBody : StackBlock 8 2 :=
    sbIfPop 4 (sbRet 0)
      (sbIfPop 2 (stepWithBit false) (stepWithBit false) (stepWithBit true))
      (sbIfPop 2 (stepWithBit false) (stepWithBit false) (stepWithBit true))
  sbSeq2 (sbUnpackPair 8 0 1 2 3)
    (sbSeq2 (sbParseUnary 8 1 4 3)
      (sbSeq1 (.loop loopBody)
        (sbIfPop 3 (sbEvalFormula0 8 1 5 6 7) (sbRet 0) (sbRet 0)))
      (sbRet 0))
    (sbRet 0)

private def bmEvalRawRestrict : Nat → Word → Word → Option Word
  | 0, _, cur => some cur
  | n + 1, w, cur =>
      let (b, w') := match w with | [] => (false, []) | bit :: tl => (bit, tl)
      match wordRestrictBody b cur with
      | none => none
      | some cur' => bmEvalRawRestrict n w' cur'

private theorem bmEvalRawLoop_eq_restrict (n : Nat) (w cur : Word) :
    bmEvalRawLoop n w cur =
      match bmEvalRawRestrict n w cur with
      | none => false
      | some curEnd => evalFormula0Body curEnd := by
  induction n generalizing w cur with
  | zero => rfl
  | succ n ih =>
      cases w with
      | nil =>
          simp only [bmEvalRawLoop, bmEvalRawRestrict]
          cases wordRestrictBody false cur <;> [rfl; exact ih _ _]
      | cons b tl =>
          simp only [bmEvalRawLoop, bmEvalRawRestrict]
          cases wordRestrictBody b cur <;> [rfl; exact ih _ _]

/-- Clocked uniform decidability of `bmEvalRawFormulaPacket` in `InBM_P` (`[propext, Quot.sound]`). -/
theorem bmEvalRawFormula_inBM_P : InBM_P bmEvalRawFormulaPacket := by
  have hp : ∃ (p : Program) (ct kt : Nat),
      ∀ pkt : Word,
        bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some (bmEvalRawFormulaPacket pkt) := by
    refine sb_poly (by omega : 0 < 8) sbEvalRawFormula bmEvalRawFormulaPacket 100 2 fun pkt => ?_
    let st0 : SBState 8 := fun i => if i.val = 0 then pkt else []
    have hst0 : ∀ i : Fin 8, i.val ≠ 0 → st0 i = [] := fun i hi => by
      dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
    let stepWithBit (b : Bool) : StackBlock 8 2 :=
      sbSeq2 (sbWordRestrictBody 8 b 1 5 6 7)
        (sbSeq1 (.push 3 true) (sbRet 0))
        (sbSeq1 (sbRevInto 8 5 6) (sbSeq1 (sbRevInto 8 6 1) (sbRet 1)))
    let loopBody : StackBlock 8 2 :=
      sbIfPop 4 (sbRet 0)
        (sbIfPop 2 (stepWithBit false) (stepWithBit false) (stepWithBit true))
        (sbIfPop 2 (stepWithBit false) (stepWithBit false) (stepWithBit true))
    cases hunp : unpackPairProof pkt with
    | none =>
        simp only [bmEvalRawFormulaPacket, hunp, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨st1, hsb1, _⟩ := @sb_unpackPair_none 8 0 1 2 3
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          pkt st0 rfl (hst0 1 (by decide)) (hst0 2 (by decide)) (hst0 3 (by decide)) hunp
        refine ⟨st1, sb_weaken (sb_seq2_1 hsb1 (sb_ret (0 : Fin 2) st1)) ?_⟩
        have : (pkt.length + 2) ^ 2 = pkt.length ^ 2 + 4 * pkt.length + 4 := by ring
        nlinarith
    | some fw =>
        rcases fw with ⟨f_raw, z_wit⟩
        have hpkt_eq : pkt = pairProof f_raw z_wit := unpackPairProof_sound hunp
        have hlen_pkt : pkt.length = 2 * f_raw.length + z_wit.length + 1 := by
          rw [hpkt_eq]; simp [pairProof, SATCertificate.unary_length]; omega
        simp only [bmEvalRawFormulaPacket, hunp, bmEvalRawFormula]
        have eUnp := @sb_unpackPair_some 8 0 1 2 3
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          f_raw z_wit st0 hpkt_eq (hst0 1 (by decide)) (hst0 2 (by decide)) (hst0 3 (by decide))
        rw [← hpkt_eq] at eUnp
        let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 1 f_raw) 2 z_wit
        cases hpu : SATCertificate.parseUnary f_raw with
        | none =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨s2, ep, _⟩ := @sb_parseUnary_none 8 1 4 3 (by decide) (by decide) (by decide)
              s1 (by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_self]; exact hpu)
              (by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                sbUpd_ne _ (by decide), hst0 3 (by decide)])
            rw [show s1 1 = f_raw by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_self]] at ep
            refine ⟨s2, sb_weaken (sb_seq2_0 eUnp (sb_seq2_1 ep (sb_ret (0 : Fin 2) s2))) ?_⟩
            have : (pkt.length + 2) ^ 2 = pkt.length ^ 2 + 4 * pkt.length + 4 := by ring
            nlinarith
        | some nb =>
            rcases nb with ⟨n, body⟩
            have hfraw := parseUnary_eq_append hpu
            have hlen_f : f_raw.length = n + 1 + body.length := by
              have := congrArg List.length hfraw; simp [SATCertificate.unary] at this; omega
            have ep := @sb_parseUnary_some 8 1 4 3 (by decide) (by decide) (by decide) n body s1
              (by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_self]; exact hfraw)
              (by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                sbUpd_ne _ (by decide), hst0 3 (by decide)])
            rw [show s1 4 = [] by
              dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                sbUpd_ne _ (by decide), hst0 4 (by decide)], List.append_nil] at ep
            let s2 := sbUpd (sbUpd s1 1 body) 4 (List.replicate n true)
            -- Loop invariant for `.loop loopBody` matching `bmEvalRawRestrict`.
            have hLoop : ∀ (m : Nat) (w cur : Word) (s : SBState 8),
                s 4 = List.replicate m true → s 2 = w → s 1 = cur →
                s 3 = [] → s 5 = [] → s 6 = [] → s 7 = [] →
                match bmEvalRawRestrict m w cur with
                | none =>
                    ∃ sEnd, SB (.loop loopBody) s 0 sEnd (m * (24 * cur.length + 34) + 30) ∧
                      sEnd 3 = [true]
                | some curEnd =>
                    ∃ sEnd, SB (.loop loopBody) s 0 sEnd (m * (24 * cur.length + 34) + 3) ∧
                      sEnd 1 = curEnd ∧ curEnd.length ≤ cur.length ∧
                      sEnd 3 = [] ∧ sEnd 5 = [] ∧ sEnd 6 = [] ∧ sEnd 7 = [] := by
              intro m; induction m with
              | zero =>
                  intro w cur s h4 _ h1 h3 h5 h6 h7
                  exact ⟨s, sb_weaken (sb_loop_exit (sb_ifPop_empty h4 (sb_ret (0 : Fin 2) s)))
                    (by omega), h1, le_rfl, h3, h5, h6, h7⟩
              | succ m ih =>
                  intro w cur s h4 h2 h1 h3 h5 h6 h7
                  have h4' : s 4 = true :: List.replicate m true := by
                    simpa [List.replicate_succ] using h4
                  let b : Bool := match w with | [] => false | bit :: _ => bit
                  let w' : Word := match w with | [] => [] | _ :: tl => tl
                  let sA := sbUpd (sbUpd s 4 (List.replicate m true)) 2 w'
                  have hStepPop : ∀ {q : Fin 2} {sOut : SBState 8} {bd : Nat},
                      SB (stepWithBit b) sA q sOut bd → SB loopBody s q sOut (bd + 2) := fun hsb => by
                    have h2A : (sbUpd s 4 (List.replicate m true)) 2 = w := by
                      rw [sbUpd_ne _ (by decide), h2]
                    cases w with
                    | nil =>
                        have hsAeq : sbUpd s 4 (List.replicate m true) = sA := by
                          funext r; dsimp only [sA, w', sbUpd]
                          by_cases hr : r = 2; · subst hr; simp [h2]
                          simp [hr]
                        rw [← hsAeq] at hsb
                        exact sb_weaken (sb_ifPop_true h4' (sb_ifPop_empty h2A hsb)) (by omega)
                    | cons bit tl =>
                        cases bit
                        · exact sb_weaken (sb_ifPop_true h4' (sb_ifPop_false h2A hsb)) (by omega)
                        · exact sb_weaken (sb_ifPop_true h4' (sb_ifPop_true h2A hsb)) (by omega)
                  have eWr := @sb_wordRestrictBody 8 b 1 5 6 7
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sA
                    (by dsimp only [sA]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), h5])
                    (by dsimp only [sA]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), h6])
                    (by dsimp only [sA]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), h7])
                  rw [show sA 1 = cur by
                    dsimp only [sA]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), h1]] at eWr
                  have hbmEq : bmEvalRawRestrict (m + 1) w cur =
                      match wordRestrictBody b cur with
                      | none => none
                      | some cur' => bmEvalRawRestrict m w' cur' := by cases w <;> rfl
                  rw [hbmEq]
                  cases hwr : wordRestrictBody b cur with
                  | none =>
                      simp only [hwr] at eWr ⊢
                      let sB := sbUpd (sbUpd (sbUpd (sbUpd sA 1 []) 5 []) 6 []) 7 []
                      have ePush := sb_push 3 true sB
                      have hsB3 : sB 3 = [] := by simp [sB, sA, sbUpd, h3]
                      rw [hsB3] at ePush
                      have eOne : SB (stepWithBit b) sA 0 (sbUpd sB 3 [true]) (14 * cur.length + 22) :=
                        sb_weaken (sb_seq2_0 eWr (sb_seq1 ePush (sb_ret (0 : Fin 2) _))) (by omega)
                      refine ⟨sbUpd sB 3 [true],
                        sb_weaken (sb_loop_exit (hStepPop eOne)) ?_, sbUpd_self _ _ _⟩
                      rw [Nat.add_mul, Nat.one_mul]; omega
                  | some cur' =>
                      simp only [hwr] at eWr ⊢
                      have hcur'_le := wordRestrictBody_length_le b cur cur' hwr
                      let sB := sbUpd (sbUpd (sbUpd (sbUpd sA 1 []) 5 cur') 6 []) 7 []
                      have eR1 := sb_revInto (by decide : (5 : Fin 8) ≠ 6) sB
                      rw [show sB 5 = cur' by simp [sB, sbUpd],
                        show sB 6 = [] by simp [sB, sbUpd], List.append_nil] at eR1
                      let sC := sbUpd (sbUpd sB 5 []) 6 cur'.reverse
                      have eR2 := sb_revInto (by decide : (6 : Fin 8) ≠ 1) sC
                      rw [show sC 6 = cur'.reverse from sbUpd_self _ _ _,
                        show sC 1 = [] by simp [sC, sB, sbUpd],
                        List.reverse_reverse, List.length_reverse, List.append_nil] at eR2
                      let sD := sbUpd (sbUpd sC 6 []) 1 cur'
                      have eOne : SB (stepWithBit b) sA 1 sD (24 * cur.length + 31) :=
                        sb_weaken (sb_seq2_1 eWr (sb_seq1 eR1 (sb_seq1 eR2 (sb_ret (1 : Fin 2) sD))))
                          (by omega)
                      have hrec := ih w' cur' sD
                        (by simp [sD, sC, sB, sA, sbUpd]) (by simp [sD, sC, sB, sA, sbUpd])
                        (sbUpd_self _ _ _) (by simp [sD, sC, sB, sA, sbUpd, h3])
                        (by simp [sD, sC, sbUpd]) (by simp [sD, sbUpd]) (by simp [sD, sC, sB, sbUpd])
                      have hmul : m * (24 * cur'.length + 34) ≤ m * (24 * cur.length + 34) :=
                        Nat.mul_le_mul_left m (by omega)
                      cases hbr : bmEvalRawRestrict m w' cur' with
                      | none =>
                          simp only [hbr] at hrec ⊢
                          obtain ⟨sEnd, eRec, h3End⟩ := hrec
                          refine ⟨sEnd, sb_weaken (sb_loop_step (hStepPop eOne) eRec) ?_, h3End⟩
                          rw [Nat.add_mul, Nat.one_mul]; omega
                      | some curEnd =>
                          simp only [hbr] at hrec ⊢
                          obtain ⟨sEnd, eRec, h1E, hlE, h3E, h5E, h6E, h7E⟩ := hrec
                          refine ⟨sEnd, sb_weaken (sb_loop_step (hStepPop eOne) eRec) ?_,
                            h1E, le_trans hlE hcur'_le, h3E, h5E, h6E, h7E⟩
                          rw [Nat.add_mul, Nat.one_mul]; omega
            simp only [bmEvalRawLoop_eq_restrict]
            have hL := hLoop n z_wit body s2 (sbUpd_self _ _ _)
              (by simp [s2, s1, sbUpd]) (by simp [s2, sbUpd])
              (by simp [s2, s1, sbUpd, hst0 3 (by decide)]) (by simp [s2, s1, sbUpd, hst0 5 (by decide)])
              (by simp [s2, s1, sbUpd, hst0 6 (by decide)]) (by simp [s2, s1, sbUpd, hst0 7 (by decide)])
            have hnb : n * (24 * body.length + 34) ≤ pkt.length * (24 * pkt.length + 34) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hsq : (pkt.length + 2) ^ 2 = pkt.length ^ 2 + 4 * pkt.length + 4 := by ring
            cases hres : bmEvalRawRestrict n z_wit body with
            | none =>
                simp only [hres, Bool.false_eq_true, ↓reduceIte] at hL ⊢
                obtain ⟨sEnd, eL, h3E⟩ := hL
                refine ⟨_, sb_weaken (sb_seq2_0 eUnp (sb_seq2_0 ep
                  (sb_seq1 eL (sb_ifPop_true h3E (sb_ret (0 : Fin 2) _))))) ?_⟩
                nlinarith
            | some curEnd =>
                simp only [hres] at hL ⊢
                obtain ⟨sEnd, eL, h1E, hlE, h3E, h5E, h6E, h7E⟩ := hL
                have eEv := @sb_evalFormula0 8 1 5 6 7
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  sEnd h5E h6E h7E
                rw [h1E] at eEv
                refine ⟨_, sb_weaken (sb_seq2_0 eUnp (sb_seq2_0 ep
                  (sb_seq1 eL (sb_ifPop_empty h3E eEv)))) ?_⟩
                nlinarith
  rcases hp with ⟨p, ct, kt, hp⟩
  exact ⟨p, ct, kt, hp⟩

end PNP.ClockedAlternationSelfReduce
