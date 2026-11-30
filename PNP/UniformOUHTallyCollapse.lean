import PNP.UniformOUHMainTheorems

/-!
# Tally `NP` Oracles and `OUH ⊆ P^{TALLY ∩ NP}` Collapse (`TR26-352` §2.4 & §4)

This module formalizes Edward A. Hirsch's (`ECCC TR26-352`, 2026) Section 2.4 tally `NP` oracle
machinery and Section 4 collapse theorem directly on uniform clocked `BinaryMachine.Program`s and
`ClockedOracleMachine`s:

1. **Tally `NP` Properties & Parallelization (`TR26-352` §2.4):**
   - `InBM_Tally_NP T → InBM_ONP T` (`inBM_Tally_NP_implies_inBM_ONP`).
   - Proposition 2.6 (`prop_2_6_tally_NP_parallel`): `P^T = P_∥^T` for tally `NP` oracles `T` and
     transitivity over tally oracles (`inBM_P_Lang_trans_tally`).
   - Lemma 2.7 (`lem_2_7_tally_NP_closure`): Mahaney checksum closure placing any `TALLY ∩ NP^{T₁}`
     language (plus `T₁`) inside `P^{T₀}` for a single `T₀ ∈ TALLY ∩ NP`.
2. **`OUH` Collapse (`TR26-352` Theorem 4.1 & Corollary 4.2):**
   - Theorem 4.1 (`thm_4_1_ouh_subset_p_tally_np`): `OUH ⊆ P^{TALLY ∩ NP}`.
   - Corollary 4.2 (`cor_4_2_ouh_subset_p_parallel_onp`): `OUH ⊆ P_∥^{ONP}`.
-/

namespace PNP.UniformOUHTallyCollapse

open PNP.OracleCircuit hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.KannanTheorem hiding Word
open PNP.SymmetricAlternationKannan hiding Word
open PNP.UniformOMCollapse hiding Word
open PNP.ClockedAlternationCore hiding Word
open PNP.ClockedAlternationHierarchy
open PNP.UniformOUP
open PNP.UniformOUHHierarchy
open PNP.UniformOUHCollapse
open PNP.UniformOUHMainTheorems

section TallyAndHierarchyCollapse

/-- Prefix indicator filterMap over `List.range L` produces `List.replicate m true` when `m ≤ L`. -/
theorem filterMap_lt_eq_replicate (L m : Nat) (hm : m ≤ L) :
    (List.range L).filterMap (fun j => if j < m then some true else none) = List.replicate m true := by
  have hcon : ∀ (k : Nat) (xs : List Nat), (∀ x ∈ xs, x < k) →
      xs.filterMap (fun j => if j < k + 1 then some true else none) =
        xs.filterMap (fun j => if j < k then some true else none) := by
    intro k xs hxs
    induction xs with
    | nil => simp
    | cons x xs' ih' =>
        have hxk := hxs x (by simp)
        have hxk1 : x < k + 1 := by omega
        simp only [List.filterMap_cons, hxk, hxk1, ↓reduceIte]
        exact congrArg (true :: ·) (ih' (fun y hy => hxs y (by simp [hy])))
  induction L generalizing m with
  | zero =>
      have : m = 0 := by omega
      subst this; simp
  | succ L ih =>
      rw [List.range_succ, List.filterMap_append]
      simp only [List.filterMap_cons, List.filterMap_nil]
      by_cases hml : m ≤ L
      · have hnot : ¬ (L < m) := by omega
        simp [hnot, ih m hml]
      · have hm_eq : m = L + 1 := by omega
        subst hm_eq
        have hf := hcon L (List.range L) (fun j hj => by simpa using hj)
        rw [hf, ih L (le_refl L)]
        have hlt : L < L + 1 := Nat.lt_succ_self L
        simp only [hlt, ↓reduceIte]
        rw [show [true] = List.replicate 1 true by rfl, ← List.replicate_add]

/-- Uniform clocked `BinaryMachine` non-deterministic polynomial time with oracle `O`
restricted to tally languages (`TALLY ∩ NP^O`, Hirsch `TR26-352` §2.4). -/
def InBM_Tally_NP_Oracle (O U : Word → Bool) : Prop :=
  InBM_Tally U ∧
  ∃ (M : ClockedOracleMachine) (cw kw : Nat),
    ∀ z : Word, U z = true ↔
      ∃ v : Word, v.length ≤ cw * (z.length + 1) ^ kw ∧
        M.eval O (pairPacket z v) = some true

/-- Destructive `StackBlock` indexing `rLst.getD (st rIdx).length false`, using `rFlag` (`[]` before/after). -/
def sbIndexBoolList (k : Nat) (rIdx rLst rFlag : Fin k) : StackBlock k 2 :=
  let loopBody : StackBlock k 2 :=
    sbIfPop rIdx
      (sbSeq1
        (sbIfPop rLst .nop (sbClear k rLst) (sbSeq1 (.push rFlag true) (sbClear k rLst)))
        (sbRet 0))
      (sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1))
      (sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1))
  sbSeq1 (.loop loopBody) (sbIfPop rFlag (sbRet 1) (sbRet 0) (sbRet 0))

/-- `SB` specification for `sbIndexBoolList`. -/
theorem sb_indexBoolList {k : Nat} {rIdx rLst rFlag : Fin k}
    (h12 : rIdx ≠ rLst) (h13 : rIdx ≠ rFlag) (h23 : rLst ≠ rFlag)
    (st : SBState k) (hrf : st rFlag = []) :
    SB (sbIndexBoolList k rIdx rLst rFlag) st
      (if (st rLst).getD (st rIdx).length false then 0 else 1)
      (sbUpd (sbUpd st rIdx []) rLst []) (3 * (st rIdx).length + 2 * (st rLst).length + 9) := by
  let loopBody : StackBlock k 2 :=
    sbIfPop rIdx
      (sbSeq1
        (sbIfPop rLst .nop (sbClear k rLst) (sbSeq1 (.push rFlag true) (sbClear k rLst)))
        (sbRet 0))
      (sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1))
      (sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1))
  have hloop : ∀ (idx lst : Word) (sa : SBState k), sa rIdx = idx → sa rLst = lst → sa rFlag = [] →
      SB (.loop loopBody) sa 0
        (sbUpd (sbUpd (sbUpd sa rIdx []) rLst []) rFlag (if lst.getD idx.length false then [true] else []))
        (3 * idx.length + 2 * lst.length + 6) := by
    intro idx
    induction idx with
    | nil =>
        intro lst sa hi hl hrf1
        cases lst with
        | nil =>
            have hstep := sb_loop_exit (sb_ifPop_empty
              (Bf := sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1))
              (Bt := sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1))
              hi (sb_seq1 (sb_ifPop_empty
                (Bf := sbClear k rLst) (Bt := sbSeq1 (.push rFlag true) (sbClear k rLst))
                hl (sb_nop sa)) (sb_ret (0 : Fin 2) sa)))
            have hst : sbUpd (sbUpd (sbUpd sa rIdx []) rLst []) rFlag [] = sa := by
              funext r
              by_cases h3 : r = rFlag; · subst h3; simp [sbUpd, hrf1]
              by_cases h2 : r = rLst; · subst h2; simp [sbUpd, h3, hl]
              by_cases h1 : r = rIdx; · subst h1; simp [sbUpd, h2, h3, hi]
              simp [sbUpd, h1, h2, h3]
            simp only [List.length_nil, List.getD_nil, Bool.false_eq_true, ↓reduceIte]
            rw [hst]; exact sb_weaken hstep (by omega)
        | cons b tl =>
            cases b with
            | false =>
                have hc := sb_clear rLst (sbUpd sa rLst tl)
                have hstep := sb_loop_exit (sb_ifPop_empty
                  (Bf := sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1))
                  (Bt := sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1))
                  hi (sb_seq1 (sb_ifPop_false (B0 := .nop)
                    (Bt := sbSeq1 (.push rFlag true) (sbClear k rLst)) hl hc)
                    (sb_ret (0 : Fin 2) _)))
                have hst : sbUpd (sbUpd sa rLst tl) rLst [] =
                    sbUpd (sbUpd (sbUpd sa rIdx []) rLst []) rFlag [] := by
                  funext r
                  by_cases h3 : r = rFlag
                  · subst h3; rw [sbUpd_ne _ h23.symm, sbUpd_ne _ h23.symm, sbUpd_self, hrf1]
                  by_cases h2 : r = rLst
                  · subst h2; rw [sbUpd_self, sbUpd_ne _ h3, sbUpd_self]
                  by_cases h1 : r = rIdx
                  · subst h1; rw [sbUpd_ne _ h2, sbUpd_ne _ h2, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_self, hi]
                  · rw [sbUpd_ne _ h2, sbUpd_ne _ h2, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_ne _ h1]
                simp only [List.length_nil, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte]
                rw [hst] at hstep
                have hlen : (sbUpd sa rLst tl rLst).length = tl.length := by simp [sbUpd]
                rw [hlen] at hstep
                exact sb_weaken hstep (by simp; omega)
            | true =>
                have hp := sb_push rFlag true (sbUpd sa rLst tl)
                have hfl : sbUpd sa rLst tl rFlag = [] := by rw [sbUpd_ne _ h23.symm, hrf1]
                rw [hfl] at hp
                have hc := sb_clear rLst (sbUpd (sbUpd sa rLst tl) rFlag [true])
                have hbody := sb_seq1 (sb_ifPop_true (B0 := .nop) (Bf := sbClear k rLst) hl
                  (sb_seq1 hp hc)) (sb_ret (0 : Fin 2) _)
                have hstep := sb_loop_exit (sb_ifPop_empty
                  (Bf := sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1))
                  (Bt := sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1))
                  hi hbody)
                have hst : sbUpd (sbUpd (sbUpd sa rLst tl) rFlag [true]) rLst [] =
                    sbUpd (sbUpd (sbUpd sa rIdx []) rLst []) rFlag [true] := by
                  funext r
                  by_cases h3 : r = rFlag
                  · subst h3; rw [sbUpd_ne _ h23.symm, sbUpd_self, sbUpd_self]
                  by_cases h2 : r = rLst
                  · subst h2; rw [sbUpd_self, sbUpd_ne _ h3, sbUpd_self]
                  by_cases h1 : r = rIdx
                  · subst h1; rw [sbUpd_ne _ h2, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_ne _ h3,
                      sbUpd_ne _ h2, sbUpd_self, hi]
                  · rw [sbUpd_ne _ h2, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_ne _ h1]
                simp only [List.length_nil, List.getD_cons_zero, ↓reduceIte]
                rw [hst] at hstep
                have hlen : (sbUpd (sbUpd sa rLst tl) rFlag [true] rLst).length = tl.length := by
                  rw [sbUpd_ne _ h23, sbUpd_self]
                rw [hlen] at hstep
                exact sb_weaken hstep (by simp; omega)
    | cons b idx' ih =>
        intro lst sa hi hl hrf1
        cases lst with
        | nil =>
            have hc := sb_clear rIdx (sbUpd sa rIdx idx')
            have hl2 : sbUpd sa rIdx idx' rLst = [] := by simp [sbUpd, h12.symm, hl]
            have hpop2 := sb_ifPop_empty (Bf := sbRet 1) (Bt := sbRet 1) hl2
              (sb_seq1 hc (sb_ret (0 : Fin 2) _))
            have hpop1 : SB loopBody sa 0 (sbUpd (sbUpd sa rIdx idx') rIdx [])
                (1 + (1 + (2 * (sbUpd sa rIdx idx' rIdx).length + 2 + 1))) := by
              cases b with
              | false =>
                  exact sb_ifPop_false
                    (B0 := sbSeq1 (sbIfPop rLst .nop (sbClear k rLst) (sbSeq1 (.push rFlag true) (sbClear k rLst)))
                      (sbRet 0))
                    (Bt := sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1)) hi hpop2
              | true =>
                  exact sb_ifPop_true
                    (B0 := sbSeq1 (sbIfPop rLst .nop (sbClear k rLst) (sbSeq1 (.push rFlag true) (sbClear k rLst)))
                      (sbRet 0))
                    (Bf := sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet 0)) (sbRet 1) (sbRet 1)) hi hpop2
            have hstep := sb_loop_exit hpop1
            have hst : sbUpd (sbUpd sa rIdx idx') rIdx [] =
                sbUpd (sbUpd (sbUpd sa rIdx []) rLst []) rFlag [] := by
              funext r
              by_cases h3 : r = rFlag
              · subst h3; rw [sbUpd_ne _ h13.symm, sbUpd_ne _ h13.symm, hrf1, sbUpd_self]
              by_cases h2 : r = rLst
              · subst h2; rw [sbUpd_ne _ h12.symm, sbUpd_ne _ h12.symm, hl, sbUpd_ne _ h3, sbUpd_self]
              by_cases h1 : r = rIdx
              · subst h1; rw [sbUpd_self, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_self]
              · rw [sbUpd_ne _ h1, sbUpd_ne _ h1, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_ne _ h1]
            simp only [List.length_cons, List.getD_nil, Bool.false_eq_true, ↓reduceIte]
            rw [hst] at hstep
            have hlen : (sbUpd sa rIdx idx' rIdx).length = idx'.length := by simp [sbUpd]
            rw [hlen] at hstep
            exact sb_weaken hstep (by simp; omega)
        | cons b' lst' =>
            let sb1 := sbUpd (sbUpd sa rIdx idx') rLst lst'
            have hs := ih lst' sb1 (by dsimp [sb1]; rw [sbUpd_ne _ h12, sbUpd_self])
              (by dsimp [sb1]; rw [sbUpd_self])
              (by dsimp [sb1]; rw [sbUpd_ne _ h23.symm, sbUpd_ne _ h13.symm, hrf1])
            have hl2 : sbUpd sa rIdx idx' rLst = b' :: lst' := by simp [sbUpd, h12.symm, hl]
            have hpop2 : SB (sbIfPop rLst (sbSeq1 (sbClear k rIdx) (sbRet (0 : Fin 2)))
                  (sbRet (1 : Fin 2)) (sbRet (1 : Fin 2)))
                (sbUpd sa rIdx idx') 1 sb1 2 := by
              cases b' with
              | false =>
                  exact sb_ifPop_false (B0 := sbSeq1 (sbClear k rIdx) (sbRet (0 : Fin 2)))
                    (Bt := sbRet (1 : Fin 2)) hl2 (sb_ret (1 : Fin 2) sb1)
              | true =>
                  exact sb_ifPop_true (B0 := sbSeq1 (sbClear k rIdx) (sbRet (0 : Fin 2)))
                    (Bf := sbRet (1 : Fin 2)) hl2 (sb_ret (1 : Fin 2) sb1)
            have hpop1 : SB loopBody sa 1 sb1 3 := by
              cases b with
              | false => exact sb_ifPop_false hi hpop2
              | true => exact sb_ifPop_true hi hpop2
            have hstep := sb_loop_step hpop1 hs
            have hst : sbUpd (sbUpd (sbUpd sb1 rIdx []) rLst []) rFlag
                (if lst'.getD idx'.length false then [true] else []) =
                sbUpd (sbUpd (sbUpd sa rIdx []) rLst []) rFlag
                  (if (b' :: lst').getD (b :: idx').length false then [true] else []) := by
              simp only [List.length_cons, List.getD_cons_succ]
              funext r
              by_cases h3 : r = rFlag; · subst h3; simp [sbUpd]
              by_cases h2 : r = rLst; · subst h2; simp [sbUpd, h3]
              by_cases h1 : r = rIdx; · subst h1; simp [sbUpd, h2, h3]
              simp [sb1, sbUpd, h1, h2, h3]
            rw [hst] at hstep
            exact sb_weaken hstep (by simp; omega)
  have hl := hloop (st rIdx) (st rLst) st rfl rfl hrf
  have hst_clean : sbUpd (sbUpd (sbUpd (sbUpd st rIdx []) rLst []) rFlag
      (if (st rLst).getD (st rIdx).length false then [true] else [])) rFlag [] =
      sbUpd (sbUpd st rIdx []) rLst [] := by
    funext r
    by_cases h3 : r = rFlag; · subst h3; simp [sbUpd, h13.symm, h23.symm, hrf]
    by_cases h2 : r = rLst; · subst h2; simp [sbUpd, h3]
    by_cases h1 : r = rIdx; · subst h1; simp [sbUpd, h2, h3]
    simp [sbUpd, h1, h2, h3]
  cases hval : (st rLst).getD (st rIdx).length false with
  | false =>
      simp only [hval, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      have hfl : sbUpd (sbUpd (sbUpd st rIdx []) rLst []) rFlag [] rFlag = [] := by simp [sbUpd]
      have hfin := sb_seq1 hl (sb_ifPop_empty (Bf := sbRet 0) (Bt := sbRet 0) hfl (sb_ret (1 : Fin 2) _))
      have hst' : sbUpd (sbUpd (sbUpd st rIdx []) rLst []) rFlag [] = sbUpd (sbUpd st rIdx []) rLst [] := by
        funext r
        by_cases h3 : r = rFlag; · subst h3; simp [sbUpd, h13.symm, h23.symm, hrf]
        by_cases h2 : r = rLst; · subst h2; simp [sbUpd, h3]
        by_cases h1 : r = rIdx; · subst h1; simp [sbUpd, h2, h3]
        simp [sbUpd, h1, h2, h3]
      rw [hst'] at hfin
      exact sb_weaken hfin (by omega)
  | true =>
      simp only [hval, ↓reduceIte] at hl hst_clean ⊢
      have hfl : sbUpd (sbUpd (sbUpd st rIdx []) rLst []) rFlag [true] rFlag = [true] := by simp [sbUpd]
      have hfin := sb_seq1 hl (sb_ifPop_true (B0 := sbRet 1) (Bf := sbRet 0) hfl (sb_ret (0 : Fin 2) _))
      rw [hst_clean] at hfin
      exact sb_weaken hfin (by omega)

/-- Preserving `StackBlock` oracle lookup for tally prefix table stored in register `24` against query in `14`. -/
def sbTallyLookup (k : Nat) : StackBlock (k + 25) 2 :=
  let rQcp : Fin (k + 25) := ⟨0, by omega⟩
  let rTcp : Fin (k + 25) := ⟨1, by omega⟩
  let rFlag : Fin (k + 25) := ⟨2, by omega⟩
  let rQ : Fin (k + 25) := ⟨14, by omega⟩
  let rScr : Fin (k + 25) := ⟨15, by omega⟩
  let rTbl : Fin (k + 25) := ⟨24, by omega⟩
  sbSeq1 (sbCopyWord (k + 25) rQ rQcp rScr)
    (sbSeq2 (sbAllTrueDestr (k + 25) rQcp rFlag)
      (sbSeq1 (sbCopyWord (k + 25) rQ rQcp rScr)
        (sbSeq1 (sbCopyWord (k + 25) rTbl rTcp rScr)
          (sbIndexBoolList (k + 25) rQcp rTcp rFlag)))
      (sbRet 1))

/-- `SB` specification for `sbTallyLookup`. -/
theorem sb_tallyLookup (k : Nat) (sa : SBState (k + 25))
    (h0 : ∀ r : Fin (k + 25), r.val < 12 → sa r = [])
    (hm : ∀ r : Fin (k + 25), 15 ≤ r.val → r.val < 23 → sa r = []) :
    let q := sa ⟨14, by omega⟩
    let tbl := sa ⟨24, by omega⟩
    let res := decide (q = List.replicate q.length true) && tbl.getD q.length false
    SB (sbTallyLookup k) sa (if res then 0 else 1) sa (24 * (q.length + tbl.length + 2)) := by
  intro q tbl res
  let rQcp : Fin (k + 25) := ⟨0, by omega⟩
  let rTcp : Fin (k + 25) := ⟨1, by omega⟩
  let rFlag : Fin (k + 25) := ⟨2, by omega⟩
  let rQ : Fin (k + 25) := ⟨14, by omega⟩
  let rScr : Fin (k + 25) := ⟨15, by omega⟩
  let rTbl : Fin (k + 25) := ⟨24, by omega⟩
  have ec1 := sb_copyWord (src := rQ) (dst := rQcp) (scr := rScr)
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    sa (hm rScr (by simp [rScr]) (by simp [rScr]))
  let s1 := sbUpd sa rQcp q
  have hs1_eq : sbUpd sa rQcp (sa rQ ++ sa rQcp) = s1 := by
    have h0' : sa rQcp = [] := h0 rQcp (by simp [rQcp])
    simp [s1, h0', q, rQ]
  rw [hs1_eq] at ec1
  have ea := sb_allTrueDestr (rIn := rQcp) (rFlag := rFlag) (mkFin_ne' (by decide)) s1
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide))]; exact h0 rFlag (by simp [rFlag]))
  let s2 := sbUpd s1 rQcp []
  have hs2_eq : s2 = sa := by
    funext r
    by_cases h1 : r = rQcp; · subst h1; simp [s2, h0 rQcp (by simp [rQcp])]
    simp [s2, s1, sbUpd, h1]
  have hs1_q : s1 rQcp = q := by simp [s1]
  change SB _ s1 _ s2 _ at ea
  rw [hs1_q, hs2_eq] at ea
  by_cases hrep : q = List.replicate q.length true
  · have hdec : decide (q = List.replicate q.length true) = true := decide_eq_true hrep
    rw [hdec] at ea
    have ec2 := sb_copyWord (src := rQ) (dst := rQcp) (scr := rScr)
      (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
      sa (hm rScr (by simp [rScr]) (by simp [rScr]))
    rw [hs1_eq] at ec2
    have ec3 := sb_copyWord (src := rTbl) (dst := rTcp) (scr := rScr)
      (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
      s1 (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide))]; exact hm rScr (by simp [rScr]) (by simp [rScr]))
    let s3 := sbUpd s1 rTcp tbl
    have hs3_eq : sbUpd s1 rTcp (s1 rTbl ++ s1 rTcp) = s3 := by
      have h1' : s1 rTcp = [] := by
        dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide))]; exact h0 rTcp (by simp [rTcp])
      have ht' : s1 rTbl = tbl := by dsimp [s1, tbl]; rw [sbUpd_ne _ (mkFin_ne' (by decide))]
      rw [ht', h1', List.append_nil]
    rw [hs3_eq] at ec3
    have ei := sb_indexBoolList (rIdx := rQcp) (rLst := rTcp) (rFlag := rFlag)
      (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
      s3 (by
        dsimp [s3, s1]
        rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]
        exact h0 rFlag (by simp [rFlag]))
    have hs3_idx : s3 rQcp = q := by
      dsimp [s3, s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_self]
    have hs3_lst : s3 rTcp = tbl := by simp [s3]
    have hs3_cl : sbUpd (sbUpd s3 rQcp []) rTcp [] = sa := by
      funext r
      by_cases h2 : r = rTcp; · subst h2; simp [h0 rTcp (by simp [rTcp])]
      by_cases h1 : r = rQcp; · subst h1; simp [h2, h0 rQcp (by simp [rQcp])]
      simp [s3, s1, sbUpd, h1, h2]
    rw [hs3_idx, hs3_lst, hs3_cl] at ei
    have hres : res = tbl.getD q.length false := by dsimp [res]; rw [hdec]; rfl
    rw [hres]
    have hq_len1 : (sa rQ).length = q.length := rfl
    have ht_len1 : (s1 rTbl).length = tbl.length := by
      dsimp [s1, tbl]; rw [sbUpd_ne _ (mkFin_ne' (by decide))]
    have htot := sb_seq1 ec1 (sb_seq2_0 (B₁ := sbRet 1) ea (sb_seq1 ec2 (sb_seq1 ec3 ei)))
    rw [hq_len1, ht_len1] at htot
    exact sb_weaken htot (by omega)
  · have hdec : decide (q = List.replicate q.length true) = false := decide_eq_false hrep
    rw [hdec] at ea
    simp only [Bool.false_eq_true, ↓reduceIte] at ea
    have hres : res = false := by dsimp [res]; rw [hdec]; rfl
    rw [hres]
    have hq_len1 : (sa rQ).length = q.length := rfl
    have hbd : 7 * (sa rQ).length + 5 + (3 * q.length + 5 + 1) ≤ 24 * (q.length + tbl.length + 2) := by
      rw [hq_len1]; omega
    exact sb_weaken (sb_seq1 ec1 (sb_seq2_1 ea (sb_ret (1 : Fin 2) sa))) hbd

private theorem mkTallyQueryPreds (usePairLen : Bool) :
    ∃ p_qcont p_qbit : BinaryMachine.Program, ∃ cq kq : Nat,
      (∀ w : Word, BinaryMachine.evaluate p_qbit w (bmClock cq kq w) = some true) ∧
      (∀ pkt ans j : Word,
        BinaryMachine.evaluate p_qcont (triplePacket pkt ans j)
          (bmClock cq kq (triplePacket pkt ans j)) =
          some (if usePairLen then
            match unpackPairProof pkt with
            | some (_, lenW) => decide (j.length + 1 ≤ lenW.length)
            | none => false
          else decide (j.length + 1 ≤ ans.length))) := by
  obtain ⟨p_qbit, cb, kb, hqb⟩ := sbCompileDecider 0 (sbRet (1 : Fin 2)) (fun _ => true) 1 0
    (fun w => ⟨_, sb_weaken (sb_ret (1 : Fin 2) _) (by simp)⟩)
  let rIn : Fin 21 := ⟨12, by omega⟩
  let rPkt : Fin 21 := ⟨13, by omega⟩
  let rTmp : Fin 21 := ⟨14, by omega⟩
  let rAns : Fin 21 := ⟨15, by omega⟩
  let rJ : Fin 21 := ⟨16, by omega⟩
  let rX : Fin 21 := ⟨17, by omega⟩
  let rLen : Fin 21 := ⟨18, by omega⟩
  let rScr : Fin 21 := ⟨19, by omega⟩
  let tailB : StackBlock 21 2 :=
    if usePairLen then
      sbSeq2 (sbUnpackPairTotal 21 rPkt rX rLen rScr)
        (sbSeq1 (.push rJ true) (sbSeq2 (sbUnaryLeClean 21 rJ rLen rScr) (sbRet 1) (sbRet 0)))
        (sbRet 0)
    else
      sbSeq1 (.push rJ true) (sbSeq2 (sbUnaryLeClean 21 rJ rAns rScr) (sbRet 1) (sbRet 0))
  let contB : StackBlock 21 2 :=
    sbSeq2 (sbUnpackPairTotal 21 rIn rPkt rTmp rScr)
      (sbSeq2 (sbUnpackPairTotal 21 rTmp rAns rJ rScr) tailB (sbRet 0))
      (sbRet 0)
  let fn : Word → Bool := fun w =>
    match unpackPairProof w with
    | some (pkt, rest) =>
        match unpackPairProof rest with
        | some (ans, j) =>
            if usePairLen then
              match unpackPairProof pkt with
              | some (_, lenW) => decide (j.length + 1 ≤ lenW.length)
              | none => false
            else decide (j.length + 1 ≤ ans.length)
        | none => false
    | none => false
  obtain ⟨p_qcont, cc, kc, hqc⟩ := sbCompileDecider 6 contB fn 70 1 (fun w => by
    let st0 : SBState 21 := fun i => if i.val = 12 then w else []
    obtain ⟨s1_raw, eu1, hs1_some, _⟩ := sb_unpackPairTotal (k := 21) (pkt := rIn)
      (rU := rPkt) (rV := rTmp) (rScr := rScr)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      st0 rfl rfl rfl
    cases h1 : unpackPairProof w with
    | none =>
        have hw12 : st0 rIn = w := rfl
        rw [hw12, h1] at eu1
        simp only [fn, h1, Bool.false_eq_true, ↓reduceIte]
        exact ⟨s1_raw, sb_weaken (sb_seq2_1 eu1 (sb_ret (0 : Fin 2) s1_raw))
          (by simp only [Nat.pow_one]; omega)⟩
    | some pr1 =>
        rcases pr1 with ⟨pkt, rest⟩
        have hw12 : st0 rIn = w := rfl
        have hlen1 := unpackPairProof_len_le' h1
        rw [hw12, h1] at eu1
        let s1 := sbUpd (sbUpd (sbUpd st0 rIn []) rPkt pkt) rTmp rest
        rw [hs1_some pkt rest h1] at eu1
        obtain ⟨s2_raw, eu2, hs2_some, _⟩ := sb_unpackPairTotal (k := 21) (pkt := rTmp)
          (rU := rAns) (rV := rJ) (rScr := rScr)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s1
          (by dsimp [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl)
          (by dsimp [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl)
          (by dsimp [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl)
        cases h2 : unpackPairProof rest with
        | none =>
            have hs1_t : s1 rTmp = rest := by simp [s1]
            rw [hs1_t, h2] at eu2
            simp only [fn, h1, h2, Bool.false_eq_true, ↓reduceIte]
            exact ⟨s2_raw, sb_weaken (sb_seq2_0 eu1 (sb_seq2_1 eu2 (sb_ret (0 : Fin 2) s2_raw)))
              (by simp only [Nat.pow_one]; omega)⟩
        | some pr2 =>
            rcases pr2 with ⟨ans, j⟩
            have hlen2 := unpackPairProof_len_le' h2
            have hs1_t : s1 rTmp = rest := by simp [s1]
            rw [hs1_t, h2] at eu2
            let s2 := sbUpd (sbUpd (sbUpd s1 rTmp []) rAns ans) rJ j
            rw [hs2_some ans j h2] at eu2
            cases usePairLen with
            | false =>
                dsimp only [contB, tailB] at *
                simp only [Bool.false_eq_true, ↓reduceIte] at *
                have ep := sb_push rJ true s2
                let s3 := sbUpd s2 rJ (true :: j)
                have hs3_eq : sbUpd s2 rJ (true :: s2 rJ) = s3 := by simp [s3, s2]
                rw [hs3_eq] at ep
                have el := sb_unaryLeClean (k := 21) (rA := rJ) (rB := rAns) (rScr := rScr)
                  (by decide) (by decide) (by decide) s3
                  (by dsimp [s3, s2, s1, st0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl)
                have hs3_j : (s3 rJ).length = j.length + 1 := by simp [s3]
                have hs3_a : (s3 rAns).length = ans.length := by
                  dsimp [s3, s2]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
                rw [hs3_j, hs3_a] at el
                have hbd : 20 * (st0 rIn).length + 30 + (20 * (s1 rTmp).length + 30 +
                    (1 + (6 * (j.length + 1) + 4 * ans.length + 14 + 1))) ≤ 70 * (w.length + 2) ^ 1 := by
                  rw [hw12, hs1_t]; simp only [Nat.pow_one]; omega
                simp only [fn, h1, h2]
                by_cases hle : j.length + 1 ≤ ans.length
                · have hd := decide_eq_true hle
                  rw [hd]
                  simp only [hle, ↓reduceIte] at el
                  exact ⟨_, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq1 ep (sb_seq2_0 el
                    (sb_ret (1 : Fin 2) _))))) hbd⟩
                · have hd := decide_eq_false hle
                  rw [hd]
                  simp only [hle, ↓reduceIte] at el
                  exact ⟨_, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq1 ep (sb_seq2_1 el
                    (sb_ret (0 : Fin 2) _))))) hbd⟩
            | true =>
                dsimp only [contB, tailB] at *
                simp only [↓reduceIte] at *
                obtain ⟨s3_raw, eu3, hs3_some, _⟩ := sb_unpackPairTotal (k := 21) (pkt := rPkt)
                  (rU := rX) (rV := rLen) (rScr := rScr)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s2
                  (by dsimp [s2, s1, st0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide)]; rfl)
                  (by dsimp [s2, s1, st0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide)]; rfl)
                  (by dsimp [s2, s1, st0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide)]; rfl)
                have hs2_p : s2 rPkt = pkt := by
                  dsimp [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
                rw [hs2_p] at eu3
                cases h3 : unpackPairProof pkt with
                | none =>
                    rw [h3] at eu3
                    simp only [fn, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨s3_raw, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_1 eu3
                      (sb_ret (0 : Fin 2) s3_raw)))) (by simp only [Nat.pow_one]; omega)⟩
                | some pr3 =>
                    rcases pr3 with ⟨x, lenW⟩
                    have hlen3 := unpackPairProof_len_le' h3
                    rw [h3] at eu3
                    let s3 := sbUpd (sbUpd (sbUpd s2 rPkt []) rX x) rLen lenW
                    rw [hs3_some x lenW h3] at eu3
                    have ep := sb_push rJ true s3
                    let s4 := sbUpd s3 rJ (true :: j)
                    have hs4_eq : sbUpd s3 rJ (true :: s3 rJ) = s4 := by
                      have : s3 rJ = j := by
                        dsimp [s3, s2]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                          sbUpd_ne _ (by decide), sbUpd_self]
                      rw [this]
                    rw [hs4_eq] at ep
                    have el := sb_unaryLeClean (k := 21) (rA := rJ) (rB := rLen) (rScr := rScr)
                      (by decide) (by decide) (by decide) s4
                      (by dsimp [s4, s3, s2, s1, st0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                        sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                        sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                        sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl)
                    have hs4_j : (s4 rJ).length = j.length + 1 := by simp [s4]
                    have hs4_l : (s4 rLen).length = lenW.length := by
                      dsimp [s4, s3]; rw [sbUpd_ne _ (by decide), sbUpd_self]
                    rw [hs4_j, hs4_l] at el
                    have hbd : 20 * (st0 rIn).length + 30 + (20 * (s1 rTmp).length + 30 +
                        (20 * pkt.length + 30 + (1 + (6 * (j.length + 1) + 4 * lenW.length + 14 + 1)))) ≤
                        70 * (w.length + 2) ^ 1 := by
                      rw [hw12, hs1_t]; simp only [Nat.pow_one]; omega
                    simp only [fn, h1, h2, h3]
                    by_cases hle : j.length + 1 ≤ lenW.length
                    · have hd := decide_eq_true hle
                      rw [hd]
                      simp only [hle, ↓reduceIte] at el
                      exact ⟨_, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 eu3 (sb_seq1 ep
                        (sb_seq2_0 el (sb_ret (1 : Fin 2) _)))))) hbd⟩
                    · have hd := decide_eq_false hle
                      rw [hd]
                      simp only [hle, ↓reduceIte] at el
                      exact ⟨_, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 eu3 (sb_seq1 ep
                        (sb_seq2_1 el (sb_ret (0 : Fin 2) _)))))) hbd⟩)
  let cq := max cb cc
  let kq := max kb kc
  refine ⟨p_qcont, p_qbit, cq, kq, ?_, ?_⟩
  · intro w
    exact evaluate_mono' (bmClock_mono' (le_max_left cb cc) (le_max_left kb kc) w) (hqb w)
  · intro pkt ans j
    have hev := evaluate_mono' (bmClock_mono' (le_max_right cb cc) (le_max_right kb kc)
      (triplePacket pkt ans j)) (hqc (triplePacket pkt ans j))
    rw [hev]
    simp [fn, triplePacket, pairPacket, unpackPairProof_pairProof]

/-- Builds a clocked `ClockedOracleMachine` querying an oracle on `1^0, 1^1, ..., 1^{Q-1}`
where `Q = (cH + 1) * (|x| + 1)^kH`, evaluating either adaptively (`nonAdaptive = false`)
or non-adaptively (`nonAdaptive = true`) via `p_dec` on `(x, tbl)`. -/
theorem buildTallyQueryMachine (nonAdaptive : Bool) (p_dec : BinaryMachine.Program) (cd kd cH kH : Nat) :
    ∃ M : ClockedOracleMachine,
      M.queryCount = (fun x => (cH + 1) * (x.length + 1) ^ kH) ∧
      M.maxQueryLen = (fun x => (cH + 1) * (x.length + 1) ^ kH) ∧
      ∀ (O : Word → Bool) (x : Word),
        let tbl := (List.range ((cH + 1) * (x.length + 1) ^ kH)).map (fun r => O (List.replicate r true))
        (if nonAdaptive then M.evalNonAdaptive O x else M.eval O x) =
          BinaryMachine.evaluate p_dec (pairPacket x tbl) (bmClock cd kd (pairPacket x tbl)) := by
  obtain ⟨p_qcont, p_qbit, cq, kq, hqb, hqc⟩ := mkTallyQueryPreds nonAdaptive
  let M : ClockedOracleMachine :=
    { p_qcont := p_qcont, p_qbit := p_qbit, p_dec := p_dec, cq := cq, kq := kq,
      cQ := cH + 1, kQ := kH, cL := cH + 1, kL := kH, cd := cd, kd := kd }
  refine ⟨M, rfl, rfl, fun O x => ?_⟩
  let Q := (cH + 1) * (x.length + 1) ^ kH
  cases nonAdaptive with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hb : ∀ (O' : Word → Bool) (r : Nat), r ≤ Q →
          bmOracleAnswers p_qcont p_qbit cq kq Q O' x r =
            (List.range r).map (fun m => O' (List.replicate m true)) := by
        intro O' r hr
        induction r with
        | zero => simp [bmOracleAnswers.eq_1]
        | succ r ih =>
            have hprev := ih (by omega)
            have hlen_prev : (bmOracleAnswers p_qcont p_qbit cq kq Q O' x r).length = r :=
              bmOracleAnswers_length_eq _ _ _ _ _ _ _ _
            have hq : bmBuildQuery p_qcont p_qbit cq kq Q x
                (bmOracleAnswers p_qcont p_qbit cq kq Q O' x r) = List.replicate r true := by
              simp only [bmBuildQuery]
              have hfn : (fun j =>
                  let qpkt := triplePacket x (bmOracleAnswers p_qcont p_qbit cq kq Q O' x r)
                    (List.replicate j true)
                  if BinaryMachine.evaluate p_qcont qpkt (bmClock cq kq qpkt) = some true then
                    some (decide (BinaryMachine.evaluate p_qbit qpkt (bmClock cq kq qpkt) = some true))
                  else none) = (fun j => if j < r then some true else none) := by
                funext j
                simp only []
                rw [hqc x (bmOracleAnswers p_qcont p_qbit cq kq Q O' x r) (List.replicate j true)]
                simp only [Bool.false_eq_true, ↓reduceIte, hlen_prev, List.length_replicate]
                by_cases hlt : j + 1 ≤ r
                · have hlt' : j < r := by omega
                  simp [hlt, hlt', hqb]
                · have hlt' : ¬ (j < r) := by omega
                  simp [hlt, hlt']
              rw [hfn]
              exact filterMap_lt_eq_replicate Q r (by omega)
            rw [bmOracleAnswers.eq_2, hq, hprev, List.range_succ, List.map_append, List.map_singleton]
      simp only [ClockedOracleMachine.eval, bmOracleEval, M]
      change BinaryMachine.evaluate p_dec (pairPacket x (bmOracleAnswers p_qcont p_qbit cq kq Q O x Q))
        (bmClock cd kd (pairPacket x (bmOracleAnswers p_qcont p_qbit cq kq Q O x Q))) = _
      rw [hb O Q (le_refl Q)]
  | true =>
      simp only [↓reduceIte]
      have hna : M.nonAdaptiveQueries x = (List.range Q).map (fun r => List.replicate r true) := by
        simp only [ClockedOracleMachine.nonAdaptiveQueries, M, ClockedOracleMachine.queryCount,
          ClockedOracleMachine.maxQueryLen]
        apply List.ext_getElem (by dsimp [M, Q]; simp)
        intro r hr1 hr2
        simp only [List.getElem_map, List.getElem_range]
        have hr_le : r ≤ Q := by simp only [List.length_map, List.length_range] at hr1; omega
        simp only [bmBuildQuery]
        have hfn : (fun j =>
            let qpkt := triplePacket (pairPacket x (List.replicate r true)) [] (List.replicate j true)
            if BinaryMachine.evaluate p_qcont qpkt (bmClock cq kq qpkt) = some true then
              some (decide (BinaryMachine.evaluate p_qbit qpkt (bmClock cq kq qpkt) = some true))
            else none) = (fun j => if j < r then some true else none) := by
          funext j
          simp only []
          rw [hqc (pairPacket x (List.replicate r true)) [] (List.replicate j true)]
          simp only [↓reduceIte, pairPacket, unpackPairProof_pairProof, List.length_replicate]
          by_cases hlt : j + 1 ≤ r
          · have hlt' : j < r := by omega
            simp [hlt, hlt', hqb]
          · have hlt' : ¬ (j < r) := by omega
            simp [hlt, hlt']
        rw [hfn]
        exact filterMap_lt_eq_replicate Q r hr_le
      simp only [ClockedOracleMachine.evalNonAdaptive]
      rw [hna, List.map_map]
      rfl

/-- Runs `BinaryMachine.evaluate p (st rArg) (ct * ((st rFuelArg).length + 1)^kt)` with explicit
fuel register while clearing `0..11` and preserving `12..k+11`. -/
def sbRunFuelBM (p : BinaryMachine.Program) (ct kt k : Nat)
    (rArg rFuelArg : Fin (k + 12)) : StackBlock (k + 12) 3 :=
  let r0 : Fin (k + 12) := ⟨0, by omega⟩
  let r1 : Fin (k + 12) := ⟨1, by omega⟩
  let r7 : Fin (k + 12) := ⟨7, by omega⟩
  let r8 : Fin (k + 12) := ⟨8, by omega⟩
  let r9 : Fin (k + 12) := ⟨9, by omega⟩
  let r10 : Fin (k + 12) := ⟨10, by omega⟩
  let sim : StackBlock (k + 12) 3 := by simpa [Nat.add_assoc] using sbSimBM p (k + 5)
  let clr : StackBlock (k + 12) 1 := by simpa [Nat.add_assoc] using sbClearSimRegs (k + 5)
  sbSeq1 (sbCopyWord (k + 12) rArg r0 r1)
    (sbSeq1 (sbPolyP (k + 12) ct kt 1 rFuelArg r1 r7 r8 r9 r10)
      (sbSeq3 sim
        (sbSeq1 clr (sbRet 0))
        (sbSeq1 clr (sbRet 1))
        (sbSeq1 clr (sbRet 2))))

private theorem wordsTotalLen_set_cons' (ws : List Word) (i : Nat) (b : Bool) (tl : Word)
    (hi : i < ws.length) (hw : ws[i] = b :: tl) :
    wordsTotalLen (ws.set i tl) ≤ wordsTotalLen ws := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at hw
          simp only [List.set_cons_zero, wordsTotalLen, hw, List.length_cons]
          omega
      | succ i =>
          simp only [List.getElem_cons_succ] at hw
          simp only [List.set_cons_succ, wordsTotalLen]
          have := ih i (by simpa using hi) hw
          omega

private theorem wordsTotalLen_set_push' (ws : List Word) (i : Nat) (b : Bool) :
    wordsTotalLen (ws.set i (b :: ws[i]!)) ≤ wordsTotalLen ws + 1 := by
  induction ws generalizing i with
  | nil => simp [wordsTotalLen]
  | cons w ws ih =>
      cases i with
      | zero => simp [wordsTotalLen]; omega
      | succ i =>
          simp only [List.set_cons_succ, wordsTotalLen, List.getElem!_cons_succ]
          have := ih i
          omega

private theorem stackExec_wordsTotalLen_le' {k m : Nat} {B : StackBlock k m}
    {xs ys : List Word} {q : Fin m} {s pk : Nat}
    (h : StackExec k B xs q ys s pk) :
    wordsTotalLen ys ≤ wordsTotalLen xs + s := by
  induction h with
  | nop _ => omega
  | push r b regs hlen =>
      have h' := wordsTotalLen_set_push' regs r.val b
      have heq : regs[r.val]' (by omega) = regs[r.val]! := by simp [hlen]
      simpa [heq] using h'
  | pop_empty _ _ _ => omega
  | pop_cons r regs hlen b tl hhd =>
      have h' := wordsTotalLen_set_cons' regs r.val b tl (by omega) (by simpa using hhd)
      omega
  | seq _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 => omega
  | retarget _ _ _ _ _ _ _ _ ih => omega
  | loop_exit _ _ _ _ _ _ ih => omega
  | loop_step _ _ _ _ _ _ _ _ _ _ ih1 ih2 => omega

private theorem wordsTotalLen_split7' {k : Nat} (st : SBState (k + 7)) :
    wordsTotalLen (List.ofFn st) =
      (st ⟨0, by omega⟩).length + (st ⟨1, by omega⟩).length + (st ⟨2, by omega⟩).length +
      (st ⟨3, by omega⟩).length + (st ⟨4, by omega⟩).length + (st ⟨5, by omega⟩).length +
      (st ⟨6, by omega⟩).length + wordsTotalLen (List.ofFn fun i : Fin k => st ⟨i.val + 7, by omega⟩) := by
  have hof : ∀ n (f : Fin (n + 1) → Word),
      wordsTotalLen (List.ofFn f) = (f 0).length + wordsTotalLen (List.ofFn fun i : Fin n => f i.succ) := by
    intro n f; simp [List.ofFn_succ, wordsTotalLen]
  rw [hof (k + 6) st, hof (k + 5), hof (k + 4), hof (k + 3), hof (k + 2), hof (k + 1), hof k]
  have htail : (fun i : Fin k => st ⟨i.val + 7, by omega⟩) =
      (fun i : Fin k => st i.succ.succ.succ.succ.succ.succ.succ) := by
    funext i; apply congrArg st; exact Fin.ext (by simp)
  rw [htail]
  change (st ⟨0, by omega⟩).length + ((st ⟨1, by omega⟩).length + ((st ⟨2, by omega⟩).length +
      ((st ⟨3, by omega⟩).length + ((st ⟨4, by omega⟩).length + ((st ⟨5, by omega⟩).length +
      ((st ⟨6, by omega⟩).length + _)))))) = _
  omega

/-- Polynomial-time `SB` specification for `sbRunFuelBM`. -/
theorem sb_runFuelBM_poly (p : BinaryMachine.Program) (ct kt k : Nat)
    (rArg rFuelArg : Fin (k + 12)) (h1 : 12 ≤ rArg.val) (h2 : 12 ≤ rFuelArg.val) :
    ∃ C D : Nat, ∀ (st : SBState (k + 12)),
      (∀ r : Fin (k + 12), r.val < 12 → st r = []) →
      SB (sbRunFuelBM p ct kt k rArg rFuelArg) st
        (match BinaryMachine.evaluate p (st rArg) (ct * ((st rFuelArg).length + 1) ^ kt) with
          | some true => 0
          | some false => 1
          | none => 2)
        st (C * ((st rArg).length + (st rFuelArg).length + 2) ^ D) := by
  let D := max kt 1 + 2
  let C := (kt + 1) * 30 + ct * 17 + 3 * (ct + 1) * (2 * p.length + 18) + 200
  refine ⟨C, D, fun st hclean => ?_⟩
  let r0 : Fin (k + 12) := ⟨0, by omega⟩
  let r1 : Fin (k + 12) := ⟨1, by omega⟩
  let r7 : Fin (k + 12) := ⟨7, by omega⟩
  let r8 : Fin (k + 12) := ⟨8, by omega⟩
  let r9 : Fin (k + 12) := ⟨9, by omega⟩
  let r10 : Fin (k + 12) := ⟨10, by omega⟩
  set m := (st rArg).length + (st rFuelArg).length + 2
  set mf := (st rFuelArg).length + 1
  set fuel := ct * mf ^ kt
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hmf : mf ≤ m := by dsimp [mf, m]; omega
  have hmD : m ≤ m ^ D := by
    simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D by dsimp [D]; omega)
  have ecopy := sb_copyWord (mkFin_ne' (by omega) : rArg ≠ r0)
    (mkFin_ne' (by omega) : rArg ≠ r1) (mkFin_ne' (by decide) : r0 ≠ r1) st (hclean r1 (by simp [r1]))
  let s1 := sbUpd st r0 (st rArg ++ st r0)
  have hs1r0 : s1 r0 = st rArg := by simp [s1, hclean r0 (by simp [r0])]
  have hs1rf : s1 rFuelArg = st rFuelArg := by
    dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by omega))]
  have ep := sb_polyP ct kt 1 (by omega)
    (rX := rFuelArg) (rOut := r1) (rBase := r7) (rPow := r8) (rScr1 := r9) (rScr2 := r10)
    (mkFin_ne' (by omega)) (mkFin_ne' (by omega)) (mkFin_ne' (by omega))
    (mkFin_ne' (by omega)) (mkFin_ne' (by omega))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    s1
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : r1 ≠ r0)]; exact hclean r1 (by simp [r1]))
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : r7 ≠ r0)]; exact hclean r7 (by simp [r7]))
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : r8 ≠ r0)]; exact hclean r8 (by simp [r8]))
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : r9 ≠ r0)]; exact hclean r9 (by simp [r9]))
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : r10 ≠ r0)]; exact hclean r10 (by simp [r10]))
  rw [hs1rf] at ep
  let s2 := sbUpd s1 r1 (List.replicate fuel true)
  have hs2_0 : s2 r0 = st rArg := by
    dsimp [s2]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : r0 ≠ r1)]; exact hs1r0
  have hs2_1 : s2 r1 = List.replicate fuel true := by simp [s2, fuel, mf]
  have hs2_z : ∀ i : Nat, (hi : 2 ≤ i ∧ i < 7) → s2 ⟨i, by omega⟩ = [] := by
    intro i ⟨hi2, hi7⟩
    let ri : Fin (k + 12) := ⟨i, by omega⟩
    change s2 ri = []
    dsimp [s2, s1]
    rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp only [ri, r1]; omega)),
      sbUpd_ne _ (fin_ne_of_val' (by dsimp only [ri, r0]; omega))]
    exact hclean ri (by dsimp only [ri]; omega)
  obtain ⟨s3, esim, hpres⟩ := sb_simBM p (k + 5) fuel (st rArg) s2
    hs2_0 hs2_1 (hs2_z 2 (by omega)) (hs2_z 3 (by omega))
    (hs2_z 4 (by omega)) (hs2_z 5 (by omega)) (hs2_z 6 (by omega))
  have hsum_le : (s3 ⟨0, by omega⟩).length + (s3 ⟨1, by omega⟩).length + (s3 ⟨2, by omega⟩).length +
      (s3 ⟨3, by omega⟩).length + (s3 ⟨4, by omega⟩).length + (s3 ⟨5, by omega⟩).length +
      (s3 ⟨6, by omega⟩).length ≤
      (st rArg).length + fuel + (8 * (st rArg).length + (fuel + 1) * (2 * p.length + 18) + 20) := by
    obtain ⟨steps, pk, hsteps_bd, hexec⟩ := esim
    have hwt := stackExec_wordsTotalLen_le' hexec
    have hs3_split := wordsTotalLen_split7' (k := k + 5) s3
    have hs2_split := wordsTotalLen_split7' (k := k + 5) s2
    have htail_eq : wordsTotalLen (List.ofFn fun i : Fin (k + 5) => s3 ⟨i.val + 7, by omega⟩) =
        wordsTotalLen (List.ofFn fun i : Fin (k + 5) => s2 ⟨i.val + 7, by omega⟩) := by
      congr 1; apply List.ext_getElem (by simp) (fun i h1' h2' => by
        have hi_lt : i + 7 < k + 5 + 7 := by simp only [List.length_ofFn] at h1'; omega
        simp only [List.getElem_ofFn]; exact hpres ⟨i + 7, hi_lt⟩ (by simp))
    have hwt2 : wordsTotalLen (List.ofFn s3) ≤ wordsTotalLen (List.ofFn s2) + steps := hwt
    rw [hs3_split, hs2_split, htail_eq] at hwt2
    have hs2_0_len : (s2 ⟨0, by omega⟩).length = (st rArg).length := by
      change (s2 r0).length = _; rw [hs2_0]
    have hs2_1_len : (s2 ⟨1, by omega⟩).length = fuel := by rw [hs2_1, List.length_replicate]
    have hz : ∀ j (hj : 2 ≤ j ∧ j < 7), (s2 ⟨j, by omega⟩).length = 0 := fun j hj => by
      simp [hs2_z j hj]
    rw [hs2_0_len, hs2_1_len, hz 2 (by omega), hz 3 (by omega), hz 4 (by omega),
      hz 5 (by omega), hz 6 (by omega)] at hwt2
    omega
  have eclr := sb_clearSimRegs (k + 5) s3
  have hs_final : (fun r : Fin (k + 12) => if r.val < 7 then [] else s3 r) = st := by
    funext r
    by_cases hr7 : r.val < 7
    · simp [hr7, hclean r (by omega)]
    · simp only [hr7, ↓reduceIte, hpres r (by omega)]
      dsimp [s2, s1]
      rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp only [r1]; omega)),
        sbUpd_ne _ (fin_ne_of_val' (by dsimp only [r0]; omega))]
  rw [hs_final] at eclr
  rw [bmEvaluate_eq_evaluate] at esim
  have hmfk : mf ^ kt ≤ m ^ kt := Nat.pow_le_pow_left hmf kt
  have hmkD : m ^ kt ≤ m ^ (max kt 1) := Nat.pow_le_pow_right hm1 (le_max_left _ _)
  have hmD1 : m ^ (max kt 1) * m ≤ m ^ D := by
    have : D = max kt 1 + 2 := rfl
    have h1m : m ^ (max kt 1) * m ≤ m ^ (max kt 1 + 1) := by rw [Nat.pow_succ]
    exact le_trans h1m (Nat.pow_le_pow_right hm1 (by omega))
  have hmf_m1 : mf ^ kt * m ≤ m ^ D := le_trans (Nat.mul_le_mul_right m (le_trans hmfk hmkD)) hmD1
  have hmf_bd : mf ^ kt ≤ m ^ D := le_trans (le_trans hmfk hmkD) (Nat.pow_le_pow_right hm1 (by omega))
  have hfuel_bd : fuel ≤ ct * m ^ D := Nat.mul_le_mul_left ct hmf_bd
  have hpoly_bd : (kt + 1) * (mf ^ kt * (7 * mf + 14) + 5) + ct * (7 * mf ^ kt + 7) +
      9 * mf + 2 * mf ^ kt + 20 ≤ ((kt + 1) * 30 + ct * 15 + 40) * m ^ D := by
    have hm_1 : 1 ≤ m ^ D := Nat.one_le_pow _ _ hm1
    have ha : mf ^ kt * (7 * mf + 14) = 7 * (mf ^ kt * mf) + 14 * mf ^ kt := by ring
    have hmf_m : mf ^ kt * mf ≤ m ^ D := le_trans (Nat.mul_le_mul_left _ hmf) hmf_m1
    have h1 : mf ^ kt * (7 * mf + 14) + 5 ≤ 21 * m ^ D + 5 * m ^ D := by
      rw [ha]; nlinarith only [hmf_m, hmf_bd, hm_1]
    nlinarith only [h1, hmf_bd, hmf, hmD, hm_1]
  have hsim_bd : 7 * (st rArg).length + 5 +
      (((kt + 1) * (mf ^ kt * (7 * mf + 14) + 5) + ct * (7 * mf ^ kt + 7) + 9 * mf + 2 * mf ^ kt + 20) +
        ((8 * (st rArg).length + (fuel + 1) * (2 * p.length + 18) + 20) +
          (2 * ((s3 ⟨0, by omega⟩).length + (s3 ⟨1, by omega⟩).length + (s3 ⟨2, by omega⟩).length +
            (s3 ⟨3, by omega⟩).length + (s3 ⟨4, by omega⟩).length + (s3 ⟨5, by omega⟩).length +
            (s3 ⟨6, by omega⟩).length) + 14 + 1))) ≤ C * m ^ D := by
    have ha : (st rArg).length ≤ m := by dsimp [m]; omega
    have h3p : 3 * ((fuel + 1) * (2 * p.length + 18)) ≤ 3 * (ct + 1) * (2 * p.length + 18) * m ^ D := by
      have hfl : fuel + 1 ≤ (ct + 1) * m ^ D := by
        have : 1 ≤ m ^ D := Nat.one_le_pow _ _ hm1
        nlinarith only [hfuel_bd, this]
      have hmul := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (2 * p.length + 18) hfl)
      linarith only [hmul]
    have hm1' : 1 ≤ m ^ D := Nat.one_le_pow _ _ hm1
    have hCeq : C * m ^ D = ((kt + 1) * 30 + ct * 15 + 40) * m ^ D + 2 * ct * m ^ D +
        3 * (ct + 1) * (2 * p.length + 18) * m ^ D + 160 * m ^ D := by dsimp [C]; ring
    rw [hCeq]
    have hs7 : 2 * ((s3 ⟨0, by omega⟩).length + (s3 ⟨1, by omega⟩).length + (s3 ⟨2, by omega⟩).length +
        (s3 ⟨3, by omega⟩).length + (s3 ⟨4, by omega⟩).length + (s3 ⟨5, by omega⟩).length +
        (s3 ⟨6, by omega⟩).length) + 14 + 1 ≤
        18 * (st rArg).length + 2 * fuel + 2 * ((fuel + 1) * (2 * p.length + 18)) + 55 := by omega
    linarith only [hs7, hpoly_bd, h3p, hfuel_bd, ha, hmD, hm1']
  cases hev : BinaryMachine.evaluate p (st rArg) fuel with
  | none =>
      rw [hev] at esim
      have htot := sb_seq1 ecopy (sb_seq1 ep (sb_seq3_2 (B₀ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 0))
        (B₁ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 1)) esim (sb_seq1 eclr (sb_ret (2 : Fin 3) st))))
      exact sb_weaken htot (by dsimp only [m, mf, fuel] at hsim_bd ⊢; exact hsim_bd)
  | some b =>
      cases b with
      | false =>
          rw [hev] at esim
          have htot := sb_seq1 ecopy (sb_seq1 ep (sb_seq3_1 (B₀ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 0))
            (B₂ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 2)) esim (sb_seq1 eclr (sb_ret (1 : Fin 3) st))))
          exact sb_weaken htot (by dsimp only [m, mf, fuel] at hsim_bd ⊢; exact hsim_bd)
      | true =>
          rw [hev] at esim
          have htot := sb_seq1 ecopy (sb_seq1 ep (sb_seq3_0 (B₁ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 1))
            (B₂ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 2)) esim (sb_seq1 eclr (sb_ret (0 : Fin 3) st))))
          exact sb_weaken htot (by dsimp only [m, mf, fuel] at hsim_bd ⊢; exact hsim_bd)

/-- Every tally language in `NP` belongs to `ONP` (`InBM_Tally_NP T → InBM_ONP T`,
Hirsch `TR26-352` §2.4). -/
theorem inBM_Tally_NP_implies_inBM_ONP {T : Word → Bool} (hT : InBM_Tally_NP T) :
    InBM_ONP T := by
  rcases hT with ⟨hTally, p, cw, kw, ct, kt, hNP⟩
  let rX : Fin 22 := ⟨12, by omega⟩
  let rW : Fin 22 := ⟨13, by omega⟩
  let rArg : Fin 22 := ⟨14, by omega⟩
  let rO1 : Fin 22 := ⟨15, by omega⟩
  let rO2 : Fin 22 := ⟨16, by omega⟩
  let rBa : Fin 22 := ⟨17, by omega⟩
  let rPw : Fin 22 := ⟨18, by omega⟩
  let rS1 : Fin 22 := ⟨19, by omega⟩
  let rS2 : Fin 22 := ⟨20, by omega⟩
  let B : StackBlock 22 2 :=
    sbSeq2 (sbCheckPolyLen false 22 cw kw rX rW rO1 rO2 rBa rPw rS1 rS2)
      (sbSeq1 (sbCopyWord 22 rW rArg rS1)
        (sbSeq1 (sbCopyWord 22 rX rArg rS1)
          (sbSeq3 (sbRunFuelBM p ct kt 10 rArg rX) (sbRet 1) (sbRet 0) (sbRet 0))))
      (sbRet 0)
  obtain ⟨CL, DL, hLen⟩ := sb_checkPolyLen false 22 cw kw
    (rX := rX) (rW := rW) (rOut1 := rO1) (rOut2 := rO2)
    (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CF, DF, hFuel⟩ := sb_runFuelBM_poly p ct kt 10 rArg rX (by decide) (by decide)
  let fn : Word → Word → Bool := fun x w =>
    decide (w.length = cw * (x.length + 1) ^ kw) &&
    decide (BinaryMachine.evaluate p (x ++ w) (ct * (x.length + 1) ^ kt) = some true)
  let D_tot := max DL DF + 1
  let C_tot := CL + CF * 2 ^ DF + 40
  obtain ⟨p_out, ct_out, kt_out, hp_out⟩ := sbCompilePairDecider 7 B fn C_tot D_tot (fun x w => by
    let st0 : SBState 22 := fun i => if i.val = 12 then x else if i.val = 13 then w else []
    set m := x.length + w.length + 2
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hmD : m ≤ m ^ D_tot := by
      simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
    have eL := hLen st0 rfl rfl rfl rfl rfl rfl
    have hstx : st0 rX = x := rfl
    have hstw : st0 rW = w := rfl
    rw [hstx, hstw] at eL
    have hbdL : CL * (x.length + w.length + 2) ^ DL ≤ CL * m ^ D_tot :=
      Nat.mul_le_mul_left CL (Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega))
    have hCeq : C_tot * m ^ D_tot = CL * m ^ D_tot + CF * 2 ^ DF * m ^ D_tot + 40 * m ^ D_tot := by
      dsimp [C_tot]; ring
    by_cases hwl : w.length = cw * (x.length + 1) ^ kw
    · have hdec_wl : decide (w.length = cw * (x.length + 1) ^ kw) = true := decide_eq_true hwl
      rw [hdec_wl] at eL
      have ec1 := sb_copyWord (src := rW) (dst := rArg) (scr := rS1)
        (by decide) (by decide) (by decide) st0 rfl
      let s1 := sbUpd st0 rArg w
      have hs1_eq : sbUpd st0 rArg (st0 rW ++ st0 rArg) = s1 := by simp [s1, st0, rW, rArg]
      rw [hs1_eq] at ec1
      have ec2 := sb_copyWord (src := rX) (dst := rArg) (scr := rS1)
        (by decide) (by decide) (by decide) s1 (by dsimp [s1]; rw [sbUpd_ne _ (by decide)]; rfl)
      let s2 := sbUpd s1 rArg (x ++ w)
      have hs2_eq : sbUpd s1 rArg (s1 rX ++ s1 rArg) = s2 := by
        have h1' : s1 rX = x := by dsimp [s1]; rw [sbUpd_ne _ (by decide)]; rfl
        have h2' : s1 rArg = w := by simp [s1]
        rw [h1', h2']
      rw [hs2_eq] at ec2
      have ef := hFuel s2 (fun r hr => by
        dsimp [s2, s1, st0]
        rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rArg]; omega)),
          sbUpd_ne _ (fin_ne_of_val' (by dsimp [rArg]; omega))]
        simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
      have hs2a : s2 rArg = x ++ w := by simp [s2]
      have hs2x : s2 rX = x := by dsimp [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl
      rw [hs2a, hs2x] at ef
      have hbdF : CF * ((x ++ w).length + x.length + 2) ^ DF ≤ CF * 2 ^ DF * m ^ D_tot := by
        have hl : (x ++ w).length + x.length + 2 ≤ 2 * m := by simp [m]; omega
        have hp := Nat.pow_le_pow_left hl DF
        rw [Nat.mul_pow] at hp
        have hp2 : m ^ DF ≤ m ^ D_tot := Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega)
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left CF (le_trans hp (Nat.mul_le_mul_left (2 ^ DF) hp2))
      have h40 : 7 * w.length + 5 + (7 * x.length + 5 + 1) ≤ 40 * m ^ D_tot := by
        have hlin : 7 * w.length + 5 + (7 * x.length + 5 + 1) ≤ 40 * m := by dsimp [m]; omega
        exact le_trans hlin (Nat.mul_le_mul_left 40 hmD)
      have h1_w : (st0 rW).length = w.length := rfl
      have h2_x : (s1 rX).length = x.length := by dsimp [s1]; rw [sbUpd_ne _ (by decide)]; rfl
      have hfin : CL * (x.length + w.length + 2) ^ DL + (7 * (st0 rW).length + 5 +
          (7 * (s1 rX).length + 5 + (CF * ((x ++ w).length + x.length + 2) ^ DF + 1))) ≤
          C_tot * (x.length + w.length + 2) ^ D_tot := by
        change _ ≤ C_tot * m ^ D_tot
        rw [h1_w, h2_x, hCeq]
        linarith only [hbdL, hbdF, h40]
      cases hev : BinaryMachine.evaluate p (x ++ w) (ct * (x.length + 1) ^ kt) with
      | none =>
          rw [hev] at ef
          have hfn_f : fn x w = false := by simp [fn, hev]
          rw [hfn_f]
          exact ⟨s2, sb_weaken (sb_seq2_0 eL (sb_seq1 ec1 (sb_seq1 ec2
            (sb_seq3_2 (B₀ := sbRet 1) (B₁ := sbRet 0) ef (sb_ret (0 : Fin 2) s2))))) hfin⟩
      | some b =>
          cases b with
          | false =>
              rw [hev] at ef
              have hfn_f : fn x w = false := by simp [fn, hev]
              rw [hfn_f]
              exact ⟨s2, sb_weaken (sb_seq2_0 eL (sb_seq1 ec1 (sb_seq1 ec2
                (sb_seq3_1 (B₀ := sbRet 1) (B₂ := sbRet 0) ef (sb_ret (0 : Fin 2) s2))))) hfin⟩
          | true =>
              rw [hev] at ef
              have hfn_t : fn x w = true := by simp [fn, hwl, hev]
              rw [hfn_t]
              exact ⟨s2, sb_weaken (sb_seq2_0 eL (sb_seq1 ec1 (sb_seq1 ec2
                (sb_seq3_0 (B₁ := sbRet 0) (B₂ := sbRet 0) ef (sb_ret (1 : Fin 2) s2))))) hfin⟩
    · simp only [hwl, decide_false, Bool.false_eq_true, ↓reduceIte] at eL
      have hcf0 : 0 ≤ CF * 2 ^ DF * m ^ D_tot := Nat.zero_le _
      have h40 : 1 ≤ 40 * m ^ D_tot := by
        have : 1 ≤ m ^ D_tot := Nat.one_le_pow _ _ hm1
        omega
      have hfin : CL * (x.length + w.length + 2) ^ DL + 1 ≤
          C_tot * (x.length + w.length + 2) ^ D_tot := by
        change _ ≤ C_tot * m ^ D_tot
        rw [hCeq]; linarith only [hbdL, hcf0, h40]
      have hfn_f : fn x w = false := by simp [fn, hwl]
      rw [hfn_f]
      exact ⟨st0, sb_weaken (sb_seq2_1 eL (sb_ret (0 : Fin 2) st0)) hfin⟩)
  refine ⟨p_out, cw, kw, ct_out, kt_out, fun n => ?_⟩
  by_cases h1 : T (List.replicate n true) = true
  · obtain ⟨w, hwl, heval⟩ := (hNP (List.replicate n true)).mp h1
    refine ⟨w, by simpa using le_of_eq hwl, fun x hx => ⟨fun hTx => ?_, fun hFx w' _ => ?_⟩⟩
    · obtain ⟨m, rfl⟩ := hTally x hTx
      simp only [List.length_replicate] at hx
      subst hx
      simp only [List.length_replicate] at hwl heval
      rw [hp_out]
      simp [fn, hwl, heval]
    · rw [hp_out]
      cases hfn : fn x w' with
      | false => rfl
      | true =>
          simp only [fn, Bool.and_eq_true, decide_eq_true_eq] at hfn
          have hTx : T x = true := (hNP x).mpr ⟨w', hfn.1, hfn.2⟩
          rw [hTx] at hFx; cases hFx
  · refine ⟨[], Nat.zero_le _, fun x hx => ⟨fun hTx => ?_, fun hFx w' _ => ?_⟩⟩
    · obtain ⟨m, rfl⟩ := hTally x hTx
      simp only [List.length_replicate] at hx
      subst hx
      rw [hTx] at h1; contradiction
    · rw [hp_out]
      cases hfn : fn x w' with
      | false => rfl
      | true =>
          simp only [fn, Bool.and_eq_true, decide_eq_true_eq] at hfn
          have hTx : T x = true := (hNP x).mpr ⟨w', hfn.1, hfn.2⟩
          rw [hTx] at hFx; cases hFx

/-- `SB` specification for evaluating `M` against a tally prefix table stored in register `24`. -/
theorem sb_evalTallyTable (M : ClockedOracleMachine) (k : Nat) (hk : 1 ≤ k) :
    ∃ C D : Nat, ∀ (st : SBState (k + 25)),
      (∀ r : Fin (k + 25), r.val < 12 → st r = []) →
      (∀ r : Fin (k + 25), 13 ≤ r.val → r.val < 24 → st r = []) →
      let tbl := st ⟨24, by omega⟩
      let tallyO : Word → Bool := fun q =>
        decide (q = List.replicate q.length true) && tbl.getD q.length false
      SB (sbEvalOracle M k (sbTallyLookup k)) st
        (if decide (M.eval tallyO (st ⟨12, by omega⟩) = some true) then 0 else 1)
        st (C * ((st ⟨12, by omega⟩).length + tbl.length + 2) ^ D) := by
  obtain ⟨C, D, hEv⟩ := sb_evalOracle_bounded M k (sbTallyLookup k) 24 1
  refine ⟨C, D, fun st h0 hm => ?_⟩
  intro tbl tallyO
  apply hEv tallyO st tbl.length h0 hm
  intro sa ha0 ham hat _ _ _ _
  have e := sb_tallyLookup k sa ha0 ham
  have hsa24 : sa ⟨24, by omega⟩ = tbl := hat ⟨24, by omega⟩ (by simp)
  rw [hsa24] at e
  refine sb_weaken e ?_
  have h1 : (sa ⟨14, by omega⟩).length + tbl.length + 2 ≤
      (sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + tbl.length + 2 := by omega
  rw [Nat.pow_one]
  exact Nat.mul_le_mul_left 24 h1

/-- `StackBlock` helper restoring `(12, 13, 14, 23)` from save registers `(25..28)` after inner
`M_A` evaluation inside `sbComposeOracleTally`. -/
private def sbRestoreTallySave (k : Nat) (hk : 5 ≤ k) : StackBlock (k + 25) 1 :=
  let rX : Fin (k + 25) := ⟨12, by omega⟩
  let rAns : Fin (k + 25) := ⟨13, by omega⟩
  let rQuery : Fin (k + 25) := ⟨14, by omega⟩
  let rScr : Fin (k + 25) := ⟨15, by omega⟩
  let rCtr : Fin (k + 25) := ⟨23, by omega⟩
  let rSX : Fin (k + 25) := ⟨25, by omega⟩
  let rSA : Fin (k + 25) := ⟨26, by omega⟩
  let rSC : Fin (k + 25) := ⟨27, by omega⟩
  let rSQ : Fin (k + 25) := ⟨28, by omega⟩
  sbSeq1 (sbClear (k + 25) rX)
    (sbSeq1 (sbMoveWord (k + 25) rSQ rQuery rScr)
      (sbSeq1 (sbMoveWord (k + 25) rSC rCtr rScr)
        (sbSeq1 (sbMoveWord (k + 25) rSA rAns rScr)
          (sbMoveWord (k + 25) rSX rX rScr))))

/-- Evaluates `M_B` using inner oracle `M_A` simulated against a tally table in register `24`,
preserving all registers `12..k+24` (`5 ≤ k`). -/
def sbComposeOracleTally (M_B M_A : ClockedOracleMachine) (k : Nat) (hk : 5 ≤ k) :
    StackBlock (k + 25) 2 :=
  let rX : Fin (k + 25) := ⟨12, by omega⟩
  let rAns : Fin (k + 25) := ⟨13, by omega⟩
  let rQuery : Fin (k + 25) := ⟨14, by omega⟩
  let rScr : Fin (k + 25) := ⟨15, by omega⟩
  let rCtr : Fin (k + 25) := ⟨23, by omega⟩
  let rSX : Fin (k + 25) := ⟨25, by omega⟩
  let rSA : Fin (k + 25) := ⟨26, by omega⟩
  let rSC : Fin (k + 25) := ⟨27, by omega⟩
  let rSQ : Fin (k + 25) := ⟨28, by omega⟩
  let inner : StackBlock (k + 25) 2 :=
    sbLift (k := 26) (k' := k + 25) (by omega) (sbEvalOracle M_A 1 (sbTallyLookup 1))
  let rst := sbRestoreTallySave k hk
  let oracleA : StackBlock (k + 25) 2 :=
    sbSeq1 (sbMoveWord (k + 25) rX rSX rScr)
      (sbSeq1 (sbMoveWord (k + 25) rAns rSA rScr)
        (sbSeq1 (sbMoveWord (k + 25) rCtr rSC rScr)
          (sbSeq1 (sbCopyWord (k + 25) rQuery rSQ rScr)
            (sbSeq1 (sbMoveWord (k + 25) rQuery rX rScr)
              (sbSeq2 inner (sbSeq1 rst (sbRet 0)) (sbSeq1 rst (sbRet 1)))))))
  sbEvalOracle M_B k oracleA

/-- `SB` specification for `sbComposeOracleTally`. -/
theorem sb_composeOracleTally (M_B M_A : ClockedOracleMachine) (k : Nat) (hk : 5 ≤ k) :
    ∃ C D : Nat, ∀ (st : SBState (k + 25)),
      (∀ r : Fin (k + 25), r.val < 12 → st r = []) →
      (∀ r : Fin (k + 25), 13 ≤ r.val → r.val < 24 → st r = []) →
      (∀ r : Fin (k + 25), 25 ≤ r.val → r.val < 29 → st r = []) →
      let tbl := st ⟨24, by omega⟩
      let tallyO : Word → Bool := fun q' =>
        decide (q' = List.replicate q'.length true) && tbl.getD q'.length false
      let innerO : Word → Bool := fun q => decide (M_A.eval tallyO q = some true)
      SB (sbComposeOracleTally M_B M_A k hk) st
        (if decide (M_B.eval innerO (st ⟨12, by omega⟩) = some true) then 0 else 1)
        st (C * ((st ⟨12, by omega⟩).length + tbl.length + 2) ^ D) := by
  obtain ⟨CA, DA, hA⟩ := sb_evalTallyTable M_A 1 (by omega)
  let Do := max (max DA M_B.kQ) 1 + 1
  let Co := CA + (M_B.cQ + 1) * 40 + 80
  obtain ⟨CE, DE, hEv⟩ := sb_evalOracle_bounded M_B k
    (let rX : Fin (k + 25) := ⟨12, by omega⟩
     let rAns : Fin (k + 25) := ⟨13, by omega⟩
     let rQuery : Fin (k + 25) := ⟨14, by omega⟩
     let rScr : Fin (k + 25) := ⟨15, by omega⟩
     let rCtr : Fin (k + 25) := ⟨23, by omega⟩
     let rSX : Fin (k + 25) := ⟨25, by omega⟩
     let rSA : Fin (k + 25) := ⟨26, by omega⟩
     let rSC : Fin (k + 25) := ⟨27, by omega⟩
     let rSQ : Fin (k + 25) := ⟨28, by omega⟩
     let inner : StackBlock (k + 25) 2 :=
       sbLift (k := 26) (k' := k + 25) (by omega) (sbEvalOracle M_A 1 (sbTallyLookup 1))
     let rst := sbRestoreTallySave k hk
     sbSeq1 (sbMoveWord (k + 25) rX rSX rScr)
       (sbSeq1 (sbMoveWord (k + 25) rAns rSA rScr)
         (sbSeq1 (sbMoveWord (k + 25) rCtr rSC rScr)
           (sbSeq1 (sbCopyWord (k + 25) rQuery rSQ rScr)
             (sbSeq1 (sbMoveWord (k + 25) rQuery rX rScr)
               (sbSeq2 inner (sbSeq1 rst (sbRet 0)) (sbSeq1 rst (sbRet 1)))))))) Co Do
  refine ⟨CE, DE, fun st h0 hm hsave => ?_⟩
  intro tbl tallyO innerO
  change SB (sbEvalOracle M_B k _) st _ st _
  apply hEv innerO st tbl.length h0 hm
  intro sa ha0 ham hat _ ha13 ha23 hs12
  let rX : Fin (k + 25) := ⟨12, by omega⟩
  let rAns : Fin (k + 25) := ⟨13, by omega⟩
  let rQuery : Fin (k + 25) := ⟨14, by omega⟩
  let rScr : Fin (k + 25) := ⟨15, by omega⟩
  let rCtr : Fin (k + 25) := ⟨23, by omega⟩
  let rSX : Fin (k + 25) := ⟨25, by omega⟩
  let rSA : Fin (k + 25) := ⟨26, by omega⟩
  let rSC : Fin (k + 25) := ⟨27, by omega⟩
  let rSQ : Fin (k + 25) := ⟨28, by omega⟩
  set qB := sa rQuery
  set xB := sa rX
  set ansB := sa rAns
  set ctrB := sa rCtr
  have hsav : sa rSX = [] ∧ sa rSA = [] ∧ sa rSC = [] ∧ sa rSQ = [] :=
    ⟨by rw [hat rSX (by dsimp [rSX]; omega)]; exact hsave rSX (by dsimp [rSX]; omega) (by dsimp [rSX]; omega),
     by rw [hat rSA (by dsimp [rSA]; omega)]; exact hsave rSA (by dsimp [rSA]; omega) (by dsimp [rSA]; omega),
     by rw [hat rSC (by dsimp [rSC]; omega)]; exact hsave rSC (by dsimp [rSC]; omega) (by dsimp [rSC]; omega),
     by rw [hat rSQ (by dsimp [rSQ]; omega)]; exact hsave rSQ (by dsimp [rSQ]; omega) (by dsimp [rSQ]; omega)⟩
  have hscr : sa rScr = [] := ham rScr (by dsimp [rScr]; omega) (by dsimp [rScr]; omega)
  have e1 := sb_moveWord (mkFin_ne' (by decide) : rX ≠ rSX)
    (mkFin_ne' (by decide) : rX ≠ rScr) (mkFin_ne' (by decide) : rSX ≠ rScr) sa hsav.1 hscr
  let s1 := sbUpd (sbUpd sa rX []) rSX xB
  have hs1_eq : sbUpd (sbUpd sa rX []) rSX (sa rX) = s1 := rfl
  rw [hs1_eq] at e1
  have e2 := sb_moveWord (mkFin_ne' (by decide) : rAns ≠ rSA)
    (mkFin_ne' (by decide) : rAns ≠ rScr) (mkFin_ne' (by decide) : rSA ≠ rScr) s1
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]; exact hsav.2.1)
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]; exact hscr)
  let s2 := sbUpd (sbUpd s1 rAns []) rSA ansB
  have hs2_eq : sbUpd (sbUpd s1 rAns []) rSA (s1 rAns) = s2 := by
    dsimp [s2, s1, ansB]; rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]
  rw [hs2_eq] at e2
  have e3 := sb_moveWord (mkFin_ne' (by decide) : rCtr ≠ rSC)
    (mkFin_ne' (by decide) : rCtr ≠ rScr) (mkFin_ne' (by decide) : rSC ≠ rScr) s2
    (by dsimp [s2, s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
      sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]; exact hsav.2.2.1)
    (by dsimp [s2, s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
      sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]; exact hscr)
  let s3 := sbUpd (sbUpd s2 rCtr []) rSC ctrB
  have hs3_eq : sbUpd (sbUpd s2 rCtr []) rSC (s2 rCtr) = s3 := by
    dsimp [s3, s2, s1, ctrB]
    rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
      sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]
  rw [hs3_eq] at e3
  have e4 := sb_copyWord (mkFin_ne' (by decide) : rQuery ≠ rSQ)
    (mkFin_ne' (by decide) : rQuery ≠ rScr) (mkFin_ne' (by decide) : rSQ ≠ rScr) s3
    (by dsimp [s3, s2, s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
      sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
      sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]; exact hscr)
  let s4 := sbUpd s3 rSQ qB
  have hs4_eq : sbUpd s3 rSQ (s3 rQuery ++ s3 rSQ) = s4 := by
    have hq3 : s3 rQuery = qB := by
      dsimp [s3, s2, s1, qB]
      rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
        sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
        sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]
    have hsq3 : s3 rSQ = [] := by
      dsimp [s3, s2, s1]
      rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
        sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
        sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]; exact hsav.2.2.2
    rw [hq3, hsq3, List.append_nil]
  rw [hs4_eq] at e4
  have e5 := sb_moveWord (mkFin_ne' (by decide) : rQuery ≠ rX)
    (mkFin_ne' (by decide) : rQuery ≠ rScr) (mkFin_ne' (by decide) : rX ≠ rScr) s4
    (by dsimp [s4, s3, s2, s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
      sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
      sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_self])
    (by dsimp [s4, s3, s2, s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
      sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
      sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
      sbUpd_ne _ (mkFin_ne' (by decide))]; exact hscr)
  let s5 := sbUpd (sbUpd s4 rQuery []) rX qB
  have hs5_eq : sbUpd (sbUpd s4 rQuery []) rX (s4 rQuery) = s5 := by
    have hq4 : s4 rQuery = qB := by
      dsimp [s4, s3, s2, s1, qB]
      rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
        sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
        sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
        sbUpd_ne _ (mkFin_ne' (by decide))]
    rw [hq4]
  rw [hs5_eq] at e5
  let s5_26 : SBState 26 := fun r => s5 ⟨r.val, by omega⟩
  have eA_raw := hA s5_26
    (fun r hr => by
      dsimp [s5_26, s5, s4, s3, s2, s1]
      rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rX]; omega)),
        sbUpd_ne _ (fin_ne_of_val' (by dsimp [rQuery]; omega)),
        sbUpd_ne _ (fin_ne_of_val' (by dsimp [rSQ]; omega)),
        sbUpd_ne _ (fin_ne_of_val' (by dsimp [rSC]; omega)),
        sbUpd_ne _ (fin_ne_of_val' (by dsimp [rCtr]; omega)),
        sbUpd_ne _ (fin_ne_of_val' (by dsimp [rSA]; omega)),
        sbUpd_ne _ (fin_ne_of_val' (by dsimp [rAns]; omega)),
        sbUpd_ne _ (fin_ne_of_val' (by dsimp [rSX]; omega)),
        sbUpd_ne _ (fin_ne_of_val' (by dsimp [rX]; omega))]
      exact ha0 ⟨r.val, by omega⟩ hr)
    (fun r hr1 hr2 => by
      dsimp [s5_26, s5, s4, s3, s2, s1]
      rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rX]; omega))]
      by_cases h14 : r.val = 14
      · rw [show (⟨r.val, by omega⟩ : Fin (k + 25)) = rQuery from Fin.ext (by simp [rQuery, h14]), sbUpd_self]
      · rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rQuery]; omega)),
          sbUpd_ne _ (fin_ne_of_val' (by dsimp [rSQ]; omega)),
          sbUpd_ne _ (fin_ne_of_val' (by dsimp [rSC]; omega))]
        by_cases h23 : r.val = 23
        · rw [show (⟨r.val, by omega⟩ : Fin (k + 25)) = rCtr from Fin.ext (by simp [rCtr, h23]), sbUpd_self]
        · rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rCtr]; omega)),
            sbUpd_ne _ (fin_ne_of_val' (by dsimp [rSA]; omega))]
          by_cases h13 : r.val = 13
          · rw [show (⟨r.val, by omega⟩ : Fin (k + 25)) = rAns from Fin.ext (by simp [rAns, h13]), sbUpd_self]
          · rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rAns]; omega)),
              sbUpd_ne _ (fin_ne_of_val' (by dsimp [rSX]; omega)),
              sbUpd_ne _ (fin_ne_of_val' (by dsimp [rX]; omega))]
            have hr15 : 15 ≤ (⟨r.val, by omega⟩ : Fin (k + 25)).val := by
              change 15 ≤ r.val; omega
            have hr23 : (⟨r.val, by omega⟩ : Fin (k + 25)).val < 23 := by
              change r.val < 23; omega
            exact ham ⟨r.val, by omega⟩ hr15 hr23)
  have eA := sb_lift_apply (k := 26) (k' := k + 25) (by omega) eA_raw s5 (fun _ => rfl)
  have hs5_id : (fun i : Fin (k + 25) => if h : i.val < 26 then s5_26 ⟨i.val, h⟩ else s5 i) = s5 := by
    funext i; split_ifs with hi <;> rfl
  have hs5_12 : s5_26 ⟨12, by omega⟩ = qB := by simp [s5_26, s5, rX]
  have hs5_24 : s5_26 ⟨24, by omega⟩ = tbl := by
    dsimp only [s5_26, s5, s4, s3, s2, s1, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns, rSX]
    simp only [sbUpd_eq_ite]
    simp
    exact hat ⟨24, by omega⟩ (by simp)
  rw [hs5_id, hs5_12, hs5_24] at eA
  -- Restore `s5` back to `sa`
  have rc := sb_clear rX s5
  let u1 := sbUpd s5 rX []
  have h_u1_rSQ : u1 rSQ = qB := by
    dsimp only [u1, s5, s4, s3, s2, s1, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns, rSX]
    simp
  have h_u1_rScr : u1 rScr = [] := by
    dsimp only [u1, s5, s4, s3, s2, s1, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns, rSX, rScr]
    simp; exact hscr
  have rQ' := sb_moveWord (mkFin_ne' (by decide) : rSQ ≠ rQuery)
    (mkFin_ne' (by decide) : rSQ ≠ rScr) (mkFin_ne' (by decide) : rQuery ≠ rScr) u1
    (by dsimp only [u1, s5, rX, rQuery, rScr]; simp) h_u1_rScr
  let u2 := sbUpd (sbUpd u1 rSQ []) rQuery qB
  have hu2_eq : sbUpd (sbUpd u1 rSQ []) rQuery (u1 rSQ) = u2 := by rw [h_u1_rSQ]
  rw [hu2_eq] at rQ'
  have h_u2_rSC : u2 rSC = ctrB := by
    dsimp only [u2, u1, s5, s4, s3, s2, s1, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns, rSX]
    simp
  have h_u2_rScr : u2 rScr = [] := by
    dsimp only [u2, u1, s5, s4, s3, s2, s1, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns, rSX, rScr]
    simp; exact hscr
  have rC' := sb_moveWord (mkFin_ne' (by decide) : rSC ≠ rCtr)
    (mkFin_ne' (by decide) : rSC ≠ rScr) (mkFin_ne' (by decide) : rCtr ≠ rScr) u2
    (by dsimp only [u2, u1, s5, s4, s3, rX, rQuery, rSQ, rSC, rCtr]; simp) h_u2_rScr
  let u3 := sbUpd (sbUpd u2 rSC []) rCtr ctrB
  have hu3_eq : sbUpd (sbUpd u2 rSC []) rCtr (u2 rSC) = u3 := by rw [h_u2_rSC]
  rw [hu3_eq] at rC'
  have h_u3_rSA : u3 rSA = ansB := by
    dsimp only [u3, u2, u1, s5, s4, s3, s2, s1, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns, rSX]
    simp
  have h_u3_rScr : u3 rScr = [] := by
    dsimp only [u3, u2, u1, s5, s4, s3, s2, s1, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns, rSX, rScr]
    simp; exact hscr
  have rA' := sb_moveWord (mkFin_ne' (by decide) : rSA ≠ rAns)
    (mkFin_ne' (by decide) : rSA ≠ rScr) (mkFin_ne' (by decide) : rAns ≠ rScr) u3
    (by dsimp only [u3, u2, u1, s5, s4, s3, s2, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns]; simp)
    h_u3_rScr
  let u4 := sbUpd (sbUpd u3 rSA []) rAns ansB
  have hu4_eq : sbUpd (sbUpd u3 rSA []) rAns (u3 rSA) = u4 := by rw [h_u3_rSA]
  rw [hu4_eq] at rA'
  have h_u4_rSX : u4 rSX = xB := by
    dsimp only [u4, u3, u2, u1, s5, s4, s3, s2, s1, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns, rSX]
    simp
  have h_u4_rScr : u4 rScr = [] := by
    dsimp only [u4, u3, u2, u1, s5, s4, s3, s2, s1, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns, rSX, rScr]
    simp; exact hscr
  have rX' := sb_moveWord (mkFin_ne' (by decide) : rSX ≠ rX)
    (mkFin_ne' (by decide) : rSX ≠ rScr) (mkFin_ne' (by decide) : rX ≠ rScr) u4
    (by dsimp only [u4, u3, u2, u1, s5, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns, rSX]; simp)
    h_u4_rScr
  have hu5_eq : sbUpd (sbUpd u4 rSX []) rX (u4 rSX) = sa := by
    rw [h_u4_rSX]; funext r
    dsimp only [u4, u3, u2, u1, s5, s4, s3, s2, s1, rX, rQuery, rSQ, rSC, rCtr, rSA, rAns, rSX]
    simp only [sbUpd_eq_ite]
    by_cases h12 : r.val = 12
    · simp [h12]; exact congrArg sa (Fin.ext h12.symm)
    by_cases h25 : r.val = 25
    · simp [h25]; rw [show r = rSX from Fin.ext h25]; exact hsav.1
    by_cases h13 : r.val = 13
    · simp [h13]; exact congrArg sa (Fin.ext h13.symm)
    by_cases h26 : r.val = 26
    · simp [h26]; rw [show r = rSA from Fin.ext h26]; exact hsav.2.1
    by_cases h23 : r.val = 23
    · simp [h23]; exact congrArg sa (Fin.ext h23.symm)
    by_cases h27 : r.val = 27
    · simp [h27]; rw [show r = rSC from Fin.ext h27]; exact hsav.2.2.1
    by_cases h14 : r.val = 14
    · simp [h14]; exact congrArg sa (Fin.ext h14.symm)
    by_cases h28 : r.val = 28
    · simp [h28]; rw [show r = rSQ from Fin.ext h28]; exact hsav.2.2.2
    simp [h12, h25, h13, h26, h23, h27, h14, h28]
  rw [hu5_eq] at rX'
  have erst := sb_seq1 rc (sb_seq1 rQ' (sb_seq1 rC' (sb_seq1 rA' rX')))
  set mB := qB.length + (sa ⟨12, by omega⟩).length + tbl.length + 2
  have hxB_eq : (sa ⟨12, by omega⟩) = xB := rfl
  have hmB1 : 1 ≤ mB := by dsimp [mB]; omega
  have hstx : (st ⟨12, by omega⟩).length = xB.length := congrArg List.length hs12.symm
  have hmBD : mB ≤ mB ^ Do := by
    simpa using Nat.pow_le_pow_right hmB1 (show 1 ≤ Do by dsimp [Do]; omega)
  have hans_bd : ansB.length ≤ M_B.cQ * mB ^ Do := by
    change (sa ⟨13, by omega⟩).length ≤ _
    have hq1 := ha13
    simp only [ClockedOracleMachine.queryCount] at hq1
    have h1 : (st ⟨12, by omega⟩).length + 1 ≤ mB := by
      rw [hstx, ← hxB_eq]; dsimp [mB]; omega
    exact le_trans hq1 (Nat.mul_le_mul_left M_B.cQ (le_trans (Nat.pow_le_pow_left h1 M_B.kQ)
      (Nat.pow_le_pow_right hmB1 (by dsimp [Do]; omega))))
  have hctr_bd : ctrB.length ≤ M_B.cQ * mB ^ Do := by
    change (sa ⟨23, by omega⟩).length ≤ _
    have hq2 := ha23
    simp only [ClockedOracleMachine.queryCount] at hq2
    have h1 : (st ⟨12, by omega⟩).length + 1 ≤ mB := by
      rw [hstx, ← hxB_eq]; dsimp [mB]; omega
    exact le_trans hq2 (Nat.mul_le_mul_left M_B.cQ (le_trans (Nat.pow_le_pow_left h1 M_B.kQ)
      (Nat.pow_le_pow_right hmB1 (by dsimp [Do]; omega))))
  have hA_bd : CA * (qB.length + tbl.length + 2) ^ DA ≤ CA * mB ^ Do := by
    have h1 : qB.length + tbl.length + 2 ≤ mB := by dsimp [mB]; omega
    exact Nat.mul_le_mul_left CA (le_trans (Nat.pow_le_pow_left h1 DA)
      (Nat.pow_le_pow_right hmB1 (by dsimp [Do]; omega)))
  have l_s1a : (s1 rAns).length = ansB.length := by
    dsimp only [s1, rX, rSX, rAns]; simp; rfl
  have l_s2c : (s2 rCtr).length = ctrB.length := by
    dsimp only [s2, s1, rX, rSX, rAns, rSA, rCtr]; simp; rfl
  have l_s3q : (s3 rQuery).length = qB.length := by
    dsimp only [s3, s2, s1, rX, rSX, rAns, rSA, rCtr, rSC, rQuery]; simp; rfl
  have l_s4q : (s4 rQuery).length = qB.length := by
    dsimp only [s4, rSQ, rQuery]; simp; exact l_s3q
  have l_s5x : (s5 rX).length = qB.length := by dsimp [s5]; rw [sbUpd_self]
  have l_u1q : (u1 rSQ).length = qB.length := by rw [h_u1_rSQ]
  have l_u2c : (u2 rSC).length = ctrB.length := by rw [h_u2_rSC]
  have l_u3a : (u3 rSA).length = ansB.length := by rw [h_u3_rSA]
  have l_u4x : (u4 rSX).length = xB.length := by rw [h_u4_rSX]
  have hCo_eq : Co * mB ^ Do = CA * mB ^ Do + (M_B.cQ + 1) * 40 * mB ^ Do + 80 * mB ^ Do := by
    dsimp [Co]; ring
  have hlin1 : 6 * (sa rX).length + 4 + (6 * (s1 rAns).length + 4 + (6 * (s2 rCtr).length + 4 +
      (7 * (s3 rQuery).length + 5 + (6 * (s4 rQuery).length + 4 + (2 * (s5 rX).length + 2 +
      (6 * (u1 rSQ).length + 4 + (6 * (u2 rSC).length + 4 + (6 * (u3 rSA).length + 4 +
      (6 * (u4 rSX).length + 4 + 1))))))))) =
      12 * xB.length + 12 * ansB.length + 12 * ctrB.length + 21 * qB.length + 40 := by
    rw [l_s1a, l_s2c, l_s3q, l_s4q, l_s5x, l_u1q, l_u2c, l_u3a, l_u4x]
    have hx_len : (sa rX).length = xB.length := rfl
    rw [hx_len]; omega
  have h80 : 12 * xB.length + 21 * qB.length + 40 ≤ 80 * mB ^ Do := by
    have hlin : 12 * xB.length + 21 * qB.length + 40 ≤ 80 * mB := by
      rw [← hxB_eq]; dsimp [mB]; omega
    exact le_trans hlin (Nat.mul_le_mul_left 80 hmBD)
  have hmc : 12 * ansB.length + 12 * ctrB.length ≤ (M_B.cQ + 1) * 40 * mB ^ Do := by
    have : 24 * M_B.cQ * mB ^ Do ≤ (M_B.cQ + 1) * 40 * mB ^ Do := by
      have hm0 : 0 ≤ mB ^ Do := Nat.zero_le _
      nlinarith only [hm0]
    linarith only [hans_bd, hctr_bd, this]
  have htot_bd : 6 * (sa rX).length + 4 + (6 * (s1 rAns).length + 4 + (6 * (s2 rCtr).length + 4 +
      (7 * (s3 rQuery).length + 5 + (6 * (s4 rQuery).length + 4 +
        (CA * (qB.length + tbl.length + 2) ^ DA +
          (2 * (s5 rX).length + 2 + (6 * (u1 rSQ).length + 4 + (6 * (u2 rSC).length + 4 +
            (6 * (u3 rSA).length + 4 + (6 * (u4 rSX).length + 4 + 1)))))))))) ≤
      Co * ((sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + tbl.length + 2) ^ Do := by
    change _ ≤ Co * mB ^ Do
    rw [hCo_eq]
    linarith only [hlin1, h80, hmc, hA_bd]
  cases hio : innerO qB with
  | false =>
      have hdec_f : decide (M_A.eval tallyO qB = some true) = false := hio
      rw [hdec_f] at eA
      exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5
        (sb_seq2_1 eA (sb_seq1 erst (sb_ret (1 : Fin 2) sa)))))))) htot_bd
  | true =>
      have hdec_t : decide (M_A.eval tallyO qB = some true) = true := hio
      rw [hdec_t] at eA
      exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5
        (sb_seq2_0 eA (sb_seq1 erst (sb_ret (0 : Fin 2) sa)))))))) htot_bd

/-- Transitivity of uniform clocked polynomial-time oracle reductions over tally oracles:
`T ∈ TALLY → A ∈ P^T → B ∈ P^A → B ∈ P^T` (`TR26-352` §2.4 & §4). -/
theorem inBM_P_Lang_trans_tally {T A B : Word → Bool}
    (hT : InBM_Tally T) (hA : InBM_P_Lang T A) (hB : InBM_P_Lang A B) : InBM_P_Lang T B := by
  rcases hA with ⟨M_A, hMA⟩
  rcases hB with ⟨M_B, hMB⟩
  have hPVA : PromiseValid T (fun q => !T q) T := fun q => ⟨id, fun h => by simpa using h⟩
  have hPVB : PromiseValid A (fun q => !A q) A := fun q => ⟨id, fun h => by simpa using h⟩
  let rX : Fin 30 := ⟨12, by omega⟩
  let rTbl : Fin 30 := ⟨13, by omega⟩
  let rScr : Fin 30 := ⟨15, by omega⟩
  let rTbl24 : Fin 30 := ⟨24, by omega⟩
  let decB : StackBlock 30 2 :=
    sbSeq1 (sbMoveWord 30 rTbl rTbl24 rScr)
      (sbSeq2 (sbComposeOracleTally M_B M_A 5 (le_refl 5)) (sbRet 1) (sbRet 0))
  obtain ⟨CE, DE, hEv⟩ := sb_composeOracleTally M_B M_A 5 (le_refl 5)
  let fn : Word → Word → Bool := fun x tbl =>
    let tallyO : Word → Bool := fun q' =>
      decide (q' = List.replicate q'.length true) && tbl.getD q'.length false
    let innerO : Word → Bool := fun q => decide (M_A.eval tallyO q = some true)
    decide (M_B.eval innerO x = some true)
  obtain ⟨p_dec, cd, kd, hp_dec⟩ := sbCompilePairDecider 15 decB fn (CE + 12) (max DE 1) (fun x tbl => by
    let st0 : SBState 30 := fun i => if i.val = 12 then x else if i.val = 13 then tbl else []
    have emv := sb_moveWord (mkFin_ne' (by decide) : rTbl ≠ rTbl24)
      (mkFin_ne' (by decide) : rTbl ≠ rScr) (mkFin_ne' (by decide) : rTbl24 ≠ rScr) st0 rfl rfl
    let s1 := sbUpd (sbUpd st0 rTbl []) rTbl24 tbl
    have hs1_eq : sbUpd (sbUpd st0 rTbl []) rTbl24 (st0 rTbl) = s1 := rfl
    rw [hs1_eq] at emv
    have ev := hEv s1
      (fun r hr => by
        dsimp [s1, st0]
        rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl24]; omega)),
          sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl]; omega))]
        simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
      (fun r hr1 hr2 => by
        dsimp [s1, st0]
        rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl24]; omega))]
        by_cases h13 : r.val = 13
        · rw [show r = rTbl from Fin.ext h13, sbUpd_self]
        · rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl]; omega))]
          simp [show r.val ≠ 12 by omega, h13])
      (fun r hr1 hr2 => by
        dsimp [s1, st0]
        rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl24]; omega)),
          sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl]; omega))]
        simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
    have hs1_12 : s1 ⟨12, by omega⟩ = x := rfl
    have hs1_24 : s1 ⟨24, by omega⟩ = tbl := rfl
    rw [hs1_12, hs1_24] at ev
    set m := x.length + tbl.length + 2
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hmD : m ≤ m ^ max DE 1 := by
      simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ max DE 1 by omega)
    have hce : CE * m ^ DE ≤ CE * m ^ max DE 1 :=
      Nat.mul_le_mul_left CE (Nat.pow_le_pow_right hm1 (le_max_left _ _))
    have h12 : 6 * (st0 rTbl).length + 4 + 1 ≤ 12 * m ^ max DE 1 := by
      have ht : (st0 rTbl).length = tbl.length := rfl
      rw [ht]
      exact le_trans (by dsimp [m]; omega) (Nat.mul_le_mul_left 12 hmD)
    have hfin : 6 * (st0 rTbl).length + 4 + (CE * m ^ DE + 1) ≤ (CE + 12) * m ^ max DE 1 := by
      have : (CE + 12) * m ^ max DE 1 = CE * m ^ max DE 1 + 12 * m ^ max DE 1 := by ring
      linarith only [hce, h12, this]
    change SB (sbComposeOracleTally M_B M_A 5 (le_refl 5)) s1
      (if fn x tbl = true then 0 else 1) s1 (CE * m ^ DE) at ev
    cases hfn : fn x tbl with
    | false =>
        rw [hfn] at ev
        exact ⟨s1, sb_weaken (sb_seq1 emv (sb_seq2_1 ev (sb_ret (0 : Fin 2) s1))) hfin⟩
    | true =>
        rw [hfn] at ev
        exact ⟨s1, sb_weaken (sb_seq1 emv (sb_seq2_0 ev (sb_ret (1 : Fin 2) s1))) hfin⟩)
  let K_arg := max M_B.kL 1
  let cH := M_A.cL * (M_B.cL + 1) ^ M_A.kL
  let kH := K_arg * M_A.kL
  obtain ⟨M_out, _, _, hMout⟩ := buildTallyQueryMachine false p_dec cd kd cH kH
  refine ⟨M_out, fun O hO x => ?_⟩
  have hOT : ∀ q, O q = T q := fun q => by
    cases hTq : T q with
    | true => exact (hO q).1 hTq
    | false => exact (hO q).2 (by simp [hTq])
  let Q := (cH + 1) * (x.length + 1) ^ kH
  let tbl := (List.range Q).map (fun r => O (List.replicate r true))
  have hm := hMout O x
  simp only [Bool.false_eq_true, ↓reduceIte] at hm
  rw [hm, hp_dec]
  have hagreeA : ∀ q : Word, q.length ≤ M_B.maxQueryLen x →
      (fun q => decide (M_A.eval (fun q' => decide (q' = List.replicate q'.length true) &&
        tbl.getD q'.length false) q = some true)) q = A q := by
    intro q hq
    have hq_max : M_A.maxQueryLen q ≤ cH * (x.length + 1) ^ kH := by
      simp only [ClockedOracleMachine.maxQueryLen]
      simp only [ClockedOracleMachine.maxQueryLen] at hq
      have h1k : 1 ≤ (x.length + 1) ^ K_arg := Nat.one_le_pow _ _ (by omega)
      have hpow : (x.length + 1) ^ M_B.kL ≤ (x.length + 1) ^ K_arg :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have harg : q.length + 1 ≤ (M_B.cL + 1) * (x.length + 1) ^ K_arg := by
        have hql : q.length ≤ M_B.cL * (x.length + 1) ^ K_arg :=
          le_trans hq (Nat.mul_le_mul_left M_B.cL hpow)
        have hmul : (M_B.cL + 1) * (x.length + 1) ^ K_arg =
            M_B.cL * (x.length + 1) ^ K_arg + (x.length + 1) ^ K_arg := by ring
        omega
      have hp := Nat.pow_le_pow_left harg M_A.kL
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      simpa [cH, kH, Nat.mul_assoc] using Nat.mul_le_mul_left M_A.cL hp
    have hagreeT : ∀ q' : Word, q'.length ≤ M_A.maxQueryLen q →
        (decide (q' = List.replicate q'.length true) && tbl.getD q'.length false) = T q' := by
      intro q' hq'
      have hltQ : q'.length < Q := by
        have h1 : 1 ≤ (x.length + 1) ^ kH := Nat.one_le_pow _ _ (by omega)
        have h2 : (cH + 1) * (x.length + 1) ^ kH = cH * (x.length + 1) ^ kH + (x.length + 1) ^ kH := by ring
        omega
      by_cases hrep : q' = List.replicate q'.length true
      · have hdec := decide_eq_true hrep
        rw [hdec, Bool.true_and]
        have hget : tbl.getD q'.length false = O (List.replicate q'.length true) := by
          simp only [tbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hltQ,
            Option.map_some, Option.getD_some]
        rw [hget, hOT, ← hrep]
      · have hdec := decide_eq_false hrep
        rw [hdec, Bool.false_and]
        cases hT_q : T q' with
        | false => rfl
        | true =>
            obtain ⟨m, hm_eq⟩ := hT q' hT_q
            subst hm_eq
            simp at hrep
    have hevA := (ClockedOracleMachine.eval_eq_of_agree M_A q hagreeT).1
    dsimp only
    rw [hevA, hMA T hPVA q]
    simp
  have hevB := (ClockedOracleMachine.eval_eq_of_agree M_B x hagreeA).1
  dsimp only [fn]
  rw [hevB, hMB A hPVB x]
  cases B x <;> simp

/-- Every non-adaptive clocked polynomial-time oracle reduction can be simulated by an adaptive
one (`InBM_P_Parallel_Oracle O_yes O_no L → InBM_P_Oracle O_yes O_no L`). -/
theorem inBM_P_Parallel_Oracle_implies_inBM_P_Oracle {O_yes O_no L : Word → Bool}
    (h : InBM_P_Parallel_Oracle O_yes O_no L) : InBM_P_Oracle O_yes O_no L := by
  rcases h with ⟨M, hM⟩
  have mkAdapt : ∀ (p_pred : BinaryMachine.Program) (cp kp : Nat),
      ∃ (p_out : BinaryMachine.Program) (co ko : Nat),
        ∀ pkt ans j : Word,
          BinaryMachine.evaluate p_out (triplePacket pkt ans j)
            (bmClock co ko (triplePacket pkt ans j)) =
            some (decide (BinaryMachine.evaluate p_pred
              (triplePacket (pairPacket pkt (List.replicate ans.length true)) [] j)
              (bmClock cp kp (triplePacket (pairPacket pkt (List.replicate ans.length true)) [] j)) =
              some true)) := by
    intro p_pred cp kp
    let rIn : Fin 21 := ⟨12, by omega⟩
    let rPkt : Fin 21 := ⟨13, by omega⟩
    let rTmp : Fin 21 := ⟨14, by omega⟩
    let rAns : Fin 21 := ⟨15, by omega⟩
    let rJ : Fin 21 := ⟨16, by omega⟩
    let rLen : Fin 21 := ⟨17, by omega⟩
    let rPkt2 : Fin 21 := ⟨18, by omega⟩
    let rScr : Fin 21 := ⟨19, by omega⟩
    let B : StackBlock 21 2 :=
      sbSeq2 (sbUnpackPairTotal 21 rIn rPkt rTmp rScr)
        (sbSeq2 (sbUnpackPairTotal 21 rTmp rAns rJ rScr)
          (sbSeq1 (sbPushLenOnes 21 rAns rLen rScr)
            (sbSeq1 (sbClear 21 rAns)
              (sbSeq1 (sbPackPair 21 rAns rJ rTmp rScr)
                (sbSeq1 (sbPackPair 21 rPkt rLen rPkt2 rScr)
                  (sbSeq1 (sbPackPair 21 rPkt2 rTmp rIn rScr)
                    (sbSeq3 (sbRunClockedBM p_pred cp kp 9 rIn)
                      (sbRet 1) (sbRet 0) (sbRet 0)))))))
          (sbRet 0))
        (sbRet 0)
    obtain ⟨CB, DB, hBM⟩ := sb_runClockedBM_poly p_pred cp kp 9 rIn (by simp [rIn])
    let fn : Word → Bool := fun w =>
      match unpackPairProof w with
      | some (pkt, rest) =>
          match unpackPairProof rest with
          | some (ans, j) =>
              decide (BinaryMachine.evaluate p_pred
                (triplePacket (pairPacket pkt (List.replicate ans.length true)) [] j)
                (bmClock cp kp
                  (triplePacket (pairPacket pkt (List.replicate ans.length true)) [] j)) =
                some true)
          | none => false
      | none => false
    let D_tot := max DB 1 + 1
    let C_tot := CB * 6 ^ DB + 120
    obtain ⟨p_out, co, ko, hp_out⟩ := sbCompileDecider 6 B fn C_tot D_tot (fun w => by
      let st0 : SBState 21 := fun i => if i.val = 12 then w else []
      obtain ⟨s1_raw, eu1, hs1_some, _⟩ := sb_unpackPairTotal (k := 21) (pkt := rIn)
        (rU := rPkt) (rV := rTmp) (rScr := rScr)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st0 rfl rfl rfl
      cases h1 : unpackPairProof w with
      | none =>
          have hw12 : st0 rIn = w := rfl
          rw [hw12, h1] at eu1
          simp only [fn, h1, Bool.false_eq_true, ↓reduceIte]
          have hbd : 20 * w.length + 30 + 1 ≤ C_tot * (w.length + 2) ^ D_tot := by
            have hm1 : 1 ≤ w.length + 2 := by omega
            have hmD : w.length + 2 ≤ (w.length + 2) ^ D_tot := by
              simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
            have hc : 120 ≤ C_tot := by dsimp [C_tot]; omega
            exact le_trans (by omega) (le_trans (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_left C_tot hmD))
          exact ⟨s1_raw, sb_weaken (sb_seq2_1 eu1 (sb_ret (0 : Fin 2) s1_raw)) hbd⟩
      | some pr1 =>
          rcases pr1 with ⟨pkt, rest⟩
          have hw12 : st0 rIn = w := rfl
          have hlen1 := unpackPairProof_len_le' h1
          rw [hw12, h1] at eu1
          let s1 := sbUpd (sbUpd (sbUpd st0 rIn []) rPkt pkt) rTmp rest
          rw [hs1_some pkt rest h1] at eu1
          obtain ⟨s2_raw, eu2, hs2_some, _⟩ := sb_unpackPairTotal (k := 21) (pkt := rTmp)
            (rU := rAns) (rV := rJ) (rScr := rScr)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s1
            (by dsimp [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl)
            (by dsimp [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl)
            (by dsimp [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl)
          have hs1_t : s1 rTmp = rest := by simp [s1]
          rw [hs1_t] at eu2
          cases h2 : unpackPairProof rest with
          | none =>
              rw [h2] at eu2
              simp only [fn, h1, h2, Bool.false_eq_true, ↓reduceIte]
              have hbd : 20 * (st0 rIn).length + 30 + (20 * rest.length + 30 + 1) ≤
                  C_tot * (w.length + 2) ^ D_tot := by
                have hm1 : 1 ≤ w.length + 2 := by omega
                have hmD : w.length + 2 ≤ (w.length + 2) ^ D_tot := by
                  simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
                have hc : 120 ≤ C_tot := by dsimp [C_tot]; omega
                rw [hw12]
                exact le_trans (by omega) (le_trans (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_left C_tot hmD))
              exact ⟨s2_raw, sb_weaken (sb_seq2_0 eu1 (sb_seq2_1 eu2 (sb_ret (0 : Fin 2) s2_raw))) hbd⟩
          | some pr2 =>
              rcases pr2 with ⟨ans, j⟩
              have hlen2 := unpackPairProof_len_le' h2
              rw [h2] at eu2
              let s2 := sbUpd (sbUpd (sbUpd s1 rTmp []) rAns ans) rJ j
              rw [hs2_some ans j h2] at eu2
              have ep1 := sb_pushLenOnes (k := 21) (src := rAns) (dst := rLen) (scr := rScr)
                (by decide) (by decide) (by decide) s2
                (by dsimp only [s2, s1, rIn, rPkt, rTmp, rAns, rJ, rScr]; simp [st0])
              let s3 := sbUpd s2 rLen (List.replicate ans.length true)
              have hs3_eq : sbUpd s2 rLen (List.replicate (s2 rAns).length true ++ s2 rLen) = s3 := by
                have ha2 : s2 rAns = ans := by dsimp [s2]; rw [sbUpd_ne _ (by decide), sbUpd_self]
                have hl2 : s2 rLen = [] := by
                  dsimp only [s2, s1, rIn, rPkt, rTmp, rAns, rJ, rLen]; simp [st0]
                rw [ha2, hl2, List.append_nil]
              rw [hs3_eq] at ep1
              have ecl := sb_clear (k := 21) rAns s3
              let s4 := sbUpd s3 rAns []
              have epk1 := sb_packPair (k := 21) (u := rAns) (r_v := rJ) (out := rTmp) (scr := rScr)
                (by decide) (by decide) (by decide) (by decide) (by decide) s4
                (by dsimp only [s4, s3, s2, s1, rIn, rPkt, rTmp, rAns, rJ, rLen, rScr]; simp [st0])
              let s5 := sbUpd s4 rTmp (pairPacket [] j)
              have hs5_eq : sbUpd s4 rTmp (pairProof (s4 rAns) (s4 rJ) ++ s4 rTmp) = s5 := by
                have h4a : s4 rAns = [] := rfl
                have h4j : s4 rJ = j := by
                  dsimp only [s4, s3, s2, rAns, rJ, rLen]; simp
                have h4t : s4 rTmp = [] := by
                  dsimp only [s4, s3, s2, rTmp, rAns, rJ, rLen]; simp
                rw [h4a, h4j, h4t, List.append_nil]
              rw [hs5_eq] at epk1
              have epk2 := sb_packPair (k := 21) (u := rPkt) (r_v := rLen) (out := rPkt2) (scr := rScr)
                (by decide) (by decide) (by decide) (by decide) (by decide) s5
                (by dsimp only [s5, s4, s3, s2, s1, rIn, rPkt, rTmp, rAns, rJ, rLen, rPkt2, rScr]
                    simp [st0])
              let s6 := sbUpd s5 rPkt2 (pairPacket pkt (List.replicate ans.length true))
              have hs6_eq : sbUpd s5 rPkt2 (pairProof (s5 rPkt) (s5 rLen) ++ s5 rPkt2) = s6 := by
                have h5p : s5 rPkt = pkt := by
                  dsimp only [s5, s4, s3, s2, s1, rPkt, rTmp, rAns, rJ, rLen]; simp
                have h5l : s5 rLen = List.replicate ans.length true := by
                  dsimp only [s5, s4, s3, rTmp, rAns, rLen]; simp
                have h5p2 : s5 rPkt2 = [] := by
                  dsimp only [s5, s4, s3, s2, s1, rIn, rPkt, rTmp, rAns, rJ, rLen, rPkt2]
                  simp [st0]
                rw [h5p, h5l, h5p2, List.append_nil]
              rw [hs6_eq] at epk2
              have epk3 := sb_packPair (k := 21) (u := rPkt2) (r_v := rTmp) (out := rIn) (scr := rScr)
                (by decide) (by decide) (by decide) (by decide) (by decide) s6
                (by dsimp only [s6, s5, s4, s3, s2, s1, rIn, rPkt, rTmp, rAns, rJ, rLen, rPkt2, rScr]
                    simp [st0])
              let s7 := sbUpd s6 rIn
                (triplePacket (pairPacket pkt (List.replicate ans.length true)) [] j)
              have hs7_eq : sbUpd s6 rIn (pairProof (s6 rPkt2) (s6 rTmp) ++ s6 rIn) = s7 := by
                have h6p2 : s6 rPkt2 = pairPacket pkt (List.replicate ans.length true) := rfl
                have h6t : s6 rTmp = pairPacket [] j := by
                  dsimp only [s6, s5, rTmp, rPkt2]; simp
                have h6i : s6 rIn = [] := by
                  dsimp only [s6, s5, s4, s3, s2, s1, rIn, rPkt, rTmp, rAns, rJ, rLen, rPkt2]
                  simp
                rw [h6p2, h6t, h6i, List.append_nil]; rfl
              rw [hs7_eq] at epk3
              have ebm := hBM s7 (fun r hr => by
                dsimp only [s7, s6, s5, s4, s3, s2, s1, rIn, rPkt, rTmp, rAns, rJ, rLen, rPkt2]
                simp only [sbUpd_eq_ite]
                have hr12 : r.val ≠ 12 := by omega
                have hr13 : r.val ≠ 13 := by omega
                have hr14 : r.val ≠ 14 := by omega
                have hr15 : r.val ≠ 15 := by omega
                have hr16 : r.val ≠ 16 := by omega
                have hr17 : r.val ≠ 17 := by omega
                have hr18 : r.val ≠ 18 := by omega
                simp [hr12, hr13, hr14, hr15, hr16, hr17, hr18, st0])
              have hs7_12 : s7 rIn =
                  triplePacket (pairPacket pkt (List.replicate ans.length true)) [] j := rfl
              rw [hs7_12] at ebm
              set m := w.length + 2
              have hm1 : 1 ≤ m := by dsimp [m]; omega
              have hmD : m ≤ m ^ D_tot := by
                simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
              have htrip_len : (triplePacket (pairPacket pkt (List.replicate ans.length true)) [] j).length + 2 ≤
                  6 * m := by
                simp only [triplePacket, pairPacket, pairPacket_length, List.length_replicate,
                  List.length_nil]
                dsimp [m]; omega
              have hbdBM :
                  CB * ((triplePacket (pairPacket pkt (List.replicate ans.length true)) [] j).length + 2) ^ DB ≤
                  CB * 6 ^ DB * m ^ D_tot := by
                have hp := Nat.pow_le_pow_left htrip_len DB
                rw [Nat.mul_pow] at hp
                have hp2 : m ^ DB ≤ m ^ D_tot := Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega)
                simpa [Nat.mul_assoc] using Nat.mul_le_mul_left CB (le_trans hp (Nat.mul_le_mul_left (6 ^ DB) hp2))
              have h120 : 20 * (st0 rIn).length + 30 + (20 * rest.length + 30 +
                  (7 * (s2 rAns).length + 7 + (2 * (s3 rAns).length + 2 +
                    (14 * (s4 rAns).length + 7 * (s4 rJ).length + 20 +
                      (14 * (s5 rPkt).length + 7 * (s5 rLen).length + 20 +
                        (14 * (s6 rPkt2).length + 7 * (s6 rTmp).length + 20 + 1)))))) ≤
                  120 * m ^ D_tot := by
                have l2a : (s2 rAns).length = ans.length := by dsimp [s2]; rw [sbUpd_ne _ (by decide), sbUpd_self]
                have l3a : (s3 rAns).length = ans.length := by
                  dsimp [s3, s2]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
                have l4a : (s4 rAns).length = 0 := rfl
                have l4j : (s4 rJ).length = j.length := by
                  dsimp [s4, s3, s2]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
                have l5p : (s5 rPkt).length = pkt.length := by
                  dsimp [s5, s4, s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
                have l5l : (s5 rLen).length = ans.length := by
                  dsimp [s5, s4, s3]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self,
                    List.length_replicate]
                have l6p2 : (s6 rPkt2).length = 2 * pkt.length + ans.length + 1 := by
                  change (pairPacket pkt (List.replicate ans.length true)).length = _
                  rw [pairPacket_length, List.length_replicate]
                have l6t : (s6 rTmp).length = j.length + 1 := by
                  dsimp [s6, s5]; rw [sbUpd_ne _ (by decide), sbUpd_self, pairPacket_length, List.length_nil]
                  omega
                rw [hw12, l2a, l3a, l4a, l4j, l5p, l5l, l6p2, l6t]
                exact le_trans (by dsimp [m]; omega) (Nat.mul_le_mul_left 120 hmD)
              have hCeq : C_tot * m ^ D_tot = CB * 6 ^ DB * m ^ D_tot + 120 * m ^ D_tot := by
                dsimp [C_tot]; ring
              have hfin : 20 * (st0 rIn).length + 30 + (20 * rest.length + 30 +
                  (7 * (s2 rAns).length + 7 + (2 * (s3 rAns).length + 2 +
                    (14 * (s4 rAns).length + 7 * (s4 rJ).length + 20 +
                      (14 * (s5 rPkt).length + 7 * (s5 rLen).length + 20 +
                        (14 * (s6 rPkt2).length + 7 * (s6 rTmp).length + 20 +
                          (CB * ((triplePacket (pairPacket pkt (List.replicate ans.length true)) [] j).length +
                            2) ^ DB + 1))))))) ≤ C_tot * m ^ D_tot := by
                rw [hCeq]; linarith only [hbdBM, h120]
              simp only [fn, h1, h2]
              cases hev : BinaryMachine.evaluate p_pred
                  (triplePacket (pairPacket pkt (List.replicate ans.length true)) [] j)
                  (bmClock cp kp (triplePacket (pairPacket pkt (List.replicate ans.length true)) [] j)) with
              | none =>
                  rw [hev] at ebm
                  exact ⟨s7, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq1 ep1 (sb_seq1 ecl
                    (sb_seq1 epk1 (sb_seq1 epk2 (sb_seq1 epk3 (sb_seq3_2 (B₀ := sbRet 1) (B₁ := sbRet 0)
                      ebm (sb_ret (0 : Fin 2) s7))))))))) hfin⟩
              | some b =>
                  cases b with
                  | false =>
                      rw [hev] at ebm
                      exact ⟨s7, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq1 ep1 (sb_seq1 ecl
                        (sb_seq1 epk1 (sb_seq1 epk2 (sb_seq1 epk3 (sb_seq3_1 (B₀ := sbRet 1) (B₂ := sbRet 0)
                          ebm (sb_ret (0 : Fin 2) s7))))))))) hfin⟩
                  | true =>
                      rw [hev] at ebm
                      exact ⟨s7, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq1 ep1 (sb_seq1 ecl
                        (sb_seq1 epk1 (sb_seq1 epk2 (sb_seq1 epk3 (sb_seq3_0 (B₁ := sbRet 0) (B₂ := sbRet 0)
                          ebm (sb_ret (1 : Fin 2) s7))))))))) hfin⟩)
    refine ⟨p_out, co, ko, fun pkt ans j => ?_⟩
    rw [hp_out]
    simp [fn, triplePacket, pairPacket, unpackPairProof_pairProof]
  obtain ⟨p_qc, cc, kc, hqc⟩ := mkAdapt M.p_qcont M.cq M.kq
  obtain ⟨p_qb, cb, kb, hqb⟩ := mkAdapt M.p_qbit M.cq M.kq
  let cq' := max cc cb
  let kq' := max kc kb
  let M' : ClockedOracleMachine := { M with p_qcont := p_qc, p_qbit := p_qb, cq := cq', kq := kq' }
  refine ⟨M', fun O hO x => ?_⟩
  have hQ : M'.queryCount x = M.queryCount x := rfl
  have hL : M'.maxQueryLen x = M.maxQueryLen x := rfl
  have hb : ∀ r : Nat, bmOracleAnswers p_qc p_qb cq' kq' (M.maxQueryLen x) O x r =
      ((List.range r).map fun i =>
        O (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen x)
          (pairPacket x (List.replicate i true)) [])) := by
    intro r
    induction r with
    | zero => simp [bmOracleAnswers.eq_1]
    | succ r ih =>
        have hlen_r : (bmOracleAnswers p_qc p_qb cq' kq' (M.maxQueryLen x) O x r).length = r :=
          bmOracleAnswers_length_eq _ _ _ _ _ _ _ _
        have hq : bmBuildQuery p_qc p_qb cq' kq' (M.maxQueryLen x) x
              (bmOracleAnswers p_qc p_qb cq' kq' (M.maxQueryLen x) O x r) =
            bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen x)
              (pairPacket x (List.replicate r true)) [] := by
          simp only [bmBuildQuery]
          congr 1; funext j
          have hqc' := evaluate_mono' (bmClock_mono' (le_max_left cc cb) (le_max_left kc kb) _)
            (hqc x (bmOracleAnswers p_qc p_qb cq' kq' (M.maxQueryLen x) O x r) (List.replicate j true))
          have hqb' := evaluate_mono' (bmClock_mono' (le_max_right cc cb) (le_max_right kc kb) _)
            (hqb x (bmOracleAnswers p_qc p_qb cq' kq' (M.maxQueryLen x) O x r) (List.replicate j true))
          rw [hqc', hqb', hlen_r]
          simp [Option.some.injEq]
        rw [bmOracleAnswers.eq_2, hq, ih, List.range_succ, List.map_append, List.map_singleton]
  have hMx := hM O hO x
  simp only [ClockedOracleMachine.eval, bmOracleEval, ClockedOracleMachine.evalNonAdaptive,
    ClockedOracleMachine.nonAdaptiveQueries] at hMx ⊢
  rw [List.map_map] at hMx
  change BinaryMachine.evaluate M.p_dec
      (pairPacket x (bmOracleAnswers p_qc p_qb cq' kq' (M.maxQueryLen x) O x (M.queryCount x)))
      (bmClock M.cd M.kd
        (pairPacket x (bmOracleAnswers p_qc p_qb cq' kq' (M.maxQueryLen x) O x (M.queryCount x)))) =
    some (L x)
  rw [hb (M.queryCount x)]
  exact hMx

/-- Proposition 2.6 of Hirsch `TR26-352`: for every tally `NP` oracle `T`,
`P^T = P_∥^T` (`InBM_P_Lang T L ↔ InBM_P_Parallel_Lang T L`) and `T ∈ ONP`. -/
theorem prop_2_6_tally_NP_parallel {T : Word → Bool} (hT : InBM_Tally_NP T) :
    (∀ L : Word → Bool, InBM_P_Lang T L ↔ InBM_P_Parallel_Lang T L) ∧ InBM_ONP T := by
  refine ⟨fun L => ⟨fun hL => ?_, fun hL => ?_⟩, inBM_Tally_NP_implies_inBM_ONP hT⟩
  · rcases hL with ⟨M, hM⟩
    have hPV : PromiseValid T (fun q => !T q) T := fun q => ⟨id, fun h => by simpa using h⟩
    let rX : Fin 26 := ⟨12, by omega⟩
    let rTbl : Fin 26 := ⟨13, by omega⟩
    let rScr : Fin 26 := ⟨15, by omega⟩
    let rTbl24 : Fin 26 := ⟨24, by omega⟩
    let decB : StackBlock 26 2 :=
      sbSeq1 (sbMoveWord 26 rTbl rTbl24 rScr)
        (sbSeq2 (sbEvalOracle M 1 (sbTallyLookup 1)) (sbRet 1) (sbRet 0))
    obtain ⟨CE, DE, hEv⟩ := sb_evalTallyTable M 1 (by omega)
    let fn : Word → Word → Bool := fun x tbl =>
      decide (M.eval (fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false) x =
        some true)
    obtain ⟨p_dec, cd, kd, hp_dec⟩ := sbCompilePairDecider 11 decB fn (CE + 12) (max DE 1)
      (fun x tbl => by
        let st0 : SBState 26 := fun i => if i.val = 12 then x else if i.val = 13 then tbl else []
        have emv := sb_moveWord (mkFin_ne' (by decide) : rTbl ≠ rTbl24)
          (mkFin_ne' (by decide) : rTbl ≠ rScr) (mkFin_ne' (by decide) : rTbl24 ≠ rScr) st0 rfl rfl
        let s1 := sbUpd (sbUpd st0 rTbl []) rTbl24 tbl
        have hs1_eq : sbUpd (sbUpd st0 rTbl []) rTbl24 (st0 rTbl) = s1 := rfl
        rw [hs1_eq] at emv
        have ev := hEv s1
          (fun r hr => by
            dsimp [s1, st0]
            rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl24]; omega)),
              sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl]; omega))]
            simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
          (fun r hr1 hr2 => by
            dsimp [s1, st0]; rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl24]; omega))]
            by_cases h13 : r.val = 13
            · rw [show r = rTbl from Fin.ext h13, sbUpd_self]
            · rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl]; omega))]; simp [show r.val ≠ 12 by omega, h13])
        have hs1_12 : s1 ⟨12, by omega⟩ = x := rfl
        have hs1_24 : s1 ⟨24, by omega⟩ = tbl := rfl
        rw [hs1_12, hs1_24] at ev
        set m := x.length + tbl.length + 2
        have hm1 : 1 ≤ m := by dsimp [m]; omega
        have hmD : m ≤ m ^ max DE 1 := by
          simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ max DE 1 by omega)
        have hce : CE * m ^ DE ≤ CE * m ^ max DE 1 :=
          Nat.mul_le_mul_left CE (Nat.pow_le_pow_right hm1 (le_max_left _ _))
        have h12 : 6 * (st0 rTbl).length + 4 + 1 ≤ 12 * m ^ max DE 1 := by
          have ht : (st0 rTbl).length = tbl.length := rfl
          rw [ht]
          exact le_trans (by dsimp [m]; omega) (Nat.mul_le_mul_left 12 hmD)
        have hfin : 6 * (st0 rTbl).length + 4 + (CE * m ^ DE + 1) ≤ (CE + 12) * m ^ max DE 1 := by
          have : (CE + 12) * m ^ max DE 1 = CE * m ^ max DE 1 + 12 * m ^ max DE 1 := by ring
          linarith only [hce, h12, this]
        change SB (sbEvalOracle M 1 (sbTallyLookup 1)) s1
          (if fn x tbl = true then 0 else 1) s1 (CE * m ^ DE) at ev
        cases hfn : fn x tbl with
        | false =>
            rw [hfn] at ev
            exact ⟨s1, sb_weaken (sb_seq1 emv (sb_seq2_1 ev (sb_ret (0 : Fin 2) s1))) hfin⟩
        | true =>
            rw [hfn] at ev
            exact ⟨s1, sb_weaken (sb_seq1 emv (sb_seq2_0 ev (sb_ret (1 : Fin 2) s1))) hfin⟩)
    obtain ⟨M_na, _, _, hMna⟩ := buildTallyQueryMachine true p_dec cd kd M.cL M.kL
    refine ⟨M_na, fun O hO x => ?_⟩
    have hOT : ∀ q, O q = T q := fun q => by
      cases hTq : T q with
      | true => exact (hO q).1 hTq
      | false => exact (hO q).2 (by simp [hTq])
    let Q := (M.cL + 1) * (x.length + 1) ^ M.kL
    let tbl := (List.range Q).map (fun r => O (List.replicate r true))
    have hm := hMna O x
    simp only [↓reduceIte] at hm
    rw [hm, hp_dec]
    have hagree : ∀ q : Word, q.length ≤ M.maxQueryLen x →
        (decide (q = List.replicate q.length true) && tbl.getD q.length false) = T q := by
      intro q hq
      have hltQ : q.length < Q := by
        simp only [ClockedOracleMachine.maxQueryLen] at hq
        have h1 : 1 ≤ (x.length + 1) ^ M.kL := Nat.one_le_pow _ _ (by omega)
        have h2 : (M.cL + 1) * (x.length + 1) ^ M.kL = M.cL * (x.length + 1) ^ M.kL + (x.length + 1) ^ M.kL := by ring
        omega
      by_cases hrep : q = List.replicate q.length true
      · rw [decide_eq_true hrep, Bool.true_and]
        have hget : tbl.getD q.length false = O (List.replicate q.length true) := by
          simp only [tbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hltQ,
            Option.map_some, Option.getD_some]
        rw [hget, hOT, ← hrep]
      · rw [decide_eq_false hrep, Bool.false_and]
        cases hTq : T q with
        | false => rfl
        | true => obtain ⟨m, rfl⟩ := hT.1 q hTq; simp at hrep
    have hev := (ClockedOracleMachine.eval_eq_of_agree M x hagree).1
    dsimp only [fn]
    rw [hev, hM T hPV x]
    cases L x <;> simp
  · exact inBM_P_Parallel_Oracle_implies_inBM_P_Oracle hL

/-- Disjoint union of two tally `NP` languages (`InBM_Tally_NP T₀ → InBM_Tally_NP T₁ → ∃ T, ...`)
packed by parity of length. -/
theorem join_tally_NP {T₀ T₁ : Word → Bool}
    (h₀ : InBM_Tally_NP T₀) (h₁ : InBM_Tally_NP T₁) :
    ∃ T : Word → Bool, InBM_Tally_NP T ∧ InBM_P_Lang T T₀ ∧ InBM_P_Lang T T₁ := by
  let T : Word → Bool := fun x =>
    decide (x = List.replicate x.length true) &&
      if x.length % 2 == 0 then T₀ (List.replicate (x.length / 2) true)
      else T₁ (List.replicate (x.length / 2) true)
  have hT_tally : InBM_Tally T := by
    intro x hx
    simp only [T, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact ⟨x.length, hx.1⟩
  have hT_NP : SATCertificate.InNP T := by
    rcases h₀ with ⟨hT0, p₀, cw₀, kw₀, ct₀, kt₀, hNP₀⟩
    rcases h₁ with ⟨hT1, p₁, cw₁, kw₁, ct₁, kt₁, hNP₁⟩
    let cw := max cw₀ cw₁
    let kw := max kw₀ kw₁
    let rZ : Fin 24 := ⟨12, by omega⟩
    let rW : Fin 24 := ⟨13, by omega⟩
    let rHalf : Fin 24 := ⟨14, by omega⟩
    let rFlag : Fin 24 := ⟨15, by omega⟩
    let rArg : Fin 24 := ⟨16, by omega⟩
    let rO1 : Fin 24 := ⟨17, by omega⟩
    let rO2 : Fin 24 := ⟨18, by omega⟩
    let rBa : Fin 24 := ⟨19, by omega⟩
    let rPw : Fin 24 := ⟨20, by omega⟩
    let rS1 : Fin 24 := ⟨21, by omega⟩
    let rS2 : Fin 24 := ⟨22, by omega⟩
    let checkBranch (p : BinaryMachine.Program) (cwB kwB ctB ktB : Nat) : StackBlock 24 2 :=
      sbSeq2 (sbCheckPolyLen false 24 cwB kwB rHalf rW rO1 rO2 rBa rPw rS1 rS2)
        (sbSeq1 (sbCopyWord 24 rW rArg rS1)
          (sbSeq1 (sbCopyWord 24 rHalf rArg rS1)
            (sbSeq3 (sbRunFuelBM p ctB ktB 12 rArg rHalf) (sbRet 1) (sbRet 0) (sbRet 0))))
        (sbRet 0)
    let B : StackBlock 24 2 :=
      sbSeq2 (sbHalveParity 24 rZ rHalf rFlag)
        (checkBranch p₀ cw₀ kw₀ ct₀ kt₀)
        (checkBranch p₁ cw₁ kw₁ ct₁ kt₁)
    obtain ⟨CL0, DL0, hL0⟩ := sb_checkPolyLen false 24 cw₀ kw₀
      (rX := rHalf) (rW := rW) (rOut1 := rO1) (rOut2 := rO2)
      (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
    obtain ⟨CL1, DL1, hL1⟩ := sb_checkPolyLen false 24 cw₁ kw₁
      (rX := rHalf) (rW := rW) (rOut1 := rO1) (rOut2 := rO2)
      (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
    obtain ⟨CF0, DF0, hF0⟩ := sb_runFuelBM_poly p₀ ct₀ kt₀ 12 rArg rHalf (by decide) (by decide)
    obtain ⟨CF1, DF1, hF1⟩ := sb_runFuelBM_poly p₁ ct₁ kt₁ 12 rArg rHalf (by decide) (by decide)
    let fn : Word → Word → Bool := fun z w =>
      let h := List.replicate (z.length / 2) true
      if z.length % 2 == 0 then
        decide (w.length = cw₀ * (h.length + 1) ^ kw₀) &&
          decide (BinaryMachine.evaluate p₀ (h ++ w) (ct₀ * (h.length + 1) ^ kt₀) = some true)
      else
        decide (w.length = cw₁ * (h.length + 1) ^ kw₁) &&
          decide (BinaryMachine.evaluate p₁ (h ++ w) (ct₁ * (h.length + 1) ^ kt₁) = some true)
    let D_tot := max (max DL0 DF0) (max DL1 DF1) + 1
    let C_tot := CL0 + CF0 * 2 ^ DF0 + CL1 + CF1 * 2 ^ DF1 + 80
    obtain ⟨p_out, co, ko, hp_out⟩ := sbCompilePairDecider 9 B fn C_tot D_tot (fun z w => by
      let st0 : SBState 24 := fun i => if i.val = 12 then z else if i.val = 13 then w else []
      set m := z.length + w.length + 2
      have hm1 : 1 ≤ m := by dsimp [m]; omega
      have hmD : m ≤ m ^ D_tot := by
        simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
      have hCeq : C_tot * m ^ D_tot = CL0 * m ^ D_tot + CF0 * 2 ^ DF0 * m ^ D_tot +
          CL1 * m ^ D_tot + CF1 * 2 ^ DF1 * m ^ D_tot + 80 * m ^ D_tot := by dsimp [C_tot]; ring
      have ehp := sb_halveParity (k := 24) (rIn := rZ) (rHalf := rHalf) (rFlag := rFlag)
        (by decide) (by decide) (by decide) st0 rfl
      have hst0_z : st0 rZ = z := rfl
      rw [hst0_z] at ehp
      let h := List.replicate (z.length / 2) true
      let s1 := sbUpd (sbUpd st0 rZ []) rHalf (h ++ st0 rHalf)
      have hs1_h : s1 rHalf = h := by dsimp only [s1, rZ, rHalf]; simp [st0]
      have hs1_w : s1 rW = w := by dsimp only [s1, rZ, rHalf, rW]; simp [st0]
      have mkBranch : ∀ (pB : BinaryMachine.Program) (cwB kwB ctB ktB CL DF CF DL : Nat)
          (hLB : ∀ (st : SBState 24), st rO1 = [] → st rO2 = [] → st rBa = [] → st rPw = [] →
            st rS1 = [] → st rS2 = [] →
            SB (sbCheckPolyLen false 24 cwB kwB rHalf rW rO1 rO2 rBa rPw rS1 rS2) st
              (if decide ((st rW).length = cwB * ((st rHalf).length + 1) ^ kwB) then 0 else 1)
              st (CL * ((st rHalf).length + (st rW).length + 2) ^ DL))
          (hFB : ∀ (st : SBState 24), (∀ r : Fin 24, r.val < 12 → st r = []) →
            SB (sbRunFuelBM pB ctB ktB 12 rArg rHalf) st
              (match BinaryMachine.evaluate pB (st rArg) (ctB * ((st rHalf).length + 1) ^ ktB) with
               | some true => 0 | some false => 1 | none => 2)
              st (CF * ((st rArg).length + (st rHalf).length + 2) ^ DF)),
          DL ≤ D_tot → DF ≤ D_tot →
          ∃ st', SB (checkBranch pB cwB kwB ctB ktB) s1
            (if (decide (w.length = cwB * (h.length + 1) ^ kwB) &&
                decide (BinaryMachine.evaluate pB (h ++ w) (ctB * (h.length + 1) ^ ktB) = some true))
             then 1 else 0)
            st' (CL * m ^ D_tot + CF * 2 ^ DF * m ^ D_tot + 30 * m ^ D_tot) := by
        intro pB cwB kwB ctB ktB CL DF CF DL hLB hFB hDL hDF
        have eL := hLB s1
          (by dsimp only [s1, rZ, rHalf, rO1]; simp [st0])
          (by dsimp only [s1, rZ, rHalf, rO2]; simp [st0])
          (by dsimp only [s1, rZ, rHalf, rBa]; simp [st0])
          (by dsimp only [s1, rZ, rHalf, rPw]; simp [st0])
          (by dsimp only [s1, rZ, rHalf, rS1]; simp [st0])
          (by dsimp only [s1, rZ, rHalf, rS2]; simp [st0])
        rw [hs1_h, hs1_w] at eL
        have hbdL : CL * (h.length + w.length + 2) ^ DL ≤ CL * m ^ D_tot := by
          have hl : h.length + w.length + 2 ≤ m := by simp [h, m]; omega
          exact Nat.mul_le_mul_left CL (le_trans (Nat.pow_le_pow_left hl DL)
            (Nat.pow_le_pow_right hm1 hDL))
        by_cases hwl : w.length = cwB * (h.length + 1) ^ kwB
        · have hdec_wl : decide (w.length = cwB * (h.length + 1) ^ kwB) = true := decide_eq_true hwl
          rw [hdec_wl] at eL
          have ec1 := sb_copyWord (k := 24) (src := rW) (dst := rArg) (scr := rS1)
            (by decide) (by decide) (by decide) s1
            (by dsimp only [s1, rZ, rHalf, rS1]; simp [st0])
          let s2 := sbUpd s1 rArg w
          have hs2_eq : sbUpd s1 rArg (s1 rW ++ s1 rArg) = s2 := by
            have h1' : s1 rArg = [] := by dsimp only [s1, rZ, rHalf, rArg]; simp [st0]
            rw [hs1_w, h1', List.append_nil]
          rw [hs2_eq] at ec1
          have ec2 := sb_copyWord (k := 24) (src := rHalf) (dst := rArg) (scr := rS1)
            (by decide) (by decide) (by decide) s2
            (by dsimp only [s2, s1, rZ, rHalf, rArg, rS1]; simp [st0])
          let s3 := sbUpd s2 rArg (h ++ w)
          have hs3_eq : sbUpd s2 rArg (s2 rHalf ++ s2 rArg) = s3 := by
            have h1' : s2 rHalf = h := by dsimp only [s2, rHalf, rArg]; rw [sbUpd_ne _ (by decide), hs1_h]
            have h2' : s2 rArg = w := by simp [s2]
            rw [h1', h2']
          rw [hs3_eq] at ec2
          have eF := hFB s3 (fun r hr => by
            dsimp only [s3, s2, s1, rZ, rHalf, rArg]
            simp only [sbUpd_eq_ite]
            have hr12 : r.val ≠ 12 := by omega
            have hr13 : r.val ≠ 13 := by omega
            have hr14 : r.val ≠ 14 := by omega
            have hr16 : r.val ≠ 16 := by omega
            simp [hr12, hr13, hr14, hr16, st0])
          have hs3_a : s3 rArg = h ++ w := by simp [s3]
          have hs3_h : s3 rHalf = h := by
            dsimp only [s3, s2, rHalf, rArg]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hs1_h]
          rw [hs3_a, hs3_h] at eF
          have hbdF : CF * ((h ++ w).length + h.length + 2) ^ DF ≤ CF * 2 ^ DF * m ^ D_tot := by
            have hl : (h ++ w).length + h.length + 2 ≤ 2 * m := by simp [h, m]; omega
            have hp := Nat.pow_le_pow_left hl DF
            rw [Nat.mul_pow] at hp
            have hp2 : m ^ DF ≤ m ^ D_tot := Nat.pow_le_pow_right hm1 hDF
            simpa [Nat.mul_assoc] using Nat.mul_le_mul_left CF (le_trans hp (Nat.mul_le_mul_left (2 ^ DF) hp2))
          have h30 : 7 * (s1 rW).length + 5 + (7 * (s2 rHalf).length + 5 + 1) ≤ 30 * m ^ D_tot := by
            have hw' : (s1 rW).length = w.length := congrArg List.length hs1_w
            have hh' : (s2 rHalf).length = h.length := by
              dsimp only [s2, rHalf, rArg]; rw [sbUpd_ne _ (by decide), hs1_h]
            rw [hw', hh']
            exact le_trans (by simp [h, m]; omega) (Nat.mul_le_mul_left 30 hmD)
          cases hev : BinaryMachine.evaluate pB (h ++ w) (ctB * (h.length + 1) ^ ktB) with
          | none =>
              rw [hev] at eF
              simp only [hwl, decide_true, Bool.true_and, reduceCtorEq, decide_false,
                Bool.false_eq_true, ↓reduceIte]
              refine ⟨s3, sb_weaken (sb_seq2_0 eL (sb_seq1 ec1 (sb_seq1 ec2
                (sb_seq3_2 (B₀ := sbRet 1) (B₁ := sbRet 0) eF (sb_ret (0 : Fin 2) s3))))) ?_⟩
              omega
          | some b =>
              cases b with
              | false =>
                  rw [hev] at eF
                  simp only [hwl, decide_true, Bool.true_and, Option.some.injEq,
                    Bool.false_eq_true, decide_false, ↓reduceIte]
                  refine ⟨s3, sb_weaken (sb_seq2_0 eL (sb_seq1 ec1 (sb_seq1 ec2
                    (sb_seq3_1 (B₀ := sbRet 1) (B₂ := sbRet 0) eF (sb_ret (0 : Fin 2) s3))))) ?_⟩
                  omega
              | true =>
                  rw [hev] at eF
                  simp only [hwl, decide_true, Bool.true_and, ↓reduceIte]
                  refine ⟨s3, sb_weaken (sb_seq2_0 eL (sb_seq1 ec1 (sb_seq1 ec2
                    (sb_seq3_0 (B₁ := sbRet 0) (B₂ := sbRet 0) eF (sb_ret (1 : Fin 2) s3))))) ?_⟩
                  omega
        · have hdec_wl : decide (w.length = cwB * (h.length + 1) ^ kwB) = false := decide_eq_false hwl
          rw [hdec_wl] at eL
          simp only [hdec_wl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have h30 : 1 ≤ 30 * m ^ D_tot := le_trans (by dsimp [m]; omega) (Nat.mul_le_mul_left 30 hmD)
          refine ⟨s1, sb_weaken (sb_seq2_1 eL (sb_ret (0 : Fin 2) s1)) ?_⟩
          omega
      have h40 : 4 * z.length + 6 ≤ 80 * m ^ D_tot :=
        le_trans (by dsimp [m]; omega) (Nat.mul_le_mul_left 80 hmD)
      by_cases hmod : z.length % 2 = 0
      · have hmod' : (z.length % 2 == 0) = true := beq_iff_eq.mpr hmod
        obtain ⟨st', hst'⟩ := mkBranch p₀ cw₀ kw₀ ct₀ kt₀ CL0 DF0 CF0 DL0 hL0
          hF0 (by dsimp [D_tot]; omega) (by dsimp [D_tot]; omega)
        simp only [hmod, ↓reduceIte] at ehp
        simp only [fn, hmod', ↓reduceIte] at st' hst' ⊢
        refine ⟨st', sb_weaken (sb_seq2_0 ehp hst') ?_⟩
        rw [hCeq]; omega
      · have hmod' : (z.length % 2 == 0) = false := show (z.length % 2 == 0) = false from by simp [hmod]
        obtain ⟨st', hst'⟩ := mkBranch p₁ cw₁ kw₁ ct₁ kt₁ CL1 DF1 CF1 DL1 hL1
          hF1 (by dsimp [D_tot]; omega) (by dsimp [D_tot]; omega)
        simp only [hmod, ↓reduceIte] at ehp
        simp only [fn, hmod', Bool.false_eq_true, ↓reduceIte] at st' hst' ⊢
        refine ⟨st', sb_weaken (sb_seq2_1 ehp hst') ?_⟩
        rw [hCeq]; omega)
    exact inNP_tally_of_pairVerifier hT_tally p_out cw kw co ko (fun n => by
      refine ⟨fun hTn => ?_, fun ⟨w, hw, hev⟩ => ?_⟩
      · by_cases hmod : n % 2 = 0
        · have hmod' : (n % 2 == 0) = true := beq_iff_eq.mpr hmod
          simp only [T, List.length_replicate, decide_true, Bool.true_and, hmod', ↓reduceIte] at hTn
          obtain ⟨w, hw, hev⟩ := (hNP₀ _).mp hTn
          simp only [List.length_replicate] at hw hev
          have hw_le : w.length ≤ cw * (n + 1) ^ kw := by
            rw [hw]
            have h1 : n / 2 + 1 ≤ n + 1 := by omega
            exact le_trans (Nat.mul_le_mul_left cw₀ (Nat.pow_le_pow_left h1 kw₀))
              (le_trans (Nat.mul_le_mul_left cw₀ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
                (Nat.mul_le_mul_right _ (le_max_left _ _)))
          refine ⟨w, hw_le, ?_⟩
          rw [hp_out]
          simp only [fn, List.length_replicate, hmod', ↓reduceIte, hw, decide_true, Bool.true_and, hev]
        · have hmod' : (n % 2 == 0) = false := show (n % 2 == 0) = false from by simp [hmod]
          simp only [T, List.length_replicate, decide_true, Bool.true_and, hmod', Bool.false_eq_true,
            ↓reduceIte] at hTn
          obtain ⟨w, hw, hev⟩ := (hNP₁ _).mp hTn
          simp only [List.length_replicate] at hw hev
          have hw_le : w.length ≤ cw * (n + 1) ^ kw := by
            rw [hw]
            have h1 : n / 2 + 1 ≤ n + 1 := by omega
            exact le_trans (Nat.mul_le_mul_left cw₁ (Nat.pow_le_pow_left h1 kw₁))
              (le_trans (Nat.mul_le_mul_left cw₁ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
                (Nat.mul_le_mul_right _ (le_max_right _ _)))
          refine ⟨w, hw_le, ?_⟩
          rw [hp_out]
          simp only [fn, List.length_replicate, hmod', Bool.false_eq_true, ↓reduceIte, hw,
            decide_true, Bool.true_and, hev]
      · rw [hp_out] at hev
        simp only [fn, List.length_replicate, Option.some.injEq] at hev
        by_cases hmod : n % 2 = 0
        · have hmod' : (n % 2 == 0) = true := beq_iff_eq.mpr hmod
          simp only [hmod', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hev
          simp only [T, List.length_replicate, decide_true, Bool.true_and, hmod', ↓reduceIte]
          exact (hNP₀ _).mpr ⟨w, by simpa using hev.1, by simpa using hev.2⟩
        · have hmod' : (n % 2 == 0) = false := show (n % 2 == 0) = false from by simp [hmod]
          simp only [hmod', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hev
          simp only [T, List.length_replicate, decide_true, Bool.true_and, hmod',
            Bool.false_eq_true, ↓reduceIte]
          exact (hNP₁ _).mpr ⟨w, by simpa using hev.1, by simpa using hev.2⟩)
  have mkRed : ∀ (odd : Bool) (Tb : Word → Bool), InBM_Tally Tb →
      (∀ n, Tb (List.replicate n true) = T (List.replicate (2 * n + if odd then 1 else 0) true)) →
      InBM_P_Lang T Tb := by
    intro odd Tb hTb hEq
    let rX : Fin 18 := ⟨12, by omega⟩
    let rTbl : Fin 18 := ⟨13, by omega⟩
    let rCopy : Fin 18 := ⟨14, by omega⟩
    let rFlag : Fin 18 := ⟨15, by omega⟩
    let rIdx : Fin 18 := ⟨16, by omega⟩
    let rScr : Fin 18 := ⟨17, by omega⟩
    let buildIdx : StackBlock 18 1 :=
      if odd then
        sbSeq1 (sbCopyWord 18 rX rIdx rScr) (sbSeq1 (sbCopyWord 18 rX rIdx rScr) (.push rIdx true))
      else
        sbSeq1 (sbCopyWord 18 rX rIdx rScr) (sbCopyWord 18 rX rIdx rScr)
    let decB : StackBlock 18 2 :=
      sbSeq1 (sbCopyWord 18 rX rCopy rScr)
        (sbSeq2 (sbAllTrueDestr 18 rCopy rFlag)
          (sbSeq1 buildIdx (sbSeq2 (sbIndexBoolList 18 rIdx rTbl rFlag) (sbRet 1) (sbRet 0)))
          (sbRet 0))
    let fn : Word → Word → Bool := fun x tbl =>
      decide (x = List.replicate x.length true) &&
      tbl.getD (2 * x.length + if odd then 1 else 0) false
    obtain ⟨p_dec, cd, kd, hp_dec⟩ := sbCompilePairDecider 3 decB fn 60 1 (fun x tbl => by
      let st0 : SBState 18 := fun i => if i.val = 12 then x else if i.val = 13 then tbl else []
      have ec := sb_copyWord (k := 18) (src := rX) (dst := rCopy) (scr := rScr)
        (by decide) (by decide) (by decide) st0 rfl
      let s1 := sbUpd st0 rCopy x
      have hs1_eq : sbUpd st0 rCopy (st0 rX ++ st0 rCopy) = s1 := by simp [s1, st0, rX, rCopy]
      rw [hs1_eq] at ec
      have eat := sb_allTrueDestr (k := 18) (rIn := rCopy) (rFlag := rFlag) (by decide) s1 rfl
      have hs1_c : s1 rCopy = x := rfl
      rw [hs1_c] at eat
      let s2 := sbUpd s1 rCopy []
      by_cases hx : x = List.replicate x.length true
      · rw [decide_eq_true hx] at eat
        have ebi : SB buildIdx s2 0
            (sbUpd s2 rIdx (List.replicate (2 * x.length + if odd then 1 else 0) true))
            (14 * x.length + 12) := by
          have ec1 := sb_copyWord (k := 18) (src := rX) (dst := rIdx) (scr := rScr)
            (by decide) (by decide) (by decide) s2 rfl
          let s3 := sbUpd s2 rIdx x
          have hs3_eq : sbUpd s2 rIdx (s2 rX ++ s2 rIdx) = s3 := by
            dsimp only [s3, s2, s1, rX, rCopy, rIdx]; simp [st0]
          rw [hs3_eq] at ec1
          have ec2 := sb_copyWord (k := 18) (src := rX) (dst := rIdx) (scr := rScr)
            (by decide) (by decide) (by decide) s3 rfl
          let s4 := sbUpd s3 rIdx (x ++ x)
          have hs4_eq : sbUpd s3 rIdx (s3 rX ++ s3 rIdx) = s4 := by
            dsimp only [s4, s3, s2, s1, rX, rCopy, rIdx]; simp [st0]
          rw [hs4_eq] at ec2
          have hxx : x ++ x = List.replicate (2 * x.length) true := by
            conv_lhs => rw [hx]
            rw [← List.replicate_add, show x.length + x.length = 2 * x.length by omega]
          have hs2x : s2 rX = x := rfl
          have hs3x : s3 rX = x := rfl
          have hcost_idx : 7 * (s2 rX).length + 5 + (7 * (s3 rX).length + 5 + 1) ≤ 14 * x.length + 12 := by
            rw [hs2x, hs3x]; omega
          cases odd
          · simp only [buildIdx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            dsimp only [s4] at ec2
            rw [hxx] at ec2
            exact sb_weaken (sb_seq1 ec1 ec2) (by omega)
          · simp only [buildIdx, ↓reduceIte]
            have ep := sb_push rIdx true s4
            have hst : sbUpd s4 rIdx (true :: s4 rIdx) =
                sbUpd s2 rIdx (List.replicate (2 * x.length + 1) true) := by
              have h4i : s4 rIdx = x ++ x := by simp [s4]
              have h1 : true :: s4 rIdx = List.replicate (2 * x.length + 1) true := by
                rw [h4i, hxx]; exact (List.replicate_succ).symm
              funext r
              by_cases hr : r = rIdx
              · subst hr
                simp only [sbUpd_self]
                exact h1
              · simp [s4, s3, sbUpd, hr]
            rw [hst] at ep
            exact sb_weaken (sb_seq1 ec1 (sb_seq1 ec2 ep)) (by omega)
        let s5 := sbUpd s2 rIdx (List.replicate (2 * x.length + if odd then 1 else 0) true)
        have eidx := sb_indexBoolList (k := 18) (rIdx := rIdx) (rLst := rTbl) (rFlag := rFlag)
          (by decide) (by decide) (by decide) s5 rfl
        have hs5_idx : s5 rIdx = List.replicate (2 * x.length + if odd then 1 else 0) true := rfl
        have hs5_tbl : s5 rTbl = tbl := rfl
        rw [hs5_idx, hs5_tbl, List.length_replicate] at eidx
        let bit := tbl.getD (2 * x.length + if odd then 1 else 0) false
        let s6 := sbUpd (sbUpd s5 rIdx []) rTbl []
        have hstx0 : st0 rX = x := rfl
        have hbd : 7 * (st0 rX).length + 5 + (3 * x.length + 5 + (14 * x.length + 12 +
            (3 * (2 * x.length + if odd then 1 else 0) + 2 * tbl.length + 9 + 1))) ≤
            60 * (x.length + tbl.length + 2) ^ 1 := by
          rw [hstx0, Nat.pow_one]; cases odd <;> simp <;> omega
        have hfn : fn x tbl = bit := by simp [fn, bit, decide_eq_true hx]
        rw [hfn]
        cases hbit : bit
        · simp only [bit, hbit] at eidx
          simp only [Bool.false_eq_true, ↓reduceIte] at eidx ⊢
          exact ⟨s6, sb_weaken (sb_seq1 ec (sb_seq2_0 eat (sb_seq1 ebi
            (sb_seq2_1 eidx (sb_ret (0 : Fin 2) s6))))) hbd⟩
        · simp only [bit, hbit] at eidx
          simp only [↓reduceIte] at eidx ⊢
          exact ⟨s6, sb_weaken (sb_seq1 ec (sb_seq2_0 eat (sb_seq1 ebi
            (sb_seq2_0 eidx (sb_ret (1 : Fin 2) s6))))) hbd⟩
      · rw [decide_eq_false hx] at eat
        have hfn : fn x tbl = false := by simp [fn, hx]
        rw [hfn]
        have hstx0 : st0 rX = x := rfl
        have hbd : 7 * (st0 rX).length + 5 + (3 * x.length + 5 + 1) ≤
            60 * (x.length + tbl.length + 2) ^ 1 := by rw [hstx0, Nat.pow_one]; omega
        exact ⟨s2, sb_weaken (sb_seq1 ec (sb_seq2_1 eat (sb_ret (0 : Fin 2) s2))) hbd⟩)
    obtain ⟨M, _, _, hM⟩ := buildTallyQueryMachine false p_dec cd kd 2 1
    refine ⟨M, fun O hO x => ?_⟩
    have hOT : ∀ q, O q = T q := fun q => by
      cases hTq : T q with
      | true => exact (hO q).1 hTq
      | false => exact (hO q).2 (by simp [hTq])
    have hm := hM O x
    simp only [Bool.false_eq_true, ↓reduceIte] at hm
    rw [hm, hp_dec]
    by_cases hx : x = List.replicate x.length true
    · have hltQ : 2 * x.length + (if odd then 1 else 0) < (2 + 1) * (x.length + 1) ^ 1 := by
        cases odd <;> simp <;> omega
      have hget : ((List.range ((2 + 1) * (x.length + 1) ^ 1)).map
            (fun r => O (List.replicate r true))).getD (2 * x.length + if odd then 1 else 0) false =
          T (List.replicate (2 * x.length + if odd then 1 else 0) true) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hltQ,
          Option.map_some, Option.getD_some, hOT]
      have hTbx : Tb x = T (List.replicate (2 * x.length + if odd then 1 else 0) true) := by
        conv_lhs => rw [hx]
        exact hEq x.length
      dsimp only [fn]
      rw [decide_eq_true hx, Bool.true_and, hget, ← hTbx]
    · have hTbF : Tb x = false := by
        cases hTbx : Tb x with
        | false => rfl
        | true => obtain ⟨m, hm⟩ := hTb x hTbx; subst hm; simp at hx
      simp [fn, hx, hTbF]
  refine ⟨T, ⟨hT_tally, hT_NP⟩, mkRed false T₀ h₀.1 (fun n => ?_), mkRed true T₁ h₁.1 (fun n => ?_)⟩
  · have hm : (2 * n) % 2 = 0 := by omega
    have hd : (2 * n) / 2 = n := by omega
    simp [T, hm, hd]
  · have hm : (2 * n + 1) % 2 = 1 := by omega
    have hd : (2 * n + 1) / 2 = n := by omega
    simp [T, hm, hd]

/-! ### Lemma 2.7 (`TR26-352`): Tally `NP` Closure Under `NP` Reductions (`TALLY ∩ NP^{T₁} ⊆ P^{T₀}`) -/

/-- Exact `Nat.sqrt` inversion for `pack2 m c = (m + c)^2 + c`. -/
theorem natSqrt_pack2 (m c : Nat) :
    Nat.sqrt (pack2 m c) = m + c ∧
      pack2 m c - Nat.sqrt (pack2 m c) * Nat.sqrt (pack2 m c) = c := by
  have hle : m + c ≤ Nat.sqrt (pack2 m c) := by
    rw [Nat.le_sqrt]
    dsimp [pack2]
    omega
  have hlt : Nat.sqrt (pack2 m c) < m + c + 1 := by
    rw [Nat.sqrt_lt']
    dsimp [pack2]
    nlinarith
  have hsq : Nat.sqrt (pack2 m c) = m + c := by omega
  refine ⟨hsq, ?_⟩
  rw [hsq]
  dsimp [pack2]
  omega

/-- Monotonicity of `List.countP` over `List.range B` under pointwise Boolean implication. -/
theorem countP_range_le {f g : Nat → Bool} :
    ∀ B : Nat, (∀ i : Nat, i < B → f i = true → g i = true) →
      (List.range B).countP f ≤ (List.range B).countP g
  | 0, _ => by simp
  | B + 1, hfg => by
      have ih := countP_range_le B (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
      simp only [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
      cases hfB : f B with
      | false => cases hgB : g B <;> simp <;> omega
      | true =>
          have hgB : g B = true := hfg B (Nat.lt_succ_self B) hfB
          simp [hgB]
          omega

/-- Pointwise agreement on `< B` from one-sided implication and reverse `countP` inequality. -/
theorem bool_agree_of_le_countP {f g : Nat → Bool} :
    ∀ B : Nat, (∀ i : Nat, i < B → f i = true → g i = true) →
      (List.range B).countP g ≤ (List.range B).countP f →
      ∀ i : Nat, i < B → f i = g i
  | 0, _, _, i, hi => by omega
  | B + 1, hfg, hcnt, i, hi => by
      have hfg_pre : ∀ j : Nat, j < B → f j = true → g j = true :=
        fun j hj => hfg j (Nat.lt_succ_of_lt hj)
      have hle_pre := countP_range_le B hfg_pre
      simp only [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil] at hcnt
      have hB : f B = g B ∧ (List.range B).countP g ≤ (List.range B).countP f := by
        cases hfB : f B <;> cases hgB : g B <;> simp [hfB, hgB] at hcnt ⊢
        · exact hcnt
        · omega
        · have : g B = true := hfg B (Nat.lt_succ_self B) hfB
          rw [this] at hgB; cases hgB
        · exact hcnt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hiB | rfl
      · exact bool_agree_of_le_countP B hfg_pre hB.2 i hiB
      · exact hB.1

/-- Checks a `pairProof`-encoded sequence of witnesses `remWs` against bits of `tbl` starting
at index `i` for NP verifier `(p₁, cw₁, kw₁, ct₁, kt₁)`. -/
def checkTallyCert (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat) :
    Nat → Word → Word → Bool
  | _, [], _ => true
  | i, false :: rest, remWs => checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ (i + 1) rest remWs
  | i, true :: rest, remWs =>
      match unpackPairProof remWs with
      | none => false
      | some (w, remWs') =>
          decide (w.length = cw₁ * (i + 1) ^ kw₁) &&
          decide (BinaryMachine.evaluate p₁ (List.replicate i true ++ w)
            (ct₁ * (i + 1) ^ kt₁) = some true) &&
          checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ (i + 1) rest remWs'

/-- Soundness of `checkTallyCert`: every `true` entry in `tbl` has a valid `p₁`-witness. -/
theorem checkTallyCert_sound (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat) :
    ∀ (i : Nat) (tbl remWs : Word),
      checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ i tbl remWs = true →
      ∀ j : Nat, j < tbl.length → tbl[j]? = some true →
        ∃ w : Word, w.length = cw₁ * (i + j + 1) ^ kw₁ ∧
          BinaryMachine.evaluate p₁ (List.replicate (i + j) true ++ w)
            (ct₁ * (i + j + 1) ^ kt₁) = some true
  | _, [], _, _, _, hj, _ => by simp at hj
  | i, b :: rest, remWs, hck, j, hj, hbit => by
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hbit
          subst hbit
          simp only [checkTallyCert] at hck
          cases hup : unpackPairProof remWs with
          | none => simp [hup] at hck
          | some pr =>
              simp only [hup, Bool.and_eq_true, decide_eq_true_eq] at hck
              exact ⟨pr.1, hck.1.1, hck.1.2⟩
      | succ j' =>
          have hj' : j' < rest.length := by simpa using hj
          have hbit' : rest[j']? = some true := by simpa using hbit
          cases b with
          | false =>
              simp only [checkTallyCert] at hck
              have ih := checkTallyCert_sound p₁ cw₁ kw₁ ct₁ kt₁ (i + 1) rest remWs hck j' hj' hbit'
              simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih
          | true =>
              simp only [checkTallyCert] at hck
              cases hup : unpackPairProof remWs with
              | none => simp [hup] at hck
              | some pr =>
                  simp only [hup, Bool.and_eq_true, decide_eq_true_eq] at hck
                  have ih :=
                    checkTallyCert_sound p₁ cw₁ kw₁ ct₁ kt₁ (i + 1) rest pr.2 hck.2 j' hj' hbit'
                  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih

/-- Completeness of `checkTallyCert` with linear witness-list size bound. -/
theorem checkTallyCert_complete (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat) :
    ∀ (i W : Nat) (tbl : Word),
      (∀ j : Nat, j < tbl.length → tbl[j]? = some true →
        ∃ w : Word, w.length = cw₁ * (i + j + 1) ^ kw₁ ∧ w.length ≤ W ∧
          BinaryMachine.evaluate p₁ (List.replicate (i + j) true ++ w)
            (ct₁ * (i + j + 1) ^ kt₁) = some true) →
      ∃ remWs : Word, remWs.length ≤ tbl.count true * (2 * W + 1) ∧
        checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ i tbl remWs = true
  | _, _, [], _ => ⟨[], by simp [checkTallyCert]⟩
  | i, W, false :: rest, hw => by
      have hw' : ∀ j : Nat, j < rest.length → rest[j]? = some true →
          ∃ w : Word, w.length = cw₁ * ((i + 1) + j + 1) ^ kw₁ ∧ w.length ≤ W ∧
            BinaryMachine.evaluate p₁ (List.replicate ((i + 1) + j) true ++ w)
              (ct₁ * ((i + 1) + j + 1) ^ kt₁) = some true := by
        intro j hj hbit
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hw (j + 1) (by simpa using hj) (by simpa using hbit)
      obtain ⟨remWs, hlen, hck⟩ := checkTallyCert_complete p₁ cw₁ kw₁ ct₁ kt₁ (i + 1) W rest hw'
      exact ⟨remWs, by simpa using hlen, by simpa [checkTallyCert] using hck⟩
  | i, W, true :: rest, hw => by
      obtain ⟨w0, hw0_eq, hw0_le, hw0_ev⟩ := hw 0 (by simp) (by simp)
      have hw' : ∀ j : Nat, j < rest.length → rest[j]? = some true →
          ∃ w : Word, w.length = cw₁ * ((i + 1) + j + 1) ^ kw₁ ∧ w.length ≤ W ∧
            BinaryMachine.evaluate p₁ (List.replicate ((i + 1) + j) true ++ w)
              (ct₁ * ((i + 1) + j + 1) ^ kt₁) = some true := by
        intro j hj hbit
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hw (j + 1) (by simpa using hj) (by simpa using hbit)
      obtain ⟨remWs, hlen, hck⟩ := checkTallyCert_complete p₁ cw₁ kw₁ ct₁ kt₁ (i + 1) W rest hw'
      refine ⟨pairProof w0 remWs, ?_, ?_⟩
      · have hpp : (pairProof w0 remWs).length = 2 * w0.length + remWs.length + 1 := by
          change (pairPacket w0 remWs).length = 2 * w0.length + remWs.length + 1
          exact pairPacket_length w0 remWs
        have hc : (true :: rest).count true = rest.count true + 1 := by simp
        rw [hpp, hc, Nat.add_mul, Nat.one_mul]
        omega
      · simp only [checkTallyCert, unpackPairProof_pairProof]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hw0_eq, hw0_ev⟩, hck⟩

/-- Decidable pair predicate checked by `sbVerifyTallyTable`. -/
def tallyCertPred (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat)
    (mc tw : Word) : Bool :=
  match unpackPairProof mc, unpackPairProof tw with
  | some (mW, cW), some (tbl, ws) =>
      decide (tbl.length = mW.length) &&
      decide (cW.length ≤ tbl.count true) &&
      checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ 0 tbl ws
  | _, _ => false

/-- Lookup update equivalence for `sbUpd` keyed by `Fin.val`. -/
theorem sbUpd_val {k : Nat} (st : SBState k) (a b : Fin k) (w : Word) :
    sbUpd st a w b = if b.val = a.val then w else st b := by
  rw [sbUpd_eq_ite]

/-- Non-matching index simplification for `sbUpd` using `Fin.val` inequality. -/
theorem sbUpd_val_ne {k : Nat} (st : SBState k) {a b : Fin k} (w : Word)
    (h : b.val ≠ a.val) : sbUpd st a w b = st b := by
  rw [sbUpd_val]; split_ifs with heq
  · exact False.elim (h heq)
  · rfl

private abbrev vtMC : Fin 37 := ⟨12, by omega⟩
private abbrev vtTW : Fin 37 := ⟨13, by omega⟩
private abbrev vtM : Fin 37 := ⟨14, by omega⟩
private abbrev vtC : Fin 37 := ⟨15, by omega⟩
private abbrev vtTbl : Fin 37 := ⟨16, by omega⟩
private abbrev vtWs : Fin 37 := ⟨17, by omega⟩
private abbrev vtI : Fin 37 := ⟨18, by omega⟩
private abbrev vtCnt : Fin 37 := ⟨19, by omega⟩
private abbrev vtWi : Fin 37 := ⟨20, by omega⟩
private abbrev vtWsNext : Fin 37 := ⟨21, by omega⟩
private abbrev vtConcat : Fin 37 := ⟨22, by omega⟩
private abbrev vtFail : Fin 37 := ⟨23, by omega⟩
private abbrev vtOut1 : Fin 37 := ⟨24, by omega⟩
private abbrev vtOut2 : Fin 37 := ⟨25, by omega⟩
private abbrev vtBase : Fin 37 := ⟨26, by omega⟩
private abbrev vtPow : Fin 37 := ⟨27, by omega⟩
private abbrev vtScr1 : Fin 37 := ⟨28, by omega⟩
private abbrev vtScr2 : Fin 37 := ⟨29, by omega⟩
private abbrev vtScr : Fin 37 := ⟨30, by omega⟩

private def sbVerifyTallyStep (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat) : StackBlock 37 2 :=
  let failAbort : StackBlock 37 2 := sbSeq1 (.push vtFail true) (sbRet 0)
  sbIfPop vtTbl (sbRet 0)
    (sbSeq1 (.push vtI true) (sbRet 1))
    (sbSeq2 (sbUnpackPairTotal 37 vtWs vtWi vtWsNext vtScr)
      (sbSeq1 (sbMoveWord 37 vtWsNext vtWs vtScr)
        (sbSeq2 (sbCheckPolyLen false 37 cw₁ kw₁ vtI vtWi vtOut1 vtOut2 vtBase vtPow vtScr1 vtScr2)
          (sbSeq1 (sbCopyWord 37 vtWi vtConcat vtScr)
            (sbSeq1 (sbCopyWord 37 vtI vtConcat vtScr)
              (sbSeq3 (sbRunFuelBM p₁ ct₁ kt₁ 25 vtConcat vtI)
                (sbSeq1 (sbClear 37 vtConcat)
                  (sbSeq1 (sbClear 37 vtWi)
                    (sbSeq1 (.push vtCnt true)
                      (sbSeq1 (.push vtI true) (sbRet 1)))))
                failAbort failAbort)))
          failAbort))
      failAbort)

private def sbVerifyTallyTable (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat) : StackBlock 37 2 :=
  sbSeq2 (sbUnpackPairTotal 37 vtMC vtM vtC vtScr)
    (sbSeq2 (sbUnpackPairTotal 37 vtTW vtTbl vtWs vtScr)
      (sbSeq1 (sbPushLenOnes 37 vtTbl vtOut1 vtScr)
        (sbSeq1 (sbPushLenOnes 37 vtM vtOut2 vtScr)
          (sbSeq1 (sbClear 37 vtM)
            (sbSeq2 (sbUnaryEqClean 37 vtOut1 vtOut2 vtScr)
              (sbSeq1 (.loop (sbVerifyTallyStep p₁ cw₁ kw₁ ct₁ kt₁))
                (sbIfPop vtFail
                  (sbSeq2 (sbUnaryLeClean 37 vtC vtCnt vtScr) (sbRet 1) (sbRet 0))
                  (sbRet 0) (sbRet 0)))
              (sbRet 0)))))
      (sbRet 0))
    (sbRet 0)

/-- Inductive `StackBlock` specification for the witness-verification loop in `sbVerifyTallyTable`. -/
private theorem verifyTallyLoop_spec (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat) :
    ∃ C_step D_step : Nat, 1 ≤ D_step ∧
      ∀ (P : Nat), 4 ≤ P → ∀ (tbl_rem ws_rem cW : Word) (i cnt : Nat) (st : SBState 37),
        st vtTbl = tbl_rem → st vtWs = ws_rem →
        st vtI = List.replicate i true → st vtCnt = List.replicate cnt true → st vtC = cW →
        (∀ r : Fin 37, r.val ≠ 16 → r.val ≠ 17 → r.val ≠ 18 → r.val ≠ 19 → r.val ≠ 15 → st r = []) →
        i + tbl_rem.length ≤ P → ws_rem.length ≤ P →
        ∃ st', SB (.loop (sbVerifyTallyStep p₁ cw₁ kw₁ ct₁ kt₁)) st 0 st'
            ((tbl_rem.length + 1) * (C_step * P ^ D_step + 4)) ∧
          st' vtFail = (if checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ i tbl_rem ws_rem then [] else [true]) ∧
          st' vtC = cW ∧
          (checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ i tbl_rem ws_rem = true →
            st' vtCnt = List.replicate (cnt + tbl_rem.count true) true ∧ st' vtScr = []) := by
  obtain ⟨Cchk, Dchk, hChk⟩ := sb_checkPolyLen false 37 cw₁ kw₁
    (rX := vtI) (rW := vtWi) (rOut1 := vtOut1) (rOut2 := vtOut2)
    (rBase := vtBase) (rPow := vtPow) (rScr1 := vtScr1) (rScr2 := vtScr2) (by decide)
  obtain ⟨Cbm, Dbm, hBM⟩ := sb_runFuelBM_poly p₁ ct₁ kt₁ 25 vtConcat vtI (by decide) (by decide)
  let D_step := 2 * max Dchk Dbm + 2
  let C_step := Cchk + Cbm + 200
  refine ⟨C_step, D_step, by dsimp [D_step]; omega, ?_⟩
  have hloop : ∀ (P : Nat), 4 ≤ P → ∀ (tbl_rem ws_rem cW : Word) (i cnt : Nat) (st : SBState 37),
      st vtTbl = tbl_rem → st vtWs = ws_rem →
      st vtI = List.replicate i true → st vtCnt = List.replicate cnt true → st vtC = cW →
      (∀ r : Fin 37, r.val ≠ 16 → r.val ≠ 17 → r.val ≠ 18 → r.val ≠ 19 → r.val ≠ 15 → st r = []) →
      i + tbl_rem.length ≤ P → ws_rem.length ≤ P →
      ∃ st', SB (.loop (sbVerifyTallyStep p₁ cw₁ kw₁ ct₁ kt₁)) st 0 st'
          ((tbl_rem.length + 1) * (C_step * P ^ D_step + 4)) ∧
        st' vtFail = (if checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ i tbl_rem ws_rem then [] else [true]) ∧
        st' vtC = cW ∧
        (checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ i tbl_rem ws_rem = true →
          st' vtCnt = List.replicate (cnt + tbl_rem.count true) true ∧ st' vtScr = []) := by
    intro P hP tbl_rem
    induction tbl_rem with
    | nil =>
        intro ws_rem cW i cnt st hTbl hWs hI hCnt hC hclean _ _
        have hFail0 : st vtFail = [] := hclean vtFail (by decide) (by decide) (by decide) (by decide) (by decide)
        have hScr0 : st vtScr = [] := hclean vtScr (by decide) (by decide) (by decide) (by decide) (by decide)
        refine ⟨st, sb_weaken (sb_loop_exit (sb_ifPop_empty hTbl (sb_ret 0 st))) ?_, ?_, hC, ?_⟩
        · simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega
        · simp [checkTallyCert, hFail0]
        · intro _; exact ⟨hCnt, hScr0⟩
    | cons b rest ih =>
        intro ws_rem cW i cnt st hTbl hWs hI hCnt hC hclean hiLen hwsLen
        have hPpos : 1 ≤ P := by omega
        have hP1 : 1 ≤ P ^ D_step := Nat.one_le_pow _ _ hPpos
        cases b with
        | false =>
            let s1 := sbUpd st vtTbl rest
            let s2 := sbUpd s1 vtI (true :: s1 vtI)
            have e_push := sb_push vtI true s1
            have e_body : SB (sbVerifyTallyStep p₁ cw₁ kw₁ ct₁ kt₁) st 1 s2 3 :=
              sb_ifPop_false hTbl (sb_seq1 e_push (sb_ret 1 s2))
            have hs2_Tbl : s2 vtTbl = rest := by simp [s2, s1]
            have hs2_Ws : s2 vtWs = ws_rem := by simp [s2, s1, hWs]
            have hs2_I : s2 vtI = List.replicate (i + 1) true := by
              simp [s2, s1, hI, List.replicate_succ]
            have hs2_Cnt : s2 vtCnt = List.replicate cnt true := by simp [s2, s1, hCnt]
            have hs2_C : s2 vtC = cW := by simp [s2, s1, hC]
            have hs2_clean : ∀ r : Fin 37,
                r.val ≠ 16 → r.val ≠ 17 → r.val ≠ 18 → r.val ≠ 19 → r.val ≠ 15 → s2 r = [] := by
              intro r h1 h2 h3 h4 h5
              simp only [s2, s1, sbUpd_val]
              split_ifs <;> first | exact False.elim (by omega) | exact hclean r h1 h2 h3 h4 h5
            obtain ⟨st', e_rest, hF', hC', hCnt'⟩ := ih ws_rem cW (i + 1) cnt s2
              hs2_Tbl hs2_Ws hs2_I hs2_Cnt hs2_C hs2_clean
              (by simp only [List.length_cons] at hiLen; omega) hwsLen
            have e_all := sb_loop_step e_body e_rest
            have hbd : 3 + (rest.length + 1) * (C_step * P ^ D_step + 4) ≤
                ((false :: rest).length + 1) * (C_step * P ^ D_step + 4) := by
              simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
            refine ⟨st', sb_weaken e_all hbd, hF', hC', ?_⟩
            · intro hck
              have hck' : checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ (i + 1) rest ws_rem = true := hck
              exact ⟨by simpa using (hCnt' hck').1, (hCnt' hck').2⟩
        | true =>
            let s1 := sbUpd st vtTbl rest
            have hs1_Ws : s1 vtWs = ws_rem := by simp [s1, hWs]
            have hs1_Wi : s1 vtWi = [] := by
              simp [s1, hclean vtWi (by decide) (by decide) (by decide) (by decide) (by decide)]
            have hs1_WN : s1 vtWsNext = [] := by
              simp [s1, hclean vtWsNext (by decide) (by decide) (by decide) (by decide) (by decide)]
            have hs1_Scr : s1 vtScr = [] := by
              simp [s1, hclean vtScr (by decide) (by decide) (by decide) (by decide) (by decide)]
            have hs1_Fail : s1 vtFail = [] := by
              simp [s1, hclean vtFail (by decide) (by decide) (by decide) (by decide) (by decide)]
            have hs1_C : s1 vtC = cW := by simp [s1, hC]
            obtain ⟨s2, eu, hu_some, hu_none⟩ := sb_unpackPairTotal (k := 37)
              (pkt := vtWs) (rU := vtWi) (rV := vtWsNext) (rScr := vtScr)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              s1 hs1_Wi hs1_WN hs1_Scr
            cases hup : unpackPairProof ws_rem with
            | none =>
                rw [hs1_Ws, hup] at eu hu_none
                have hs2_eq := hu_none rfl
                let s3 := sbUpd s2 vtFail (true :: s2 vtFail)
                have hs3_Fail : s3 vtFail = [true] := by simp [s3, hs2_eq, hs1_Fail]
                have hs3_C : s3 vtC = cW := by simp [s3, hs2_eq, hs1_C]
                have e_body : SB (sbVerifyTallyStep p₁ cw₁ kw₁ ct₁ kt₁) st 0 s3
                    (1 + ((20 * ws_rem.length + 30) + (1 + 1))) :=
                  sb_ifPop_true hTbl (sb_seq2_1 eu (sb_seq1 (sb_push vtFail true s2) (sb_ret 0 s3)))
                have hbd : 1 + ((20 * ws_rem.length + 30) + (1 + 1)) ≤
                    ((true :: rest).length + 1) * (C_step * P ^ D_step + 4) := by
                  have hpow1 : P ≤ P ^ D_step := Nat.le_self_pow (by dsimp [D_step]; omega) P
                  have hlin : 20 * ws_rem.length + 33 ≤ C_step * P ^ D_step := by
                    have : 20 * ws_rem.length + 33 ≤ 20 * P + 33 := by omega
                    dsimp [C_step]; nlinarith
                  have hmul : C_step * P ^ D_step + 4 ≤
                      ((true :: rest).length + 1) * (C_step * P ^ D_step + 4) :=
                    Nat.le_mul_of_pos_left _ (by simp)
                  omega
                refine ⟨s3, sb_weaken (sb_loop_exit e_body) hbd, ?_, hs3_C, ?_⟩
                · simp [checkTallyCert, hup, hs3_Fail]
                · simp [checkTallyCert, hup]
            | some pr =>
                rcases pr with ⟨w0, ws1⟩
                rw [hs1_Ws, hup] at eu hu_some
                have hs2_eq := hu_some w0 ws1 rfl
                have hlen_pr := unpackPairProof_len_le' hup
                have hw0_P : w0.length ≤ P := by omega
                have hws1_P : ws1.length ≤ P := by omega
                have hs2_Ws : s2 vtWs = [] := by simp [hs2_eq]
                have hs2_WN : s2 vtWsNext = ws1 := by simp [hs2_eq]
                have hs2_Scr : s2 vtScr = [] := by simp [hs2_eq, hs1_Scr]
                have emv := sb_moveWord (k := 37) (src := vtWsNext) (dst := vtWs) (scr := vtScr)
                  (by decide) (by decide) (by decide) s2 hs2_Ws hs2_Scr
                let s3 := sbUpd (sbUpd s2 vtWsNext []) vtWs (s2 vtWsNext)
                have hs3_I : s3 vtI = List.replicate i true := by
                  simp [s3, hs2_eq, s1, hI]
                have hs3_Wi : s3 vtWi = w0 := by simp [s3, hs2_eq]
                have hs3_C : s3 vtC = cW := by simp [s3, hs2_eq, hs1_C]
                have hs3_Fail : s3 vtFail = [] := by simp [s3, hs2_eq, hs1_Fail]
                have hs3_other : ∀ r : Fin 37, r.val ≠ 16 → r.val ≠ 17 → r.val ≠ 18 →
                    r.val ≠ 19 → r.val ≠ 15 → r.val ≠ 20 → s3 r = [] := by
                  intro r h1 h2 h3 h4 h5 h6
                  simp only [s3, hs2_eq, s1, sbUpd_val]
                  split_ifs <;> first | rfl | exact False.elim (by omega) | exact hclean r h1 h2 h3 h4 h5
                have ech := hChk s3
                  (hs3_other vtOut1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (hs3_other vtOut2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (hs3_other vtBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (hs3_other vtPow (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (hs3_other vtScr1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (hs3_other vtScr2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                simp only [Bool.false_eq_true, ↓reduceIte, hs3_I, hs3_Wi, List.length_replicate] at ech
                have hiP : i ≤ P := by simp only [List.length_cons] at hiLen; omega
                have hpow4 : (4 * P) ^ Dchk ≤ P ^ D_step ∧ (4 * P) ^ Dbm ≤ P ^ D_step := by
                  have h4P : 4 * P ≤ P * P := by nlinarith
                  have hP_le : ∀ d, d ≤ max Dchk Dbm → (4 * P) ^ d ≤ P ^ D_step := by
                    intro d hd
                    have h1 : (4 * P) ^ d ≤ (P * P) ^ d := Nat.pow_le_pow_left h4P _
                    have h2 : (P * P) ^ d = P ^ (2 * d) := by rw [← Nat.pow_two, ← Nat.pow_mul]
                    have h3 : P ^ (2 * d) ≤ P ^ D_step :=
                      Nat.pow_le_pow_right hPpos (by dsimp [D_step]; omega)
                    omega
                  exact ⟨hP_le Dchk (le_max_left _ _), hP_le Dbm (le_max_right _ _)⟩
                have hchk_step : Cchk * (i + w0.length + 2) ^ Dchk ≤ Cchk * P ^ D_step :=
                  le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
                    (Nat.mul_le_mul_left _ hpow4.1)
                have hP_pow : P ≤ P ^ D_step := Nat.le_self_pow (by omega) P
                by_cases hwl : w0.length = cw₁ * (i + 1) ^ kw₁
                · simp only [hwl, decide_true, ↓reduceIte] at ech
                  have hs3_Scr : s3 vtScr = [] :=
                    hs3_other vtScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  have ecp1 := sb_copyWord (k := 37) (src := vtWi) (dst := vtConcat) (scr := vtScr)
                    (by decide) (by decide) (by decide) s3 hs3_Scr
                  let s4 := sbUpd s3 vtConcat (s3 vtWi ++ s3 vtConcat)
                  have hs4_Scr : s4 vtScr = [] := by simp [s4, hs3_Scr]
                  have ecp2 := sb_copyWord (k := 37) (src := vtI) (dst := vtConcat) (scr := vtScr)
                    (by decide) (by decide) (by decide) s4 hs4_Scr
                  let s5 := sbUpd s4 vtConcat (s4 vtI ++ s4 vtConcat)
                  have hs5_I : s5 vtI = List.replicate i true := by simp [s5, s4, hs3_I]
                  have hs5_Concat : s5 vtConcat = List.replicate i true ++ w0 := by
                    have h3c : s3 vtConcat = [] :=
                      hs3_other vtConcat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    simp [s5, s4, hs3_I, hs3_Wi, h3c]
                  have ebm := hBM s5 (fun r hr => by
                    simp only [s5, s4, sbUpd_val]
                    split_ifs <;> first | exact False.elim (by omega) |
                      exact hs3_other r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  rw [hs5_Concat, hs5_I, List.length_replicate] at ebm
                  have hbm_step : Cbm * ((List.replicate i true ++ w0).length + i + 2) ^ Dbm ≤
                      Cbm * P ^ D_step := by
                    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
                      (Nat.mul_le_mul_left _ hpow4.2)
                    simp only [List.length_append, List.length_replicate]; omega
                  have hstep_le :
                      1 + ((20 * ws_rem.length + 30) + ((6 * ws1.length + 4) +
                        (Cchk * (i + w0.length + 2) ^ Dchk + ((7 * w0.length + 5) +
                          ((7 * i + 5) + (Cbm * ((List.replicate i true ++ w0).length + i + 2) ^ Dbm +
                            ((2 * (i + w0.length) + 2) + ((2 * w0.length + 2) + 4)))))))) ≤
                        C_step * P ^ D_step := by
                    have hlin : 20 * ws_rem.length + 6 * ws1.length + 11 * w0.length + 9 * i + 53 ≤
                        200 * P ^ D_step := by
                      have : 20 * ws_rem.length + 6 * ws1.length + 11 * w0.length + 9 * i + 53 ≤
                          200 * P := by omega
                      nlinarith
                    dsimp [C_step]
                    simp only [List.length_append, List.length_replicate] at hbm_step ⊢
                    nlinarith
                  by_cases hev : BinaryMachine.evaluate p₁ (List.replicate i true ++ w0)
                      (ct₁ * (i + 1) ^ kt₁) = some true
                  · have hev_m : (match BinaryMachine.evaluate p₁ (List.replicate i true ++ w0)
                        (ct₁ * (i + 1) ^ kt₁) with
                        | some true => 0 | some false => 1 | none => 2) = (0 : Fin 3) := by
                      simp [hev]
                    rw [hev_m] at ebm
                    have ecl1 := sb_clear vtConcat s5
                    let s6 := sbUpd s5 vtConcat []
                    have ecl2 := sb_clear vtWi s6
                    let s7 := sbUpd s6 vtWi []
                    have ep1 := sb_push vtCnt true s7
                    let s8 := sbUpd s7 vtCnt (true :: s7 vtCnt)
                    have ep2 := sb_push vtI true s8
                    let s9 := sbUpd s8 vtI (true :: s8 vtI)
                    have e_body : SB (sbVerifyTallyStep p₁ cw₁ kw₁ ct₁ kt₁) st 1 s9
                        (1 + ((20 * ws_rem.length + 30) + ((6 * (s2 vtWsNext).length + 4) +
                          (Cchk * (i + cw₁ * (i + 1) ^ kw₁ + 2) ^ Dchk + ((7 * (s3 vtWi).length + 5) +
                            ((7 * (s4 vtI).length + 5) +
                              (Cbm * ((List.replicate i true ++ w0).length + i + 2) ^ Dbm +
                                ((2 * (s5 vtConcat).length + 2) + ((2 * (s6 vtWi).length + 2) +
                                  (1 + (1 + 1))))))))))) :=
                      sb_ifPop_true hTbl (sb_seq2_0 eu
                        (sb_seq1 emv (sb_seq2_0 ech (sb_seq1 ecp1 (sb_seq1 ecp2 (sb_seq3_0 ebm
                          (sb_seq1 ecl1 (sb_seq1 ecl2 (sb_seq1 ep1 (sb_seq1 ep2 (sb_ret 1 s9)))))))))))
                    have hs9_Tbl : s9 vtTbl = rest := by
                      simp [s9, s8, s7, s6, s5, s4, s3, hs2_eq, s1]
                    have hs9_Ws : s9 vtWs = ws1 := by
                      simp [s9, s8, s7, s6, s5, s4, s3, hs2_eq]
                    have hs9_I : s9 vtI = List.replicate (i + 1) true := by
                      simp [s9, s8, s7, s6, s5, s4, hs3_I, List.replicate_succ]
                    have hs9_Cnt : s9 vtCnt = List.replicate (cnt + 1) true := by
                      simp [s9, s8, s7, s6, s5, s4, s3, hs2_eq, s1, hCnt, List.replicate_succ]
                    have hs9_C : s9 vtC = cW := by
                      simp [s9, s8, s7, s6, s5, s4, hs3_C]
                    have hs9_clean : ∀ r : Fin 37,
                        r.val ≠ 16 → r.val ≠ 17 → r.val ≠ 18 → r.val ≠ 19 → r.val ≠ 15 → s9 r = [] := by
                      intro r h1 h2 h3 h4 h5
                      simp only [s9, s8, s7, s6, s5, s4, sbUpd_val]
                      split_ifs <;> first | rfl | exact False.elim (by omega) |
                        exact hs3_other r h1 h2 h3 h4 h5 (by omega)
                    obtain ⟨st', e_rest, hF', hC', hCnt'⟩ := ih ws1 cW (i + 1) (cnt + 1) s9
                      hs9_Tbl hs9_Ws hs9_I hs9_Cnt hs9_C hs9_clean
                      (by simp only [List.length_cons] at hiLen; omega) hws1_P
                    have e_body' : SB (sbVerifyTallyStep p₁ cw₁ kw₁ ct₁ kt₁) st 1 s9
                        (C_step * P ^ D_step) :=
                      sb_weaken e_body (by
                        have hcl1 : s5 vtConcat = List.replicate i true ++ w0 := hs5_Concat
                        have hcl2 : s6 vtWi = w0 := by simp [s6, s5, s4, hs3_Wi]
                        have hwn_len : s2 vtWsNext = ws1 := hs2_WN
                        have h4I : s4 vtI = List.replicate i true := by simp [s4, hs3_I]
                        rw [hcl1, hcl2, hwn_len, hs3_Wi, h4I, List.length_replicate, ← hwl]
                        simp only [List.length_append, List.length_replicate] at hstep_le ⊢
                        exact le_trans (by omega) hstep_le)
                    have e_all := sb_loop_step e_body' e_rest
                    have hbd : C_step * P ^ D_step + (rest.length + 1) * (C_step * P ^ D_step + 4) ≤
                        ((true :: rest).length + 1) * (C_step * P ^ D_step + 4) := by
                      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
                    refine ⟨st', sb_weaken e_all hbd, ?_, hC', ?_⟩
                    · simpa [checkTallyCert, hup, hwl, hev] using hF'
                    · intro hck
                      have hck' : checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ (i + 1) rest ws1 = true := by
                        simpa [checkTallyCert, hup, hwl, hev] using hck
                      have hrec := hCnt' hck'
                      exact ⟨by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec.1, hrec.2⟩
                  · have hfail_branch : ∃ q : SBState 37,
                        SB (sbSeq3 (sbRunFuelBM p₁ ct₁ kt₁ 25 vtConcat vtI)
                          (sbSeq1 (sbClear 37 vtConcat) (sbSeq1 (sbClear 37 vtWi)
                            (sbSeq1 (.push vtCnt true) (sbSeq1 (.push vtI true) (sbRet (1 : Fin 2))))))
                          (sbSeq1 (.push vtFail true) (sbRet (0 : Fin 2)))
                          (sbSeq1 (.push vtFail true) (sbRet (0 : Fin 2)))) s5 0 q
                          (Cbm * ((List.replicate i true ++ w0).length + i + 2) ^ Dbm + 2) ∧
                        q vtFail = [true] ∧ q vtC = cW := by
                      let q := sbUpd s5 vtFail (true :: s5 vtFail)
                      have hqF : q vtFail = [true] := by simp [q, s5, s4, hs3_Fail]
                      have hqC : q vtC = cW := by simp [q, s5, s4, hs3_C]
                      cases hbm_val : BinaryMachine.evaluate p₁ (List.replicate i true ++ w0)
                          (ct₁ * (i + 1) ^ kt₁) with
                      | none =>
                          rw [hbm_val] at ebm
                          exact ⟨q, sb_seq3_2 ebm (sb_seq1 (sb_push vtFail true s5) (sb_ret 0 q)), hqF, hqC⟩
                      | some bv =>
                          cases bv with
                          | false =>
                              rw [hbm_val] at ebm
                              exact ⟨q, sb_seq3_1 ebm (sb_seq1 (sb_push vtFail true s5) (sb_ret 0 q)), hqF, hqC⟩
                          | true => exact False.elim (hev hbm_val)
                    obtain ⟨q, e_fail3, hqF, hqC⟩ := hfail_branch
                    have e_body : SB (sbVerifyTallyStep p₁ cw₁ kw₁ ct₁ kt₁) st 0 q
                        (1 + ((20 * ws_rem.length + 30) + ((6 * (s2 vtWsNext).length + 4) +
                          (Cchk * (i + cw₁ * (i + 1) ^ kw₁ + 2) ^ Dchk + ((7 * (s3 vtWi).length + 5) +
                            ((7 * (s4 vtI).length + 5) +
                              (Cbm * ((List.replicate i true ++ w0).length + i + 2) ^ Dbm + 2))))))) :=
                      sb_ifPop_true hTbl (sb_seq2_0 eu
                        (sb_seq1 emv (sb_seq2_0 ech (sb_seq1 ecp1 (sb_seq1 ecp2 e_fail3)))))
                    have hbd : 1 + ((20 * ws_rem.length + 30) + ((6 * (s2 vtWsNext).length + 4) +
                        (Cchk * (i + cw₁ * (i + 1) ^ kw₁ + 2) ^ Dchk + ((7 * (s3 vtWi).length + 5) +
                          ((7 * (s4 vtI).length + 5) +
                            (Cbm * ((List.replicate i true ++ w0).length + i + 2) ^ Dbm + 2)))))) ≤
                        ((true :: rest).length + 1) * (C_step * P ^ D_step + 4) := by
                      rw [← hwl, hs2_WN, hs3_Wi]; have h4I : s4 vtI = List.replicate i true := by simp [s4, hs3_I]
                      rw [h4I, List.length_replicate]
                      have hmul : C_step * P ^ D_step + 4 ≤
                          ((true :: rest).length + 1) * (C_step * P ^ D_step + 4) :=
                        Nat.le_mul_of_pos_left _ (by simp)
                      simp only [List.length_append, List.length_replicate] at hstep_le ⊢
                      omega
                    refine ⟨q, sb_weaken (sb_loop_exit e_body) hbd, ?_, hqC, ?_⟩
                    · simp [checkTallyCert, hup, hwl, hev, hqF]
                    · simp [checkTallyCert, hup, hwl, hev]
                · simp only [hwl, decide_false, Bool.false_eq_true, ↓reduceIte] at ech
                  let s4 := sbUpd s3 vtFail (true :: s3 vtFail)
                  have hs4_Fail : s4 vtFail = [true] := by simp [s4, hs3_Fail]
                  have hs4_C : s4 vtC = cW := by simp [s4, hs3_C]
                  have e_body : SB (sbVerifyTallyStep p₁ cw₁ kw₁ ct₁ kt₁) st 0 s4
                      (1 + ((20 * ws_rem.length + 30) + ((6 * (s2 vtWsNext).length + 4) +
                        (Cchk * (i + w0.length + 2) ^ Dchk + (1 + 1))))) :=
                    sb_ifPop_true hTbl (sb_seq2_0 eu
                      (sb_seq1 emv (sb_seq2_1 ech (sb_seq1 (sb_push vtFail true s3) (sb_ret 0 s4)))))
                  have hbd : 1 + ((20 * ws_rem.length + 30) + ((6 * (s2 vtWsNext).length + 4) +
                      (Cchk * (i + w0.length + 2) ^ Dchk + (1 + 1)))) ≤
                      ((true :: rest).length + 1) * (C_step * P ^ D_step + 4) := by
                    rw [hs2_WN]
                    have hlin : 20 * ws_rem.length + 6 * ws1.length + 37 ≤ 200 * P ^ D_step := by
                      have : 20 * ws_rem.length + 6 * ws1.length + 37 ≤ 200 * P := by omega
                      nlinarith
                    have hmul : C_step * P ^ D_step + 4 ≤
                        ((true :: rest).length + 1) * (C_step * P ^ D_step + 4) :=
                      Nat.le_mul_of_pos_left _ (by simp)
                    dsimp [C_step] at hmul ⊢; nlinarith
                  refine ⟨s4, sb_weaken (sb_loop_exit e_body) hbd, ?_, hs4_C, ?_⟩
                  · simp [checkTallyCert, hup, hwl, hs4_Fail]
                  · simp [checkTallyCert, hup, hwl]
  exact hloop

/-- Compiles `sbVerifyTallyTable` into a clocked `BinaryMachine.Program` deciding `tallyCertPred`. -/
theorem buildVerifyTallyProg (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat) :
    ∃ (p_chk : BinaryMachine.Program) (c_chk k_chk : Nat),
      ∀ mc tw : Word,
        BinaryMachine.evaluate p_chk (pairPacket mc tw) (bmClock c_chk k_chk (pairPacket mc tw)) =
          some (tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw) := by
  obtain ⟨C_step, D_step, hD_pos, hloop⟩ := verifyTallyLoop_spec p₁ cw₁ kw₁ ct₁ kt₁
  let D_top := D_step + 1
  let C_top := 2 ^ (D_step + 1) * (C_step + 100)
  refine sbCompilePairDecider 22 (sbVerifyTallyTable p₁ cw₁ kw₁ ct₁ kt₁)
    (tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁) C_top D_top (fun mc tw => ?_)
  let P := mc.length + tw.length + 4
  have hP4 : 4 ≤ P := by omega
  have hCP : (C_step + 100) * P ^ (D_step + 1) ≤ C_top * (mc.length + tw.length + 2) ^ D_top := by
    have hP_le : P ≤ 2 * (mc.length + tw.length + 2) := by dsimp [P]; omega
    have hpow := Nat.pow_le_pow_left hP_le (D_step + 1)
    rw [Nat.mul_pow] at hpow
    dsimp [C_top, D_top]
    nlinarith
  have hP_le_pow : P ≤ P ^ (D_step + 1) := Nat.le_self_pow (by omega) P
  let st0 : SBState 37 := fun i : Fin 37 => if i.val = 12 then mc else if i.val = 13 then tw else []
  have hst0_Scr : st0 vtScr = [] := by simp [st0]
  have hst0_M : st0 vtM = [] := by simp [st0]
  have hst0_C : st0 vtC = [] := by simp [st0]
  have hst0_MC : st0 vtMC = mc := by simp [st0]
  have hst0_TW : st0 vtTW = tw := by simp [st0]
  obtain ⟨s1, eu1, hu1_some, hu1_none⟩ := sb_unpackPairTotal (k := 37)
    (pkt := vtMC) (rU := vtM) (rV := vtC) (rScr := vtScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    st0 hst0_M hst0_C hst0_Scr
  cases hup1 : unpackPairProof mc with
  | none =>
      rw [hst0_MC, hup1] at eu1 hu1_none
      have hpred : tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw = false := by simp [tallyCertPred, hup1]
      rw [hpred]
      refine ⟨s1, sb_weaken (sb_seq2_1 eu1 (sb_ret 0 s1)) ?_⟩
      have h1 : 100 * P ≤ (C_step + 100) * P ^ (D_step + 1) := by nlinarith
      have h2 : 20 * mc.length + 30 + 1 ≤ 100 * P := by dsimp [P]; omega
      exact le_trans (le_trans h2 h1) hCP
  | some mc_pr =>
      rcases mc_pr with ⟨mW, cW⟩
      rw [hst0_MC, hup1] at eu1 hu1_some
      have hs1_eq := hu1_some mW cW rfl
      have hmc_len := unpackPairProof_len_le' hup1
      have hs1_TW : s1 vtTW = tw := by simp [hs1_eq, hst0_TW]
      have hs1_Tbl : s1 vtTbl = [] := by simp [hs1_eq, st0]
      have hs1_Ws : s1 vtWs = [] := by simp [hs1_eq, st0]
      have hs1_Scr : s1 vtScr = [] := by simp [hs1_eq, hst0_Scr]
      obtain ⟨s2, eu2, hu2_some, hu2_none⟩ := sb_unpackPairTotal (k := 37)
        (pkt := vtTW) (rU := vtTbl) (rV := vtWs) (rScr := vtScr)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        s1 hs1_Tbl hs1_Ws hs1_Scr
      cases hup2 : unpackPairProof tw with
      | none =>
          rw [hs1_TW, hup2] at eu2 hu2_none
          have hpred : tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw = false := by simp [tallyCertPred, hup1, hup2]
          rw [hpred]
          refine ⟨s2, sb_weaken (sb_seq2_0 eu1 (sb_seq2_1 eu2 (sb_ret 0 s2))) ?_⟩
          have h1 : 100 * P ≤ (C_step + 100) * P ^ (D_step + 1) := by nlinarith
          have h2 : 20 * mc.length + 30 + (20 * tw.length + 30 + 1) ≤ 100 * P := by dsimp [P]; omega
          exact le_trans (le_trans h2 h1) hCP
      | some tw_pr =>
          rcases tw_pr with ⟨tbl, ws⟩
          rw [hs1_TW, hup2] at eu2 hu2_some
          have hs2_eq := hu2_some tbl ws rfl
          have htw_len := unpackPairProof_len_le' hup2
          have hs2_Tbl : s2 vtTbl = tbl := by simp [hs2_eq]
          have hs2_M : s2 vtM = mW := by simp [hs2_eq, hs1_eq]
          have hs2_C : s2 vtC = cW := by simp [hs2_eq, hs1_eq]
          have hs2_Ws : s2 vtWs = ws := by simp [hs2_eq]
          have hs2_Out1 : s2 vtOut1 = [] := by simp [hs2_eq, hs1_eq, st0]
          have hs2_Out2 : s2 vtOut2 = [] := by simp [hs2_eq, hs1_eq, st0]
          have hs2_Scr : s2 vtScr = [] := by simp [hs2_eq, hs1_Scr]
          have e_o1 := sb_pushLenOnes (src := vtTbl) (dst := vtOut1) (scr := vtScr)
            (by decide) (by decide) (by decide) s2 hs2_Scr
          let s3 := sbUpd s2 vtOut1 (List.replicate (s2 vtTbl).length true ++ s2 vtOut1)
          have hs3_Scr : s3 vtScr = [] := by simp [s3, hs2_Scr]
          have e_o2 := sb_pushLenOnes (src := vtM) (dst := vtOut2) (scr := vtScr)
            (by decide) (by decide) (by decide) s3 hs3_Scr
          let s4 := sbUpd s3 vtOut2 (List.replicate (s3 vtM).length true ++ s3 vtOut2)
          have e_cm := sb_clear vtM s4
          let s5 := sbUpd s4 vtM []
          have hs5_Scr : s5 vtScr = [] := by simp [s5, s4, hs3_Scr]
          have e_eq := sb_unaryEqClean (rA := vtOut1) (rB := vtOut2) (rScr := vtScr)
            (by decide) (by decide) (by decide) s5 hs5_Scr
          have hs5_o1 : (s5 vtOut1).length = tbl.length := by simp [s5, s4, s3, hs2_Tbl, hs2_Out1]
          have hs5_o2 : (s5 vtOut2).length = mW.length := by simp [s5, s4, s3, hs2_M, hs2_Out2]
          rw [hs5_o1, hs5_o2] at e_eq
          let s6 := sbUpd (sbUpd s5 vtOut1 []) vtOut2 []
          have hs6_Tbl : s6 vtTbl = tbl := by simp [s6, s5, s4, s3, hs2_Tbl]
          have hs6_Ws : s6 vtWs = ws := by simp [s6, s5, s4, s3, hs2_Ws]
          have hs6_C : s6 vtC = cW := by simp [s6, s5, s4, s3, hs2_C]
          have hs6_all : ∀ r : Fin 37, r.val ≠ 16 → r.val ≠ 17 → r.val ≠ 15 → s6 r = [] := by
            intro r h1 h2 h5
            by_cases h25 : r.val = 25
            · dsimp [s6]; rw [sbUpd_val]; simp [h25]
            · dsimp [s6]; rw [sbUpd_val_ne _ _ h25]
              by_cases h24 : r.val = 24
              · rw [sbUpd_val]; simp [h24]
              · rw [sbUpd_val_ne _ _ h24]
                by_cases h14 : r.val = 14
                · dsimp [s5]; rw [sbUpd_val]; simp [h14]
                · dsimp [s5, s4, s3]
                  rw [sbUpd_val_ne _ _ h14, sbUpd_val_ne _ _ h25, sbUpd_val_ne _ _ h24, hs2_eq,
                    sbUpd_val_ne _ _ h2, sbUpd_val_ne _ _ h1]
                  by_cases h13 : r.val = 13
                  · rw [sbUpd_val]; simp [h13]
                  · rw [sbUpd_val_ne _ _ h13, hs1_eq, sbUpd_val_ne _ _ h5, sbUpd_val_ne _ _ h14]
                    by_cases h12 : r.val = 12
                    · rw [sbUpd_val]; simp [h12]
                    · rw [sbUpd_val_ne _ _ h12]; simp [st0, h12, h13]
          have hs6_clean : ∀ r : Fin 37, r.val ≠ 16 → r.val ≠ 17 → r.val ≠ 18 →
              r.val ≠ 19 → r.val ≠ 15 → s6 r = [] := fun r h1 h2 _ _ h5 => hs6_all r h1 h2 h5
          have hs6_I : s6 vtI = List.replicate 0 true := hs6_all vtI (by decide) (by decide) (by decide)
          have hs6_Cnt : s6 vtCnt = List.replicate 0 true := hs6_all vtCnt (by decide) (by decide) (by decide)
          by_cases hlen_eq : tbl.length = mW.length
          · simp only [beq_iff_eq, hlen_eq, ↓reduceIte] at e_eq
            obtain ⟨st', e_lp, hF', hC', hCnt'⟩ := hloop P hP4 tbl ws cW 0 0 s6
              hs6_Tbl hs6_Ws hs6_I hs6_Cnt hs6_C hs6_clean (by omega) (by omega)
            have hP_pow : P ≤ P ^ D_step := Nat.le_self_pow (by omega) P
            have hstep1 : (tbl.length + 1) * (C_step * P ^ D_step + 4) ≤
                P * (C_step * P ^ D_step + 4) := Nat.mul_le_mul_right _ (by omega)
            have hstep2 : P * (C_step * P ^ D_step + 4) ≤ (C_step + 4) * P ^ (D_step + 1) := by
              have hps : P ^ (D_step + 1) = P * P ^ D_step := Nat.pow_succ'
              rw [hps]; nlinarith
            by_cases hck : checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ 0 tbl ws = true
            · simp only [hck, ↓reduceIte] at hF'
              have hcnt_scr := hCnt' hck
              have ele := sb_unaryLeClean (k := 37) (rA := vtC) (rB := vtCnt) (rScr := vtScr)
                (by decide) (by decide) (by decide) st' hcnt_scr.2
              rw [hC', hcnt_scr.1, List.length_replicate, Nat.zero_add] at ele
              let st_fin := sbUpd (sbUpd st' vtC []) vtCnt []
              have hbd : (20 * mc.length + 30) + ((20 * tw.length + 30) + ((7 * (s2 vtTbl).length + 7) +
                  ((7 * (s3 vtM).length + 7) + ((2 * (s4 vtM).length + 2) +
                    ((6 * mW.length + 4 * mW.length + 14) + ((tbl.length + 1) * (C_step * P ^ D_step + 4) +
                      (1 + ((6 * cW.length + 4 * (tbl.count true) + 14) + 1)))))))) ≤
                  C_top * (mc.length + tw.length + 2) ^ D_top := by
                have h3M : s3 vtM = mW := by simp [s3, hs2_M]
                have h4M : s4 vtM = mW := by simp [s4, h3M]
                rw [hs2_Tbl, h3M, h4M]
                have hcnt_le : tbl.count true ≤ tbl.length := List.count_le_length
                have hpre : 20 * mc.length + 30 + (20 * tw.length + 30 + (7 * tbl.length + 7 +
                    (7 * mW.length + 7 + (2 * mW.length + 2 + (6 * mW.length + 4 * mW.length + 14))))) +
                    (1 + (6 * cW.length + 4 * tbl.count true + 14 + 1)) ≤ 96 * P := by omega
                have h96 : 96 * P ≤ 96 * P ^ (D_step + 1) := by nlinarith
                have htmp : (tbl.length + 1) * (C_step * P ^ D_step + 4) ≤
                    (C_step + 4) * P ^ (D_step + 1) := le_trans hstep1 hstep2
                have hadd : (C_step + 4) * P ^ (D_step + 1) + 96 * P ^ (D_step + 1) =
                    (C_step + 100) * P ^ (D_step + 1) := by ring
                exact le_trans (by linarith) hCP
              have hpred : tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw =
                  decide (cW.length ≤ tbl.count true) := by simp [tallyCertPred, hup1, hup2, hlen_eq, hck]
              rw [hpred]
              refine ⟨st_fin, sb_weaken ?_ hbd⟩
              by_cases hc : cW.length ≤ tbl.count true
              · simp only [hc, decide_true, ↓reduceIte] at ele ⊢
                exact sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq1 e_o1 (sb_seq1 e_o2 (sb_seq1 e_cm
                  (sb_seq2_0 e_eq (sb_seq1 e_lp (sb_ifPop_empty hF'
                    (sb_seq2_0 ele (sb_ret (1 : Fin 2) st_fin)))))))))
              · simp only [hc, decide_false, ↓reduceIte] at ele ⊢
                exact sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq1 e_o1 (sb_seq1 e_o2 (sb_seq1 e_cm
                  (sb_seq2_0 e_eq (sb_seq1 e_lp (sb_ifPop_empty hF'
                    (sb_seq2_1 ele (sb_ret (0 : Fin 2) st_fin)))))))))
            · simp only [hck, Bool.false_eq_true, ↓reduceIte] at hF'
              have hbd : (20 * mc.length + 30) + ((20 * tw.length + 30) + ((7 * (s2 vtTbl).length + 7) +
                  ((7 * (s3 vtM).length + 7) + ((2 * (s4 vtM).length + 2) +
                    ((6 * mW.length + 4 * mW.length + 14) +
                      ((tbl.length + 1) * (C_step * P ^ D_step + 4) + (1 + 1))))))) ≤
                  C_top * (mc.length + tw.length + 2) ^ D_top := by
                have h3M : s3 vtM = mW := by simp [s3, hs2_M]
                have h4M : s4 vtM = mW := by simp [s4, h3M]
                rw [hs2_Tbl, h3M, h4M]
                have hpre : 20 * mc.length + 30 + (20 * tw.length + 30 + (7 * tbl.length + 7 +
                    (7 * mW.length + 7 + (2 * mW.length + 2 + (6 * mW.length + 4 * mW.length + 14))))) +
                    (1 + 1) ≤ 96 * P := by omega
                have h96 : 96 * P ≤ 96 * P ^ (D_step + 1) := by nlinarith
                have htmp : (tbl.length + 1) * (C_step * P ^ D_step + 4) ≤
                    (C_step + 4) * P ^ (D_step + 1) := le_trans hstep1 hstep2
                have hadd : (C_step + 4) * P ^ (D_step + 1) + 96 * P ^ (D_step + 1) =
                    (C_step + 100) * P ^ (D_step + 1) := by ring
                exact le_trans (by linarith) hCP
              have hpred : tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw = false := by
                simp [tallyCertPred, hup1, hup2, hck]
              rw [hpred]
              refine ⟨sbUpd st' vtFail [], sb_weaken ?_ hbd⟩
              exact sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq1 e_o1 (sb_seq1 e_o2 (sb_seq1 e_cm
                (sb_seq2_0 e_eq (sb_seq1 e_lp (sb_ifPop_true hF' (sb_ret (0 : Fin 2) (sbUpd st' vtFail [])))))))))
          · simp only [beq_iff_eq, hlen_eq, ↓reduceIte] at e_eq
            have hbd : (20 * mc.length + 30) + ((20 * tw.length + 30) + ((7 * (s2 vtTbl).length + 7) +
                ((7 * (s3 vtM).length + 7) + ((2 * (s4 vtM).length + 2) +
                  ((6 * tbl.length + 4 * mW.length + 14) + 1))))) ≤
                C_top * (mc.length + tw.length + 2) ^ D_top := by
              have h3M : s3 vtM = mW := by simp [s3, hs2_M]
              have h4M : s4 vtM = mW := by simp [s4, h3M]
              rw [hs2_Tbl, h3M, h4M]
              have h1 : 100 * P ≤ (C_step + 100) * P ^ (D_step + 1) := by nlinarith
              have h2 : (20 * mc.length + 30) + ((20 * tw.length + 30) + ((7 * tbl.length + 7) +
                  ((7 * mW.length + 7) + ((2 * mW.length + 2) +
                    ((6 * tbl.length + 4 * mW.length + 14) + 1))))) ≤ 100 * P := by omega
              exact le_trans (le_trans h2 h1) hCP
            have hpred : tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw = false := by
              simp [tallyCertPred, hup1, hup2, hlen_eq]
            rw [hpred]
            refine ⟨s6, sb_weaken ?_ hbd⟩
            exact sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq1 e_o1 (sb_seq1 e_o2 (sb_seq1 e_cm
              (sb_seq2_1 e_eq (sb_ret (0 : Fin 2) s6))))))

/-- Checks `pack2 |rM| |rC| = |rN|` into exit `0`/`1`, preserving `rM` and `rC`, clearing `rN`,
and restoring scratch registers `rOut, rTmp1, rTmp2, rScr = []`. -/
def sbCheckPack2Eq (k : Nat) (rM rC rN rOut rTmp1 rTmp2 rScr : Fin k) : StackBlock k 2 :=
  sbSeq1 (sbPack2Len k rM rC rOut rTmp1 rTmp2 rScr)
    (sbSeq1 (sbPushLenOnes k rN rTmp1 rScr)
      (sbSeq1 (sbClear k rN)
        (sbUnaryEqClean k rOut rTmp1 rScr)))

/-- `SB` specification for `sbCheckPack2Eq`. -/
theorem sb_checkPack2Eq {k : Nat} {rM rC rN rOut rTmp1 rTmp2 rScr : Fin k}
    (hnodup : ([rM, rC, rN, rOut, rTmp1, rTmp2, rScr].map Fin.val).Nodup)
    (st : SBState k) (ho : st rOut = []) (ht1 : st rTmp1 = []) (ht2 : st rTmp2 = [])
    (hs : st rScr = []) :
    SB (sbCheckPack2Eq k rM rC rN rOut rTmp1 rTmp2 rScr) st
      (if decide (pack2 (st rM).length (st rC).length = (st rN).length) then 0 else 1)
      (sbUpd st rN [])
      (45 * ((st rM).length + (st rC).length + (st rN).length + 2) ^ 2) := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hMC, hMN, hMO, hMT1, hMT2, hMS⟩, ⟨hCN, hCO, hCT1, hCT2, hCS⟩,
    ⟨hNO, hNT1, hNT2, hNS⟩, ⟨hOT1, hOT2, hOS⟩, ⟨hT1T2, hT1S⟩, hT2S⟩
  have hnodup6 : ([rM, rC, rOut, rTmp1, rTmp2, rScr].map Fin.val).Nodup := by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hMC, hMO, hMT1, hMT2, hMS⟩, ⟨hCO, hCT1, hCT2, hCS⟩, ⟨hOT1, hOT2, hOS⟩, ⟨hT1T2, hT1S⟩, hT2S⟩
  obtain ⟨s1, ep2, hs1_len, hs1_oth⟩ := sb_pack2Len hnodup6 st ho ht1 ht2 hs
  have hs1_N : s1 rN = st rN := hs1_oth rN (fin_ne_of_val' hNO)
  have hs1_M : s1 rM = st rM := hs1_oth rM (fin_ne_of_val' hMO)
  have hs1_C : s1 rC = st rC := hs1_oth rC (fin_ne_of_val' hCO)
  have hs1_T1 : s1 rTmp1 = [] := by rw [hs1_oth rTmp1 (fin_ne_of_val' (Ne.symm hOT1)), ht1]
  have hs1_Scr : s1 rScr = [] := by rw [hs1_oth rScr (fin_ne_of_val' (Ne.symm hOS)), hs]
  have e_p1 := sb_pushLenOnes (fin_ne_of_val' hNT1) (fin_ne_of_val' hNS)
    (fin_ne_of_val' hT1S) s1 hs1_Scr
  let s2 := sbUpd s1 rTmp1 (List.replicate (s1 rN).length true ++ s1 rTmp1)
  have e_cl := sb_clear rN s2
  let s3 := sbUpd s2 rN []
  have hs3_Scr : s3 rScr = [] := by
    simp [s3, s2, sbUpd_val, Ne.symm hNS, Ne.symm hT1S, hs1_Scr]
  have e_eq := sb_unaryEqClean (fin_ne_of_val' hOT1) (fin_ne_of_val' hOS) (fin_ne_of_val' hT1S)
    s3 hs3_Scr
  have hs3_O : (s3 rOut).length = pack2 (st rM).length (st rC).length := by
    simp [s3, s2, sbUpd_val, Ne.symm hNO, hOT1, hs1_len]
  have hs3_T1 : (s3 rTmp1).length = (st rN).length := by
    simp [s3, s2, sbUpd_val, Ne.symm hNT1, hs1_N, hs1_T1]
  rw [hs3_O, hs3_T1] at e_eq
  have hfin_eq : sbUpd (sbUpd s3 rOut []) rTmp1 [] = sbUpd st rN [] := by
    funext r
    by_cases hrN : r = rN
    · subst hrN
      simp [s3, sbUpd_val]
    · have hrN' : r.val ≠ rN.val := Fin.val_ne_of_ne hrN
      by_cases hrT1 : r = rTmp1
      · subst hrT1; simp [sbUpd_val, hrN', ht1]
      · have hrT1' : r.val ≠ rTmp1.val := Fin.val_ne_of_ne hrT1
        by_cases hrO : r = rOut
        · subst hrO; simp [sbUpd_val, hrT1', hrN', ho]
        · have hrO' : r.val ≠ rOut.val := Fin.val_ne_of_ne hrO
          simp [s3, s2, sbUpd_val, hrT1', hrO', hrN', hs1_oth r hrO]
  have hpk_le : pack2 (st rM).length (st rC).length ≤
      ((st rM).length + (st rC).length + (st rN).length + 2) ^ 2 := by
    dsimp [pack2]; nlinarith
  have hbd : 20 * ((st rM).length + (st rC).length + 2) ^ 2 + ((7 * (s1 rN).length + 7) +
      ((2 * (s2 rN).length + 2) + (6 * (pack2 (st rM).length (st rC).length) + 4 * (st rN).length + 14))) ≤
      45 * ((st rM).length + (st rC).length + (st rN).length + 2) ^ 2 := by
    have h2N : s2 rN = st rN := by simp [s2, sbUpd_val, hNT1, hs1_N]
    rw [hs1_N, h2N]
    have hpow1 : (st rM).length + (st rC).length + 2 ≤
        (st rM).length + (st rC).length + (st rN).length + 2 := by omega
    have hpow2 : ((st rM).length + (st rC).length + 2) ^ 2 ≤
        ((st rM).length + (st rC).length + (st rN).length + 2) ^ 2 := Nat.pow_le_pow_left hpow1 2
    have hlin : (st rN).length ≤ ((st rM).length + (st rC).length + (st rN).length + 2) ^ 2 := by nlinarith
    have h1 : 1 ≤ ((st rM).length + (st rC).length + (st rN).length + 2) ^ 2 := by nlinarith
    nlinarith
  rw [hfin_eq] at e_eq
  have he_bool : (if (pack2 (st rM).length (st rC).length == (st rN).length) = true then (0 : Fin 2) else 1) =
      if decide (pack2 (st rM).length (st rC).length = (st rN).length) then 0 else 1 := by
    simp [beq_iff_eq]
  rw [he_bool] at e_eq
  exact sb_weaken (sb_seq1 ep2 (sb_seq1 e_p1 (sb_seq1 e_cl e_eq))) hbd

end TallyAndHierarchyCollapse

end PNP.UniformOUHTallyCollapse
