import PNP.UniformOUHCanonicalEquiv

/-!
# Loose-Access `prOUH` Certified-Run `OptP` Verifier (`TR26-352` §5 Pure Core)

This module formalizes the pure certified-run and resolution-tree `OptP` specification for
Section 5 of Edward A. Hirsch (*A note on input-oblivious unambiguous hierarchies*, `ECCC TR26-352`,
Nov 22, 2026), preparing the uniform `StackBlock` collapse in `PNP.UniformOUHLooseCollapse`:

1. **`InBM_P_prOUH` & `OUPTowerSpec`:** Uniform clocked `P^{prOUH}`, immediate inclusion
   `OUH_• ⊆ P^{prOUH}` (`inBM_OUH_Bullet_implies_inBM_P_prOUH`), bounded `prOUP` tower extraction
   (`inBM_prOUHK_to_tower`), and pure `evalBTower` oracle semantics.
2. **Certified-Run / Resolution-Tree `OptP` Specification (`evalCertTree`, `optVerifyTowerFn`):**
   Pure round-by-round verifier `optVerifyTowerFn`, deterministic witness-table extractor
   `optDecideTowerFn`, canonical sound oracle witness builder `evalCertTree_of_soundOracle`, and
   lexicographic-maximum soundness (`optVerifyTower_lexMax_sound`).
-/

namespace PNP.UniformOUHLooseOptP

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
open PNP.UniformOUHTallyCollapse
open PNP.UniformOUHTallyClosure
open PNP.UniformOUHCanonicalCollapse
open PNP.UniformOUHCanonicalOptP
open PNP.UniformOUHCanonicalEquiv

/-! ## Section 1: `P^{prOUH}`, Bounded `prOUP` Towers, and Program Oracle Composition -/

section LooseHierarchyTower

/-- Uniform clocked `BinaryMachine` `P^{prOUH}`: languages decidable in deterministic polynomial
time with loose access to a promise oracle `(O_yes, O_no) ∈ InBM_prOUH` (`TR26-352` §5). -/
def InBM_P_prOUH (L : Word → Bool) : Prop :=
  ∃ O_yes O_no : Word → Bool, InBM_prOUH O_yes O_no ∧ InBM_P_Oracle O_yes O_no L

private lemma filterMap_range_lt_getD' (x : Word) :
    ∀ L : Nat, x.length ≤ L →
      (List.range L).filterMap (fun j => if j < x.length then some (x.getD j false) else none) = x := by
  intro L hL
  have hgen : ∀ n : Nat, n ≤ x.length →
      (List.range n).filterMap (fun j => if j < x.length then some (x.getD j false) else none) =
        x.take n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
        have hlt : n < x.length := by omega
        rw [List.range_succ, List.filterMap_append, ih (by omega), List.filterMap_cons]
        simp only [hlt, ↓reduceIte, List.filterMap_nil]
        rw [List.take_succ_eq_append_getElem hlt]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hsplit : L = x.length + (L - x.length) := by omega
  have htail : ∀ k : Nat,
      (List.range (x.length + k)).filterMap
        (fun j => if j < x.length then some (x.getD j false) else none) = x := by
    intro k
    induction k with
    | zero => simpa using hgen x.length (le_refl _)
    | succ k ih =>
        rw [Nat.add_succ, List.range_succ, List.filterMap_append, ih]
        simp [show ¬ (x.length + k < x.length) by omega]
  rw [hsplit]
  exact htail (L - x.length)

/-- Any language `A` belongs to `P^A` via a 1-query clocked oracle machine (`O(pkt)`). -/
theorem inBM_P_Lang_self (A : Word → Bool) : InBM_P_Lang A A := by
  let rIn : Fin 18 := ⟨12, by omega⟩
  let rPkt : Fin 18 := ⟨13, by omega⟩
  let rAns : Fin 18 := ⟨14, by omega⟩
  let rJ : Fin 18 := ⟨15, by omega⟩
  let rTmp : Fin 18 := ⟨16, by omega⟩
  let rScr : Fin 18 := ⟨17, by omega⟩
  let bCont : StackBlock 18 2 :=
    sbSeq2 (sbUnpackPairTotal 18 rIn rPkt rTmp rScr)
      (sbSeq2 (sbUnpackPairTotal 18 rTmp rAns rJ rScr)
        (sbSeq2 (sbDropBits 18 rJ rPkt rScr)
          (sbIfPop rPkt (sbRet 0) (sbRet 1) (sbRet 1))
          (sbRet 0))
        (sbRet 0))
      (sbRet 0)
  let bBit : StackBlock 18 2 :=
    sbSeq2 (sbUnpackPairTotal 18 rIn rPkt rTmp rScr)
      (sbSeq2 (sbUnpackPairTotal 18 rTmp rAns rJ rScr)
        (sbSeq2 (sbDropBits 18 rJ rPkt rScr)
          (sbIfPop rPkt (sbRet 0) (sbRet 0) (sbRet 1))
          (sbRet 0))
        (sbRet 0))
      (sbRet 0)
  let bDec : StackBlock 18 2 :=
    sbSeq2 (sbUnpackPairTotal 18 rIn rPkt rAns rScr)
      (sbIfPop rAns (sbRet 0) (sbRet 0) (sbRet 1))
      (sbRet 0)
  let fnCont : Word → Bool := fun z =>
    match unpackPairProof z with
    | none => false
    | some (pkt, rest) =>
        match unpackPairProof rest with
        | none => false
        | some (_, jUn) => decide (jUn.length < pkt.length)
  let fnBit : Word → Bool := fun z =>
    match unpackPairProof z with
    | none => false
    | some (pkt, rest) =>
        match unpackPairProof rest with
        | none => false
        | some (_, jUn) => pkt.getD jUn.length false
  let fnDec : Word → Bool := fun z =>
    match unpackPairProof z with
    | none => false
    | some (_, ans) => ans.headD false
  have hCont : ∃ p ct kt, ∀ z : Word,
      BinaryMachine.evaluate p z (bmClock ct kt z) = some (fnCont z) := by
    refine sbCompileDecider 3 bCont fnCont 60 1 (fun z => ?_)
    let st0 : SBState 18 := fun i => if i.val = 12 then z else []
    have h12 : st0 rIn = z := rfl
    have hne : ∀ r : Fin 18, r ≠ rIn → st0 r = [] := fun r hr => by
      dsimp [st0]; simp [show r.val ≠ 12 from fun h => hr (Fin.ext h)]
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 18) (pkt := rIn) (rU := rPkt)
      (rV := rTmp) (rScr := rScr) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) st0 (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
    rw [h12] at e1 h1s
    cases hu1 : unpackPairProof z with
    | none =>
        rw [hu1] at e1
        simpa [fnCont, hu1] using ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret 0 s1)) (by omega)⟩
    | some pr1 =>
        rcases pr1 with ⟨pkt, rest⟩
        have hlen1 := unpackPairProof_len_le' hu1
        rw [hu1] at e1
        have hs1 := h1s pkt rest hu1; subst hs1
        let s1' := sbUpd (sbUpd (sbUpd st0 rIn []) rPkt pkt) rTmp rest
        have h1'_ne : ∀ r : Fin 18, r ≠ rPkt → r ≠ rTmp → s1' r = [] := fun r hp ht => by
          dsimp [s1']; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne ht),
            sbUpd_val_ne _ _ (Fin.val_ne_of_ne hp)]
          by_cases hi : r = rIn
          · rw [hi, sbUpd_self]
          · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hi)]; exact hne r hi
        obtain ⟨s2, e2, h2s, _⟩ := sb_unpackPairTotal (k := 18) (pkt := rTmp) (rU := rAns)
          (rV := rJ) (rScr := rScr) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) s1' (h1'_ne _ (by decide) (by decide))
          (h1'_ne _ (by decide) (by decide)) (h1'_ne _ (by decide) (by decide))
        have h1'tmp : s1' rTmp = rest := by dsimp [s1']; rw [sbUpd_self]
        rw [h1'tmp] at e2 h2s
        cases hu2 : unpackPairProof rest with
        | none =>
            rw [hu2] at e2
            simpa [fnCont, hu1, hu2] using
              ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret 0 s2))) (by omega)⟩
        | some pr2 =>
            rcases pr2 with ⟨ans, jUn⟩
            have hlen2 := unpackPairProof_len_le' hu2
            rw [hu2] at e2
            have hs2 := h2s ans jUn hu2; subst hs2
            let s2' := sbUpd (sbUpd (sbUpd s1' rTmp []) rAns ans) rJ jUn
            have h2'P : s2' rPkt = pkt := by
              dsimp [s2', s1']; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
            have h2'J : s2' rJ = jUn := by dsimp [s2']; rw [sbUpd_self]
            have h2'S : s2' rScr = [] := by
              dsimp [s2']; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide)]; exact h1'_ne _ (by decide) (by decide)
            have edr := sb_dropBits (k := 18) (rCnt := rJ) (rSrc := rPkt) (rScr := rScr)
              (by decide) s2' h2'S
            rw [h2'J, h2'P] at edr
            by_cases hle : jUn.length ≤ pkt.length
            · simp only [hle, ↓reduceIte] at edr
              let s3 := sbUpd (sbUpd s2' rJ []) rPkt (pkt.drop jUn.length)
              have hs3P : s3 rPkt = pkt.drop jUn.length := by dsimp [s3]; rw [sbUpd_self]
              cases hd : pkt.drop jUn.length with
              | nil =>
                  have heq : jUn.length = pkt.length := by
                    have := congrArg List.length hd; simp at this; omega
                  have hf : fnCont z = false := by simp [fnCont, hu1, hu2, heq]
                  rw [hd] at hs3P; rw [hf]
                  exact ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 edr
                    (sb_ifPop_empty hs3P (sb_ret 0 s3))))) (by rw [Nat.pow_one]; omega)⟩
              | cons b bs =>
                  have hlt : jUn.length < pkt.length := by
                    have : 0 < (pkt.drop jUn.length).length := by rw [hd]; simp
                    rw [List.length_drop] at this; omega
                  have ht : fnCont z = true := by simp [fnCont, hu1, hu2, hlt]
                  rw [hd] at hs3P; rw [ht]
                  cases b with
                  | false =>
                      exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 edr
                        (sb_ifPop_false hs3P (sb_ret 1 _))))) (by rw [Nat.pow_one]; omega)⟩
                  | true =>
                      exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 edr
                        (sb_ifPop_true hs3P (sb_ret 1 _))))) (by rw [Nat.pow_one]; omega)⟩
            · simp only [hle, ↓reduceIte] at edr
              have hf : fnCont z = false := by simp [fnCont, hu1, hu2]; omega
              rw [hf]
              exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 edr
                (sb_ret 0 _)))) (by rw [Nat.pow_one]; omega)⟩
  have hBit : ∃ p ct kt, ∀ z : Word,
      BinaryMachine.evaluate p z (bmClock ct kt z) = some (fnBit z) := by
    refine sbCompileDecider 3 bBit fnBit 60 1 (fun z => ?_)
    let st0 : SBState 18 := fun i => if i.val = 12 then z else []
    have h12 : st0 rIn = z := rfl
    have hne : ∀ r : Fin 18, r ≠ rIn → st0 r = [] := fun r hr => by
      dsimp [st0]; simp [show r.val ≠ 12 from fun h => hr (Fin.ext h)]
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 18) (pkt := rIn) (rU := rPkt)
      (rV := rTmp) (rScr := rScr) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) st0 (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
    rw [h12] at e1 h1s
    cases hu1 : unpackPairProof z with
    | none =>
        rw [hu1] at e1
        simpa [fnBit, hu1] using ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret 0 s1)) (by omega)⟩
    | some pr1 =>
        rcases pr1 with ⟨pkt, rest⟩
        have hlen1 := unpackPairProof_len_le' hu1
        rw [hu1] at e1
        have hs1 := h1s pkt rest hu1; subst hs1
        let s1' := sbUpd (sbUpd (sbUpd st0 rIn []) rPkt pkt) rTmp rest
        have h1'_ne : ∀ r : Fin 18, r ≠ rPkt → r ≠ rTmp → s1' r = [] := fun r hp ht => by
          dsimp [s1']; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne ht),
            sbUpd_val_ne _ _ (Fin.val_ne_of_ne hp)]
          by_cases hi : r = rIn
          · rw [hi, sbUpd_self]
          · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hi)]; exact hne r hi
        obtain ⟨s2, e2, h2s, _⟩ := sb_unpackPairTotal (k := 18) (pkt := rTmp) (rU := rAns)
          (rV := rJ) (rScr := rScr) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) s1' (h1'_ne _ (by decide) (by decide))
          (h1'_ne _ (by decide) (by decide)) (h1'_ne _ (by decide) (by decide))
        have h1'tmp : s1' rTmp = rest := by dsimp [s1']; rw [sbUpd_self]
        rw [h1'tmp] at e2 h2s
        cases hu2 : unpackPairProof rest with
        | none =>
            rw [hu2] at e2
            simpa [fnBit, hu1, hu2] using
              ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret 0 s2))) (by omega)⟩
        | some pr2 =>
            rcases pr2 with ⟨ans, jUn⟩
            have hlen2 := unpackPairProof_len_le' hu2
            rw [hu2] at e2
            have hs2 := h2s ans jUn hu2; subst hs2
            let s2' := sbUpd (sbUpd (sbUpd s1' rTmp []) rAns ans) rJ jUn
            have h2'P : s2' rPkt = pkt := by
              dsimp [s2', s1']; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
            have h2'J : s2' rJ = jUn := by dsimp [s2']; rw [sbUpd_self]
            have h2'S : s2' rScr = [] := by
              dsimp [s2']; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide)]; exact h1'_ne _ (by decide) (by decide)
            have edr := sb_dropBits (k := 18) (rCnt := rJ) (rSrc := rPkt) (rScr := rScr)
              (by decide) s2' h2'S
            rw [h2'J, h2'P] at edr
            by_cases hle : jUn.length ≤ pkt.length
            · simp only [hle, ↓reduceIte] at edr
              let s3 := sbUpd (sbUpd s2' rJ []) rPkt (pkt.drop jUn.length)
              have hs3P : s3 rPkt = pkt.drop jUn.length := by dsimp [s3]; rw [sbUpd_self]
              cases hd : pkt.drop jUn.length with
              | nil =>
                  have heq : jUn.length = pkt.length := by
                    have := congrArg List.length hd; simp at this; omega
                  have hgd : pkt[jUn.length]?.getD false = false := by
                    rw [List.getElem?_eq_none (by omega)]; rfl
                  have hf : fnBit z = false := by
                    simp only [fnBit, hu1, hu2, List.getD_eq_getElem?_getD, hgd]
                  rw [hd] at hs3P; rw [hf]
                  exact ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 edr
                    (sb_ifPop_empty hs3P (sb_ret 0 s3))))) (by rw [Nat.pow_one]; omega)⟩
              | cons b bs =>
                  have hlt : jUn.length < pkt.length := by
                    have : 0 < (pkt.drop jUn.length).length := by rw [hd]; simp
                    rw [List.length_drop] at this; omega
                  have hget : pkt[jUn.length]? = some b := by
                    have hdrop : (pkt.drop jUn.length).head? = some b := by rw [hd]; rfl
                    simpa [List.head?_drop] using hdrop
                  have hf : fnBit z = b := by
                    simp only [fnBit, hu1, hu2, List.getD_eq_getElem?_getD, hget, Option.getD_some]
                  rw [hd] at hs3P; rw [hf]
                  cases b with
                  | false =>
                      exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 edr
                        (sb_ifPop_false hs3P (sb_ret 0 _))))) (by rw [Nat.pow_one]; omega)⟩
                  | true =>
                      exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 edr
                        (sb_ifPop_true hs3P (sb_ret 1 _))))) (by rw [Nat.pow_one]; omega)⟩
            · simp only [hle, ↓reduceIte] at edr
              have hgd : pkt[jUn.length]?.getD false = false := by
                rw [List.getElem?_eq_none (by omega)]; rfl
              have hf : fnBit z = false := by
                simp only [fnBit, hu1, hu2, List.getD_eq_getElem?_getD, hgd]
              rw [hf]
              exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 edr
                (sb_ret 0 _)))) (by rw [Nat.pow_one]; omega)⟩
  have hDec : ∃ p ct kt, ∀ z : Word,
      BinaryMachine.evaluate p z (bmClock ct kt z) = some (fnDec z) := by
    refine sbCompileDecider 3 bDec fnDec 40 1 (fun z => ?_)
    let st0 : SBState 18 := fun i => if i.val = 12 then z else []
    have hne : ∀ r : Fin 18, r ≠ rIn → st0 r = [] := fun r hr => by
      dsimp [st0]; simp [show r.val ≠ 12 from fun h => hr (Fin.ext h)]
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 18) (pkt := rIn) (rU := rPkt)
      (rV := rAns) (rScr := rScr) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) st0 (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
    have h12 : st0 rIn = z := rfl
    change SB (sbUnpackPairTotal 18 rIn rPkt rAns rScr) st0 _ s1 _ at e1
    rw [h12] at e1 h1s
    cases hu : unpackPairProof z with
    | none =>
        rw [hu] at e1
        simpa [fnDec, hu] using ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret 0 s1)) (by omega)⟩
    | some pr =>
        rcases pr with ⟨pkt, ans⟩
        have hlen := unpackPairProof_len_le' hu
        rw [hu] at e1
        have hs1 := h1s pkt ans hu; subst hs1
        let s1' := sbUpd (sbUpd (sbUpd st0 rIn []) rPkt pkt) rAns ans
        have hs1A : s1' rAns = ans := by dsimp [s1']; rw [sbUpd_self]
        cases ans with
        | nil =>
            simpa [fnDec, hu] using
              ⟨s1', sb_weaken (sb_seq2_0 e1 (sb_ifPop_empty hs1A (sb_ret 0 s1'))) (by omega)⟩
        | cons b bs =>
            simp only [fnDec, hu, List.headD_cons]
            cases b with
            | false =>
                exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_ifPop_false hs1A (sb_ret 0 _)))
                  (by rw [Nat.pow_one]; omega)⟩
            | true =>
                exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_ifPop_true hs1A (sb_ret 1 _)))
                  (by rw [Nat.pow_one]; omega)⟩
  obtain ⟨p_qc, cqc, kqc, hqc⟩ := hCont
  obtain ⟨p_qb, cqb, kqb, hqb⟩ := hBit
  obtain ⟨p_d, cd, kd, hd⟩ := hDec
  let cq := max cqc cqb
  let kq := max kqc kqb
  let M : ClockedOracleMachine :=
    { p_qcont := p_qc, p_qbit := p_qb, p_dec := p_d,
      cq := cq, kq := kq, cQ := 1, kQ := 0, cL := 1, kL := 1, cd := cd, kd := kd }
  refine ⟨M, fun O hO x => ?_⟩
  have hOeq : O x = A x := by
    cases hAx : A x
    · exact (hO x).2 (by simp [hAx])
    · exact (hO x).1 hAx
  have hqc_e : ∀ z, BinaryMachine.evaluate p_qc z (bmClock cq kq z) = some (fnCont z) := fun z =>
    evaluate_mono' (bmClock_mono' (le_max_left _ _) (le_max_left _ _) z) (hqc z)
  have hqb_e : ∀ z, BinaryMachine.evaluate p_qb z (bmClock cq kq z) = some (fnBit z) := fun z =>
    evaluate_mono' (bmClock_mono' (le_max_right _ _) (le_max_right _ _) z) (hqb z)
  have hq : bmBuildQuery p_qc p_qb cq kq (x.length + 1) x [] = x := by
    simp only [bmBuildQuery]
    have hfn : (fun j =>
        let qpkt := triplePacket x [] (List.replicate j true)
        if BinaryMachine.evaluate p_qc qpkt (bmClock cq kq qpkt) = some true then
          some (decide (BinaryMachine.evaluate p_qb qpkt (bmClock cq kq qpkt) = some true))
        else none) = (fun j => if j < x.length then some (x.getD j false) else none) := by
      funext j
      dsimp only
      rw [hqc_e, hqb_e]
      simp only [fnCont, fnBit, triplePacket, unpackPairProof_pairProof, List.length_replicate]
      by_cases hj : j < x.length <;> simp [hj]
    rw [hfn]
    exact filterMap_range_lt_getD' x (x.length + 1) (by omega)
  simp only [ClockedOracleMachine.eval, ClockedOracleMachine.queryCount,
    ClockedOracleMachine.maxQueryLen, bmOracleEval, M, Nat.pow_zero, Nat.pow_one,
    Nat.one_mul, Nat.mul_one, bmOracleAnswers, List.nil_append]
  rw [hq, hOeq, hd]
  simp [fnDec, unpackPairProof_pairProof]

/-- Every language in `OUH_•` belongs to `P^{prOUH}` (`TR26-352` §5). -/
theorem inBM_OUH_Bullet_implies_inBM_P_prOUH {L : Word → Bool} (h : InBM_OUH_Bullet L) :
    InBM_P_prOUH L := by
  rcases h with ⟨k, hk⟩
  exact ⟨L, fun x => !L x, ⟨k, hk⟩, inBM_P_Lang_self L⟩

/-- One relativized `prOUP` level `(V, cw, kw)` in a bounded-depth `prOUH_k` tower. -/
structure OUPTowerLevel where
  -- Clocked oracle verifier for this level.
  V : ClockedOracleMachine
  -- Polynomial coefficient for the oblivious witness length bound.
  cw : Nat
  -- Polynomial degree for the oblivious witness length bound.
  kw : Nat

/-- Recursive tower specification for `k` stacked `prOUP` levels over a `prP` base program
`(p₀, ct₀, kt₀)`. -/
def OUPTowerSpec : List OUPTowerLevel → BinaryMachine.Program → Nat → Nat →
    (Word → Bool) → (Word → Bool) → Prop
  | [], p₀, ct₀, kt₀, O_yes, O_no =>
      (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
      ∀ q : Word,
        (O_yes q = true → BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true) ∧
        (O_no q = true → BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some false)
  | lvl :: rest, p₀, ct₀, kt₀, G_yes, G_no =>
      (∀ q : Word, ¬ (G_yes q = true ∧ G_no q = true)) ∧
      ∃ O_yes O_no : Word → Bool,
        OUPTowerSpec rest p₀ ct₀ kt₀ O_yes O_no ∧
        ∃ wn : Nat → Word, ∀ n : Nat,
          (wn n).length ≤ lvl.cw * (n + 1) ^ lvl.kw ∧
          ∀ x : Word, x.length = n → ∀ O : Word → Bool, PromiseValid O_yes O_no O →
            (G_yes x = true →
              lvl.V.eval O (pairPacket x (wn n)) = some true ∧
              ∀ w' : Word, w'.length ≤ lvl.cw * (n + 1) ^ lvl.kw → w' ≠ wn n →
                lvl.V.eval O (pairPacket x w') = some false) ∧
            (G_no x = true → ∀ w' : Word, w'.length ≤ lvl.cw * (n + 1) ^ lvl.kw →
              lvl.V.eval O (pairPacket x w') = some false)

open Classical in
/-- Extracts a concrete `OUPTowerSpec` from `InBM_prOUHK k O_yes O_no`. -/
theorem inBM_prOUHK_to_tower {k : Nat} {O_yes O_no : Word → Bool}
    (h : InBM_prOUHK k O_yes O_no) :
    ∃ (tower : List OUPTowerLevel) (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat),
      tower.length = k ∧ OUPTowerSpec tower p₀ ct₀ kt₀ O_yes O_no := by
  induction k generalizing O_yes O_no with
  | zero =>
      rcases h with ⟨hdisj, p₀, ct₀, kt₀, hp₀⟩
      exact ⟨[], p₀, ct₀, kt₀, rfl, hdisj, hp₀⟩
  | succ k ih =>
      rcases h with ⟨A_yes, A_no, hA, hdisj, V, cw, kw, hV⟩
      obtain ⟨tower, p₀, ct₀, kt₀, hlen, hT⟩ := ih hA
      choose wn hwn using hV
      exact ⟨⟨V, cw, kw⟩ :: tower, p₀, ct₀, kt₀, by simp [hlen],
        hdisj, A_yes, A_no, hT, wn, hwn⟩


/-- Pure `B_tower` oracle semantics given encoded witness list `S_enc` (matching the tower
depth: `[]` calls `p₀`, `lvl :: rest` checks `∃ w ∈ S_top` with `|w| ≤ cw * (|q| + 1)^kw`
accepted by `lvl.V` with `B_rest`). -/
def evalBTower (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    List OUPTowerLevel → Word → Word → Bool
  | [], _, q =>
      decide (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)
  | lvl :: rest, S_enc, q =>
      match unpackPairProof S_enc with
      | none => false
      | some (S_top, S_rest) =>
          checkEncList S_top (fun w =>
            decide (w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw) &&
            decide (lvl.V.eval (evalBTower p₀ ct₀ kt₀ rest S_rest) (pairPacket q w) = some true))
where
  -- Checks whether some element of an `encList` satisfies predicate `pred`.
  checkEncList : Word → (Word → Bool) → Bool
    | cur, pred =>
        if h : (unpackPairProof cur).isSome then
          let hd := ((unpackPairProof cur).get h).1
          let tl := ((unpackPairProof cur).get h).2
          have _hlt : tl.length < cur.length := by
            have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨h, rfl⟩)
            change cur = pairPacket hd tl at heq
            rw [heq, pairPacket_length]
            omega
          pred hd || checkEncList tl pred
        else false
  termination_by cur => cur.length

/-- `evalBTower.checkEncList` returns `false` on the empty list. -/
theorem evalBTower_check_nil (pred : Word → Bool) :
    evalBTower.checkEncList [] pred = false := by
  rw [evalBTower.checkEncList]
  have hnone : (unpackPairProof []).isSome = false := by simp [unpackPairProof, SATCertificate.parseUnary]
  simp [hnone]

/-- `evalBTower.checkEncList` returns `false` when `cur` does not unpack as a pair. -/
theorem evalBTower_check_of_none {cur : Word} (pred : Word → Bool)
    (hnone : unpackPairProof cur = none) :
    evalBTower.checkEncList cur pred = false := by
  rw [evalBTower.checkEncList]
  simp [hnone]

/-- Unfolding equation for `evalBTower.checkEncList` on `unpackPairProof cur = some (hd, tl)`. -/
theorem evalBTower_check_of_some {cur hd tl : Word} (pred : Word → Bool)
    (hsome : unpackPairProof cur = some (hd, tl)) :
    evalBTower.checkEncList cur pred = (pred hd || evalBTower.checkEncList tl pred) := by
  rw [evalBTower.checkEncList]
  have his : (unpackPairProof cur).isSome = true := by simp [hsome]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof cur).get his = (hd, tl) := by
    have := Option.eq_some_iff_get_eq.mp hsome
    rcases this with ⟨_, h⟩
    exact h
  rw [hget]


end LooseHierarchyTower

/-! ## Section 2: `TR26-352` Theorem 5.1 — `P^{prOUH} ⊆ OGTD[NP]` via `P/OptP` -/

section Theorem51PureSpec

/-- Encodes a list of binary words as nested `pairPacket`s (`[]` for empty). -/
def encWordList : List Word → Word
  | [] => []
  | w :: ws => pairPacket w (encWordList ws)

/-- Encodes a level-indexed list of witness-list words `[S_k, ..., S_1]` for `evalBTower`. -/
def encTowerS : List Word → Word
  | [] => []
  | s :: rest => pairPacket s (encTowerS rest)

/-- `unpackPairProof` returns `none` on `encWordList []`. -/
theorem encWordList_unpack_nil : unpackPairProof (encWordList []) = none := by
  simp [encWordList, unpackPairProof, SATCertificate.parseUnary]

/-- Unpacks the head and tail of `encWordList (w :: ws)`. -/
theorem encWordList_unpack_cons (w : Word) (ws : List Word) :
    unpackPairProof (encWordList (w :: ws)) = some (w, encWordList ws) := by
  simp [encWordList, unpackPairProof_pairProof]

private lemma evalBTower_check_encWordList (ws : List Word) (pred : Word → Bool) :
    evalBTower.checkEncList (encWordList ws) pred = ws.any pred := by
  induction ws with
  | nil => simp [encWordList, evalBTower_check_nil]
  | cons w ws ih =>
      rw [evalBTower_check_of_some pred (encWordList_unpack_cons w ws), ih, List.any_cons]

/-- Unary prefix length strictly orders `wordLexLt`. -/
theorem wordLexLt_unary_lt {m n : Nat} (h : m < n) (s₁ s₂ : Word) :
    wordLexLt (SATCertificate.unary m ++ s₁) (SATCertificate.unary n ++ s₂) = true := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => omega
      | succ n' =>
          simp only [SATCertificate.unary, List.replicate_zero, List.nil_append,
            List.replicate_succ, List.cons_append, wordLexLt]
  | succ m' ih =>
      cases n with
      | zero => omega
      | succ n' =>
          simp only [SATCertificate.unary, List.replicate_succ, List.cons_append, wordLexLt]
          exact ih (by omega)

/-- Shorter left field length in `pairPacket` strictly increases `wordLexLt`. -/
theorem pairProof_mono_of_len_lt {u₁ u₂ v₁ v₂ : Word}
    (hlen : u₁.length < u₂.length) :
    wordLexLt (pairPacket u₁ v₁) (pairPacket u₂ v₂) = true := by
  simp only [pairPacket, pairProof, List.append_assoc]
  exact wordLexLt_unary_lt hlen (u₁ ++ v₁) (u₂ ++ v₂)

/-- `wordLexLt` is preserved under prepending a common prefix. -/
theorem wordLexLt_append_same_prefix (p s₁ s₂ : Word)
    (hlt : wordLexLt s₁ s₂ = true) :
    wordLexLt (p ++ s₁) (p ++ s₂) = true := by
  induction p with
  | nil => simpa using hlt
  | cons b t ih => cases b <;> simpa [wordLexLt] using ih

/-- Strict `wordLexLt` increase in the right field preserves `wordLexLt` of `pairPacket`. -/
theorem pairProof_mono_right {u v₁ v₂ : Word}
    (hlt : wordLexLt v₁ v₂ = true) :
    wordLexLt (pairPacket u v₁) (pairPacket u v₂) = true := by
  simpa [pairPacket, pairProof, List.append_assoc] using
    wordLexLt_append_same_prefix (SATCertificate.unary u.length ++ u) v₁ v₂ hlt

/-- `false :: a` precedes `true :: b` in `wordLexLt`. -/
theorem wordLexLt_cons_false_true (a b : Word) :
    wordLexLt (false :: a) (true :: b) = true := rfl

/-- `[false]` precedes `pairPacket [true] w` in `wordLexLt`. -/
theorem wordLexLt_false_singleton_pairTrue (w : Word) :
    wordLexLt [false] (pairPacket [true] w) = true := rfl

/-- Upper bound on bit-length of `encWordList ws`. -/
theorem encWordList_length_le (ws : List Word) :
    (encWordList ws).length ≤ (ws.map (fun w => 2 * w.length + 2)).foldl (· + ·) 0 := by
  have hfold : ∀ (init : Nat) (xs : List Word),
      (xs.map (fun w => 2 * w.length + 2)).foldl (· + ·) init =
        init + (xs.map (fun w => 2 * w.length + 2)).foldl (· + ·) 0 := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.foldl_cons]
        rw [ih, ih (0 + (2 * x.length + 2))]
        omega
  induction ws with
  | nil => simp [encWordList]
  | cons w ws ih =>
      simp only [encWordList, pairPacket_length, List.map_cons, List.foldl_cons]
      rw [hfold (0 + (2 * w.length + 2)) ws]
      omega

/-- Walks `S_lvl`, `payloadC` (negative sub-certs), and `negTrees` in lockstep over elements of
`S_lvl` with length `≤ cw * (|q| + 1)^kw`, calling `subCertTree` on each rejecting run. -/
def evalNegList (cw kw : Nat)
    (subCertTree : List Word → Word → Bool → Word → Word → Option (List Word))
    (q : Word) :
    Word → Word → Word → List Word → Option (List Word)
  | S_cur, payC, negT, curΔS =>
      if hS : (unpackPairProof S_cur).isSome then
        let prS := (unpackPairProof S_cur).get hS
        let s := prS.1
        let S_tl := prS.2
        have _hlt : S_tl.length < S_cur.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨hS, rfl⟩)
          change S_cur = pairPacket s S_tl at heq
          rw [heq, pairPacket_length]; omega
        if s.length ≤ cw * (q.length + 1) ^ kw then
          match unpackPairProof payC, unpackPairProof negT with
          | some (nc, payC'), some (nt, negT') =>
              match subCertTree curΔS (pairPacket q s) false nc nt with
              | none => none
              | some nextΔS => evalNegList cw kw subCertTree q S_tl payC' negT' nextΔS
          | _, _ => none
        else
          evalNegList cw kw subCertTree q S_tl payC negT curΔS
      else
        if S_cur == [] && payC == [] && negT == [] then some curΔS else none
  termination_by S_cur => S_cur.length

/-- Checks that query `q` does not contradict any `(q', b')` already recorded in `seenQB`. -/
def checkSeenQB (q : Word) (b : Bool) : Word → Bool
  | seenQB =>
      if h : (unpackPairProof seenQB).isSome then
        let pr := (unpackPairProof seenQB).get h
        have _hlt : pr.2.length < seenQB.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨h, rfl⟩)
          change seenQB = pairPacket pr.1 pr.2 at heq
          rw [heq, pairPacket_length]; omega
        match unpackPairProof pr.1 with
        | some (q', bW) => (if q' == q then bW == [b] else true) && checkSeenQB q b pr.2
        | none => false
      else seenQB == []
termination_by seenQB => seenQB.length

/-- Base unfolding equation for `checkSeenQB` when `unpackPairProof seenQB = none`. -/
theorem checkSeenQB_of_none {q : Word} {b : Bool} {seenQB : Word}
    (hnone : unpackPairProof seenQB = none) :
    checkSeenQB q b seenQB = (seenQB == []) := by
  rw [checkSeenQB]; simp [hnone]

/-- Step unfolding equation for `checkSeenQB` when `unpackPairProof seenQB = some (hd, tl)`. -/
theorem checkSeenQB_of_some {q : Word} {b : Bool} {seenQB hd tl : Word}
    (hsome : unpackPairProof seenQB = some (hd, tl)) :
    checkSeenQB q b seenQB =
      match unpackPairProof hd with
      | some (q', bW) => (if q' == q then bW == [b] else true) && checkSeenQB q b tl
      | none => false := by
  rw [checkSeenQB]
  have his : (unpackPairProof seenQB).isSome = true := by simp [hsome]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof seenQB).get his = (hd, tl) := (Option.eq_some_iff_get_eq.mp hsome).2
  rw [hget]

/-- Iterates across `remSteps` adaptive queries of `M`, delegating each sub-run check to `subEval`
and enforcing per-run `(q, b)` answer consistency via `seenQB`. -/
def evalCertTreeQueries (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subEval : List Word → Word → Bool → Word → Word → Option (List Word))
    (S_lvl : Word) (pkt : Word) (expected : Bool) :
    Nat → Word → Word → Word → Word → Word → List Word → Option (List Word)
  | 0, ansFwd, _, curCert, curTree, curΔS_lvl, curΔS_rest =>
      if curCert == [] && curTree == [] &&
          (decide (BinaryMachine.evaluate M.p_dec (pairPacket pkt ansFwd)
            (bmClock M.cd M.kd (pairPacket pkt ansFwd)) = some true) == expected) then
        some (curΔS_lvl :: curΔS_rest)
      else none
  | rem + 1, ansFwd, seenQB, curCert, curTree, curΔS_lvl, curΔS_rest =>
      match unpackPairProof curCert, unpackPairProof curTree with
      | some (qCert, tlCert), some (qTree, tlTree) =>
          match unpackPairProof qCert with
          | some (bWord, payC) =>
              if bWord == [true] then
                match unpackPairProof payC, unpackPairProof qTree with
                | some (w, subC), some (subT, padT) =>
                    let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                      (M.maxQueryLen pkt) pkt ansFwd
                    if padT == [] && checkSeenQB q true seenQB &&
                        decide (w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw) then
                      match subEval curΔS_rest (pairPacket q w) true subC subT with
                      | none => none
                      | some nextΔS_rest =>
                          evalCertTreeQueries M lvl subEval S_lvl pkt expected
                            rem (ansFwd ++ [true]) (pairPacket (pairPacket q [true]) seenQB)
                            tlCert tlTree curΔS_lvl nextΔS_rest
                    else none
                | _, _ => none
              else if bWord == [false] then
                let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                  (M.maxQueryLen pkt) pkt ansFwd
                if checkSeenQB q false seenQB then
                  match unpackPairProof qTree with
                  | some (negT, posSlot) =>
                      match evalNegList lvl.cw lvl.kw subEval q S_lvl payC negT curΔS_rest with
                      | none => none
                      | some midΔS_rest =>
                          if posSlot == [false] then
                            evalCertTreeQueries M lvl subEval S_lvl pkt expected
                              rem (ansFwd ++ [false]) (pairPacket (pairPacket q [false]) seenQB)
                              tlCert tlTree curΔS_lvl midΔS_rest
                          else
                            match unpackPairProof posSlot with
                            | some (tag, posPay) =>
                                if tag == [true] then
                                  match unpackPairProof posPay with
                                  | some (posW, posCT) =>
                                      match unpackPairProof posCT with
                                      | some (posC, posT) =>
                                          if posW.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw then
                                            match subEval midΔS_rest (pairPacket q posW) true posC posT with
                                            | none => none
                                            | some finΔS_rest =>
                                                evalCertTreeQueries M lvl subEval S_lvl pkt expected
                                                  rem (ansFwd ++ [false])
                                                  (pairPacket (pairPacket q [false]) seenQB)
                                                  tlCert tlTree
                                                  (pairPacket posW curΔS_lvl) finΔS_rest
                                          else none
                                      | none => none
                                  | none => none
                                else none
                            | none => none
                  | none => none
                else none
              else none
          | none => none
      | _, _ => none

/-- Pure certified-run and resolution-tree verifier for a `ClockedOracleMachine` `M` over tower
`tower`, consuming `cert` and `tree` and returning updated witness additions `ΔS`. -/
def evalCertTree (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) (M : ClockedOracleMachine) :
    (tower : List OUPTowerLevel) → List Word → List Word → Word → Bool → Word → Word →
      Option (List Word)
  | [], _, dSlist, pkt, expected, cert, tree =>
      if cert == [] && tree == [] then
        let O₀ : Word → Bool := fun q =>
          decide (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)
        if decide (M.eval O₀ pkt = some true) == expected then some dSlist else none
      else none
  | lvl :: rest, Slist, ΔSlist, pkt, expected, cert, tree =>
      match Slist, ΔSlist with
      | S_lvl :: S_rest, ΔS_lvl :: ΔS_rest =>
          evalCertTreeQueries M lvl
            (fun curΔS pktV expV cV tV =>
              evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV)
            S_lvl pkt expected (M.queryCount pkt) [] [] cert tree ΔS_lvl ΔS_rest
      | _, _ => none

/-- Appends all entries of an `encWordList` `d` onto `s`. -/
def appendEncWordList (d s : Word) : Word :=
  if hd : (unpackPairProof d).isSome then
    let pr := (unpackPairProof d).get hd
    have _hlt : pr.2.length < d.length := by
      have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨hd, rfl⟩)
      change d = pairPacket pr.1 pr.2 at heq
      rw [heq, pairPacket_length]; omega
    pairPacket pr.1 (appendEncWordList pr.2 s)
  else s
  termination_by d.length

/-- Computes per-level `S_lvl` size-cap polynomials `(cS, kS)` top-down for `tower`. -/
def towerSCapsList (cR kR : Nat) : Nat → Nat → Nat → Nat → List OUPTowerLevel →
    List (Nat × Nat)
  | _, _, _, _, [] => []
  | cQA, kQA, cB, kB, lvl :: rest =>
      let cW := lvl.cw * (cB + 1) ^ lvl.kw + 1
      let kW := kB * lvl.kw
      let cSubIn := 2 * cB + cW + 2
      let kSubIn := max kB kW
      let cQV := lvl.V.cQ * (cSubIn + 1) ^ lvl.V.kQ + 1
      let kQV := kSubIn * lvl.V.kQ
      let cBsub := lvl.V.cL * (cSubIn + 1) ^ lvl.V.kL + 1
      let kBsub := kSubIn * lvl.V.kL
      let cS := cR * cQA + 1
      let kS := kR + kQA
      let cQAnext := cQA * (cS + 1) * cQV + 1
      let kQAnext := kQA + kS + kQV
      (cS, kS) :: towerSCapsList cR kR cQAnext kQAnext cBsub kBsub rest

/-- Computes `(cCert, kCert, cTree, kTree)` polynomial bounds for `(M, tower)` given input
length bound `(cB, kB)` and per-level `S_lvl` caps `sCaps`. -/
def towerCertTreeBounds (M : ClockedOracleMachine) (cB kB : Nat) :
    List OUPTowerLevel → List (Nat × Nat) → Nat × Nat × Nat × Nat
  | [], _ => (1, 0, 1, 0)
  | lvl :: rest, sCaps =>
      let (cS, kS) := sCaps.headD (1, 0)
      let cQ := M.cQ * (cB + 1) ^ M.kQ + 1
      let kQ := kB * M.kQ
      let cBq := M.cL * (cB + 1) ^ M.kL + 1
      let kBq := kB * M.kL
      let cW := lvl.cw * (cBq + 1) ^ lvl.kw + 1
      let kW := kBq * lvl.kw
      let cSubIn := 2 * cBq + cW + 2
      let kSubIn := max kBq kW
      let (cCs, kCs, cTs, kTs) := towerCertTreeBounds lvl.V cSubIn kSubIn rest sCaps.tail
      let cQCert := 2 * cW + 2 * cCs + cS * (2 * cCs + 2) + 20
      let kQCert := max kW (kS + kCs)
      let cCert := cQ * (2 * cQCert + 2) + 4
      let kCert := kQ + kQCert
      let cPos := 2 * cW + 2 * cCs + 2 * cTs + 30
      let kPos := max kW (max kCs kTs)
      let cQTree := 2 * cTs + 2 * cS * (2 * cTs + 2) + 2 * cPos + 20
      let kQTree := max (kS + kTs) kPos
      let cTree := cQ * (2 * cQTree + 2) + 4
      let kTree := kQ + kQTree
      (cCert, kCert, cTree, kTree)

/-- Computes polynomial parameters `(cR, kR, cSlot, kSlot, cwOpt, kwOpt)` for `R_max(n)` rounds,
round slot length `SlotW(n)` (`≥ 2`), and total `OptP` advice length `cwOpt * (n + 1)^kwOpt`. -/
def towerOptParams (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel) :
    Nat × Nat × Nat × Nat × Nat × Nat :=
  let cBtop := M_top.cL + 1
  let kBtop := M_top.kL
  let cQtop := M_top.cQ + 1
  let kQtop := M_top.kQ
  let rec sumQBounds (cB kB : Nat) : List OUPTowerLevel → Nat × Nat
    | [] => (1, 0)
    | lvl :: rest =>
        let cW := lvl.cw * (cB + 1) ^ lvl.kw + 1
        let kW := kB * lvl.kw
        let cPkt := 2 * cB + cW + 2
        let kPkt := max kB kW
        let cBsub := lvl.V.cL * (cPkt + 1) ^ lvl.V.kL + 1
        let kBsub := kPkt * lvl.V.kL
        let (cSub, kSub) := sumQBounds cBsub kBsub rest
        (cB + 1 + cSub, max kB kSub)
  let (cSumB, kSumB) := sumQBounds cBtop kBtop tower
  let cR := cSumB + 2
  let kR := kSumB
  let sCaps := towerSCapsList cR kR (2 * cQtop) kQtop cBtop kBtop tower
  let (cCtop, kCtop, cTtop, kTtop) := towerCertTreeBounds M_top 1 1 tower sCaps
  let cSlot := 2 * (16 * (cCtop + cTtop + 10)) + 20
  let kSlot := max 1 (max kCtop kTtop)
  let cwOpt := cR * (cSlot + 1) + 2
  let kwOpt := kR + kSlot
  (cR, kR, cSlot, kSlot, cwOpt, kwOpt)

/-- Pure round-verification loop used by the `OptP` verifier `optVerifyTowerFn`. -/
def verifyTowerRounds (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel)
    (n slotW : Nat) : Nat → List Word → Word → Bool
  | 0, _, rem => rem == List.replicate rem.length false
  | r + 1, Slist, rem =>
      match rem with
      | [] => false
      | false :: rest => rest == List.replicate rest.length false
      | true :: rest =>
          if rest.length < slotW then false
          else
            let slotBody := rest.take slotW
            let remNext := rest.drop slotW
            match unpackPairProof slotBody with
            | none => false
            | some (payload, pad) =>
                if pad != List.replicate pad.length false then false
                else
                  match unpackPairProof payload with
                  | none => false
                  | some (x, p1) =>
                      if x.length != n then false
                      else
                        match unpackPairProof p1 with
                        | none => false
                        | some (cert1, p2) =>
                            match unpackPairProof p2 with
                            | none => false
                            | some (cert2, p3) =>
                                match unpackPairProof p3 with
                                | none => false
                                | some (tree1, tree2) =>
                                    let d0 := List.replicate tower.length []
                                    match evalCertTree p₀ ct₀ kt₀ M_top tower Slist d0
                                        x true cert1 tree1 with
                                    | none => false
                                    | some d1 =>
                                        match evalCertTree p₀ ct₀ kt₀ M_top tower Slist d1
                                            x false cert2 tree2 with
                                        | none => false
                                        | some d2 =>
                                            let Snext := List.zipWith appendEncWordList d2 Slist
                                            verifyTowerRounds p₀ ct₀ kt₀ M_top tower
                                              n slotW r Snext remNext

/-- Pure `OptP` verifier specification for `P^{prOUH}` (`TR26-352` Theorem 5.1). -/
def optVerifyTowerFn (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel) (z a : Word) : Bool :=
  let n := z.length
  let (cR, kR, cSlot, kSlot, cwOpt, kwOpt) := towerOptParams M_top tower
  if a.length != cwOpt * (n + 1) ^ kwOpt then false
  else
    let R := cR * (n + 1) ^ kR
    let slotW := cSlot * (n + 1) ^ kSlot
    verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW R (List.replicate tower.length []) a

/-- Extracts lower-level witnesses from negative sub-runs `(payC, negT)`. -/
def extractNegTrees (subExtract : List Word → Word → Word → Option (List Word)) :
    Word → Word → List Word → Option (List Word)
  | payC, negT, dRest =>
      if hP : (unpackPairProof payC).isSome then
        let prP := (unpackPairProof payC).get hP
        have _hlt : prP.2.length < payC.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨hP, rfl⟩)
          change payC = pairPacket prP.1 prP.2 at heq
          rw [heq, pairPacket_length]; omega
        match unpackPairProof negT with
        | some (nt, negT') =>
            match subExtract dRest prP.1 nt with
            | none => none
            | some nextRest => extractNegTrees subExtract prP.2 negT' nextRest
        | none => none
      else
        if payC == [] && negT == [] then some dRest else none
  termination_by payC => payC.length

/-- Iterates over query elements of `(curCert, curTree)`, calling `subExtract` on sub-runs. -/
def extractTreeList (subExtract : List Word → Word → Word → Option (List Word)) :
    Word → List Word → Word → Word → Option (List Word)
  | dLvl, dRest, curCert, curTree =>
      if hC : (unpackPairProof curCert).isSome then
        let prC := (unpackPairProof curCert).get hC
        have _hlt : prC.2.length < curCert.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨hC, rfl⟩)
          change curCert = pairPacket prC.1 prC.2 at heq
          rw [heq, pairPacket_length]; omega
        match unpackPairProof curTree, unpackPairProof prC.1 with
        | some (qTree, tlTree), some (bWord, payC) =>
            if bWord == [true] then
              match unpackPairProof payC, unpackPairProof qTree with
              | some (_, subC), some (subT, _) =>
                  match subExtract dRest subC subT with
                  | none => none
                  | some nextRest => extractTreeList subExtract dLvl nextRest prC.2 tlTree
              | _, _ => none
            else if bWord == [false] then
              match unpackPairProof qTree with
              | some (negT, posSlot) =>
                  match extractNegTrees subExtract payC negT dRest with
                  | none => none
                  | some midRest =>
                      if posSlot == [false] then
                        extractTreeList subExtract dLvl midRest prC.2 tlTree
                      else
                        match unpackPairProof posSlot with
                        | some (tag, posPay) =>
                            if tag == [true] then
                              match unpackPairProof posPay with
                              | some (posW, posCT) =>
                                  match unpackPairProof posCT with
                                  | some (posC, posT) =>
                                      match subExtract midRest posC posT with
                                      | none => none
                                      | some finRest =>
                                          extractTreeList subExtract (pairPacket posW dLvl)
                                            finRest prC.2 tlTree
                                  | none => none
                              | none => none
                            else none
                        | none => none
              | none => none
            else none
        | _, _ => none
      else
        if curCert == [] && curTree == [] then some (dLvl :: dRest) else none
  termination_by _ _ curCert _ => curCert.length

/-- Extracts all witnesses from a `(cert, tree)` pair at level `tower` without running `M` or
`sbBuildQuery`. -/
def extractTreeS : List OUPTowerLevel → List Word → Word → Word → Option (List Word)
  | [], dS, _, _ => some dS
  | _ :: rest, dS, curCert, curTree =>
      match dS with
      | [] => none
      | dLvl :: dRest =>
          extractTreeList (extractTreeS rest) dLvl dRest curCert curTree

/-- Extracts `S^{(R)}` across all active rounds of `OptP` advice `a`. -/
def extractRoundsS (tower : List OUPTowerLevel) (slotW : Nat) :
    Nat → List Word → Word → List Word
  | 0, Slist, _ => Slist
  | r + 1, Slist, rem =>
      match rem with
      | true :: rest =>
          if rest.length < slotW then Slist
          else
            let slotBody := rest.take slotW
            let remNext := rest.drop slotW
            match unpackPairProof slotBody with
            | none => Slist
            | some (payload, _) =>
                match unpackPairProof payload with
                | none => Slist
                | some (_, p1) =>
                    match unpackPairProof p1 with
                    | none => Slist
                    | some (cert1, p2) =>
                        match unpackPairProof p2 with
                        | none => Slist
                        | some (cert2, p3) =>
                            match unpackPairProof p3 with
                            | none => Slist
                            | some (tree1, tree2) =>
                                let d0 := List.replicate tower.length []
                                match extractTreeS tower d0 cert1 tree1 with
                                | none => Slist
                                | some d1 =>
                                    match extractTreeS tower d1 cert2 tree2 with
                                    | none => Slist
                                    | some d2 =>
                                        let Snext := List.zipWith appendEncWordList d2 Slist
                                        extractRoundsS tower slotW r Snext remNext
      | _ => Slist

/-- Pure `OptP` decider `D(pairPacket x a)` extracting `S^{(R)}` and running `M_top^{B_tower(S)}`. -/
def optDecideTowerFn (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel) (x a : Word) : Bool :=
  let n := x.length
  let (cR, kR, cSlot, kSlot, _, _) := towerOptParams M_top tower
  let R := cR * (n + 1) ^ kR
  let slotW := cSlot * (n + 1) ^ kSlot
  let Slist := extractRoundsS tower slotW R (List.replicate tower.length []) a
  decide (M_top.eval (evalBTower p₀ ct₀ kt₀ tower (encTowerS Slist)) x = some true)

/-! ### Pure Soundness of `optVerifyTowerFn` and `optDecideTowerFn` -/

/-- Decodes an `encWordList` back into a `List Word`. -/
def decWordList (cur : Word) : List Word :=
  if h : (unpackPairProof cur).isSome then
    let pr := (unpackPairProof cur).get h
    have _hlt : pr.2.length < cur.length := by
      have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨h, rfl⟩)
      change cur = pairPacket pr.1 pr.2 at heq
      rw [heq, pairPacket_length]; omega
    pr.1 :: decWordList pr.2
  else []
  termination_by cur.length

/-- `decWordList []` is empty. -/
theorem decWordList_nil : decWordList [] = [] := by
  rw [decWordList]
  have hnone : (unpackPairProof []).isSome = false := by simp [unpackPairProof, SATCertificate.parseUnary]
  simp [hnone]

/-- `decWordList` unpacks `pairPacket w tl` as `w :: decWordList tl`. -/
theorem decWordList_cons (w tl : Word) :
    decWordList (pairPacket w tl) = w :: decWordList tl := by
  rw [decWordList]
  have hsome : (unpackPairProof (pairPacket w tl)).isSome = true := by simp [unpackPairProof_pairProof]
  simp only [hsome, ↓reduceDIte]
  have hget : (unpackPairProof (pairPacket w tl)).get hsome = (w, tl) := by
    have := Option.eq_some_iff_get_eq.mp (unpackPairProof_pairProof w tl)
    rcases this with ⟨_, h⟩; exact h
  rw [hget]

/-- Left-inverse property `decWordList (encWordList ws) = ws`. -/
theorem decWordList_encWordList (ws : List Word) :
    decWordList (encWordList ws) = ws := by
  induction ws with
  | nil => exact decWordList_nil
  | cons w ws ih => simp [encWordList, decWordList_cons, ih]

/-- Base case for `appendEncWordList` when `d` does not unpack. -/
theorem appendEncWordList_of_none {d s : Word}
    (hnone : (unpackPairProof d).isSome = false) :
    appendEncWordList d s = s := by
  rw [appendEncWordList]
  simp [hnone]

/-- Base case for `decWordList` when `d` does not unpack. -/
theorem decWordList_of_none {d : Word}
    (hnone : (unpackPairProof d).isSome = false) :
    decWordList d = [] := by
  rw [decWordList]
  simp [hnone]

/-- Recursive unfolding equation for `appendEncWordList`. -/
theorem appendEncWordList_of_some {d hd tl s : Word}
    (hsome : unpackPairProof d = some (hd, tl)) :
    appendEncWordList d s = pairPacket hd (appendEncWordList tl s) := by
  rw [appendEncWordList]
  have his : (unpackPairProof d).isSome = true := by simp [hsome]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof d).get his = (hd, tl) := (Option.eq_some_iff_get_eq.mp hsome).2
  rw [hget]

/-- Recursive unfolding equation for `decWordList`. -/
theorem decWordList_of_some {d hd tl : Word}
    (hsome : unpackPairProof d = some (hd, tl)) :
    decWordList d = hd :: decWordList tl := by
  rw [decWordList]
  have his : (unpackPairProof d).isSome = true := by simp [hsome]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof d).get his = (hd, tl) := (Option.eq_some_iff_get_eq.mp hsome).2
  rw [hget]

/-- Base unfolding equation for `extractNegTrees` when `payC` does not unpack. -/
theorem extractNegTrees_of_none
    {subExt : List Word → Word → Word → Option (List Word)} {payC negT : Word}
    {dRest : List Word} (hnone : unpackPairProof payC = none) :
    extractNegTrees subExt payC negT dRest =
      (if payC == [] && negT == [] then some dRest else none) := by
  rw [extractNegTrees]
  have hnot : (unpackPairProof payC).isSome = false := by simp [hnone]
  simp [hnot]

/-- Step unfolding equation for `extractNegTrees` on `unpackPairProof payC = some (hd, tl)`. -/
theorem extractNegTrees_of_some
    {subExt : List Word → Word → Word → Option (List Word)} {payC hd tl negT : Word}
    {dRest : List Word} (hsome : unpackPairProof payC = some (hd, tl)) :
    extractNegTrees subExt payC negT dRest =
      (match unpackPairProof negT with
       | some (nt, negT') =>
           match subExt dRest hd nt with
           | none => none
           | some nextRest => extractNegTrees subExt tl negT' nextRest
       | none => none) := by
  rw [extractNegTrees]
  have his : (unpackPairProof payC).isSome = true := by simp [hsome]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof payC).get his = (hd, tl) := (Option.eq_some_iff_get_eq.mp hsome).2
  rw [hget]

/-- Base unfolding equation for `evalNegList` when `S_cur` does not unpack. -/
theorem evalNegList_of_none {cw kw : Nat}
    {subEval : List Word → Word → Bool → Word → Word → Option (List Word)}
    {q S_cur payC negT : Word} {curΔS : List Word}
    (hnone : unpackPairProof S_cur = none) :
    evalNegList cw kw subEval q S_cur payC negT curΔS =
      (if S_cur == [] && payC == [] && negT == [] then some curΔS else none) := by
  rw [evalNegList]
  have hnot : (unpackPairProof S_cur).isSome = false := by simp [hnone]
  simp [hnot]

/-- Step unfolding equation for `evalNegList` on `unpackPairProof S_cur = some (s, S_tl)`. -/
theorem evalNegList_of_some {cw kw : Nat}
    {subEval : List Word → Word → Bool → Word → Word → Option (List Word)}
    {q S_cur s S_tl payC negT : Word} {curΔS : List Word}
    (hsome : unpackPairProof S_cur = some (s, S_tl)) :
    evalNegList cw kw subEval q S_cur payC negT curΔS =
      (if s.length ≤ cw * (q.length + 1) ^ kw then
        match unpackPairProof payC, unpackPairProof negT with
        | some (nc, payC'), some (nt, negT') =>
            match subEval curΔS (pairPacket q s) false nc nt with
            | none => none
            | some nextΔS => evalNegList cw kw subEval q S_tl payC' negT' nextΔS
        | _, _ => none
      else evalNegList cw kw subEval q S_tl payC negT curΔS) := by
  rw [evalNegList]
  have his : (unpackPairProof S_cur).isSome = true := by simp [hsome]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof S_cur).get his = (s, S_tl) := (Option.eq_some_iff_get_eq.mp hsome).2
  rw [hget]

/-- Base unfolding equation for `extractTreeList` when `curCert` does not unpack. -/
theorem extractTreeList_of_none
    {subExt : List Word → Word → Word → Option (List Word)} {dLvl curCert curTree : Word}
    {dRest : List Word} (hnone : unpackPairProof curCert = none) :
    extractTreeList subExt dLvl dRest curCert curTree =
      (if curCert == [] && curTree == [] then some (dLvl :: dRest) else none) := by
  rw [extractTreeList]
  have hnot : (unpackPairProof curCert).isSome = false := by simp [hnone]
  simp [hnot]

/-- Step unfolding equation for `extractTreeList` on `unpackPairProof curCert = some (qC, tlC)`. -/
theorem extractTreeList_of_some
    {subExt : List Word → Word → Word → Option (List Word)}
    {dLvl curCert qC tlC curTree : Word} {dRest : List Word}
    (hsome : unpackPairProof curCert = some (qC, tlC)) :
    extractTreeList subExt dLvl dRest curCert curTree =
      (match unpackPairProof curTree, unpackPairProof qC with
       | some (qTree, tlTree), some (bWord, payC) =>
           if bWord == [true] then
             match unpackPairProof payC, unpackPairProof qTree with
             | some (_, subC), some (subT, _) =>
                 match subExt dRest subC subT with
                 | none => none
                 | some nextRest => extractTreeList subExt dLvl nextRest tlC tlTree
             | _, _ => none
           else if bWord == [false] then
             match unpackPairProof qTree with
             | some (negT, posSlot) =>
                 match extractNegTrees subExt payC negT dRest with
                 | none => none
                 | some midRest =>
                     if posSlot == [false] then
                       extractTreeList subExt dLvl midRest tlC tlTree
                     else
                       match unpackPairProof posSlot with
                       | some (tag, posPay) =>
                           if tag == [true] then
                             match unpackPairProof posPay with
                             | some (posW, posCT) =>
                                 match unpackPairProof posCT with
                                 | some (posC, posT) =>
                                     match subExt midRest posC posT with
                                     | none => none
                                     | some finRest =>
                                         extractTreeList subExt (pairPacket posW dLvl)
                                           finRest tlC tlTree
                                 | none => none
                             | none => none
                           else none
                       | none => none
             | none => none
           else none
       | _, _ => none) := by
  rw [extractTreeList]
  have his : (unpackPairProof curCert).isSome = true := by simp [hsome]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof curCert).get his = (qC, tlC) := (Option.eq_some_iff_get_eq.mp hsome).2
  rw [hget]

/-- `appendEncWordList` appends encoded word lists with bounded size. -/
theorem encWordList_decWordList_append (d s : Word) (ws : List Word)
    (hs : s = encWordList ws) :
    ∃ ws', appendEncWordList d s = encWordList ws' ∧
      (∀ w, w ∈ ws' ↔ w ∈ decWordList d ∨ w ∈ ws) ∧
      ws'.length ≤ (decWordList d).length + ws.length := by
  have hgen : ∀ (nLen : Nat) (d : Word), d.length ≤ nLen →
      ∃ ws', appendEncWordList d s = encWordList ws' ∧
        (∀ w, w ∈ ws' ↔ w ∈ decWordList d ∨ w ∈ ws) ∧
        ws'.length ≤ (decWordList d).length + ws.length := by
    intro nLen
    induction nLen with
    | zero =>
        intro d hd
        have hnil : d = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        have hnone : (unpackPairProof []).isSome = false := by
          simp [unpackPairProof, SATCertificate.parseUnary]
        rw [appendEncWordList_of_none hnone, decWordList_nil]
        exact ⟨ws, hs, by simp, by simp⟩
    | succ nLen ih =>
        intro d hd
        cases hup : unpackPairProof d with
        | none =>
            have hf : (unpackPairProof d).isSome = false := by simp [hup]
            rw [appendEncWordList_of_none hf, decWordList_of_none hf]
            exact ⟨ws, hs, by simp, by simp⟩
        | some pr =>
            rcases pr with ⟨hd', tl'⟩
            have heq := unpackPairProof_eq_pair' hup
            have htl_lt : tl'.length ≤ nLen := by rw [heq, pairPacket_length] at hd; omega
            obtain ⟨ws', hrec, hmem, hlen⟩ := ih tl' htl_lt
            rw [appendEncWordList_of_some hup, decWordList_of_some hup]
            refine ⟨hd' :: ws', ?_, fun w => ?_, ?_⟩
            · change pairPacket hd' (appendEncWordList tl' s) = pairPacket hd' (encWordList ws')
              rw [hrec]
            · simp only [List.mem_cons, hmem]; tauto
            · simp only [List.length_cons]; omega
  exact hgen d.length d (le_refl _)

private lemma evalNegList_extractNegTrees {cw kw : Nat}
    {subEval : List Word → Word → Bool → Word → Word → Option (List Word)}
    {subExt : List Word → Word → Word → Option (List Word)}
    (hsub : ∀ dS pktV expV cV tV res,
      subEval dS pktV expV cV tV = some res → subExt dS cV tV = some res) :
    ∀ (nLen : Nat) (q S_cur payC negT : Word) (curΔS res : List Word),
      S_cur.length ≤ nLen →
      evalNegList cw kw subEval q S_cur payC negT curΔS = some res →
      extractNegTrees subExt payC negT curΔS = some res := by
  intro nLen
  induction nLen with
  | zero =>
      intro q S_cur payC negT curΔS res hlen hev
      have hnil : S_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have hnone : unpackPairProof [] = none := by simp [unpackPairProof, SATCertificate.parseUnary]
      rw [evalNegList_of_none hnone] at hev
      simp only [Bool.and_eq_true, beq_iff_eq, true_and] at hev
      split_ifs at hev with hcond
      · rcases Option.some.inj hev with rfl
        have hP : unpackPairProof payC = none := by rw [hcond.1]; exact hnone
        rw [extractNegTrees_of_none hP]
        simp [hcond.1, hcond.2]
  | succ nLen ih =>
      intro q S_cur payC negT curΔS res hlen hev
      cases huS : unpackPairProof S_cur with
      | none =>
          rw [evalNegList_of_none huS] at hev
          simp only [Bool.and_eq_true, beq_iff_eq] at hev
          split_ifs at hev with hcond
          · rcases Option.some.inj hev with rfl
            have hP : unpackPairProof payC = none := by
              rw [hcond.1.2]; simp [unpackPairProof, SATCertificate.parseUnary]
            rw [extractNegTrees_of_none hP]
            simp [hcond.1.2, hcond.2]
      | some pS =>
          rcases pS with ⟨s, S_tl⟩
          have heqS := unpackPairProof_eq_pair' huS
          have htl_lt : S_tl.length ≤ nLen := by rw [heqS, pairPacket_length] at hlen; omega
          rw [evalNegList_of_some huS] at hev
          split_ifs at hev with hW
          · cases huP : unpackPairProof payC with
            | none => simp [huP] at hev
            | some pP =>
                rcases pP with ⟨nc, payC'⟩
                cases huT : unpackPairProof negT with
                | none => simp [huP, huT] at hev
                | some pT =>
                    rcases pT with ⟨nt, negT'⟩
                    rw [huP, huT] at hev
                    dsimp only at hev
                    cases hs : subEval curΔS (pairPacket q s) false nc nt with
                    | none => rw [hs] at hev; cases hev
                    | some nextΔS =>
                        rw [hs] at hev
                        dsimp only at hev
                        have hext1 := hsub _ _ _ _ _ _ hs
                        rw [extractNegTrees_of_some huP, huT]
                        dsimp only
                        rw [hext1]
                        dsimp only
                        exact ih q S_tl payC' negT' nextΔS res htl_lt hev
          · exact ih q S_tl payC negT curΔS res htl_lt hev

/-- `evalCertTree` agreement implies `extractTreeS` produces the same `ΔS` list. -/
theorem evalCertTree_extractTreeS (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine)
      (Slist dSlist : List Word) (pkt : Word) (expected : Bool) (cert tree : Word)
      (res : List Word),
      evalCertTree p₀ ct₀ kt₀ M tower Slist dSlist pkt expected cert tree = some res →
      extractTreeS tower dSlist cert tree = some res := by
  intro tower
  induction tower with
  | nil =>
      intro M Slist dSlist pkt expected cert tree res h
      simp only [evalCertTree, Bool.and_eq_true, beq_iff_eq] at h
      split_ifs at h with hct hev
      · rcases Option.some.inj h with rfl; rfl
  | cons lvl rest ih =>
      intro M Slist dSlist pkt expected cert tree res h
      cases Slist with
      | nil => simp [evalCertTree] at h
      | cons S_lvl S_rest =>
          cases dSlist with
          | nil => simp [evalCertTree] at h
          | cons dLvl dRest =>
              simp only [evalCertTree] at h
              simp only [extractTreeS]
              let subFn : List Word → Word → Bool → Word → Word → Option (List Word) :=
                fun curΔS pktV expV cV tV =>
                  evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV
              have hq : ∀ (rem : Nat) (ansFwd seenQB curCert curTree curΔS_lvl : Word)
                  (curΔS_rest : List Word),
                  evalCertTreeQueries M lvl subFn S_lvl pkt expected
                    rem ansFwd seenQB curCert curTree curΔS_lvl curΔS_rest = some res →
                  extractTreeList (extractTreeS rest) curΔS_lvl curΔS_rest curCert curTree =
                    some res := by
                intro rem
                induction rem with
                | zero =>
                    intro ansFwd _seenQB curCert curTree curΔS_lvl curΔS_rest hev
                    dsimp only [evalCertTreeQueries] at hev
                    simp only [Bool.and_eq_true, beq_iff_eq] at hev
                    split_ifs at hev with hcond
                    · rcases Option.some.inj hev with rfl
                      have hC : unpackPairProof curCert = none := by
                        rw [hcond.1.1]; simp [unpackPairProof, SATCertificate.parseUnary]
                      rw [extractTreeList_of_none hC]
                      simp [hcond.1.1, hcond.1.2]
                | succ rem ihq =>
                    intro ansFwd seenQB curCert curTree curΔS_lvl curΔS_rest hev
                    dsimp only [evalCertTreeQueries] at hev
                    cases huC : unpackPairProof curCert with
                    | none => rw [huC] at hev; cases hev
                    | some pC =>
                        rcases pC with ⟨qCert, tlCert⟩
                        cases huT : unpackPairProof curTree with
                        | none => rw [huC, huT] at hev; cases hev
                        | some pT =>
                            rcases pT with ⟨qTree, tlTree⟩
                            rw [huC, huT] at hev
                            dsimp only at hev
                            cases huQ : unpackPairProof qCert with
                            | none => rw [huQ] at hev; cases hev
                            | some pQ =>
                                rcases pQ with ⟨bWord, payC⟩
                                rw [huQ] at hev
                                dsimp only at hev
                                rw [extractTreeList_of_some huC, huT, huQ]
                                dsimp only
                                split_ifs at hev with hb1 hb2
                                · simp only [hb1, ↓reduceIte]
                                  cases huPay : unpackPairProof payC with
                                  | none => rw [huPay] at hev; cases hev
                                  | some pPay =>
                                      rcases pPay with ⟨w, subC⟩
                                      cases huQT : unpackPairProof qTree with
                                      | none => rw [huPay, huQT] at hev; cases hev
                                      | some pQT =>
                                          rcases pQT with ⟨subT, padT⟩
                                          dsimp only
                                          rw [huPay, huQT] at hev
                                          dsimp only at hev
                                          split_ifs at hev with hcond
                                          · cases hs : subFn curΔS_rest (pairPacket
                                                (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                  (M.maxQueryLen pkt) pkt ansFwd) w)
                                                true subC subT with
                                            | none => rw [hs] at hev; cases hev
                                            | some nextR =>
                                                rw [hs] at hev
                                                dsimp only at hev
                                                rw [ih lvl.V S_rest curΔS_rest _ true subC subT
                                                  nextR hs]
                                                dsimp only
                                                exact ihq _ _ tlCert tlTree curΔS_lvl nextR hev
                                · simp only [hb1, ↓reduceIte, hb2, Bool.false_eq_true]
                                  cases huQT : unpackPairProof qTree with
                                  | none => rw [huQT] at hev; cases hev
                                  | some pQT =>
                                      rcases pQT with ⟨negT, posSlot⟩
                                      dsimp only
                                      rw [huQT] at hev
                                      dsimp only at hev
                                      cases hneg : evalNegList lvl.cw lvl.kw subFn
                                          (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                            (M.maxQueryLen pkt) pkt ansFwd)
                                          S_lvl payC negT curΔS_rest with
                                      | none => rw [hneg] at hev; cases hev
                                      | some midR =>
                                          rw [hneg] at hev
                                          dsimp only at hev
                                          have hext_neg := evalNegList_extractNegTrees
                                            (fun dS pktV expV cV tV r hs =>
                                              ih lvl.V S_rest dS pktV expV cV tV r hs)
                                            S_lvl.length _ S_lvl payC negT curΔS_rest midR
                                            (le_refl _) hneg
                                          rw [hext_neg]
                                          dsimp only
                                          split_ifs at hev with hpos
                                          · simp only [hpos, ↓reduceIte]
                                            exact ihq _ _ tlCert tlTree curΔS_lvl midR hev
                                          · simp only [hpos, ↓reduceIte, Bool.false_eq_true]
                                            cases huPos : unpackPairProof posSlot with
                                            | none => rw [huPos] at hev; cases hev
                                            | some pPos =>
                                                rcases pPos with ⟨tag, posPay⟩
                                                dsimp only
                                                rw [huPos] at hev
                                                dsimp only at hev
                                                split_ifs at hev with htag
                                                · simp only [htag, ↓reduceIte]
                                                  cases huPay : unpackPairProof posPay with
                                                  | none => rw [huPay] at hev; cases hev
                                                  | some pPW =>
                                                      rcases pPW with ⟨posW, posCT⟩
                                                      rw [huPay] at hev
                                                      dsimp only at hev
                                                      cases huCT : unpackPairProof posCT with
                                                      | none => rw [huCT] at hev; cases hev
                                                      | some pCT =>
                                                          rcases pCT with ⟨posC, posT⟩
                                                          dsimp only
                                                          rw [huCT] at hev
                                                          dsimp only at hev
                                                          split_ifs at hev with hWok
                                                          · cases hs : subFn midR (pairPacket _ posW)
                                                                true posC posT with
                                                            | none => rw [hs] at hev; cases hev
                                                            | some finR =>
                                                                rw [hs] at hev
                                                                dsimp only at hev
                                                                rw [huCT]
                                                                dsimp only
                                                                rw [ih lvl.V S_rest midR _ true
                                                                  posC posT finR hs]
                                                                dsimp only
                                                                exact ihq _ _ tlCert tlTree _ finR hev
              exact hq (M.queryCount pkt) [] [] cert tree dLvl dRest h

/-- Valid `verifyTowerRounds` runs guarantee `extractRoundsS` succeeds. -/
theorem verifyTowerRounds_extract (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel) (n slotW : Nat) :
    ∀ (R : Nat) (Slist : List Word) (rem : Word),
      verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW R Slist rem = true →
      ∃ Sfin,
        extractRoundsS tower slotW R Slist rem = Sfin ∧
        verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW R Slist rem = true := by
  intro R
  induction R with
  | zero =>
      intro Slist rem hv
      exact ⟨Slist, rfl, hv⟩
  | succ r ih =>
      intro Slist rem hv
      cases rem with
      | nil => simp [verifyTowerRounds] at hv
      | cons b rest =>
          cases b with
          | false => exact ⟨Slist, rfl, hv⟩
          | true =>
              simp only [verifyTowerRounds] at hv
              split_ifs at hv with hlen
              · cases huB : unpackPairProof (rest.take slotW) with
                | none => rw [huB] at hv; cases hv
                | some pB =>
                    rcases pB with ⟨payload, pad⟩
                    rw [huB] at hv
                    dsimp only at hv
                    split_ifs at hv with hpad
                    · cases huP : unpackPairProof payload with
                      | none => rw [huP] at hv; cases hv
                      | some pX =>
                          rcases pX with ⟨x, p1⟩
                          rw [huP] at hv
                          dsimp only at hv
                          split_ifs at hv with hxn
                          · cases hu1 : unpackPairProof p1 with
                            | none => rw [hu1] at hv; cases hv
                            | some pC1 =>
                                rcases pC1 with ⟨cert1, p2⟩
                                rw [hu1] at hv
                                dsimp only at hv
                                cases hu2 : unpackPairProof p2 with
                                | none => rw [hu2] at hv; cases hv
                                | some pC2 =>
                                    rcases pC2 with ⟨cert2, p3⟩
                                    rw [hu2] at hv
                                    dsimp only at hv
                                    cases hu3 : unpackPairProof p3 with
                                    | none => rw [hu3] at hv; cases hv
                                    | some pT =>
                                        rcases pT with ⟨tree1, tree2⟩
                                        rw [hu3] at hv
                                        dsimp only at hv
                                        cases he1 : evalCertTree p₀ ct₀ kt₀ M_top tower Slist
                                            (List.replicate tower.length []) x true cert1 tree1 with
                                        | none => rw [he1] at hv; cases hv
                                        | some d1 =>
                                            rw [he1] at hv
                                            dsimp only at hv
                                            cases he2 : evalCertTree p₀ ct₀ kt₀ M_top tower Slist d1
                                                x false cert2 tree2 with
                                            | none => rw [he2] at hv; cases hv
                                            | some d2 =>
                                                rw [he2] at hv
                                                dsimp only at hv
                                                obtain ⟨Sfin, hex, hrec⟩ :=
                                                  ih (List.zipWith appendEncWordList d2 Slist)
                                                    (rest.drop slotW) hv
                                                refine ⟨Sfin, ?_, ?_⟩
                                                · simp only [extractRoundsS, show ¬ rest.length < slotW by omega,
                                                    ↓reduceIte, huB, huP, hu1, hu2, hu3]
                                                  rw [evalCertTree_extractTreeS _ _ _ _ _ _ _ _ _ _ _ _ he1]
                                                  dsimp only
                                                  rw [evalCertTree_extractTreeS _ _ _ _ _ _ _ _ _ _ _ _ he2]
                                                  exact hex
                                                · simp only [verifyTowerRounds,
                                                    show ¬ rest.length < slotW by omega, ↓reduceIte, huB,
                                                    hpad, Bool.false_eq_true, ↓reduceIte, huP, hxn, hu1,
                                                    hu2, hu3, he1, he2]
                                                  exact hrec

/-- An all-false suffix passes `verifyTowerRounds`. -/
theorem verifyTowerRounds_allFalse (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel) (n slotW R : Nat)
    (Slist : List Word) (L : Nat) (hL : R = 0 ∨ 1 ≤ L) :
    verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW R Slist (List.replicate L false) = true := by
  cases R with
  | zero => simp [verifyTowerRounds]
  | succ r =>
      have h1 : 1 ≤ L := by rcases hL with h | h; omega; exact h
      cases L with
      | zero => omega
      | succ l => simp [verifyTowerRounds, List.replicate_succ]

open Classical in
/-- Canonical `S`-independent consistent oracle `A_i` for a `prOUH` tower (`TR26-352` §5):
`A_{i+1}(q) = true` iff there exists a bounded witness `w` accepted by `V_{i+1}^{A_i}(q, w)`. -/
noncomputable def canonOracle (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    List OUPTowerLevel → Word → Bool
  | [], q => decide (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)
  | lvl :: rest, q =>
      decide (∃ w : Word, w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw ∧
        lvl.V.eval (canonOracle p₀ ct₀ kt₀ rest) (pairPacket q w) = some true)

/-- `canonOracle` satisfies `PromiseValid` for every `OUPTowerSpec`. -/
theorem canonOracle_promiseValid (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (O_yes O_no : Word → Bool),
      OUPTowerSpec tower p₀ ct₀ kt₀ O_yes O_no →
      PromiseValid O_yes O_no (canonOracle p₀ ct₀ kt₀ tower) := by
  intro tower
  induction tower with
  | nil =>
      intro O_yes O_no ⟨_, hp₀⟩ q
      refine ⟨fun hy => by simp [canonOracle, (hp₀ q).1 hy],
              fun hn => by simp [canonOracle, (hp₀ q).2 hn]⟩
  | cons lvl rest ih =>
      intro O_yes O_no ⟨_, A_yes, A_no, hsub, wn, hwn⟩ q
      have hPV := ih A_yes A_no hsub
      constructor
      · intro hq
        have ⟨hacc, _⟩ := (hwn q.length).2 q rfl (canonOracle p₀ ct₀ kt₀ rest) hPV |>.1 hq
        simp only [canonOracle, decide_eq_true_eq]
        exact ⟨wn q.length, (hwn q.length).1, hacc⟩
      · intro hq
        simp only [canonOracle, decide_eq_false_iff_not, not_exists, not_and]
        intro w hw
        have hrej := (hwn q.length).2 q rfl (canonOracle p₀ ct₀ kt₀ rest) hPV |>.2 hq w hw
        rw [hrej]; decide

/-- Canonical family of oracles `[O_k, ..., O_0]` satisfies positive and `S_i`-negative witness
soundness for `buildCertOfSoundOracle`. -/
def SoundOracleFamily (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    (tower : List OUPTowerLevel) → List Word → (Word → Bool) → Prop
  | [], _, O =>
      O = fun q => decide (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)
  | lvl :: rest, Slist, O =>
      match Slist with
      | [] => False
      | S_lvl :: S_rest =>
          ∃ O_sub : Word → Bool,
            SoundOracleFamily p₀ ct₀ kt₀ rest S_rest O_sub ∧
            (∀ q, O q = true → ∃ w : Word, w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw ∧
              lvl.V.eval O_sub (pairPacket q w) = some true) ∧
            (∀ q, O q = false → ∀ s ∈ decWordList S_lvl,
              s.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw →
              lvl.V.eval O_sub (pairPacket q s) ≠ some true)

/-- `canonOracle` satisfies `SoundOracleFamily` for every `Slist`. -/
theorem canonOracle_sound (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (Slist : List Word),
      Slist.length = tower.length →
      SoundOracleFamily p₀ ct₀ kt₀ tower Slist (canonOracle p₀ ct₀ kt₀ tower) := by
  intro tower
  induction tower with
  | nil => intro Slist _; rfl
  | cons lvl rest ih =>
      intro Slist hlen
      cases Slist with
      | nil => simp at hlen
      | cons S_lvl S_rest =>
          refine ⟨canonOracle p₀ ct₀ kt₀ rest, ih S_rest (by simpa using hlen), ?_, ?_⟩
          · intro q hq
            simp only [canonOracle, decide_eq_true_eq] at hq
            exact hq
          · intro q hq s _ hs_len hacc
            simp only [canonOracle, decide_eq_false_iff_not, not_exists, not_and] at hq
            exact hq s hs_len hacc

/-- `evalBTower` satisfies `SoundOracleFamily` on valid encoded witness lists. -/
theorem evalBTower_sound (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (Slist : List Word),
      Slist.length = tower.length →
      (∀ s ∈ Slist, ∃ ws, s = encWordList ws) →
      SoundOracleFamily p₀ ct₀ kt₀ tower Slist
        (evalBTower p₀ ct₀ kt₀ tower (encTowerS Slist)) := by
  intro tower
  induction tower with
  | nil => intro Slist _ _; rfl
  | cons lvl rest ih =>
      intro Slist hlen hws
      cases Slist with
      | nil => simp at hlen
      | cons S_lvl S_rest =>
          have hsub_ws : ∀ s ∈ S_rest, ∃ ws, s = encWordList ws := fun s hs =>
            hws s (List.mem_cons_of_mem _ hs)
          refine ⟨evalBTower p₀ ct₀ kt₀ rest (encTowerS S_rest),
            ih S_rest (by simpa using hlen) hsub_ws, ?_, ?_⟩
          · intro q hq
            simp only [evalBTower, encTowerS, unpackPairProof_pairProof] at hq
            obtain ⟨ws, hSws⟩ := hws S_lvl (List.mem_cons_self)
            rw [hSws, evalBTower_check_encWordList, List.any_eq_true] at hq
            rcases hq with ⟨w, _, hw⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
            exact ⟨w, hw.1, hw.2⟩
          · intro q hq s hs_mem hs_len hacc
            simp only [evalBTower, encTowerS, unpackPairProof_pairProof] at hq
            obtain ⟨ws, hSws⟩ := hws S_lvl (List.mem_cons_self)
            rw [hSws, decWordList_encWordList] at hs_mem
            rw [hSws, evalBTower_check_encWordList] at hq
            have hnot : (ws.any fun w =>
                decide (w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw) &&
                decide (lvl.V.eval (evalBTower p₀ ct₀ kt₀ rest (encTowerS S_rest))
                  (pairPacket q w) = some true)) = false := hq
            rw [Bool.eq_false_iff] at hnot
            apply hnot
            rw [List.any_eq_true]
            exact ⟨s, hs_mem, by simp [hs_len, hacc]⟩

/-- Builds trivial trees `[negT_0, ...]` for a list of negative certs `payC`. -/
def trivialNegList (subTree : Word → Word) (payC : Word) : Word :=
  if hP : (unpackPairProof payC).isSome then
    let prP := (unpackPairProof payC).get hP
    have _hlt : prP.2.length < payC.length := by
      have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨hP, rfl⟩)
      change payC = pairPacket prP.1 prP.2 at heq
      rw [heq, pairPacket_length]; omega
    pairPacket (subTree prP.1) (trivialNegList subTree prP.2)
  else []
termination_by payC.length

/-- Builds a valid trivial resolution tree (`hasPos = false` everywhere) for a certificate `cert`. -/
def trivialTreeOfCert : List OUPTowerLevel → Word → Word
  | [], _ => []
  | lvl :: rest, curCert =>
      if hC : (unpackPairProof curCert).isSome then
        let prC := (unpackPairProof curCert).get hC
        have _hlt : prC.2.length < curCert.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨hC, rfl⟩)
          change curCert = pairPacket prC.1 prC.2 at heq
          rw [heq, pairPacket_length]; omega
        let qTree := match unpackPairProof prC.1 with
          | some (bWord, payC) =>
              if bWord == [true] then
                match unpackPairProof payC with
                | some (_, subC) => pairPacket (trivialTreeOfCert rest subC) []
                | none => []
              else
                pairPacket (trivialNegList (trivialTreeOfCert rest) payC) [false]
          | none => []
        pairPacket qTree (trivialTreeOfCert (lvl :: rest) prC.2)
      else []
termination_by tower curCert => (tower.length, curCert.length)

/-- Base case for `trivialNegList` when `payC` does not unpack. -/
theorem trivialNegList_of_none {subTree : Word → Word} {payC : Word}
    (hnone : unpackPairProof payC = none) :
    trivialNegList subTree payC = [] := by
  rw [trivialNegList]; simp [hnone]

/-- Step equation for `trivialNegList` on `unpackPairProof payC = some (hd, tl)`. -/
theorem trivialNegList_of_some {subTree : Word → Word} {payC hd tl : Word}
    (hsome : unpackPairProof payC = some (hd, tl)) :
    trivialNegList subTree payC = pairPacket (subTree hd) (trivialNegList subTree tl) := by
  rw [trivialNegList]
  have his : (unpackPairProof payC).isSome = true := by simp [hsome]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof payC).get his = (hd, tl) := (Option.eq_some_iff_get_eq.mp hsome).2
  rw [hget]

/-- Base case for `trivialTreeOfCert` when `curCert` does not unpack. -/
theorem trivialTreeOfCert_of_none {lvl : OUPTowerLevel} {rest : List OUPTowerLevel}
    {curCert : Word} (hnone : unpackPairProof curCert = none) :
    trivialTreeOfCert (lvl :: rest) curCert = [] := by
  rw [trivialTreeOfCert]; simp [hnone]

/-- Step equation for `trivialTreeOfCert` on `unpackPairProof curCert = some (qC, tlC)`. -/
theorem trivialTreeOfCert_of_some {lvl : OUPTowerLevel} {rest : List OUPTowerLevel}
    {curCert qC tlC : Word} (hsome : unpackPairProof curCert = some (qC, tlC)) :
    trivialTreeOfCert (lvl :: rest) curCert =
      pairPacket (match unpackPairProof qC with
        | some (bWord, payC) =>
            if bWord == [true] then
              match unpackPairProof payC with
              | some (_, subC) => pairPacket (trivialTreeOfCert rest subC) []
              | none => []
            else pairPacket (trivialNegList (trivialTreeOfCert rest) payC) [false]
        | none => []) (trivialTreeOfCert (lvl :: rest) tlC) := by
  rw [trivialTreeOfCert]
  have his : (unpackPairProof curCert).isSome = true := by simp [hsome]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof curCert).get his = (qC, tlC) := (Option.eq_some_iff_get_eq.mp hsome).2
  rw [hget]

private def SeenQBOfOracle (O : Word → Bool) : Word → Prop
  | seenQB =>
      if h : (unpackPairProof seenQB).isSome then
        let pr := (unpackPairProof seenQB).get h
        have _hlt : pr.2.length < seenQB.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨h, rfl⟩)
          change seenQB = pairPacket pr.1 pr.2 at heq
          rw [heq, pairPacket_length]; omega
        match unpackPairProof pr.1 with
        | some (q', bW) => bW = [O q'] ∧ SeenQBOfOracle O pr.2
        | none => False
      else seenQB = []
termination_by seenQB => seenQB.length

private lemma seenQBOfOracle_nil (O : Word → Bool) : SeenQBOfOracle O [] := by
  rw [SeenQBOfOracle]
  have hnone : (unpackPairProof []).isSome = false := by
    simp [unpackPairProof, SATCertificate.parseUnary]
  simp [hnone]

private lemma seenQBOfOracle_cons {O : Word → Bool} {q seen : Word}
    (h : SeenQBOfOracle O seen) :
    SeenQBOfOracle O (pairPacket (pairPacket q [O q]) seen) := by
  rw [SeenQBOfOracle]
  have hsome := unpackPairProof_pairProof (pairPacket q [O q]) seen
  have his : (unpackPairProof (pairPacket (pairPacket q [O q]) seen)).isSome = true := by
    simp [hsome]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof (pairPacket (pairPacket q [O q]) seen)).get his =
      (pairPacket q [O q], seen) := (Option.eq_some_iff_get_eq.mp hsome).2
  rw [hget, unpackPairProof_pairProof]
  exact ⟨rfl, h⟩

private lemma checkSeenQB_of_oracle {O : Word → Bool} (q : Word) :
    ∀ (nLen : Nat) (seen : Word), seen.length ≤ nLen →
      SeenQBOfOracle O seen → checkSeenQB q (O q) seen = true := by
  intro nLen
  induction nLen with
  | zero =>
      intro seen hlen hs
      have hnil : seen = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [checkSeenQB_of_none (by simp [unpackPairProof, SATCertificate.parseUnary])]
      rfl
  | succ nLen ih =>
      intro seen hlen hs
      cases hu : unpackPairProof seen with
      | none =>
          rw [SeenQBOfOracle] at hs
          have hf : (unpackPairProof seen).isSome = false := by simp [hu]
          simp only [hf, Bool.false_eq_true, ↓reduceDIte] at hs
          subst hs
          rw [checkSeenQB_of_none hu]; rfl
      | some p =>
          rcases p with ⟨hd, tl⟩
          have htl_lt : tl.length < seen.length := by
            have heq := unpackPairProof_eq_pair' hu
            change seen = pairPacket hd tl at heq
            rw [heq, pairPacket_length]; omega
          rw [SeenQBOfOracle] at hs
          have his : (unpackPairProof seen).isSome = true := by simp [hu]
          have hget : (unpackPairProof seen).get his = (hd, tl) :=
            (Option.eq_some_iff_get_eq.mp hu).2
          simp only [his, ↓reduceDIte, hget] at hs
          cases huhd : unpackPairProof hd with
          | none => rw [huhd] at hs; exact False.elim hs
          | some p2 =>
              rcases p2 with ⟨q', bW⟩
              rw [huhd] at hs
              rcases hs with ⟨rfl, htl⟩
              rw [checkSeenQB_of_some hu, huhd]
              dsimp only
              have hrec := ih tl (by omega) htl
              rw [hrec, Bool.and_true]
              by_cases hq : q' = q
              · subst hq; simp
              · simp [hq]

/-- Witness-tree completeness: any `SoundOracleFamily` yields a valid `evalCertTree` certificate. -/
theorem evalCertTree_of_soundOracle (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine) (Slist dSlist : List Word)
      (O : Word → Bool) (pkt : Word),
      Slist.length = tower.length →
      dSlist.length = tower.length →
      (∀ s ∈ Slist, ∃ ws, s = encWordList ws) →
      SoundOracleFamily p₀ ct₀ kt₀ tower Slist O →
      ∃ cert : Word,
        evalCertTree p₀ ct₀ kt₀ M tower Slist dSlist pkt (decide (M.eval O pkt = some true))
          cert (trivialTreeOfCert tower cert) = some dSlist := by
  intro tower
  induction tower with
  | nil =>
      intro M Slist dSlist O pkt _ hd _ hSnd
      simp only [SoundOracleFamily] at hSnd
      subst hSnd
      refine ⟨[], ?_⟩
      simp [evalCertTree, trivialTreeOfCert]
  | cons lvl rest ih =>
      intro M Slist dSlist O pkt hSlen hDlen hws hSnd
      cases Slist with
      | nil => simp at hSlen
      | cons S_lvl S_rest =>
          cases dSlist with
          | nil => simp at hDlen
          | cons dLvl dRest =>
              simp only [SoundOracleFamily] at hSnd
              rcases hSnd with ⟨O_sub, hSnd_sub, hPos, hNeg⟩
              have hSrest_len : S_rest.length = rest.length := by simpa using hSlen
              have hDrest_len : dRest.length = rest.length := by simpa using hDlen
              have hws_rest : ∀ s ∈ S_rest, ∃ ws, s = encWordList ws := fun s hs =>
                hws s (List.mem_cons_of_mem _ hs)
              obtain ⟨ws_lvl, hSlvl_ws⟩ := hws S_lvl List.mem_cons_self
              let Q := M.queryCount pkt
              let Lq := M.maxQueryLen pkt
              let ansTotal := bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq Lq O pkt Q
              have hsteps : ∀ (r : Nat) (seenQB : Word), r ≤ Q → SeenQBOfOracle O seenQB →
                  ∃ certTail : Word,
                    evalCertTreeQueries M lvl
                      (fun curΔS pktV expV cV tV =>
                        evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV)
                      S_lvl pkt (decide (M.eval O pkt = some true)) (Q - r)
                      (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq Lq O pkt r) seenQB
                      certTail (trivialTreeOfCert (lvl :: rest) certTail) dLvl dRest =
                      some (dLvl :: dRest) := by
                intro r seenQB hr hseen
                have hrem : ∀ (k : Nat) (r : Nat) (seenQB : Word), k = Q - r → r ≤ Q →
                    SeenQBOfOracle O seenQB →
                    ∃ certTail : Word,
                      evalCertTreeQueries M lvl
                        (fun curΔS pktV expV cV tV =>
                          evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV)
                        S_lvl pkt (decide (M.eval O pkt = some true)) k
                        (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq Lq O pkt (Q - k)) seenQB
                        certTail (trivialTreeOfCert (lvl :: rest) certTail) dLvl dRest =
                        some (dLvl :: dRest) := by
                  intro k
                  induction k with
                  | zero =>
                      intro r seenQB hk _ _
                      have hrQ : Q - 0 = Q := Nat.sub_zero Q
                      have hnone : unpackPairProof [] = none := by
                        simp [unpackPairProof, SATCertificate.parseUnary]
                      have htriv : trivialTreeOfCert (lvl :: rest) [] = [] :=
                        trivialTreeOfCert_of_none hnone
                      refine ⟨[], ?_⟩
                      rw [htriv]
                      dsimp only [evalCertTreeQueries]
                      have hev : decide (BinaryMachine.evaluate M.p_dec (pairPacket pkt ansTotal)
                          (bmClock M.cd M.kd (pairPacket pkt ansTotal)) = some true) =
                          decide (M.eval O pkt = some true) := by
                        unfold ClockedOracleMachine.eval bmOracleEval
                          ClockedOracleMachine.queryCount ClockedOracleMachine.maxQueryLen
                        rfl
                      rw [hrQ, hev]
                      simp
                  | succ k ihk =>
                      intro r seenQB hk hr_le hseen_cur
                      have hr_eq : Q - (k + 1) = r := by omega
                      have hr_lt : r < Q := by omega
                      let ansR := bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq Lq O pkt r
                      let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq Lq pkt ansR
                      have hans_succ :
                          bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq Lq O pkt (r + 1) =
                            ansR ++ [O q] := by
                        simp [bmOracleAnswers, ansR, q]
                      obtain ⟨certTail, hrec⟩ := ihk (r + 1) (pairPacket (pairPacket q [O q]) seenQB)
                        (by omega) (by omega) (seenQBOfOracle_cons hseen_cur)
                      have hr1_eq : Q - k = r + 1 := by omega
                      rw [hr1_eq] at hrec
                      have hchk : checkSeenQB q (O q) seenQB = true :=
                        checkSeenQB_of_oracle q seenQB.length seenQB (le_refl _) hseen_cur
                      cases hOq : O q with
                      | true =>
                          obtain ⟨w, hw_len, hw_acc⟩ := hPos q hOq
                          obtain ⟨subC, hsubC⟩ := ih lvl.V S_rest dRest O_sub (pairPacket q w)
                            hSrest_len hDrest_len hws_rest hSnd_sub
                          have hdecT : decide (lvl.V.eval O_sub (pairPacket q w) = some true) = true :=
                            decide_eq_true hw_acc
                          rw [hdecT] at hsubC
                          let qC := pairPacket [true] (pairPacket w subC)
                          refine ⟨pairPacket qC certTail, ?_⟩
                          rw [hr_eq]
                          dsimp only [evalCertTreeQueries]
                          rw [trivialTreeOfCert_of_some (unpackPairProof_pairProof qC certTail)]
                          dsimp only [qC]
                          simp only [unpackPairProof_pairProof, beq_self_eq_true, ↓reduceIte]
                          have hw_dec : decide (w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw) = true :=
                            decide_eq_true hw_len
                          rw [hOq] at hchk
                          simp only [Lq, q, ansR] at hchk hw_dec ⊢
                          simp only [hchk, hw_dec, Bool.true_and, ↓reduceIte]
                          rw [hsubC]
                          simpa [hans_succ, hOq] using hrec
                      | false =>
                          have hnegBuild : ∀ (ws : List Word),
                              (∀ s ∈ ws, s.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw →
                                lvl.V.eval O_sub (pairPacket q s) ≠ some true) →
                              ∃ payC : Word,
                                evalNegList lvl.cw lvl.kw
                                  (fun curΔS pktV expV cV tV =>
                                    evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV)
                                  q (encWordList ws) payC
                                  (trivialNegList (trivialTreeOfCert rest) payC) dRest = some dRest := by
                            intro ws hws_f
                            induction ws with
                            | nil =>
                                have hnone : unpackPairProof [] = none := by
                                  simp [unpackPairProof, SATCertificate.parseUnary]
                                refine ⟨[], ?_⟩
                                simp [encWordList, trivialNegList_of_none hnone,
                                  evalNegList_of_none hnone]
                            | cons s ss ihs =>
                                obtain ⟨payTl, hpayTl⟩ := ihs (fun s' hs' =>
                                  hws_f s' (List.mem_cons_of_mem _ hs'))
                                by_cases hs_len : s.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw
                                · have hs_rej := hws_f s List.mem_cons_self hs_len
                                  obtain ⟨nc, hnc⟩ := ih lvl.V S_rest dRest O_sub (pairPacket q s)
                                    hSrest_len hDrest_len hws_rest hSnd_sub
                                  have hdecF : decide (lvl.V.eval O_sub (pairPacket q s) = some true) =
                                      false := decide_eq_false hs_rej
                                  rw [hdecF] at hnc
                                  refine ⟨pairPacket nc payTl, ?_⟩
                                  rw [trivialNegList_of_some (unpackPairProof_pairProof nc payTl)]
                                  rw [evalNegList_of_some (encWordList_unpack_cons s ss)]
                                  simp only [hs_len, ↓reduceIte, unpackPairProof_pairProof, hnc]
                                  exact hpayTl
                                · refine ⟨payTl, ?_⟩
                                  rw [evalNegList_of_some (encWordList_unpack_cons s ss)]
                                  simp only [hs_len, ↓reduceIte]
                                  exact hpayTl
                          obtain ⟨payC, hpayC⟩ := hnegBuild ws_lvl (fun s hs hsl =>
                            hNeg q hOq s (by rw [hSlvl_ws, decWordList_encWordList]; exact hs) hsl)
                          let qC := pairPacket [false] payC
                          refine ⟨pairPacket qC certTail, ?_⟩
                          rw [hr_eq]
                          dsimp only [evalCertTreeQueries]
                          rw [trivialTreeOfCert_of_some (unpackPairProof_pairProof qC certTail)]
                          dsimp only [qC]
                          rw [hOq] at hchk
                          simp only [Lq, q, ansR] at hchk ⊢
                          simp only [unpackPairProof_pairProof,
                            show ([false] == [true]) = false from rfl,
                            show ([false] == [false]) = true from rfl,
                            Bool.false_eq_true, ↓reduceIte, hchk]
                          rw [← hSlvl_ws] at hpayC
                          simp only [Lq, q, ansR] at hpayC
                          rw [hpayC]
                          simpa [hans_succ, hOq] using hrec
                obtain ⟨c, hc⟩ := hrem (Q - r) r seenQB rfl hr hseen
                rw [Nat.sub_sub_self hr] at hc
                exact ⟨c, hc⟩
              obtain ⟨cert, hcert⟩ := hsteps 0 [] (Nat.zero_le _) (seenQBOfOracle_nil O)
              rw [Nat.sub_zero] at hcert
              refine ⟨cert, ?_⟩
              simpa [evalCertTree, Q, bmOracleAnswers] using hcert

/-- Checks `NegQueriesResolved` across every rejecting sub-run in `evalNegList`. -/
def NegListResolved (cw kw : Nat) (subRes : Word → Word → Word → Prop) (q : Word) :
    Word → Word → Word → Prop
  | S_cur, payC, negT =>
      if hS : (unpackPairProof S_cur).isSome then
        let prS := (unpackPairProof S_cur).get hS
        have _hlt : prS.2.length < S_cur.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨hS, rfl⟩)
          change S_cur = pairPacket prS.1 prS.2 at heq
          rw [heq, pairPacket_length]; omega
        if prS.1.length ≤ cw * (q.length + 1) ^ kw then
          match unpackPairProof payC, unpackPairProof negT with
          | some (nc, payC'), some (nt, negT') =>
              subRes (pairPacket q prS.1) nc nt ∧
              NegListResolved cw kw subRes q prS.2 payC' negT'
          | _, _ => False
        else NegListResolved cw kw subRes q prS.2 payC negT
      else True
termination_by S_cur => S_cur.length

/-- Stepwise helper checking `NegQueriesResolved` across `remSteps` queries. -/
def NegQueriesResolvedSteps (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) (M : ClockedOracleMachine)
    (lvl : OUPTowerLevel) (rest : List OUPTowerLevel)
    (subRes : Word → Word → Word → Prop)
    (S_lvl : Word) (S_rest : List Word) (pkt : Word) :
    Nat → Word → Word → Word → Prop
  | 0, _, _, _ => True
  | rem + 1, ansFwd, curCert, curTree =>
      match unpackPairProof curCert, unpackPairProof curTree with
      | some (qCert, tlCert), some (qTree, tlTree) =>
          match unpackPairProof qCert with
          | some (bWord, payC) =>
              if bWord == [true] then
                match unpackPairProof payC, unpackPairProof qTree with
                | some (w, subC), some (subT, _) =>
                    let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                      (M.maxQueryLen pkt) pkt ansFwd
                    subRes (pairPacket q w) subC subT ∧
                    NegQueriesResolvedSteps p₀ ct₀ kt₀ M lvl rest subRes S_lvl S_rest pkt rem
                      (ansFwd ++ [true]) tlCert tlTree
                | _, _ => False
              else if bWord == [false] then
                let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                  (M.maxQueryLen pkt) pkt ansFwd
                match unpackPairProof qTree with
                | some (negT, posSlot) =>
                    NegListResolved lvl.cw lvl.kw subRes q S_lvl payC negT ∧
                    (if posSlot == [false] then
                       ¬ ∃ (posW posC : Word),
                         posW.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw ∧
                         evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest (List.replicate rest.length [])
                           (pairPacket q posW) true posC (trivialTreeOfCert rest posC) =
                           some (List.replicate rest.length [])
                     else
                       match unpackPairProof posSlot with
                       | some (_, posPay) =>
                           match unpackPairProof posPay with
                           | some (posW, posCT) =>
                               match unpackPairProof posCT with
                               | some (posC, posT) =>
                                   subRes (pairPacket q posW) posC posT
                               | none => False
                           | none => False
                       | none => False) ∧
                    NegQueriesResolvedSteps p₀ ct₀ kt₀ M lvl rest subRes S_lvl S_rest pkt rem
                      (ansFwd ++ [false]) tlCert tlTree
                | none => False
              else False
          | none => False
      | _, _ => False

/-- Predicate asserting that every negative query in a valid `(cert, tree)` run has no unrecorded
positive certificate w.r.t. `Slist`. -/
def NegQueriesResolved (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) (M : ClockedOracleMachine) :
    (tower : List OUPTowerLevel) → List Word → Word → Word → Word → Prop
  | [], _, _, _, _ => True
  | lvl :: rest, Slist, pkt, cert, tree =>
      match Slist with
      | [] => False
      | S_lvl :: S_rest =>
          NegQueriesResolvedSteps p₀ ct₀ kt₀ M lvl rest
            (fun pktV cV tV => NegQueriesResolved p₀ ct₀ kt₀ lvl.V rest S_rest pktV cV tV)
            S_lvl S_rest pkt (M.queryCount pkt) [] cert tree

/-- Polynomial composition upper bound. -/
theorem poly_bound_comp {n cB kB cM kM len : Nat}
    (h : len ≤ cB * (n + 1) ^ kB) :
    cM * (len + 1) ^ kM ≤ (cM * (cB + 1) ^ kM + 1) * (n + 1) ^ (kB * kM) := by
  have h1 : len + 1 ≤ (cB + 1) * (n + 1) ^ kB := by
    have hpow : 1 ≤ (n + 1) ^ kB := Nat.one_le_pow kB (n + 1) (Nat.succ_pos n)
    have hadd : (cB + 1) * (n + 1) ^ kB = cB * (n + 1) ^ kB + (n + 1) ^ kB := by ring
    omega
  have h2 : (len + 1) ^ kM ≤ ((cB + 1) * (n + 1) ^ kB) ^ kM := Nat.pow_le_pow_left h1 kM
  rw [Nat.mul_pow, ← Nat.pow_mul] at h2
  have h3 : cM * (len + 1) ^ kM ≤ cM * (cB + 1) ^ kM * (n + 1) ^ (kB * kM) := by
    calc cM * (len + 1) ^ kM ≤ cM * ((cB + 1) ^ kM * (n + 1) ^ (kB * kM)) :=
          Nat.mul_le_mul_left cM h2
      _ = cM * (cB + 1) ^ kM * (n + 1) ^ (kB * kM) := by ring
  have hpow : 1 ≤ (n + 1) ^ (kB * kM) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  calc cM * (len + 1) ^ kM ≤ cM * (cB + 1) ^ kM * (n + 1) ^ (kB * kM) := h3
    _ ≤ (cM * (cB + 1) ^ kM + 1) * (n + 1) ^ (kB * kM) := by
        rw [Nat.add_mul, Nat.one_mul]; omega

/-- Equal-length prefix preservation of strict `wordLexLt`. -/
theorem wordLexLt_append_eq_len : ∀ (a b u v : Word),
    a.length = b.length → wordLexLt a b = true → wordLexLt (a ++ u) (b ++ v) = true
  | [], [], _, _, _, h => by simp [wordLexLt] at h
  | x :: xs, y :: ys, u, v, hlen, h => by
      cases x <;> cases y
      · simp only [wordLexLt, List.cons_append] at h ⊢
        exact wordLexLt_append_eq_len xs ys u v (by simpa using hlen) h
      · simp [wordLexLt]
      · simp [wordLexLt] at h
      · simp only [wordLexLt, List.cons_append] at h ⊢
        exact wordLexLt_append_eq_len xs ys u v (by simpa using hlen) h

/-- Monotonicity of `decWordList` membership across `evalNegList`. -/
theorem evalNegList_mono_dS {cw kw : Nat}
    {subFn : List Word → Word → Bool → Word → Word → Option (List Word)}
    (hsub : ∀ dS pktV expV cV tV dS',
      subFn dS pktV expV cV tV = some dS' →
      dS'.length = dS.length ∧
      ∀ j, j < dS.length → ∀ w ∈ decWordList (dS.getD j []), w ∈ decWordList (dS'.getD j [])) :
    ∀ (nLen : Nat) (q S_cur payC negT : Word) (curΔS res : List Word),
      S_cur.length ≤ nLen →
      evalNegList cw kw subFn q S_cur payC negT curΔS = some res →
      res.length = curΔS.length ∧
      ∀ j, j < curΔS.length →
        ∀ w ∈ decWordList (curΔS.getD j []), w ∈ decWordList (res.getD j []) := by
  intro nLen
  induction nLen with
  | zero =>
      intro q S_cur payC negT curΔS res hlen hev
      have hnil : S_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [evalNegList_of_none (by simp [unpackPairProof, SATCertificate.parseUnary])] at hev
      split_ifs at hev with hcond
      rcases Option.some.inj hev with rfl
      exact ⟨rfl, fun _ _ _ hw => hw⟩
  | succ nLen ih =>
      intro q S_cur payC negT curΔS res hlen hev
      cases huS : unpackPairProof S_cur with
      | none =>
          rw [evalNegList_of_none (by simp [huS])] at hev
          split_ifs at hev with hcond
          rcases Option.some.inj hev with rfl
          exact ⟨rfl, fun _ _ _ hw => hw⟩
      | some pS =>
          rcases pS with ⟨s, S_tl⟩
          have htl_lt : S_tl.length < S_cur.length := by
            have heq := unpackPairProof_eq_pair' huS
            change S_cur = pairPacket s S_tl at heq
            rw [heq, pairPacket_length]; omega
          rw [evalNegList_of_some huS] at hev
          split_ifs at hev with hsl
          · cases huP : unpackPairProof payC with
            | none => rw [huP] at hev; cases hev
            | some pP =>
                rcases pP with ⟨nc, payC'⟩
                cases huN : unpackPairProof negT with
                | none => rw [huP, huN] at hev; cases hev
                | some pN =>
                    rcases pN with ⟨nt, negT'⟩
                    rw [huP, huN] at hev
                    dsimp only at hev
                    cases hs : subFn curΔS (pairPacket q s) false nc nt with
                    | none => rw [hs] at hev; cases hev
                    | some nextΔS =>
                        rw [hs] at hev
                        obtain ⟨h1l, h1m⟩ := hsub curΔS _ false nc nt nextΔS hs
                        obtain ⟨h2l, h2m⟩ := ih q S_tl payC' negT' nextΔS res (by omega) hev
                        refine ⟨by omega, fun j hj w hw => h2m j (by omega) w (h1m j hj w hw)⟩
          · exact ih q S_tl payC negT curΔS res (by omega) hev

/-- Monotonicity of `decWordList` membership across `evalCertTreeQueries`. -/
theorem evalCertTreeQueries_mono_dS (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    {subEval : List Word → Word → Bool → Word → Word → Option (List Word)}
    (hsub : ∀ dS pktV expV cV tV dS',
      subEval dS pktV expV cV tV = some dS' →
      dS'.length = dS.length ∧
      ∀ j, j < dS.length → ∀ w ∈ decWordList (dS.getD j []), w ∈ decWordList (dS'.getD j []))
    (S_lvl pkt : Word) (expected : Bool) :
    ∀ (rem : Nat) (ansFwd seenQB curCert curTree curΔS_lvl : Word)
      (curΔS_rest res : List Word),
      evalCertTreeQueries M lvl subEval S_lvl pkt expected rem ansFwd seenQB curCert curTree
        curΔS_lvl curΔS_rest = some res →
      res.length = curΔS_rest.length + 1 ∧
      (∀ w ∈ decWordList curΔS_lvl, w ∈ decWordList (res.getD 0 [])) ∧
      (∀ j, j < curΔS_rest.length →
        ∀ w ∈ decWordList (curΔS_rest.getD j []), w ∈ decWordList (res.getD (j + 1) [])) := by
  intro rem
  induction rem with
  | zero =>
      intro ansFwd _ curCert curTree curΔS_lvl curΔS_rest res hev
      dsimp only [evalCertTreeQueries] at hev
      split_ifs at hev
      rcases Option.some.inj hev with rfl
      refine ⟨by simp, fun _ hw => hw, fun j hj w hw => by simpa using hw⟩
  | succ rem ihq =>
      intro ansFwd seenQB curCert curTree curΔS_lvl curΔS_rest res hev
      dsimp only [evalCertTreeQueries] at hev
      cases huC : unpackPairProof curCert with
      | none => rw [huC] at hev; cases hev
      | some pC =>
          rcases pC with ⟨qCert, tlCert⟩
          cases huT : unpackPairProof curTree with
          | none => rw [huC, huT] at hev; cases hev
          | some pT =>
              rcases pT with ⟨qTree, tlTree⟩
              rw [huC, huT] at hev
              dsimp only at hev
              cases huQ : unpackPairProof qCert with
              | none => rw [huQ] at hev; cases hev
              | some pQ =>
                  rcases pQ with ⟨bWord, payC⟩
                  rw [huQ] at hev
                  dsimp only at hev
                  split_ifs at hev with hb1 hb2 hseen
                  · cases huP : unpackPairProof payC with
                    | none => rw [huP] at hev; cases hev
                    | some pPay =>
                        rcases pPay with ⟨w, subC⟩
                        cases huQT : unpackPairProof qTree with
                        | none => rw [huP, huQT] at hev; cases hev
                        | some pQT =>
                            rcases pQT with ⟨subT, padT⟩
                            rw [huP, huQT] at hev
                            dsimp only at hev
                            split_ifs at hev
                            cases hs : subEval curΔS_rest (pairPacket _ w) true subC subT with
                            | none => rw [hs] at hev; cases hev
                            | some nextΔS =>
                                rw [hs] at hev
                                obtain ⟨h1l, h1m⟩ := hsub curΔS_rest _ true subC subT nextΔS hs
                                obtain ⟨h2l, h2h, h2t⟩ :=
                                  ihq _ _ tlCert tlTree curΔS_lvl nextΔS res hev
                                refine ⟨by omega, h2h, fun j hj w' hw' =>
                                  h2t j (by omega) w' (h1m j hj w' hw')⟩
                  · cases huQT : unpackPairProof qTree with
                    | none => rw [huQT] at hev; cases hev
                    | some pQT =>
                        rcases pQT with ⟨negT, posSlot⟩
                        rw [huQT] at hev
                        dsimp only at hev
                        cases hn : evalNegList lvl.cw lvl.kw subEval _ S_lvl payC negT
                            curΔS_rest with
                        | none => rw [hn] at hev; cases hev
                        | some midΔS =>
                            rw [hn] at hev
                            dsimp only at hev
                            obtain ⟨h1l, h1m⟩ := evalNegList_mono_dS hsub S_lvl.length _ S_lvl
                              payC negT curΔS_rest midΔS (le_refl _) hn
                            split_ifs at hev with hpos
                            · obtain ⟨h2l, h2h, h2t⟩ :=
                                ihq _ _ tlCert tlTree curΔS_lvl midΔS res hev
                              refine ⟨by omega, h2h, fun j hj w' hw' =>
                                h2t j (by omega) w' (h1m j hj w' hw')⟩
                            · cases huPos : unpackPairProof posSlot with
                              | none => rw [huPos] at hev; cases hev
                              | some pPos =>
                                  rcases pPos with ⟨tag, posPay⟩
                                  rw [huPos] at hev
                                  dsimp only at hev
                                  split_ifs at hev
                                  cases huPP : unpackPairProof posPay with
                                  | none => rw [huPP] at hev; cases hev
                                  | some pPP =>
                                      rcases pPP with ⟨posW, posCT⟩
                                      rw [huPP] at hev
                                      dsimp only at hev
                                      cases huCT : unpackPairProof posCT with
                                      | none => rw [huCT] at hev; cases hev
                                      | some pCT =>
                                          rcases pCT with ⟨posC, posT⟩
                                          rw [huCT] at hev
                                          dsimp only at hev
                                          split_ifs at hev
                                          cases hs2 : subEval midΔS (pairPacket _ posW) true
                                              posC posT with
                                          | none => rw [hs2] at hev; cases hev
                                          | some finΔS =>
                                              rw [hs2] at hev
                                              obtain ⟨h2l, h2m⟩ := hsub midΔS _ true posC posT
                                                finΔS hs2
                                              obtain ⟨h3l, h3h, h3t⟩ := ihq _ _ tlCert tlTree
                                                (pairPacket posW curΔS_lvl) finΔS res hev
                                              refine ⟨by omega, ?_, ?_⟩
                                              · intro w' hw'
                                                apply h3h
                                                rw [decWordList_cons]
                                                exact List.mem_cons_of_mem _ hw'
                                              · intro j hj w' hw'
                                                exact h3t j (by omega) w'
                                                  (h2m j (by omega) w' (h1m j hj w' hw'))

/-- Monotonicity of `decWordList` membership across `evalCertTree` outputs. -/
theorem evalCertTree_mono_dS (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine)
      (Slist dSlist : List Word) (pkt : Word) (expected : Bool) (cert tree : Word)
      (res : List Word),
      evalCertTree p₀ ct₀ kt₀ M tower Slist dSlist pkt expected cert tree = some res →
      res.length = dSlist.length ∧
      ∀ j, j < dSlist.length →
        ∀ w ∈ decWordList (dSlist.getD j []), w ∈ decWordList (res.getD j []) := by
  intro tower
  induction tower with
  | nil =>
      intro M Slist dSlist pkt expected cert tree res h
      simp only [evalCertTree] at h
      split_ifs at h
      rcases Option.some.inj h with rfl
      exact ⟨rfl, fun _ _ _ hw => hw⟩
  | cons lvl rest ih =>
      intro M Slist dSlist pkt expected cert tree res h
      cases Slist with
      | nil => simp [evalCertTree] at h
      | cons S_lvl S_rest =>
          cases dSlist with
          | nil => simp [evalCertTree] at h
          | cons dLvl dRest =>
              simp only [evalCertTree] at h
              obtain ⟨hl, hh, ht⟩ := evalCertTreeQueries_mono_dS M lvl
                (fun dS pktV expV cV tV dS' => ih lvl.V S_rest dS pktV expV cV tV dS')
                S_lvl pkt expected (M.queryCount pkt) [] [] cert tree dLvl dRest res h
              refine ⟨by simpa using hl, fun j hj w hw => ?_⟩
              cases j with
              | zero => exact hh w (by simpa using hw)
              | succ j => exact ht j (by simpa using hj) w (by simpa using hw)

/-- Polynomial per-round addition cap `(cQA_j, kQA_j)` at each tower level `j`. -/
def towerRoundAddCaps (cQA kQA cB kB cR kR : Nat) :
    List OUPTowerLevel → List (Nat × Nat)
  | [] => []
  | lvl :: rest =>
      let cW := lvl.cw * (cB + 1) ^ lvl.kw + 1
      let kW := kB * lvl.kw
      let cSubIn := 2 * cB + cW + 2
      let kSubIn := max kB kW
      let cQV := lvl.V.cQ * (cSubIn + 1) ^ lvl.V.kQ + 1
      let kQV := kSubIn * lvl.V.kQ
      let cBsub := lvl.V.cL * (cSubIn + 1) ^ lvl.V.kL + 1
      let kBsub := kSubIn * lvl.V.kL
      let cS := cR * cQA + 1
      let kS := kR + kQA
      let cQAnext := cQA * (cS + 1) * cQV + 1
      let kQAnext := kQA + kS + kQV
      (cQA, kQA) :: towerRoundAddCaps cQAnext kQAnext cBsub kBsub cR kR rest

/-- Relates `towerSCapsList` to `towerRoundAddCaps`. -/
theorem towerSCapsList_eq_map (cR kR cQA kQA cB kB : Nat) :
    ∀ tower : List OUPTowerLevel,
      towerSCapsList cR kR cQA kQA cB kB tower =
        (towerRoundAddCaps cQA kQA cB kB cR kR tower).map
          (fun p => (cR * p.1 + 1, kR + p.2)) := by
  intro tower
  induction tower generalizing cQA kQA cB kB with
  | nil => rfl
  | cons lvl rest ih =>
      simp only [towerSCapsList, towerRoundAddCaps, List.map_cons, ih]

/-- Predicate asserting that every list element `S_j` has `decWordList S_j` bounded by `sCaps[j]`. -/
def SCapsBounded (n : Nat) (sCaps : List (Nat × Nat)) (Slist : List Word) : Prop :=
  List.Forall₂ (fun cap S => (decWordList S).length ≤ cap.1 * (n + 1) ^ cap.2) sCaps Slist

/-- Linearized single-call witness-addition bound across tower levels. -/
def evalDeltaCap (n cB kB : Nat) : List (Nat × Nat) → List OUPTowerLevel → Nat → List Nat
  | _, [], _ => []
  | sCaps, lvl :: rest, qM =>
      let (cS, kS) := sCaps.headD (1, 0)
      let cW := lvl.cw * (cB + 1) ^ lvl.kw + 1
      let kW := kB * lvl.kw
      let cSubIn := 2 * cB + cW + 2
      let kSubIn := max kB kW
      let cQV := lvl.V.cQ * (cSubIn + 1) ^ lvl.V.kQ + 1
      let kQV := kSubIn * lvl.V.kQ
      let cBsub := lvl.V.cL * (cSubIn + 1) ^ lvl.V.kL + 1
      let kBsub := kSubIn * lvl.V.kL
      let qSub := qM * ((cS + 1) * (n + 1) ^ kS) * (cQV * (n + 1) ^ kQV)
      qM :: evalDeltaCap n cBsub kBsub sCaps.tail rest qSub

/-- Length preservation of `evalDeltaCap`. -/
theorem evalDeltaCap_length (n cB kB : Nat) :
    ∀ (sCaps : List (Nat × Nat)) (tower : List OUPTowerLevel) (qM : Nat),
      (evalDeltaCap n cB kB sCaps tower qM).length = tower.length := by
  intro sCaps tower
  induction tower generalizing cB kB sCaps with
  | nil => intro _; rfl
  | cons lvl rest ih => intro qM; simp [evalDeltaCap, ih]

/-- Additivity of `evalDeltaCap` in the query budget `qM`. -/
theorem evalDeltaCap_add (n cB kB : Nat) :
    ∀ (sCaps : List (Nat × Nat)) (tower : List OUPTowerLevel) (q1 q2 : Nat),
      evalDeltaCap n cB kB sCaps tower (q1 + q2) =
        List.zipWith (· + ·)
          (evalDeltaCap n cB kB sCaps tower q1)
          (evalDeltaCap n cB kB sCaps tower q2) := by
  intro sCaps tower
  induction tower generalizing cB kB sCaps with
  | nil => intro _ _; rfl
  | cons lvl rest ih =>
      intro q1 q2
      simp only [evalDeltaCap, List.zipWith_cons_cons]
      have hadd : ∀ A B : Nat, (q1 + q2) * A * B = q1 * A * B + q2 * A * B := fun A B => by ring
      rw [hadd, ih]

/-- Monotonicity of `evalDeltaCap` in the query budget `qM`. -/
theorem evalDeltaCap_mono (n cB kB : Nat) :
    ∀ (sCaps : List (Nat × Nat)) (tower : List OUPTowerLevel) {q1 q2 : Nat},
      q1 ≤ q2 →
      List.Forall₂ (· ≤ ·)
        (evalDeltaCap n cB kB sCaps tower q1)
        (evalDeltaCap n cB kB sCaps tower q2) := by
  intro sCaps tower
  induction tower generalizing cB kB sCaps with
  | nil => intro _ _ _; exact List.Forall₂.nil
  | cons lvl rest ih =>
      intro q1 q2 hq
      refine List.Forall₂.cons hq (ih _ _ _ ?_)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq)

/-- Transitivity lifting `List.Forall₂ (· ≤ ·)` into `List.Forall₂ R`. -/
theorem forall₂_le_trans {α : Type*} {R : Nat → α → Prop} {l₁ l₂ : List Nat} {l₃ : List α}
    (hf : ∀ a b c, a ≤ b → R b c → R a c)
    (h1 : List.Forall₂ (· ≤ ·) l₁ l₂) (h2 : List.Forall₂ R l₂ l₃) :
    List.Forall₂ R l₁ l₃ := by
  induction h1 generalizing l₃ with
  | nil => cases h2; exact List.Forall₂.nil
  | cons hab htl ih =>
      cases h2 with
      | cons hbc h2tl => exact List.Forall₂.cons (hf _ _ _ hab hbc) (ih h2tl)

/-- Single-round addition cap is bounded by `towerRoundAddCaps`. -/
theorem evalDeltaCap_le_roundCaps (n cR kR cQA kQA cB kB : Nat) :
    ∀ tower : List OUPTowerLevel,
      List.Forall₂ (fun cap roundCap => cap ≤ roundCap.1 * (n + 1) ^ roundCap.2)
        (evalDeltaCap n cB kB (towerSCapsList cR kR cQA kQA cB kB tower) tower
          (cQA * (n + 1) ^ kQA))
        (towerRoundAddCaps cQA kQA cB kB cR kR tower) := by
  intro tower
  induction tower generalizing cQA kQA cB kB with
  | nil => exact List.Forall₂.nil
  | cons lvl rest ih =>
      simp only [evalDeltaCap, towerSCapsList, towerRoundAddCaps, List.headD_cons, List.tail_cons]
      refine List.Forall₂.cons (le_refl _) ?_
      refine forall₂_le_trans (fun a b c hab hbc => le_trans hab hbc)
        (evalDeltaCap_mono _ _ _ _ _ ?_) (ih _ _ _ _)
      · have hmul : cQA * (n + 1) ^ kQA * ((cR * cQA + 1 + 1) * (n + 1) ^ (kR + kQA)) *
            ((lvl.V.cQ * ((2 * cB + (lvl.cw * (cB + 1) ^ lvl.kw + 1) + 2 + 1) ^ lvl.V.kQ) + 1) *
              (n + 1) ^ (max kB (kB * lvl.kw) * lvl.V.kQ)) =
            cQA * (cR * cQA + 1 + 1) *
              (lvl.V.cQ * ((2 * cB + (lvl.cw * (cB + 1) ^ lvl.kw + 1) + 2 + 1) ^ lvl.V.kQ) + 1) *
              (n + 1) ^ (kQA + (kR + kQA) + max kB (kB * lvl.kw) * lvl.V.kQ) := by
          rw [Nat.pow_add, Nat.pow_add]; ring
        rw [hmul]
        have h1 : 1 ≤ (n + 1) ^ (kQA + (kR + kQA) + max kB (kB * lvl.kw) * lvl.V.kQ) :=
          Nat.one_le_pow _ _ (Nat.succ_pos n)
        rw [Nat.add_mul, Nat.one_mul]; omega

/-- `evalDeltaCap` at zero query budget is all zeros. -/
theorem evalDeltaCap_zero (n cB kB : Nat) :
    ∀ (sCaps : List (Nat × Nat)) (tower : List OUPTowerLevel),
      evalDeltaCap n cB kB sCaps tower 0 = List.replicate tower.length 0 := by
  intro sCaps tower
  induction tower generalizing cB kB sCaps with
  | nil => rfl
  | cons lvl rest ih =>
      simp only [evalDeltaCap, Nat.zero_mul, List.length_cons, List.replicate_succ, ih]

/-- Reflexivity of `List.Forall₂` zip-additive bounds. -/
theorem forall₂_zip_refl {α : Type*} (l : List α) (f : α → Nat) :
    List.Forall₂ (fun p c => f p.2 ≤ f p.1 + c) (List.zip l l) (List.replicate l.length 0) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a tl ih =>
      simp only [List.zip_cons_cons, List.length_cons, List.replicate_succ]
      exact List.Forall₂.cons (by dsimp only; omega) ih

/-- Transitivity of `List.Forall₂` zip-additive bounds under pointwise sum. -/
theorem forall₂_zip_trans_add {α : Type*} (f : α → Nat) :
    ∀ {l₁ l₂ l₃ : List α} {c₁ c₂ : List Nat},
      l₁.length = l₂.length → l₂.length = l₃.length →
      List.Forall₂ (fun p c => f p.2 ≤ f p.1 + c) (List.zip l₁ l₂) c₁ →
      List.Forall₂ (fun p c => f p.2 ≤ f p.1 + c) (List.zip l₂ l₃) c₂ →
      List.Forall₂ (fun p c => f p.2 ≤ f p.1 + c) (List.zip l₁ l₃) (List.zipWith (· + ·) c₁ c₂) := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ l₃ c₁ c₂ h12 h23 ha hb
      cases c₁ <;> cases c₂ <;> cases l₂ <;> cases l₃ <;> simp at *
  | cons a₁ t₁ ih =>
      intro l₂ l₃ c₁ c₂ h12 h23 ha hb
      cases l₂ with
      | nil => simp at h12
      | cons a₂ t₂ =>
          cases l₃ with
          | nil => simp at h23
          | cons a₃ t₃ =>
              cases ha with
              | cons ha₁ ha_tl =>
                  cases hb with
                  | cons hb₁ hb_tl =>
                      simp only [List.zip_cons_cons, List.zipWith_cons_cons] at *
                      exact List.Forall₂.cons (by dsimp only at ha₁ hb₁ ⊢; omega)
                        (ih (by simpa using h12) (by simpa using h23) ha_tl hb_tl)

/-- Monotonicity of `List.Forall₂` zip-additive bounds in the cap vector. -/
theorem forall₂_zip_mono {α : Type*} (f : α → Nat) :
    ∀ {l₁ l₂ : List α} {c₁ c₂ : List Nat},
      List.Forall₂ (fun p c => f p.2 ≤ f p.1 + c) (List.zip l₁ l₂) c₁ →
      List.Forall₂ (· ≤ ·) c₁ c₂ →
      List.Forall₂ (fun p c => f p.2 ≤ f p.1 + c) (List.zip l₁ l₂) c₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ c₁ c₂ h hle
      cases c₁ <;> cases c₂ <;> cases h <;> cases hle; exact List.Forall₂.nil
  | cons a₁ t₁ ih =>
      intro l₂ c₁ c₂ h hle
      cases l₂ with
      | nil =>
          simp only [List.zip_nil_right] at h
          cases h; cases hle; exact List.Forall₂.nil
      | cons a₂ t₂ =>
          cases h with
          | cons hx htl =>
              cases hle with
              | cons hxy hle_tl =>
                  simp only [List.zip_cons_cons] at hx ⊢
                  exact List.Forall₂.cons (by dsimp only at hx ⊢; omega) (ih htl hle_tl)

open Classical in
/-- Dependent tower witness family `(G_yes_j, G_no_j, wn_j)` extracted from `OUPTowerSpec`. -/
inductive TowerSpecFamily :
    List OUPTowerLevel → BinaryMachine.Program → Nat → Nat →
    (Word → Bool) → (Word → Bool) → List (Nat → Word) → Prop
  | nil (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) (O_yes O_no : Word → Bool) :
      (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) →
      (∀ q : Word,
        (O_yes q = true → BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true) ∧
        (O_no q = true → BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some false)) →
      TowerSpecFamily [] p₀ ct₀ kt₀ O_yes O_no []
  | cons (lvl : OUPTowerLevel) (rest : List OUPTowerLevel)
      (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
      (G_yes G_no O_yes O_no : Word → Bool) (wn : Nat → Word) (wns : List (Nat → Word)) :
      (∀ q : Word, ¬ (G_yes q = true ∧ G_no q = true)) →
      TowerSpecFamily rest p₀ ct₀ kt₀ O_yes O_no wns →
      (∀ n : Nat, (wn n).length ≤ lvl.cw * (n + 1) ^ lvl.kw ∧
        ∀ x : Word, x.length = n → ∀ O : Word → Bool, PromiseValid O_yes O_no O →
          (G_yes x = true →
            lvl.V.eval O (pairPacket x (wn n)) = some true ∧
            ∀ w' : Word, w'.length ≤ lvl.cw * (n + 1) ^ lvl.kw → w' ≠ wn n →
              lvl.V.eval O (pairPacket x w') = some false) ∧
          (G_no x = true → ∀ w' : Word, w'.length ≤ lvl.cw * (n + 1) ^ lvl.kw →
            lvl.V.eval O (pairPacket x w') = some false)) →
      TowerSpecFamily (lvl :: rest) p₀ ct₀ kt₀ G_yes G_no (wn :: wns)

/-- Extracts a `TowerSpecFamily` witness list from `OUPTowerSpec`. -/
theorem oupTowerSpec_to_family (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (G_yes G_no : Word → Bool),
      OUPTowerSpec tower p₀ ct₀ kt₀ G_yes G_no →
      ∃ wns, wns.length = tower.length ∧ TowerSpecFamily tower p₀ ct₀ kt₀ G_yes G_no wns := by
  intro tower
  induction tower with
  | nil =>
      intro G_yes G_no ⟨hdisj, hp₀⟩
      exact ⟨[], rfl, TowerSpecFamily.nil p₀ ct₀ kt₀ G_yes G_no hdisj hp₀⟩
  | cons lvl rest ih =>
      intro G_yes G_no ⟨hdisj, O_yes, O_no, hsub, wn, hwn⟩
      obtain ⟨wns, hlen, hfam⟩ := ih O_yes O_no hsub
      exact ⟨wn :: wns, by simp [hlen],
        TowerSpecFamily.cons lvl rest p₀ ct₀ kt₀ G_yes G_no O_yes O_no wn wns hdisj hfam hwn⟩

/-- Converts `TowerSpecFamily` back into `OUPTowerSpec`. -/
theorem towerSpecFamily_to_spec :
    ∀ {tower : List OUPTowerLevel} {p₀ : BinaryMachine.Program} {ct₀ kt₀ : Nat}
      {G_yes G_no : Word → Bool} {wns : List (Nat → Word)},
      TowerSpecFamily tower p₀ ct₀ kt₀ G_yes G_no wns →
      OUPTowerSpec tower p₀ ct₀ kt₀ G_yes G_no := by
  intro tower p₀ ct₀ kt₀ G_yes G_no wns h
  induction h with
  | nil p₀ ct₀ kt₀ O_yes O_no hdisj hp₀ => exact ⟨hdisj, hp₀⟩
  | cons lvl rest p₀ ct₀ kt₀ G_yes G_no O_yes O_no wn wns hdisj _ hwn ih =>
      exact ⟨hdisj, O_yes, O_no, ih, wn, hwn⟩

/-- Membership of `(q, b)` inside the packet-encoded `seenQB` log. -/
def MemSeenQB (q : Word) (b : Bool) : Word → Prop
  | seenQB =>
      if h : (unpackPairProof seenQB).isSome then
        let pr := (unpackPairProof seenQB).get h
        have _hlt : pr.2.length < seenQB.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨h, rfl⟩)
          change seenQB = pairPacket pr.1 pr.2 at heq
          rw [heq, pairPacket_length]; omega
        pr.1 = pairPacket q [b] ∨ MemSeenQB q b pr.2
      else False
termination_by seenQB => seenQB.length

/-- Empty `seenQB` log contains no `(q, b)` entries. -/
theorem memSeenQB_nil {q : Word} {b : Bool} : ¬ MemSeenQB q b [] := by
  rw [MemSeenQB]
  have hf : (unpackPairProof []).isSome = false := by
    simp [unpackPairProof, SATCertificate.parseUnary]
  simp [hf]

/-- Prepending `(q', b')` to `seenQB` characterizes `MemSeenQB` membership. -/
theorem memSeenQB_cons {q q' : Word} {b b' : Bool} {seen : Word} :
    MemSeenQB q b (pairPacket (pairPacket q' [b']) seen) ↔
      (q' = q ∧ b' = b) ∨ MemSeenQB q b seen := by
  rw [MemSeenQB]
  have hs := unpackPairProof_pairProof (pairPacket q' [b']) seen
  have his : (unpackPairProof (pairPacket (pairPacket q' [b']) seen)).isSome = true := by
    simp [hs]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof (pairPacket (pairPacket q' [b']) seen)).get his =
      (pairPacket q' [b'], seen) := (Option.eq_some_iff_get_eq.mp hs).2
  rw [hget]
  constructor
  · rintro (heq | htl)
    · left
      have h := congrArg unpackPairProof heq
      rw [unpackPairProof_pairProof, unpackPairProof_pairProof] at h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨hq, hb⟩
      exact ⟨hq, by simpa using hb⟩
    · right; exact htl
  · rintro (⟨rfl, rfl⟩ | htl)
    · exact Or.inl rfl
    · exact Or.inr htl

/-- Successful `checkSeenQB` guarantees every logged answer for `q` agrees with `b`. -/
theorem checkSeenQB_true_implies_consistent {q : Word} {b : Bool} :
    ∀ (nLen : Nat) (seen : Word), seen.length ≤ nLen →
      checkSeenQB q b seen = true →
      ∀ b' : Bool, MemSeenQB q b' seen → b' = b := by
  intro nLen
  induction nLen with
  | zero =>
      intro seen hlen _ b' hm
      have hnil : seen = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact False.elim (memSeenQB_nil hm)
  | succ nLen ih =>
      intro seen hlen hchk b' hm
      cases hu : unpackPairProof seen with
      | none =>
          rw [checkSeenQB_of_none hu] at hchk
          have hnil : seen = [] := beq_iff_eq.mp hchk
          subst hnil
          exact False.elim (memSeenQB_nil hm)
      | some p =>
          rcases p with ⟨hd, tl⟩
          have htl_lt : tl.length < seen.length := by
            have heq := unpackPairProof_eq_pair' hu
            change seen = pairPacket hd tl at heq
            rw [heq, pairPacket_length]; omega
          rw [checkSeenQB_of_some hu] at hchk
          cases huhd : unpackPairProof hd with
          | none => rw [huhd] at hchk; simp at hchk
          | some p2 =>
              rcases p2 with ⟨q', bW⟩
              rw [huhd] at hchk
              simp only [Bool.and_eq_true] at hchk
              rw [MemSeenQB] at hm
              have his : (unpackPairProof seen).isSome = true := by simp [hu]
              have hget : (unpackPairProof seen).get his = (hd, tl) :=
                (Option.eq_some_iff_get_eq.mp hu).2
              simp only [his, ↓reduceDIte, hget] at hm
              rcases hm with hhd | htl
              · have hpr : hd = pairPacket q [b'] := hhd
                rw [hpr, unpackPairProof_pairProof] at huhd
                rcases Prod.mk.inj (Option.some.inj huhd) with ⟨rfl, rfl⟩
                simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hchk
                simpa using hchk.1
              · exact ih tl (by omega) hchk.2 b' htl

/-- Extracts the intermediate `subFn` step when `s ∈ decWordList S_cur` is checked in `evalNegList`. -/
theorem evalNegList_mem_witness {cw kw : Nat} (q : Word)
    {subFn : List Word → Word → Bool → Word → Word → Option (List Word)}
    {subRes : Word → Word → Word → Prop}
    (hmono : ∀ dS pktV expV cV tV dS',
      subFn dS pktV expV cV tV = some dS' →
      dS'.length = dS.length ∧
      ∀ j, j < dS.length →
        ∀ w ∈ decWordList (dS.getD j []), w ∈ decWordList (dS'.getD j [])) :
    ∀ (nLen : Nat) (S_cur payC negT : Word) (curΔS res : List Word) (s : Word),
      S_cur.length ≤ nLen →
      s ∈ decWordList S_cur →
      s.length ≤ cw * (q.length + 1) ^ kw →
      evalNegList cw kw subFn q S_cur payC negT curΔS = some res →
      NegListResolved cw kw subRes q S_cur payC negT →
      ∃ dPre nc nt dNext,
        dPre.length = curΔS.length ∧
        subFn dPre (pairPacket q s) false nc nt = some dNext ∧
        subRes (pairPacket q s) nc nt ∧
        dNext.length = curΔS.length ∧
        ∀ j, j < curΔS.length →
          ∀ w ∈ decWordList (dNext.getD j []), w ∈ decWordList (res.getD j []) := by
  intro nLen
  induction nLen with
  | zero =>
      intro S_cur payC negT curΔS res s hlen hs _ _ _
      have hnil : S_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [decWordList_nil] at hs
      simp at hs
  | succ nLen ih =>
      intro S_cur payC negT curΔS res s hlen hs hsl hev hres
      cases huS : unpackPairProof S_cur with
      | none =>
          rw [decWordList_of_none (by simp [huS])] at hs
          simp at hs
      | some pS =>
          rcases pS with ⟨s0, S_tl⟩
          have htl_lt : S_tl.length < S_cur.length := by
            have heq := unpackPairProof_eq_pair' huS
            change S_cur = pairPacket s0 S_tl at heq
            rw [heq, pairPacket_length]; omega
          rw [decWordList_of_some huS, List.mem_cons] at hs
          rw [evalNegList_of_some huS] at hev
          rw [NegListResolved] at hres
          have his : (unpackPairProof S_cur).isSome = true := by simp [huS]
          have hget : (unpackPairProof S_cur).get his = (s0, S_tl) :=
            (Option.eq_some_iff_get_eq.mp huS).2
          simp only [his, ↓reduceDIte, hget] at hres
          split_ifs at hev with hs0l
          · simp only [hs0l, ↓reduceIte] at hres
            cases huP : unpackPairProof payC with
            | none => rw [huP] at hev; cases hev
            | some pP =>
                rcases pP with ⟨nc, payC'⟩
                cases huN : unpackPairProof negT with
                | none => rw [huP, huN] at hev; cases hev
                | some pN =>
                    rcases pN with ⟨nt, negT'⟩
                    rw [huP, huN] at hev hres
                    dsimp only at hev hres
                    cases hsub : subFn curΔS (pairPacket q s0) false nc nt with
                    | none => rw [hsub] at hev; cases hev
                    | some nextΔS =>
                        rw [hsub] at hev
                        obtain ⟨h1l, _⟩ := hmono curΔS _ false nc nt nextΔS hsub
                        obtain ⟨h2l, h2m⟩ := evalNegList_mono_dS hmono S_tl.length q S_tl
                          payC' negT' nextΔS res (by omega) hev
                        rcases hs with rfl | hstl
                        · exact ⟨curΔS, nc, nt, nextΔS, rfl, hsub, hres.1, h1l,
                            fun j hj w hw => h2m j (by omega) w hw⟩
                        · obtain ⟨dP, nc', nt', dN, hdPl, hsub', hres', hdNl, hmem'⟩ :=
                            ih S_tl payC' negT' nextΔS res s (by omega) hstl hsl hev hres.2
                          exact ⟨dP, nc', nt', dN, by omega, hsub', hres', by omega,
                            fun j hj w hw => hmem' j (by omega) w hw⟩
          · simp only [hs0l, ↓reduceIte] at hres
            rcases hs with rfl | hstl
            · exact False.elim (hs0l hsl)
            · exact ih S_tl payC negT curΔS res s (by omega) hstl hsl hev hres

/-- Query length caps `(cB_j, kB_j)` matching `towerOptParams.sumQBounds`. -/
def towerQueryCaps (cB kB : Nat) : List OUPTowerLevel → List (Nat × Nat)
  | [] => []
  | lvl :: rest =>
      let cW := lvl.cw * (cB + 1) ^ lvl.kw + 1
      let kW := kB * lvl.kw
      let cPkt := 2 * cB + cW + 2
      let kPkt := max kB kW
      let cBsub := lvl.V.cL * (cPkt + 1) ^ lvl.V.kL + 1
      let kBsub := kPkt * lvl.V.kL
      (cB, kB) :: towerQueryCaps cBsub kBsub rest

/-- Length of `towerQueryCaps` equals tower depth. -/
theorem towerQueryCaps_length (cB kB : Nat) :
    ∀ tower : List OUPTowerLevel, (towerQueryCaps cB kB tower).length = tower.length := by
  intro tower
  induction tower generalizing cB kB with
  | nil => rfl
  | cons lvl rest ih => simp [towerQueryCaps, ih]

/-- Sums `(cB_j * (n + 1)^kB_j + 1)` across all tower levels. -/
def towerQueryCapsSum (n : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (cB, kB) :: rest => (cB * (n + 1) ^ kB + 1) + towerQueryCapsSum n rest

/-- Counts how many `(j, m)` pairs (`m ≤ cB_j * (n + 1)^kB_j`) already have `wn_j m ∈ S_j`. -/
def witnessCoverCount (n : Nat) :
    List (Nat × Nat) → List (Nat → Word) → List Word → Nat
  | [], _, _ => 0
  | (cB, kB) :: caps, wn :: wns, S :: Ss =>
      ((List.range (cB * (n + 1) ^ kB + 1)).filter
        (fun m => decide (wn m ∈ decWordList S))).length +
      witnessCoverCount n caps wns Ss
  | _, _, _ => 0

/-- Witness cover count is bounded by `towerQueryCapsSum`. -/
theorem witnessCoverCount_le_sum (n : Nat) :
    ∀ (caps : List (Nat × Nat)) (wns : List (Nat → Word)) (Slist : List Word),
      witnessCoverCount n caps wns Slist ≤ towerQueryCapsSum n caps := by
  intro caps
  induction caps with
  | nil => intro wns Slist; simp [witnessCoverCount, towerQueryCapsSum]
  | cons cap rest ih =>
      intro wns Slist
      rcases cap with ⟨cB, kB⟩
      cases wns with
      | nil => simp [witnessCoverCount, towerQueryCapsSum]
      | cons wn wns' =>
          cases Slist with
          | nil => simp [witnessCoverCount, towerQueryCapsSum]
          | cons S Ss' =>
              simp only [witnessCoverCount, towerQueryCapsSum]
              have hf : ((List.range (cB * (n + 1) ^ kB + 1)).filter
                  (fun m => decide (wn m ∈ decWordList S))).length ≤
                  cB * (n + 1) ^ kB + 1 := by
                simpa using List.length_filter_le
                  (fun m => decide (wn m ∈ decWordList S))
                  (List.range (cB * (n + 1) ^ kB + 1))
              have hrec := ih wns' Ss'
              omega

private lemma list_filter_length_le (L : List Nat) (p q : Nat → Bool)
    (hpq : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a as ihl =>
      simp only [List.filter_cons]
      cases hp : p a <;> cases hq : q a
      · simp; exact ihl (fun x hx => hpq x (List.mem_cons_of_mem _ hx))
      · simp
        have := ihl (fun x hx => hpq x (List.mem_cons_of_mem _ hx))
        omega
      · exfalso
        have := hpq a List.mem_cons_self hp
        rw [this] at hq; cases hq
      · simp
        exact ihl (fun x hx => hpq x (List.mem_cons_of_mem _ hx))

private lemma list_filter_length_strict (L : List Nat) (p q : Nat → Bool) (x : Nat)
    (hx : x ∈ L) (hpx : p x = false) (hqx : q x = true)
    (hpq : ∀ y ∈ L, p y = true → q y = true) :
    (L.filter p).length + 1 ≤ (L.filter q).length := by
  induction L with
  | nil => simp at hx
  | cons a as ihl =>
      simp only [List.mem_cons] at hx
      simp only [List.filter_cons]
      rcases hx with rfl | htl
      · simp only [hpx, hqx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have := list_filter_length_le as p q (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
        omega
      · have hrec := ihl htl (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
        cases hp : p a <;> cases hq : q a
        · simp; exact hrec
        · simp; omega
        · exfalso
          have := hpq a List.mem_cons_self hp
          rw [this] at hq; cases hq
        · simp; exact hrec

/-- Monotonicity of `witnessCoverCount` under coordinatewise subset inclusion. -/
theorem witnessCoverCount_mono (n : Nat) :
    ∀ (caps : List (Nat × Nat)) (wns : List (Nat → Word)) (Slist Snext : List Word),
      Slist.length ≤ Snext.length →
      (∀ (i : Nat) (hi : i < Slist.length) (hi2 : i < Snext.length),
        ∀ w ∈ decWordList (Slist[i]), w ∈ decWordList (Snext[i])) →
      witnessCoverCount n caps wns Slist ≤ witnessCoverCount n caps wns Snext := by
  intro caps
  induction caps with
  | nil => intro wns Slist Snext _ _; simp [witnessCoverCount]
  | cons cap rest ih =>
      intro wns Slist Snext hlenEq hmono
      rcases cap with ⟨cB, kB⟩
      cases wns with
      | nil => simp [witnessCoverCount]
      | cons wn wns' =>
          cases Slist with
          | nil => simp [witnessCoverCount]
          | cons S Ss' =>
              cases Snext with
              | nil => simp at hlenEq
              | cons SN SsN' =>
                  simp only [witnessCoverCount]
                  have hhead : ((List.range (cB * (n + 1) ^ kB + 1)).filter
                      (fun k => decide (wn k ∈ decWordList S))).length ≤
                      ((List.range (cB * (n + 1) ^ kB + 1)).filter
                        (fun k => decide (wn k ∈ decWordList SN))).length := by
                    apply list_filter_length_le
                    intro k _ hk
                    simp only [decide_eq_true_eq] at hk ⊢
                    exact hmono 0 (by simp) (by simp) (wn k) hk
                  have htail := ih wns' Ss' SsN' (by simpa using hlenEq) (fun i hi hi2 w hw =>
                    hmono (i + 1) (by simpa using Nat.succ_lt_succ hi)
                      (by simpa using Nat.succ_lt_succ hi2) w (by simpa using hw))
                  omega

/-- Witness cover count strictly increases whenever a new covered oblivious witness appears. -/
theorem witnessCoverCount_strict_of_new (n : Nat) :
    ∀ (caps : List (Nat × Nat)) (wns : List (Nat → Word)) (Slist Snext : List Word)
      (j : Nat) (m : Nat),
      Slist.length ≤ Snext.length →
      (∀ (i : Nat) (hi : i < Slist.length) (hi2 : i < Snext.length),
        ∀ w ∈ decWordList (Slist[i]), w ∈ decWordList (Snext[i])) →
      (hj : j < caps.length) → (hjW : j < wns.length) →
      (hjS : j < Slist.length) → (hjN : j < Snext.length) →
      m ≤ caps[j].1 * (n + 1) ^ caps[j].2 →
      wns[j] m ∉ decWordList Slist[j] →
      wns[j] m ∈ decWordList Snext[j] →
      witnessCoverCount n caps wns Slist + 1 ≤ witnessCoverCount n caps wns Snext := by
  intro caps
  induction caps with
  | nil => intro wns Slist Snext j _ _ _ hj; simp at hj
  | cons cap rest ih =>
      intro wns Slist Snext j m hlenEq hmono hj hjW hjS hjN hm hnotin hin
      rcases cap with ⟨cB, kB⟩
      cases wns with
      | nil => simp at hjW
      | cons wn wns' =>
          cases Slist with
          | nil => simp at hjS
          | cons S Ss' =>
              cases Snext with
              | nil => simp at hjN
              | cons SN SsN' =>
                  simp only [witnessCoverCount]
                  let f1 := fun k => decide (wn k ∈ decWordList S)
                  let f2 := fun k => decide (wn k ∈ decWordList SN)
                  have hsub0 : ∀ k ∈ List.range (cB * (n + 1) ^ kB + 1),
                      f1 k = true → f2 k = true := by
                    intro k _ hk
                    simp only [f1, f2, decide_eq_true_eq] at hk ⊢
                    exact hmono 0 (by simp) (by simp) (wn k) hk
                  have hmono_tail : ∀ (i : Nat) (hi : i < Ss'.length) (hi2 : i < SsN'.length),
                      ∀ w ∈ decWordList Ss'[i], w ∈ decWordList SsN'[i] :=
                    fun i hi hi2 w hw => hmono (i + 1) (by simpa using Nat.succ_lt_succ hi)
                      (by simpa using Nat.succ_lt_succ hi2) w (by simpa using hw)
                  cases j with
                  | zero =>
                      have hhead := list_filter_length_strict (List.range (cB * (n + 1) ^ kB + 1))
                        f1 f2 m (List.mem_range.mpr (by simpa using Nat.lt_succ_of_le hm))
                        (by simpa [f1, decide_eq_false_iff_not] using hnotin)
                        (by simpa [f2, decide_eq_true_eq] using hin)
                        hsub0
                      dsimp only [f1, f2] at hhead
                      have htail := witnessCoverCount_mono n rest wns' Ss' SsN'
                        (by simpa using hlenEq) hmono_tail
                      omega
                  | succ j' =>
                      have hhead : (List.filter f1 (List.range (cB * (n + 1) ^ kB + 1))).length ≤
                          (List.filter f2 (List.range (cB * (n + 1) ^ kB + 1))).length :=
                        list_filter_length_le _ f1 f2 hsub0
                      dsimp only [f1, f2] at hhead
                      have htail := ih wns' Ss' SsN' j' m (by simpa using hlenEq) hmono_tail
                        (by simpa using hj) (by simpa using hjW) (by simpa using hjS)
                        (by simpa using hjN) (by simpa using hm) (by simpa using hnotin)
                        (by simpa using hin)
                      omega

/-- Looks up the logged boolean answer for `q` inside a `seenQB` log. -/
def lookupSeenQB (q : Word) : Word → Option Bool
  | seenQB =>
      if h : (unpackPairProof seenQB).isSome then
        let pr := (unpackPairProof seenQB).get h
        have _hlt : pr.2.length < seenQB.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨h, rfl⟩)
          change seenQB = pairPacket pr.1 pr.2 at heq
          rw [heq, pairPacket_length]; omega
        match unpackPairProof pr.1 with
        | some (q', bW) => if q' == q then some (bW == [true]) else lookupSeenQB q pr.2
        | none => none
      else none
termination_by seenQB => seenQB.length

/-- Structural well-formedness predicate for packet-encoded `seenQB` logs. -/
def SeenQBValid : Word → Prop
  | seenQB =>
      if h : (unpackPairProof seenQB).isSome then
        let pr := (unpackPairProof seenQB).get h
        have _hlt : pr.2.length < seenQB.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨h, rfl⟩)
          change seenQB = pairPacket pr.1 pr.2 at heq
          rw [heq, pairPacket_length]; omega
        match unpackPairProof pr.1 with
        | some (q', bW) => (bW = [true] ∨ bW = [false]) ∧ SeenQBValid pr.2
        | none => False
      else seenQB = []
termination_by seenQB => seenQB.length

/-- Empty `seenQB` log is `SeenQBValid`. -/
theorem seenQBValid_nil : SeenQBValid [] := by
  rw [SeenQBValid]
  have hf : (unpackPairProof []).isSome = false := by
    simp [unpackPairProof, SATCertificate.parseUnary]
  simp [hf]

/-- Prepending `(q, [b])` preserves `SeenQBValid`. -/
theorem seenQBValid_cons {q : Word} {b : Bool} {seen : Word} (h : SeenQBValid seen) :
    SeenQBValid (pairPacket (pairPacket q [b]) seen) := by
  rw [SeenQBValid]
  have hs := unpackPairProof_pairProof (pairPacket q [b]) seen
  have his : (unpackPairProof (pairPacket (pairPacket q [b]) seen)).isSome = true := by simp [hs]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof (pairPacket (pairPacket q [b]) seen)).get his =
      (pairPacket q [b], seen) := (Option.eq_some_iff_get_eq.mp hs).2
  rw [hget, unpackPairProof_pairProof]
  exact ⟨by cases b <;> simp, h⟩

/-- On consistent valid `seenQB` logs, `MemSeenQB q b seen` implies `lookupSeenQB q seen = some b`. -/
theorem lookupSeenQB_eq_some_of_mem {q : Word} {b : Bool} :
    ∀ (nLen : Nat) (seen : Word), seen.length ≤ nLen →
      SeenQBValid seen →
      (∀ q' b1 b2, MemSeenQB q' b1 seen → MemSeenQB q' b2 seen → b1 = b2) →
      MemSeenQB q b seen →
      lookupSeenQB q seen = some b := by
  intro nLen
  induction nLen with
  | zero =>
      intro seen hlen _ _ hm
      have hnil : seen = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact False.elim (memSeenQB_nil hm)
  | succ nLen ih =>
      intro seen hlen hval hcons hm
      cases hu : unpackPairProof seen with
      | none =>
          rw [MemSeenQB] at hm
          have hf : (unpackPairProof seen).isSome = false := by simp [hu]
          simp [hf] at hm
      | some p =>
          rcases p with ⟨hd, tl⟩
          have htl_lt : tl.length < seen.length := by
            have heq := unpackPairProof_eq_pair' hu
            change seen = pairPacket hd tl at heq
            rw [heq, pairPacket_length]; omega
          have his : (unpackPairProof seen).isSome = true := by simp [hu]
          have hget : (unpackPairProof seen).get his = (hd, tl) :=
            (Option.eq_some_iff_get_eq.mp hu).2
          rw [SeenQBValid] at hval
          simp only [his, ↓reduceDIte, hget] at hval
          cases huHd : unpackPairProof hd with
          | none => rw [huHd] at hval; exact False.elim hval
          | some p2 =>
              rcases p2 with ⟨q', bW⟩
              rw [huHd] at hval
              rcases hval with ⟨hbW, hval_tl⟩
              have hd_eq : hd = pairPacket q' bW := unpackPairProof_eq_pair' huHd
              have hm_hd : ∃ bh : Bool, bW = [bh] ∧ MemSeenQB q' bh seen := by
                rcases hbW with rfl | rfl
                · refine ⟨true, rfl, ?_⟩
                  rw [MemSeenQB]; simp only [his, ↓reduceDIte, hget]; exact Or.inl hd_eq
                · refine ⟨false, rfl, ?_⟩
                  rw [MemSeenQB]; simp only [his, ↓reduceDIte, hget]; exact Or.inl hd_eq
              rcases hm_hd with ⟨bh, rfl, hm_hd⟩
              rw [MemSeenQB] at hm
              simp only [his, ↓reduceDIte, hget] at hm
              have hcons_tl : ∀ q0 b1 b2, MemSeenQB q0 b1 tl → MemSeenQB q0 b2 tl → b1 = b2 := by
                intro q0 b1 b2 m1 m2
                apply hcons q0 b1 b2 <;>
                  · rw [MemSeenQB]; simp only [his, ↓reduceDIte, hget]; exact Or.inr (by assumption)
              rw [lookupSeenQB]
              simp only [his, ↓reduceDIte, hget, huHd]
              rcases hm with hhd_eq | htl
              · have heq := congrArg unpackPairProof (hd_eq.symm.trans hhd_eq)
                rw [unpackPairProof_pairProof, unpackPairProof_pairProof] at heq
                rcases Prod.mk.inj (Option.some.inj heq) with ⟨rfl, hb⟩
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
                have hb' : [bh] = [b] := hb
                have hbh : bh = b := by simpa using hb'
                subst hbh
                cases bh <;> rfl
              · have hmem_tl := ih tl (by omega) hval_tl hcons_tl htl
                by_cases hqq : q' = q
                · subst hqq
                  have hm_in : MemSeenQB q' b seen := by
                    rw [MemSeenQB]; simp only [his, ↓reduceDIte, hget]; exact Or.inr htl
                  have heqb := hcons q' bh b hm_hd hm_in
                  subst heqb
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
                  cases bh <;> rfl
                · simp [hqq, hmem_tl]

end Theorem51PureSpec

end PNP.UniformOUHLooseOptP
