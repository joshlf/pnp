import PNP.UniformOUHLooseDecide

/-!
# Input-Oblivious Unambiguous Synthesis and `ECCC TR26-352` Main Theorems

This module completes the `ECCC TR26-352` (Edward A. Hirsch, November 22, 2026)
input-oblivious unambiguous hierarchy synthesis on uniform clocked
`BinaryMachine.Program`s and `ClockedOracleMachine`s:

1. **Section 1 — Subset Oblivious Merlin–Arthur & `OUM`:**
   Proves `LangClassAsPromise InBM_ONP O_yes O_no → InBM_sOprMA O_yes O_no`
   (`inBM_ONP_implies_inBM_sOprMA`) and `InBM_OUGTD_ONP_coONP L → InBM_OUM L`.
2. **Section 2 — `OUM ⊆ OM` (`inBM_OUGTD_coONP_implies_inBM_OM`):**
   Compiles a clocked `BinaryMachine.Program` verifier proving that every
   `OUGTD[X, coONP, P]` language (and in particular every `OUM` language)
   lies in `InBM_OM` (Section 2.2 of `TR26-352`).
3. **Section 3 — `OGTD[ONP] ⊆ P^{ONP}` and Corollary 5.3 (`OUH_• ⊆ OUM ∩ P^{ONP}`):**
   Compiles a concrete `ClockedOracleMachine` simulating any `ClockedOracleTransducer`
   together with its `P` decider, establishing `InBM_OGTD_ONP ⊆ P^{ONP}` and
   `cor_5_3_ouh_bullet_subset_oum_and_p_onp`.
4. **Section 4 — Bundled `ECCC TR26-352` Main Theorems (`hirsch_tr26_352_main_theorems`):**
   Consolidates the containment lattice, `SOUP` self-lowness (`Proposition 6.6(2)`),
   single-query promise-to-language equivalences (`Theorem 6.5`), `OUH` collapses
   (`Theorem 4.1`, `Corollary 4.2`), canonical `OGTD[NP] = P/OptP = OGTD[ONP]`
   characterization (`Lemma 3.1`, `Corollary 3.2`), and `OUH_•` collapses
   (`Theorem 5.1`, `Corollary 5.3`, `OUM ⊆ OM`).
-/

namespace PNP.UniformOUHSynth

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
open PNP.UniformOUHLooseOptP
open PNP.UniformOUHLooseOptPSound
open PNP.UniformOUHLooseCollapse
open PNP.UniformOUHLooseEvaluators
open PNP.UniformOUHLooseTreeExtract
open PNP.UniformOUHLooseEvalTrees
open PNP.UniformOUHLooseCertStep
open PNP.UniformOUHLooseCertCompile
open PNP.UniformOUHLooseMain
open PNP.UniformOUHLooseDecide

/-! ## Section 1: Subset Oblivious Merlin–Arthur & `OUM` -/

section SubsetOMA

private theorem wordsOfLen_zero_eq :
    ConstructiveKarpLipton.wordsOfLen 0 = [[]] := rfl

/-- Every promise problem in `LangClassAsPromise InBM_ONP` lies in `InBM_sOprMA`
by ignoring the `0`-bit random string via `tripleDropThirdProg`. -/
theorem inBM_ONP_implies_inBM_sOprMA {O_yes O_no : Word → Bool}
    (h : LangClassAsPromise InBM_ONP O_yes O_no) : InBM_sOprMA O_yes O_no := by
  rcases h with ⟨hcompl, p, cw, kw, ct, kt, hp⟩
  refine ⟨fun q ⟨hy, hn⟩ => by simp [hcompl q, hy] at hn, ?_⟩
  let KT := 10 * kt + 14
  let CT := (packPairCallCost p ct kt * 4 ^ KT + 200000) * 5 ^ KT + 3
  refine ⟨tripleDropThirdProg p ct kt, cw, kw, 0, 0, CT, KT, fun n => ?_⟩
  obtain ⟨yn, hyn_len, hyn⟩ := hp n
  refine ⟨yn, hyn_len, fun x hx => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hxy r _hr
    have htd := tripleDropThirdProg_spec p ct kt x yn r
    dsimp only at htd
    change BinaryMachine.evaluate (tripleDropThirdProg p ct kt) (triplePacket x yn r)
        (bmClock CT KT (triplePacket x yn r)) = _ at htd
    rw [htd, (hyn x hx).1 hxy]
    rfl
  · intro hxn y hy
    have hxf : O_yes x = false := by
      cases hq : O_yes x <;> simp_all [hcompl x]
    have htd := tripleDropThirdProg_spec p ct kt x y []
    dsimp only at htd
    change BinaryMachine.evaluate (tripleDropThirdProg p ct kt) (triplePacket x y [])
        (bmClock CT KT (triplePacket x y [])) = _ at htd
    rw [(hyn x hx).2 hxf y hy] at htd
    have hfil : ([[]] : List Word).filter (fun r => decide (BinaryMachine.evaluate
        (tripleDropThirdProg p ct kt) (triplePacket x y r)
        (bmClock CT KT (triplePacket x y r)) = some true)) = [] := by
      simp [htd]
    have hmr : 0 * (n + 1) ^ 0 = 0 := Nat.zero_mul _
    rw [hmr, wordsOfLen_zero_eq, hfil]
    decide
  · intro y hy r _hr htrue
    have htdy := tripleDropThirdProg_spec p ct kt x y r
    dsimp only at htdy
    change BinaryMachine.evaluate (tripleDropThirdProg p ct kt) (triplePacket x y r)
        (bmClock CT KT (triplePacket x y r)) = _ at htdy
    rw [htrue] at htdy
    have hevy : BinaryMachine.evaluate p (pairPacket x y)
        (bmClock ct kt (pairPacket x y)) = some true := by
      simpa using Option.some.inj htdy.symm
    have hxy : O_yes x = true := by
      cases hq : O_yes x
      · have hbad := (hyn x hx).2 hq y hy
        rw [hbad] at hevy
        cases hevy
      · rfl
    have htdyn := tripleDropThirdProg_spec p ct kt x yn r
    dsimp only at htdyn
    change BinaryMachine.evaluate (tripleDropThirdProg p ct kt) (triplePacket x yn r)
        (bmClock CT KT (triplePacket x yn r)) = _ at htdyn
    rw [htdyn, (hyn x hx).1 hxy]
    rfl

/-- Total-language specialization of `inBM_ONP_implies_inBM_sOprMA`: every `L ∈ ONP`
satisfies `InBM_sOprMA L (fun x => !L x)`. -/
theorem inBM_ONP_lang_implies_inBM_sOprMA {L : Word → Bool}
    (h : InBM_ONP L) : InBM_sOprMA L (fun x => !L x) :=
  inBM_ONP_implies_inBM_sOprMA ⟨fun _ => rfl, h⟩

/-- Every language in `OUGTD[FP^{ONP}, coONP, P]` belongs to `OUM` (`TR26-352` Section 2). -/
theorem inBM_OUGTD_ONP_coONP_implies_inBM_OUM {L : Word → Bool}
    (h : InBM_OUGTD_ONP_coONP L) : InBM_OUM L := by
  rcases h with ⟨O_yes, O_no, G, T, D, hdisj, hX, hT, hD, hspec⟩
  exact ⟨O_yes, O_no, G, T, D, hdisj, inBM_ONP_implies_inBM_sOprMA hX, hT, hD, hspec⟩

end SubsetOMA

/-! ## Section 2: `OUGTD[X, coONP, P] ⊆ OM` and `OUM ⊆ OM` -/

section OUMToOM

private theorem upd_ne {k : Nat} (st : SBState k) (w : Word) {a b : Fin k}
    (h : b ≠ a) : sbUpd st a w b = st b :=
  sbUpd_val_ne st w (Fin.val_ne_of_ne h)

private theorem fin_ne_of_lt {k m : Nat} {a b : Fin k}
    (ha : a.val < m) (hb : m ≤ b.val) : a ≠ b :=
  fun h => by subst h; omega

private theorem fin_ne_of_ge {k m : Nat} {a b : Fin k}
    (ha : m ≤ a.val) (hb : b.val < m) : a ≠ b :=
  fun h => by subst h; omega

private abbrev oPkt : Fin 30 := ⟨12, by omega⟩
private abbrev oX : Fin 30 := ⟨13, by omega⟩
private abbrev oRem : Fin 30 := ⟨14, by omega⟩
private abbrev oG : Fin 30 := ⟨15, by omega⟩
private abbrev oV : Fin 30 := ⟨16, by omega⟩
private abbrev o1n : Fin 30 := ⟨17, by omega⟩
private abbrev oQ : Fin 30 := ⟨18, by omega⟩
private abbrev oArg : Fin 30 := ⟨19, by omega⟩
private abbrev oO1 : Fin 30 := ⟨20, by omega⟩
private abbrev oO2 : Fin 30 := ⟨21, by omega⟩
private abbrev oBa : Fin 30 := ⟨22, by omega⟩
private abbrev oPw : Fin 30 := ⟨23, by omega⟩
private abbrev oS1 : Fin 30 := ⟨24, by omega⟩
private abbrev oS2 : Fin 30 := ⟨25, by omega⟩

private noncomputable def omSynthBody
    (p_d : BinaryMachine.Program) (cd kd : Nat)
    (p_nt : BinaryMachine.Program) (ct_nt kt_nt : Nat)
    (c_out k_out cu ku : Nat) : StackBlock 30 2 :=
  sbSeq2 (sbUnpackPairTotal 30 oPkt oX oRem oS1)
    (sbSeq2 (sbUnpackPairTotal 30 oRem oG oV oS1)
      (sbSeq2 (sbCheckPolyLen false 30 c_out k_out oX oG oO1 oO2 oBa oPw oS1 oS2)
        (sbSeq2 (sbCallPairBM p_d cd kd 18 oX oG oArg oS1)
          (sbSeq1 (sbPushLenOnes 30 oX o1n oS1)
            (sbSeq1 (sbPackPair 30 o1n oG oQ oS1)
              (sbSeq2 (sbCheckPolyLen true 30 cu ku oQ oV oO1 oO2 oBa oPw oS1 oS2)
                (sbSeq1 (sbPackPair 30 oQ oV oArg oS1)
                  (sbSeq3 (sbRunClockedBM p_nt ct_nt kt_nt 18 oArg)
                    (sbRet 0) (sbRet 1) (sbRet 1)))
                (sbRet 1))))
          (sbRet 0))
        (sbRet 0))
      (sbRet 0))
    (sbRet 0)

private def omSynthFn
    (p_d : BinaryMachine.Program) (cd kd : Nat)
    (p_nt : BinaryMachine.Program) (ct_nt kt_nt : Nat)
    (c_out k_out cu ku : Nat) (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (x, rem) =>
      match unpackPairProof rem with
      | none => false
      | some (g', v') =>
          if decide (g'.length = c_out * (x.length + 1) ^ k_out) then
            if decide (BinaryMachine.evaluate p_d (pairPacket x g')
                (bmClock cd kd (pairPacket x g')) = some true) then
              let q := pairPacket (List.replicate x.length true) g'
              if decide (v'.length ≤ cu * (q.length + 1) ^ ku) then
                !decide (BinaryMachine.evaluate p_nt (pairPacket q v')
                  (bmClock ct_nt kt_nt (pairPacket q v')) = some true)
              else true
            else false
          else false

private theorem omSynthBody_spec
    (p_d : BinaryMachine.Program) (cd kd : Nat)
    (p_nt : BinaryMachine.Program) (ct_nt kt_nt : Nat)
    (c_out k_out cu ku : Nat) :
    ∃ C D : Nat, ∀ pkt : Word, ∃ st',
      SB (omSynthBody p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku)
        (fun i : Fin 30 => if i.val = 12 then pkt else [])
        (if omSynthFn p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku pkt then 1 else 0)
        st' (C * (pkt.length + 2) ^ D) := by
  obtain ⟨Cg, Dg, hCg⟩ := sb_checkPolyLen false 30 c_out k_out
    (rX := oX) (rW := oG) (rOut1 := oO1) (rOut2 := oO2) (rBase := oBa) (rPow := oPw)
    (rScr1 := oS1) (rScr2 := oS2) (by decide)
  obtain ⟨Cd, Dd, hCd⟩ := sb_callPairBM p_d cd kd 18
    (rA := oX) (rB := oG) (rArg := oArg) (rScr := oS1) (by decide) (by decide)
  obtain ⟨Cv, Dv, hCv⟩ := sb_checkPolyLen true 30 cu ku
    (rX := oQ) (rW := oV) (rOut1 := oO1) (rOut2 := oO2) (rBase := oBa) (rPow := oPw)
    (rScr1 := oS1) (rScr2 := oS2) (by decide)
  obtain ⟨Cn, Dn, hCn⟩ := sb_runClockedBM_poly p_nt ct_nt kt_nt 18 oArg (by decide)
  let Dtot := max (max Dg Dd) (max Dv (max Dn 1))
  let Ctot := Cg + Cd + Cv * 4 ^ Dv + Cn * 7 ^ Dn + 220
  refine ⟨Ctot, Dtot, fun pkt => ?_⟩
  let st0 : SBState 30 := fun i => if i.val = 12 then pkt else []
  let M := pkt.length + 2
  change ∃ st', SB (omSynthBody p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku) st0
    (if omSynthFn p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku pkt then 1 else 0)
    st' (Ctot * M ^ Dtot)
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have h1D : 1 ≤ M ^ Dtot := Nat.one_le_pow _ _ hM1
  have hMD : M ≤ M ^ Dtot := by
    simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ Dtot by dsimp [Dtot]; omega)
  have h220_MD : 220 * M ≤ 220 * M ^ Dtot := Nat.mul_le_mul_left 220 hMD
  obtain ⟨st1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 30) (pkt := oPkt) (rU := oX)
    (rV := oRem) (rScr := oS1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) st0 rfl rfl rfl
  have hst0_pkt : st0 oPkt = pkt := rfl
  rw [hst0_pkt] at e1
  cases hup1 : unpackPairProof pkt with
  | none =>
      rw [hup1] at e1
      have hf : omSynthFn p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku pkt = false := by
        simp [omSynthFn, hup1]
      rw [hf]
      refine ⟨st1, sb_weaken (by dsimp only [omSynthBody]; exact sb_seq2_1 e1 (sb_ret (0 : Fin 2) st1)) ?_⟩
      have h20 : 20 * pkt.length + 31 ≤ 220 * M := by dsimp [M]; omega
      have h20' : 20 * pkt.length + 31 ≤ 220 * M ^ Dtot := le_trans h20 h220_MD
      dsimp [Ctot]; rw [Nat.add_mul]; omega
  | some p1 =>
      rcases p1 with ⟨x, rem⟩
      rw [hup1] at e1
      have hst1 := h1s x rem hup1
      have hlen1 : x.length + rem.length ≤ pkt.length := unpackPairProof_len_le' hup1
      have hst1_rem : st1 oRem = rem := by rw [hst1]; rfl
      have hst1_g : st1 oG = [] := by
        rw [hst1, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]; rfl
      have hst1_v : st1 oV = [] := by
        rw [hst1, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]; rfl
      have hst1_s1 : st1 oS1 = [] := by
        rw [hst1, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]; rfl
      obtain ⟨st2, e2, h2s, _⟩ := sb_unpackPairTotal (k := 30) (pkt := oRem) (rU := oG)
        (rV := oV) (rScr := oS1) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) st1 hst1_g hst1_v hst1_s1
      rw [hst1_rem] at e2
      cases hup2 : unpackPairProof rem with
      | none =>
          rw [hup2] at e2
          have hf : omSynthFn p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku pkt = false := by
            simp [omSynthFn, hup1, hup2]
          rw [hf]
          refine ⟨st2, sb_weaken (by
            dsimp only [omSynthBody]
            exact sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (0 : Fin 2) st2))) ?_⟩
          have h20a : 20 * pkt.length + 20 * rem.length + 61 ≤ 220 * M := by dsimp [M]; omega
          have h20a' : 20 * pkt.length + 20 * rem.length + 61 ≤ 220 * M ^ Dtot :=
            le_trans h20a h220_MD
          dsimp [Ctot]; rw [Nat.add_mul]; omega
      | some p2 =>
          rcases p2 with ⟨g', v'⟩
          rw [hup2] at e2
          have hup2' : unpackPairProof (st1 oRem) = some (g', v') := by rw [hst1_rem, hup2]
          have hst2 := h2s g' v' hup2'
          have hlen2 : g'.length + v'.length ≤ rem.length := unpackPairProof_len_le' hup2
          have hst1_base : ∀ r : Fin 30, r ≠ oRem → r ≠ oX → st1 r = [] := fun r hr hrx => by
            rw [hst1, upd_ne _ _ hr, upd_ne _ _ hrx]
            by_cases hrp : r = oPkt
            · subst hrp; simp
            · rw [upd_ne _ _ hrp]
              have : r.val ≠ 12 := fun hc => hrp (Fin.ext hc)
              simp [st0, this]
          have hst2_zero : ∀ r : Fin 30, r.val < 12 → st2 r = [] := fun r hr => by
            rw [hst2, upd_ne _ _ (fin_ne_of_lt hr (by decide)),
              upd_ne _ _ (fin_ne_of_lt hr (by decide)),
              upd_ne _ _ (fin_ne_of_lt hr (by decide))]
            exact hst1_base r (fin_ne_of_lt hr (by decide)) (fin_ne_of_lt hr (by decide))
          have hst2_ne : ∀ r : Fin 30, r ≠ oX → r ≠ oG → r ≠ oV → st2 r = [] := fun r hx hg hv => by
            rw [hst2, upd_ne _ _ hv, upd_ne _ _ hg]
            by_cases hrm : r = oRem; · subst hrm; simp
            rw [upd_ne _ _ hrm]; exact hst1_base r hrm hx
          have hst2_x : st2 oX = x := by
            rw [hst2, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hst1, sbUpd_val_ne _ _ (by decide), sbUpd_self]
          have hst2_g : st2 oG = g' := by
            rw [hst2, sbUpd_val_ne _ _ (by decide), sbUpd_self]
          have hst2_v : st2 oV = v' := by
            rw [hst2, sbUpd_self]
          have eg := hCg st2 (hst2_ne oO1 (by decide) (by decide) (by decide))
            (hst2_ne oO2 (by decide) (by decide) (by decide))
            (hst2_ne oBa (by decide) (by decide) (by decide))
            (hst2_ne oPw (by decide) (by decide) (by decide))
            (hst2_ne oS1 (by decide) (by decide) (by decide))
            (hst2_ne oS2 (by decide) (by decide) (by decide))
          simp only [hst2_x, hst2_g, Bool.false_eq_true, ↓reduceIte] at eg
          have hxg_M : x.length + g'.length + 2 ≤ M := by dsimp [M]; omega
          have hCg_bd : Cg * (x.length + g'.length + 2) ^ Dg ≤ Cg * M ^ Dtot :=
            Nat.mul_le_mul_left Cg (le_trans (Nat.pow_le_pow_left hxg_M Dg)
              (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))
          have h20ab : 20 * pkt.length + 20 * rem.length + 62 ≤ 100 * M ^ Dtot :=
            le_trans (show 20 * pkt.length + 20 * rem.length + 62 ≤ 100 * M by dsimp [M]; omega)
              (Nat.mul_le_mul_left 100 hMD)
          by_cases hglen : g'.length = c_out * (x.length + 1) ^ k_out
          · have hif_eg : (if decide (g'.length = c_out * (x.length + 1) ^ k_out) then (0 : Fin 2) else 1) = 0 := by
              simp [hglen]
            rw [hif_eg] at eg
            have ed := hCd st2 hst2_zero (hst2_ne oArg (by decide) (by decide) (by decide))
              (hst2_ne oS1 (by decide) (by decide) (by decide))
            rw [hst2_x, hst2_g] at ed
            have hCd_bd : Cd * (x.length + g'.length + 2) ^ Dd ≤ Cd * M ^ Dtot :=
              Nat.mul_le_mul_left Cd (le_trans (Nat.pow_le_pow_left hxg_M Dd)
                (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _))))
            by_cases hdev : BinaryMachine.evaluate p_d (pairPacket x g')
                (bmClock cd kd (pairPacket x g')) = some true
            · simp only [hdev, decide_true, ↓reduceIte] at ed
              have e1n := sb_pushLenOnes (by decide : oX ≠ o1n)
                (by decide : oX ≠ oS1) (by decide : o1n ≠ oS1) st2
                (hst2_ne oS1 (by decide) (by decide) (by decide))
              rw [hst2_x] at e1n
              let s3 := sbUpd st2 o1n (List.replicate x.length true ++ st2 o1n)
              have hs3_1n : s3 o1n = List.replicate x.length true := by
                simp [s3, hst2_ne o1n (by decide) (by decide) (by decide)]
              have hs3_q : s3 oQ = [] := by
                dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide)]
                exact hst2_ne oQ (by decide) (by decide) (by decide)
              have hs3_s1 : s3 oS1 = [] := by
                dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide)]
                exact hst2_ne oS1 (by decide) (by decide) (by decide)
              have hs3_g : s3 oG = g' := by
                dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide)]; exact hst2_g
              have eqpk := sb_packPair (by decide : o1n ≠ oQ) (by decide : o1n ≠ oS1)
                (by decide : oG ≠ oQ) (by decide : oG ≠ oS1) (by decide : oQ ≠ oS1) s3 hs3_s1
              rw [hs3_1n, hs3_g, List.length_replicate] at eqpk
              let q := pairPacket (List.replicate x.length true) g'
              let s4 := sbUpd s3 oQ (pairProof (List.replicate x.length true) g' ++ s3 oQ)
              have hs4_q : s4 oQ = q := by simp [s4, hs3_q, q, pairPacket]
              have hs4_v : s4 oV = v' := by
                dsimp [s4, s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                exact hst2_v
              have hs4_ne : ∀ r : Fin 30, r ≠ oX → r ≠ oG → r ≠ oV → r ≠ o1n → r ≠ oQ →
                  s4 r = [] := fun r hrx hrg hrv hr1 hrq => by
                dsimp [s4, s3]; rw [upd_ne _ _ hrq, upd_ne _ _ hr1]
                exact hst2_ne r hrx hrg hrv
              have ev := hCv s4
                (hs4_ne oO1 (by decide) (by decide) (by decide) (by decide) (by decide))
                (hs4_ne oO2 (by decide) (by decide) (by decide) (by decide) (by decide))
                (hs4_ne oBa (by decide) (by decide) (by decide) (by decide) (by decide))
                (hs4_ne oPw (by decide) (by decide) (by decide) (by decide) (by decide))
                (hs4_ne oS1 (by decide) (by decide) (by decide) (by decide) (by decide))
                (hs4_ne oS2 (by decide) (by decide) (by decide) (by decide) (by decide))
              simp only [hs4_q, hs4_v, ↓reduceIte] at ev
              have hq_len : q.length = 2 * x.length + g'.length + 1 := by
                dsimp [q]; rw [pairPacket_length, List.length_replicate]
              have hqv_M : q.length + v'.length + 2 ≤ 4 * M := by
                rw [hq_len]; dsimp [M]; omega
              have hCv_bd : Cv * (q.length + v'.length + 2) ^ Dv ≤
                  Cv * 4 ^ Dv * M ^ Dtot := by
                have hp1 := Nat.pow_le_pow_left hqv_M Dv
                rw [Nat.mul_pow] at hp1
                have hp2 : M ^ Dv ≤ M ^ Dtot := Nat.pow_le_pow_right hM1
                  (le_trans (le_max_left _ _) (le_max_right _ _))
                have hp3 := Nat.mul_le_mul_left Cv (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
                simpa [Nat.mul_assoc] using hp3
              have h1n_cost : 7 * x.length + 7 + (14 * x.length + 7 * g'.length + 20) ≤
                  30 * M ^ Dtot :=
                le_trans (show 7 * x.length + 7 + (14 * x.length + 7 * g'.length + 20) ≤
                  30 * M by dsimp [M]; omega) (Nat.mul_le_mul_left 30 hMD)
              by_cases hvle : v'.length ≤ cu * (q.length + 1) ^ ku
              · simp only [hvle, decide_true, ↓reduceIte] at ev
                have earg := sb_packPair (by decide : oQ ≠ oArg) (by decide : oQ ≠ oS1)
                  (by decide : oV ≠ oArg) (by decide : oV ≠ oS1) (by decide : oArg ≠ oS1)
                  s4 (hs4_ne oS1 (by decide) (by decide) (by decide) (by decide) (by decide))
                rw [hs4_q, hs4_v] at earg
                let s5 := sbUpd s4 oArg (pairProof q v' ++ s4 oArg)
                have hs5_arg : s5 oArg = pairPacket q v' := by
                  simp [s5, hs4_ne oArg (by decide) (by decide) (by decide) (by decide) (by decide),
                    pairPacket]
                have hs5_zero : ∀ r : Fin 30, r.val < 12 → s5 r = [] := fun r hr => by
                  dsimp [s5]; rw [upd_ne _ _ (fin_ne_of_lt hr (by decide))]
                  exact hs4_ne r (fin_ne_of_lt hr (by decide)) (fin_ne_of_lt hr (by decide))
                    (fin_ne_of_lt hr (by decide)) (fin_ne_of_lt hr (by decide))
                    (fin_ne_of_lt hr (by decide))
                have en := hCn s5 hs5_zero
                rw [hs5_arg] at en
                have harg_M : (pairPacket q v').length + 2 ≤ 7 * M := by
                  rw [pairPacket_length, hq_len]; dsimp [M]; omega
                have hCn_bd : Cn * ((pairPacket q v').length + 2) ^ Dn ≤
                    Cn * 7 ^ Dn * M ^ Dtot := by
                  have hp1 := Nat.pow_le_pow_left harg_M Dn
                  rw [Nat.mul_pow] at hp1
                  have hp2 : M ^ Dn ≤ M ^ Dtot := Nat.pow_le_pow_right hM1
                    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
                  have hp3 := Nat.mul_le_mul_left Cn (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
                  simpa [Nat.mul_assoc] using hp3
                have harg_cost : 14 * q.length + 7 * v'.length + 20 ≤ 70 * M ^ Dtot :=
                  le_trans (by rw [hq_len]; dsimp [M]; omega) (Nat.mul_le_mul_left 70 hMD)
                have hbody_bd : (20 * pkt.length + 30) + ((20 * rem.length + 30) +
                    (Cg * (x.length + g'.length + 2) ^ Dg +
                    (Cd * (x.length + g'.length + 2) ^ Dd +
                    (7 * x.length + 7 + (14 * x.length + 7 * g'.length + 20 +
                    (Cv * (q.length + v'.length + 2) ^ Dv + ((14 * q.length + 7 * v'.length + 20) +
                    (Cn * ((pairPacket q v').length + 2) ^ Dn + 1)))))))) ≤
                    Ctot * M ^ Dtot := by
                  dsimp [Ctot]
                  have hCeq : (Cg + Cd + Cv * 4 ^ Dv + Cn * 7 ^ Dn + 220) * M ^ Dtot =
                      Cg * M ^ Dtot + Cd * M ^ Dtot + Cv * 4 ^ Dv * M ^ Dtot +
                        Cn * 7 ^ Dn * M ^ Dtot + 220 * M ^ Dtot := by ring
                  have h200 : 200 * M ^ Dtot ≤ 220 * M ^ Dtot := Nat.mul_le_mul_right _ (by decide)
                  rw [hCeq]; omega
                cases hevnt : BinaryMachine.evaluate p_nt (pairPacket q v')
                    (bmClock ct_nt kt_nt (pairPacket q v')) with
                | none =>
                    rw [hevnt] at en
                    have hf : omSynthFn p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku pkt =
                        true := by
                      simp [omSynthFn, hup1, hup2, hglen, hdev, hevnt, q]
                    rw [hf]
                    refine ⟨s5, sb_weaken (by
                      dsimp only [omSynthBody]
                      exact sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 eg (sb_seq2_0 ed
                        (sb_seq1 e1n (sb_seq1 eqpk (sb_seq2_0 ev (sb_seq1 earg
                          (sb_seq3_2 (B₀ := sbRet 0) (B₁ := sbRet 1) en
                            (sb_ret (1 : Fin 2) s5)))))))))) hbody_bd⟩
                | some b =>
                    cases b
                    · rw [hevnt] at en
                      have hf : omSynthFn p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku pkt =
                          true := by
                        simp [omSynthFn, hup1, hup2, hglen, hdev, hevnt, q]
                      rw [hf]
                      refine ⟨s5, sb_weaken (by
                        dsimp only [omSynthBody]
                        exact sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 eg (sb_seq2_0 ed
                          (sb_seq1 e1n (sb_seq1 eqpk (sb_seq2_0 ev (sb_seq1 earg
                            (sb_seq3_1 (B₀ := sbRet 0) (B₂ := sbRet 1) en
                              (sb_ret (1 : Fin 2) s5)))))))))) hbody_bd⟩
                    · rw [hevnt] at en
                      have hf : omSynthFn p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku pkt =
                          false := by
                        have hvle'' : v'.length ≤
                            cu * (2 * x.length + c_out * (x.length + 1) ^ k_out + 1 + 1) ^ ku := by
                          rwa [hq_len, hglen] at hvle
                        have hevnt' : BinaryMachine.evaluate p_nt
                            (pairPacket (pairPacket (List.replicate x.length true) g') v')
                            (bmClock ct_nt kt_nt
                              (pairPacket (pairPacket (List.replicate x.length true) g') v')) =
                            some true := hevnt
                        simp [omSynthFn, hup1, hup2, hglen, hdev, hvle'', hevnt']
                      rw [hf]
                      refine ⟨s5, sb_weaken (by
                        dsimp only [omSynthBody]
                        exact sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 eg (sb_seq2_0 ed
                          (sb_seq1 e1n (sb_seq1 eqpk (sb_seq2_0 ev (sb_seq1 earg
                            (sb_seq3_0 (B₁ := sbRet 1) (B₂ := sbRet 1) en
                              (sb_ret (0 : Fin 2) s5)))))))))) hbody_bd⟩
              · simp only [hvle, decide_false] at ev
                have hf : omSynthFn p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku pkt =
                    true := by
                  have hvle'' : ¬ v'.length ≤
                      cu * (2 * x.length + c_out * (x.length + 1) ^ k_out + 1 + 1) ^ ku := by
                    rwa [hq_len, hglen] at hvle
                  simp [omSynthFn, hup1, hup2, hglen, hdev, hvle'']
                rw [hf]
                refine ⟨s4, sb_weaken (by
                  dsimp only [omSynthBody]
                  exact sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 eg (sb_seq2_0 ed
                    (sb_seq1 e1n (sb_seq1 eqpk (sb_seq2_1 ev (sb_ret (1 : Fin 2) s4)))))))) ?_⟩
                dsimp [Ctot]
                have hCeq : (Cg + Cd + Cv * 4 ^ Dv + Cn * 7 ^ Dn + 220) * M ^ Dtot =
                    Cg * M ^ Dtot + Cd * M ^ Dtot + Cv * 4 ^ Dv * M ^ Dtot +
                      Cn * 7 ^ Dn * M ^ Dtot + 220 * M ^ Dtot := by ring
                have h130 : 130 * M ^ Dtot ≤ 220 * M ^ Dtot := Nat.mul_le_mul_right _ (by decide)
                rw [hCeq]; omega
            · simp only [hdev, decide_false] at ed
              have hf : omSynthFn p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku pkt = false := by
                simp [omSynthFn, hup1, hup2, hglen, hdev]
              rw [hf]
              refine ⟨st2, sb_weaken (by
                dsimp only [omSynthBody]
                exact sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 eg
                  (sb_seq2_1 ed (sb_ret (0 : Fin 2) st2))))) ?_⟩
              dsimp [Ctot]
              have hCeq : (Cg + Cd + Cv * 4 ^ Dv + Cn * 7 ^ Dn + 220) * M ^ Dtot =
                  Cg * M ^ Dtot + Cd * M ^ Dtot + Cv * 4 ^ Dv * M ^ Dtot +
                    Cn * 7 ^ Dn * M ^ Dtot + 220 * M ^ Dtot := by ring
              have h100 : 100 * M ^ Dtot ≤ 220 * M ^ Dtot := Nat.mul_le_mul_right _ (by decide)
              rw [hCeq]; omega
          · simp only [hglen, decide_false] at eg
            have hf : omSynthFn p_d cd kd p_nt ct_nt kt_nt c_out k_out cu ku pkt = false := by
              simp [omSynthFn, hup1, hup2, hglen]
            rw [hf]
            refine ⟨st2, sb_weaken (by
              dsimp only [omSynthBody]
              exact sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 eg (sb_ret (0 : Fin 2) st2)))) ?_⟩
            dsimp [Ctot]
            have hCeq : (Cg + Cd + Cv * 4 ^ Dv + Cn * 7 ^ Dn + 220) * M ^ Dtot =
                Cg * M ^ Dtot + Cd * M ^ Dtot + Cv * 4 ^ Dv * M ^ Dtot +
                  Cn * 7 ^ Dn * M ^ Dtot + 220 * M ^ Dtot := by ring
            have h100 : 100 * M ^ Dtot ≤ 220 * M ^ Dtot := Nat.mul_le_mul_right _ (by decide)
            rw [hCeq]; omega

/-- Every `OUGTD[X, coONP, P]` language (for any oracle class `X`) lies in `InBM_OM`
by taking the slice-wide guess `g_n = a_n` and co-witness `v_n = u_m` for the unique
accepted advice word (`TR26-352` Section 2.2). -/
theorem inBM_OUGTD_coONP_implies_inBM_OM
    {X : (Word → Bool) → (Word → Bool) → Prop} {L : Word → Bool}
    (h : InBM_OUGTD_OracleClass X (fun T => InBM_ONP (fun z => !T z)) InBM_P_Clocked L) :
    InBM_OM L := by
  rcases h with ⟨O_yes, O_no, G, T, D, _hdisj, _hX, hT_coONP, hD_P, hspec⟩
  rcases hT_coONP with ⟨p_nt, cu, ku, ct_nt, kt_nt, hnt⟩
  rcases hD_P with ⟨p_d, cd, kd, hpD⟩
  obtain ⟨C, Dp, hbody⟩ := omSynthBody_spec p_d cd kd p_nt ct_nt kt_nt G.c_out G.k_out cu ku
  obtain ⟨p_T, ct_T, kt_T, hpT⟩ := sbCompileDecider 15
    (omSynthBody p_d cd kd p_nt ct_nt kt_nt G.c_out G.k_out cu ku)
    (omSynthFn p_d cd kd p_nt ct_nt kt_nt G.c_out G.k_out cu ku) C Dp hbody
  let cv := cu * (G.c_out + 3) ^ ku
  let kv := ku * max G.k_out 1
  refine ⟨p_d, p_T, G.c_out, G.k_out, cv, kv, cd, kd, ct_T, kt_T, fun n => ?_⟩
  obtain ⟨huniq, _hagree, hdec⟩ := hspec n
  obtain ⟨a_n, ⟨ha_len, ha_T⟩, ha_uniq⟩ := huniq
  let len := G.outLen (List.replicate n true)
  let m := 2 * n + len + 1
  obtain ⟨u_m, hu_len, hu_spec⟩ := hnt m
  have hu_bd : u_m.length ≤ cv * (n + 1) ^ kv := by
    have hm1 : m + 1 ≤ (G.c_out + 3) * (n + 1) ^ max G.k_out 1 := by
      have h1k : 1 ≤ (n + 1) ^ max G.k_out 1 := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hn_le : n + 1 ≤ (n + 1) ^ max G.k_out 1 := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right G.k_out 1)
      have hk_le : (n + 1) ^ G.k_out ≤ (n + 1) ^ max G.k_out 1 :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left G.k_out 1)
      have hlen_le : len ≤ G.c_out * (n + 1) ^ max G.k_out 1 := by
        dsimp [len, ClockedOracleTransducer.outLen]
        rw [List.length_replicate]
        exact Nat.mul_le_mul_left G.c_out hk_le
      have hr : (G.c_out + 3) * (n + 1) ^ max G.k_out 1 =
          G.c_out * (n + 1) ^ max G.k_out 1 + 3 * (n + 1) ^ max G.k_out 1 := by ring
      dsimp [m]; omega
    have hpow := Nat.pow_le_pow_left hm1 ku
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    dsimp [cv, kv]
    rw [Nat.mul_comm ku (max G.k_out 1)]
    exact le_trans hu_len (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cu hpow)
  have ha_bd : a_n.length ≤ G.c_out * (n + 1) ^ G.k_out := by
    dsimp [ClockedOracleTransducer.outLen] at ha_len
    simp only [List.length_replicate] at ha_len
    omega
  refine ⟨a_n, u_m, ha_bd, hu_bd, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have hDx := hdec a_n ha_len ha_T x hx
    rw [hpD (pairPacket x a_n), hDx]
  · intro hLx v' _hv'
    have hDx : BinaryMachine.evaluate p_d (pairPacket x a_n)
        (bmClock cd kd (pairPacket x a_n)) = some true := by
      rw [hpD (pairPacket x a_n), hdec a_n ha_len ha_T x hx, hLx]
    have hqa_len : (pairPacket (List.replicate x.length true) a_n).length = m := by
      rw [pairPacket_length, List.length_replicate, hx]; exact congrArg (2 * n + · + 1) ha_len
    have hqa_F : (!T (pairPacket (List.replicate x.length true) a_n)) = false := by
      rw [hx, ha_T]; rfl
    have hT_ev := hpT (triplePacket x a_n v')
    have hf : omSynthFn p_d cd kd p_nt ct_nt kt_nt G.c_out G.k_out cu ku
        (triplePacket x a_n v') = true := by
      simp only [omSynthFn, triplePacket, unpackPairProof_pairProof]
      have ha_eq : a_n.length = G.c_out * (x.length + 1) ^ G.k_out := by
        simpa [ClockedOracleTransducer.outLen, List.length_replicate, hx] using ha_len
      simp only [ha_eq, decide_true, ↓reduceIte, hDx]
      by_cases hvq : v'.length ≤ cu * ((pairPacket (List.replicate x.length true) a_n).length + 1) ^ ku
      · simp only [hvq, decide_true, ↓reduceIte]
        have hnt_f := (hu_spec (pairPacket (List.replicate x.length true) a_n) hqa_len).2
          hqa_F v' (hqa_len ▸ hvq)
        simp [hnt_f]
      · have hvq' : ¬ v'.length ≤ cu * (2 * x.length + a_n.length + 1 + 1) ^ ku := by
          rw [pairPacket_length, List.length_replicate] at hvq; exact hvq
        simp [hvq']
    simpa [hf] using hT_ev
  · intro hLf g' _hg'
    have hT_ev := hpT (triplePacket x g' u_m)
    have hf : omSynthFn p_d cd kd p_nt ct_nt kt_nt G.c_out G.k_out cu ku
        (triplePacket x g' u_m) = false := by
      simp only [omSynthFn, triplePacket, unpackPairProof_pairProof]
      by_cases hgl : g'.length = G.c_out * (x.length + 1) ^ G.k_out
      · simp only [hgl, decide_true, ↓reduceIte]
        by_cases hga : g' = a_n
        · have hDx : BinaryMachine.evaluate p_d (pairPacket x g')
              (bmClock cd kd (pairPacket x g')) = some false := by
            rw [hga, hpD (pairPacket x a_n), hdec a_n ha_len ha_T x hx, hLf]
          simp [hDx]
        · by_cases hdv : BinaryMachine.evaluate p_d (pairPacket x g')
              (bmClock cd kd (pairPacket x g')) = some true
          · simp only [hdv, decide_true, ↓reduceIte]
            have hqg_len : (pairPacket (List.replicate x.length true) g').length = m := by
              rw [pairPacket_length, List.length_replicate, hx]
              have hgl' : g'.length = len := by
                dsimp [len, ClockedOracleTransducer.outLen]; rw [List.length_replicate, ← hx]; exact hgl
              exact congrArg (2 * n + · + 1) hgl'
            have hTg_F : (!T (pairPacket (List.replicate x.length true) g')) = true := by
              cases hT : T (pairPacket (List.replicate x.length true) g')
              · rfl
              · exfalso
                have hgl' : g'.length = len := by
                  dsimp [len, ClockedOracleTransducer.outLen]; rw [List.length_replicate, ← hx]; exact hgl
                exact hga (ha_uniq g' ⟨hgl', by rw [← hx]; exact hT⟩)
            have hnt_t := (hu_spec (pairPacket (List.replicate x.length true) g') hqg_len).1
              hTg_F
            have hu_len' : u_m.length ≤ cu * (2 * x.length + g'.length + 1 + 1) ^ ku := by
              have hgl' : g'.length = len := by
                dsimp [len, ClockedOracleTransducer.outLen]
                rw [List.length_replicate, ← hx]
                exact hgl
              simpa [m, hgl', hx] using hu_len
            simp [hu_len', hnt_t]
          · simp [hdv]
      · simp [hgl]
    simpa [hf] using hT_ev

/-- Every `OUM` language belongs to `InBM_OM` (`OUM ⊆ OM`, Hirsch `TR26-352` Section 2). -/
theorem inBM_OUM_subset_inBM_OM {L : Word → Bool} (h : InBM_OUM L) : InBM_OM L :=
  inBM_OUGTD_coONP_implies_inBM_OM h

end OUMToOM

/-! ## Section 3: `OGTD[ONP] ⊆ P^{ONP}` and `TR26-352` Corollary 5.3 -/

section OGTDToPONP

private def splitSlotsFn (Q : Nat) (hQ1 : 1 ≤ Q) (u : Word) (i : Nat) : Nat × Word :=
  if h : Q ≤ u.length then
    splitSlotsFn Q hQ1 (u.drop Q) (i + 1)
  else
    (i, u)
termination_by u.length
decreasing_by
  simp only [List.length_drop]
  omega

private theorem splitSlotsFn_bounds (Q : Nat) (hQ1 : 1 ≤ Q) :
    ∀ (m : Nat) (u : Word) (i : Nat), u.length ≤ m →
      (splitSlotsFn Q hQ1 u i).1 ≤ i + u.length ∧
      (splitSlotsFn Q hQ1 u i).2.length ≤ u.length ∧
      (splitSlotsFn Q hQ1 u i).2.length < Q := by
  intro m
  induction m with
  | zero =>
      intro u i hm
      have hu : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)
      subst hu
      rw [splitSlotsFn]
      split
      · omega
      · exact ⟨Nat.le_refl i, by simp, hQ1⟩
  | succ m ih =>
      intro u i hm
      rw [splitSlotsFn]
      split
      · next hle =>
          have hdrop : (u.drop Q).length ≤ m := by simp only [List.length_drop]; omega
          have hr := ih (u.drop Q) (i + 1) hdrop
          simp only [List.length_drop] at hr
          exact ⟨le_trans hr.1 (by omega), le_trans hr.2.1 (by omega), hr.2.2⟩
      · next hlt =>
          exact ⟨Nat.le_add_right i u.length, le_rfl, Nat.lt_of_not_ge hlt⟩

private theorem splitSlotsFn_append_mul (Q : Nat) (hQ1 : 1 ≤ Q) :
    ∀ (k : Nat) (pre rem : Word) (i : Nat),
      pre.length = k * Q → rem.length < Q →
      splitSlotsFn Q hQ1 (pre ++ rem) i = (i + k, rem) := by
  intro k
  induction k with
  | zero =>
      intro pre rem i hpre hrem
      have hpn : pre = [] := List.eq_nil_of_length_eq_zero (by simpa using hpre)
      subst hpn
      rw [splitSlotsFn, List.nil_append]
      split
      · omega
      · simp
  | succ k ih =>
      intro pre rem i hpre hrem
      have hQp : Q ≤ pre.length := by rw [hpre, Nat.succ_mul]; omega
      have hle : Q ≤ (pre ++ rem).length := by simp only [List.length_append]; omega
      rw [splitSlotsFn]
      simp only [hle, ↓reduceDIte]
      rw [List.drop_append_of_le_length hQp]
      have hdp : (pre.drop Q).length = k * Q := by
        rw [List.length_drop, hpre, Nat.succ_mul]; omega
      rw [ih (pre.drop Q) rem (i + 1) hdp hrem]
      ext
      · simp; omega
      · simp

private noncomputable def combQueryFn (G : ClockedOracleTransducer)
    (cQ_slot kQ_slot : Nat) (hQ1 : 1 ≤ cQ_slot) (x ans : Word) : Word :=
  let Q_slot := cQ_slot * (x.length + 1) ^ kQ_slot
  have hQs : 1 ≤ Q_slot := Nat.mul_pos hQ1 (Nat.one_le_pow _ _ (Nat.succ_pos _))
  let sp := splitSlotsFn Q_slot hQs ans 0
  let pktI := pairPacket (List.replicate x.length true) (List.replicate sp.1 true)
  if sp.2.length < G.mach.queryCount pktI then
    bmBuildQuery G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
      (G.mach.maxQueryLen pktI) pktI sp.2
  else []

private theorem combQueryFn_length_le (G : ClockedOracleTransducer)
    (cQ_slot kQ_slot : Nat) (hQ1 : 1 ≤ cQ_slot) (x ans : Word) :
    (combQueryFn G cQ_slot kQ_slot hQ1 x ans).length ≤
      G.mach.cL * 2 ^ G.mach.kL * (x.length + ans.length + 2) ^ G.mach.kL := by
  dsimp [combQueryFn]
  set Q_slot := cQ_slot * (x.length + 1) ^ kQ_slot
  have hQs : 1 ≤ Q_slot := Nat.mul_pos hQ1 (Nat.one_le_pow _ _ (Nat.succ_pos _))
  set sp := splitSlotsFn Q_slot hQs ans 0
  set pktI := pairPacket (List.replicate x.length true) (List.replicate sp.1 true)
  split
  · have hsp : sp.1 ≤ 0 + ans.length := (splitSlotsFn_bounds Q_slot hQs ans.length ans 0 le_rfl).1
    have hpkt : pktI.length + 1 ≤ 2 * (x.length + ans.length + 2) := by
      dsimp [pktI]
      rw [pairPacket_length, List.length_replicate, List.length_replicate]
      omega
    have hbq := UniformOUP.bmBuildQuery_length_le G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
      (G.mach.maxQueryLen pktI) pktI sp.2
    have hp1 := Nat.pow_le_pow_left hpkt G.mach.kL
    rw [Nat.mul_pow] at hp1
    exact le_trans hbq (by
      simpa [ClockedOracleMachine.maxQueryLen, Nat.mul_assoc] using
        Nat.mul_le_mul_left G.mach.cL hp1)
  · simp

private abbrev qX : Fin 36 := ⟨12, by omega⟩
private abbrev qAns : Fin 36 := ⟨13, by omega⟩
private abbrev qQuery : Fin 36 := ⟨14, by omega⟩
private abbrev qCnt : Fin 36 := ⟨15, by omega⟩
private abbrev qBase : Fin 36 := ⟨16, by omega⟩
private abbrev qPow : Fin 36 := ⟨17, by omega⟩
private abbrev qScr1 : Fin 36 := ⟨18, by omega⟩
private abbrev qScr2 : Fin 36 := ⟨19, by omega⟩
private abbrev qRemLen : Fin 36 := ⟨20, by omega⟩
private abbrev qQi : Fin 36 := ⟨21, by omega⟩
private abbrev q1n : Fin 36 := ⟨22, by omega⟩
private abbrev qIdx : Fin 36 := ⟨23, by omega⟩
private abbrev qSrc : Fin 36 := ⟨24, by omega⟩
private abbrev qSlotRev : Fin 36 := ⟨25, by omega⟩
private abbrev qSaveX : Fin 36 := ⟨26, by omega⟩
private abbrev qSaveAns : Fin 36 := ⟨27, by omega⟩
private abbrev qPktI : Fin 36 := ⟨28, by omega⟩

private def sbQBuild (G : ClockedOracleTransducer) (cQ_slot kQ_slot : Nat) :
    StackBlock 36 1 :=
  let splitBody : StackBlock 36 2 :=
    sbSeq1 (sbPolyP 36 cQ_slot kQ_slot 1 qX qCnt qBase qPow qScr1 qScr2)
      (sbSeq2 (sbPopBits 36 qCnt qSrc qSlotRev qScr1)
        (sbSeq1 (sbClear 36 qSlotRev) (sbSeq1 (.push qIdx true) (sbRet 1)))
        (sbRet 0))
  let doQuery : StackBlock 36 1 :=
    sbSeq1 (sbMoveWord 36 qX qSaveX qScr1)
      (sbSeq1 (sbMoveWord 36 qAns qSaveAns qScr1)
        (sbSeq1 (sbMoveWord 36 qPktI qX qScr1)
          (sbSeq1 (sbMoveWord 36 qSlotRev qAns qScr1)
            (sbSeq1 (sbBuildQuery G.mach 13)
              (sbSeq1 (sbClear 36 qX)
                (sbSeq1 (sbClear 36 qAns)
                  (sbSeq1 (sbMoveWord 36 qSaveX qX qScr1)
                    (sbMoveWord 36 qSaveAns qAns qScr1))))))))
  let noQuery : StackBlock 36 1 :=
    sbSeq1 (sbClear 36 qPktI) (sbClear 36 qSlotRev)
  sbSeq1 (sbCopyWord 36 qAns qSrc qScr1)
    (sbSeq1 (.loop splitBody)
      (sbSeq1 (sbPushLenOnes 36 qX q1n qScr1)
        (sbSeq1 (sbPackPair 36 q1n qIdx qPktI qScr1)
          (sbSeq1 (sbClear 36 q1n)
            (sbSeq1 (sbClear 36 qIdx)
              (sbSeq1 (sbPolyP 36 G.mach.cQ G.mach.kQ 1 qPktI qQi qBase qPow qScr1 qScr2)
                (sbSeq1 (sbPushLenOnes 36 qSlotRev qRemLen qScr1)
                  (sbSeq1 (.push qRemLen true)
                    (sbSeq2 (sbUnaryLeClean 36 qRemLen qQi qScr1)
                      doQuery noQuery)))))))))

private theorem sbQBuild_spec (G : ClockedOracleTransducer)
    (cQ_slot kQ_slot : Nat) (hQ1 : 1 ≤ cQ_slot) :
    ∃ C D : Nat, ∀ st : SBState 36,
      (∀ r : Fin 36, r.val < 12 → st r = []) →
      (∀ r : Fin 36, 14 ≤ r.val → st r = []) →
      SB (sbQBuild G cQ_slot kQ_slot) st 0
        (sbUpd st ⟨14, by omega⟩
          (combQueryFn G cQ_slot kQ_slot hQ1 (st ⟨12, by omega⟩) (st ⟨13, by omega⟩)))
        (C * ((st ⟨12, by omega⟩).length + (st ⟨13, by omega⟩).length + 2) ^ D) := by
  obtain ⟨Cp1, Dp1, hPp1⟩ := sb_polyP_poly (k := 36) cQ_slot kQ_slot 1 (by omega)
    (rX := qX) (rOut := qCnt) (rBase := qBase) (rPow := qPow) (rScr1 := qScr1) (rScr2 := qScr2)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨Cp2, Dp2, hPp2⟩ := sb_polyP_poly (k := 36) G.mach.cQ G.mach.kQ 1 (by omega)
    (rX := qPktI) (rOut := qQi) (rBase := qBase) (rPow := qPow) (rScr1 := qScr1) (rScr2 := qScr2)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨Cbq, Dbq, hBQ⟩ := sb_buildQuery G.mach 13
  let C_split := Cp1 + 10 * cQ_slot + 20
  let D_split := max Dp1 (max kQ_slot 1)
  let Dtot := max (D_split + 1) (max Dp2 (max Dbq (max G.mach.kQ 1)))
  let Ctot := C_split + Cp2 * 2 ^ Dp2 + 4 * G.mach.cQ * 2 ^ G.mach.kQ +
    Cbq * 3 ^ Dbq + 250
  refine ⟨Ctot, Dtot, fun st hlt12 hge14 => ?_⟩
  let x := st qX
  let ans := st qAns
  let M := x.length + ans.length + 2
  change SB (sbQBuild G cQ_slot kQ_slot) st 0
    (sbUpd st qQuery (combQueryFn G cQ_slot kQ_slot hQ1 x ans)) (Ctot * M ^ Dtot)
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have h1D : 1 ≤ M ^ Dtot := Nat.one_le_pow _ _ hM1
  have hMD : M ≤ M ^ Dtot := by
    simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ Dtot by dsimp [Dtot]; omega)
  let Q_slot := cQ_slot * (x.length + 1) ^ kQ_slot
  have hQs1 : 1 ≤ Q_slot := Nat.mul_pos hQ1 (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hQs_bd : Q_slot ≤ cQ_slot * M ^ D_split := by
    have h1 : x.length + 1 ≤ M := by dsimp [M]; omega
    have h2 := Nat.pow_le_pow_left h1 kQ_slot
    have h3 : M ^ kQ_slot ≤ M ^ D_split :=
      Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))
    exact Nat.mul_le_mul_left cQ_slot (le_trans h2 h3)
  have ecopy := sb_copyWord (src := qAns) (dst := qSrc) (scr := qScr1) (by decide)
    (by decide) (by decide) st (hge14 qScr1 (by decide))
  let s1 := sbUpd st qSrc (ans ++ st qSrc)
  have hs1_src : s1 qSrc = ans := by simp [s1, hge14 qSrc (by decide), ans]
  have hs1_x : s1 qX = x := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]
  have hs1_ans : s1 qAns = ans := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]
  have hs1_clean : ∀ r : Fin 36, r.val < 12 → s1 r = [] := fun r hr => by
    dsimp [s1]; rw [sbUpd_val_ne _ _ (by simp; omega)]; exact hlt12 r hr
  have hs1_empty : ∀ r : Fin 36, 14 ≤ r.val → r ≠ qSrc → s1 r = [] := fun r hr hne => by
    dsimp [s1]; rw [upd_ne _ _ hne]; exact hge14 r hr
  let splitBody : StackBlock 36 2 :=
    sbSeq1 (sbPolyP 36 cQ_slot kQ_slot 1 qX qCnt qBase qPow qScr1 qScr2)
      (sbSeq2 (sbPopBits 36 qCnt qSrc qSlotRev qScr1)
        (sbSeq1 (sbClear 36 qSlotRev) (sbSeq1 (.push qIdx true) (sbRet 1)))
        (sbRet 0))
  have hloop : ∀ (m : Nat) (u : Word) (i : Nat) (sa : SBState 36),
      u.length ≤ m → sa qX = x → sa qSrc = u → sa qIdx = List.replicate i true →
      sa qSlotRev = [] → (∀ r : Fin 36, r.val < 12 → sa r = []) →
      (∀ r : Fin 36, 14 ≤ r.val → r ≠ qSrc → r ≠ qIdx → sa r = []) →
      SB (.loop splitBody) sa 0
        (sbUpd (sbUpd (sbUpd sa qSrc []) qIdx
            (List.replicate (splitSlotsFn Q_slot hQs1 u i).1 true))
          qSlotRev (splitSlotsFn Q_slot hQs1 u i).2.reverse)
        ((u.length + 1) * (C_split * M ^ D_split)) := by
    intro m
    induction m with
    | zero =>
        intro u i sa hm haX haSrc haIdx haSR hlt hge
        have hu : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)
        subst hu
        have haSrc' : sa qSrc = [] := haSrc
        have ep1 := hPp1 sa (hge qCnt (by decide) (by decide) (by decide))
          (hge qBase (by decide) (by decide) (by decide))
          (hge qPow (by decide) (by decide) (by decide))
          (hge qScr1 (by decide) (by decide) (by decide))
          (hge qScr2 (by decide) (by decide) (by decide))
        rw [haX] at ep1
        let sA := sbUpd sa qCnt (List.replicate Q_slot true)
        have hpop := sb_popBits (k := 36) (rCnt := qCnt) (rSrc := qSrc)
          (rDstRev := qSlotRev) (rScr := qScr1) (by decide) sA
          (by dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide)]; exact hge qScr1 (by decide) (by decide) (by decide))
        have hsA_cnt : (sA qCnt).length = Q_slot := by simp [sA]
        have hsA_src : sA qSrc = [] := by
          dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide)]; exact haSrc'
        have hsA_sr : sA qSlotRev = [] := by
          dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide)]; exact haSR
        have hnot : ¬ Q_slot ≤ ([] : Word).length := by simp; omega
        rw [hsA_cnt, hsA_src, hsA_sr] at hpop
        simp only [hnot, ↓reduceIte, List.reverse_nil, List.append_nil] at hpop
        have hsplit0 : splitSlotsFn Q_slot hQs1 [] i = (i, []) := by
          rw [splitSlotsFn]
          split <;> first | omega | rfl
        have h_eq : sbUpd (sbUpd (sbUpd sA qCnt []) qSrc []) qSlotRev [] =
            sbUpd (sbUpd (sbUpd sa qSrc []) qIdx
              (List.replicate (splitSlotsFn Q_slot hQs1 [] i).1 true))
              qSlotRev (splitSlotsFn Q_slot hQs1 [] i).2.reverse := by
          rw [hsplit0]; funext r
          by_cases hr1 : r = qSlotRev; · subst hr1; simp [sbUpd]
          by_cases hr2 : r = qSrc; · subst hr2; simp [sbUpd, hr1]
          by_cases hr3 : r = qCnt; · subst hr3; simp [sbUpd, hr1, hr2, hge qCnt (by decide) (by decide) (by decide)]
          by_cases hr4 : r = qIdx; · subst hr4; simp [sA, sbUpd, hr1, hr2, hr3, haIdx]
          simp [sA, sbUpd, hr1, hr2, hr3, hr4]
        rw [h_eq] at hpop
        refine sb_weaken (sb_loop_exit (sb_seq1 ep1 (sb_seq2_1 hpop (sb_ret (0 : Fin 2) _)))) ?_
        have hCp1 : Cp1 * (x.length + 1) ^ Dp1 ≤ Cp1 * M ^ D_split :=
          Nat.mul_le_mul_left Cp1 (le_trans (Nat.pow_le_pow_left (by dsimp [M]; omega) Dp1)
            (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
        have h5 : 5 * Q_slot + 10 ≤ (10 * cQ_slot + 20) * M ^ D_split := by
          have h1s : 1 ≤ M ^ D_split := Nat.one_le_pow _ _ hM1
          have h1 : 5 * Q_slot ≤ 10 * (cQ_slot * M ^ D_split) := by omega
          have h2 : (10 * cQ_slot + 20) * M ^ D_split =
              10 * (cQ_slot * M ^ D_split) + 20 * M ^ D_split := by ring
          rw [h2]; omega
        have hCs : C_split * M ^ D_split =
            Cp1 * M ^ D_split + (10 * cQ_slot + 20) * M ^ D_split := by
          dsimp [C_split]; ring
        simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
        rw [hCs]; omega
    | succ m ih =>
        intro u i sa hm haX haSrc haIdx haSR hlt hge
        have ep1 := hPp1 sa (hge qCnt (by decide) (by decide) (by decide))
          (hge qBase (by decide) (by decide) (by decide))
          (hge qPow (by decide) (by decide) (by decide))
          (hge qScr1 (by decide) (by decide) (by decide))
          (hge qScr2 (by decide) (by decide) (by decide))
        rw [haX] at ep1
        let sA := sbUpd sa qCnt (List.replicate Q_slot true)
        have hpop := sb_popBits (k := 36) (rCnt := qCnt) (rSrc := qSrc)
          (rDstRev := qSlotRev) (rScr := qScr1) (by decide) sA
          (by dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide)]; exact hge qScr1 (by decide) (by decide) (by decide))
        have hsA_cnt : (sA qCnt).length = Q_slot := by simp [sA]
        have hsA_src : sA qSrc = u := by
          dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide)]; exact haSrc
        have hsA_sr : sA qSlotRev = [] := by
          dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide)]; exact haSR
        rw [hsA_cnt, hsA_src, hsA_sr] at hpop
        have hCp1 : Cp1 * (x.length + 1) ^ Dp1 ≤ Cp1 * M ^ D_split :=
          Nat.mul_le_mul_left Cp1 (le_trans (Nat.pow_le_pow_left (by dsimp [M]; omega) Dp1)
            (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
        have h1s : 1 ≤ M ^ D_split := Nat.one_le_pow _ _ hM1
        have h5Q : 5 * Q_slot + 10 ≤ (10 * cQ_slot + 20) * M ^ D_split := by
          have h1 : 5 * Q_slot ≤ 10 * (cQ_slot * M ^ D_split) := by omega
          have h2 : (10 * cQ_slot + 20) * M ^ D_split =
              10 * (cQ_slot * M ^ D_split) + 20 * M ^ D_split := by ring
          rw [h2]; omega
        have hCs : C_split * M ^ D_split =
            Cp1 * M ^ D_split + (10 * cQ_slot + 20) * M ^ D_split := by
          dsimp [C_split]; ring
        by_cases hle : Q_slot ≤ u.length
        · simp only [hle, ↓reduceIte, List.append_nil] at hpop
          let sB := sbUpd (sbUpd (sbUpd sA qCnt []) qSrc (u.drop Q_slot))
            qSlotRev (u.take Q_slot).reverse
          have eclr := sb_clear qSlotRev sB
          let sC := sbUpd sB qSlotRev []
          let sD := sbUpd sC qIdx (true :: sC qIdx)
          have hdrop : (u.drop Q_slot).length ≤ m := by
            simp only [List.length_drop]; omega
          have hsD_x : sD qX = x := by
            dsimp [sD, sC, sB, sA]
            rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide)]
            exact haX
          have hsD_src : sD qSrc = u.drop Q_slot := by
            dsimp [sD, sC, sB]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
            simp
          have hsD_idx : sD qIdx = List.replicate (i + 1) true := by
            dsimp [sD, sC, sB, sA]
            rw [sbUpd_self, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), haIdx, ← List.replicate_succ]
          have hsD_sr : sD qSlotRev = [] := by
            dsimp [sD, sC]; rw [sbUpd_val_ne _ _ (by decide)]; simp
          have hsD_lt : ∀ r : Fin 36, r.val < 12 → sD r = [] := fun r hr => by
            dsimp [sD, sC, sB, sA]
            rw [sbUpd_val_ne _ _ (by simp; omega), sbUpd_val_ne _ _ (by simp; omega),
              sbUpd_val_ne _ _ (by simp; omega), sbUpd_val_ne _ _ (by simp; omega),
              sbUpd_val_ne _ _ (by simp; omega), sbUpd_val_ne _ _ (by simp; omega)]
            exact hlt r hr
          have hsD_ge : ∀ r : Fin 36, 14 ≤ r.val → r ≠ qSrc → r ≠ qIdx → sD r = [] :=
            fun r hr hns hni => by
              dsimp [sD, sC, sB, sA]
              rw [upd_ne _ _ hni]
              by_cases hsr : r = qSlotRev; · subst hsr; simp
              by_cases hcnt : r = qCnt
              · subst hcnt; simp [hsr]
              rw [upd_ne _ _ hsr, upd_ne _ _ hsr, upd_ne _ _ hns, upd_ne _ _ hcnt,
                upd_ne _ _ hcnt]
              exact hge r hr hns hni
          have hih := ih (u.drop Q_slot) (i + 1) sD hdrop hsD_x hsD_src hsD_idx hsD_sr
            hsD_lt hsD_ge
          have hsp_eq : splitSlotsFn Q_slot hQs1 u i =
              splitSlotsFn Q_slot hQs1 (u.drop Q_slot) (i + 1) := by
            conv_lhs => rw [splitSlotsFn]
            simp [hle]
          have hf_eq : sbUpd (sbUpd (sbUpd sD qSrc [])
                qIdx (List.replicate (splitSlotsFn Q_slot hQs1 (u.drop Q_slot) (i + 1)).1 true))
                qSlotRev (splitSlotsFn Q_slot hQs1 (u.drop Q_slot) (i + 1)).2.reverse =
              sbUpd (sbUpd (sbUpd sa qSrc [])
                qIdx (List.replicate (splitSlotsFn Q_slot hQs1 u i).1 true))
                qSlotRev (splitSlotsFn Q_slot hQs1 u i).2.reverse := by
            rw [hsp_eq]; funext r
            by_cases hr1 : r = qSlotRev; · subst hr1; simp [sbUpd]
            by_cases hr2 : r = qIdx; · subst hr2; simp [sbUpd, hr1]
            by_cases hr3 : r = qSrc; · subst hr3; simp [sbUpd, hr1, hr2]
            by_cases hr4 : r = qCnt
            · subst hr4
              simp [sD, sC, sB, sbUpd, hr1, hr2, hr3, hge qCnt (by decide) (by decide) (by decide)]
            simp [sD, sC, sB, sA, sbUpd, hr1, hr2, hr3, hr4]
          rw [hf_eq] at hih
          have htake_len : (u.take Q_slot).reverse.length ≤ Q_slot := by simp
          have hdrop_le : (u.drop Q_slot).length + 1 ≤ u.length := by
            simp only [List.length_drop]; omega
          have hm1 : ((u.drop Q_slot).length + 1) * (C_split * M ^ D_split) ≤
              u.length * (C_split * M ^ D_split) :=
            Nat.mul_le_mul_right _ hdrop_le
          have hmul : (u.length + 1) * (C_split * M ^ D_split) =
              u.length * (C_split * M ^ D_split) + C_split * M ^ D_split := by ring
          refine sb_weaken (sb_loop_step (sb_seq1 ep1 (sb_seq2_0 hpop (sb_seq1 eclr
            (sb_seq1 (sb_push qIdx true sC) (sb_ret (1 : Fin 2) sD))))) hih) ?_
          rw [hmul]
          have hbs : (sB qSlotRev).length ≤ cQ_slot * M ^ D_split := by
            have h1 : (sB qSlotRev).length ≤ Q_slot := by
              dsimp [sB]; simp
            exact le_trans h1 hQs_bd
          have h10 : (10 * cQ_slot + 20) * M ^ D_split =
              10 * (cQ_slot * M ^ D_split) + 20 * M ^ D_split := by ring
          have hstep_bd : Cp1 * (x.length + 1) ^ Dp1 +
              (5 * Q_slot + 5 + (2 * (sB qSlotRev).length + 2 + (1 + 1))) ≤
              C_split * M ^ D_split := by
            rw [hCs, h10]; omega
          linarith only [hm1, hstep_bd]
        · simp only [hle, ↓reduceIte, List.append_nil] at hpop
          have hsp_eq : splitSlotsFn Q_slot hQs1 u i = (i, u) := by
            rw [splitSlotsFn]; simp [hle]
          have hs_eq : sbUpd (sbUpd (sbUpd sA qCnt []) qSrc []) qSlotRev u.reverse =
              sbUpd (sbUpd (sbUpd sa qSrc [])
                qIdx (List.replicate (splitSlotsFn Q_slot hQs1 u i).1 true))
                qSlotRev (splitSlotsFn Q_slot hQs1 u i).2.reverse := by
            rw [hsp_eq]; funext r
            by_cases hr1 : r = qSlotRev; · subst hr1; simp [sbUpd]
            by_cases hr2 : r = qSrc; · subst hr2; simp [sbUpd, hr1]
            by_cases hr3 : r = qCnt
            · subst hr3; simp [sbUpd, hr1, hr2, hge qCnt (by decide) (by decide) (by decide)]
            by_cases hr4 : r = qIdx; · subst hr4; simp [sA, sbUpd, hr1, hr2, hr3, haIdx]
            simp [sA, sbUpd, hr1, hr2, hr3, hr4]
          rw [hs_eq] at hpop
          have h1u : 1 ≤ u.length + 1 := Nat.succ_pos _
          have hmul1 : C_split * M ^ D_split ≤ (u.length + 1) * (C_split * M ^ D_split) :=
            Nat.le_mul_of_pos_left _ h1u
          refine sb_weaken (sb_loop_exit (sb_seq1 ep1 (sb_seq2_1 hpop (sb_ret (0 : Fin 2) _)))) ?_
          have hstep_bd : Cp1 * (x.length + 1) ^ Dp1 + (5 * Q_slot + 5 + 1) ≤
              C_split * M ^ D_split := by
            rw [hCs]; omega
          linarith only [hmul1, hstep_bd]
  have hs1_lt12 : ∀ r : Fin 36, r.val < 12 → s1 r = [] := fun r hr => by
    dsimp [s1]; rw [sbUpd_val_ne _ _ (by simp; omega)]; exact hlt12 r hr
  have eloop := hloop ans.length ans 0 s1 le_rfl hs1_x hs1_src
    (hs1_empty qIdx (by decide) (by decide)) (hs1_empty qSlotRev (by decide) (by decide))
    hs1_lt12 (fun r hr hns _hni => hs1_empty r hr hns)
  let sp := splitSlotsFn Q_slot hQs1 ans 0
  let s2 := sbUpd (sbUpd (sbUpd s1 qSrc []) qIdx (List.replicate sp.1 true)) qSlotRev sp.2.reverse
  have hsp_bounds := splitSlotsFn_bounds Q_slot hQs1 ans.length ans 0 le_rfl
  have hsp1_le : sp.1 ≤ ans.length := by simpa [sp] using hsp_bounds.1
  have hsp2_le : sp.2.length ≤ ans.length := hsp_bounds.2.1
  have hs2_base : ∀ r : Fin 36, r ≠ qIdx → r ≠ qSlotRev → s2 r = st r := by
    intro r hri hrs
    dsimp [s2, s1]
    rw [upd_ne _ _ hrs, upd_ne _ _ hri]
    by_cases hrsrc : r = qSrc
    · subst hrsrc; simp [hge14 qSrc (by decide)]
    · rw [upd_ne _ _ hrsrc, upd_ne _ _ hrsrc]
  have hs2_lt12 : ∀ r : Fin 36, r.val < 12 → s2 r = [] := fun r hr => by
    rw [hs2_base r (fin_ne_of_lt hr (by decide)) (fin_ne_of_lt hr (by decide))]
    exact hlt12 r hr
  have hs2_ge14 : ∀ r : Fin 36, 14 ≤ r.val → r ≠ qIdx → r ≠ qSlotRev → s2 r = [] :=
    fun r hr hri hrs => by rw [hs2_base r hri hrs]; exact hge14 r hr
  have hs2_x : s2 qX = x := hs2_base qX (by decide) (by decide)
  have hs2_ans : s2 qAns = ans := hs2_base qAns (by decide) (by decide)
  have hs2_idx : s2 qIdx = List.replicate sp.1 true := by
    dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
  have hs2_sr : s2 qSlotRev = sp.2.reverse := by simp [s2]
  have e1n := sb_pushLenOnes (by decide : qX ≠ q1n)
    (by decide : qX ≠ qScr1)
    (by decide : q1n ≠ qScr1) s2
    (hs2_ge14 qScr1 (by decide) (by decide) (by decide))
  rw [hs2_x] at e1n
  let s3 := sbUpd s2 q1n (List.replicate x.length true ++ s2 q1n)
  have hs3_1n : s3 q1n = List.replicate x.length true := by
    simp [s3, hs2_ge14 q1n (by decide) (by decide) (by decide)]
  have hs3_idx : s3 qIdx = List.replicate sp.1 true := by
    dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide)]; exact hs2_idx
  have epk := sb_packPair (by decide : q1n ≠ qPktI)
    (by decide : q1n ≠ qScr1)
    (by decide : qIdx ≠ qPktI)
    (by decide : qIdx ≠ qScr1)
    (by decide : qPktI ≠ qScr1) s3
    (by dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide)]
        exact hs2_ge14 qScr1 (by decide) (by decide) (by decide))
  rw [hs3_1n, hs3_idx] at epk
  let pktI := pairPacket (List.replicate x.length true) (List.replicate sp.1 true)
  let s4 := sbUpd s3 qPktI
    (pairProof (List.replicate x.length true) (List.replicate sp.1 true) ++ s3 qPktI)
  have ecl1 := sb_clear q1n s4
  let s5 := sbUpd s4 q1n []
  have ecl2 := sb_clear qIdx s5
  let s6 := sbUpd s5 qIdx []
  have hs6_eq : s6 = sbUpd (sbUpd st qPktI pktI) qSlotRev sp.2.reverse := by
    funext r
    by_cases h1 : r = qSlotRev; · subst h1; simp [s6, s5, s4, s3, s2, sbUpd]
    by_cases h2 : r = qIdx
    · subst h2; simp [s6, sbUpd, h1, hge14 qIdx (by decide)]
    by_cases h3 : r = qPktI
    · subst h3; simp [s6, s5, s4, s3, sbUpd, h1, h2,
        hs2_ge14 qPktI (by decide) (by decide) (by decide), pktI, pairPacket]
    by_cases h4 : r = q1n
    · subst h4; simp [s6, s5, sbUpd, h1, h2, h3, hge14 q1n (by decide)]
    simp [s6, s5, s4, s3, sbUpd, h1, h2, h3, h4, hs2_base r h2 h1]
  have hs6_base : ∀ r : Fin 36, r ≠ qPktI → r ≠ qSlotRev → s6 r = st r := fun r hrp hrs => by
    rw [hs6_eq]; simp [sbUpd, hrp, hrs]
  have hs6_pkt : s6 qPktI = pktI := by rw [hs6_eq]; simp [sbUpd]
  have hs6_sr : s6 qSlotRev = sp.2.reverse := by rw [hs6_eq]; simp [sbUpd]
  have hs6_ge : ∀ r : Fin 36, 14 ≤ r.val → r ≠ qPktI → r ≠ qSlotRev → s6 r = [] :=
    fun r hr hp hs => by rw [hs6_base r hp hs]; exact hge14 r hr
  have hs6_lt : ∀ r : Fin 36, r.val < 12 → s6 r = [] := fun r hr => by
    rw [hs6_base r (fin_ne_of_lt hr (by decide)) (fin_ne_of_lt hr (by decide))]; exact hlt12 r hr
  have ep2 := hPp2 s6 (hs6_ge qQi (by decide) (by decide) (by decide))
    (hs6_ge qBase (by decide) (by decide) (by decide))
    (hs6_ge qPow (by decide) (by decide) (by decide))
    (hs6_ge qScr1 (by decide) (by decide) (by decide))
    (hs6_ge qScr2 (by decide) (by decide) (by decide))
  rw [hs6_pkt] at ep2
  let Qi := G.mach.queryCount pktI
  let s7 := sbUpd s6 qQi (List.replicate Qi true)
  have erl' := sb_pushLenOnes (by decide : qSlotRev ≠ qRemLen)
    (by decide : qSlotRev ≠ qScr1)
    (by decide : qRemLen ≠ qScr1) s7
    (by dsimp [s7]; rw [sbUpd_val_ne _ _ (by decide)]
        exact hs6_ge qScr1 (by decide) (by decide) (by decide))
  have hs7_sr : s7 qSlotRev = sp.2.reverse := by
    dsimp [s7]; rw [sbUpd_val_ne _ _ (by decide)]; exact hs6_sr
  rw [hs7_sr, List.length_reverse] at erl'
  let s8 := sbUpd s7 qRemLen (List.replicate sp.2.length true ++ s7 qRemLen)
  have hs8_rl : s8 qRemLen = List.replicate sp.2.length true := by
    simp [s8, s7, hs6_ge qRemLen (by decide) (by decide) (by decide)]
  have epsh := sb_push qRemLen true s8
  let s9 := sbUpd s8 qRemLen (true :: s8 qRemLen)
  have hs9_rl : s9 qRemLen = List.replicate (sp.2.length + 1) true := by
    dsimp [s9]; rw [sbUpd_self, hs8_rl, ← List.replicate_succ]
  have ele := sb_unaryLeClean (rA := qRemLen) (rB := qQi) (rScr := qScr1)
    (by decide) (by decide) (by decide) s9
    (by dsimp [s9, s8, s7]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide)]; exact hs6_ge qScr1 (by decide) (by decide) (by decide))
  have hs9_qi : s9 qQi = List.replicate Qi true := by
    dsimp [s9, s8, s7]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
  rw [hs9_rl, hs9_qi, List.length_replicate, List.length_replicate] at ele
  let s10 := sbUpd (sbUpd s9 qRemLen []) qQi []
  have hs10_eq : s10 = s6 := by
    funext r
    by_cases h1 : r = qQi; · subst h1; simp [s10, hs6_ge qQi (by decide) (by decide) (by decide)]
    by_cases h2 : r = qRemLen
    · subst h2; simp [s10, sbUpd, h1, hs6_ge qRemLen (by decide) (by decide) (by decide)]
    simp [s10, s9, s8, s7, sbUpd, h1, h2]
  dsimp only [s10] at hs10_eq
  rw [hs10_eq] at ele
  have hpkt_M : pktI.length + 1 ≤ 2 * M := by
    dsimp [pktI]; rw [pairPacket_length, List.length_replicate, List.length_replicate]
    dsimp [M]; omega
  have hCp2_bd : Cp2 * (pktI.length + 1) ^ Dp2 ≤ Cp2 * 2 ^ Dp2 * M ^ Dtot := by
    have hp1 := Nat.pow_le_pow_left hpkt_M Dp2
    rw [Nat.mul_pow] at hp1
    have hp2 : M ^ Dp2 ≤ M ^ Dtot :=
      Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))
    have hp3 := Nat.mul_le_mul_left Cp2 (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
    simpa [Nat.mul_assoc] using hp3
  have hQi_bd : Qi ≤ G.mach.cQ * 2 ^ G.mach.kQ * M ^ Dtot := by
    have hp1 := Nat.pow_le_pow_left hpkt_M G.mach.kQ
    rw [Nat.mul_pow] at hp1
    have hp2 : M ^ G.mach.kQ ≤ M ^ Dtot :=
      Nat.pow_le_pow_right hM1 (le_trans (le_max_left G.mach.kQ 1)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hp3 := Nat.mul_le_mul_left G.mach.cQ (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
    simpa [Qi, ClockedOracleMachine.queryCount, Nat.mul_assoc] using hp3
  have hloop_bd : (ans.length + 1) * (C_split * M ^ D_split) ≤ C_split * M ^ Dtot := by
    have ha1 : ans.length + 1 ≤ M := by dsimp [M]; omega
    have hm1 := Nat.mul_le_mul_right (C_split * M ^ D_split) ha1
    have hr : M * (C_split * M ^ D_split) = C_split * (M ^ D_split * M) := by ring
    have hp := Nat.pow_le_pow_right hM1 (le_max_left (D_split + 1)
      (max Dp2 (max Dbq (max G.mach.kQ 1))))
    rw [hr, ← Nat.pow_succ] at hm1
    exact le_trans hm1 (Nat.mul_le_mul_left C_split hp)
  have hs4_1n : (s4 q1n).length = x.length := by
    dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3_1n, List.length_replicate]
  have hs5_idx : (s5 qIdx).length = sp.1 := by
    dsimp [s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      hs3_idx, List.length_replicate]
  rw [hs4_1n] at ecl1; rw [hs5_idx] at ecl2
  have hpref_lin : (7 * ans.length + 5) +
      ((7 * x.length + 7) + (14 * x.length + 7 * sp.1 + 20) +
      ((2 * x.length + 2) + (2 * sp.1 + 2))) +
      ((7 * sp.2.length + 7) + 1 + (6 * (sp.2.length + 1) + 14)) ≤ 130 * M ^ Dtot := by
    dsimp [M] at *; omega
  have hpref_bd : (7 * ans.length + 5) + (ans.length + 1) * (C_split * M ^ D_split) +
      ((7 * x.length + 7) + (14 * x.length + 7 * sp.1 + 20) +
      ((2 * x.length + 2) + (2 * sp.1 + 2))) + Cp2 * (pktI.length + 1) ^ Dp2 +
      ((7 * sp.2.length + 7) + 1 + (6 * (sp.2.length + 1) + 4 * Qi + 14)) ≤
      (C_split + Cp2 * 2 ^ Dp2 + 4 * G.mach.cQ * 2 ^ G.mach.kQ + 130) * M ^ Dtot := by
    have hCeq : (C_split + Cp2 * 2 ^ Dp2 + 4 * G.mach.cQ * 2 ^ G.mach.kQ + 130) * M ^ Dtot =
        C_split * M ^ Dtot + Cp2 * 2 ^ Dp2 * M ^ Dtot +
          4 * (G.mach.cQ * 2 ^ G.mach.kQ * M ^ Dtot) + 130 * M ^ Dtot := by ring
    rw [hCeq]
    linarith only [hloop_bd, hCp2_bd, hQi_bd, hpref_lin]
  have hcomb_eq : combQueryFn G cQ_slot kQ_slot hQ1 x ans =
      if sp.2.length < Qi then
        bmBuildQuery G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
          (G.mach.maxQueryLen pktI) pktI sp.2
      else [] := rfl
  by_cases hltQ : sp.2.length < Qi
  · have hleQ : sp.2.length + 1 ≤ Qi := hltQ
    have ele0 : SB (sbUnaryLeClean 36 qRemLen qQi qScr1) s9 0 s6
        (6 * (sp.2.length + 1) + 4 * Qi + 14) := by
      simpa only [hleQ, ↓reduceIte] using ele
    have em1 := sb_moveWord (src := qX) (dst := qSaveX) (scr := qScr1)
      (by decide) (by decide) (by decide) s6
      (hs6_ge qSaveX (by decide) (by decide) (by decide))
      (hs6_ge qScr1 (by decide) (by decide) (by decide))
    let sa1 := sbUpd (sbUpd s6 qX []) qSaveX (s6 qX)
    have em2 := sb_moveWord (src := qAns) (dst := qSaveAns) (scr := qScr1)
      (by decide) (by decide) (by decide) sa1
      (by dsimp [sa1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
          exact hs6_ge qSaveAns (by decide) (by decide) (by decide))
      (by dsimp [sa1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
          exact hs6_ge qScr1 (by decide) (by decide) (by decide))
    let sa2 := sbUpd (sbUpd sa1 qAns []) qSaveAns (sa1 qAns)
    have em3 := sb_moveWord (src := qPktI) (dst := qX) (scr := qScr1)
      (by decide) (by decide) (by decide) sa2
      (by dsimp [sa2, sa1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_self])
      (by dsimp [sa2, sa1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
          exact hs6_ge qScr1 (by decide) (by decide) (by decide))
    let sa3 := sbUpd (sbUpd sa2 qPktI []) qX (sa2 qPktI)
    have em4 := sb_moveWord (src := qSlotRev) (dst := qAns) (scr := qScr1)
      (by decide) (by decide) (by decide) sa3
      (by dsimp [sa3, sa2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_self])
      (by dsimp [sa3, sa2, sa1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
          exact hs6_ge qScr1 (by decide) (by decide) (by decide))
    let sa4 := sbUpd (sbUpd sa3 qSlotRev []) qAns (sa3 qSlotRev)
    have hsa4_base : ∀ r : Fin 36, r ≠ qX → r ≠ qAns → r ≠ qSaveX → r ≠ qSaveAns →
        r ≠ qPktI → r ≠ qSlotRev → sa4 r = s6 r := by
      intro r h1 h2 h3 h4 h5 h6
      dsimp [sa4, sa3, sa2, sa1]
      rw [upd_ne _ _ h2, upd_ne _ _ h6, upd_ne _ _ h1,
        upd_ne _ _ h5, upd_ne _ _ h4, upd_ne _ _ h2,
        upd_ne _ _ h3, upd_ne _ _ h1]
    have hsa4_x : sa4 qX = pktI := by
      dsimp [sa4, sa3, sa2, sa1]
      rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self,
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs6_pkt]
    have hsa4_ans : sa4 qAns = sp.2.reverse := by
      dsimp [sa4, sa3, sa2, sa1]
      rw [sbUpd_self, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs6_sr]
    have hsa4_sx : sa4 qSaveX = x := by
      dsimp [sa4, sa3, sa2, sa1]
      rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
      exact hs6_base qX (by decide) (by decide)
    have hsa4_sa : sa4 qSaveAns = ans := by
      dsimp [sa4, sa3, sa2, sa1]
      rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self,
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
      exact hs6_base qAns (by decide) (by decide)
    have hsa4_ge_clean : ∀ r : Fin 36, 14 ≤ r.val → r.val < 22 → sa4 r = [] := fun r hr1 hr2 => by
      rw [hsa4_base r (fin_ne_of_ge hr1 (by decide)) (fin_ne_of_ge hr1 (by decide))
        (fin_ne_of_lt hr2 (by decide)) (fin_ne_of_lt hr2 (by decide))
        (fin_ne_of_lt hr2 (by decide)) (fin_ne_of_lt hr2 (by decide))]
      exact hs6_ge r hr1 (fin_ne_of_lt hr2 (by decide)) (fin_ne_of_lt hr2 (by decide))
    have hsa4_lt12 : ∀ r : Fin 36, r.val < 12 → sa4 r = [] := fun r hr => by
      rw [hsa4_base r (fin_ne_of_lt hr (by decide)) (fin_ne_of_lt hr (by decide))
        (fin_ne_of_lt hr (by decide)) (fin_ne_of_lt hr (by decide))
        (fin_ne_of_lt hr (by decide)) (fin_ne_of_lt hr (by decide))]
      exact hs6_lt r hr
    have ebq := hBQ sa4 sp.2 hsa4_ans hsa4_lt12
      (hsa4_ge_clean ⟨14, by omega⟩ (by simp) (by simp))
      (hsa4_ge_clean ⟨15, by omega⟩ (by simp) (by simp))
      (hsa4_ge_clean ⟨17, by omega⟩ (by simp) (by simp))
      (hsa4_ge_clean ⟨18, by omega⟩ (by simp) (by simp))
      (hsa4_ge_clean ⟨19, by omega⟩ (by simp) (by simp))
      (hsa4_ge_clean ⟨20, by omega⟩ (by simp) (by simp))
      (hsa4_ge_clean ⟨21, by omega⟩ (by simp) (by simp))
    rw [hsa4_x] at ebq
    let q := bmBuildQuery G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
      (G.mach.maxQueryLen pktI) pktI sp.2
    let sa5 := sbUpd sa4 qQuery q
    have ec1 := sb_clear qX sa5
    let sa6 := sbUpd sa5 qX []
    have ec2 := sb_clear qAns sa6
    let sa7 := sbUpd sa6 qAns []
    have em5 := sb_moveWord (src := qSaveX) (dst := qX) (scr := qScr1)
      (by decide) (by decide) (by decide) sa7
      (by dsimp [sa7, sa6]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self])
      (by dsimp [sa7, sa6, sa5]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]; exact hsa4_ge_clean qScr1 (by decide) (by decide))
    let sa8 := sbUpd (sbUpd sa7 qSaveX []) qX (sa7 qSaveX)
    have em6 := sb_moveWord (src := qSaveAns) (dst := qAns) (scr := qScr1)
      (by decide) (by decide) (by decide) sa8
      (by dsimp [sa8, sa7]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_self])
      (by dsimp [sa8, sa7, sa6, sa5]; rw [sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
          exact hsa4_ge_clean qScr1 (by decide) (by decide))
    let sa9 := sbUpd (sbUpd sa8 qSaveAns []) qAns (sa8 qSaveAns)
    have hsa9_eq : sa9 = sbUpd st qQuery q := by
      funext r
      by_cases hq : r = qQuery
      · subst hq; simp [sa9, sa8, sa7, sa6, sa5, sbUpd]
      by_cases hx : r = qX
      · subst hx; simp [sa9, sa8, sa7, sa6, sa5, sbUpd, hsa4_sx, x]
      by_cases ha : r = qAns
      · subst ha; simp [sa9, sa8, sa7, sa6, sa5, sbUpd, hsa4_sa, ans]
      by_cases hsx : r = qSaveX
      · subst hsx; simp [sa9, sa8, sbUpd, hge14 qSaveX (by decide)]
      by_cases hsa : r = qSaveAns
      · subst hsa; simp [sa9, sbUpd, hge14 qSaveAns (by decide)]
      by_cases hpi : r = qPktI
      · subst hpi
        dsimp [sa9, sa8, sa7, sa6, sa5, sa4, sa3]
        simp [sbUpd, hge14 qPktI (by decide)]
      by_cases hsr : r = qSlotRev
      · subst hsr
        dsimp [sa9, sa8, sa7, sa6, sa5, sa4]
        simp [sbUpd, hge14 qSlotRev (by decide)]
      dsimp [sa9, sa8, sa7, sa6, sa5]
      rw [upd_ne _ _ ha, upd_ne _ _ hsa, upd_ne _ _ hx,
        upd_ne _ _ hsx, upd_ne _ _ ha, upd_ne _ _ hx,
        upd_ne _ _ hq, hsa4_base r hx ha hsx hsa hpi hsr,
        hs6_base r hpi hsr]
      simp [sbUpd, hq]
    have hdo := sb_seq1 em1 (sb_seq1 em2 (sb_seq1 em3 (sb_seq1 em4
      (sb_seq1 ebq (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 em5 em6)))))))
    have hq_eq : q = combQueryFn G cQ_slot kQ_slot hQ1 x ans := by
      rw [hcomb_eq]; simp [hltQ, q]
    rw [← hq_eq, ← hsa9_eq]
    refine sb_weaken (sb_seq1 ecopy (sb_seq1 eloop (sb_seq1 e1n (sb_seq1 epk
      (sb_seq1 ecl1 (sb_seq1 ecl2 (sb_seq1 ep2 (sb_seq1 erl' (sb_seq1 epsh
        (sb_seq2_0 ele0 hdo)))))))))) ?_
    have hbq_bd : Cbq * (pktI.length + sp.2.length + 2) ^ Dbq ≤ Cbq * 3 ^ Dbq * M ^ Dtot := by
      have hm3 : pktI.length + sp.2.length + 2 ≤ 3 * M := by dsimp [M]; omega
      have hp1 := Nat.pow_le_pow_left hm3 Dbq
      rw [Nat.mul_pow] at hp1
      have hp2 : M ^ Dbq ≤ M ^ Dtot := Nat.pow_le_pow_right hM1 (le_trans (le_max_left Dbq _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hp3 := Nat.mul_le_mul_left Cbq (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
      simpa [Nat.mul_assoc] using hp3
    have hmv_bd : (6 * (s6 qX).length + 4) + (6 * (sa1 qAns).length + 4) +
        (6 * (sa2 qPktI).length + 4) + (6 * (sa3 qSlotRev).length + 4) +
        ((2 * (sa5 qX).length + 2) + ((2 * (sa6 qAns).length + 2) +
        ((6 * (sa7 qSaveX).length + 4) + (6 * (sa8 qSaveAns).length + 4)))) ≤
        120 * M ^ Dtot := by
      have l1 : (s6 qX).length = x.length := by rw [hs6_base qX (by decide) (by decide)]
      have l2 : (sa1 qAns).length = ans.length := by
        dsimp [sa1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
        rw [hs6_base qAns (by decide) (by decide)]
      have l3 : (sa2 qPktI).length = pktI.length := by
        dsimp [sa2, sa1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; rw [hs6_pkt]
      have l4 : (sa3 qSlotRev).length = sp.2.length := by
        dsimp [sa3, sa2, sa1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs6_sr, List.length_reverse]
      have l5 : (sa5 qX).length = pktI.length := by
        dsimp [sa5]; rw [sbUpd_val_ne _ _ (by decide), hsa4_x]
      have l6 : (sa6 qAns).length = sp.2.length := by
        dsimp [sa6, sa5]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          hsa4_ans, List.length_reverse]
      have l7 : (sa7 qSaveX).length = x.length := by
        dsimp [sa7, sa6, sa5]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), hsa4_sx]
      have l8 : (sa8 qSaveAns).length = ans.length := by
        dsimp [sa8, sa7, sa6, sa5]; rw [sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hsa4_sa]
      rw [l1, l2, l3, l4, l5, l6, l7, l8]
      have hpk_len : pktI.length ≤ 3 * M := by
        dsimp [pktI]; rw [pairPacket_length, List.length_replicate, List.length_replicate]
        dsimp [M]; omega
      dsimp [M] at *; omega
    have hCeq : Ctot * M ^ Dtot = (C_split + Cp2 * 2 ^ Dp2 + 4 * G.mach.cQ * 2 ^ G.mach.kQ +
        130) * M ^ Dtot + Cbq * 3 ^ Dbq * M ^ Dtot + 120 * M ^ Dtot := by
      dsimp [Ctot]; ring
    rw [hCeq]
    dsimp only [ans, x] at hpref_bd ⊢
    rw [List.length_replicate, List.length_replicate]
    linarith only [hpref_bd, hbq_bd, hmv_bd]
  · have hgeQ : ¬ sp.2.length + 1 ≤ Qi := by omega
    have ele1 : SB (sbUnaryLeClean 36 qRemLen qQi qScr1) s9 1 s6
        (6 * (sp.2.length + 1) + 4 * Qi + 14) := by
      simpa only [hgeQ, ↓reduceIte] using ele
    have eno1 := sb_clear qPktI s6
    let sb1 := sbUpd s6 qPktI []
    have eno2 := sb_clear qSlotRev sb1
    let sb2 := sbUpd sb1 qSlotRev []
    have hsb2_eq : sb2 = sbUpd st qQuery [] := by
      funext r
      by_cases h1 : r = qSlotRev
      · subst h1; simp [sb2, sb1, sbUpd, hge14 qSlotRev (by decide)]
      by_cases h2 : r = qPktI
      · subst h2; simp [sb2, sb1, sbUpd, h1, hge14 qPktI (by decide)]
      by_cases h3 : r = qQuery
      · subst h3; simp [sb2, sb1, sbUpd, h1, h2, hs6_base qQuery (by decide) (by decide),
          hge14 qQuery (by decide)]
      simp [sb2, sb1, sbUpd, h1, h2, h3, hs6_base r h2 h1]
    have hno := sb_seq1 eno1 eno2
    have hq_eq : ([] : Word) = combQueryFn G cQ_slot kQ_slot hQ1 x ans := by
      rw [hcomb_eq]; simp [hltQ]
    rw [← hq_eq, ← hsb2_eq]
    refine sb_weaken (sb_seq1 ecopy (sb_seq1 eloop (sb_seq1 e1n (sb_seq1 epk
      (sb_seq1 ecl1 (sb_seq1 ecl2 (sb_seq1 ep2 (sb_seq1 erl' (sb_seq1 epsh
        (sb_seq2_1 ele1 hno)))))))))) ?_
    have hn_bd : 2 * (s6 qPktI).length + 2 + (2 * (sb1 qSlotRev).length + 2) ≤ 120 * M ^ Dtot := by
      have l1 : (s6 qPktI).length = pktI.length := by rw [hs6_pkt]
      have l2 : (sb1 qSlotRev).length = sp.2.length := by
        dsimp [sb1]; rw [sbUpd_val_ne _ _ (by decide), hs6_sr, List.length_reverse]
      rw [l1, l2]
      have hpk_len : pktI.length ≤ 3 * M := by
        dsimp [pktI]; rw [pairPacket_length, List.length_replicate, List.length_replicate]
        dsimp [M]; omega
      dsimp [M] at *; omega
    have hCeq : Ctot * M ^ Dtot = (C_split + Cp2 * 2 ^ Dp2 + 4 * G.mach.cQ * 2 ^ G.mach.kQ +
        130) * M ^ Dtot + Cbq * 3 ^ Dbq * M ^ Dtot + 120 * M ^ Dtot := by
      dsimp [Ctot]; ring
    have h0 : 0 ≤ Cbq * 3 ^ Dbq * M ^ Dtot := Nat.zero_le _
    dsimp only [ans, x] at hpref_bd ⊢
    rw [hCeq, List.length_replicate, List.length_replicate]
    linarith only [hpref_bd, hn_bd, h0]

private noncomputable def decSlotsFn (G : ClockedOracleTransducer) (Q_slot n : Nat) :
    Nat → Nat → Word → Word → Option Word
  | 0, _, acc, _ => some acc
  | rem + 1, i, acc, src =>
      if Q_slot ≤ src.length then
        let slot := src.take Q_slot
        let pktI := pairPacket (List.replicate n true) (List.replicate i true)
        let Qi := G.mach.queryCount pktI
        if Qi ≤ slot.length then
          let bit := decide (BinaryMachine.evaluate G.mach.p_dec
            (pairPacket pktI (slot.take Qi))
            (bmClock G.mach.cd G.mach.kd (pairPacket pktI (slot.take Qi))) = some true)
          decSlotsFn G Q_slot n rem (i + 1) (acc ++ [bit]) (src.drop Q_slot)
        else none
      else none

private noncomputable def decWordFn (G : ClockedOracleTransducer)
    (p_d : BinaryMachine.Program) (cd kd cQ_slot kQ_slot : Nat) (x ans : Word) : Bool :=
  match decSlotsFn G (cQ_slot * (x.length + 1) ^ kQ_slot) x.length
      (G.outLen (List.replicate x.length true)) 0 [] ans with
  | some w =>
      decide (BinaryMachine.evaluate p_d (pairPacket x w)
        (bmClock cd kd (pairPacket x w)) = some true)
  | none => false

private abbrev dX : Fin 34 := ⟨12, by omega⟩
private abbrev dSrc : Fin 34 := ⟨13, by omega⟩
private abbrev dLenCtr : Fin 34 := ⟨14, by omega⟩
private abbrev dIdx : Fin 34 := ⟨15, by omega⟩
private abbrev dWordRev : Fin 34 := ⟨16, by omega⟩
private abbrev dFail : Fin 34 := ⟨17, by omega⟩
private abbrev dQSlot : Fin 34 := ⟨18, by omega⟩
private abbrev dSlotRev : Fin 34 := ⟨19, by omega⟩
private abbrev dSlot : Fin 34 := ⟨20, by omega⟩
private abbrev d1n : Fin 34 := ⟨21, by omega⟩
private abbrev dPktI : Fin 34 := ⟨22, by omega⟩
private abbrev dQi : Fin 34 := ⟨23, by omega⟩
private abbrev dAnsIRev : Fin 34 := ⟨24, by omega⟩
private abbrev dAnsI : Fin 34 := ⟨25, by omega⟩
private abbrev dArg : Fin 34 := ⟨26, by omega⟩
private abbrev dBase : Fin 34 := ⟨27, by omega⟩
private abbrev dPow : Fin 34 := ⟨28, by omega⟩
private abbrev dScr1 : Fin 34 := ⟨29, by omega⟩
private abbrev dScr2 : Fin 34 := ⟨30, by omega⟩
private abbrev dWord : Fin 34 := ⟨31, by omega⟩

private noncomputable def decSlotLoop (G : ClockedOracleTransducer)
    (cQ_slot kQ_slot : Nat) : StackBlock 34 1 :=
  let afterBit (b : Bool) : StackBlock 34 2 :=
    sbSeq1 (.push dWordRev b)
      (sbSeq1 (sbClear 34 dPktI)
        (sbSeq1 (sbClear 34 dAnsI)
          (sbSeq1 (.push dIdx true) (sbRet 1))))
  let failQ : StackBlock 34 2 :=
    sbSeq1 (sbClear 34 dSlotRev) (sbSeq1 (.push dFail true) (sbRet 0))
  let failI : StackBlock 34 2 :=
    sbSeq1 (sbClear 34 dSlot)
      (sbSeq1 (sbClear 34 dPktI)
        (sbSeq1 (sbClear 34 dAnsIRev)
          (sbSeq1 (.push dFail true) (sbRet 0))))
  let body : StackBlock 34 2 :=
    sbIfPop dLenCtr (sbRet 0) failQ
      (sbSeq1 (sbPolyP 34 cQ_slot kQ_slot 1 dX dQSlot dBase dPow dScr1 dScr2)
        (sbSeq2 (sbPopBits 34 dQSlot dSrc dSlotRev dScr1)
          (sbSeq1 (sbRevInto 34 dSlotRev dSlot)
            (sbSeq1 (sbPushLenOnes 34 dX d1n dScr1)
              (sbSeq1 (sbPackPair 34 d1n dIdx dPktI dScr1)
                (sbSeq1 (sbClear 34 d1n)
                  (sbSeq1 (sbPolyP 34 G.mach.cQ G.mach.kQ 1 dPktI dQi dBase dPow dScr1 dScr2)
                    (sbSeq2 (sbPopBits 34 dQi dSlot dAnsIRev dScr1)
                      (sbSeq1 (sbClear 34 dSlot)
                        (sbSeq1 (sbRevInto 34 dAnsIRev dAnsI)
                          (sbSeq2 (sbCallPairBM G.mach.p_dec G.mach.cd G.mach.kd 22
                              dPktI dAnsI dArg dScr1)
                            (afterBit true) (afterBit false))))
                      failI))))))
          failQ))
  .loop body

private def DecLoopClean (x src : Word) (rem i : Nat) (acc : Word) (st : SBState 34) : Prop :=
  st ⟨12, by omega⟩ = x ∧
  st ⟨13, by omega⟩ = src ∧
  st ⟨14, by omega⟩ = List.replicate rem true ∧
  st ⟨15, by omega⟩ = List.replicate i true ∧
  st ⟨16, by omega⟩ = acc.reverse ∧
  (∀ r : Fin 34, r.val < 12 → st r = []) ∧
  (∀ r : Fin 34, 17 ≤ r.val → st r = [])

private theorem decSlotLoop_spec (G : ClockedOracleTransducer) (cQ_slot kQ_slot : Nat) :
    ∃ C_step D_step : Nat, ∀ (x ans : Word) (rem i : Nat) (acc src : Word) (st : SBState 34),
      rem + i = G.outLen (List.replicate x.length true) →
      src.length ≤ ans.length →
      DecLoopClean x src rem i acc st →
      ∃ st',
        SB (decSlotLoop G cQ_slot kQ_slot) st 0 st'
          ((rem + 1) * (C_step * (x.length + ans.length + 2) ^ D_step) + 2) ∧
        match decSlotsFn G (cQ_slot * (x.length + 1) ^ kQ_slot) x.length rem i acc src with
        | some w =>
            st' ⟨12, by omega⟩ = x ∧
            st' ⟨13, by omega⟩ = src.drop (rem * (cQ_slot * (x.length + 1) ^ kQ_slot)) ∧
            st' ⟨15, by omega⟩ = List.replicate (i + rem) true ∧
            st' ⟨16, by omega⟩ = w.reverse ∧
            (∀ r : Fin 34, r.val < 12 → st' r = []) ∧
            (∀ r : Fin 34, 17 ≤ r.val → st' r = [])
        | none =>
            st' ⟨17, by omega⟩ = [true] := by
  obtain ⟨Cp1, Dp1, hPp1⟩ := sb_polyP_poly (k := 34) cQ_slot kQ_slot 1 (by omega)
    (rX := dX) (rOut := dQSlot) (rBase := dBase) (rPow := dPow) (rScr1 := dScr1) (rScr2 := dScr2)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨Cp2, Dp2, hPp2⟩ := sb_polyP_poly (k := 34) G.mach.cQ G.mach.kQ 1 (by omega)
    (rX := dPktI) (rOut := dQi) (rBase := dBase) (rPow := dPow) (rScr1 := dScr1) (rScr2 := dScr2)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨Cd1, Dd1, hCd1⟩ := sb_callPairBM G.mach.p_dec G.mach.cd G.mach.kd 22
    (rA := dPktI) (rB := dAnsI) (rArg := dArg) (rScr := dScr1) (by decide) (by decide)
  let cPkt := G.c_out + 3
  let kPkt := max G.k_out 1
  let D_st := max (max Dp1 kQ_slot) (max (kPkt * max (max Dp2 G.mach.kQ) Dd1) (max kPkt 1))
  let C_st := Cp1 + Cp2 * cPkt ^ Dp2 + Cd1 * (cPkt + 1) ^ Dd1 +
    15 * cQ_slot + 30 * G.mach.cQ * cPkt ^ G.mach.kQ + 40 * cPkt + 120
  refine ⟨C_st, D_st, fun x ans rem => ?_⟩
  induction rem with
  | zero =>
      intro i acc src st _hrem _hsrc hcl
      have hlen0 : st dLenCtr = [] := hcl.2.2.1
      have hzero : 0 * (cQ_slot * (x.length + 1) ^ kQ_slot) = 0 := Nat.zero_mul _
      have h1D : 1 ≤ (x.length + ans.length + 2) ^ D_st := Nat.one_le_pow _ _ (by omega)
      have hC1 : 1 ≤ C_st := by dsimp [C_st]; omega
      have hmul1 : 1 ≤ C_st * (x.length + ans.length + 2) ^ D_st := Nat.mul_pos hC1 h1D
      refine ⟨st, sb_weaken (sb_loop_exit (sb_ifPop_empty hlen0 (sb_ret (0 : Fin 2) st)))
        (by omega), ?_⟩
      simp only [decSlotsFn, hzero, List.drop_zero, Nat.add_zero]
      exact ⟨hcl.1, hcl.2.1, hcl.2.2.2.1, hcl.2.2.2.2.1, hcl.2.2.2.2.2.1, hcl.2.2.2.2.2.2⟩
  | succ rem ih =>
      intro i acc src st hrem hsrc hcl
      let n := x.length
      let M := x.length + ans.length + 2
      let Q_slot := cQ_slot * (n + 1) ^ kQ_slot
      change ∃ st',
        SB (decSlotLoop G cQ_slot kQ_slot) st 0 st' ((rem + 1 + 1) * (C_st * M ^ D_st) + 2) ∧
        match decSlotsFn G Q_slot n (rem + 1) i acc src with
        | some w =>
            st' ⟨12, by omega⟩ = x ∧
            st' ⟨13, by omega⟩ = src.drop ((rem + 1) * Q_slot) ∧
            st' ⟨15, by omega⟩ = List.replicate (i + (rem + 1)) true ∧
            st' ⟨16, by omega⟩ = w.reverse ∧
            (∀ r : Fin 34, r.val < 12 → st' r = []) ∧
            (∀ r : Fin 34, 17 ≤ r.val → st' r = [])
        | none =>
            st' ⟨17, by omega⟩ = [true]
      have hM1 : 1 ≤ M := by dsimp [M]; omega
      have h1D : 1 ≤ M ^ D_st := Nat.one_le_pow _ _ hM1
      have hMD : M ≤ M ^ D_st := by
        simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ D_st by dsimp [D_st]; omega)
      have hQs_bd : Q_slot ≤ cQ_slot * M ^ D_st := by
        have h1 : n + 1 ≤ M := by dsimp [M, n]; omega
        have h2 := Nat.pow_le_pow_left h1 kQ_slot
        have h3 : M ^ kQ_slot ≤ M ^ D_st :=
          Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _))
        exact Nat.mul_le_mul_left cQ_slot (le_trans h2 h3)
      have hCp1_bd : Cp1 * (n + 1) ^ Dp1 ≤ Cp1 * M ^ D_st := by
        have h1 : n + 1 ≤ M := by dsimp [M, n]; omega
        have h2 := Nat.pow_le_pow_left h1 Dp1
        have h3 : M ^ Dp1 ≤ M ^ D_st :=
          Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))
        exact Nat.mul_le_mul_left Cp1 (le_trans h2 h3)
      have hlctr : st dLenCtr = true :: List.replicate rem true := by
        rw [← List.replicate_succ]
        exact hcl.2.2.1
      let s0 := sbUpd st dLenCtr (List.replicate rem true)
      have hs0_lt : ∀ r : Fin 34, r.val < 12 → s0 r = [] := fun r hr => by
        dsimp [s0]; rw [sbUpd_val_ne _ _ (by simp; omega)]; exact hcl.2.2.2.2.2.1 r hr
      have hs0_ge : ∀ r : Fin 34, 17 ≤ r.val → s0 r = [] := fun r hr => by
        dsimp [s0]; rw [sbUpd_val_ne _ _ (by simp; omega)]; exact hcl.2.2.2.2.2.2 r hr
      have hs0_x : s0 dX = x := by dsimp [s0]; rw [sbUpd_val_ne _ _ (by decide)]; exact hcl.1
      have hs0_src : s0 dSrc = src := by
        dsimp [s0]; rw [sbUpd_val_ne _ _ (by decide)]; exact hcl.2.1
      have hs0_idx : s0 dIdx = List.replicate i true := by
        dsimp [s0]; rw [sbUpd_val_ne _ _ (by decide)]; exact hcl.2.2.2.1
      have hs0_wr : s0 dWordRev = acc.reverse := by
        dsimp [s0]; rw [sbUpd_val_ne _ _ (by decide)]; exact hcl.2.2.2.2.1
      have ep1 := hPp1 s0 (hs0_ge dQSlot (by decide)) (hs0_ge dBase (by decide))
        (hs0_ge dPow (by decide)) (hs0_ge dScr1 (by decide)) (hs0_ge dScr2 (by decide))
      rw [hs0_x] at ep1
      let s1 := sbUpd s0 dQSlot (List.replicate Q_slot true)
      have hpop1 := sb_popBits (k := 34) (rCnt := dQSlot) (rSrc := dSrc)
        (rDstRev := dSlotRev) (rScr := dScr1) (by decide) s1
        (by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; exact hs0_ge dScr1 (by decide))
      have hs1_qs : (s1 dQSlot).length = Q_slot := by simp [s1]
      have hs1_src : s1 dSrc = src := by
        dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; exact hs0_src
      have hs1_sr : s1 dSlotRev = [] := by
        dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; exact hs0_ge dSlotRev (by decide)
      rw [hs1_qs, hs1_src, hs1_sr] at hpop1
      have hmul_step : C_st * M ^ D_st ≤ (rem + 1 + 1) * (C_st * M ^ D_st) + 2 :=
        le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_right _ 2)
      by_cases hQsrc : Q_slot ≤ src.length
      · simp only [hQsrc, ↓reduceIte, List.append_nil] at hpop1
        let s2 := sbUpd (sbUpd (sbUpd s1 dQSlot []) dSrc (src.drop Q_slot))
          dSlotRev (src.take Q_slot).reverse
        have erev1 := sb_revInto (src := dSlotRev) (dst := dSlot) (by decide) s2
        let s3 := sbUpd (sbUpd s2 dSlotRev []) dSlot
          ((s2 dSlotRev).reverse ++ s2 dSlot)
        have hs3_slot : s3 dSlot = src.take Q_slot := by
          simp [s3, s2, s1, sbUpd, hs0_ge dSlot (by decide)]
        have hs3_x : s3 dX = x := by
          dsimp [s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs0_x]
        have hs3_idx : s3 dIdx = List.replicate i true := by
          dsimp [s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs0_idx]
        have hs3_ge : ∀ r : Fin 34, 17 ≤ r.val → r ≠ dSlot → s3 r = [] := fun r hr hns => by
          dsimp [s3, s2, s1]
          rw [upd_ne _ _ hns]
          by_cases hsr : r = dSlotRev; · subst hsr; simp
          rw [upd_ne _ _ hsr, upd_ne _ _ hsr, upd_ne _ _ (fin_ne_of_ge hr (by decide))]
          by_cases hqs : r = dQSlot; · subst hqs; simp
          rw [upd_ne _ _ hqs, upd_ne _ _ hqs]; exact hs0_ge r hr
        have hs3_lt : ∀ r : Fin 34, r.val < 12 → s3 r = [] := fun r hr => by
          dsimp [s3, s2, s1]
          rw [upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide)),
            upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide)),
            upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide))]
          exact hs0_lt r hr
        have e1n := sb_pushLenOnes (by decide : dX ≠ d1n)
          (by decide : dX ≠ dScr1)
          (by decide : d1n ≠ dScr1) s3 (hs3_ge dScr1 (by decide) (by decide))
        rw [hs3_x] at e1n
        let s4 := sbUpd s3 d1n (List.replicate n true ++ s3 d1n)
        have hs4_1n : s4 d1n = List.replicate n true := by
          simp [s4, hs3_ge d1n (by decide) (by decide), n]
        have hs4_idx : s4 dIdx = List.replicate i true := by
          dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]; exact hs3_idx
        have hs4_scr1 : s4 dScr1 = [] := by
          dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]; exact hs3_ge dScr1 (by decide) (by decide)
        have epk := sb_packPair (by decide : d1n ≠ dPktI)
          (by decide : d1n ≠ dScr1)
          (by decide : dIdx ≠ dPktI)
          (by decide : dIdx ≠ dScr1)
          (by decide : dPktI ≠ dScr1) s4 hs4_scr1
        rw [hs4_1n, hs4_idx] at epk
        let pktI := pairPacket (List.replicate n true) (List.replicate i true)
        let s5 := sbUpd s4 dPktI (pairProof (List.replicate n true) (List.replicate i true) ++ s4 dPktI)
        have ecl1 := sb_clear d1n s5
        let s6 := sbUpd s5 d1n []
        have hs6_pkt : s6 dPktI = pktI := by
          dsimp [s6, s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
          simp [hs3_ge dPktI (by decide) (by decide), pktI, pairPacket]
        have hs6_slot : s6 dSlot = src.take Q_slot := by
          dsimp [s6, s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide)]; exact hs3_slot
        have hs6_ge : ∀ r : Fin 34, 17 ≤ r.val → r ≠ dSlot → r ≠ dPktI → s6 r = [] :=
          fun r hr hns hnp => by
            dsimp [s6, s5, s4]
            by_cases h1 : r = d1n; · subst h1; simp
            rw [upd_ne _ _ h1, upd_ne _ _ hnp, upd_ne _ _ h1]
            exact hs3_ge r hr hns
        have hs6_lt : ∀ r : Fin 34, r.val < 12 → s6 r = [] := fun r hr => by
          dsimp [s6, s5, s4]; rw [sbUpd_val_ne _ _ (by simp; omega), sbUpd_val_ne _ _ (by simp; omega),
            sbUpd_val_ne _ _ (by simp; omega)]; exact hs3_lt r hr
        have ep2 := hPp2 s6 (hs6_ge dQi (by decide) (by decide) (by decide))
          (hs6_ge dBase (by decide) (by decide) (by decide))
          (hs6_ge dPow (by decide) (by decide) (by decide))
          (hs6_ge dScr1 (by decide) (by decide) (by decide))
          (hs6_ge dScr2 (by decide) (by decide) (by decide))
        rw [hs6_pkt] at ep2
        let Qi := G.mach.queryCount pktI
        let s7 := sbUpd s6 dQi (List.replicate Qi true)
        have hpop2 := sb_popBits (k := 34) (rCnt := dQi) (rSrc := dSlot)
          (rDstRev := dAnsIRev) (rScr := dScr1) (by decide) s7
          (by dsimp [s7]; rw [sbUpd_val_ne _ _ (by decide)]
              exact hs6_ge dScr1 (by decide) (by decide) (by decide))
        have hs7_qi : (s7 dQi).length = Qi := by simp [s7]
        have hs7_slot : s7 dSlot = src.take Q_slot := by
          dsimp [s7]; rw [sbUpd_val_ne _ _ (by decide)]; exact hs6_slot
        have hs7_arev : s7 dAnsIRev = [] := by
          dsimp [s7]; rw [sbUpd_val_ne _ _ (by decide)]
          exact hs6_ge dAnsIRev (by decide) (by decide) (by decide)
        rw [hs7_qi, hs7_slot, hs7_arev] at hpop2
        have hi_le : i ≤ G.c_out * M ^ kPkt := by
          have h1 : i ≤ G.outLen (List.replicate n true) := by dsimp [n]; omega
          have h2 : G.outLen (List.replicate n true) = G.c_out * (n + 1) ^ G.k_out := by
            simp [ClockedOracleTransducer.outLen]
          rw [h2] at h1
          have h3 : n + 1 ≤ M := by dsimp [M, n]; omega
          have h4 := Nat.mul_le_mul_left G.c_out (le_trans (Nat.pow_le_pow_left h3 G.k_out)
            (Nat.pow_le_pow_right hM1 (le_max_left G.k_out 1)))
          exact le_trans h1 h4
        have hpkt_M : pktI.length + 2 ≤ cPkt * M ^ kPkt := by
          have h1 : 2 * n + 3 ≤ 3 * M ^ kPkt := by
            have h2 : M ≤ M ^ kPkt := by
              simpa using Nat.pow_le_pow_right hM1 (le_max_right G.k_out 1)
            dsimp [M, n] at *; omega
          have hceq : cPkt * M ^ kPkt = G.c_out * M ^ kPkt + 3 * M ^ kPkt := by
            dsimp [cPkt]; ring
          dsimp [pktI]; rw [pairPacket_length, List.length_replicate, List.length_replicate]
          rw [hceq]; omega
        have hpkt_lin : pktI.length ≤ cPkt * M ^ D_st :=
          le_trans (le_trans (Nat.le_add_right _ 2) hpkt_M)
            (Nat.mul_le_mul_left cPkt (Nat.pow_le_pow_right hM1
              (le_trans (le_max_left kPkt 1) (le_trans (le_max_right _ _) (le_max_right _ _)))))
        have hCp2_bd : Cp2 * (pktI.length + 1) ^ Dp2 ≤ Cp2 * cPkt ^ Dp2 * M ^ D_st := by
          have hp1 := Nat.pow_le_pow_left (show pktI.length + 1 ≤ cPkt * M ^ kPkt by omega) Dp2
          rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
          have hexp : kPkt * Dp2 ≤ D_st := by
            dsimp [D_st]
            exact le_trans (Nat.mul_le_mul_left kPkt (le_trans (le_max_left _ _) (le_max_left _ _)))
              (le_trans (le_max_left _ _) (le_max_right _ _))
          have hp2 := Nat.pow_le_pow_right hM1 hexp
          have hp3 := Nat.mul_le_mul_left Cp2 (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
          simpa [Nat.mul_assoc] using hp3
        have hQi_bd : Qi ≤ G.mach.cQ * cPkt ^ G.mach.kQ * M ^ D_st := by
          have hp1 := Nat.pow_le_pow_left
            (show pktI.length + 1 ≤ cPkt * M ^ kPkt by omega) G.mach.kQ
          rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
          have hexp : kPkt * G.mach.kQ ≤ D_st := by
            dsimp [D_st]
            exact le_trans (Nat.mul_le_mul_left kPkt (le_trans (le_max_right _ _) (le_max_left _ _)))
              (le_trans (le_max_left _ _) (le_max_right _ _))
          have hp2 := Nat.pow_le_pow_right hM1 hexp
          have hp3 := Nat.mul_le_mul_left G.mach.cQ (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
          simpa [Qi, ClockedOracleMachine.queryCount, Nat.mul_assoc] using hp3
        have hslot_le : (src.take Q_slot).length ≤ Q_slot := List.length_take_le _ _
        have hslot_M : (src.take Q_slot).length ≤ M := le_trans hslot_le (by omega)
        have hpre_bd : (Cp1 * (n + 1) ^ Dp1 + (5 * Q_slot + 5)) +
            (2 * (src.take Q_slot).reverse.length + 2) +
            ((7 * n + 7) + (14 * n + 7 * i + 20) + (2 * n + 2)) +
            Cp2 * (pktI.length + 1) ^ Dp2 + (5 * Qi + 5) ≤
            (Cp1 + Cp2 * cPkt ^ Dp2 + 6 * cQ_slot +
              5 * G.mach.cQ * cPkt ^ G.mach.kQ + 10 * cPkt + 45) * M ^ D_st := by
          have hi_D : i ≤ cPkt * M ^ D_st :=
            le_trans hi_le (Nat.mul_le_mul (by dsimp [cPkt]; omega)
              (Nat.pow_le_pow_right hM1 (le_trans (le_max_left kPkt 1)
                (le_trans (le_max_right _ _) (le_max_right _ _)))))
          have hlin1 : 2 * (src.take Q_slot).reverse.length + 2 +
              (7 * n + 7) + (14 * n + 7 * i + 20) + (2 * n + 2) + 10 ≤
              (10 * cPkt + 45) * M ^ D_st := by
            rw [List.length_reverse]
            have hr : (10 * cPkt + 45) * M ^ D_st = 10 * (cPkt * M ^ D_st) + 45 * M ^ D_st := by
              ring
            rw [hr]; dsimp [M, n] at *; omega
          have hCeq : (Cp1 + Cp2 * cPkt ^ Dp2 + 6 * cQ_slot +
                5 * G.mach.cQ * cPkt ^ G.mach.kQ + 10 * cPkt + 45) * M ^ D_st =
              Cp1 * M ^ D_st + Cp2 * cPkt ^ Dp2 * M ^ D_st + 6 * (cQ_slot * M ^ D_st) +
                5 * (G.mach.cQ * cPkt ^ G.mach.kQ * M ^ D_st) +
                (10 * cPkt + 45) * M ^ D_st := by ring
          rw [hCeq]; linarith only [hCp1_bd, hQs_bd, hCp2_bd, hQi_bd, hlin1]
        by_cases hQi_le : Qi ≤ (src.take Q_slot).length
        · simp only [hQi_le, ↓reduceIte, List.append_nil] at hpop2
          let s8 := sbUpd (sbUpd (sbUpd s7 dQi []) dSlot ((src.take Q_slot).drop Qi))
            dAnsIRev ((src.take Q_slot).take Qi).reverse
          have eclS := sb_clear dSlot s8
          let s9 := sbUpd s8 dSlot []
          have erev2 := sb_revInto (src := dAnsIRev) (dst := dAnsI) (by decide) s9
          let s10 := sbUpd (sbUpd s9 dAnsIRev []) dAnsI ((s9 dAnsIRev).reverse ++ s9 dAnsI)
          have hs10_pkt : s10 dPktI = pktI := by
            dsimp [s10, s9, s8, s7]
            rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hs6_pkt]
          have hs10_ansI : s10 dAnsI = (src.take Q_slot).take Qi := by
            simp [s10, s9, s8, s7, sbUpd, hs6_ge dAnsI (by decide) (by decide) (by decide)]
          have hs10_lt : ∀ r : Fin 34, r.val < 12 → s10 r = [] := fun r hr => by
            dsimp [s10, s9, s8, s7]
            rw [upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide)),
              upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide)),
              upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide)),
              upd_ne _ _ (fin_ne_of_lt hr (by decide))]
            exact hs6_lt r hr
          have hs10_arg : s10 dArg = [] := by
            dsimp [s10, s9, s8, s7]
            rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide)]
            exact hs6_ge dArg (by decide) (by decide) (by decide)
          have hs10_scr1 : s10 dScr1 = [] := by
            dsimp [s10, s9, s8, s7]
            rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide)]
            exact hs6_ge dScr1 (by decide) (by decide) (by decide)
          have ecall := hCd1 s10 hs10_lt hs10_arg hs10_scr1
          rw [hs10_pkt, hs10_ansI] at ecall
          let bit := decide (BinaryMachine.evaluate G.mach.p_dec
            (pairPacket pktI ((src.take Q_slot).take Qi))
            (bmClock G.mach.cd G.mach.kd (pairPacket pktI ((src.take Q_slot).take Qi))) = some true)
          let s11 := sbUpd s10 dWordRev (bit :: s10 dWordRev)
          have eclP := sb_clear dPktI s11
          let s12 := sbUpd s11 dPktI []
          have eclA := sb_clear dAnsI s12
          let s13 := sbUpd s12 dAnsI []
          let s14 := sbUpd s13 dIdx (true :: s13 dIdx)
          have htake_M : ((src.take Q_slot).take Qi).length ≤ M := by
            conv_lhs => rw [List.length_take]
            exact le_trans (Nat.min_le_right _ _) hslot_M
          have hCd1_bd : Cd1 * (pktI.length + ((src.take Q_slot).take Qi).length + 2) ^ Dd1 ≤
              Cd1 * (cPkt + 1) ^ Dd1 * M ^ D_st := by
            have hM_k : M ≤ M ^ kPkt := by
              simpa using Nat.pow_le_pow_right hM1 (le_max_right G.k_out 1)
            have hsum_le : pktI.length + ((src.take Q_slot).take Qi).length + 2 ≤
                (cPkt + 1) * M ^ kPkt := by
              have hceq : (cPkt + 1) * M ^ kPkt = cPkt * M ^ kPkt + M ^ kPkt := by ring
              rw [hceq]; omega
            have hp1 := Nat.pow_le_pow_left hsum_le Dd1
            rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
            have hexp : kPkt * Dd1 ≤ D_st := by
              dsimp [D_st]
              exact le_trans (Nat.mul_le_mul_left kPkt (le_max_right _ _))
                (le_trans (le_max_left _ _) (le_max_right _ _))
            have hp2 := Nat.pow_le_pow_right hM1 hexp
            have hp3 := Nat.mul_le_mul_left Cd1 (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
            simpa [Nat.mul_assoc] using hp3
          have hs10_low : ∀ r : Fin 34, r.val < 17 → s10 r = s2 r := fun r hr => by
            dsimp [s10, s9, s8, s7, s6, s5, s4, s3]
            rw [upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide)),
              upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide)),
              upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide)),
              upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide)),
              upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide)),
              upd_ne _ _ (fin_ne_of_lt hr (by decide)), upd_ne _ _ (fin_ne_of_lt hr (by decide))]
          have hs2_low : ∀ r : Fin 34, r.val < 17 → r ≠ dSrc → s2 r = s0 r := fun r hr hns => by
            dsimp [s2, s1]
            rw [sbUpd_val_ne _ _ (by simp; omega), upd_ne _ _ hns,
              sbUpd_val_ne _ _ (by simp; omega), sbUpd_val_ne _ _ (by simp; omega)]
          have hs10_ge : ∀ r : Fin 34, 17 ≤ r.val → r ≠ dPktI → r ≠ dAnsI → s10 r = [] :=
            fun r hr hnp hna => by
              dsimp [s10, s9, s8, s7]
              by_cases h1 : r = dAnsIRev; · subst h1; simp
              by_cases h2 : r = dSlot; · subst h2; simp [hna, h1]
              by_cases h3 : r = dQi; · subst h3; simp [hna, h1, h2]
              rw [upd_ne _ _ hna, upd_ne _ _ h1, upd_ne _ _ h2,
                upd_ne _ _ h1, upd_ne _ _ h2, upd_ne _ _ h3, upd_ne _ _ h3]
              exact hs6_ge r hr h2 hnp
          have hs10_wr : s10 dWordRev = acc.reverse := by
            rw [hs10_low dWordRev (by decide), hs2_low dWordRev (by decide) (by decide), hs0_wr]
          have hs14_clean : DecLoopClean x (src.drop Q_slot) rem (i + 1) (acc ++ [bit]) s14 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [show s14 dX = s10 dX by
                  dsimp [s14, s13, s12, s11]; rw [sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide)],
                hs10_low dX (by decide), hs2_low dX (by decide) (by decide), hs0_x]
            · rw [show s14 dSrc = s10 dSrc by
                  dsimp [s14, s13, s12, s11]; rw [sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide)],
                hs10_low dSrc (by decide)]
              simp [s2]
            · rw [show s14 dLenCtr = s10 dLenCtr by
                  dsimp [s14, s13, s12, s11]; rw [sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide)],
                hs10_low dLenCtr (by decide), hs2_low dLenCtr (by decide) (by decide)]
              simp [s0]
            · show s14 dIdx = List.replicate (i + 1) true
              dsimp [s14, s13, s12, s11]
              rw [sbUpd_self, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), hs10_low dIdx (by decide),
                hs2_low dIdx (by decide) (by decide), hs0_idx, ← List.replicate_succ]
            · show s14 dWordRev = (acc ++ [bit]).reverse
              dsimp [s14, s13, s12, s11]
              rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), sbUpd_self, hs10_wr, List.reverse_append]
              rfl
            · intro r hr
              dsimp [s14, s13, s12, s11]
              rw [sbUpd_val_ne _ _ (by simp; omega), sbUpd_val_ne _ _ (by simp; omega),
                sbUpd_val_ne _ _ (by simp; omega), sbUpd_val_ne _ _ (by simp; omega),
                hs10_low r (by omega), hs2_low r (by omega) (fin_ne_of_lt hr (by decide))]
              exact hs0_lt r hr
            · intro r hr
              dsimp [s14, s13, s12, s11]
              rw [upd_ne _ _ (fin_ne_of_ge hr (by decide))]
              by_cases ha : r = dAnsI; · subst ha; simp
              by_cases hp : r = dPktI; · subst hp; simp [ha]
              rw [upd_ne _ _ ha, upd_ne _ _ hp, upd_ne _ _ (fin_ne_of_ge hr (by decide))]
              exact hs10_ge r hr hp ha
          have hrem' : rem + (i + 1) = G.outLen (List.replicate n true) := by dsimp [n]; omega
          have hsrc' : (src.drop Q_slot).length ≤ ans.length := by
            simp only [List.length_drop]; omega
          obtain ⟨st', eloop', hmatch'⟩ := ih (i + 1) (acc ++ [bit]) (src.drop Q_slot) s14
            hrem' hsrc' hs14_clean
          have hs3_rev_len : (s2 dSlotRev).length = (src.take Q_slot).length := by
            simp [s2, List.length_reverse]
          have hs9_rev_len : (s9 dAnsIRev).length = ((src.take Q_slot).take Qi).length := by
            simp [s9, s8, List.length_reverse]
          have hs11_pkt : (s11 dPktI).length = pktI.length := by
            dsimp [s11]; rw [sbUpd_val_ne _ _ (by decide), hs10_pkt]
          have hs12_ansI : (s12 dAnsI).length = ((src.take Q_slot).take Qi).length := by
            dsimp [s12, s11]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              hs10_ansI]
          have hs8_sl_len : (s8 dSlot).length ≤ (src.take Q_slot).length := by
            dsimp [s8]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self, List.length_drop]; omega
          have hrev_len1 : (src.take Q_slot).reverse.length ≤ Q_slot := by
            rw [List.length_reverse]; exact hslot_le
          have hafter_lin : 2 * (s11 dPktI).length + 2 + (2 * (s12 dAnsI).length + 2) +
              (3 * (s2 dSlotRev).length + 2) + (2 * (s8 dSlot).length + 2) +
              (3 * (s9 dAnsIRev).length + 2) + 8 ≤
              (2 * cPkt + 25) * M ^ D_st := by
            rw [hs11_pkt, hs12_ansI, hs3_rev_len, hs9_rev_len]
            have h8s' : (s8 dSlot).length ≤ M ^ D_st := le_trans hs8_sl_len (le_trans hslot_M hMD)
            have hsm : (src.take Q_slot).length ≤ M ^ D_st := le_trans hslot_M hMD
            have htake_M' : ((src.take Q_slot).take Qi).length ≤ M ^ D_st := le_trans htake_M hMD
            have h2p : 2 * pktI.length ≤ 2 * (cPkt * M ^ D_st) := Nat.mul_le_mul_left 2 hpkt_lin
            have h3 : (2 * cPkt + 25) * M ^ D_st = 2 * (cPkt * M ^ D_st) + 25 * M ^ D_st := by ring
            rw [h3]; omega
          have hstep_total :
              ((Cp1 * (n + 1) ^ Dp1 + (5 * Q_slot + 5)) +
                (3 * (s2 dSlotRev).length + 2) +
                ((7 * n + 7) + (14 * n + 7 * i + 20) + (2 * n + 2)) +
                Cp2 * (pktI.length + 1) ^ Dp2 + (5 * Qi + 5) +
                (2 * (s8 dSlot).length + 2) + (3 * (s9 dAnsIRev).length + 2) +
                (Cd1 * (pktI.length + ((src.take Q_slot).take Qi).length + 2) ^ Dd1 +
                (1 + (2 * (s11 dPktI).length + 2 + (2 * (s12 dAnsI).length + 2 + 2))))) + 2 ≤
              C_st * M ^ D_st := by
            have hCeq : C_st * M ^ D_st =
                (Cp1 + Cp2 * cPkt ^ Dp2 + 6 * cQ_slot +
                  5 * G.mach.cQ * cPkt ^ G.mach.kQ + 10 * cPkt + 45) * M ^ D_st +
                Cd1 * (cPkt + 1) ^ Dd1 * M ^ D_st + (2 * cPkt + 25) * M ^ D_st +
                (9 * cQ_slot + 25 * G.mach.cQ * cPkt ^ G.mach.kQ + 28 * cPkt + 50) * M ^ D_st := by
              dsimp [C_st]; ring
            have hrem_pos : (9 * cQ_slot + 25 * G.mach.cQ * cPkt ^ G.mach.kQ + 28 * cPkt + 50) *
                M ^ D_st ≥ 20 * M ^ D_st := by
              exact Nat.mul_le_mul_right _ (by omega)
            rw [hCeq]
            linarith only [hpre_bd, hCd1_bd, hafter_lin, hrem_pos, h1D]
          have heval_step : SB (decSlotLoop G cQ_slot kQ_slot) st 0 st'
              ((rem + 1 + 1) * (C_st * M ^ D_st) + 2) := by
            have hmul_eq : (rem + 1 + 1) * (C_st * M ^ D_st) + 2 =
                C_st * M ^ D_st + ((rem + 1) * (C_st * M ^ D_st) + 2) := by ring
            by_cases hbit : bit = true
            · have hdv : BinaryMachine.evaluate G.mach.p_dec
                  (pairPacket pktI ((src.take Q_slot).take Qi))
                  (bmClock G.mach.cd G.mach.kd (pairPacket pktI ((src.take Q_slot).take Qi))) =
                  some true := by simpa [bit] using hbit
              have hite : (if decide (BinaryMachine.evaluate G.mach.p_dec
                  (pairPacket pktI ((src.take Q_slot).take Qi))
                  (bmClock G.mach.cd G.mach.kd (pairPacket pktI ((src.take Q_slot).take Qi))) =
                  some true) = true then (0 : Fin 2) else 1) = 0 := by simp [hdv]
              rw [hite] at ecall
              have epw : SB (StackBlock.push dWordRev true) s10 0 s11 1 := by
                have h := sb_push dWordRev true s10
                rwa [show sbUpd s10 dWordRev (true :: s10 dWordRev) = s11 by
                  dsimp [s11]; rw [hbit]] at h
              have hbit_step := sb_seq2_0
                (B₁ := sbSeq1 (StackBlock.push dWordRev false)
                  (sbSeq1 (sbClear 34 dPktI) (sbSeq1 (sbClear 34 dAnsI)
                    (sbSeq1 (StackBlock.push dIdx true) (sbRet 1)))))
                ecall (sb_seq1 epw (sb_seq1 eclP (sb_seq1 eclA
                  (sb_seq1 (sb_push dIdx true s13) (sb_ret (1 : Fin 2) s14)))))
              have hcomb := sb_loop_step (sb_ifPop_true hlctr (sb_seq1 ep1 (sb_seq2_0 hpop1
                (sb_seq1 erev1 (sb_seq1 e1n (sb_seq1 epk (sb_seq1 ecl1 (sb_seq1 ep2
                  (sb_seq2_0 hpop2 (sb_seq1 eclS (sb_seq1 erev2 hbit_step))))))))))) eloop'
              have hs5_1n : (s5 d1n).length = n := by
                dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_1n, List.length_replicate]
              refine sb_weaken hcomb ?_
              rw [hmul_eq]; dsimp only [n, M] at hstep_total ⊢
              rw [hs5_1n, List.length_replicate, List.length_replicate]
              dsimp only [n]
              linarith only [hstep_total]
            · have hbitF : bit = false := Bool.eq_false_iff.mpr hbit
              have hdv : ¬ BinaryMachine.evaluate G.mach.p_dec
                  (pairPacket pktI ((src.take Q_slot).take Qi))
                  (bmClock G.mach.cd G.mach.kd (pairPacket pktI ((src.take Q_slot).take Qi))) =
                  some true := by
                intro hc; simp [bit, hc] at hbitF
              have hite : (if decide (BinaryMachine.evaluate G.mach.p_dec
                  (pairPacket pktI ((src.take Q_slot).take Qi))
                  (bmClock G.mach.cd G.mach.kd (pairPacket pktI ((src.take Q_slot).take Qi))) =
                  some true) = true then (0 : Fin 2) else 1) = 1 := by simp [hdv]
              rw [hite] at ecall
              have epw : SB (StackBlock.push dWordRev false) s10 0 s11 1 := by
                have h := sb_push dWordRev false s10
                rwa [show sbUpd s10 dWordRev (false :: s10 dWordRev) = s11 by
                  dsimp [s11]; rw [hbitF]] at h
              have hbit_step := sb_seq2_1
                (B₀ := sbSeq1 (StackBlock.push dWordRev true)
                  (sbSeq1 (sbClear 34 dPktI) (sbSeq1 (sbClear 34 dAnsI)
                    (sbSeq1 (StackBlock.push dIdx true) (sbRet 1)))))
                ecall (sb_seq1 epw (sb_seq1 eclP (sb_seq1 eclA
                  (sb_seq1 (sb_push dIdx true s13) (sb_ret (1 : Fin 2) s14)))))
              have hcomb := sb_loop_step (sb_ifPop_true hlctr (sb_seq1 ep1 (sb_seq2_0 hpop1
                (sb_seq1 erev1 (sb_seq1 e1n (sb_seq1 epk (sb_seq1 ecl1 (sb_seq1 ep2
                  (sb_seq2_0 hpop2 (sb_seq1 eclS (sb_seq1 erev2 hbit_step))))))))))) eloop'
              have hs5_1n : (s5 d1n).length = n := by
                dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_1n, List.length_replicate]
              refine sb_weaken hcomb ?_
              rw [hmul_eq]; dsimp only [n, M] at hstep_total ⊢
              rw [hs5_1n, List.length_replicate, List.length_replicate]
              dsimp only [n]
              linarith only [hstep_total]
          refine ⟨st', heval_step, ?_⟩
          have hQi_le' : G.mach.queryCount
              (pairPacket (List.replicate n true) (List.replicate i true)) ≤
              (src.take Q_slot).length := by
            dsimp [Qi, pktI] at hQi_le; exact hQi_le
          rw [decSlotsFn]; dsimp only
          simp only [hQsrc, hQi_le', ↓reduceIte]
          change match decSlotsFn G Q_slot n rem (i + 1) (acc ++ [bit]) (src.drop Q_slot) with
            | some w =>
                st' ⟨12, by omega⟩ = x ∧
                st' ⟨13, by omega⟩ = (src.drop Q_slot).drop (rem * Q_slot) ∧
                st' ⟨15, by omega⟩ = List.replicate ((i + 1) + rem) true ∧
                st' ⟨16, by omega⟩ = w.reverse ∧
                (∀ r : Fin 34, r.val < 12 → st' r = []) ∧
                (∀ r : Fin 34, 17 ≤ r.val → st' r = [])
            | none => st' ⟨17, by omega⟩ = [true] at hmatch'
          cases hm : decSlotsFn G Q_slot n rem (i + 1) (acc ++ [bit]) (src.drop Q_slot) with
          | none => simpa [hm] using hmatch'
          | some w =>
              simpa [hm, List.drop_drop, Nat.succ_mul, Nat.add_comm, Nat.add_assoc,
                Nat.add_left_comm] using hmatch'
        · simp only [hQi_le, ↓reduceIte, List.append_nil] at hpop2
          let s8' := sbUpd (sbUpd (sbUpd s7 dQi []) dSlot []) dAnsIRev (src.take Q_slot).reverse
          have ecS := sb_clear dSlot s8'
          let s9 := sbUpd s8' dSlot []
          have ecP := sb_clear dPktI s9
          let s10 := sbUpd s9 dPktI []
          have ecA := sb_clear dAnsIRev s10
          let s11 := sbUpd s10 dAnsIRev []
          have epf := sb_push dFail true s11
          let s12 := sbUpd s11 dFail (true :: s11 dFail)
          have hs12_fail : s12 dFail = [true] := by
            simp [s12, s11, s10, s9, s8', s7, hs6_ge dFail (by decide) (by decide) (by decide)]
          have hfail_bd :
              (Cp1 * (n + 1) ^ Dp1 + (5 * Q_slot + 5)) + (3 * (s2 dSlotRev).length + 2) +
              ((7 * n + 7) + (14 * n + 7 * i + 20) + (2 * n + 2)) +
              Cp2 * (pktI.length + 1) ^ Dp2 + (5 * Qi + 5) +
              ((2 * (s8' dSlot).length + 2) + ((2 * (s9 dPktI).length + 2) +
                ((2 * (s10 dAnsIRev).length + 2) + (1 + 1)))) + 2 ≤
              C_st * M ^ D_st := by
            have hs2_rev : (s2 dSlotRev).length ≤ Q_slot := by simp [s2, List.length_reverse]
            have hs8_sl : (s8' dSlot).length = 0 := by simp [s8']
            have hs9_pk : (s9 dPktI).length = pktI.length := by
              dsimp [s9, s8', s7]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), hs6_pkt]
            have hs10_ar : (s10 dAnsIRev).length = (src.take Q_slot).length := by
              dsimp [s10, s9, s8']; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_self, List.length_reverse]
            have hCeq : C_st * M ^ D_st =
                (Cp1 + Cp2 * cPkt ^ Dp2 + 6 * cQ_slot +
                  5 * G.mach.cQ * cPkt ^ G.mach.kQ + 10 * cPkt + 45) * M ^ D_st +
                (Cd1 * (cPkt + 1) ^ Dd1 + 9 * cQ_slot + 25 * G.mach.cQ * cPkt ^ G.mach.kQ +
                  30 * cPkt + 75) * M ^ D_st := by
              dsimp [C_st]; ring
            have hlin_tail : 3 * (s2 dSlotRev).length + 2 + (2 * (s8' dSlot).length + 2) +
                (2 * (s9 dPktI).length + 2) + (2 * (s10 dAnsIRev).length + 2) + 4 ≤
                (3 * cPkt + 75) * M ^ D_st := by
              rw [hs8_sl, hs9_pk, hs10_ar]
              have hrev_M : (s2 dSlotRev).length ≤ M ^ D_st :=
                le_trans (by rw [show s2 dSlotRev = (src.take Q_slot).reverse from rfl,
                  List.length_reverse]; exact hslot_M) hMD
              have hsm : (src.take Q_slot).length ≤ M ^ D_st := le_trans hslot_M hMD
              have hpkt2 : 2 * pktI.length ≤ 2 * (cPkt * M ^ D_st) :=
                Nat.mul_le_mul_left 2 hpkt_lin
              have h3 : (3 * cPkt + 75) * M ^ D_st = 3 * (cPkt * M ^ D_st) + 75 * M ^ D_st := by
                ring
              rw [h3]; omega
            have hrem_ge : (3 * cPkt + 75) * M ^ D_st ≤
                (Cd1 * (cPkt + 1) ^ Dd1 + 9 * cQ_slot + 25 * G.mach.cQ * cPkt ^ G.mach.kQ +
                  30 * cPkt + 75) * M ^ D_st :=
              Nat.mul_le_mul_right _ (by omega)
            rw [hCeq]
            linarith only [hpre_bd, hlin_tail, hrem_ge]
          have hs5_1n : (s5 d1n).length = n := by
            dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_1n, List.length_replicate]
          have hsb : SB (decSlotLoop G cQ_slot kQ_slot) st 0 s12
              ((rem + 1 + 1) * (C_st * M ^ D_st) + 2) := by
            refine sb_weaken (sb_loop_exit (sb_ifPop_true hlctr (sb_seq1 ep1 (sb_seq2_0 hpop1
              (sb_seq1 erev1 (sb_seq1 e1n (sb_seq1 epk (sb_seq1 ecl1 (sb_seq1 ep2
                (sb_seq2_1 hpop2 (sb_seq1 ecS (sb_seq1 ecP (sb_seq1 ecA
                  (sb_seq1 epf (sb_ret (0 : Fin 2) s12))))))))))))))) (le_trans ?_ hmul_step)
            dsimp only [n] at hfail_bd ⊢
            rw [hs5_1n, List.length_replicate, List.length_replicate]
            dsimp only [n]
            linarith only [hfail_bd]
          refine ⟨s12, hsb, ?_⟩
          have hQi_not : ¬ G.mach.queryCount
              (pairPacket (List.replicate n true) (List.replicate i true)) ≤
              (src.take Q_slot).length := by
            dsimp [Qi, pktI] at hQi_le; exact hQi_le
          rw [decSlotsFn]; dsimp only; simp only [hQsrc, hQi_not, ↓reduceIte]; exact hs12_fail
      · simp only [hQsrc, ↓reduceIte, List.append_nil] at hpop1
        let s2 := sbUpd (sbUpd (sbUpd s1 dQSlot []) dSrc []) dSlotRev src.reverse
        have ecSR := sb_clear dSlotRev s2
        let s3 := sbUpd s2 dSlotRev []
        have epf := sb_push dFail true s3
        let s4 := sbUpd s3 dFail (true :: s3 dFail)
        have hs4_fail : s4 dFail = [true] := by
          simp [s4, s3, s2, s1, hs0_ge dFail (by decide)]
        have hfail_bd :
            Cp1 * (n + 1) ^ Dp1 + (5 * Q_slot + 5) + ((2 * (s2 dSlotRev).length + 2) + 1) + 2 ≤
            C_st * M ^ D_st := by
          have hs2_sr : (s2 dSlotRev).length = src.length := by simp [s2]
          rw [hs2_sr]
          have hCeq : C_st * M ^ D_st = Cp1 * M ^ D_st + 15 * (cQ_slot * M ^ D_st) +
              (Cp2 * cPkt ^ Dp2 + Cd1 * (cPkt + 1) ^ Dd1 +
                30 * G.mach.cQ * cPkt ^ G.mach.kQ + 40 * cPkt + 120) * M ^ D_st := by
            dsimp [C_st]; ring
          have h120 : 2 * src.length + 10 ≤ 120 * M ^ D_st :=
            le_trans (show 2 * src.length + 10 ≤ 120 * M by dsimp [M]; omega)
              (Nat.mul_le_mul_left 120 hMD)
          have htail : 120 * M ^ D_st ≤ (Cp2 * cPkt ^ Dp2 + Cd1 * (cPkt + 1) ^ Dd1 +
              30 * G.mach.cQ * cPkt ^ G.mach.kQ + 40 * cPkt + 120) * M ^ D_st :=
            Nat.mul_le_mul_right _ (by omega)
          rw [hCeq]; linarith only [hCp1_bd, hQs_bd, h120, htail]
        have hsb : SB (decSlotLoop G cQ_slot kQ_slot) st 0 s4
            ((rem + 1 + 1) * (C_st * M ^ D_st) + 2) := by
          refine sb_weaken (sb_loop_exit (sb_ifPop_true hlctr
            (sb_seq1 ep1 (sb_seq2_1 hpop1 (sb_seq1 ecSR (sb_seq1 epf (sb_ret (0 : Fin 2) s4)))))))
            (le_trans ?_ hmul_step)
          dsimp only [n] at hfail_bd ⊢
          linarith only [hfail_bd]
        refine ⟨s4, hsb, ?_⟩
        rw [decSlotsFn]
        simp [hQsrc]
        exact hs4_fail

private theorem decSlotsFn_length (G : ClockedOracleTransducer) (Q_slot n : Nat) :
    ∀ (rem i : Nat) (acc src w : Word),
      decSlotsFn G Q_slot n rem i acc src = some w → w.length = acc.length + rem := by
  intro rem
  induction rem with
  | zero =>
      intro i acc src w h
      simp [decSlotsFn] at h
      subst h
      simp
  | succ rem ih =>
      intro i acc src w h
      rw [decSlotsFn] at h
      dsimp only at h
      split at h
      · split at h
        · have h1 := ih (i + 1) _ _ w h
          simp only [List.length_append, List.length_singleton] at h1
          omega
        · simp at h
      · simp at h

private noncomputable def decWordBody (G : ClockedOracleTransducer)
    (p_d : BinaryMachine.Program) (cd kd cQ_slot kQ_slot : Nat) : StackBlock 34 2 :=
  sbSeq1 (sbPolyP 34 G.c_out G.k_out 1 dX dLenCtr dBase dPow dScr1 dScr2)
    (sbSeq1 (decSlotLoop G cQ_slot kQ_slot)
      (sbIfPop dFail
        (sbSeq1 (sbClear 34 dIdx)
          (sbSeq1 (sbClear 34 dSrc)
            (sbSeq1 (sbRevInto 34 dWordRev dWord)
              (sbSeq2 (sbCallPairBM p_d cd kd 22 dX dWord dArg dScr1) (sbRet 1) (sbRet 0)))))
        (sbRet 0) (sbRet 0)))

private theorem decWordBody_spec (G : ClockedOracleTransducer)
    (p_d : BinaryMachine.Program) (cd kd cQ_slot kQ_slot : Nat) :
    ∃ C D : Nat, ∀ x ans : Word, ∃ st',
      SB (decWordBody G p_d cd kd cQ_slot kQ_slot)
        (fun i : Fin 34 => if i.val = 12 then x else if i.val = 13 then ans else [])
        (if decWordFn G p_d cd kd cQ_slot kQ_slot x ans then 1 else 0)
        st' (C * (x.length + ans.length + 2) ^ D) := by
  obtain ⟨Cp, Dp, hPp⟩ := sb_polyP_poly (k := 34) G.c_out G.k_out 1 (by omega)
    (rX := dX) (rOut := dLenCtr) (rBase := dBase) (rPow := dPow) (rScr1 := dScr1) (rScr2 := dScr2)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨C_step, D_step, hloop⟩ := decSlotLoop_spec G cQ_slot kQ_slot
  obtain ⟨Cd, Dd, hCd⟩ := sb_callPairBM p_d cd kd 22
    (rA := dX) (rB := dWord) (rArg := dArg) (rScr := dScr1) (by decide) (by decide)
  let kO := max G.k_out 1
  let Dtot := max Dp (max (D_step + kO) (kO * Dd))
  let Ctot := Cp + (G.c_out + 1) * C_step + Cd * (G.c_out + 2) ^ Dd + 20 * G.c_out + 20
  refine ⟨Ctot, Dtot, fun x ans => ?_⟩
  let M := x.length + ans.length + 2
  change ∃ st', SB (decWordBody G p_d cd kd cQ_slot kQ_slot)
    (fun i : Fin 34 => if i.val = 12 then x else if i.val = 13 then ans else [])
    (if decWordFn G p_d cd kd cQ_slot kQ_slot x ans then 1 else 0)
    st' (Ctot * M ^ Dtot)
  let st0 : SBState 34 := fun i => if i.val = 12 then x else if i.val = 13 then ans else []
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have h1D : 1 ≤ M ^ Dtot := Nat.one_le_pow _ _ hM1
  have hMD : M ≤ M ^ Dtot := by
    simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ Dtot by dsimp [Dtot]; omega)
  let len := G.outLen (List.replicate x.length true)
  have hlen_eq : len = G.c_out * (x.length + 1) ^ G.k_out := by
    simp [len, ClockedOracleTransducer.outLen]
  have hlen_k : len ≤ G.c_out * M ^ kO := by
    rw [hlen_eq]
    have h1 : x.length + 1 ≤ M := by dsimp [M]; omega
    exact Nat.mul_le_mul_left G.c_out (le_trans (Nat.pow_le_pow_left h1 G.k_out)
      (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
  have hlen_D : len ≤ G.c_out * M ^ Dtot :=
    le_trans hlen_k (Nat.mul_le_mul_left G.c_out (Nat.pow_le_pow_right hM1
      (le_trans (show kO ≤ D_step + kO by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))))
  have hMk : M ^ kO ≤ M ^ Dtot := Nat.pow_le_pow_right hM1
    (le_trans (show kO ≤ D_step + kO by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hCp_bd : Cp * (x.length + 1) ^ Dp ≤ Cp * M ^ Dtot :=
    Nat.mul_le_mul_left Cp (le_trans (Nat.pow_le_pow_left (by dsimp [M]; omega) Dp)
      (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
  have hloop_bd : (len + 1) * (C_step * M ^ D_step) ≤
      (G.c_out + 1) * C_step * M ^ Dtot := by
    have h1M : 1 ≤ M ^ kO := Nat.one_le_pow _ _ hM1
    have hl1 : len + 1 ≤ (G.c_out + 1) * M ^ kO := by
      have hr : (G.c_out + 1) * M ^ kO = G.c_out * M ^ kO + M ^ kO := by ring
      rw [hr]; omega
    have hm1 := Nat.mul_le_mul_right (C_step * M ^ D_step) hl1
    have hr : (G.c_out + 1) * M ^ kO * (C_step * M ^ D_step) =
        (G.c_out + 1) * C_step * M ^ (D_step + kO) := by
      rw [Nat.add_comm D_step kO, Nat.pow_add]; ring
    have hp : M ^ (D_step + kO) ≤ M ^ Dtot :=
      Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [hr] at hm1
    exact le_trans hm1 (Nat.mul_le_mul_left ((G.c_out + 1) * C_step) hp)
  have ep := hPp st0 rfl rfl rfl rfl rfl
  have hst0_x : st0 dX = x := rfl
  rw [hst0_x, ← hlen_eq] at ep
  let s1 := sbUpd st0 dLenCtr (List.replicate len true)
  have hs1_cl : DecLoopClean x ans len 0 [] s1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; rfl
    · dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; rfl
    · dsimp [s1]; exact sbUpd_self st0 dLenCtr (List.replicate len true)
    · dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; rfl
    · dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; rfl
    · intro r hr; dsimp [s1]; rw [sbUpd_val_ne _ _ (by simp; omega)]
      simp [st0, show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
    · intro r hr; dsimp [s1]; rw [sbUpd_val_ne _ _ (by simp; omega)]
      simp [st0, show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
  obtain ⟨s2, eloop, hmatch⟩ := hloop x ans len 0 [] ans s1 (by omega) le_rfl hs1_cl
  change SB (decSlotLoop G cQ_slot kQ_slot) s1 0 s2
    ((len + 1) * (C_step * M ^ D_step) + 2) at eloop
  cases hdec_eq : decSlotsFn G (cQ_slot * (x.length + 1) ^ kQ_slot) x.length len 0 [] ans with
  | none =>
      rw [hdec_eq] at hmatch
      have hf : decWordFn G p_d cd kd cQ_slot kQ_slot x ans = false := by
        simp [decWordFn, len, hdec_eq]
      rw [hf]
      have hs2f : s2 dFail = true :: [] := hmatch
      have eif := sb_ifPop_true (B0 := sbSeq1 (sbClear 34 dIdx) (sbSeq1 (sbClear 34 dSrc)
        (sbSeq1 (sbRevInto 34 dWordRev dWord) (sbSeq2 (sbCallPairBM p_d cd kd 22 dX dWord dArg dScr1)
          (sbRet 1) (sbRet 0))))) (Bf := sbRet 0) hs2f (sb_ret (0 : Fin 2) _)
      refine ⟨_, sb_weaken (by dsimp only [decWordBody]; exact sb_seq1 ep (sb_seq1 eloop eif)) ?_⟩
      have hCeq : Ctot * M ^ Dtot = Cp * M ^ Dtot + (G.c_out + 1) * C_step * M ^ Dtot +
          (Cd * (G.c_out + 2) ^ Dd + 20 * G.c_out + 20) * M ^ Dtot := by
        dsimp [Ctot]; ring
      have h4 : 10 ≤ (Cd * (G.c_out + 2) ^ Dd + 20 * G.c_out + 20) * M ^ Dtot := by
        have h20 : 20 ≤ Cd * (G.c_out + 2) ^ Dd + 20 * G.c_out + 20 := by omega
        have h20M : 20 * M ^ Dtot ≤ (Cd * (G.c_out + 2) ^ Dd + 20 * G.c_out + 20) * M ^ Dtot :=
          Nat.mul_le_mul_right _ h20
        have h20_1 : 20 ≤ 20 * M ^ Dtot := Nat.le_mul_of_pos_right 20 h1D
        omega
      rw [hCeq]; linarith only [hCp_bd, hloop_bd, h4]
  | some w =>
      rw [hdec_eq] at hmatch
      rcases hmatch with ⟨hs2x, hs2s, hs2idx, hs2wr, hs2lt, hs2ge⟩
      have hw_len : w.length = len := by
        simpa using decSlotsFn_length G (cQ_slot * (x.length + 1) ^ kQ_slot) x.length len 0 [] ans w
          hdec_eq
      have hs2f : s2 dFail = [] := hs2ge dFail (by decide)
      have ecI := sb_clear dIdx s2
      let s3 := sbUpd s2 dIdx []
      have ecS := sb_clear dSrc s3
      let s4 := sbUpd s3 dSrc []
      have erW := sb_revInto (src := dWordRev) (dst := dWord) (by decide) s4
      let s5 := sbUpd (sbUpd s4 dWordRev []) dWord ((s4 dWordRev).reverse ++ s4 dWord)
      have hs5_x : s5 dX = x := by
        dsimp [s5, s4, s3]
        rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs2x]
      have hs4_wr : s4 dWordRev = w.reverse := by
        dsimp [s4, s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs2wr]
      have hs4_w : s4 dWord = [] := by
        dsimp [s4, s3]
        rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs2ge dWord (by decide)]
      have hs5_w : s5 dWord = w := by
        dsimp [s5]
        rw [sbUpd_self, hs4_wr, hs4_w, List.reverse_reverse, List.append_nil]
      have hs5_lt : ∀ r : Fin 34, r.val < 12 → s5 r = [] := fun r hr => by
        dsimp [s5, s4, s3]
        rw [sbUpd_val_ne _ _ (by simp; omega), sbUpd_val_ne _ _ (by simp; omega),
          sbUpd_val_ne _ _ (by simp; omega), sbUpd_val_ne _ _ (by simp; omega)]
        exact hs2lt r hr
      have hs5_arg : s5 dArg = [] := by
        dsimp [s5, s4, s3]
        rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
        exact hs2ge dArg (by decide)
      have hs5_scr1 : s5 dScr1 = [] := by
        dsimp [s5, s4, s3]
        rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
        exact hs2ge dScr1 (by decide)
      have ecall := hCd s5 hs5_lt hs5_arg hs5_scr1
      rw [hs5_x, hs5_w] at ecall
      have hCd_bd : Cd * (x.length + w.length + 2) ^ Dd ≤
          Cd * (G.c_out + 2) ^ Dd * M ^ Dtot := by
        have hsum : x.length + w.length + 2 ≤ (G.c_out + 2) * M ^ kO := by
          have h1 : M ≤ M ^ kO := by
            simpa using Nat.pow_le_pow_right hM1 (le_max_right G.k_out 1)
          have hceq : (G.c_out + 2) * M ^ kO = G.c_out * M ^ kO + 2 * M ^ kO := by ring
          rw [hceq, hw_len]
          have hx2 : x.length + 2 ≤ M := by dsimp [M]; omega
          have hlen_k' : len ≤ G.c_out * M ^ kO := hlen_k
          omega
        have hp1 := Nat.pow_le_pow_left hsum Dd
        rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
        have hp2 : M ^ (kO * Dd) ≤ M ^ Dtot :=
          Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_right _ _))
        have hp3 := Nat.mul_le_mul_left Cd (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
        simpa [Nat.mul_assoc] using hp3
      have htail_lin : (2 * (s2 dIdx).length + 2) + (2 * (s3 dSrc).length + 2) +
          (3 * (s4 dWordRev).length + 2) + 4 ≤ (20 * G.c_out + 20) * M ^ Dtot := by
        have l1 : (s2 dIdx).length = len := by rw [hs2idx, List.length_replicate, Nat.zero_add]
        have l2 : (s3 dSrc).length ≤ ans.length := by
          dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), hs2s, List.length_drop]; omega
        have l3 : (s4 dWordRev).length = len := by
          dsimp [s4, s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            hs2wr, List.length_reverse, hw_len]
        rw [l1, l3]
        have hC20 : (20 * G.c_out + 20) * M ^ Dtot =
            20 * (G.c_out * M ^ Dtot) + 20 * M ^ Dtot := by ring
        rw [hC20]
        have hm_ans : ans.length ≤ M ^ Dtot := le_trans (by dsimp [M]; omega) hMD
        have hlen_d' : len ≤ G.c_out * M ^ Dtot := hlen_D
        omega
      have hCtot_bd : Cp * (x.length + 1) ^ Dp + (((len + 1) * (C_step * M ^ D_step) + 2) +
          (1 + ((2 * (s2 dIdx).length + 2) + ((2 * (s3 dSrc).length + 2) +
          ((3 * (s4 dWordRev).length + 2) + (Cd * (x.length + w.length + 2) ^ Dd + 1)))))) ≤
          Ctot * M ^ Dtot := by
        have hCeq : Ctot * M ^ Dtot = Cp * M ^ Dtot + (G.c_out + 1) * C_step * M ^ Dtot +
            Cd * (G.c_out + 2) ^ Dd * M ^ Dtot + (20 * G.c_out + 20) * M ^ Dtot := by
          dsimp [Ctot]; ring
        rw [hCeq]
        linarith only [hCp_bd, hloop_bd, hCd_bd, htail_lin]
      by_cases hdv : BinaryMachine.evaluate p_d (pairPacket x w)
          (bmClock cd kd (pairPacket x w)) = some true
      · have ht : decWordFn G p_d cd kd cQ_slot kQ_slot x ans = true := by
          simp [decWordFn, len, hdec_eq, hdv]
        simp only [ht, ↓reduceIte]
        simp only [hdv] at ecall
        have hif := sb_ifPop_empty (B0 := sbSeq1 (sbClear 34 dIdx) (sbSeq1 (sbClear 34 dSrc)
          (sbSeq1 (sbRevInto 34 dWordRev dWord) (sbSeq2 (sbCallPairBM p_d cd kd 22 dX dWord dArg dScr1)
            (sbRet 1) (sbRet 0))))) (Bf := sbRet 0) (Bt := sbRet 0) hs2f
          (sb_seq1 ecI (sb_seq1 ecS (sb_seq1 erW (sb_seq2_0 ecall (sb_ret (1 : Fin 2) s5)))))
        exact ⟨_, sb_weaken (by dsimp only [decWordBody]; exact sb_seq1 ep (sb_seq1 eloop hif))
          hCtot_bd⟩
      · have hf : decWordFn G p_d cd kd cQ_slot kQ_slot x ans = false := by
          simp [decWordFn, len, hdec_eq, hdv]
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        simp only [hdv] at ecall
        have hif := sb_ifPop_empty (B0 := sbSeq1 (sbClear 34 dIdx) (sbSeq1 (sbClear 34 dSrc)
          (sbSeq1 (sbRevInto 34 dWordRev dWord) (sbSeq2 (sbCallPairBM p_d cd kd 22 dX dWord dArg dScr1)
            (sbRet 1) (sbRet 0))))) (Bf := sbRet 0) (Bt := sbRet 0) hs2f
          (sb_seq1 ecI (sb_seq1 ecS (sb_seq1 erW (sb_seq2_1 ecall (sb_ret (0 : Fin 2) s5)))))
        exact ⟨_, sb_weaken (by dsimp only [decWordBody]; exact sb_seq1 ep (sb_seq1 eloop hif))
          hCtot_bd⟩

private theorem comb_slot_answers
    (G : ClockedOracleTransducer) (p_qcont p_qbit : BinaryMachine.Program)
    (cq kq cQ_slot kQ_slot : Nat) (hQ1 : 1 ≤ cQ_slot) (O : Word → Bool) (x : Word)
    (_hQ_ge : ∀ i : Nat, i < G.outLen (List.replicate x.length true) →
      G.mach.queryCount (pairPacket (List.replicate x.length true) (List.replicate i true)) ≤
        cQ_slot * (x.length + 1) ^ kQ_slot)
    (hL_ge : ∀ i : Nat, i < G.outLen (List.replicate x.length true) →
      G.mach.maxQueryLen (pairPacket (List.replicate x.length true) (List.replicate i true)) ≤
        G.mach.cL * (G.c_out + 3) ^ G.mach.kL *
          (x.length + 1) ^ (G.mach.kL * max G.k_out 1))
    (hbq : ∀ ans : Word, (combQueryFn G cQ_slot kQ_slot hQ1 x ans).length ≤
        G.mach.cL * (G.c_out + 3) ^ G.mach.kL *
          (x.length + 1) ^ (G.mach.kL * max G.k_out 1) →
      bmBuildQuery p_qcont p_qbit cq kq
          (G.mach.cL * (G.c_out + 3) ^ G.mach.kL *
            (x.length + 1) ^ (G.mach.kL * max G.k_out 1)) x ans =
        combQueryFn G cQ_slot kQ_slot hQ1 x ans) :
    let Q_slot := cQ_slot * (x.length + 1) ^ kQ_slot
    let L_slot := G.mach.cL * (G.c_out + 3) ^ G.mach.kL *
      (x.length + 1) ^ (G.mach.kL * max G.k_out 1)
    ∀ (i : Nat), i < G.outLen (List.replicate x.length true) →
      ∀ (s : Nat), s ≤ Q_slot →
        ∃ slot_s : Word, slot_s.length = s ∧
          bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot + s) =
            bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot) ++ slot_s ∧
          (let pktI := pairPacket (List.replicate x.length true) (List.replicate i true)
           let Qi := G.mach.queryCount pktI
           (s ≤ Qi →
              slot_s = bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                (G.mach.maxQueryLen pktI) O pktI s) ∧
           (Qi ≤ s →
              slot_s.take Qi = bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                (G.mach.maxQueryLen pktI) O pktI Qi)) := by
  intro Q_slot L_slot i hi s
  induction s with
  | zero =>
      intro _hs
      refine ⟨[], rfl, by simp, fun _ => rfl, fun hq => ?_⟩
      have hq0 : G.mach.queryCount (pairPacket (List.replicate x.length true)
          (List.replicate i true)) = 0 := Nat.eq_zero_of_le_zero hq
      simp [hq0, bmOracleAnswers]
  | succ s ih =>
      intro hs
      obtain ⟨slot_s, hlen_s, happ_s, hpre_s, hdone_s⟩ := ih (Nat.le_of_succ_le hs)
      let pktI := pairPacket (List.replicate x.length true) (List.replicate i true)
      let Qi := G.mach.queryCount pktI
      let q_next := bmBuildQuery p_qcont p_qbit cq kq L_slot x
        (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot + s))
      refine ⟨slot_s ++ [O q_next], by simp [hlen_s], ?_, ?_, ?_⟩
      · have heq : i * Q_slot + (s + 1) = (i * Q_slot + s) + 1 := by omega
        rw [heq, bmOracleAnswers, happ_s, List.append_assoc]
        dsimp [q_next]; rw [happ_s]
      · intro hsQi
        have hsQi' : s ≤ Qi := Nat.le_of_succ_le hsQi
        have hltQi : s < Qi := hsQi
        have hsl_lt_Q : slot_s.length < Q_slot := by omega
        have hQs : 1 ≤ Q_slot := Nat.mul_pos hQ1 (Nat.one_le_pow _ _ (Nat.succ_pos _))
        have hpre_len : (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot)).length =
            i * Q_slot := bmOracleAnswers_length _ _ _ _ _ _ _ (i * Q_slot)
        have hsp : splitSlotsFn Q_slot hQs
            (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot) ++ slot_s) 0 =
            (i, slot_s) := by
          simpa using splitSlotsFn_append_mul Q_slot hQs i _ slot_s 0 hpre_len hsl_lt_Q
        have hcomb_eq : combQueryFn G cQ_slot kQ_slot hQ1 x
            (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot) ++ slot_s) =
            bmBuildQuery G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
              (G.mach.maxQueryLen pktI) pktI slot_s := by
          dsimp [combQueryFn]
          rw [hsp]
          have hlt_sl : slot_s.length < G.mach.queryCount
              (pairPacket (List.replicate x.length true) (List.replicate i true)) := by
            dsimp [Qi, pktI] at hltQi; omega
          simp [hlt_sl]; rfl
        have hcomb_len : (combQueryFn G cQ_slot kQ_slot hQ1 x
            (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot) ++ slot_s)).length ≤
            L_slot := by
          rw [hcomb_eq]
          exact le_trans (UniformOUP.bmBuildQuery_length_le _ _ _ _ _ _ _) (hL_ge i hi)
        have hq_eq : q_next = bmBuildQuery G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
            (G.mach.maxQueryLen pktI) pktI slot_s := by
          dsimp [q_next]
          rw [happ_s, hbq _ hcomb_len, hcomb_eq]
        rw [hq_eq, hpre_s hsQi', bmOracleAnswers]
      · intro hQi_succ
        by_cases hQi_s : Qi ≤ s
        · have hQi_le_s : G.mach.queryCount (pairPacket (List.replicate x.length true)
              (List.replicate i true)) ≤ slot_s.length := by
            dsimp [Qi, pktI] at hQi_s; omega
          rw [List.take_append_of_le_length hQi_le_s]
          exact hdone_s hQi_s
        · have hseq : s + 1 = Qi := by dsimp [Qi, pktI] at hQi_s ⊢; omega
          have hsQi' : s + 1 ≤ Qi := by omega
          have hsl_lt_Q : slot_s.length < Q_slot := by omega
          have hQs : 1 ≤ Q_slot := Nat.mul_pos hQ1 (Nat.one_le_pow _ _ (Nat.succ_pos _))
          have hpre_len : (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot)).length =
              i * Q_slot := bmOracleAnswers_length _ _ _ _ _ _ _ (i * Q_slot)
          have hsp : splitSlotsFn Q_slot hQs
              (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot) ++ slot_s) 0 =
              (i, slot_s) := by
            simpa using splitSlotsFn_append_mul Q_slot hQs i _ slot_s 0 hpre_len hsl_lt_Q
          have hltQi : s < Qi := by omega
          have hcomb_eq : combQueryFn G cQ_slot kQ_slot hQ1 x
              (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot) ++ slot_s) =
              bmBuildQuery G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                (G.mach.maxQueryLen pktI) pktI slot_s := by
            dsimp [combQueryFn]
            rw [hsp]
            have hlt_sl : slot_s.length < G.mach.queryCount
                (pairPacket (List.replicate x.length true) (List.replicate i true)) := by
              dsimp [Qi, pktI] at hltQi; omega
            simp [hlt_sl]; rfl
          have hcomb_len : (combQueryFn G cQ_slot kQ_slot hQ1 x
              (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot) ++ slot_s)).length ≤
              L_slot := by
            rw [hcomb_eq]
            exact le_trans (UniformOUP.bmBuildQuery_length_le _ _ _ _ _ _ _) (hL_ge i hi)
          have hq_eq : q_next = bmBuildQuery G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
              (G.mach.maxQueryLen pktI) pktI slot_s := by
            dsimp [q_next]
            rw [happ_s, hbq _ hcomb_len, hcomb_eq]
          have hnext : slot_s ++ [O q_next] =
              bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                (G.mach.maxQueryLen pktI) O pktI (s + 1) := by
            rw [hq_eq, hpre_s (Nat.le_of_lt hltQi), bmOracleAnswers]
          rw [hnext, show G.mach.queryCount (pairPacket (List.replicate x.length true)
            (List.replicate i true)) = s + 1 from by dsimp [Qi, pktI] at hseq; exact hseq.symm]
          exact List.take_of_length_le (by rw [bmOracleAnswers_length])

private theorem comb_decSlots_eq (rem : Nat)
    (G : ClockedOracleTransducer) (p_qcont p_qbit : BinaryMachine.Program)
    (cq kq cQ_slot kQ_slot : Nat) (hQ1 : 1 ≤ cQ_slot) (O : Word → Bool) (x : Word)
    (hQ_ge : ∀ i : Nat, i < G.outLen (List.replicate x.length true) →
      G.mach.queryCount (pairPacket (List.replicate x.length true) (List.replicate i true)) ≤
        cQ_slot * (x.length + 1) ^ kQ_slot)
    (hL_ge : ∀ i : Nat, i < G.outLen (List.replicate x.length true) →
      G.mach.maxQueryLen (pairPacket (List.replicate x.length true) (List.replicate i true)) ≤
        G.mach.cL * (G.c_out + 3) ^ G.mach.kL *
          (x.length + 1) ^ (G.mach.kL * max G.k_out 1))
    (hbq : ∀ ans : Word, (combQueryFn G cQ_slot kQ_slot hQ1 x ans).length ≤
        G.mach.cL * (G.c_out + 3) ^ G.mach.kL *
          (x.length + 1) ^ (G.mach.kL * max G.k_out 1) →
      bmBuildQuery p_qcont p_qbit cq kq
          (G.mach.cL * (G.c_out + 3) ^ G.mach.kL *
            (x.length + 1) ^ (G.mach.kL * max G.k_out 1)) x ans =
        combQueryFn G cQ_slot kQ_slot hQ1 x ans) :
    let Q_slot := cQ_slot * (x.length + 1) ^ kQ_slot
    let L_slot := G.mach.cL * (G.c_out + 3) ^ G.mach.kL *
      (x.length + 1) ^ (G.mach.kL * max G.k_out 1)
    let len := G.outLen (List.replicate x.length true)
    let A_full := bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (len * Q_slot)
    ∀ (i : Nat) (acc : Word), rem + i = len →
      decSlotsFn G Q_slot x.length rem i acc (A_full.drop (i * Q_slot)) =
        some (acc ++ (List.range rem).map fun t =>
          decide (G.mach.eval O (pairPacket (List.replicate x.length true)
            (List.replicate (i + t) true)) = some true)) := by
  intro Q_slot L_slot len A_full
  induction rem with
  | zero =>
      intro i acc _h
      simp [decSlotsFn]
  | succ rem ih =>
      intro i acc hrem
      have hi : i < len := by omega
      have hslot := comb_slot_answers G p_qcont p_qbit cq kq cQ_slot kQ_slot hQ1 O x hQ_ge hL_ge hbq
        i hi Q_slot le_rfl
      rcases hslot with ⟨slot, hslot_len, hslot_app, _hpre, hdone⟩
      have hlen_full : A_full.length = len * Q_slot := bmOracleAnswers_length _ _ _ _ _ _ _ (len * Q_slot)
      have hprefix_take : A_full.take ((i + 1) * Q_slot) =
          bmOracleAnswers p_qcont p_qbit cq kq L_slot O x ((i + 1) * Q_slot) := by
        -- every prefix of bmOracleAnswers is bmOracleAnswers!
        have hdrop : ∀ m k : Nat, k ≤ m →
            (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x m).take k =
              bmOracleAnswers p_qcont p_qbit cq kq L_slot O x k := by
          intro m k hkm
          induction m with
          | zero =>
              have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
              subst hk0; rfl
          | succ m ihm =>
              by_cases hk_eq : k = m + 1
              · subst hk_eq
                exact List.take_of_length_le (by rw [bmOracleAnswers_length])
              · have hk_le : k ≤ m := by omega
                rw [bmOracleAnswers, List.take_append_of_le_length (by rw [bmOracleAnswers_length]; exact hk_le)]
                exact ihm hk_le
        exact hdrop (len * Q_slot) ((i + 1) * Q_slot) (Nat.mul_le_mul_right Q_slot (by omega))
      have htake_eq : A_full.take (i * Q_slot + Q_slot) =
          A_full.take (i * Q_slot) ++ (A_full.drop (i * Q_slot)).take Q_slot := by
        rw [List.take_add]
      have hpre_i : A_full.take (i * Q_slot) =
          bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (i * Q_slot) := by
        have hdrop : ∀ m k : Nat, k ≤ m →
            (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x m).take k =
              bmOracleAnswers p_qcont p_qbit cq kq L_slot O x k := by
          intro m k hkm
          induction m with
          | zero => have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm; subst hk0; rfl
          | succ m ihm =>
              by_cases hk_eq : k = m + 1
              · subst hk_eq; exact List.take_of_length_le (by rw [bmOracleAnswers_length])
              · have hk_le : k ≤ m := by omega
                rw [bmOracleAnswers, List.take_append_of_le_length (by rw [bmOracleAnswers_length]; exact hk_le)]
                exact ihm hk_le
        exact hdrop (len * Q_slot) (i * Q_slot) (Nat.mul_le_mul_right Q_slot (by omega))
      have hslot_eq : (A_full.drop (i * Q_slot)).take Q_slot = slot := by
        have h1 : (i + 1) * Q_slot = i * Q_slot + Q_slot := by ring
        rw [h1] at hprefix_take
        rw [hprefix_take, hslot_app] at htake_eq
        rw [hpre_i] at htake_eq
        exact List.append_cancel_left htake_eq.symm
      have hQi_le : G.mach.queryCount (pairPacket (List.replicate x.length true)
          (List.replicate i true)) ≤ Q_slot := hQ_ge i hi
      have hsrc_le : Q_slot ≤ (A_full.drop (i * Q_slot)).length := by
        simp only [List.length_drop, hlen_full]
        have : (i + 1) * Q_slot ≤ len * Q_slot := Nat.mul_le_mul_right Q_slot (by omega)
        have : i * Q_slot + Q_slot = (i + 1) * Q_slot := by ring
        omega
      have hdrop_eq : (A_full.drop (i * Q_slot)).drop Q_slot = A_full.drop ((i + 1) * Q_slot) := by
        rw [List.drop_drop, show i * Q_slot + Q_slot = (i + 1) * Q_slot by ring]
      have hbit_eq :
          decide (BinaryMachine.evaluate G.mach.p_dec
            (pairPacket (pairPacket (List.replicate x.length true) (List.replicate i true))
              (slot.take (G.mach.queryCount (pairPacket (List.replicate x.length true)
                (List.replicate i true)))))
            (bmClock G.mach.cd G.mach.kd
              (pairPacket (pairPacket (List.replicate x.length true) (List.replicate i true))
                (slot.take (G.mach.queryCount (pairPacket (List.replicate x.length true)
                  (List.replicate i true)))))) = some true) =
          decide (G.mach.eval O (pairPacket (List.replicate x.length true)
            (List.replicate i true)) = some true) := by
        rw [hdone hQi_le]
        rfl
      rw [decSlotsFn]
      simp only [hsrc_le, ↓reduceIte, hslot_eq, hslot_len, hQi_le, hbit_eq, hdrop_eq]
      rw [ih (i + 1) (acc ++ [decide (G.mach.eval O (pairPacket (List.replicate x.length true)
        (List.replicate i true)) = some true)]) (by omega)]
      congr 1
      have hmap : (List.range (rem + 1)).map (fun t =>
            decide (G.mach.eval O (pairPacket (List.replicate x.length true)
              (List.replicate (i + t) true)) = some true)) =
          decide (G.mach.eval O (pairPacket (List.replicate x.length true)
            (List.replicate i true)) = some true) ::
          (List.range rem).map (fun t =>
            decide (G.mach.eval O (pairPacket (List.replicate x.length true)
              (List.replicate (i + 1 + t) true)) = some true)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [Function.comp_def, Nat.add_comm, Nat.add_left_comm]
      rw [hmap, List.append_assoc]
      rfl

/-- Every language in `OGTD[ONP]` lies in `P^{ONP}` (`TR26-352` Section 3 / Corollary 5.3). -/
theorem inBM_OGTD_ONP_implies_inBM_P_ONP {L : Word → Bool}
    (h : InBM_OGTD_ONP L) : ∃ A : Word → Bool, InBM_ONP A ∧ InBM_P_Lang A L := by
  rcases h with ⟨O_yes, O_no, G, D, _hdisj, ⟨hcompl, hO_onp⟩, ⟨p_d, cd, kd, hpD⟩, hspec⟩
  let cQ_slot := G.mach.cQ * (G.c_out + 3) ^ G.mach.kQ + 1
  let kQ_slot := G.mach.kQ * max G.k_out 1
  have hQ1 : 1 ≤ cQ_slot := Nat.succ_pos _
  obtain ⟨Cq, Dq, hsbQ⟩ := sbQBuild_spec G cQ_slot kQ_slot hQ1
  let Cq' := max Cq (G.mach.cL * 2 ^ G.mach.kL)
  let Dq' := max Dq G.mach.kL
  have hsbQ' : ∀ st : SBState 36,
      (∀ r : Fin 36, r.val < 12 → st r = []) →
      (∀ r : Fin 36, 14 ≤ r.val → st r = []) →
      SB (sbQBuild G cQ_slot kQ_slot) st 0
        (sbUpd st ⟨14, by omega⟩
          (combQueryFn G cQ_slot kQ_slot hQ1 (st ⟨12, by omega⟩) (st ⟨13, by omega⟩)))
        (Cq' * ((st ⟨12, by omega⟩).length + (st ⟨13, by omega⟩).length + 2) ^ Dq') := by
    intro st hlt hge
    refine sb_weaken (hsbQ st hlt hge) ?_
    exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  obtain ⟨p_qcont, p_qbit, cq, kq, hbq⟩ := compileQueryBuilder 20 Cq' Dq'
    (sbQBuild G cQ_slot kQ_slot) (combQueryFn G cQ_slot kQ_slot hQ1)
    (fun pkt ans => by
      have h1 := combQueryFn_length_le G cQ_slot kQ_slot hQ1 pkt ans
      exact le_trans h1 (Nat.mul_le_mul (le_max_right _ _)
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
    hsbQ'
  obtain ⟨Cdec, Ddec, hsbDec⟩ := decWordBody_spec G p_d cd kd cQ_slot kQ_slot
  obtain ⟨p_dec, cd_c, kd_c, hpDec⟩ := sbCompilePairDecider 19
    (decWordBody G p_d cd kd cQ_slot kQ_slot) (decWordFn G p_d cd kd cQ_slot kQ_slot)
    Cdec Ddec hsbDec
  let M_comb : ClockedOracleMachine :=
    { p_qcont := p_qcont
      p_qbit := p_qbit
      p_dec := p_dec
      cQ := G.c_out * cQ_slot
      kQ := G.k_out + kQ_slot
      cL := G.mach.cL * (G.c_out + 3) ^ G.mach.kL
      kL := G.mach.kL * max G.k_out 1
      cq := cq
      kq := kq
      cd := cd_c
      kd := kd_c }
  refine ⟨O_yes, hO_onp, M_comb, fun O hO x => ?_⟩
  have hPV : PromiseValid O_yes O_no O := fun q =>
    ⟨(hO q).1, fun hno => (hO q).2 (by dsimp only; rw [← hcompl q]; exact hno)⟩
  have hpkt_bd : ∀ i : Nat, i < G.outLen (List.replicate x.length true) →
      (pairPacket (List.replicate x.length true) (List.replicate i true)).length + 1 ≤
        (G.c_out + 3) * (x.length + 1) ^ max G.k_out 1 := by
    intro i hi
    have h1 : G.outLen (List.replicate x.length true) = G.c_out * (x.length + 1) ^ G.k_out := by
      simp [ClockedOracleTransducer.outLen]
    have hxp : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hxn : x.length + 1 ≤ (x.length + 1) ^ max G.k_out 1 := by
      simpa using Nat.pow_le_pow_right hxp (le_max_right G.k_out 1)
    have hxk : (x.length + 1) ^ G.k_out ≤ (x.length + 1) ^ max G.k_out 1 :=
      Nat.pow_le_pow_right hxp (le_max_left G.k_out 1)
    have hr : (G.c_out + 3) * (x.length + 1) ^ max G.k_out 1 =
        G.c_out * (x.length + 1) ^ max G.k_out 1 + 3 * (x.length + 1) ^ max G.k_out 1 := by ring
    rw [pairPacket_length, List.length_replicate, List.length_replicate, hr]
    have hg_le : i ≤ G.c_out * (x.length + 1) ^ max G.k_out 1 :=
      le_trans (Nat.le_of_lt (h1 ▸ hi)) (Nat.mul_le_mul_left G.c_out hxk)
    omega
  have hQ_ge : ∀ i : Nat, i < G.outLen (List.replicate x.length true) →
      G.mach.queryCount (pairPacket (List.replicate x.length true) (List.replicate i true)) ≤
        cQ_slot * (x.length + 1) ^ kQ_slot := by
    intro i hi
    have hp1 := Nat.pow_le_pow_left (hpkt_bd i hi) G.mach.kQ
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (max G.k_out 1) G.mach.kQ] at hp1
    have h2 := Nat.mul_le_mul_left G.mach.cQ hp1
    have h3 : G.mach.cQ * (G.c_out + 3) ^ G.mach.kQ ≤ cQ_slot := by dsimp [cQ_slot]; omega
    exact le_trans (by simpa [ClockedOracleMachine.queryCount, Nat.mul_assoc] using h2)
      (Nat.mul_le_mul_right _ h3)
  have hL_ge : ∀ i : Nat, i < G.outLen (List.replicate x.length true) →
      G.mach.maxQueryLen (pairPacket (List.replicate x.length true) (List.replicate i true)) ≤
        G.mach.cL * (G.c_out + 3) ^ G.mach.kL *
          (x.length + 1) ^ (G.mach.kL * max G.k_out 1) := by
    intro i hi
    have hp1 := Nat.pow_le_pow_left (hpkt_bd i hi) G.mach.kL
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (max G.k_out 1) G.mach.kL] at hp1
    have h2 : G.mach.maxQueryLen (pairPacket (List.replicate x.length true) (List.replicate i true)) ≤
        G.mach.cL * ((G.c_out + 3) ^ G.mach.kL * (x.length + 1) ^ (G.mach.kL * max G.k_out 1)) := by
      simpa [ClockedOracleMachine.maxQueryLen, Nat.mul_assoc] using Nat.mul_le_mul_left G.mach.cL hp1
    rw [← Nat.mul_assoc] at h2
    exact h2
  let Q_slot := cQ_slot * (x.length + 1) ^ kQ_slot
  let L_slot := G.mach.cL * (G.c_out + 3) ^ G.mach.kL *
    (x.length + 1) ^ (G.mach.kL * max G.k_out 1)
  let len := G.outLen (List.replicate x.length true)
  have hMQ : M_comb.queryCount x = len * Q_slot := by
    dsimp [M_comb, ClockedOracleMachine.queryCount, len, Q_slot, ClockedOracleTransducer.outLen]
    rw [List.length_replicate, Nat.pow_add]
    ring
  have hML : M_comb.maxQueryLen x = L_slot := rfl
  have hslots := comb_decSlots_eq len G p_qcont p_qbit cq kq cQ_slot kQ_slot hQ1 O x hQ_ge hL_ge
    (fun ans hlen => hbq L_slot x ans hlen) 0 [] (by omega)
  have hslots' : decSlotsFn G Q_slot x.length len 0 []
      (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (len * Q_slot)) =
      some (G.evalWord O (List.replicate x.length true)) := by
    simpa [ClockedOracleTransducer.evalWord, len] using hslots
  dsimp [ClockedOracleMachine.eval, bmOracleEval]
  rw [hMQ, hML]
  change BinaryMachine.evaluate p_dec
    (pairPacket x (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (len * Q_slot)))
    (bmClock cd_c kd_c
      (pairPacket x (bmOracleAnswers p_qcont p_qbit cq kq L_slot O x (len * Q_slot)))) =
    some (L x)
  rw [hpDec x _, decWordFn]
  dsimp only [Q_slot, len] at hslots'
  rw [hslots']
  simp only [hpD]
  rw [hspec x.length O hPV x rfl]
  cases L x <;> simp

/-- **Hirsch `TR26-352` Corollary 5.3:** Every language in `OUH_•` belongs to `OUM ∩ P^{ONP}`
(and hence also to `InBM_OM` via `inBM_OUM_subset_inBM_OM`). -/
theorem cor_5_3_ouh_bullet_subset_oum_and_p_onp {L : Word → Bool}
    (h : InBM_OUH_Bullet L) :
    InBM_OUM L ∧ (∃ A : Word → Bool, InBM_ONP A ∧ InBM_P_Lang A L) := by
  have hOGTD : InBM_OGTD_NP L := thm_5_1_prouh_subset_ogtd_np h
  have h32 := cor_3_2_ogtd_np_eq_p_optp L
  have hOUGTD : InBM_OUGTD_ONP_coONP L := h32.2.1.mp (h32.1.mp hOGTD)
  have hOGTD_ONP : InBM_OGTD_ONP L := h32.2.2.mp hOUGTD
  exact ⟨inBM_OUGTD_ONP_coONP_implies_inBM_OUM hOUGTD, inBM_OGTD_ONP_implies_inBM_P_ONP hOGTD_ONP⟩

end OGTDToPONP

/-! ## Section 4: Bundled `ECCC TR26-352` Main Theorems -/

section MainTheoremBundle

/-- Master theorem bundle synthesizing all main theorems of Edward A. Hirsch's
*A note on input-oblivious unambiguous hierarchies* (`ECCC TR26-352`, November 22, 2026)
on uniform clocked `BinaryMachine.Program`s and `ClockedOracleMachine`s:

1. Fundamental `OUP` containment lattice and closures (`oup_containment_lattice`).
2. `SOUP` self-lowness and oracle collapse `OUP^{SOUP} = OUP` and `SOUP^{SOUP} = SOUP`
   (`TR26-352` Proposition 6.6(2)).
3. Single-query promise-to-language equivalences `OUP^{prOUP[1]} = OUP^{OUP[1]}` and
   `UP^{prUP[1]} = UP^{UP[1]}` (`TR26-352` Theorem 6.5).
4. `OUH ⊆ P^{TALLY ∩ NP}` (`TR26-352` Theorem 4.1) and `OUH ⊆ P_∥^{ONP}`
   (`TR26-352` Corollary 4.2).
5. Canonical four-way equivalence `OGTD[NP] ↔ P/OptP ↔ OUGTD[FP^{ONP}, coONP, P] ↔ OGTD[ONP]`
   (`TR26-352` Lemma 3.1 & Corollary 3.2).
6. Full-oracle collapses `OUH_• ⊆ OGTD[NP]` (`TR26-352` Theorem 5.1),
   `OUH_• ⊆ OUM ∩ P^{ONP}` (`TR26-352` Corollary 5.3), and `OUM ⊆ OM` (`TR26-352` §2.2). -/
theorem hirsch_tr26_352_main_theorems (L : Word → Bool) :
    ((InBM_P_Clocked L → InBM_SOUP L) ∧
      (InBM_SOUP L ↔ InBM_OUP L ∧ InBM_OUP (fun x => !L x)) ∧
      (InBM_OUP L → InBM_UP L ∧ InBM_ONP L) ∧
      (InBM_OUP L → InBM_OM L ∧ InBM_OMIN L ∧ InBM_O2P_Uniform L ∧ InBM_OMA L ∧ InPPoly L)) ∧
    ((∃ A : Word → Bool, InBM_SOUP A ∧ InBM_OUP_Lang A L) ↔ InBM_OUP L) ∧
    ((∃ A : Word → Bool, InBM_SOUP A ∧ InBM_SOUP_Lang A L) ↔ InBM_SOUP L) ∧
    ((∃ O_yes O_no : Word → Bool, InBM_prOUP O_yes O_no ∧
        InBM_prOUP_OneQuery O_yes O_no L (fun x => !L x)) ↔
      (∃ A : Word → Bool, InBM_OUP A ∧ InBM_OUP_OneQuery A L)) ∧
    ((∃ O_yes O_no : Word → Bool, InBM_prUP O_yes O_no ∧
        InBM_prUP_OneQuery O_yes O_no L (fun x => !L x)) ↔
      (∃ A : Word → Bool, InBM_UP A ∧ InBM_UP_OneQuery A L)) ∧
    (InBM_OUH L → ∃ T : Word → Bool, InBM_Tally_NP T ∧ InBM_P_Lang T L) ∧
    (InBM_OUH L → ∃ T : Word → Bool, InBM_ONP T ∧ InBM_P_Parallel_Lang T L) ∧
    ((InBM_OGTD_NP L ↔ InBM_P_OptP L) ∧
      (InBM_P_OptP L ↔ InBM_OUGTD_ONP_coONP L) ∧
      (InBM_OUGTD_ONP_coONP L ↔ InBM_OGTD_ONP L)) ∧
    (InBM_OUH_Bullet L → InBM_OGTD_NP L) ∧
    (InBM_OUH_Bullet L → InBM_OUM L ∧ (∃ A : Word → Bool, InBM_ONP A ∧ InBM_P_Lang A L)) ∧
    (InBM_OUM L → InBM_OM L) :=
  ⟨oup_containment_lattice L,
   inBM_OUP_SOUP_eq_OUP L,
   inBM_SOUP_SOUP_eq_SOUP L,
   thm_6_5_oup_one_query L,
   thm_6_5_up_one_query L,
   thm_4_1_ouh_subset_p_tally_np,
   cor_4_2_ouh_subset_p_parallel_onp,
   cor_3_2_ogtd_np_eq_p_optp L,
   thm_5_1_prouh_subset_ogtd_np,
   cor_5_3_ouh_bullet_subset_oum_and_p_onp,
   inBM_OUM_subset_inBM_OM⟩

end MainTheoremBundle

end PNP.UniformOUHSynth
