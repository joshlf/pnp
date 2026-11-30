import PNP.UniformOUHLooseOptP

/-!
# Loose-Access `prOUH` Certified-Run `OptP` Soundness (`TR26-352` §5)

This module proves length/capacity invariants and lexicographic-maximum soundness for the pure
certified-run / resolution-tree `OptP` verifier `optVerifyTowerFn` defined in
`PNP.UniformOUHLooseOptP`:

1. **Per-Round Witness Growth & Bit-Length Bounds (`evalCertTree_added_bounds`,
   `evalCertTree_length_bounds`):** Every accepted `(cert, tree)` run fits strictly inside
   `towerCertTreeBounds` and grows each `S_j` by at most `towerRoundAddCaps[j]`.
2. **Splicing & Missing-Witness Progress (`verifyTowerRounds_splice`,
   `hirsch_wrong_answer_progress`):** Any `negQueries` failure yields a strictly
   `wordLexLt`-larger valid `OptP` advice string, and any resolved wrong-answer round strictly grows
   the set of true oblivious witnesses `wn_j(|q|)`.
3. **Lexicographic-Maximum Soundness (`optVerifyTower_lexMax_sound`):** Every lexicographically
   largest accepted `a*` decodes `L` on `{0,1}^n` via `optDecideTowerFn`.
-/

namespace PNP.UniformOUHLooseOptPSound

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

/-! ## Section 1: Witness Growth & Polynomial Size Bounds -/

section LooseOptPSoundness

private lemma evalNegList_added_bounds {cw kw : Nat} (q : Word)
    {subFn : List Word → Word → Bool → Word → Word → Option (List Word)}
    {stepCaps : List Nat}
    (hsub : ∀ (dS : List Word) (s : Word) (nc nt : Word) (dS' : List Word),
      dS.length = stepCaps.length →
      s.length ≤ cw * (q.length + 1) ^ kw →
      subFn dS (pairPacket q s) false nc nt = some dS' →
      dS'.length = dS.length ∧
      List.Forall₂ (fun p c => (decWordList p.2).length ≤ (decWordList p.1).length + c)
        (List.zip dS dS') stepCaps)
    (hmul : Nat → List Nat)
    (hmul_zero : hmul 0 = List.replicate stepCaps.length 0)
    (hmul_succ : ∀ k : Nat, hmul (k + 1) = List.zipWith (· + ·) stepCaps (hmul k))
    (hmul_mono : ∀ {a b : Nat}, a ≤ b → List.Forall₂ (· ≤ ·) (hmul a) (hmul b)) :
    ∀ (nLen : Nat) (S_cur payC negT : Word) (curΔS res : List Word),
      S_cur.length ≤ nLen → curΔS.length = stepCaps.length →
      evalNegList cw kw subFn q S_cur payC negT curΔS = some res →
      res.length = curΔS.length ∧
      List.Forall₂ (fun p c => (decWordList p.2).length ≤ (decWordList p.1).length + c)
        (List.zip curΔS res) (hmul (decWordList S_cur).length) := by
  intro nLen
  induction nLen with
  | zero =>
      intro S_cur payC negT curΔS res hlen hlenD hev
      have hnil : S_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [evalNegList_of_none (by simp [unpackPairProof, SATCertificate.parseUnary])] at hev
      split_ifs at hev
      rcases Option.some.inj hev with rfl
      rw [decWordList_nil, List.length_nil, hmul_zero, ← hlenD]
      exact ⟨rfl, forall₂_zip_refl curΔS (fun w => (decWordList w).length)⟩
  | succ nLen ih =>
      intro S_cur payC negT curΔS res hlen hlenD hev
      cases huS : unpackPairProof S_cur with
      | none =>
          rw [evalNegList_of_none (by simp [huS])] at hev
          split_ifs at hev
          rcases Option.some.inj hev with rfl
          have hdec : decWordList S_cur = [] := decWordList_of_none (by simp [huS])
          rw [hdec, List.length_nil, hmul_zero, ← hlenD]
          exact ⟨rfl, forall₂_zip_refl curΔS (fun w => (decWordList w).length)⟩
      | some pS =>
          rcases pS with ⟨s, S_tl⟩
          have htl_lt : S_tl.length < S_cur.length := by
            have heq := unpackPairProof_eq_pair' huS
            change S_cur = pairPacket s S_tl at heq
            rw [heq, pairPacket_length]; omega
          have hdec : decWordList S_cur = s :: decWordList S_tl := decWordList_of_some huS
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
                        obtain ⟨h1l, h1m⟩ := hsub curΔS s nc nt nextΔS hlenD hsl hs
                        obtain ⟨h2l, h2m⟩ := ih S_tl payC' negT' nextΔS res (by omega)
                          (by omega) hev
                        refine ⟨by omega, ?_⟩
                        rw [hdec, List.length_cons, hmul_succ]
                        exact forall₂_zip_trans_add (fun w => (decWordList w).length)
                          (by omega) (by omega) h1m h2m
          · obtain ⟨hl, hm⟩ := ih S_tl payC negT curΔS res (by omega) hlenD hev
            refine ⟨hl, ?_⟩
            rw [hdec, List.length_cons]
            exact forall₂_zip_mono (fun u => (decWordList u).length) hm
              (hmul_mono (Nat.le_succ _))

/-- Bounds total witness additions across all tower levels during `evalCertTree`. -/
theorem evalCertTree_added_bounds (p₀ : BinaryMachine.Program) (ct₀ kt₀ n : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine) (cB kB : Nat)
      (sCaps : List (Nat × Nat)) (Slist dSlist : List Word)
      (pkt : Word) (expected : Bool) (cert tree : Word) (res : List Word),
      SCapsBounded n sCaps Slist →
      dSlist.length = tower.length →
      M.maxQueryLen pkt ≤ cB * (n + 1) ^ kB →
      evalCertTree p₀ ct₀ kt₀ M tower Slist dSlist pkt expected cert tree = some res →
      res.length = dSlist.length ∧
      List.Forall₂ (fun p c => (decWordList p.2).length ≤ (decWordList p.1).length + c)
        (List.zip dSlist res) (evalDeltaCap n cB kB sCaps tower (M.queryCount pkt)) := by
  intro tower
  induction tower with
  | nil =>
      intro M cB kB sCaps Slist dSlist pkt expected cert tree res _ hd _ h
      have hdnil : dSlist = [] := List.eq_nil_of_length_eq_zero hd
      subst hdnil
      simp only [evalCertTree] at h
      split_ifs at h
      rcases Option.some.inj h with rfl
      exact ⟨rfl, List.Forall₂.nil⟩
  | cons lvl rest ih =>
      intro M cB kB sCaps Slist dSlist pkt expected cert tree res hSCap hDlen hMaxQ h
      cases Slist with
      | nil => simp [evalCertTree] at h
      | cons S_lvl S_rest =>
          cases dSlist with
          | nil => simp at hDlen
          | cons dLvl dRest =>
              cases sCaps with
              | nil => cases hSCap
              | cons capHead capTail =>
                  obtain ⟨hShead, hStail⟩ := List.forall₂_cons.mp hSCap
                  simp only [evalCertTree] at h
                  have hDrest : dRest.length = rest.length := by simpa using hDlen
                  let cS := capHead.1
                  let kS := capHead.2
                  have hS_bd : (decWordList S_lvl).length ≤ cS * (n + 1) ^ kS := hShead
                  have hSCap_tail : SCapsBounded n capTail S_rest := hStail
                  let cW := lvl.cw * (cB + 1) ^ lvl.kw + 1
                  let kW := kB * lvl.kw
                  let cSubIn := 2 * cB + cW + 2
                  let kSubIn := max kB kW
                  let cQV := lvl.V.cQ * (cSubIn + 1) ^ lvl.V.kQ + 1
                  let kQV := kSubIn * lvl.V.kQ
                  let cBsub := lvl.V.cL * (cSubIn + 1) ^ lvl.V.kL + 1
                  let kBsub := kSubIn * lvl.V.kL
                  let stepQ := cQV * (n + 1) ^ kQV
                  let stepCaps := evalDeltaCap n cBsub kBsub capTail rest stepQ
                  have hstepCaps_len : stepCaps.length = rest.length :=
                    evalDeltaCap_length n cBsub kBsub capTail rest stepQ
                  let subFn := fun curΔS pktV expV cV tV =>
                    evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV
                  have hsub_step : ∀ (dS : List Word) (q s : Word) (expV : Bool) (cV tV : Word)
                      (dS' : List Word),
                      q.length ≤ M.maxQueryLen pkt →
                      s.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw →
                      dS.length = rest.length →
                      subFn dS (pairPacket q s) expV cV tV = some dS' →
                      dS'.length = dS.length ∧
                      List.Forall₂
                        (fun p c => (decWordList p.2).length ≤ (decWordList p.1).length + c)
                        (List.zip dS dS') stepCaps := by
                    intro dS q s expV cV tV dS' hqlen hslen hdlen hsub
                    have hqB : q.length ≤ cB * (n + 1) ^ kB := le_trans hqlen hMaxQ
                    have hsW : s.length ≤ cW * (n + 1) ^ kW :=
                      le_trans hslen (poly_bound_comp hqB)
                    have hpktV : (pairPacket q s).length ≤ cSubIn * (n + 1) ^ kSubIn := by
                      rw [pairPacket_length]
                      have hqpow := poly_sum_le_pow (n := n) (c1 := 2 * cB) (k1 := kB)
                        (c2 := cW) (k2 := kW)
                      have h1 : 1 ≤ (n + 1) ^ kSubIn := Nat.one_le_pow _ _ (Nat.succ_pos n)
                      have h2q : 2 * q.length ≤ 2 * cB * (n + 1) ^ kB := by
                        calc 2 * q.length ≤ 2 * (cB * (n + 1) ^ kB) := Nat.mul_le_mul_left 2 hqB
                          _ = 2 * cB * (n + 1) ^ kB := by ring
                      have hsum : (2 * cB + cW) * (n + 1) ^ max kB kW + 2 * (n + 1) ^ kSubIn =
                          cSubIn * (n + 1) ^ kSubIn := by
                        dsimp [cSubIn, kSubIn]; ring
                      omega
                    have hqV : lvl.V.queryCount (pairPacket q s) ≤ stepQ :=
                      poly_bound_comp hpktV
                    have hBsub : lvl.V.maxQueryLen (pairPacket q s) ≤ cBsub * (n + 1) ^ kBsub :=
                      poly_bound_comp hpktV
                    obtain ⟨hl, hm⟩ := ih lvl.V cBsub kBsub capTail S_rest dS (pairPacket q s)
                      expV cV tV dS' hSCap_tail hdlen hBsub hsub
                    exact ⟨hl, forall₂_zip_mono (fun u => (decWordList u).length) hm
                      (evalDeltaCap_mono _ _ _ _ _ hqV)⟩
                  have hq : ∀ (rem : Nat) (ansFwd seenQB curCert curTree curΔS_lvl : Word)
                      (curΔS_rest : List Word),
                      curΔS_rest.length = rest.length →
                      evalCertTreeQueries M lvl subFn S_lvl pkt expected
                        rem ansFwd seenQB curCert curTree curΔS_lvl curΔS_rest = some res →
                      res.length = curΔS_rest.length + 1 ∧
                      (decWordList (res.getD 0 [])).length ≤
                        (decWordList curΔS_lvl).length + rem ∧
                      List.Forall₂
                        (fun p c => (decWordList p.2).length ≤ (decWordList p.1).length + c)
                        (List.zip curΔS_rest res.tail)
                        (evalDeltaCap n cBsub kBsub capTail rest
                          (rem * ((cS + 1) * (n + 1) ^ kS) * stepQ)) := by
                    intro rem
                    induction rem with
                    | zero =>
                        intro ansFwd _ curCert curTree curΔS_lvl curΔS_rest hlenR hev
                        dsimp only [evalCertTreeQueries] at hev
                        split_ifs at hev
                        rcases Option.some.inj hev with rfl
                        simp only [List.length_cons, List.tail_cons, Nat.zero_mul, evalDeltaCap_zero]
                        refine ⟨trivial, by simp, ?_⟩
                        rw [← hlenR]
                        exact forall₂_zip_refl curΔS_rest (fun w => (decWordList w).length)
                    | succ rem ihq =>
                        intro ansFwd seenQB curCert curTree curΔS_lvl curΔS_rest hlenR hev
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
                                              split_ifs at hev with hcond
                                              have hcond' : (padT = [] ∧
                                                  checkSeenQB (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                    (M.maxQueryLen pkt) pkt ansFwd) true seenQB = true) ∧
                                                  w.length ≤ lvl.cw *
                                                    ((bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                      (M.maxQueryLen pkt) pkt ansFwd).length + 1) ^
                                                      lvl.kw := by
                                                simpa [Bool.and_eq_true, beq_iff_eq,
                                                  decide_eq_true_eq] using hcond
                                              have hwlen := hcond'.2
                                              cases hs : subFn curΔS_rest (pairPacket _ w) true
                                                  subC subT with
                                              | none => rw [hs] at hev; cases hev
                                              | some nextΔS =>
                                                  rw [hs] at hev
                                                  have hqbd := UniformOUHCanonicalOptP.bmBuildQuery_length_le
                                                    M.p_qcont M.p_qbit M.cq M.kq
                                                    (M.maxQueryLen pkt) pkt ansFwd
                                                  obtain ⟨h1l, h1m⟩ := hsub_step curΔS_rest _ w true
                                                    subC subT nextΔS hqbd hwlen hlenR hs
                                                  obtain ⟨h2l, h2h, h2t⟩ := ihq _ _ tlCert tlTree
                                                    curΔS_lvl nextΔS (by omega) hev
                                                  refine ⟨by omega, by omega, ?_⟩
                                                  have h1m' := forall₂_zip_mono
                                                    (fun u => (decWordList u).length) h1m
                                                    (evalDeltaCap_mono n cBsub kBsub capTail rest
                                                      (Nat.le_mul_of_pos_left stepQ
                                                        (Nat.mul_pos (Nat.succ_pos cS)
                                                          (Nat.one_le_pow kS (n + 1)
                                                            (Nat.succ_pos n)))))
                                                  have hcomb := forall₂_zip_trans_add
                                                    (fun u => (decWordList u).length)
                                                    (by omega)
                                                    (by rw [List.length_tail, h2l, h1l]; omega)
                                                    h1m' h2t
                                                  rw [← evalDeltaCap_add] at hcomb
                                                  have hsucc : (rem + 1) * ((cS + 1) * (n + 1) ^ kS) *
                                                      stepQ =
                                                      ((cS + 1) * (n + 1) ^ kS) * stepQ +
                                                      rem * ((cS + 1) * (n + 1) ^ kS) * stepQ := by
                                                    ring
                                                  simpa [hsucc] using hcomb
                                    · cases huQT : unpackPairProof qTree with
                                      | none => rw [huQT] at hev; cases hev
                                      | some pQT =>
                                          rcases pQT with ⟨negT, posSlot⟩
                                          rw [huQT] at hev
                                          dsimp only at hev
                                          set q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                            (M.maxQueryLen pkt) pkt ansFwd
                                          have hqbd := UniformOUHCanonicalOptP.bmBuildQuery_length_le
                                            M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansFwd
                                          cases hn : evalNegList lvl.cw lvl.kw subFn q S_lvl payC
                                              negT curΔS_rest with
                                          | none => rw [hn] at hev; cases hev
                                          | some midΔS =>
                                              rw [hn] at hev
                                              dsimp only at hev
                                              have hneg_ab := evalNegList_added_bounds q
                                                (fun dS s' nc' nt' dS' hdlen' hsl' hs' =>
                                                  hsub_step dS q s' false nc' nt' dS' hqbd hsl'
                                                    (by omega) hs')
                                                (fun k => evalDeltaCap n cBsub kBsub capTail rest
                                                  (k * stepQ))
                                                (by simp [evalDeltaCap_zero, hstepCaps_len])
                                                (fun k => by
                                                  rw [Nat.succ_mul, Nat.add_comm, evalDeltaCap_add])
                                                (fun h => evalDeltaCap_mono _ _ _ _ _
                                                  (Nat.mul_le_mul_right _ h))
                                                S_lvl.length S_lvl payC negT curΔS_rest midΔS
                                                (le_refl _) (by omega) hn
                                              obtain ⟨h1l, h1m⟩ := hneg_ab
                                              split_ifs at hev with hpos
                                              · obtain ⟨h2l, h2h, h2t⟩ := ihq _ _ tlCert tlTree
                                                  curΔS_lvl midΔS (by omega) hev
                                                refine ⟨by omega, by omega, ?_⟩
                                                have hS1 : (decWordList S_lvl).length * stepQ ≤
                                                    ((cS + 1) * (n + 1) ^ kS) * stepQ := by
                                                  apply Nat.mul_le_mul_right
                                                  have h1 : 1 ≤ (n + 1) ^ kS :=
                                                    Nat.one_le_pow _ _ (Nat.succ_pos n)
                                                  rw [Nat.add_mul, Nat.one_mul]
                                                  omega
                                                have h1m' := forall₂_zip_mono
                                                  (fun u => (decWordList u).length) h1m
                                                  (evalDeltaCap_mono _ _ _ _ _ hS1)
                                                have hcomb := forall₂_zip_trans_add
                                                  (fun u => (decWordList u).length)
                                                  (by omega)
                                                  (by rw [List.length_tail, h2l, h1l]; omega)
                                                  h1m' h2t
                                                rw [← evalDeltaCap_add] at hcomb
                                                have hsucc : (rem + 1) * ((cS + 1) * (n + 1) ^ kS) *
                                                    stepQ =
                                                    1 * ((cS + 1) * (n + 1) ^ kS) * stepQ +
                                                    rem * ((cS + 1) * (n + 1) ^ kS) * stepQ := by
                                                  ring
                                                simpa [hsucc] using hcomb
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
                                                            split_ifs at hev with hwpos
                                                            cases hs2 : subFn midΔS (pairPacket _ posW)
                                                                true posC posT with
                                                            | none => rw [hs2] at hev; cases hev
                                                            | some finΔS =>
                                                                rw [hs2] at hev
                                                                obtain ⟨h2l, h2m⟩ := hsub_step midΔS _
                                                                  posW true posC posT finΔS hqbd hwpos
                                                                  (by omega) hs2
                                                                obtain ⟨h3l, h3h, h3t⟩ := ihq _ _
                                                                  tlCert tlTree
                                                                  (pairPacket posW curΔS_lvl)
                                                                  finΔS (by omega) hev
                                                                rw [decWordList_cons, List.length_cons]
                                                                  at h3h
                                                                refine ⟨by omega, by omega, ?_⟩
                                                                have h12 := forall₂_zip_trans_add
                                                                  (fun u => (decWordList u).length)
                                                                  (by omega) (by omega) h1m h2m
                                                                rw [← evalDeltaCap_add] at h12
                                                                have hS1 : (decWordList S_lvl).length *
                                                                    stepQ + stepQ ≤
                                                                    ((cS + 1) * (n + 1) ^ kS) *
                                                                    stepQ := by
                                                                  have hmul1 :
                                                                      (decWordList S_lvl).length *
                                                                        stepQ + stepQ =
                                                                      ((decWordList S_lvl).length + 1) *
                                                                        stepQ := by
                                                                    ring
                                                                  rw [hmul1]
                                                                  apply Nat.mul_le_mul_right
                                                                  have h1 : 1 ≤ (n + 1) ^ kS :=
                                                                    Nat.one_le_pow _ _ (Nat.succ_pos n)
                                                                  rw [Nat.add_mul, Nat.one_mul]
                                                                  omega
                                                                have h12' := forall₂_zip_mono
                                                                  (fun u => (decWordList u).length)
                                                                  h12
                                                                  (evalDeltaCap_mono _ _ _ _ _ hS1)
                                                                have hcomb := forall₂_zip_trans_add
                                                                  (fun u => (decWordList u).length)
                                                                  (by omega)
                                                                  (by rw [List.length_tail, h3l,
                                                                        h2l, h1l]; omega)
                                                                  h12' h3t
                                                                rw [← evalDeltaCap_add] at hcomb
                                                                have hsucc : (rem + 1) *
                                                                    ((cS + 1) * (n + 1) ^ kS) * stepQ =
                                                                    1 * ((cS + 1) * (n + 1) ^ kS) *
                                                                      stepQ +
                                                                    rem * ((cS + 1) * (n + 1) ^ kS) *
                                                                      stepQ := by
                                                                  ring
                                                                simpa [hsucc] using hcomb
                  obtain ⟨hl, hh, ht⟩ := hq (M.queryCount pkt) [] [] cert tree dLvl dRest hDrest h
                  refine ⟨by omega, ?_⟩
                  cases res with
                  | nil => simp at hl
                  | cons r0 rs =>
                      simp only [evalDeltaCap, List.zip_cons_cons]
                      refine List.Forall₂.cons (by simpa using hh) ?_
                      simpa using ht

private lemma evalNegList_length_bounds {cw kw Bc Bt : Nat} (q : Word)
    {subFn : List Word → Word → Bool → Word → Word → Option (List Word)}
    (hsub : ∀ (dS : List Word) (s nc nt : Word) (dS' : List Word),
      s.length ≤ cw * (q.length + 1) ^ kw →
      subFn dS (pairPacket q s) false nc nt = some dS' →
      nc.length ≤ Bc ∧ nt.length ≤ Bt) :
    ∀ (nLen : Nat) (S_cur payC negT : Word) (curΔS res : List Word),
      S_cur.length ≤ nLen →
      evalNegList cw kw subFn q S_cur payC negT curΔS = some res →
      payC.length ≤ (decWordList S_cur).length * (2 * Bc + 1) ∧
      negT.length ≤ (decWordList S_cur).length * (2 * Bt + 1) := by
  intro nLen
  induction nLen with
  | zero =>
      intro S_cur payC negT curΔS res hlen hev
      have hnil : S_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [evalNegList_of_none (by simp [unpackPairProof, SATCertificate.parseUnary])] at hev
      simp only [Bool.and_eq_true, beq_iff_eq] at hev
      split_ifs at hev with hcond
      simp [hcond.1.2, hcond.2]
  | succ nLen ih =>
      intro S_cur payC negT curΔS res hlen hev
      cases huS : unpackPairProof S_cur with
      | none =>
          rw [evalNegList_of_none (by simp [huS])] at hev
          simp only [Bool.and_eq_true, beq_iff_eq] at hev
          split_ifs at hev with hcond
          simp [hcond.1.2, hcond.2]
      | some pS =>
          rcases pS with ⟨s, S_tl⟩
          have htl_lt : S_tl.length < S_cur.length := by
            have heq := unpackPairProof_eq_pair' huS
            change S_cur = pairPacket s S_tl at heq
            rw [heq, pairPacket_length]; omega
          have hdec : decWordList S_cur = s :: decWordList S_tl := decWordList_of_some huS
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
                        obtain ⟨hBc, hBt⟩ := hsub curΔS s nc nt nextΔS hsl hs
                        obtain ⟨hP, hN⟩ := ih S_tl payC' negT' nextΔS res (by omega) hev
                        have hpLen : payC.length = 2 * nc.length + payC'.length + 1 := by
                          have heq := unpackPairProof_eq_pair' huP
                          change payC = pairPacket nc payC' at heq
                          rw [heq, pairPacket_length]
                        have hnLen : negT.length = 2 * nt.length + negT'.length + 1 := by
                          have heq := unpackPairProof_eq_pair' huN
                          change negT = pairPacket nt negT' at heq
                          rw [heq, pairPacket_length]
                        simp only [hdec, List.length_cons, Nat.add_mul, Nat.one_mul]
                        omega
          · obtain ⟨hP, hN⟩ := ih S_tl payC negT curΔS res (by omega) hev
            simp only [hdec, List.length_cons, Nat.add_mul, Nat.one_mul]
            exact ⟨by omega, by omega⟩

private lemma poly_scale_le {n c1 k1 c2 k2 : Nat} (hc : c1 ≤ c2) (hk : k1 ≤ k2) :
    c1 * (n + 1) ^ k1 ≤ c2 * (n + 1) ^ k2 :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos n) hk)

/-- Bounds total certificate and resolution-tree bit-lengths during `evalCertTree`. -/
theorem evalCertTree_length_bounds (p₀ : BinaryMachine.Program) (ct₀ kt₀ n : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine) (cB kB : Nat)
      (sCaps : List (Nat × Nat)) (Slist dSlist : List Word)
      (pkt : Word) (expected : Bool) (cert tree : Word) (res : List Word),
      SCapsBounded n sCaps Slist →
      pkt.length ≤ cB * (n + 1) ^ kB →
      evalCertTree p₀ ct₀ kt₀ M tower Slist dSlist pkt expected cert tree = some res →
      let (cCert, kCert, cTree, kTree) := towerCertTreeBounds M cB kB tower sCaps
      cert.length ≤ cCert * (n + 1) ^ kCert ∧ tree.length ≤ cTree * (n + 1) ^ kTree := by
  intro tower
  induction tower with
  | nil =>
      intro M cB kB sCaps Slist dSlist pkt expected cert tree res _ _ h
      simp only [evalCertTree, Bool.and_eq_true, beq_iff_eq] at h
      split_ifs at h with hct
      simp [towerCertTreeBounds, hct.1, hct.2]
  | cons lvl rest ih =>
      intro M cB kB sCaps Slist dSlist pkt expected cert tree res hSCap hpkt h
      cases Slist with
      | nil => simp [evalCertTree] at h
      | cons S_lvl S_rest =>
          cases dSlist with
          | nil => simp [evalCertTree] at h
          | cons dLvl dRest =>
              cases sCaps with
              | nil => cases hSCap
              | cons capHead capTail =>
                  obtain ⟨hShead, hStail⟩ := List.forall₂_cons.mp hSCap
                  simp only [evalCertTree] at h
                  simp only [towerCertTreeBounds, List.headD_cons, List.tail_cons]
                  let cS := capHead.1
                  let kS := capHead.2
                  let cQ := M.cQ * (cB + 1) ^ M.kQ + 1
                  let kQ := kB * M.kQ
                  let cBq := M.cL * (cB + 1) ^ M.kL + 1
                  let kBq := kB * M.kL
                  let cW := lvl.cw * (cBq + 1) ^ lvl.kw + 1
                  let kW := kBq * lvl.kw
                  let cSubIn := 2 * cBq + cW + 2
                  let kSubIn := max kBq kW
                  let subB := towerCertTreeBounds lvl.V cSubIn kSubIn rest capTail
                  let cCs := subB.1
                  let kCs := subB.2.1
                  let cTs := subB.2.2.1
                  let kTs := subB.2.2.2
                  let cQCert := 2 * cW + 2 * cCs + cS * (2 * cCs + 2) + 20
                  let kQCert := max kW (kS + kCs)
                  let cPos := 2 * cW + 2 * cCs + 2 * cTs + 30
                  let kPos := max kW (max kCs kTs)
                  let cQTree := 2 * cTs + 2 * cS * (2 * cTs + 2) + 2 * cPos + 20
                  let kQTree := max (kS + kTs) kPos
                  let subFn := fun curΔS pktV expV cV tV =>
                    evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV
                  have hsub_len : ∀ (dS : List Word) (q s : Word) (expV : Bool) (cV tV : Word)
                      (dS' : List Word),
                      q.length ≤ M.maxQueryLen pkt →
                      s.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw →
                      subFn dS (pairPacket q s) expV cV tV = some dS' →
                      cV.length ≤ cCs * (n + 1) ^ kCs ∧ tV.length ≤ cTs * (n + 1) ^ kTs := by
                    intro dS q s expV cV tV dS' hqlen hslen hsub
                    have hqB : q.length ≤ cBq * (n + 1) ^ kBq :=
                      le_trans hqlen (poly_bound_comp hpkt)
                    have hsW : s.length ≤ cW * (n + 1) ^ kW :=
                      le_trans hslen (poly_bound_comp hqB)
                    have hpktV : (pairPacket q s).length ≤ cSubIn * (n + 1) ^ kSubIn := by
                      rw [pairPacket_length]
                      have hqpow := poly_sum_le_pow (n := n) (c1 := 2 * cBq) (k1 := kBq)
                        (c2 := cW) (k2 := kW)
                      have h1 : 1 ≤ (n + 1) ^ kSubIn := Nat.one_le_pow _ _ (Nat.succ_pos n)
                      have h2q : 2 * q.length ≤ 2 * cBq * (n + 1) ^ kBq := by
                        calc 2 * q.length ≤ 2 * (cBq * (n + 1) ^ kBq) := Nat.mul_le_mul_left 2 hqB
                          _ = 2 * cBq * (n + 1) ^ kBq := by ring
                      have hsum : (2 * cBq + cW) * (n + 1) ^ max kBq kW +
                          2 * (n + 1) ^ kSubIn = cSubIn * (n + 1) ^ kSubIn := by
                        dsimp [cSubIn, kSubIn]; ring
                      omega
                    exact ih lvl.V cSubIn kSubIn capTail S_rest dS (pairPacket q s) expV cV tV dS'
                      hStail hpktV hsub
                  have hq : ∀ (rem : Nat) (ansFwd seenQB curCert curTree curΔS_lvl : Word)
                      (curΔS_rest : List Word),
                      evalCertTreeQueries M lvl subFn S_lvl pkt expected
                        rem ansFwd seenQB curCert curTree curΔS_lvl curΔS_rest = some res →
                      curCert.length ≤ rem * (2 * cQCert * (n + 1) ^ kQCert + 1) ∧
                      curTree.length ≤ rem * (2 * cQTree * (n + 1) ^ kQTree + 1) := by
                    intro rem
                    induction rem with
                    | zero =>
                        intro ansFwd _ curCert curTree curΔS_lvl curΔS_rest hev
                        dsimp only [evalCertTreeQueries] at hev
                        simp only [Bool.and_eq_true, beq_iff_eq] at hev
                        split_ifs at hev with hcond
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
                                have hcLen : curCert.length =
                                    2 * qCert.length + tlCert.length + 1 := by
                                  have heq := unpackPairProof_eq_pair' huC
                                  change curCert = pairPacket qCert tlCert at heq
                                  rw [heq, pairPacket_length]
                                have htLen : curTree.length =
                                    2 * qTree.length + tlTree.length + 1 := by
                                  have heq := unpackPairProof_eq_pair' huT
                                  change curTree = pairPacket qTree tlTree at heq
                                  rw [heq, pairPacket_length]
                                cases huQ : unpackPairProof qCert with
                                | none => rw [huQ] at hev; cases hev
                                | some pQ =>
                                    rcases pQ with ⟨bWord, payC⟩
                                    rw [huQ] at hev
                                    dsimp only at hev
                                    have hqCLen : qCert.length =
                                        2 * bWord.length + payC.length + 1 := by
                                      have heq := unpackPairProof_eq_pair' huQ
                                      change qCert = pairPacket bWord payC at heq
                                      rw [heq, pairPacket_length]
                                    split_ifs at hev with hb1 hb2 hseen
                                    · have hblen : bWord.length = 1 := by
                                        simp only [beq_iff_eq] at hb1; simp [hb1]
                                      cases huP : unpackPairProof payC with
                                      | none => rw [huP] at hev; cases hev
                                      | some pPay =>
                                          rcases pPay with ⟨w, subC⟩
                                          cases huQT : unpackPairProof qTree with
                                          | none => rw [huP, huQT] at hev; cases hev
                                          | some pQT =>
                                              rcases pQT with ⟨subT, padT⟩
                                              rw [huP, huQT] at hev
                                              dsimp only at hev
                                              split_ifs at hev with hcond
                                              have hcond' : (padT = [] ∧
                                                  checkSeenQB (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                    (M.maxQueryLen pkt) pkt ansFwd) true seenQB = true) ∧
                                                  w.length ≤ lvl.cw *
                                                    ((bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                      (M.maxQueryLen pkt) pkt ansFwd).length + 1) ^
                                                      lvl.kw := by
                                                simpa [Bool.and_eq_true, beq_iff_eq,
                                                  decide_eq_true_eq] using hcond
                                              have hpad := hcond'.1.1
                                              have hwlen := hcond'.2
                                              cases hs : subFn curΔS_rest (pairPacket _ w) true
                                                  subC subT with
                                              | none => rw [hs] at hev; cases hev
                                              | some nextΔS =>
                                                  rw [hs] at hev
                                                  have hqbd := UniformOUHCanonicalOptP.bmBuildQuery_length_le
                                                    M.p_qcont M.p_qbit M.cq M.kq
                                                    (M.maxQueryLen pkt) pkt ansFwd
                                                  obtain ⟨hcV, htV⟩ := hsub_len curΔS_rest _ w true
                                                    subC subT nextΔS hqbd hwlen hs
                                                  obtain ⟨htlC, htlT⟩ := ihq _ _ tlCert tlTree
                                                    curΔS_lvl nextΔS hev
                                                  have hqB : _ ≤ cBq * (n + 1) ^ kBq :=
                                                    le_trans hqbd (poly_bound_comp hpkt)
                                                  have hwB : w.length ≤ cW * (n + 1) ^ kW :=
                                                    le_trans hwlen (poly_bound_comp hqB)
                                                  have hpayLen : payC.length =
                                                      2 * w.length + subC.length + 1 := by
                                                    have heq := unpackPairProof_eq_pair' huP
                                                    change payC = pairPacket w subC at heq
                                                    rw [heq, pairPacket_length]
                                                  have hqtLen : qTree.length = 2 * subT.length + 1 := by
                                                    have heq := unpackPairProof_eq_pair' huQT
                                                    change qTree = pairPacket subT padT at heq
                                                    rw [heq, hpad, pairPacket_length]; simp
                                                  have h1W := poly_scale_le (n := n) (c1 := cW)
                                                    (k1 := kW) (c2 := cW) (k2 := kQCert) (le_refl _)
                                                    (le_max_left _ _)
                                                  have h1C := poly_scale_le (n := n) (c1 := cCs)
                                                    (k1 := kCs) (c2 := cCs) (k2 := kQCert)
                                                    (le_refl _) (le_trans (Nat.le_add_left _ _)
                                                      (le_max_right _ _))
                                                  have h1T := poly_scale_le (n := n) (c1 := cTs)
                                                    (k1 := kTs) (c2 := cTs) (k2 := kQTree)
                                                    (le_refl _) (le_trans (Nat.le_add_left _ _)
                                                      (le_max_left _ _))
                                                  have honeQC : 1 ≤ (n + 1) ^ kQCert :=
                                                    Nat.one_le_pow _ _ (Nat.succ_pos n)
                                                  have honeQT : 1 ≤ (n + 1) ^ kQTree :=
                                                    Nat.one_le_pow _ _ (Nat.succ_pos n)
                                                  have hqC_bd : qCert.length ≤
                                                      cQCert * (n + 1) ^ kQCert := by
                                                    have heq : 2 * (cW * (n + 1) ^ kQCert) +
                                                        cCs * (n + 1) ^ kQCert + 4 * (n + 1) ^ kQCert =
                                                        (2 * cW + cCs + 4) * (n + 1) ^ kQCert := by
                                                      ring
                                                    have hle : (2 * cW + cCs + 4) *
                                                        (n + 1) ^ kQCert ≤
                                                        cQCert * (n + 1) ^ kQCert :=
                                                      Nat.mul_le_mul_right _
                                                        (by dsimp [cQCert]; omega)
                                                    omega
                                                  have hqT_bd : qTree.length ≤
                                                      cQTree * (n + 1) ^ kQTree := by
                                                    have heq : 2 * (cTs * (n + 1) ^ kQTree) +
                                                        (n + 1) ^ kQTree =
                                                        (2 * cTs + 1) * (n + 1) ^ kQTree := by ring
                                                    have hsum : (2 * cTs + 1) * (n + 1) ^ kQTree ≤
                                                        cQTree * (n + 1) ^ kQTree :=
                                                      Nat.mul_le_mul_right _ (by dsimp [cQTree]; omega)
                                                    omega
                                                  have hC_step : (rem + 1) * (2 * cQCert * (n + 1) ^ kQCert + 1) =
                                                      rem * (2 * cQCert * (n + 1) ^ kQCert + 1) +
                                                      2 * (cQCert * (n + 1) ^ kQCert) + 1 := by ring
                                                  have hT_step : (rem + 1) * (2 * cQTree * (n + 1) ^ kQTree + 1) =
                                                      rem * (2 * cQTree * (n + 1) ^ kQTree + 1) +
                                                      2 * (cQTree * (n + 1) ^ kQTree) + 1 := by ring
                                                  exact ⟨by omega, by omega⟩
                                    · have hblen : bWord.length = 1 := by
                                        simp only [beq_iff_eq] at hb2; simp [hb2]
                                      cases huQT : unpackPairProof qTree with
                                      | none => rw [huQT] at hev; cases hev
                                      | some pQT =>
                                          rcases pQT with ⟨negT, posSlot⟩
                                          rw [huQT] at hev
                                          dsimp only at hev
                                          set q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                            (M.maxQueryLen pkt) pkt ansFwd
                                          have hqbd := UniformOUHCanonicalOptP.bmBuildQuery_length_le
                                            M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansFwd
                                          have hqtLen : qTree.length =
                                              2 * negT.length + posSlot.length + 1 := by
                                            have heq := unpackPairProof_eq_pair' huQT
                                            change qTree = pairPacket negT posSlot at heq
                                            rw [heq, pairPacket_length]
                                          cases hn : evalNegList lvl.cw lvl.kw subFn q S_lvl payC
                                              negT curΔS_rest with
                                          | none => rw [hn] at hev; cases hev
                                          | some midΔS =>
                                              rw [hn] at hev
                                              dsimp only at hev
                                              have hneg_lb := evalNegList_length_bounds
                                                (Bc := cCs * (n + 1) ^ kCs)
                                                (Bt := cTs * (n + 1) ^ kTs)
                                                q
                                                (fun dS s' nc' nt' dS' hsl' hs' =>
                                                  hsub_len dS q s' false nc' nt' dS' hqbd hsl' hs')
                                                S_lvl.length S_lvl payC negT curΔS_rest midΔS
                                                (le_refl _) hn
                                              obtain ⟨hpayLen, hnegTLen⟩ := hneg_lb
                                              have honeQC : 1 ≤ (n + 1) ^ kQCert :=
                                                Nat.one_le_pow _ _ (Nat.succ_pos n)
                                              have honeQT : 1 ≤ (n + 1) ^ kQTree :=
                                                Nat.one_le_pow _ _ (Nat.succ_pos n)
                                              have honeCs : 1 ≤ (n + 1) ^ kCs :=
                                                Nat.one_le_pow _ _ (Nat.succ_pos n)
                                              have honeTs : 1 ≤ (n + 1) ^ kTs :=
                                                Nat.one_le_pow _ _ (Nat.succ_pos n)
                                              have hpay_bd : payC.length ≤
                                                  cS * (2 * cCs + 2) * (n + 1) ^ kQCert := by
                                                have hp1 : 2 * (cCs * (n + 1) ^ kCs) + 1 ≤
                                                    (2 * cCs + 2) * (n + 1) ^ kCs := by
                                                  have heq : (2 * cCs + 2) * (n + 1) ^ kCs =
                                                      2 * (cCs * (n + 1) ^ kCs) + 2 * (n + 1) ^ kCs := by
                                                    ring
                                                  omega
                                                have hp2 : (decWordList S_lvl).length *
                                                    (2 * (cCs * (n + 1) ^ kCs) + 1) ≤
                                                    cS * (n + 1) ^ kS *
                                                      ((2 * cCs + 2) * (n + 1) ^ kCs) :=
                                                  Nat.mul_le_mul hShead hp1
                                                have hmul : cS * (n + 1) ^ kS *
                                                    ((2 * cCs + 2) * (n + 1) ^ kCs) =
                                                    cS * (2 * cCs + 2) * (n + 1) ^ (kS + kCs) := by
                                                  rw [Nat.pow_add]; ring
                                                rw [hmul] at hp2
                                                exact le_trans hpayLen (le_trans hp2
                                                  (poly_scale_le (le_refl _) (le_max_right _ _)))
                                              have hnegT_bd : negT.length ≤
                                                  cS * (2 * cTs + 2) * (n + 1) ^ kQTree := by
                                                have hn1 : 2 * (cTs * (n + 1) ^ kTs) + 1 ≤
                                                    (2 * cTs + 2) * (n + 1) ^ kTs := by
                                                  have heq : (2 * cTs + 2) * (n + 1) ^ kTs =
                                                      2 * (cTs * (n + 1) ^ kTs) + 2 * (n + 1) ^ kTs := by
                                                    ring
                                                  omega
                                                have hn2 : (decWordList S_lvl).length *
                                                    (2 * (cTs * (n + 1) ^ kTs) + 1) ≤
                                                    cS * (n + 1) ^ kS *
                                                      ((2 * cTs + 2) * (n + 1) ^ kTs) :=
                                                  Nat.mul_le_mul hShead hn1
                                                have hmul : cS * (n + 1) ^ kS *
                                                    ((2 * cTs + 2) * (n + 1) ^ kTs) =
                                                    cS * (2 * cTs + 2) * (n + 1) ^ (kS + kTs) := by
                                                  rw [Nat.pow_add]; ring
                                                rw [hmul] at hn2
                                                exact le_trans hnegTLen (le_trans hn2
                                                  (poly_scale_le (le_refl _) (le_max_left _ _)))
                                              have hqC_bd : qCert.length ≤
                                                  cQCert * (n + 1) ^ kQCert := by
                                                have hadd : (cS * (2 * cCs + 2) + 4) *
                                                    (n + 1) ^ kQCert =
                                                    cS * (2 * cCs + 2) * (n + 1) ^ kQCert +
                                                      4 * (n + 1) ^ kQCert := by ring
                                                have hle : (cS * (2 * cCs + 2) + 4) *
                                                    (n + 1) ^ kQCert ≤
                                                    cQCert * (n + 1) ^ kQCert :=
                                                  Nat.mul_le_mul_right _ (by dsimp [cQCert]; omega)
                                                omega
                                              split_ifs at hev with hpos
                                              · have hposLen : posSlot.length = 1 := by
                                                  simp only [beq_iff_eq] at hpos; simp [hpos]
                                                obtain ⟨htlC, htlT⟩ := ihq _ _ tlCert tlTree
                                                  curΔS_lvl midΔS hev
                                                have hqT_bd : qTree.length ≤
                                                    cQTree * (n + 1) ^ kQTree := by
                                                  have hmul : (2 * cS * (2 * cTs + 2) + 4) *
                                                      (n + 1) ^ kQTree =
                                                      2 * (cS * (2 * cTs + 2) * (n + 1) ^ kQTree) +
                                                        4 * (n + 1) ^ kQTree := by ring
                                                  have hle : (2 * cS * (2 * cTs + 2) + 4) *
                                                      (n + 1) ^ kQTree ≤
                                                      cQTree * (n + 1) ^ kQTree :=
                                                    Nat.mul_le_mul_right _ (by dsimp [cQTree]; omega)
                                                  omega
                                                have hC_step : (rem + 1) * (2 * cQCert * (n + 1) ^ kQCert + 1) =
                                                    rem * (2 * cQCert * (n + 1) ^ kQCert + 1) +
                                                    2 * (cQCert * (n + 1) ^ kQCert) + 1 := by ring
                                                have hT_step : (rem + 1) * (2 * cQTree * (n + 1) ^ kQTree + 1) =
                                                    rem * (2 * cQTree * (n + 1) ^ kQTree + 1) +
                                                    2 * (cQTree * (n + 1) ^ kQTree) + 1 := by ring
                                                exact ⟨by omega, by omega⟩
                                              · cases huPos : unpackPairProof posSlot with
                                                | none => rw [huPos] at hev; cases hev
                                                | some pPos =>
                                                    rcases pPos with ⟨tag, posPay⟩
                                                    rw [huPos] at hev
                                                    dsimp only at hev
                                                    split_ifs at hev with htag
                                                    have htagLen : tag.length = 1 := by
                                                      simp only [beq_iff_eq] at htag; simp [htag]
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
                                                            split_ifs at hev with hwpos
                                                            cases hs2 : subFn midΔS (pairPacket _ posW)
                                                                true posC posT with
                                                            | none => rw [hs2] at hev; cases hev
                                                            | some finΔS =>
                                                                rw [hs2] at hev
                                                                obtain ⟨hposC, hposT⟩ := hsub_len midΔS
                                                                  _ posW true posC posT finΔS hqbd
                                                                  hwpos hs2
                                                                obtain ⟨htlC, htlT⟩ := ihq _ _ tlCert
                                                                  tlTree (pairPacket posW curΔS_lvl)
                                                                  finΔS hev
                                                                have hqB : _ ≤ cBq * (n + 1) ^ kBq :=
                                                                  le_trans hqbd (poly_bound_comp hpkt)
                                                                have hwB : posW.length ≤
                                                                    cW * (n + 1) ^ kW :=
                                                                  le_trans hwpos (poly_bound_comp hqB)
                                                                have hposSlotLen : posSlot.length =
                                                                    2 * posW.length + 2 * posC.length +
                                                                      posT.length + 5 := by
                                                                  have e1 := unpackPairProof_eq_pair' huPos
                                                                  have e2 := unpackPairProof_eq_pair' huPP
                                                                  have e3 := unpackPairProof_eq_pair' huCT
                                                                  change posSlot = pairPacket tag posPay at e1
                                                                  change posPay = pairPacket posW posCT at e2
                                                                  change posCT = pairPacket posC posT at e3
                                                                  rw [e1, e2, e3, pairPacket_length,
                                                                    pairPacket_length, pairPacket_length]
                                                                  omega
                                                                have h1W := poly_scale_le (n := n)
                                                                  (c1 := cW) (k1 := kW) (c2 := cW)
                                                                  (k2 := kPos) (le_refl _)
                                                                  (le_max_left _ _)
                                                                have h1C := poly_scale_le (n := n)
                                                                  (c1 := cCs) (k1 := kCs) (c2 := cCs)
                                                                  (k2 := kPos) (le_refl _)
                                                                  (le_trans (le_max_left _ _)
                                                                    (le_max_right _ _))
                                                                have h1T := poly_scale_le (n := n)
                                                                  (c1 := cTs) (k1 := kTs) (c2 := cTs)
                                                                  (k2 := kPos) (le_refl _)
                                                                  (le_trans (le_max_right _ _)
                                                                    (le_max_right _ _))
                                                                have honePos : 1 ≤ (n + 1) ^ kPos :=
                                                                  Nat.one_le_pow _ _ (Nat.succ_pos n)
                                                                have hpos_bd : posSlot.length ≤
                                                                    cPos * (n + 1) ^ kPos := by
                                                                  have hmul : (2 * cW + 2 * cCs + cTs + 5) *
                                                                      (n + 1) ^ kPos =
                                                                      2 * (cW * (n + 1) ^ kPos) +
                                                                        2 * (cCs * (n + 1) ^ kPos) +
                                                                        cTs * (n + 1) ^ kPos +
                                                                        5 * (n + 1) ^ kPos := by ring
                                                                  have hle : (2 * cW + 2 * cCs + cTs + 5) *
                                                                      (n + 1) ^ kPos ≤
                                                                      cPos * (n + 1) ^ kPos :=
                                                                    Nat.mul_le_mul_right _
                                                                      (by dsimp [cPos]; omega)
                                                                  omega
                                                                have hpos_bd' : posSlot.length ≤
                                                                    cPos * (n + 1) ^ kQTree :=
                                                                  le_trans hpos_bd (poly_scale_le (le_refl cPos)
                                                                    (le_max_right (kS + kTs) kPos))
                                                                have hqT_bd : qTree.length ≤
                                                                    cQTree * (n + 1) ^ kQTree := by
                                                                  have hmul : (2 * cS * (2 * cTs + 2) +
                                                                      cPos + 1) * (n + 1) ^ kQTree =
                                                                      2 * (cS * (2 * cTs + 2) *
                                                                        (n + 1) ^ kQTree) +
                                                                        cPos * (n + 1) ^ kQTree +
                                                                        (n + 1) ^ kQTree := by ring
                                                                  have hle : (2 * cS * (2 * cTs + 2) +
                                                                      cPos + 1) * (n + 1) ^ kQTree ≤
                                                                      cQTree * (n + 1) ^ kQTree :=
                                                                    Nat.mul_le_mul_right _
                                                                      (by dsimp [cQTree]; omega)
                                                                  omega
                                                                have hC_step : (rem + 1) *
                                                                    (2 * cQCert * (n + 1) ^ kQCert + 1) =
                                                                    rem * (2 * cQCert * (n + 1) ^ kQCert + 1) +
                                                                    2 * (cQCert * (n + 1) ^ kQCert) + 1 := by
                                                                  ring
                                                                have hT_step : (rem + 1) *
                                                                    (2 * cQTree * (n + 1) ^ kQTree + 1) =
                                                                    rem * (2 * cQTree * (n + 1) ^ kQTree + 1) +
                                                                    2 * (cQTree * (n + 1) ^ kQTree) + 1 := by
                                                                  ring
                                                                exact ⟨by omega, by omega⟩
                  obtain ⟨hc_raw, ht_raw⟩ := hq (M.queryCount pkt) [] [] cert tree dLvl dRest h
                  have hQbd : M.queryCount pkt ≤ cQ * (n + 1) ^ kQ := poly_bound_comp hpkt
                  have honeQC : 1 ≤ (n + 1) ^ kQCert := Nat.one_le_pow _ _ (Nat.succ_pos n)
                  have honeQT : 1 ≤ (n + 1) ^ kQTree := Nat.one_le_pow _ _ (Nat.succ_pos n)
                  have hc_inner : 2 * cQCert * (n + 1) ^ kQCert + 1 ≤
                      (2 * cQCert + 2) * (n + 1) ^ kQCert := by
                    rw [Nat.add_mul]; omega
                  have ht_inner : 2 * cQTree * (n + 1) ^ kQTree + 1 ≤
                      (2 * cQTree + 2) * (n + 1) ^ kQTree := by
                    rw [Nat.add_mul]; omega
                  have hc_fin : M.queryCount pkt * (2 * cQCert * (n + 1) ^ kQCert + 1) ≤
                      (cQ * (2 * cQCert + 2) + 4) * (n + 1) ^ (kQ + kQCert) := by
                    have h1 := Nat.mul_le_mul hQbd hc_inner
                    have hmul : cQ * (n + 1) ^ kQ * ((2 * cQCert + 2) * (n + 1) ^ kQCert) =
                        cQ * (2 * cQCert + 2) * (n + 1) ^ (kQ + kQCert) := by
                      rw [Nat.pow_add]; ring
                    rw [hmul] at h1
                    have hone : 1 ≤ (n + 1) ^ (kQ + kQCert) := Nat.one_le_pow _ _ (Nat.succ_pos n)
                    rw [Nat.add_mul]; omega
                  have ht_fin : M.queryCount pkt * (2 * cQTree * (n + 1) ^ kQTree + 1) ≤
                      (cQ * (2 * cQTree + 2) + 4) * (n + 1) ^ (kQ + kQTree) := by
                    have h1 := Nat.mul_le_mul hQbd ht_inner
                    have hmul : cQ * (n + 1) ^ kQ * ((2 * cQTree + 2) * (n + 1) ^ kQTree) =
                        cQ * (2 * cQTree + 2) * (n + 1) ^ (kQ + kQTree) := by
                      rw [Nat.pow_add]; ring
                    rw [hmul] at h1
                    have hone : 1 ≤ (n + 1) ^ (kQ + kQTree) := Nat.one_le_pow _ _ (Nat.succ_pos n)
                    rw [Nat.add_mul]; omega
                  exact ⟨le_trans hc_raw hc_fin, le_trans ht_raw ht_fin⟩

end LooseOptPSoundness

/-! ## Section 2: `NegQueriesResolved` Splicing & Round Invariant -/

section LooseOptPSplice

private lemma evalNegList_dS_replace {cw kw : Nat} (q : Word)
    {subFn : List Word → Word → Bool → Word → Word → Option (List Word)}
    (hsub : ∀ dA dB s nc nt resA,
      dB.length = dA.length →
      subFn dA (pairPacket q s) false nc nt = some resA →
      resA.length = dA.length ∧
      ∃ resB, subFn dB (pairPacket q s) false nc nt = some resB ∧ resB.length = dB.length) :
    ∀ (nLen : Nat) (S_cur payC negT : Word) (dA dB resA : List Word),
      S_cur.length ≤ nLen → dB.length = dA.length →
      evalNegList cw kw subFn q S_cur payC negT dA = some resA →
      resA.length = dA.length ∧
      ∃ resB, evalNegList cw kw subFn q S_cur payC negT dB = some resB ∧ resB.length = dB.length := by
  intro nLen
  induction nLen with
  | zero =>
      intro S_cur payC negT dA dB resA hlen hd hev
      have hnil : S_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [evalNegList_of_none (by simp [unpackPairProof, SATCertificate.parseUnary])] at hev ⊢
      split_ifs at hev with hcond
      rcases Option.some.inj hev with rfl
      simp only [hcond, ↓reduceIte]
      exact ⟨trivial, dB, rfl, rfl⟩
  | succ nLen ih =>
      intro S_cur payC negT dA dB resA hlen hd hev
      cases huS : unpackPairProof S_cur with
      | none =>
          rw [evalNegList_of_none (by simp [huS])] at hev ⊢
          split_ifs at hev with hcond
          rcases Option.some.inj hev with rfl
          simp only [hcond, ↓reduceIte]
          exact ⟨trivial, dB, rfl, rfl⟩
      | some pS =>
          rcases pS with ⟨s, S_tl⟩
          have htl_lt : S_tl.length < S_cur.length := by
            have heq := unpackPairProof_eq_pair' huS
            change S_cur = pairPacket s S_tl at heq
            rw [heq, pairPacket_length]; omega
          rw [evalNegList_of_some huS] at hev ⊢
          split_ifs at hev with hsl
          · simp only [hsl, ↓reduceIte]
            cases huP : unpackPairProof payC with
            | none => rw [huP] at hev; cases hev
            | some pP =>
                rcases pP with ⟨nc, payC'⟩
                cases huN : unpackPairProof negT with
                | none => rw [huP, huN] at hev; cases hev
                | some pN =>
                    rcases pN with ⟨nt, negT'⟩
                    rw [huP, huN] at hev
                    dsimp only at hev ⊢
                    cases hs : subFn dA (pairPacket q s) false nc nt with
                    | none => rw [hs] at hev; cases hev
                    | some nextΔS =>
                        rw [hs] at hev
                        obtain ⟨h1l, nextB, hnextB, hnextB_len⟩ := hsub dA dB s nc nt nextΔS hd hs
                        rw [hnextB]
                        obtain ⟨h2l, resB, hresB, hresB_len⟩ :=
                          ih S_tl payC' negT' nextΔS nextB resA (by omega) (by omega) hev
                        exact ⟨by omega, resB, hresB, by omega⟩
          · simp only [hsl, ↓reduceIte]
            exact ih S_tl payC negT dA dB resA (by omega) hd hev

private lemma evalCertTreeQueries_dS_replace (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (lvl : OUPTowerLevel) (rest : List OUPTowerLevel) (M : ClockedOracleMachine)
    (S_lvl : Word) (S_rest : List Word) (pkt : Word) (expected : Bool)
    (ih : ∀ (M' : ClockedOracleMachine) (Slist dA dB : List Word) (pkt' : Word)
      (exp' : Bool) (cert' tree' : Word) (resA : List Word),
      dB.length = dA.length →
      evalCertTree p₀ ct₀ kt₀ M' rest Slist dA pkt' exp' cert' tree' = some resA →
      resA.length = dA.length ∧
      ∃ resB, evalCertTree p₀ ct₀ kt₀ M' rest Slist dB pkt' exp' cert' tree' = some resB ∧
        resB.length = dB.length) :
    ∀ (rem : Nat) (ansFwd seenQB curCert curTree dLvlA dLvlB : Word)
      (dRestA dRestB resA : List Word),
      dRestB.length = dRestA.length →
      evalCertTreeQueries M lvl
        (fun curΔS pktV expV cV tV =>
          evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV)
        S_lvl pkt expected rem ansFwd seenQB curCert curTree dLvlA dRestA = some resA →
      resA.length = dRestA.length + 1 ∧
      ∃ resB, evalCertTreeQueries M lvl
        (fun curΔS pktV expV cV tV =>
          evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV)
        S_lvl pkt expected rem ansFwd seenQB curCert curTree dLvlB dRestB = some resB ∧
        resB.length = dRestB.length + 1 := by
  intro rem
  induction rem with
  | zero =>
      intro ansFwd _ curCert curTree dLvlA dLvlB dRestA dRestB resA hd hev
      dsimp only [evalCertTreeQueries] at hev ⊢
      split_ifs at hev with hcond
      rcases Option.some.inj hev with rfl
      simp only [hcond, ↓reduceIte]
      exact ⟨rfl, dLvlB :: dRestB, rfl, rfl⟩
  | succ rem ihq =>
      intro ansFwd seenQB curCert curTree dLvlA dLvlB dRestA dRestB resA hd hev
      dsimp only [evalCertTreeQueries] at hev ⊢
      cases huC : unpackPairProof curCert with
      | none => rw [huC] at hev; cases hev
      | some pC =>
          rcases pC with ⟨qCert, tlCert⟩
          cases huT : unpackPairProof curTree with
          | none => rw [huC, huT] at hev; cases hev
          | some pT =>
              rcases pT with ⟨qTree, tlTree⟩
              rw [huC, huT] at hev
              dsimp only at hev ⊢
              cases huQ : unpackPairProof qCert with
              | none => rw [huQ] at hev; cases hev
              | some pQ =>
                  rcases pQ with ⟨bWord, payC⟩
                  rw [huQ] at hev
                  dsimp only at hev ⊢
                  split_ifs at hev with hb1 hb2 hseen
                  · simp only [hb1, ↓reduceIte]
                    cases huP : unpackPairProof payC with
                    | none => rw [huP] at hev; cases hev
                    | some pPay =>
                        rcases pPay with ⟨w, subC⟩
                        cases huQT : unpackPairProof qTree with
                        | none => rw [huP, huQT] at hev; cases hev
                        | some pQT =>
                            rcases pQT with ⟨subT, padT⟩
                            rw [huP, huQT] at hev
                            dsimp only at hev ⊢
                            split_ifs at hev with hcond
                            simp only [hcond, ↓reduceIte]
                            cases hs : evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest dRestA
                                (pairPacket _ w) true subC subT with
                            | none => rw [hs] at hev; cases hev
                            | some nextA =>
                                rw [hs] at hev
                                obtain ⟨h1l, nextB, hnextB, hnextB_len⟩ :=
                                  ih lvl.V S_rest dRestA dRestB _ true subC subT nextA hd hs
                                rw [hnextB]
                                obtain ⟨h2l, resB, hresB, hresB_len⟩ :=
                                  ihq _ _ tlCert tlTree dLvlA dLvlB nextA nextB resA
                                    (by omega) hev
                                exact ⟨by omega, resB, hresB, by omega⟩
                  · simp only [hb1, ↓reduceIte, hb2, hseen, Bool.false_eq_true]
                    cases huQT : unpackPairProof qTree with
                    | none => rw [huQT] at hev; cases hev
                    | some pQT =>
                        rcases pQT with ⟨negT, posSlot⟩
                        rw [huQT] at hev
                        dsimp only at hev ⊢
                        cases hn : evalNegList lvl.cw lvl.kw
                            (fun curΔS pktV expV cV tV =>
                              evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV)
                            _ S_lvl payC negT dRestA with
                        | none => rw [hn] at hev; cases hev
                        | some midA =>
                            rw [hn] at hev
                            dsimp only at hev
                            obtain ⟨h1l, midB, hmidB, hmidB_len⟩ := evalNegList_dS_replace _
                              (fun dA dB s' nc' nt' rA hd' hs' =>
                                ih lvl.V S_rest dA dB _ false nc' nt' rA hd' hs')
                              S_lvl.length S_lvl payC negT dRestA dRestB midA (le_refl _) hd hn
                            rw [hmidB]
                            dsimp only
                            split_ifs at hev with hpos
                            · simp only [hpos, ↓reduceIte]
                              obtain ⟨h2l, resB, hresB, hresB_len⟩ :=
                                ihq _ _ tlCert tlTree dLvlA dLvlB midA midB resA (by omega) hev
                              exact ⟨by omega, resB, hresB, by omega⟩
                            · simp only [hpos, ↓reduceIte, Bool.false_eq_true]
                              cases huPos : unpackPairProof posSlot with
                              | none => rw [huPos] at hev; cases hev
                              | some pPos =>
                                  rcases pPos with ⟨tag, posPay⟩
                                  rw [huPos] at hev
                                  dsimp only at hev ⊢
                                  split_ifs at hev with htag
                                  simp only [htag, ↓reduceIte]
                                  cases huPP : unpackPairProof posPay with
                                  | none => rw [huPP] at hev; cases hev
                                  | some pPP =>
                                      rcases pPP with ⟨posW, posCT⟩
                                      rw [huPP] at hev
                                      dsimp only at hev ⊢
                                      cases huCT : unpackPairProof posCT with
                                      | none => rw [huCT] at hev; cases hev
                                      | some pCT =>
                                          rcases pCT with ⟨posC, posT⟩
                                          rw [huCT] at hev
                                          dsimp only at hev ⊢
                                          split_ifs at hev with hwpos
                                          simp only [hwpos, ↓reduceIte]
                                          cases hs2 : evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest
                                              midA (pairPacket _ posW) true posC posT with
                                          | none => rw [hs2] at hev; cases hev
                                          | some finA =>
                                              rw [hs2] at hev
                                              obtain ⟨h2l, finB, hfinB, hfinB_len⟩ :=
                                                ih lvl.V S_rest midA midB _ true posC posT finA
                                                  (by omega) hs2
                                              rw [hfinB]
                                              obtain ⟨h3l, resB, hresB, hresB_len⟩ :=
                                                ihq _ _ tlCert tlTree (pairPacket posW dLvlA)
                                                  (pairPacket posW dLvlB) finA finB resA
                                                  (by omega) hev
                                              exact ⟨by omega, resB, hresB, by omega⟩

/-- Replacing `dSlist` by any equal-length `dSlist'` preserves existence of an accepting
`evalCertTree` output list of the same length. -/
theorem evalCertTree_dS_replace (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine)
      (Slist dA dB : List Word) (pkt : Word) (expected : Bool) (cert tree : Word)
      (resA : List Word),
      dB.length = dA.length →
      evalCertTree p₀ ct₀ kt₀ M tower Slist dA pkt expected cert tree = some resA →
      resA.length = dA.length ∧
      ∃ resB, evalCertTree p₀ ct₀ kt₀ M tower Slist dB pkt expected cert tree = some resB ∧
        resB.length = dB.length := by
  intro tower
  induction tower with
  | nil =>
      intro M Slist dA dB pkt expected cert tree resA hd h
      simp only [evalCertTree] at h ⊢
      split_ifs at h with hct hev
      rcases Option.some.inj h with rfl
      exact ⟨rfl, dB, by simp only [hct, hev, ↓reduceIte], rfl⟩
  | cons lvl rest ih =>
      intro M Slist dA dB pkt expected cert tree resA hd h
      cases Slist with
      | nil => simp [evalCertTree] at h
      | cons S_lvl S_rest =>
          cases dA with
          | nil => simp [evalCertTree] at h
          | cons dLvlA dRestA =>
              cases dB with
              | nil => simp at hd
              | cons dLvlB dRestB =>
                  simp only [evalCertTree] at h ⊢
                  obtain ⟨hl, resB, hresB, hresBl⟩ := evalCertTreeQueries_dS_replace p₀ ct₀ kt₀
                    lvl rest M S_lvl S_rest pkt expected ih (M.queryCount pkt) [] [] cert tree
                    dLvlA dLvlB dRestA dRestB resA (by simpa using hd) h
                  exact ⟨by simpa using hl, resB, hresB, by simpa using hresBl⟩

private lemma evalNegList_splice_neg_hole {cw kw dLen : Nat} (q : Word)
    {subFn : List Word → Word → Bool → Word → Word → Option (List Word)}
    {subRes : Word → Word → Word → Prop}
    (hsplice : ∀ dS s nc nt res,
      dS.length = dLen →
      subFn dS (pairPacket q s) false nc nt = some res →
      ¬ subRes (pairPacket q s) nc nt →
      ∃ nt' res', subFn dS (pairPacket q s) false nc nt' = some res' ∧
        res'.length = dS.length ∧ nt.length < nt'.length ∧ wordLexLt nt nt' = true)
    (hdrep : ∀ dA dB s nc nt resA,
      dB.length = dA.length →
      subFn dA (pairPacket q s) false nc nt = some resA →
      resA.length = dA.length ∧
      ∃ resB, subFn dB (pairPacket q s) false nc nt = some resB ∧ resB.length = dB.length) :
    ∀ (nLen : Nat) (S_cur payC negT : Word) (dS res : List Word),
      S_cur.length ≤ nLen → dS.length = dLen →
      evalNegList cw kw subFn q S_cur payC negT dS = some res →
      ¬ NegListResolved cw kw subRes q S_cur payC negT →
      ∃ negT' res',
        evalNegList cw kw subFn q S_cur payC negT' dS = some res' ∧
        res'.length = dS.length ∧
        negT.length < negT'.length ∧
        wordLexLt negT negT' = true := by
  intro nLen
  induction nLen with
  | zero =>
      intro S_cur payC negT dS res hlen hdlen hev hnot
      have hnil : S_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exfalso; apply hnot
      rw [NegListResolved]
      have hf : (unpackPairProof []).isSome = false := by
        simp [unpackPairProof, SATCertificate.parseUnary]
      simp [hf]
  | succ nLen ih =>
      intro S_cur payC negT dS res hlen hdlen hev hnot
      cases huS : unpackPairProof S_cur with
      | none =>
          exfalso; apply hnot
          rw [NegListResolved]
          have hf : (unpackPairProof S_cur).isSome = false := by simp [huS]
          simp [hf]
      | some pS =>
          rcases pS with ⟨s, S_tl⟩
          have htl_lt : S_tl.length < S_cur.length := by
            have heq := unpackPairProof_eq_pair' huS
            change S_cur = pairPacket s S_tl at heq
            rw [heq, pairPacket_length]; omega
          rw [evalNegList_of_some huS] at hev
          rw [NegListResolved] at hnot
          have his : (unpackPairProof S_cur).isSome = true := by simp [huS]
          have hget : (unpackPairProof S_cur).get his = (s, S_tl) :=
            (Option.eq_some_iff_get_eq.mp huS).2
          simp only [his, ↓reduceDIte, hget] at hnot
          split_ifs at hev with hsl
          · simp only [hsl, ↓reduceIte] at hnot
            cases huP : unpackPairProof payC with
            | none => rw [huP] at hev; cases hev
            | some pP =>
                rcases pP with ⟨nc, payC'⟩
                cases huN : unpackPairProof negT with
                | none => rw [huP, huN] at hev; cases hev
                | some pN =>
                    rcases pN with ⟨nt, negT'⟩
                    rw [huP, huN] at hev hnot
                    dsimp only at hev hnot
                    cases hs : subFn dS (pairPacket q s) false nc nt with
                    | none => rw [hs] at hev; cases hev
                    | some nextΔS =>
                        rw [hs] at hev
                        have hnext_len : nextΔS.length = dS.length := (hdrep dS dS s nc nt nextΔS rfl hs).1
                        have hnegT_eq : negT = pairPacket nt negT' := unpackPairProof_eq_pair' huN
                        have hnegT_len : negT.length = 2 * nt.length + negT'.length + 1 := by
                          rw [hnegT_eq, pairPacket_length]
                        by_cases hsubR : subRes (pairPacket q s) nc nt
                        · have hnot_tl : ¬ NegListResolved cw kw subRes q S_tl payC' negT' :=
                            fun ht => hnot ⟨hsubR, ht⟩
                          obtain ⟨negT'', res', hev', hres'l, hlen_lt, hlex⟩ :=
                            ih S_tl payC' negT' nextΔS res (by omega) (by omega) hev hnot_tl
                          refine ⟨pairPacket nt negT'', res', ?_, by omega, ?_, ?_⟩
                          · rw [evalNegList_of_some huS]
                            simp only [hsl, ↓reduceIte, huP, unpackPairProof_pairProof, hs]
                            exact hev'
                          · rw [pairPacket_length]; omega
                          · rw [hnegT_eq]; exact pairProof_mono_right hlex
                        · obtain ⟨nt', nextΔS', hsub', hlen', hnt_lt, hlex⟩ :=
                            hsplice dS s nc nt nextΔS hdlen hs hsubR
                          obtain ⟨_, res', hev', hres'l⟩ := evalNegList_dS_replace q hdrep
                            S_tl.length S_tl payC' negT' nextΔS nextΔS' res (by omega)
                            (by omega) hev
                          refine ⟨pairPacket nt' negT', res', ?_, by omega, ?_, ?_⟩
                          · rw [evalNegList_of_some huS]
                            simp only [hsl, ↓reduceIte, huP, unpackPairProof_pairProof, hsub']
                            exact hev'
                          · rw [pairPacket_length]; omega
                          · rw [hnegT_eq]; exact pairProof_mono_of_len_lt hnt_lt
          · simp only [hsl, ↓reduceIte] at hnot
            obtain ⟨negT', res', hev', hres'l, hlen_lt, hlex⟩ :=
              ih S_tl payC negT dS res (by omega) hdlen hev hnot
            refine ⟨negT', res', ?_, hres'l, hlen_lt, hlex⟩
            rw [evalNegList_of_some huS]
            simp only [hsl, ↓reduceIte]
            exact hev'

/-- Splices an unrecorded positive sub-certificate into `tree` whenever `NegQueriesResolved` fails,
preserving `evalCertTree` validity while strictly increasing both `tree.length` and `wordLexLt`. -/
theorem evalCertTree_splice_neg_hole (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine)
      (Slist dSlist : List Word) (pkt : Word) (expected : Bool) (cert tree : Word)
      (res : List Word),
      dSlist.length = tower.length →
      evalCertTree p₀ ct₀ kt₀ M tower Slist dSlist pkt expected cert tree = some res →
      ¬ NegQueriesResolved p₀ ct₀ kt₀ M tower Slist pkt cert tree →
      ∃ tree' res',
        evalCertTree p₀ ct₀ kt₀ M tower Slist dSlist pkt expected cert tree' = some res' ∧
        res'.length = dSlist.length ∧
        tree.length < tree'.length ∧
        wordLexLt tree tree' = true := by
  intro tower
  induction tower with
  | nil =>
      intro M Slist dSlist pkt expected cert tree res _ _ hnot
      exact False.elim (hnot trivial)
  | cons lvl rest ih =>
      intro M Slist dSlist pkt expected cert tree res hDlen h hnot
      cases Slist with
      | nil => simp [evalCertTree] at h
      | cons S_lvl S_rest =>
          cases dSlist with
          | nil => simp at hDlen
          | cons dLvl dRest =>
              have hDrest : dRest.length = rest.length := by simpa using hDlen
              simp only [evalCertTree] at h
              simp only [NegQueriesResolved] at hnot
              let subFn : List Word → Word → Bool → Word → Word → Option (List Word) :=
                fun curΔS pktV expV cV tV =>
                  evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV
              let subRes : Word → Word → Word → Prop :=
                fun pktV cV tV => NegQueriesResolved p₀ ct₀ kt₀ lvl.V rest S_rest pktV cV tV
              have hq : ∀ (rem : Nat) (ansFwd seenQB curCert curTree curΔS_lvl : Word)
                  (curΔS_rest : List Word),
                  curΔS_rest.length = rest.length →
                  evalCertTreeQueries M lvl subFn S_lvl pkt expected
                    rem ansFwd seenQB curCert curTree curΔS_lvl curΔS_rest = some res →
                  ¬ NegQueriesResolvedSteps p₀ ct₀ kt₀ M lvl rest subRes S_lvl S_rest pkt
                    rem ansFwd curCert curTree →
                  ∃ curTree' res',
                    evalCertTreeQueries M lvl subFn S_lvl pkt expected
                      rem ansFwd seenQB curCert curTree' curΔS_lvl curΔS_rest = some res' ∧
                    res'.length = curΔS_rest.length + 1 ∧
                    curTree.length < curTree'.length ∧
                    wordLexLt curTree curTree' = true := by
                intro rem
                induction rem with
                | zero =>
                    intro ansFwd _ curCert curTree curΔS_lvl curΔS_rest _ _ hn
                    exact False.elim (hn trivial)
                | succ rem ihq =>
                    intro ansFwd seenQB curCert curTree curΔS_lvl curΔS_rest hlenR hev hn
                    dsimp only [evalCertTreeQueries] at hev
                    simp only [NegQueriesResolvedSteps] at hn
                    cases huC : unpackPairProof curCert with
                    | none => rw [huC] at hev; cases hev
                    | some pC =>
                        rcases pC with ⟨qCert, tlCert⟩
                        cases huT : unpackPairProof curTree with
                        | none => rw [huC, huT] at hev; cases hev
                        | some pT =>
                            rcases pT with ⟨qTree, tlTree⟩
                            rw [huC, huT] at hev hn
                            dsimp only at hev hn
                            have hcurT_eq : curTree = pairPacket qTree tlTree :=
                              unpackPairProof_eq_pair' huT
                            cases huQ : unpackPairProof qCert with
                            | none => rw [huQ] at hev; cases hev
                            | some pQ =>
                                rcases pQ with ⟨bWord, payC⟩
                                rw [huQ] at hev hn
                                dsimp only at hev hn
                                split_ifs at hev with hb1 hb2 hseen
                                · simp only [hb1, ↓reduceIte] at hn
                                  cases huP : unpackPairProof payC with
                                  | none => rw [huP] at hev; cases hev
                                  | some pPay =>
                                      rcases pPay with ⟨w, subC⟩
                                      cases huQT : unpackPairProof qTree with
                                      | none => rw [huP, huQT] at hev; cases hev
                                      | some pQT =>
                                          rcases pQT with ⟨subT, padT⟩
                                          rw [huP, huQT] at hev hn
                                          dsimp only at hev hn
                                          have hqT_eq : qTree = pairPacket subT padT :=
                                            unpackPairProof_eq_pair' huQT
                                          split_ifs at hev with hcond
                                          cases hs : subFn curΔS_rest (pairPacket _ w) true
                                              subC subT with
                                          | none => rw [hs] at hev; cases hev
                                          | some nextΔS =>
                                              rw [hs] at hev
                                              have hnext_len : nextΔS.length = curΔS_rest.length :=
                                                (evalCertTree_dS_replace p₀ ct₀ kt₀ rest lvl.V
                                                  S_rest curΔS_rest curΔS_rest _ true subC subT
                                                  nextΔS rfl hs).1
                                              by_cases hsubR : subRes (pairPacket
                                                  (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                    (M.maxQueryLen pkt) pkt ansFwd) w) subC subT
                                              · have htl_not : ¬ NegQueriesResolvedSteps p₀ ct₀ kt₀ M
                                                    lvl rest subRes S_lvl S_rest pkt rem
                                                    (ansFwd ++ [true]) tlCert tlTree :=
                                                  fun ht => hn ⟨hsubR, ht⟩
                                                obtain ⟨tlTree', res', hev', hres'l, hlt, hlex⟩ :=
                                                  ihq _ _ tlCert tlTree curΔS_lvl nextΔS
                                                    (by omega) hev htl_not
                                                refine ⟨pairPacket qTree tlTree', res', ?_,
                                                  by omega, ?_, ?_⟩
                                                · dsimp only [evalCertTreeQueries]
                                                  rw [huC, unpackPairProof_pairProof]
                                                  dsimp only
                                                  rw [huQ]
                                                  dsimp only
                                                  simp only [hb1, ↓reduceIte]
                                                  rw [huP, huQT]
                                                  dsimp only
                                                  simp only [hcond, ↓reduceIte]
                                                  rw [hs]
                                                  exact hev'
                                                · rw [hcurT_eq, pairPacket_length,
                                                    pairPacket_length]; omega
                                                · rw [hcurT_eq]; exact pairProof_mono_right hlex
                                              · obtain ⟨subT', nextΔS', hs', hnext'l, hlt, hlex⟩ :=
                                                  ih lvl.V S_rest curΔS_rest _ true subC subT
                                                    nextΔS hlenR hs hsubR
                                                obtain ⟨_, res', hev', hres'l⟩ :=
                                                  evalCertTreeQueries_dS_replace p₀ ct₀ kt₀ lvl rest
                                                    M S_lvl S_rest pkt expected
                                                    (fun M' Slist dA dB pkt' exp' c' t' rA hd' h' =>
                                                      evalCertTree_dS_replace p₀ ct₀ kt₀ rest M'
                                                        Slist dA dB pkt' exp' c' t' rA hd' h')
                                                    rem (ansFwd ++ [true])
                                                    (pairPacket (pairPacket _ [true]) seenQB)
                                                    tlCert tlTree curΔS_lvl curΔS_lvl nextΔS
                                                    nextΔS' res (by omega) hev
                                                let qTree' := pairPacket subT' padT
                                                have hqT_lt : qTree.length < qTree'.length := by
                                                  rw [hqT_eq, pairPacket_length, pairPacket_length]
                                                  omega
                                                refine ⟨pairPacket qTree' tlTree, res', ?_,
                                                  by omega, ?_, ?_⟩
                                                · dsimp only [evalCertTreeQueries]
                                                  rw [huC, unpackPairProof_pairProof]
                                                  dsimp only
                                                  rw [huQ]
                                                  dsimp only
                                                  simp only [hb1, ↓reduceIte]
                                                  rw [huP]
                                                  dsimp only [qTree']
                                                  rw [unpackPairProof_pairProof]
                                                  dsimp only
                                                  simp only [hcond, ↓reduceIte]
                                                  dsimp only [subFn]
                                                  rw [hs']
                                                  exact hev'
                                                · rw [hcurT_eq, pairPacket_length,
                                                    pairPacket_length]; omega
                                                · rw [hcurT_eq]
                                                  exact pairProof_mono_of_len_lt hqT_lt
                                · simp only [hb1, ↓reduceIte, hb2, Bool.false_eq_true] at hn
                                  cases huQT : unpackPairProof qTree with
                                  | none => rw [huQT] at hev; cases hev
                                  | some pQT =>
                                      rcases pQT with ⟨negT, posSlot⟩
                                      rw [huQT] at hev hn
                                      dsimp only at hev hn
                                      have hqT_eq : qTree = pairPacket negT posSlot :=
                                        unpackPairProof_eq_pair' huQT
                                      cases hng : evalNegList lvl.cw lvl.kw subFn _ S_lvl payC
                                          negT curΔS_rest with
                                      | none => rw [hng] at hev; cases hev
                                      | some midΔS =>
                                          rw [hng] at hev
                                          dsimp only at hev
                                          have hmid_len : midΔS.length = curΔS_rest.length :=
                                            (evalNegList_dS_replace _
                                              (fun dA dB s' nc' nt' rA hd' hs' =>
                                                evalCertTree_dS_replace p₀ ct₀ kt₀ rest lvl.V
                                                  S_rest dA dB _ false nc' nt' rA hd' hs')
                                              S_lvl.length S_lvl payC negT curΔS_rest curΔS_rest
                                              midΔS (le_refl _) rfl hng).1
                                          by_cases hnegR : NegListResolved lvl.cw lvl.kw subRes
                                              (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                (M.maxQueryLen pkt) pkt ansFwd) S_lvl payC negT
                                          · split_ifs at hev with hpos
                                            · simp only [hpos, ↓reduceIte] at hn
                                              by_cases hnoEx : ¬ ∃ (posW posC : Word),
                                                  posW.length ≤ lvl.cw *
                                                    ((bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                      (M.maxQueryLen pkt) pkt ansFwd).length + 1) ^
                                                      lvl.kw ∧
                                                  evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest
                                                    (List.replicate rest.length [])
                                                    (pairPacket
                                                      (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                        (M.maxQueryLen pkt) pkt ansFwd) posW)
                                                    true posC (trivialTreeOfCert rest posC) =
                                                    some (List.replicate rest.length [])
                                              · have htl_not : ¬ NegQueriesResolvedSteps p₀ ct₀ kt₀
                                                    M lvl rest subRes S_lvl S_rest pkt rem
                                                    (ansFwd ++ [false]) tlCert tlTree :=
                                                  fun ht => hn ⟨hnegR, hnoEx, ht⟩
                                                obtain ⟨tlTree', res', hev', hres'l, hlt, hlex⟩ :=
                                                  ihq _ _ tlCert tlTree curΔS_lvl midΔS
                                                    (by omega) hev htl_not
                                                refine ⟨pairPacket qTree tlTree', res', ?_,
                                                  by omega, ?_, ?_⟩
                                                · dsimp only [evalCertTreeQueries]
                                                  rw [huC, unpackPairProof_pairProof]
                                                  dsimp only
                                                  rw [huQ]
                                                  dsimp only
                                                  simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte,
                                                    hseen]
                                                  rw [huQT]
                                                  dsimp only
                                                  rw [hng]
                                                  dsimp only
                                                  simp only [hpos, ↓reduceIte]
                                                  exact hev'
                                                · rw [hcurT_eq, pairPacket_length,
                                                    pairPacket_length]; omega
                                                · rw [hcurT_eq]; exact pairProof_mono_right hlex
                                              · rw [Classical.not_not] at hnoEx
                                                rcases hnoEx with ⟨posW, posC, hwpos, hposEval⟩
                                                let posT := trivialTreeOfCert rest posC
                                                let posSlot' := pairPacket [true]
                                                  (pairPacket posW (pairPacket posC posT))
                                                obtain ⟨_, finΔS', hfin', hfin'l⟩ :=
                                                  evalCertTree_dS_replace p₀ ct₀ kt₀ rest lvl.V
                                                    S_rest (List.replicate rest.length []) midΔS
                                                    (pairPacket _ posW) true posC posT
                                                    (List.replicate rest.length [])
                                                    (by simp [hmid_len, hlenR]) hposEval
                                                obtain ⟨_, res', hev', hres'l⟩ :=
                                                  evalCertTreeQueries_dS_replace p₀ ct₀ kt₀ lvl rest
                                                    M S_lvl S_rest pkt expected
                                                    (fun M' Slist dA dB pkt' exp' c' t' rA hd' h' =>
                                                      evalCertTree_dS_replace p₀ ct₀ kt₀ rest M'
                                                        Slist dA dB pkt' exp' c' t' rA hd' h')
                                                    rem (ansFwd ++ [false])
                                                    (pairPacket (pairPacket _ [false]) seenQB)
                                                    tlCert tlTree curΔS_lvl
                                                    (pairPacket posW curΔS_lvl) midΔS finΔS' res
                                                    (by omega) hev
                                                let qTree' := pairPacket negT posSlot'
                                                have hpos_eq : posSlot = [false] :=
                                                  beq_iff_eq.mp hpos
                                                have hpos_lex : wordLexLt posSlot posSlot' = true := by
                                                  rw [hpos_eq]
                                                  exact wordLexLt_false_singleton_pairTrue _
                                                have hqT_lt : qTree.length < qTree'.length := by
                                                  rw [hqT_eq, hpos_eq, pairPacket_length,
                                                    pairPacket_length]
                                                  have hps : 1 < posSlot'.length := by
                                                    dsimp [posSlot']
                                                    rw [pairPacket_length, pairPacket_length]
                                                    omega
                                                  have hfl : ([false] : Word).length = 1 := rfl
                                                  omega
                                                have hqT_lex : wordLexLt qTree qTree' = true := by
                                                  rw [hqT_eq]
                                                  exact pairProof_mono_right hpos_lex
                                                have hne_f : (posSlot' == [false]) = false := by
                                                  dsimp [posSlot']
                                                  rw [beq_eq_false_iff_ne]
                                                  intro hcontra
                                                  have hl := congrArg List.length hcontra
                                                  rw [pairPacket_length, pairPacket_length] at hl
                                                  simp at hl
                                                refine ⟨pairPacket qTree' tlTree, res', ?_,
                                                  by omega, ?_, ?_⟩
                                                · dsimp only [evalCertTreeQueries]
                                                  rw [huC, unpackPairProof_pairProof]
                                                  dsimp only
                                                  rw [huQ]
                                                  dsimp only
                                                  simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte,
                                                    hseen]
                                                  dsimp only [qTree']
                                                  rw [unpackPairProof_pairProof]
                                                  dsimp only
                                                  rw [hng]
                                                  dsimp only
                                                  simp only [hne_f, Bool.false_eq_true, ↓reduceIte]
                                                  dsimp only [posSlot']
                                                  rw [unpackPairProof_pairProof]
                                                  dsimp only
                                                  simp only [beq_self_eq_true, ↓reduceIte]
                                                  rw [unpackPairProof_pairProof]
                                                  dsimp only
                                                  rw [unpackPairProof_pairProof]
                                                  dsimp only
                                                  simp only [hwpos, ↓reduceIte]
                                                  dsimp only [subFn]
                                                  rw [hfin']
                                                  exact hev'
                                                · rw [hcurT_eq, pairPacket_length,
                                                    pairPacket_length]; omega
                                                · rw [hcurT_eq]
                                                  exact pairProof_mono_of_len_lt hqT_lt
                                            · simp only [hpos, ↓reduceIte, Bool.false_eq_true] at hn
                                              cases huPos : unpackPairProof posSlot with
                                              | none => rw [huPos] at hev; cases hev
                                              | some pPos =>
                                                  rcases pPos with ⟨tag, posPay⟩
                                                  rw [huPos] at hev hn
                                                  dsimp only at hev hn
                                                  split_ifs at hev with htag
                                                  cases huPP : unpackPairProof posPay with
                                                  | none => rw [huPP] at hev; cases hev
                                                  | some pPP =>
                                                      rcases pPP with ⟨posW, posCT⟩
                                                      rw [huPP] at hev hn
                                                      dsimp only at hev hn
                                                      cases huCT : unpackPairProof posCT with
                                                      | none => rw [huCT] at hev; cases hev
                                                      | some pCT =>
                                                          rcases pCT with ⟨posC, posT⟩
                                                          rw [huCT] at hev hn
                                                          dsimp only at hev hn
                                                          split_ifs at hev with hwpos
                                                          cases hs2 : subFn midΔS
                                                              (pairPacket _ posW) true posC posT with
                                                          | none => rw [hs2] at hev; cases hev
                                                          | some finΔS =>
                                                              rw [hs2] at hev
                                                              have hfin_len : finΔS.length =
                                                                  midΔS.length :=
                                                                (evalCertTree_dS_replace p₀ ct₀ kt₀
                                                                  rest lvl.V S_rest midΔS midΔS _
                                                                  true posC posT finΔS rfl hs2).1
                                                              by_cases hposR : subRes (pairPacket
                                                                  (bmBuildQuery M.p_qcont M.p_qbit
                                                                    M.cq M.kq (M.maxQueryLen pkt)
                                                                    pkt ansFwd) posW) posC posT
                                                              · have htl_not : ¬ NegQueriesResolvedSteps
                                                                    p₀ ct₀ kt₀ M lvl rest subRes
                                                                    S_lvl S_rest pkt rem
                                                                    (ansFwd ++ [false])
                                                                    tlCert tlTree :=
                                                                  fun ht => hn ⟨hnegR, hposR, ht⟩
                                                                obtain ⟨tlTree', res', hev', hres'l,
                                                                  hlt, hlex⟩ :=
                                                                  ihq _ _ tlCert tlTree
                                                                    (pairPacket posW curΔS_lvl)
                                                                    finΔS (by omega) hev htl_not
                                                                refine ⟨pairPacket qTree tlTree',
                                                                  res', ?_, by omega, ?_, ?_⟩
                                                                · dsimp only [evalCertTreeQueries]
                                                                  rw [huC, unpackPairProof_pairProof]
                                                                  dsimp only
                                                                  rw [huQ]
                                                                  dsimp only
                                                                  simp only [hb1, hb2,
                                                                    Bool.false_eq_true, ↓reduceIte,
                                                                    hseen]
                                                                  rw [huQT]
                                                                  dsimp only
                                                                  rw [hng]
                                                                  dsimp only
                                                                  simp only [hpos, Bool.false_eq_true,
                                                                    ↓reduceIte]
                                                                  rw [huPos]
                                                                  dsimp only
                                                                  simp only [htag, ↓reduceIte]
                                                                  rw [huPP]
                                                                  dsimp only
                                                                  rw [huCT]
                                                                  dsimp only
                                                                  simp only [hwpos, ↓reduceIte]
                                                                  rw [hs2]
                                                                  exact hev'
                                                                · rw [hcurT_eq, pairPacket_length,
                                                                    pairPacket_length]; omega
                                                                · rw [hcurT_eq]
                                                                  exact pairProof_mono_right hlex
                                                              · obtain ⟨posT', finΔS', hs2', hfin'l,
                                                                  hposT_lt, hposT_lex⟩ :=
                                                                  ih lvl.V S_rest midΔS
                                                                    (pairPacket _ posW) true posC
                                                                    posT finΔS (by omega) hs2 hposR
                                                                obtain ⟨_, res', hev', hres'l⟩ :=
                                                                  evalCertTreeQueries_dS_replace
                                                                    p₀ ct₀ kt₀ lvl rest M S_lvl
                                                                    S_rest pkt expected
                                                                    (fun M' Slist dA dB pkt' exp'
                                                                      c' t' rA hd' h' =>
                                                                      evalCertTree_dS_replace
                                                                        p₀ ct₀ kt₀ rest M' Slist dA
                                                                        dB pkt' exp' c' t' rA hd' h')
                                                                    rem (ansFwd ++ [false])
                                                                    (pairPacket (pairPacket _ [false])
                                                                      seenQB)
                                                                    tlCert tlTree
                                                                    (pairPacket posW curΔS_lvl)
                                                                    (pairPacket posW curΔS_lvl)
                                                                    finΔS finΔS' res (by omega) hev
                                                                let posSlot' := pairPacket tag
                                                                  (pairPacket posW
                                                                    (pairPacket posC posT'))
                                                                let qTree' := pairPacket negT posSlot'
                                                                have hps_eq : posSlot = pairPacket tag
                                                                    (pairPacket posW
                                                                      (pairPacket posC posT)) := by
                                                                  have e1 := unpackPairProof_eq_pair'
                                                                    huPos
                                                                  have e2 := unpackPairProof_eq_pair'
                                                                    huPP
                                                                  have e3 := unpackPairProof_eq_pair'
                                                                    huCT
                                                                  change posSlot =
                                                                    pairPacket tag posPay at e1
                                                                  change posPay =
                                                                    pairPacket posW posCT at e2
                                                                  change posCT =
                                                                    pairPacket posC posT at e3
                                                                  rw [e1, e2, e3]
                                                                have hps_lt :
                                                                    posSlot.length < posSlot'.length := by
                                                                  rw [hps_eq]
                                                                  dsimp [posSlot']
                                                                  simp only [pairPacket_length]
                                                                  omega
                                                                have hqT_lt :
                                                                    qTree.length < qTree'.length := by
                                                                  rw [hqT_eq, pairPacket_length,
                                                                    pairPacket_length]
                                                                  omega
                                                                refine ⟨pairPacket qTree' tlTree,
                                                                  res', ?_, by omega, ?_, ?_⟩
                                                                · dsimp only [evalCertTreeQueries]
                                                                  rw [huC, unpackPairProof_pairProof]
                                                                  dsimp only
                                                                  rw [huQ]
                                                                  dsimp only
                                                                  simp only [hb1, hb2,
                                                                    Bool.false_eq_true, ↓reduceIte,
                                                                    hseen]
                                                                  dsimp only [qTree']
                                                                  rw [unpackPairProof_pairProof]
                                                                  dsimp only
                                                                  rw [hng]
                                                                  dsimp only
                                                                  have hne_f :
                                                                      (pairPacket tag (pairPacket posW
                                                                        (pairPacket posC posT')) ==
                                                                        [false]) = false := by
                                                                    rw [beq_eq_false_iff_ne]
                                                                    intro hc
                                                                    have hl := congrArg List.length hc
                                                                    rw [pairPacket_length,
                                                                      pairPacket_length] at hl
                                                                    have htl : tag.length = 1 := by
                                                                      rw [beq_iff_eq.mp htag]; rfl
                                                                    have hfl :
                                                                        ([false] : Word).length = 1 :=
                                                                      rfl
                                                                    omega
                                                                  dsimp only [posSlot']
                                                                  simp only [hne_f, Bool.false_eq_true,
                                                                    ↓reduceIte]
                                                                  rw [unpackPairProof_pairProof]
                                                                  dsimp only
                                                                  simp only [htag, ↓reduceIte]
                                                                  rw [unpackPairProof_pairProof]
                                                                  dsimp only
                                                                  rw [unpackPairProof_pairProof]
                                                                  dsimp only
                                                                  simp only [hwpos, ↓reduceIte]
                                                                  dsimp only [subFn]
                                                                  rw [hs2']
                                                                  exact hev'
                                                                · rw [hcurT_eq, pairPacket_length,
                                                                    pairPacket_length]; omega
                                                                · rw [hcurT_eq]
                                                                  exact pairProof_mono_of_len_lt hqT_lt
                                          · obtain ⟨negT', midΔS', hng', hmid'l, hnt_lt, hnt_lex⟩ :=
                                              evalNegList_splice_neg_hole
                                                (cw := lvl.cw) (kw := lvl.kw) (dLen := rest.length)
                                                (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                  (M.maxQueryLen pkt) pkt ansFwd)
                                                (fun dS s' nc' nt' r hlen'' hs'' hn'' =>
                                                  ih lvl.V S_rest dS _ false nc' nt' r
                                                    hlen'' hs'' hn'')
                                                (fun dA dB s' nc' nt' rA hd' hs'' =>
                                                  evalCertTree_dS_replace p₀ ct₀ kt₀ rest lvl.V
                                                    S_rest dA dB _ false nc' nt' rA hd' hs'')
                                                S_lvl.length S_lvl payC negT curΔS_rest midΔS
                                                (le_refl _) hlenR hng hnegR
                                            let qTree' := pairPacket negT' posSlot
                                            have hqT_lt : qTree.length < qTree'.length := by
                                              rw [hqT_eq, pairPacket_length, pairPacket_length]
                                              omega
                                            split_ifs at hev with hpos
                                            · obtain ⟨_, res', hev', hres'l⟩ :=
                                                evalCertTreeQueries_dS_replace p₀ ct₀ kt₀ lvl rest M
                                                  S_lvl S_rest pkt expected
                                                  (fun M' Slist dA dB pkt' exp' c' t' rA hd' h' =>
                                                    evalCertTree_dS_replace p₀ ct₀ kt₀ rest M'
                                                      Slist dA dB pkt' exp' c' t' rA hd' h')
                                                  rem (ansFwd ++ [false])
                                                  (pairPacket (pairPacket _ [false]) seenQB)
                                                  tlCert tlTree curΔS_lvl curΔS_lvl midΔS midΔS'
                                                  res (by omega) hev
                                              refine ⟨pairPacket qTree' tlTree, res', ?_,
                                                by omega, ?_, ?_⟩
                                              · dsimp only [evalCertTreeQueries]
                                                rw [huC, unpackPairProof_pairProof]
                                                dsimp only
                                                rw [huQ]
                                                dsimp only
                                                simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte,
                                                  hseen]
                                                dsimp only [qTree']
                                                rw [unpackPairProof_pairProof]
                                                dsimp only
                                                rw [hng']
                                                dsimp only
                                                simp only [hpos, ↓reduceIte]
                                                exact hev'
                                              · rw [hcurT_eq, pairPacket_length,
                                                  pairPacket_length]; omega
                                              · rw [hcurT_eq]
                                                exact pairProof_mono_of_len_lt hqT_lt
                                            · cases huPos : unpackPairProof posSlot with
                                              | none => rw [huPos] at hev; cases hev
                                              | some pPos =>
                                                  rcases pPos with ⟨tag, posPay⟩
                                                  rw [huPos] at hev
                                                  dsimp only at hev
                                                  split_ifs at hev with htag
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
                                                          split_ifs at hev with hwpos
                                                          cases hs2 : subFn midΔS
                                                              (pairPacket _ posW) true posC posT with
                                                          | none => rw [hs2] at hev; cases hev
                                                          | some finΔS =>
                                                              rw [hs2] at hev
                                                              obtain ⟨hfinl, finΔS', hs2', hfin'l⟩ :=
                                                                evalCertTree_dS_replace p₀ ct₀ kt₀
                                                                  rest lvl.V S_rest midΔS midΔS' _
                                                                  true posC posT finΔS
                                                                  (by omega) hs2
                                                              obtain ⟨_, res', hev', hres'l⟩ :=
                                                                evalCertTreeQueries_dS_replace
                                                                  p₀ ct₀ kt₀ lvl rest M S_lvl S_rest
                                                                  pkt expected
                                                                  (fun M' Slist dA dB pkt' exp' c'
                                                                    t' rA hd' h' =>
                                                                    evalCertTree_dS_replace
                                                                      p₀ ct₀ kt₀ rest M' Slist dA dB
                                                                      pkt' exp' c' t' rA hd' h')
                                                                  rem
                                                                  (ansFwd ++ [false])
                                                                  (pairPacket (pairPacket _ [false])
                                                                    seenQB)
                                                                  tlCert tlTree
                                                                  (pairPacket posW curΔS_lvl)
                                                                  (pairPacket posW curΔS_lvl)
                                                                  finΔS finΔS' res (by omega) hev
                                                              refine ⟨pairPacket qTree' tlTree,
                                                                res', ?_, by omega, ?_, ?_⟩
                                                              · dsimp only [evalCertTreeQueries]
                                                                rw [huC, unpackPairProof_pairProof]
                                                                dsimp only
                                                                rw [huQ]
                                                                dsimp only
                                                                simp only [hb1, hb2,
                                                                  Bool.false_eq_true, ↓reduceIte,
                                                                  hseen]
                                                                dsimp only [qTree']
                                                                rw [unpackPairProof_pairProof]
                                                                dsimp only
                                                                rw [hng']
                                                                dsimp only
                                                                simp only [hpos, Bool.false_eq_true,
                                                                  ↓reduceIte]
                                                                rw [huPos]
                                                                dsimp only
                                                                simp only [htag, ↓reduceIte]
                                                                rw [huPP]
                                                                dsimp only
                                                                rw [huCT]
                                                                dsimp only
                                                                simp only [hwpos, ↓reduceIte]
                                                                dsimp only [subFn]
                                                                rw [hs2']
                                                                exact hev'
                                                              · rw [hcurT_eq, pairPacket_length,
                                                                  pairPacket_length]; omega
                                                              · rw [hcurT_eq]
                                                                exact pairProof_mono_of_len_lt hqT_lt
              exact hq (M.queryCount pkt) [] [] cert tree dLvl dRest hDrest h hnot

/-- Asserts that every active round of `verifyTowerRounds` satisfies `NegQueriesResolved` on both
`(cert1, tree1)` and `(cert2, tree2)`. -/
def RoundsNegResolved (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel)
    (slotW : Nat) : Nat → List Word → Word → Prop
  | 0, _, _ => True
  | r + 1, Slist, rem =>
      match rem with
      | [] => False
      | false :: _ => True
      | true :: rest =>
          if rest.length < slotW then False
          else
            match unpackPairProof (rest.take slotW) with
            | none => False
            | some (payload, _) =>
                match unpackPairProof payload with
                | none => False
                | some (x, p1) =>
                    match unpackPairProof p1 with
                    | none => False
                    | some (cert1, p2) =>
                        match unpackPairProof p2 with
                        | none => False
                        | some (cert2, p3) =>
                            match unpackPairProof p3 with
                            | none => False
                            | some (tree1, tree2) =>
                                NegQueriesResolved p₀ ct₀ kt₀ M_top tower Slist x cert1 tree1 ∧
                                NegQueriesResolved p₀ ct₀ kt₀ M_top tower Slist x cert2 tree2 ∧
                                match evalCertTree p₀ ct₀ kt₀ M_top tower Slist
                                    (List.replicate tower.length []) x true cert1 tree1 with
                                | none => False
                                | some d1 =>
                                    match evalCertTree p₀ ct₀ kt₀ M_top tower Slist d1
                                        x false cert2 tree2 with
                                    | none => False
                                    | some d2 =>
                                        let Snext := List.zipWith appendEncWordList d2 Slist
                                        RoundsNegResolved p₀ ct₀ kt₀ M_top tower slotW r Snext
                                          (rest.drop slotW)

/-- Converts per-round usage bounds into `SCapsBounded` once `used ≤ cR * (n + 1)^kR`. -/
theorem roundUsage_to_sCaps (n cR kR used : Nat) (hused : used ≤ cR * (n + 1) ^ kR) :
    ∀ (roundCaps : List (Nat × Nat)) (Slist : List Word),
      List.Forall₂ (fun cap S => (decWordList S).length ≤ used * (cap.1 * (n + 1) ^ cap.2))
        roundCaps Slist →
      SCapsBounded n (roundCaps.map (fun p => (cR * p.1 + 1, kR + p.2))) Slist := by
  intro roundCaps Slist h
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons cap S caps Ss hhd htl ih =>
      refine List.Forall₂.cons ?_ ih
      dsimp only
      have h1 : used * (cap.1 * (n + 1) ^ cap.2) ≤
          cR * (n + 1) ^ kR * (cap.1 * (n + 1) ^ cap.2) :=
        Nat.mul_le_mul_right _ hused
      have hmul : cR * (n + 1) ^ kR * (cap.1 * (n + 1) ^ cap.2) =
          cR * cap.1 * (n + 1) ^ (kR + cap.2) := by
        rw [Nat.pow_add]; ring
      have hone : 1 ≤ (n + 1) ^ (kR + cap.2) := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hadd : (cR * cap.1 + 1) * (n + 1) ^ (kR + cap.2) =
          cR * cap.1 * (n + 1) ^ (kR + cap.2) + (n + 1) ^ (kR + cap.2) := by ring
      omega

/-- Appending one resolved round of delta words preserves `encWordList` invariants and increments `used`. -/
theorem round_appendEncWordList_bound (n used : Nat) :
    ∀ (roundCaps : List (Nat × Nat)) (caps : List Nat) (Slist d2 : List Word),
      (∀ s ∈ Slist, ∃ ws, s = encWordList ws) →
      List.Forall₂ (fun cap S => (decWordList S).length ≤ used * (cap.1 * (n + 1) ^ cap.2))
        roundCaps Slist →
      List.Forall₂ (fun p c => (decWordList p.2).length ≤ (decWordList p.1).length + c)
        (List.zip (List.replicate Slist.length []) d2) caps →
      List.Forall₂ (fun cap roundCap => cap ≤ roundCap.1 * (n + 1) ^ roundCap.2)
        caps roundCaps →
      (∀ s ∈ List.zipWith appendEncWordList d2 Slist, ∃ ws, s = encWordList ws) ∧
      List.Forall₂ (fun cap S => (decWordList S).length ≤ (used + 1) * (cap.1 * (n + 1) ^ cap.2))
        roundCaps (List.zipWith appendEncWordList d2 Slist) := by
  intro roundCaps
  induction roundCaps with
  | nil =>
      intro caps Slist d2 _ hS hD hC
      cases hS; cases hC
      simp only [List.zipWith_nil_right, List.mem_nil_iff, false_implies, implies_true, true_and]
      exact List.Forall₂.nil
  | cons rcap rrest ih =>
      intro caps Slist d2 hws hS hD hC
      cases hS with
      | cons hS_hd hS_tl =>
          rename_i S_hd S_tl
          cases caps with
          | nil => cases hC
          | cons cap_hd cap_tl =>
              cases d2 with
              | nil => simp [List.zip_nil_right] at hD
              | cons d_hd d_tl =>
                  simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons] at hD
                  cases hD with
                  | cons hD_hd hD_tl =>
                      cases hC with
                      | cons hC_hd hC_tl =>
                          dsimp only at hD_hd
                          rw [decWordList_nil, List.length_nil, Nat.zero_add] at hD_hd
                          have hws_hd := hws S_hd List.mem_cons_self
                          obtain ⟨ws_hd, hS_enc⟩ := hws_hd
                          obtain ⟨ws', happ_eq, _, hlen'⟩ :=
                            encWordList_decWordList_append d_hd S_hd ws_hd hS_enc
                          have hdec_ws : ws_hd = decWordList S_hd := by
                            rw [hS_enc, decWordList_encWordList]
                          have hdec_app : decWordList (appendEncWordList d_hd S_hd) = ws' := by
                            rw [happ_eq, decWordList_encWordList]
                          obtain ⟨ih_ws, ih_bd⟩ := ih cap_tl S_tl d_tl
                            (fun s hs => hws s (List.mem_cons_of_mem _ hs)) hS_tl hD_tl hC_tl
                          refine ⟨?_, List.Forall₂.cons ?_ ih_bd⟩
                          · intro s hs
                            simp only [List.zipWith_cons_cons, List.mem_cons] at hs
                            rcases hs with rfl | htl
                            · exact ⟨ws', happ_eq⟩
                            · exact ih_ws s htl
                          · rw [hdec_app]
                            rw [← hdec_ws] at hS_hd
                            rw [Nat.succ_mul]
                            omega

/-- Packs a single valid round payload `pairPacket x (pairPacket cert1 (pairPacket cert2
(pairPacket tree1 tree2)))` padded to `slotW` inside `cSlot * (n + 1)^kSlot`. -/
theorem round_payload_slot_bound {n cCtop kCtop cTtop kTtop x cert1 cert2 tree1 tree2 : Nat}
    (hx : x ≤ n) (hc1 : cert1 ≤ cCtop * (n + 1) ^ kCtop)
    (hc2 : cert2 ≤ cCtop * (n + 1) ^ kCtop)
    (ht1 : tree1 ≤ cTtop * (n + 1) ^ kTtop)
    (ht2 : tree2 ≤ cTtop * (n + 1) ^ kTtop) :
    let cSlot := 2 * (16 * (cCtop + cTtop + 10)) + 20
    let kSlot := max 1 (max kCtop kTtop)
    let payloadLen := 2 * x + 2 * cert1 + 2 * cert2 + 2 * tree1 + tree2 + 4
    2 * payloadLen + 1 ≤ cSlot * (n + 1) ^ kSlot := by
  intro cSlot kSlot payloadLen
  have h1 : 1 ≤ (n + 1) ^ kSlot := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hn : n ≤ (n + 1) ^ kSlot := by
    calc n ≤ n + 1 := Nat.le_succ n
      _ = (n + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (n + 1) ^ kSlot := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have hkC : (n + 1) ^ kCtop ≤ (n + 1) ^ kSlot :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hkT : (n + 1) ^ kTtop ≤ (n + 1) ^ kSlot :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hc1' : cert1 ≤ cCtop * (n + 1) ^ kSlot := le_trans hc1 (Nat.mul_le_mul_left _ hkC)
  have hc2' : cert2 ≤ cCtop * (n + 1) ^ kSlot := le_trans hc2 (Nat.mul_le_mul_left _ hkC)
  have ht1' : tree1 ≤ cTtop * (n + 1) ^ kSlot := le_trans ht1 (Nat.mul_le_mul_left _ hkT)
  have ht2' : tree2 ≤ cTtop * (n + 1) ^ kSlot := le_trans ht2 (Nat.mul_le_mul_left _ hkT)
  have hmul : (8 * cCtop + 6 * cTtop + 13) * (n + 1) ^ kSlot =
      8 * (cCtop * (n + 1) ^ kSlot) + 6 * (cTtop * (n + 1) ^ kSlot) +
      13 * (n + 1) ^ kSlot := by ring
  have hle : (8 * cCtop + 6 * cTtop + 13) * (n + 1) ^ kSlot ≤ cSlot * (n + 1) ^ kSlot :=
    Nat.mul_le_mul_right _ (by dsimp [cSlot]; omega)
  dsimp [payloadLen]
  omega

/-- Any `verifyTowerRounds` witness violating `RoundsNegResolved` can be spliced into a strictly
`wordLexLt`-larger valid witness of the same length. -/
theorem verifyTowerRounds_splice (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel) (n : Nat) :
    let tp := towerOptParams M_top tower
    let Rmax := tp.1 * (n + 1) ^ tp.2.1
    let slotW := tp.2.2.1 * (n + 1) ^ tp.2.2.2.1
    let roundCaps := towerRoundAddCaps (2 * (M_top.cQ + 1)) M_top.kQ
      (M_top.cL + 1) M_top.kL tp.1 tp.2.1 tower
    ∀ (R used : Nat) (Slist : List Word) (rem : Word),
      used + R ≤ Rmax →
      Slist.length = tower.length →
      (∀ s ∈ Slist, ∃ ws, s = encWordList ws) →
      List.Forall₂ (fun cap S => (decWordList S).length ≤ used * (cap.1 * (n + 1) ^ cap.2))
        roundCaps Slist →
      verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW R Slist rem = true →
      ¬ RoundsNegResolved p₀ ct₀ kt₀ M_top tower slotW R Slist rem →
      ∃ rem', rem'.length = rem.length ∧
        verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW R Slist rem' = true ∧
        wordLexLt rem rem' = true := by
  intro tp Rmax slotW roundCaps R
  induction R with
  | zero =>
      intro used Slist rem _ _ _ _ _ hnot
      exact False.elim (hnot trivial)
  | succ r ih =>
      intro used Slist rem husedR hSlen hws hUsage hv hnot
      cases rem with
      | nil => simp [verifyTowerRounds] at hv
      | cons b rest =>
          cases b with
          | false =>
              exact False.elim (hnot (by simp [RoundsNegResolved]))
          | true =>
              simp only [verifyTowerRounds] at hv
              simp only [RoundsNegResolved] at hnot
              split_ifs at hv with hlen
              simp only [hlen, ↓reduceIte] at hnot
              let slotBody := rest.take slotW
              let remNext := rest.drop slotW
              have hslot_len : slotBody.length = slotW := by
                simp [slotBody, List.length_take]; omega
              have hrest_split : rest = slotBody ++ remNext := (List.take_append_drop slotW rest).symm
              cases huSlot : unpackPairProof slotBody with
              | none => rw [huSlot] at hv; cases hv
              | some pSlot =>
                  rcases pSlot with ⟨payload, pad⟩
                  rw [huSlot] at hv hnot
                  dsimp only at hv hnot
                  split_ifs at hv with hpad
                  cases huPay : unpackPairProof payload with
                  | none => rw [huPay] at hv; cases hv
                  | some pPay =>
                      rcases pPay with ⟨x, p1_w⟩
                      rw [huPay] at hv hnot
                      dsimp only at hv hnot
                      split_ifs at hv with hxlen
                      have hx_eq : x.length = n := by simpa using hxlen
                      cases huP1 : unpackPairProof p1_w with
                      | none => rw [huP1] at hv; cases hv
                      | some pP1 =>
                          rcases pP1 with ⟨cert1, p2_w⟩
                          rw [huP1] at hv hnot
                          dsimp only at hv hnot
                          cases huP2 : unpackPairProof p2_w with
                          | none => rw [huP2] at hv; cases hv
                          | some pP2 =>
                              rcases pP2 with ⟨cert2, p3_w⟩
                              rw [huP2] at hv hnot
                              dsimp only at hv hnot
                              cases huP3 : unpackPairProof p3_w with
                              | none => rw [huP3] at hv; cases hv
                              | some pP3 =>
                                  rcases pP3 with ⟨tree1, tree2⟩
                                  rw [huP3] at hv hnot
                                  dsimp only at hv hnot
                                  let d0 : List Word := List.replicate tower.length []
                                  cases hev1 : evalCertTree p₀ ct₀ kt₀ M_top tower Slist d0
                                      x true cert1 tree1 with
                                  | none => rw [hev1] at hv; cases hv
                                  | some d1 =>
                                      rw [hev1] at hv hnot
                                      dsimp only at hv hnot
                                      have hd1_len : d1.length = tower.length :=
                                        (evalCertTree_dS_replace p₀ ct₀ kt₀ tower M_top Slist
                                          d0 d0 x true cert1 tree1 d1 rfl hev1).1.trans
                                          (List.length_replicate)
                                      cases hev2 : evalCertTree p₀ ct₀ kt₀ M_top tower Slist d1
                                          x false cert2 tree2 with
                                      | none => rw [hev2] at hv; cases hv
                                      | some d2 =>
                                          rw [hev2] at hv hnot
                                          dsimp only at hv hnot
                                          have hSCap : SCapsBounded n
                                              (towerSCapsList tp.1 tp.2.1
                                                (2 * (M_top.cQ + 1)) M_top.kQ
                                                (M_top.cL + 1) M_top.kL tower) Slist := by
                                            rw [towerSCapsList_eq_map]
                                            exact roundUsage_to_sCaps n tp.1 tp.2.1 used
                                              (by dsimp [Rmax] at husedR; omega)
                                              roundCaps Slist hUsage
                                          have hx_poly : x.length ≤ 1 * (n + 1) ^ 1 := by
                                            rw [hx_eq]; simp only [Nat.one_mul, Nat.pow_one]; omega
                                          have hrem_ne_nil : r = 0 ∨ 1 ≤ remNext.length := by
                                            cases r with
                                            | zero => exact Or.inl rfl
                                            | succ r' =>
                                                right
                                                cases hdrop : rest.drop slotW with
                                                | nil =>
                                                    rw [hdrop] at hv
                                                    simp [verifyTowerRounds] at hv
                                                | cons _ _ => simp [remNext, hdrop]
                                          have hpay_eq : payload = pairPacket x (pairPacket cert1
                                              (pairPacket cert2 (pairPacket tree1 tree2))) := by
                                            have e1 := unpackPairProof_eq_pair' huPay
                                            have e2 := unpackPairProof_eq_pair' huP1
                                            have e3 := unpackPairProof_eq_pair' huP2
                                            have e4 := unpackPairProof_eq_pair' huP3
                                            change payload = pairPacket x p1_w at e1
                                            change p1_w = pairPacket cert1 p2_w at e2
                                            change p2_w = pairPacket cert2 p3_w at e3
                                            change p3_w = pairPacket tree1 tree2 at e4
                                            rw [e1, e2, e3, e4]
                                          by_cases hn1 : NegQueriesResolved p₀ ct₀ kt₀ M_top tower
                                              Slist x cert1 tree1
                                          · by_cases hn2 : NegQueriesResolved p₀ ct₀ kt₀ M_top
                                                tower Slist x cert2 tree2
                                            · have hnot_tail : ¬ RoundsNegResolved p₀ ct₀ kt₀ M_top
                                                  tower slotW r
                                                  (List.zipWith appendEncWordList d2 Slist)
                                                  remNext :=
                                                fun ht => hnot ⟨hn1, hn2, ht⟩
                                              have hSnext_len :
                                                  (List.zipWith appendEncWordList d2 Slist).length =
                                                    tower.length := by
                                                have hd2_len : d2.length = tower.length :=
                                                  (evalCertTree_dS_replace p₀ ct₀ kt₀ tower M_top
                                                    Slist d1 d1 x false cert2 tree2 d2 rfl
                                                    hev2).1.trans hd1_len
                                                simp [List.length_zipWith, hd2_len, hSlen]
                                              obtain ⟨h1l, h1ab⟩ := evalCertTree_added_bounds p₀ ct₀ kt₀
                                                n tower M_top (M_top.cL + 1) M_top.kL _ Slist d0 x
                                                true cert1 tree1 d1 hSCap (List.length_replicate)
                                                (by
                                                  simp only [ClockedOracleMachine.maxQueryLen,
                                                    hx_eq]
                                                  have h1 : 1 ≤ (n + 1) ^ M_top.kL :=
                                                    Nat.one_le_pow _ _ (Nat.succ_pos n)
                                                  rw [Nat.add_mul, Nat.one_mul]; omega) hev1
                                              obtain ⟨h2l, h2ab⟩ := evalCertTree_added_bounds p₀ ct₀ kt₀
                                                n tower M_top (M_top.cL + 1) M_top.kL _ Slist d1 x
                                                false cert2 tree2 d2 hSCap hd1_len
                                                (by
                                                  simp only [ClockedOracleMachine.maxQueryLen,
                                                    hx_eq]
                                                  have h1 : 1 ≤ (n + 1) ^ M_top.kL :=
                                                    Nat.one_le_pow _ _ (Nat.succ_pos n)
                                                  rw [Nat.add_mul, Nat.one_mul]; omega) hev2
                                              have hd0_len : d0.length = Slist.length := by
                                                simp [d0, hSlen]
                                              have h12 := forall₂_zip_trans_add
                                                (fun u => (decWordList u).length) h1l.symm
                                                h2l.symm h1ab h2ab
                                              rw [← evalDeltaCap_add] at h12
                                              have hQ2 : M_top.queryCount x + M_top.queryCount x ≤
                                                  2 * (M_top.cQ + 1) * (n + 1) ^ M_top.kQ := by
                                                simp only [ClockedOracleMachine.queryCount, hx_eq]
                                                have h1 : 1 ≤ (n + 1) ^ M_top.kQ :=
                                                  Nat.one_le_pow _ _ (Nat.succ_pos n)
                                                have hm : 2 * (M_top.cQ * (n + 1) ^ M_top.kQ) ≤
                                                    2 * (M_top.cQ + 1) * (n + 1) ^ M_top.kQ := by
                                                  have : 2 * (M_top.cQ + 1) * (n + 1) ^ M_top.kQ =
                                                      2 * (M_top.cQ * (n + 1) ^ M_top.kQ) +
                                                        2 * (n + 1) ^ M_top.kQ := by ring
                                                  omega
                                                omega
                                              have h12' := forall₂_zip_mono
                                                (fun u => (decWordList u).length) h12
                                                (evalDeltaCap_mono n (M_top.cL + 1) M_top.kL _
                                                  tower hQ2)
                                              obtain ⟨hws_next, hUsage_next⟩ :=
                                                round_appendEncWordList_bound n used roundCaps _
                                                  Slist d2 hws hUsage
                                                  (by simpa [d0, hSlen] using h12')
                                                  (evalDeltaCap_le_roundCaps n tp.1 tp.2.1
                                                    (2 * (M_top.cQ + 1)) M_top.kQ
                                                    (M_top.cL + 1) M_top.kL tower)
                                              obtain ⟨remNext', hrem'len, hv', hlex'⟩ :=
                                                ih (used + 1)
                                                  (List.zipWith appendEncWordList d2 Slist)
                                                  remNext (by omega) hSnext_len hws_next
                                                  hUsage_next hv hnot_tail
                                              refine ⟨true :: (slotBody ++ remNext'), ?_, ?_, ?_⟩
                                              · rw [List.length_cons, List.length_append,
                                                  hrem'len, ← List.length_append, ← hrest_split,
                                                  List.length_cons]
                                              · simp only [verifyTowerRounds]
                                                have hge : ¬ (slotBody ++ remNext').length <
                                                    slotW := by
                                                  rw [List.length_append, hslot_len]; omega
                                                simp only [hge, ↓reduceIte]
                                                have htk : (slotBody ++ remNext').take slotW =
                                                    slotBody := List.take_left' hslot_len
                                                have hdr : (slotBody ++ remNext').drop slotW =
                                                    remNext' := List.drop_left' hslot_len
                                                rw [htk, hdr, huSlot]
                                                dsimp only
                                                simp only [hpad, Bool.false_eq_true, ↓reduceIte]
                                                rw [huPay]
                                                dsimp only
                                                simp only [hxlen, Bool.false_eq_true, ↓reduceIte]
                                                rw [huP1]
                                                dsimp only
                                                rw [huP2]
                                                dsimp only
                                                rw [huP3]
                                                dsimp only
                                                rw [hev1]
                                                dsimp only
                                                rw [hev2]
                                                exact hv'
                                              · rw [hrest_split]
                                                exact wordLexLt_append_same_prefix
                                                  (true :: slotBody) remNext remNext' hlex'
                                            · obtain ⟨tree2', d2', hev2', hd2'l, ht2_lt, ht2_lex⟩ :=
                                                evalCertTree_splice_neg_hole p₀ ct₀ kt₀ tower
                                                  M_top Slist d1 x false cert2 tree2 d2
                                                  hd1_len hev2 hn2
                                              let payload' := pairPacket x (pairPacket cert1
                                                (pairPacket cert2 (pairPacket tree1 tree2')))
                                              obtain ⟨hc1, ht1⟩ := evalCertTree_length_bounds p₀
                                                ct₀ kt₀ n tower M_top 1 1 _ Slist d0 x true
                                                cert1 tree1 d1 hSCap hx_poly hev1
                                              obtain ⟨hc2, ht2'⟩ := evalCertTree_length_bounds p₀
                                                ct₀ kt₀ n tower M_top 1 1 _ Slist d1 x false
                                                cert2 tree2' d2' hSCap hx_poly hev2'
                                              have hslot_bd : 2 * payload'.length + 1 ≤ slotW := by
                                                have hpl : payload'.length = 2 * x.length +
                                                    2 * cert1.length + 2 * cert2.length +
                                                    2 * tree1.length + tree2'.length + 4 := by
                                                  dsimp [payload']
                                                  simp only [pairPacket_length]; omega
                                                rw [hpl]
                                                have hrb := round_payload_slot_bound
                                                  (n := n) (x := x.length) (cert1 := cert1.length)
                                                  (cert2 := cert2.length) (tree1 := tree1.length)
                                                  (tree2 := tree2'.length)
                                                  (by omega) hc1 hc2 ht1 ht2'
                                                simpa [slotW, tp, towerOptParams] using hrb
                                              let pad' := List.replicate
                                                (slotW - (2 * payload'.length + 1)) false
                                              let slotBody' := pairPacket payload' pad'
                                              have hslot'l : slotBody'.length = slotW := by
                                                dsimp [slotBody', pad']
                                                rw [pairPacket_length, List.length_replicate]
                                                omega
                                              have hpay_lt : payload.length < payload'.length := by
                                                rw [hpay_eq]
                                                dsimp [payload']
                                                simp only [pairPacket_length]; omega
                                              have hslot_lex :
                                                  wordLexLt slotBody slotBody' = true := by
                                                have heq := unpackPairProof_eq_pair' huSlot
                                                change slotBody = pairPacket payload pad at heq
                                                rw [heq]
                                                exact pairProof_mono_of_len_lt hpay_lt
                                              let remTail' := List.replicate remNext.length false
                                              refine ⟨true :: (slotBody' ++ remTail'), ?_, ?_, ?_⟩
                                              · rw [List.length_cons, List.length_append, hslot'l]
                                                dsimp [remTail']
                                                rw [List.length_replicate, ← hslot_len,
                                                  ← List.length_append, ← hrest_split]
                                              · simp only [verifyTowerRounds]
                                                have hge : ¬ (slotBody' ++ remTail').length <
                                                    slotW := by
                                                  rw [List.length_append, hslot'l]; omega
                                                simp only [hge, ↓reduceIte]
                                                rw [List.take_left' hslot'l,
                                                  List.drop_left' hslot'l]
                                                dsimp only [slotBody']
                                                rw [unpackPairProof_pairProof]
                                                dsimp only
                                                have hpad' : (pad' != List.replicate pad'.length
                                                    false) = false := by
                                                  dsimp [pad']; simp
                                                simp only [hpad', Bool.false_eq_true, ↓reduceIte]
                                                dsimp only [payload']
                                                simp only [unpackPairProof_pairProof, hxlen,
                                                  Bool.false_eq_true, ↓reduceIte]
                                                rw [hev1]
                                                dsimp only
                                                rw [hev2']
                                                exact verifyTowerRounds_allFalse p₀ ct₀ kt₀ M_top
                                                  tower n slotW r _ remNext.length
                                                  (by simpa [remTail'] using hrem_ne_nil)
                                              · rw [hrest_split]
                                                exact wordLexLt_append_same_prefix [true]
                                                  (slotBody ++ remNext) (slotBody' ++ remTail')
                                                  (wordLexLt_append_eq_len slotBody slotBody'
                                                    remNext remTail' (by omega) hslot_lex)
                                          · obtain ⟨tree1', d1', hev1', hd1'l, ht1_lt, ht1_lex⟩ :=
                                              evalCertTree_splice_neg_hole p₀ ct₀ kt₀ tower M_top
                                                Slist d0 x true cert1 tree1 d1
                                                (List.length_replicate) hev1 hn1
                                            obtain ⟨_, d2', hev2', hd2'l⟩ :=
                                              evalCertTree_dS_replace p₀ ct₀ kt₀ tower M_top
                                                Slist d1 d1' x false cert2 tree2 d2
                                                (by rw [hd1'l, hd1_len]; simp [d0]) hev2
                                            let payload' := pairPacket x (pairPacket cert1
                                              (pairPacket cert2 (pairPacket tree1' tree2)))
                                            obtain ⟨hc1, ht1'⟩ := evalCertTree_length_bounds p₀
                                              ct₀ kt₀ n tower M_top 1 1 _ Slist d0 x true
                                              cert1 tree1' d1' hSCap hx_poly hev1'
                                            obtain ⟨hc2, ht2⟩ := evalCertTree_length_bounds p₀
                                              ct₀ kt₀ n tower M_top 1 1 _ Slist d1' x false
                                              cert2 tree2 d2' hSCap hx_poly hev2'
                                            have hslot_bd : 2 * payload'.length + 1 ≤ slotW := by
                                              have hpl : payload'.length = 2 * x.length +
                                                  2 * cert1.length + 2 * cert2.length +
                                                  2 * tree1'.length + tree2.length + 4 := by
                                                dsimp [payload']
                                                simp only [pairPacket_length]; omega
                                              rw [hpl]
                                              have hrb := round_payload_slot_bound
                                                (n := n) (x := x.length) (cert1 := cert1.length)
                                                (cert2 := cert2.length) (tree1 := tree1'.length)
                                                (tree2 := tree2.length)
                                                (by omega) hc1 hc2 ht1' ht2
                                              simpa [slotW, tp, towerOptParams] using hrb
                                            let pad' := List.replicate
                                              (slotW - (2 * payload'.length + 1)) false
                                            let slotBody' := pairPacket payload' pad'
                                            have hslot'l : slotBody'.length = slotW := by
                                              dsimp [slotBody', pad']
                                              rw [pairPacket_length, List.length_replicate]
                                              omega
                                            have hpay_lt : payload.length < payload'.length := by
                                              rw [hpay_eq]
                                              dsimp [payload']
                                              simp only [pairPacket_length]; omega
                                            have hslot_lex : wordLexLt slotBody slotBody' = true := by
                                              have heq := unpackPairProof_eq_pair' huSlot
                                              change slotBody = pairPacket payload pad at heq
                                              rw [heq]
                                              exact pairProof_mono_of_len_lt hpay_lt
                                            let remTail' := List.replicate remNext.length false
                                            refine ⟨true :: (slotBody' ++ remTail'), ?_, ?_, ?_⟩
                                            · rw [List.length_cons, List.length_append, hslot'l]
                                              dsimp [remTail']
                                              rw [List.length_replicate, ← hslot_len,
                                                ← List.length_append, ← hrest_split]
                                            · simp only [verifyTowerRounds]
                                              have hge : ¬ (slotBody' ++ remTail').length < slotW := by
                                                rw [List.length_append, hslot'l]; omega
                                              simp only [hge, ↓reduceIte]
                                              rw [List.take_left' hslot'l,
                                                List.drop_left' hslot'l]
                                              dsimp only [slotBody']
                                              rw [unpackPairProof_pairProof]
                                              dsimp only
                                              have hpad' : (pad' != List.replicate pad'.length
                                                  false) = false := by
                                                dsimp [pad']; simp
                                              simp only [hpad', Bool.false_eq_true, ↓reduceIte]
                                              dsimp only [payload']
                                              simp only [unpackPairProof_pairProof, hxlen,
                                                Bool.false_eq_true, ↓reduceIte]
                                              rw [hev1']
                                              dsimp only
                                              rw [hev2']
                                              exact verifyTowerRounds_allFalse p₀ ct₀ kt₀ M_top
                                                tower n slotW r _ remNext.length
                                                (by simpa [remTail'] using hrem_ne_nil)
                                            · rw [hrest_split]
                                              exact wordLexLt_append_same_prefix [true]
                                                (slotBody ++ remNext) (slotBody' ++ remTail')
                                                (wordLexLt_append_eq_len slotBody slotBody'
                                                  remNext remTail' (by omega) hslot_lex)

end LooseOptPSplice

/-! ## Section 3: Witness-Progress Pigeonhole (`TR26-352` §5) -/

section LooseOptPLexMaxSound

private lemma bmOracleAnswers_agree_of_step {p_qcont p_qbit : BinaryMachine.Program}
    {cq kq Lq : Nat} {pkt : Word} {O1 O2 : Word → Bool} :
    ∀ r : Nat,
      (∀ i < r,
        O1 (bmBuildQuery p_qcont p_qbit cq kq Lq pkt
          (bmOracleAnswers p_qcont p_qbit cq kq Lq O1 pkt i)) =
        O2 (bmBuildQuery p_qcont p_qbit cq kq Lq pkt
          (bmOracleAnswers p_qcont p_qbit cq kq Lq O1 pkt i))) →
      bmOracleAnswers p_qcont p_qbit cq kq Lq O1 pkt r =
        bmOracleAnswers p_qcont p_qbit cq kq Lq O2 pkt r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
      intro h
      have heq := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      simp only [bmOracleAnswers, heq]
      have hlast := h r (Nat.lt_succ_self r)
      rw [heq] at hlast
      rw [hlast]

open Classical in
/-- Hirsch's wrong-answer witness progress (`TR26-352` §5): any `NegQueriesResolved` run of
`evalCertTree` either matches some `PromiseValid` oracle or adds a missing oblivious witness
`wn_j m ∉ decWordList Slist[j]` (`m ≤ qCaps[j](n)`). -/
theorem evalCertTree_wrong_answer_progress (p₀ : BinaryMachine.Program) (ct₀ kt₀ n : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine) (cB kB : Nat)
      (G_yes G_no : Word → Bool) (wns : List (Nat → Word))
      (Slist dSlist : List Word) (pkt : Word) (expected : Bool) (cert tree : Word)
      (res : List Word),
      TowerSpecFamily tower p₀ ct₀ kt₀ G_yes G_no wns →
      Slist.length = tower.length →
      dSlist.length = tower.length →
      (∀ s ∈ Slist, ∃ ws, s = encWordList ws) →
      M.maxQueryLen pkt ≤ cB * (n + 1) ^ kB →
      evalCertTree p₀ ct₀ kt₀ M tower Slist dSlist pkt expected cert tree = some res →
      NegQueriesResolved p₀ ct₀ kt₀ M tower Slist pkt cert tree →
      (∃ O : Word → Bool, PromiseValid G_yes G_no O ∧ decide (M.eval O pkt = some true) = expected) ∨
      ∃ (j m : Nat),
        j < tower.length ∧
        m ≤ ((towerQueryCaps cB kB tower).getD j (0, 0)).1 *
          (n + 1) ^ ((towerQueryCaps cB kB tower).getD j (0, 0)).2 ∧
        (wns.getD j (fun _ => [])) m ∈ decWordList (res.getD j []) ∧
        (wns.getD j (fun _ => [])) m ∉ decWordList (Slist.getD j []) := by
  intro tower
  induction tower with
  | nil =>
      intro M cB kB G_yes G_no wns Slist dSlist pkt expected cert tree res hfam _ _ _ _ h _
      cases hfam with
      | nil _ _ _ _ _ hdisj hp₀ =>
          simp only [evalCertTree] at h
          split_ifs at h with _ hev
          left
          refine ⟨fun q => decide (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true),
            fun q => ⟨fun hy => by simp [(hp₀ q).1 hy], fun hn => by simp [(hp₀ q).2 hn]⟩, ?_⟩
          simpa [beq_iff_eq] using hev
  | cons lvl rest ih =>
      intro M cB kB G_yes G_no wns Slist dSlist pkt expected cert tree res
        hfam hSlen hDlen hws hMaxQ h hres
      cases hfam with
      | cons _ _ _ _ _ _ _ O_yes O_no wn wns' hdisj hfam_rest hwn =>
          cases Slist with
          | nil => simp at hSlen
          | cons S_lvl S_rest =>
              cases dSlist with
              | nil => simp at hDlen
              | cons dLvl dRest =>
                  have hSrest_len : S_rest.length = rest.length := by simpa using hSlen
                  have hDrest_len : dRest.length = rest.length := by simpa using hDlen
                  have hws_rest : ∀ s ∈ S_rest, ∃ ws, s = encWordList ws := fun s hs =>
                    hws s (List.mem_cons_of_mem _ hs)
                  simp only [evalCertTree] at h
                  simp only [NegQueriesResolved] at hres
                  let Q := M.queryCount pkt
                  let Lq := M.maxQueryLen pkt
                  let subFn : List Word → Word → Bool → Word → Word → Option (List Word) :=
                    fun curΔS pktV expV cV tV =>
                      evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV
                  let subRes : Word → Word → Word → Prop :=
                    fun pktV cV tV => NegQueriesResolved p₀ ct₀ kt₀ lvl.V rest S_rest pktV cV tV
                  let cW := lvl.cw * (cB + 1) ^ lvl.kw + 1
                  let kW := kB * lvl.kw
                  let cPkt := 2 * cB + cW + 2
                  let kPkt := max kB kW
                  let cBsub := lvl.V.cL * (cPkt + 1) ^ lvl.V.kL + 1
                  let kBsub := kPkt * lvl.V.kL
                  have hsubMono : ∀ dS pktV expV cV tV dS',
                      subFn dS pktV expV cV tV = some dS' →
                      dS'.length = dS.length ∧
                      ∀ j, j < dS.length →
                        ∀ w ∈ decWordList (dS.getD j []), w ∈ decWordList (dS'.getD j []) :=
                    fun dS pktV expV cV tV dS' =>
                      evalCertTree_mono_dS p₀ ct₀ kt₀ rest lvl.V S_rest dS pktV expV cV tV dS'
                  let hq : ∀ (rem : Nat) (ansFwd seenQB curCert curTree curΔS_lvl : Word)
                      (curΔS_rest : List Word),
                      rem ≤ Q →
                      curΔS_rest.length = rest.length →
                      SeenQBValid seenQB →
                      (∀ q' b1 b2, MemSeenQB q' b1 seenQB → MemSeenQB q' b2 seenQB → b1 = b2) →
                      (∀ q' b', MemSeenQB q' b' seenQB →
                        (G_yes q' = true → b' = true) ∧ (G_no q' = true → b' = false)) →
                      (∀ O : Word → Bool, (∀ q' b', MemSeenQB q' b' seenQB → O q' = b') →
                        bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq Lq O pkt (Q - rem) = ansFwd) →
                      evalCertTreeQueries M lvl subFn S_lvl pkt expected
                        rem ansFwd seenQB curCert curTree curΔS_lvl curΔS_rest = some res →
                      NegQueriesResolvedSteps p₀ ct₀ kt₀ M lvl rest subRes S_lvl S_rest pkt
                        rem ansFwd curCert curTree →
                      (∃ O : Word → Bool, PromiseValid G_yes G_no O ∧
                        decide (M.eval O pkt = some true) = expected) ∨
                      ∃ (j m : Nat),
                        j < (lvl :: rest).length ∧
                        m ≤ ((towerQueryCaps cB kB (lvl :: rest)).getD j (0, 0)).1 *
                          (n + 1) ^ ((towerQueryCaps cB kB (lvl :: rest)).getD j (0, 0)).2 ∧
                        ((wn :: wns').getD j (fun _ => [])) m ∈ decWordList (res.getD j []) ∧
                        ((wn :: wns').getD j (fun _ => [])) m ∉
                          decWordList ((S_lvl :: S_rest).getD j []) := by
                    intro rem
                    induction rem with
                    | zero =>
                        intro ansFwd seenQB curCert curTree curΔS_lvl curΔS_rest _ _
                          hval hcons hprom hans hev _
                        dsimp only [evalCertTreeQueries] at hev
                        simp only [Bool.and_eq_true, beq_iff_eq] at hev
                        split_ifs at hev with hcond
                        left
                        let O : Word → Bool := fun q =>
                          if G_yes q then true
                          else if G_no q then false
                          else (lookupSeenQB q seenQB).getD false
                        have hPV : PromiseValid G_yes G_no O := by
                          intro q
                          refine ⟨fun hy => by simp [O, hy], fun hn => ?_⟩
                          have hny : G_yes q = false := by
                            cases hy : G_yes q
                            · rfl
                            · exact False.elim (hdisj q ⟨hy, hn⟩)
                          simp [O, hny, hn]
                        have hagree : ∀ q' b', MemSeenQB q' b' seenQB → O q' = b' := by
                          intro q' b' hm
                          by_cases hy : G_yes q' = true
                          · simp [O, hy, (hprom q' b' hm).1 hy]
                          · have hyf : G_yes q' = false := Bool.eq_false_iff.mpr hy
                            by_cases hn : G_no q' = true
                            · simp [O, hyf, hn, (hprom q' b' hm).2 hn]
                            · have hnf : G_no q' = false := Bool.eq_false_iff.mpr hn
                              have hlu := lookupSeenQB_eq_some_of_mem seenQB.length seenQB
                                (le_refl _) hval hcons hm
                              simp [O, hyf, hnf, hlu]
                        have hOans := hans O hagree
                        rw [Nat.sub_zero] at hOans
                        refine ⟨O, hPV, ?_⟩
                        simp only [ClockedOracleMachine.eval, bmOracleEval]
                        change decide (BinaryMachine.evaluate M.p_dec
                          (pairPacket pkt (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq Lq O pkt Q))
                          (bmClock M.cd M.kd _) = some true) = expected
                        rw [hOans]
                        exact hcond.2
                    | succ rem ihq =>
                        intro ansFwd seenQB curCert curTree curΔS_lvl curΔS_rest
                          hremQ hlenR hval hcons hprom hans hev hn
                        dsimp only [evalCertTreeQueries] at hev
                        simp only [NegQueriesResolvedSteps] at hn
                        cases huC : unpackPairProof curCert with
                        | none => rw [huC] at hev; cases hev
                        | some pC =>
                            rcases pC with ⟨qCert, tlCert⟩
                            cases huT : unpackPairProof curTree with
                            | none => rw [huC, huT] at hev; cases hev
                            | some pT =>
                                rcases pT with ⟨qTree, tlTree⟩
                                rw [huC, huT] at hev hn
                                dsimp only at hev hn
                                cases huQ : unpackPairProof qCert with
                                | none => rw [huQ] at hev; cases hev
                                | some pQ =>
                                    rcases pQ with ⟨bWord, payC⟩
                                    rw [huQ] at hev hn
                                    dsimp only at hev hn
                                    let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq Lq pkt ansFwd
                                    have hqbd : q.length ≤ cB * (n + 1) ^ kB :=
                                      le_trans (UniformOUHCanonicalOptP.bmBuildQuery_length_le
                                        _ _ _ _ _ _ _) hMaxQ
                                    have pktLenBd : ∀ w' : Word,
                                        w'.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw →
                                        lvl.V.maxQueryLen (pairPacket q w') ≤
                                          cBsub * (n + 1) ^ kBsub := by
                                      intro w' hw'
                                      have hwB : w'.length ≤ cW * (n + 1) ^ kW :=
                                        le_trans hw' (poly_bound_comp hqbd)
                                      have hpktV : (pairPacket q w').length ≤ cPkt * (n + 1) ^ kPkt := by
                                        rw [pairPacket_length]
                                        have := poly_sum_le_pow (n := n) (c1 := 2 * cB)
                                          (k1 := kB) (c2 := cW) (k2 := kW)
                                        have h1 : 1 ≤ (n + 1) ^ kPkt :=
                                          Nat.one_le_pow _ _ (Nat.succ_pos n)
                                        have h2q : 2 * q.length ≤ 2 * cB * (n + 1) ^ kB := by
                                          calc 2 * q.length ≤ 2 * (cB * (n + 1) ^ kB) :=
                                                Nat.mul_le_mul_left 2 hqbd
                                            _ = _ := by ring
                                        have hadd : (2 * cB + cW) * (n + 1) ^ max kB kW +
                                            2 * (n + 1) ^ kPkt = cPkt * (n + 1) ^ kPkt := by
                                          dsimp [cPkt, kPkt]; ring
                                        omega
                                      exact poly_bound_comp hpktV
                                    have hstep_ans : ∀ (b : Bool) (O : Word → Bool),
                                        (∀ q' b', MemSeenQB q' b' (pairPacket (pairPacket q [b]) seenQB) →
                                          O q' = b') →
                                        bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq Lq O pkt
                                          (Q - rem) = ansFwd ++ [b] := by
                                      intro b O hO
                                      have hOpre : ∀ q' b', MemSeenQB q' b' seenQB → O q' = b' :=
                                        fun q' b' hm => hO q' b' (memSeenQB_cons.mpr (Or.inr hm))
                                      have hprev := hans O hOpre
                                      have hQeq : Q - rem = (Q - (rem + 1)) + 1 := by omega
                                      rw [hQeq, bmOracleAnswers, hprev]
                                      have hOq : O q = b := hO q b (memSeenQB_cons.mpr (Or.inl ⟨rfl, rfl⟩))
                                      simpa [q, Lq] using hOq
                                    have liftSub : ∀ (d2 : List Word) (j m : Nat),
                                        j < rest.length →
                                        m ≤ ((towerQueryCaps cBsub kBsub rest).getD j (0, 0)).1 *
                                          (n + 1) ^ ((towerQueryCaps cBsub kBsub rest).getD j
                                            (0, 0)).2 →
                                        (wns'.getD j (fun _ => [])) m ∈ decWordList (d2.getD j []) →
                                        (wns'.getD j (fun _ => [])) m ∉
                                          decWordList (S_rest.getD j []) →
                                        (∀ i < d2.length, ∀ w ∈ decWordList (d2.getD i []),
                                          w ∈ decWordList (res.getD (i + 1) [])) →
                                        d2.length = rest.length →
                                        ∃ (j' m' : Nat),
                                          j' < (lvl :: rest).length ∧
                                          m' ≤ ((towerQueryCaps cB kB (lvl :: rest)).getD j'
                                            (0, 0)).1 *
                                            (n + 1) ^ ((towerQueryCaps cB kB (lvl :: rest)).getD j'
                                              (0, 0)).2 ∧
                                          ((wn :: wns').getD j' (fun _ => [])) m' ∈
                                            decWordList (res.getD j' []) ∧
                                          ((wn :: wns').getD j' (fun _ => [])) m' ∉
                                            decWordList ((S_lvl :: S_rest).getD j' []) := by
                                      intro d2 j m hj hm hin hnotin hlift hd2l
                                      refine ⟨j + 1, m, Nat.succ_lt_succ hj, ?_,
                                        hlift j (by omega) _ hin, hnotin⟩
                                      simpa [towerQueryCaps] using hm
                                    split_ifs at hev with hb1 hb2 hseen
                                    · simp only [hb1, ↓reduceIte] at hn
                                      cases huP : unpackPairProof payC with
                                      | none => rw [huP] at hev; cases hev
                                      | some pPay =>
                                          rcases pPay with ⟨w, subC⟩
                                          cases huQT : unpackPairProof qTree with
                                          | none => rw [huP, huQT] at hev; cases hev
                                          | some pQT =>
                                              rcases pQT with ⟨subT, padT⟩
                                              rw [huP, huQT] at hev hn
                                              dsimp only at hev hn
                                              split_ifs at hev with hcond
                                              have hcond' := hcond
                                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
                                              have hseenT : checkSeenQB q true seenQB = true :=
                                                hcond'.1.2
                                              have hwlen : w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw :=
                                                hcond'.2
                                              have hcons' : ∀ q' b1 b2,
                                                  MemSeenQB q' b1 (pairPacket (pairPacket q [true]) seenQB) →
                                                  MemSeenQB q' b2 (pairPacket (pairPacket q [true]) seenQB) →
                                                  b1 = b2 := by
                                                intro q' b1 b2 m1 m2
                                                rw [memSeenQB_cons] at m1 m2
                                                have hck := fun b' hm =>
                                                  checkSeenQB_true_implies_consistent seenQB.length seenQB
                                                    (le_refl _) hseenT b' hm
                                                rcases m1 with ⟨rfl, rfl⟩ | m1' <;>
                                                  rcases m2 with ⟨hq2, rfl⟩ | m2'
                                                · rfl
                                                · exact (hck _ m2').symm
                                                · subst hq2; exact hck _ m1'
                                                · exact hcons q' b1 b2 m1' m2'
                                              cases hs : subFn curΔS_rest (pairPacket q w) true
                                                  subC subT with
                                              | none => rw [hs] at hev; cases hev
                                              | some nextΔS =>
                                                  rw [hs] at hev
                                                  by_cases hGq : G_no q = true
                                                  · have hsub := ih lvl.V cBsub kBsub O_yes O_no wns'
                                                      S_rest curΔS_rest (pairPacket q w) true subC subT
                                                      nextΔS hfam_rest hSrest_len hlenR hws_rest
                                                      (pktLenBd w hwlen) hs hn.1
                                                    rcases hsub with ⟨O_sub, hPV_sub, hEv_sub⟩ |
                                                        ⟨j, m, hj, hm, hin, hnotin⟩
                                                    · exfalso
                                                      have hrej := (hwn q.length).2 q rfl O_sub hPV_sub |>.2
                                                        hGq w hwlen
                                                      rw [hrej] at hEv_sub; simp at hEv_sub
                                                    · right
                                                      obtain ⟨_, _, htl_lift⟩ :=
                                                        evalCertTreeQueries_mono_dS M lvl hsubMono S_lvl pkt
                                                          expected rem (ansFwd ++ [true])
                                                          (pairPacket (pairPacket q [true]) seenQB)
                                                          tlCert tlTree curΔS_lvl nextΔS res hev
                                                      exact liftSub nextΔS j m hj hm hin hnotin
                                                        htl_lift ((hsubMono _ _ _ _ _ _ hs).1.trans hlenR)
                                                  · have hprom' : ∀ q' b',
                                                        MemSeenQB q' b'
                                                          (pairPacket (pairPacket q [true]) seenQB) →
                                                        (G_yes q' = true → b' = true) ∧
                                                        (G_no q' = true → b' = false) := by
                                                      intro q' b' hm
                                                      rw [memSeenQB_cons] at hm
                                                      rcases hm with ⟨rfl, rfl⟩ | hm'
                                                      · exact ⟨fun _ => rfl, fun hn' => False.elim (hGq hn')⟩
                                                      · exact hprom q' b' hm'
                                                    exact ihq _ _ tlCert tlTree curΔS_lvl nextΔS
                                                      (by omega) ((hsubMono _ _ _ _ _ _ hs).1.trans hlenR)
                                                      (seenQBValid_cons hval) hcons' hprom'
                                                      (hstep_ans true) hev hn.2
                                    · simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at hn
                                      have hcons' : ∀ q' b1 b2,
                                          MemSeenQB q' b1 (pairPacket (pairPacket q [false]) seenQB) →
                                          MemSeenQB q' b2 (pairPacket (pairPacket q [false]) seenQB) →
                                          b1 = b2 := by
                                        intro q' b1 b2 m1 m2
                                        rw [memSeenQB_cons] at m1 m2
                                        have hck := fun b' hm =>
                                          checkSeenQB_true_implies_consistent seenQB.length seenQB
                                            (le_refl _) hseen b' hm
                                        rcases m1 with ⟨rfl, rfl⟩ | m1' <;>
                                          rcases m2 with ⟨hq2, rfl⟩ | m2'
                                        · rfl
                                        · exact (hck _ m2').symm
                                        · subst hq2; exact hck _ m1'
                                        · exact hcons q' b1 b2 m1' m2'
                                      cases huQT : unpackPairProof qTree with
                                      | none => rw [huQT] at hev; cases hev
                                      | some pQT =>
                                          rcases pQT with ⟨negT, posSlot⟩
                                          rw [huQT] at hev hn
                                          dsimp only at hev hn
                                          cases hneg : evalNegList lvl.cw lvl.kw subFn q S_lvl payC
                                              negT curΔS_rest with
                                          | none => rw [hneg] at hev; cases hev
                                          | some midΔS =>
                                              rw [hneg] at hev
                                              dsimp only at hev
                                              obtain ⟨hmid_len, hmid_mono⟩ := evalNegList_mono_dS hsubMono
                                                S_lvl.length q S_lvl payC negT curΔS_rest midΔS
                                                (le_refl _) hneg
                                              by_cases hGq : G_yes q = true
                                              · by_cases hwn_mem : wn q.length ∈ decWordList S_lvl
                                                · obtain ⟨dPre, nc, nt, dNext, hdPre_len, hsubN,
                                                      hresN, hdN_len, hnext_mid⟩ :=
                                                    evalNegList_mem_witness q hsubMono S_lvl.length
                                                      S_lvl payC negT curΔS_rest midΔS (wn q.length)
                                                      (le_refl _) hwn_mem (hwn q.length).1 hneg hn.1
                                                  have hsub := ih lvl.V cBsub kBsub O_yes O_no wns'
                                                    S_rest dPre (pairPacket q (wn q.length)) false
                                                    nc nt dNext hfam_rest hSrest_len
                                                    (hdPre_len.trans hlenR) hws_rest
                                                    (pktLenBd (wn q.length) (hwn q.length).1)
                                                    hsubN hresN
                                                  rcases hsub with ⟨O_sub, hPV_sub, hEv_sub⟩ |
                                                      ⟨j, m, hj, hm, hin, hnotin⟩
                                                  · exfalso
                                                    have hacc :=
                                                      ((hwn q.length).2 q rfl O_sub hPV_sub).1 hGq |>.1
                                                    rw [hacc] at hEv_sub; simp at hEv_sub
                                                  · right
                                                    have hin_mid : (wns'.getD j (fun _ => [])) m ∈
                                                        decWordList (midΔS.getD j []) :=
                                                      hnext_mid j (by omega) _ hin
                                                    split_ifs at hev with hpos
                                                    · obtain ⟨_, _, htl_lift⟩ :=
                                                        evalCertTreeQueries_mono_dS M lvl hsubMono S_lvl
                                                          pkt expected rem (ansFwd ++ [false])
                                                          (pairPacket (pairPacket q [false]) seenQB)
                                                          tlCert tlTree curΔS_lvl midΔS res hev
                                                      exact liftSub midΔS j m hj hm hin_mid hnotin
                                                        htl_lift (hmid_len.trans hlenR)
                                                    · cases huPos : unpackPairProof posSlot with
                                                      | none => rw [huPos] at hev; cases hev
                                                      | some pPos =>
                                                          rcases pPos with ⟨tag, posPay⟩
                                                          rw [huPos] at hev; dsimp only at hev
                                                          split_ifs at hev
                                                          cases huPP : unpackPairProof posPay with
                                                          | none => rw [huPP] at hev; cases hev
                                                          | some pPP =>
                                                              rcases pPP with ⟨posW, posCT⟩
                                                              rw [huPP] at hev; dsimp only at hev
                                                              cases huCT : unpackPairProof posCT with
                                                              | none => rw [huCT] at hev; cases hev
                                                              | some pCT =>
                                                                  rcases pCT with ⟨posC, posT⟩
                                                                  rw [huCT] at hev; dsimp only at hev
                                                                  split_ifs at hev
                                                                  cases hs2 : subFn midΔS
                                                                      (pairPacket q posW) true
                                                                      posC posT with
                                                                  | none => rw [hs2] at hev; cases hev
                                                                  | some finΔS =>
                                                                      rw [hs2] at hev
                                                                      obtain ⟨hfin_len, hmid_fin⟩ :=
                                                                        hsubMono _ _ _ _ _ _ hs2
                                                                      obtain ⟨_, _, htl_lift⟩ :=
                                                                        evalCertTreeQueries_mono_dS
                                                                          M lvl hsubMono S_lvl pkt
                                                                          expected rem
                                                                          (ansFwd ++ [false])
                                                                          (pairPacket (pairPacket q
                                                                            [false]) seenQB)
                                                                          tlCert tlTree
                                                                          (pairPacket posW curΔS_lvl)
                                                                          finΔS res hev
                                                                      exact liftSub finΔS j m hj hm
                                                                        (hmid_fin j (by omega) _ hin_mid)
                                                                        hnotin htl_lift
                                                                        (hfin_len.trans
                                                                          (hmid_len.trans hlenR))
                                                · split_ifs at hev with hpos
                                                  · simp only [hpos, ↓reduceIte] at hn
                                                    exfalso
                                                    let O_can := canonOracle p₀ ct₀ kt₀ rest
                                                    have hPV_can : PromiseValid O_yes O_no O_can :=
                                                      canonOracle_promiseValid p₀ ct₀ kt₀ rest
                                                        O_yes O_no (towerSpecFamily_to_spec hfam_rest)
                                                    have hSnd_can : SoundOracleFamily p₀ ct₀ kt₀
                                                        rest S_rest O_can :=
                                                      canonOracle_sound p₀ ct₀ kt₀ rest S_rest
                                                        hSrest_len
                                                    have hacc : lvl.V.eval O_can
                                                        (pairPacket q (wn q.length)) = some true :=
                                                      ((hwn q.length).2 q rfl O_can hPV_can).1 hGq |>.1
                                                    obtain ⟨posC, hcert_can⟩ :=
                                                      evalCertTree_of_soundOracle p₀ ct₀ kt₀ rest
                                                        lvl.V S_rest (List.replicate rest.length [])
                                                        O_can (pairPacket q (wn q.length))
                                                        hSrest_len (by simp)
                                                        hws_rest hSnd_can
                                                    simp only [hacc, decide_true] at hcert_can
                                                    exact hn.2.1 ⟨wn q.length, posC, (hwn q.length).1,
                                                      hcert_can⟩
                                                  · simp only [hpos] at hn
                                                    cases huPos : unpackPairProof posSlot with
                                                    | none => rw [huPos] at hev hn; cases hev
                                                    | some pPos =>
                                                        rcases pPos with ⟨tag, posPay⟩
                                                        rw [huPos] at hev hn; dsimp only at hev hn
                                                        split_ifs at hev
                                                        cases huPP : unpackPairProof posPay with
                                                        | none => rw [huPP] at hev hn; cases hev
                                                        | some pPP =>
                                                            rcases pPP with ⟨posW, posCT⟩
                                                            rw [huPP] at hev hn; dsimp only at hev hn
                                                            cases huCT : unpackPairProof posCT with
                                                            | none => rw [huCT] at hev hn; cases hev
                                                            | some pCT =>
                                                                rcases pCT with ⟨posC, posT⟩
                                                                rw [huCT] at hev hn; dsimp only at hev hn
                                                                split_ifs at hev with hpwl
                                                                have hpwl' : posW.length ≤
                                                                    lvl.cw * (q.length + 1) ^ lvl.kw := by
                                                                  simpa [q, Lq] using hpwl
                                                                cases hs2 : subFn midΔS
                                                                    (pairPacket q posW) true
                                                                    posC posT with
                                                                | none => rw [hs2] at hev; cases hev
                                                                | some finΔS =>
                                                                    rw [hs2] at hev
                                                                    by_cases hweq : posW = wn q.length
                                                                    · right
                                                                      obtain ⟨_, h0_lift, _⟩ :=
                                                                        evalCertTreeQueries_mono_dS
                                                                          M lvl hsubMono S_lvl pkt
                                                                          expected rem
                                                                          (ansFwd ++ [false])
                                                                          (pairPacket (pairPacket q
                                                                            [false]) seenQB)
                                                                          tlCert tlTree
                                                                          (pairPacket posW curΔS_lvl)
                                                                          finΔS res hev
                                                                      have hin_p : wn q.length ∈
                                                                          decWordList
                                                                            (pairPacket posW curΔS_lvl) := by
                                                                        rw [decWordList_cons, hweq]
                                                                        exact List.mem_cons_self
                                                                      refine ⟨0, q.length,
                                                                        Nat.zero_lt_succ _, ?_,
                                                                        h0_lift _ hin_p, hwn_mem⟩
                                                                      simpa [towerQueryCaps] using hqbd
                                                                    · have hsub := ih lvl.V cBsub kBsub
                                                                        O_yes O_no wns' S_rest midΔS
                                                                        (pairPacket q posW) true posC
                                                                        posT finΔS hfam_rest
                                                                        hSrest_len (hmid_len.trans hlenR)
                                                                        hws_rest (pktLenBd posW hpwl')
                                                                        hs2 hn.2.1
                                                                      rcases hsub with
                                                                          ⟨O_sub, hPV_sub, hEv_sub⟩ |
                                                                          ⟨j, m, hj, hm, hin, hnotin⟩
                                                                      · exfalso
                                                                        have hrej :=
                                                                          ((hwn q.length).2 q rfl
                                                                            O_sub hPV_sub).1 hGq |>.2
                                                                            posW hpwl' hweq
                                                                        rw [hrej] at hEv_sub
                                                                        simp at hEv_sub
                                                                      · right
                                                                        obtain ⟨hfin_len, _⟩ :=
                                                                          hsubMono _ _ _ _ _ _ hs2
                                                                        obtain ⟨_, _, htl_lift⟩ :=
                                                                          evalCertTreeQueries_mono_dS
                                                                            M lvl hsubMono S_lvl pkt
                                                                            expected rem
                                                                            (ansFwd ++ [false])
                                                                            (pairPacket (pairPacket q
                                                                              [false]) seenQB)
                                                                            tlCert tlTree
                                                                            (pairPacket posW curΔS_lvl)
                                                                            finΔS res hev
                                                                        exact liftSub finΔS j m hj hm
                                                                          hin hnotin htl_lift
                                                                          (hfin_len.trans
                                                                            (hmid_len.trans hlenR))
                                              · have hprom' : ∀ q' b',
                                                    MemSeenQB q' b'
                                                      (pairPacket (pairPacket q [false]) seenQB) →
                                                    (G_yes q' = true → b' = true) ∧
                                                    (G_no q' = true → b' = false) := by
                                                  intro q' b' hm
                                                  rw [memSeenQB_cons] at hm
                                                  rcases hm with ⟨rfl, rfl⟩ | hm'
                                                  · exact ⟨fun hy' => False.elim (hGq hy'),
                                                      fun _ => rfl⟩
                                                  · exact hprom q' b' hm'
                                                split_ifs at hev with hpos
                                                · exact ihq (ansFwd ++ [false])
                                                    (pairPacket (pairPacket q [false]) seenQB)
                                                    tlCert tlTree curΔS_lvl midΔS (by omega)
                                                    (hmid_len.trans hlenR) (seenQBValid_cons hval)
                                                    hcons' hprom' (hstep_ans false) hev hn.2.2
                                                · cases huPos : unpackPairProof posSlot with
                                                  | none => rw [huPos] at hev; cases hev
                                                  | some pPos =>
                                                      rcases pPos with ⟨tag, posPay⟩
                                                      rw [huPos] at hev; dsimp only at hev
                                                      split_ifs at hev
                                                      cases huPP : unpackPairProof posPay with
                                                      | none => rw [huPP] at hev; cases hev
                                                      | some pPP =>
                                                          rcases pPP with ⟨posW, posCT⟩
                                                          rw [huPP] at hev; dsimp only at hev
                                                          cases huCT : unpackPairProof posCT with
                                                          | none => rw [huCT] at hev; cases hev
                                                          | some pCT =>
                                                              rcases pCT with ⟨posC, posT⟩
                                                              rw [huCT] at hev; dsimp only at hev
                                                              split_ifs at hev
                                                              cases hs2 : subFn midΔS
                                                                  (pairPacket q posW) true
                                                                  posC posT with
                                                              | none => rw [hs2] at hev; cases hev
                                                              | some finΔS =>
                                                                  rw [hs2] at hev
                                                                  obtain ⟨hfin_len, _⟩ :=
                                                                    hsubMono _ _ _ _ _ _ hs2
                                                                  exact ihq (ansFwd ++ [false])
                                                                    (pairPacket (pairPacket q [false])
                                                                      seenQB)
                                                                    tlCert tlTree
                                                                    (pairPacket posW curΔS_lvl) finΔS
                                                                    (by omega)
                                                                    (hfin_len.trans
                                                                      (hmid_len.trans hlenR))
                                                                    (seenQBValid_cons hval) hcons'
                                                                    hprom' (hstep_ans false) hev
                                                                    hn.2.2
                  exact hq Q [] [] cert tree dLvl dRest (le_refl _) hDrest_len seenQBValid_nil
                    (fun _ _ _ hm => False.elim (memSeenQB_nil hm))
                    (fun _ _ hm => False.elim (memSeenQB_nil hm))
                    (fun _ _ => by simp [bmOracleAnswers]) h hres

end LooseOptPLexMaxSound

end PNP.UniformOUHLooseOptPSound
