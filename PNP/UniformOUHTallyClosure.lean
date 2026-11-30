import PNP.UniformOUHTallyCollapse

/-!
# Uniform Clocked `BinaryMachine` Tally `NP` Closure and `OUH ⊆ P^{TALLY ∩ NP}` Collapse

This module continues `PNP.UniformOUHTallyCollapse`, proving Edward A. Hirsch's (`ECCC TR26-352`,
2026) tally `NP` closure lemma and the collapse of the language-oracle input-oblivious unambiguous
hierarchy:

1. **Lemma 2.7 (`lem_2_7_tally_NP_closure`):** For every tally language `T₁ ∈ TALLY ∩ NP` and
   tally language `U ∈ TALLY ∩ NP^{T₁}`, there exists a single tally language `T₀ ∈ TALLY ∩ NP`
   such that both `T₁ ∈ P^{T₀}` and `U ∈ P^{T₀}`.
2. **Theorem 4.1 (`thm_4_1_ouh_subset_p_tally_np`):** `OUH ⊆ P^{TALLY ∩ NP}`.
3. **Corollary 4.2 (`cor_4_2_ouh_subset_p_parallel_onp`):** `OUH ⊆ P_∥^{ONP}`.
-/

namespace PNP.UniformOUHTallyClosure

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

section TallyNPClosureAndOUHCollapse

/-- Census tally language for `T₁`: accepts `1^{pack2 m c}` iff `|{i < m : T₁(1^i) = true}| ≥ c`. -/
def censusTallyLang (T₁ : Word → Bool) (z : Word) : Bool :=
  let s := Nat.sqrt z.length
  let c := z.length - s * s
  decide (z = List.replicate z.length true) &&
    decide (c ≤ s) &&
    decide (c ≤ (List.range (s - c)).countP (fun i => T₁ (List.replicate i true)))

/-- Exact evaluation of `censusTallyLang` on `1^{pack2 m c}`. -/
theorem censusTallyLang_pack2 (T₁ : Word → Bool) (m c : Nat) :
    censusTallyLang T₁ (List.replicate (pack2 m c) true) =
      decide (c ≤ (List.range m).countP (fun i => T₁ (List.replicate i true))) := by
  obtain ⟨hsq, hsub⟩ := natSqrt_pack2 m c
  rw [hsq] at hsub
  simp only [censusTallyLang, List.length_replicate, hsq, hsub,
    show c ≤ m + c by omega, decide_true, Bool.true_and, show m + c - c = m by omega]

private lemma count_true_map_range (f : Nat → Bool) (m : Nat) :
    ((List.range m).map f).count true = (List.range m).countP f := by
  induction m with
  | zero => simp
  | succ k ih =>
      simp only [List.range_succ, List.map_append, List.count_append, List.countP_append, ih]
      cases h : f k <;> simp [h]

private lemma count_true_eq_countP_getD (tbl : List Bool) :
    tbl.count true = (List.range tbl.length).countP (fun k => tbl.getD k false) := by
  induction tbl using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
      simp only [List.length_append, List.length_singleton, List.range_succ,
        List.count_append, List.countP_append, List.countP_cons, List.countP_nil] at ih ⊢
      have hl_congr : (List.range l.length).countP (fun k => (l ++ [b]).getD k false) =
          (List.range l.length).countP (fun k => l.getD k false) := by
        refine List.countP_congr (fun k hk => ?_)
        have hk' : k < l.length := by simpa using hk
        simp [List.getD, List.getElem?_append_left hk']
      have hlast : (l ++ [b]).getD l.length false = b := by simp [List.getD]
      rw [hl_congr, hlast, ih]
      cases b <;> simp

private lemma sbUpd_self {k : Nat} (st : SBState k) (r : Fin k) (v : Word) :
    sbUpd st r v r = v := by
  simp

private lemma unpackPairProof_pairPacket (a b : Word) :
    unpackPairProof (pairPacket a b) = some (a, b) :=
  unpackPairProof_pairProof a b

private abbrev cenXN : Fin 37 := ⟨12, by omega⟩
private abbrev cenW : Fin 37 := ⟨13, by omega⟩
private abbrev cenMC : Fin 37 := ⟨14, by omega⟩
private abbrev cenTW : Fin 37 := ⟨15, by omega⟩
private abbrev cenM : Fin 37 := ⟨16, by omega⟩
private abbrev cenC : Fin 37 := ⟨17, by omega⟩
private abbrev cenOut : Fin 37 := ⟨18, by omega⟩
private abbrev cenTmp1 : Fin 37 := ⟨19, by omega⟩
private abbrev cenTmp2 : Fin 37 := ⟨20, by omega⟩
private abbrev cenFuel : Fin 37 := ⟨21, by omega⟩
private abbrev cenScr : Fin 37 := ⟨30, by omega⟩

private def censusBlock (p_chk : BinaryMachine.Program) (c_chk k_chk : Nat) : StackBlock 37 2 :=
  sbSeq2 (sbUnpackPairTotal 37 cenW cenMC cenTW cenScr)
    (sbSeq2 (sbUnpackPairTotal 37 cenMC cenM cenC cenScr)
      (sbSeq2 (sbCheckPack2Eq 37 cenM cenC cenXN cenOut cenTmp1 cenTmp2 cenScr)
        (sbSeq1 (sbPackPair 37 cenM cenC cenMC cenScr)
          (sbSeq1 (sbClear 37 cenM)
            (sbSeq1 (sbClear 37 cenC)
              (sbSeq1 (sbPackPair 37 cenMC cenTW cenW cenScr)
                (sbSeq1 (sbClear 37 cenMC)
                  (sbSeq1 (sbClear 37 cenTW)
                    (sbSeq1 (sbCopyWord 37 cenW cenFuel cenScr)
                      (sbSeq1 (.push cenFuel true)
                        (sbSeq3 (sbRunFuelBM p_chk c_chk k_chk 25 cenW cenFuel)
                          (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2)) (sbRet (0 : Fin 2)))))))))))
        (sbRet (0 : Fin 2)))
      (sbRet (0 : Fin 2)))
    (sbRet (0 : Fin 2))

/-- Decidable pair predicate checked by the `censusTallyLang` NP verifier. -/
private def censusVerPred (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat)
    (xN w : Word) : Bool :=
  match unpackPairProof w with
  | none => false
  | some (mc, tw) =>
      match unpackPairProof mc with
      | none => false
      | some (mW, cW) =>
          decide (pack2 mW.length cW.length = xN.length) &&
          tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw

private theorem censusVer_compile (p₁ p_chk : BinaryMachine.Program)
    (cw₁ kw₁ ct₁ kt₁ c_chk k_chk : Nat)
    (hp_chk : ∀ mc tw, BinaryMachine.evaluate p_chk (pairPacket mc tw)
      (bmClock c_chk k_chk (pairPacket mc tw)) = some (tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw)) :
    ∃ (pD : BinaryMachine.Program) (cd kd : Nat), ∀ xN w : Word,
      BinaryMachine.evaluate pD (pairPacket xN w) (bmClock cd kd (pairPacket xN w)) =
        some (censusVerPred p₁ cw₁ kw₁ ct₁ kt₁ xN w) := by
  obtain ⟨Cbm, Dbm, hBM⟩ := sb_runFuelBM_poly p_chk c_chk k_chk 25 cenW cenFuel
    (by decide) (by decide)
  let D_D := max Dbm 2 + 1
  let C_D := Cbm * 3 ^ Dbm + 500
  refine sbCompilePairDecider 22 (censusBlock p_chk c_chk k_chk)
    (censusVerPred p₁ cw₁ kw₁ ct₁ kt₁) C_D D_D (fun xN w => ?_)
  let Q := xN.length + w.length + 2
  have hQ2 : 2 ≤ Q := by omega
  have hQ2_pow : Q ^ 2 ≤ Q ^ D_D := Nat.pow_le_pow_right (by omega) (by dsimp [D_D]; omega)
  have hQ_bm : Q ^ Dbm ≤ Q ^ D_D := Nat.pow_le_pow_right (by omega) (by dsimp [D_D]; omega)
  have hQ_1 : Q ≤ Q ^ D_D := Nat.le_self_pow (by dsimp [D_D]; omega) Q
  have hQ_sq : Q ≤ Q ^ 2 := by
    have := Nat.mul_le_mul_right Q hQ2
    simpa [Nat.pow_two] using le_trans (by omega : Q ≤ 2 * Q) this
  have hQ500 : 500 * Q ≤ C_D * Q ^ D_D :=
    calc 500 * Q ≤ 500 * Q ^ D_D := Nat.mul_le_mul_left 500 hQ_1
      _ ≤ C_D * Q ^ D_D := Nat.mul_le_mul_right _ (by dsimp [C_D]; omega)
  have hQ2_500 : 500 * Q ^ 2 ≤ C_D * Q ^ D_D :=
    calc 500 * Q ^ 2 ≤ 500 * Q ^ D_D := Nat.mul_le_mul_left 500 hQ2_pow
      _ ≤ C_D * Q ^ D_D := Nat.mul_le_mul_right _ (by dsimp [C_D]; omega)
  let st0 : SBState 37 := fun i : Fin 37 => if i.val = 12 then xN else if i.val = 13 then w else []
  obtain ⟨s1, eu1, hu1_s, hu1_n⟩ := sb_unpackPairTotal (k := 37) (pkt := cenW) (rU := cenMC)
    (rV := cenTW) (rScr := cenScr) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) st0 (by simp [st0]) (by simp [st0]) (by simp [st0])
  dsimp only [censusBlock]
  cases hup1 : unpackPairProof w with
  | none =>
      have hst0_W : st0 cenW = w := by simp [st0]
      rw [hst0_W, hup1] at eu1 hu1_n
      have hpred : censusVerPred p₁ cw₁ kw₁ ct₁ kt₁ xN w = false := by simp [censusVerPred, hup1]
      rw [hpred]
      refine ⟨s1, sb_weaken (sb_seq2_1 eu1 (sb_ret (0 : Fin 2) s1)) ?_⟩
      have h1 : 20 * w.length + 30 + 1 ≤ 500 * Q := by dsimp [Q]; omega
      exact le_trans h1 hQ500
  | some pr1 =>
      rcases pr1 with ⟨mc, tw⟩
      have hst0_W : st0 cenW = w := by simp [st0]
      rw [hst0_W, hup1] at eu1 hu1_s
      have hs1_eq := hu1_s mc tw rfl
      have hlen1 := unpackPairProof_len_le' hup1
      have hs1_MC : s1 cenMC = mc := by
        rw [hs1_eq, sbUpd_val_ne _ _ (by decide), sbUpd_self]
      have hs1_M : s1 cenM = [] := by
        rw [hs1_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]; simp [st0]
      have hs1_C : s1 cenC = [] := by
        rw [hs1_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]; simp [st0]
      have hs1_Scr : s1 cenScr = [] := by
        rw [hs1_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]; simp [st0]
      obtain ⟨s2, eu2, hu2_s, hu2_n⟩ := sb_unpackPairTotal (k := 37) (pkt := cenMC) (rU := cenM)
        (rV := cenC) (rScr := cenScr) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) s1 hs1_M hs1_C hs1_Scr
      cases hup2 : unpackPairProof mc with
      | none =>
          rw [hs1_MC, hup2] at eu2 hu2_n
          have hpred : censusVerPred p₁ cw₁ kw₁ ct₁ kt₁ xN w = false := by
            simp [censusVerPred, hup1, hup2]
          rw [hpred]
          refine ⟨s2, sb_weaken (sb_seq2_0 eu1 (sb_seq2_1 eu2 (sb_ret (0 : Fin 2) s2))) ?_⟩
          have h1 : (20 * w.length + 30) + ((20 * mc.length + 30) + 1) ≤ 500 * Q := by
            dsimp [Q]; omega
          exact le_trans h1 hQ500
      | some pr2 =>
          rcases pr2 with ⟨mW, cW⟩
          rw [hs1_MC, hup2] at eu2 hu2_s
          have hs2_eq := hu2_s mW cW rfl
          have hlen2 := unpackPairProof_len_le' hup2
          have hs2_all : ∀ r : Fin 37, r.val ≠ 12 → r.val ≠ 15 → r.val ≠ 16 → r.val ≠ 17 →
              s2 r = [] := by
            intro r h12 h15 h16 h17
            rw [hs2_eq, sbUpd_val_ne _ _ h17, sbUpd_val_ne _ _ h16]
            by_cases h14 : r.val = 14
            · simp [sbUpd_val, h14]
            · rw [sbUpd_val_ne _ _ h14, hs1_eq, sbUpd_val_ne _ _ h15, sbUpd_val_ne _ _ h14]
              by_cases h13 : r.val = 13
              · simp [sbUpd_val, h13]
              · rw [sbUpd_val_ne _ _ h13]
                simp [st0, h12, h13]
          have e_pk := sb_checkPack2Eq (k := 37) (rM := cenM) (rC := cenC) (rN := cenXN)
            (rOut := cenOut) (rTmp1 := cenTmp1) (rTmp2 := cenTmp2) (rScr := cenScr) (by decide) s2
            (hs2_all cenOut (by decide) (by decide) (by decide) (by decide))
            (hs2_all cenTmp1 (by decide) (by decide) (by decide) (by decide))
            (hs2_all cenTmp2 (by decide) (by decide) (by decide) (by decide))
            (hs2_all cenScr (by decide) (by decide) (by decide) (by decide))
          have hs2_M : s2 cenM = mW := by
            rw [hs2_eq, sbUpd_val_ne _ _ (by decide), sbUpd_self]
          have hs2_C : s2 cenC = cW := by rw [hs2_eq, sbUpd_self]
          have hs2_XN : s2 cenXN = xN := by
            rw [hs2_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hs1_eq, sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; simp [st0]
          have hs2_TW : s2 cenTW = tw := by
            rw [hs2_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hs1_eq, sbUpd_self]
          rw [hs2_M, hs2_C, hs2_XN] at e_pk
          let s3 := sbUpd s2 cenXN []
          have hpk_step : 45 * (mW.length + cW.length + xN.length + 2) ^ 2 ≤ 45 * Q ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [Q]; omega) 2)
          by_cases hpk : pack2 mW.length cW.length = xN.length
          · simp only [hpk, decide_true, ↓reduceIte] at e_pk
            have hs3_Scr : s3 cenScr = [] := by
              dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide)]
              exact hs2_all cenScr (by decide) (by decide) (by decide) (by decide)
            have hs3_MC : s3 cenMC = [] := by
              dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide)]
              exact hs2_all cenMC (by decide) (by decide) (by decide) (by decide)
            have e_p1 := sb_packPair (k := 37) (u := cenM) (r_v := cenC) (out := cenMC)
              (scr := cenScr) (by decide) (by decide) (by decide) (by decide) (by decide) s3 hs3_Scr
            let s4 := sbUpd s3 cenMC (pairProof (s3 cenM) (s3 cenC) ++ s3 cenMC)
            have h3M : s3 cenM = mW := by dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), hs2_M]
            have h3C : s3 cenC = cW := by dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), hs2_C]
            have hs4_MC : s4 cenMC = mc := by
              have hmc_eq : mc = pairProof mW cW := unpackPairProof_eq_pair' hup2
              dsimp [s4]; rw [sbUpd_self, h3M, h3C, hs3_MC, ← hmc_eq, List.append_nil]
            have e_cm := sb_clear cenM s4
            let s5 := sbUpd s4 cenM []
            have e_cc := sb_clear cenC s5
            let s6 := sbUpd s5 cenC []
            have hs6_W : s6 cenW = [] := by
              dsimp [s6, s5, s4, s3]
              rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
              exact hs2_all cenW (by decide) (by decide) (by decide) (by decide)
            have hs6_Scr : s6 cenScr = [] := by
              dsimp [s6, s5, s4, s3]
              rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
              exact hs2_all cenScr (by decide) (by decide) (by decide) (by decide)
            have e_p2 := sb_packPair (k := 37) (u := cenMC) (r_v := cenTW) (out := cenW)
              (scr := cenScr) (by decide) (by decide) (by decide) (by decide) (by decide) s6 hs6_Scr
            let s7 := sbUpd s6 cenW (pairProof (s6 cenMC) (s6 cenTW) ++ s6 cenW)
            have h6MC : s6 cenMC = mc := by
              dsimp [s6, s5]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs4_MC]
            have h6TW : s6 cenTW = tw := by
              dsimp [s6, s5, s4, s3]
              rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs2_TW]
            have hs7_W : s7 cenW = w := by
              have hw_eq : w = pairProof mc tw := unpackPairProof_eq_pair' hup1
              dsimp [s7]; rw [sbUpd_self, h6MC, h6TW, hs6_W, ← hw_eq, List.append_nil]
            have e_cmc := sb_clear cenMC s7
            let s8 := sbUpd s7 cenMC []
            have e_ctw := sb_clear cenTW s8
            let s9 := sbUpd s8 cenTW []
            have hs9_Scr : s9 cenScr = [] := by
              dsimp [s9, s8, s7]
              rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), hs6_Scr]
            have e_cp := sb_copyWord (k := 37) (src := cenW) (dst := cenFuel) (scr := cenScr)
              (by decide) (by decide) (by decide) s9 hs9_Scr
            let s10 := sbUpd s9 cenFuel (s9 cenW ++ s9 cenFuel)
            have e_pf := sb_push cenFuel true s10
            let s11 := sbUpd s10 cenFuel (true :: s10 cenFuel)
            have h9W : s9 cenW = w := by
              dsimp [s9, s8]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs7_W]
            have h9F : s9 cenFuel = [] := by
              dsimp [s9, s8, s7, s6, s5, s4, s3]
              rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide)]
              exact hs2_all cenFuel (by decide) (by decide) (by decide) (by decide)
            have hs11_W : s11 cenW = w := by
              dsimp [s11, s10]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), h9W]
            have hs11_Fuel : s11 cenFuel = true :: w := by
              dsimp [s11, s10]; rw [sbUpd_self, sbUpd_self, h9W, h9F, List.append_nil]
            have ebm := hBM s11 (fun r hr => by
              have hr12 : r.val ≠ 12 := by omega
              have hr13 : r.val ≠ 13 := by omega
              have hr14 : r.val ≠ 14 := by omega
              have hr15 : r.val ≠ 15 := by omega
              have hr16 : r.val ≠ 16 := by omega
              have hr17 : r.val ≠ 17 := by omega
              have hr21 : r.val ≠ 21 := by omega
              dsimp [s11, s10, s9, s8, s7, s6, s5, s4, s3]
              rw [sbUpd_val_ne _ _ hr21, sbUpd_val_ne _ _ hr21, sbUpd_val_ne _ _ hr15,
                sbUpd_val_ne _ _ hr14, sbUpd_val_ne _ _ hr13, sbUpd_val_ne _ _ hr17,
                sbUpd_val_ne _ _ hr16, sbUpd_val_ne _ _ hr14, sbUpd_val_ne _ _ hr12]
              exact hs2_all r hr12 hr15 hr16 hr17)
            have hchk_eval := hp_chk mc tw
            have hw_eq : w = pairPacket mc tw := by
              change w = pairProof mc tw; exact unpackPairProof_eq_pair' hup1
            rw [← hw_eq] at hchk_eval
            change BinaryMachine.evaluate p_chk w (c_chk * (w.length + 2) ^ k_chk) =
              some (tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw) at hchk_eval
            rw [hs11_W, hs11_Fuel, List.length_cons] at ebm
            rw [show w.length + 1 + 1 = w.length + 2 by omega, hchk_eval] at ebm
            have hbm_bd : Cbm * (w.length + (w.length + 1) + 2) ^ Dbm ≤
                Cbm * 3 ^ Dbm * Q ^ D_D := by
              have h1 : w.length + (w.length + 1) + 2 ≤ 3 * Q := by dsimp [Q]; omega
              have h2 := Nat.mul_le_mul_left Cbm (Nat.pow_le_pow_left h1 Dbm)
              rw [Nat.mul_pow] at h2
              calc Cbm * (w.length + (w.length + 1) + 2) ^ Dbm
                  ≤ Cbm * (3 ^ Dbm * Q ^ Dbm) := h2
                _ ≤ Cbm * (3 ^ Dbm * Q ^ D_D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ_bm)
                _ = Cbm * 3 ^ Dbm * Q ^ D_D := (Nat.mul_assoc _ _ _).symm
            have hpred : censusVerPred p₁ cw₁ kw₁ ct₁ kt₁ xN w =
                tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw := by
              simp [censusVerPred, hup1, hup2, hpk]
            rw [hpred]
            have h4M : s4 cenM = mW := by dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), h3M]
            have h5C : s5 cenC = cW := by
              dsimp [s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), h3C]
            have h7MC : s7 cenMC = mc := by dsimp [s7]; rw [sbUpd_val_ne _ _ (by decide), h6MC]
            have h8TW : s8 cenTW = tw := by
              dsimp [s8, s7]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), h6TW]
            have htot : (20 * w.length + 30) + ((20 * mc.length + 30) +
                (45 * (mW.length + cW.length + xN.length + 2) ^ 2 +
                  ((14 * (s3 cenM).length + 7 * (s3 cenC).length + 20) +
                    ((2 * (s4 cenM).length + 2) + ((2 * (s5 cenC).length + 2) +
                      ((14 * (s6 cenMC).length + 7 * (s6 cenTW).length + 20) +
                        ((2 * (s7 cenMC).length + 2) + ((2 * (s8 cenTW).length + 2) +
                          ((7 * (s9 cenW).length + 5) + (1 +
                            (Cbm * (w.length + (w.length + 1) + 2) ^ Dbm + 1))))))))))) ≤
                C_D * Q ^ D_D := by
              rw [h3M, h3C, h4M, h5C, h6MC, h6TW, h7MC, h8TW, h9W]
              have hlin : (20 * w.length + 30) + (20 * mc.length + 30) +
                  (14 * mW.length + 7 * cW.length + 20) + (2 * mW.length + 2) +
                  (2 * cW.length + 2) + (14 * mc.length + 7 * tw.length + 20) +
                  (2 * mc.length + 2) + (2 * tw.length + 2) + (7 * w.length + 5) + 2 ≤
                  400 * Q := by dsimp [Q]; omega
              calc (20 * w.length + 30) + ((20 * mc.length + 30) +
                    (45 * (mW.length + cW.length + xN.length + 2) ^ 2 +
                      ((14 * mW.length + 7 * cW.length + 20) +
                        ((2 * mW.length + 2) + ((2 * cW.length + 2) +
                          ((14 * mc.length + 7 * tw.length + 20) +
                            ((2 * mc.length + 2) + ((2 * tw.length + 2) +
                              ((7 * w.length + 5) + (1 +
                                (Cbm * (w.length + (w.length + 1) + 2) ^ Dbm + 1)))))))))))
                  ≤ 400 * Q + 45 * Q ^ 2 + Cbm * 3 ^ Dbm * Q ^ D_D := by omega
                _ ≤ 400 * Q ^ D_D + 45 * Q ^ D_D + Cbm * 3 ^ Dbm * Q ^ D_D :=
                    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 400 hQ_1)
                      (Nat.mul_le_mul_left 45 hQ2_pow)) le_rfl
                _ = (Cbm * 3 ^ Dbm + 445) * Q ^ D_D := by ring
                _ ≤ C_D * Q ^ D_D := Nat.mul_le_mul_right _ (by dsimp [C_D]; omega)
            refine ⟨s11, sb_weaken ?_ htot⟩
            cases ht : tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw with
            | false =>
                simp only [ht, Bool.false_eq_true, ↓reduceIte] at ebm ⊢
                exact sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 e_pk (sb_seq1 e_p1
                  (sb_seq1 e_cm (sb_seq1 e_cc (sb_seq1 e_p2 (sb_seq1 e_cmc
                    (sb_seq1 e_ctw (sb_seq1 e_cp (sb_seq1 e_pf
                      (sb_seq3_1 ebm (sb_ret (0 : Fin 2) s11))))))))))))
            | true =>
                simp only [ht, ↓reduceIte] at ebm ⊢
                exact sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 e_pk (sb_seq1 e_p1
                  (sb_seq1 e_cm (sb_seq1 e_cc (sb_seq1 e_p2 (sb_seq1 e_cmc
                    (sb_seq1 e_ctw (sb_seq1 e_cp (sb_seq1 e_pf
                      (sb_seq3_0 ebm (sb_ret (1 : Fin 2) s11))))))))))))
          · simp only [hpk, decide_false] at e_pk
            have hpred : censusVerPred p₁ cw₁ kw₁ ct₁ kt₁ xN w = false := by
              simp [censusVerPred, hup1, hup2, hpk]
            rw [hpred]
            refine ⟨s3, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_1 e_pk
              (sb_ret (0 : Fin 2) s3)))) ?_⟩
            have hlin : (20 * w.length + 30) + ((20 * mc.length + 30) + 1) ≤ 200 * Q := by
              dsimp [Q]; omega
            calc (20 * w.length + 30) + ((20 * mc.length + 30) +
                  (45 * (mW.length + cW.length + xN.length + 2) ^ 2 + 1))
                ≤ 200 * Q + 45 * Q ^ 2 := by omega
              _ ≤ 200 * Q ^ 2 + 45 * Q ^ 2 := Nat.add_le_add (Nat.mul_le_mul_left 200 hQ_sq) le_rfl
              _ ≤ 500 * Q ^ 2 := by omega
              _ ≤ C_D * Q ^ D_D := hQ2_500

/-- `censusTallyLang T₁` lies in `InBM_Tally_NP` whenever `T₁` does (Hirsch `TR26-352` Lemma 2.7). -/
theorem censusTally_inBM_Tally_NP {T₁ : Word → Bool} (hT₁ : InBM_Tally_NP T₁) :
    InBM_Tally_NP (censusTallyLang T₁) := by
  have hD_tally : InBM_Tally (censusTallyLang T₁) := by
    intro z hz
    simp only [censusTallyLang, Bool.and_eq_true, decide_eq_true_eq] at hz
    exact ⟨z.length, hz.1.1⟩
  refine ⟨hD_tally, ?_⟩
  rcases hT₁ with ⟨hT₁_tally, p₁, cw₁, kw₁, ct₁, kt₁, hp₁⟩
  obtain ⟨p_chk, c_chk, k_chk, hp_chk⟩ := buildVerifyTallyProg p₁ cw₁ kw₁ ct₁ kt₁
  obtain ⟨pD, cd, kd, hpD⟩ := censusVer_compile p₁ p_chk cw₁ kw₁ ct₁ kt₁ c_chk k_chk hp_chk
  let cwD := 8 * cw₁ + 16
  let kwD := kw₁ + 2
  refine inNP_tally_of_pairVerifier hD_tally pD cwD kwD cd kd (fun N => ?_)
  constructor
  · intro hDN
    simp only [censusTallyLang, List.length_replicate, decide_true, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq] at hDN
    let s := Nat.sqrt N
    let c := N - s * s
    let m := s - c
    have hcs : c ≤ s := hDN.1
    have hcnt : c ≤ (List.range m).countP (fun i => T₁ (List.replicate i true)) := hDN.2
    have hN_pk : pack2 m c = N := by
      have hsq_le : s * s ≤ N := Nat.sqrt_le N
      dsimp [pack2, m, c]
      have h1 : s - c + c = s := Nat.sub_add_cancel hcs
      rw [h1]; omega
    have hm_le : m ≤ N := le_trans (pack2_le_left m c) (le_of_eq hN_pk)
    let tbl := (List.range m).map (fun i => T₁ (List.replicate i true))
    have htbl_len : tbl.length = m := by simp [tbl]
    let W := cw₁ * (N + 1) ^ kw₁
    have hw_each : ∀ j : Nat, j < tbl.length → tbl[j]? = some true →
        ∃ w : Word, w.length = cw₁ * (0 + j + 1) ^ kw₁ ∧ w.length ≤ W ∧
          BinaryMachine.evaluate p₁ (List.replicate (0 + j) true ++ w)
            (ct₁ * (0 + j + 1) ^ kt₁) = some true := by
      intro j hj hbit
      have hj_m : j < m := by simpa [tbl] using hj
      have hT1j : T₁ (List.replicate j true) = true := by
        simpa [tbl, List.getElem?_map, hj_m] using hbit
      obtain ⟨wj, hwj_eq, hwj_ev⟩ := (hp₁ (List.replicate j true)).mp hT1j
      simp only [List.length_replicate] at hwj_eq hwj_ev
      simp only [Nat.zero_add]
      have hwj_W : wj.length ≤ W := by
        rw [hwj_eq]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      exact ⟨wj, hwj_eq, hwj_W, hwj_ev⟩
    obtain ⟨ws, hws_len, hws_ck⟩ := checkTallyCert_complete p₁ cw₁ kw₁ ct₁ kt₁ 0 W tbl hw_each
    let mc := pairPacket (List.replicate m true) (List.replicate c true)
    let tw := pairPacket tbl ws
    let w := pairPacket mc tw
    have htbl_cnt : tbl.count true = (List.range m).countP (fun i => T₁ (List.replicate i true)) :=
      count_true_map_range (fun i => T₁ (List.replicate i true)) m
    have hw_bd : w.length ≤ cwD * (N + 1) ^ kwD := by
      have hmc_len : mc.length = 2 * m + c + 1 := by
        dsimp [mc]; rw [pairPacket_length]; simp
      have hmc_le : mc.length ≤ 3 * (N + 1) := by omega
      have h1N : 1 ≤ (N + 1) ^ kw₁ := Nat.one_le_pow _ _ (by omega)
      have hws_cnt : tbl.count true ≤ N := by
        rw [htbl_cnt]
        exact le_trans List.countP_le_length (by simpa using hm_le)
      have hws_bd : ws.length ≤ N * (2 * W + 1) :=
        le_trans hws_len (Nat.mul_le_mul hws_cnt le_rfl)
      have hNW : N * (2 * W + 1) ≤ (2 * cw₁ + 1) * (N + 1) ^ (kw₁ + 1) := by
        have : 2 * W + 1 ≤ (2 * cw₁ + 1) * (N + 1) ^ kw₁ := by dsimp [W]; nlinarith
        have hN1 : N ≤ N + 1 := by omega
        calc N * (2 * W + 1) ≤ (N + 1) * ((2 * cw₁ + 1) * (N + 1) ^ kw₁) := Nat.mul_le_mul hN1 this
          _ = (2 * cw₁ + 1) * (N + 1) ^ (kw₁ + 1) := by rw [Nat.pow_succ']; ring
      have htw_le : tw.length ≤ (2 * cw₁ + 4) * (N + 1) ^ (kw₁ + 1) := by
        dsimp [tw]; rw [pairPacket_length, htbl_len]
        have hm1 : 2 * m + 1 ≤ 3 * (N + 1) ^ (kw₁ + 1) := by
          have : N + 1 ≤ (N + 1) ^ (kw₁ + 1) := Nat.le_self_pow (by omega) _
          omega
        calc 2 * m + ws.length + 1
            ≤ 3 * (N + 1) ^ (kw₁ + 1) + (2 * cw₁ + 1) * (N + 1) ^ (kw₁ + 1) := by omega
          _ = (2 * cw₁ + 4) * (N + 1) ^ (kw₁ + 1) := by ring
      dsimp [w]; rw [pairPacket_length]
      have hmc_p : 2 * mc.length + 1 ≤ (6 * cw₁ + 12) * (N + 1) ^ kwD := by
        have h1 : N + 1 ≤ (N + 1) ^ kwD := Nat.le_self_pow (by dsimp [kwD]; omega) _
        have h2 : 2 * mc.length + 1 ≤ 7 * (N + 1) := by omega
        calc 2 * mc.length + 1 ≤ 7 * (N + 1) := h2
          _ ≤ 7 * (N + 1) ^ kwD := Nat.mul_le_mul_left 7 h1
          _ ≤ (6 * cw₁ + 12) * (N + 1) ^ kwD := Nat.mul_le_mul_right _ (by omega)
      have htw_p : tw.length ≤ (2 * cw₁ + 4) * (N + 1) ^ kwD := by
        have h1 : (N + 1) ^ (kw₁ + 1) ≤ (N + 1) ^ kwD :=
          Nat.pow_le_pow_right (by omega) (by dsimp [kwD]; omega)
        calc tw.length ≤ (2 * cw₁ + 4) * (N + 1) ^ (kw₁ + 1) := htw_le
          _ ≤ (2 * cw₁ + 4) * (N + 1) ^ kwD := Nat.mul_le_mul_left _ h1
      calc 2 * mc.length + tw.length + 1
          ≤ (6 * cw₁ + 12) * (N + 1) ^ kwD + (2 * cw₁ + 4) * (N + 1) ^ kwD := by omega
        _ = cwD * (N + 1) ^ kwD := by dsimp [cwD]; ring
    refine ⟨w, hw_bd, ?_⟩
    rw [hpD (List.replicate N true) w]
    dsimp only [censusVerPred, w, mc, tw]
    rw [unpackPairProof_pairPacket]
    dsimp only
    rw [unpackPairProof_pairPacket]
    dsimp only
    simp only [List.length_replicate, hN_pk, decide_true, tallyCertPred,
      unpackPairProof_pairPacket, htbl_len, htbl_cnt, hcnt, hws_ck, Bool.and_self]
  · rintro ⟨w, _, hev⟩
    rw [hpD (List.replicate N true) w] at hev
    simp only [censusVerPred, Option.some.injEq] at hev
    cases hup1 : unpackPairProof w with
    | none => simp [hup1] at hev
    | some pr1 =>
        rcases pr1 with ⟨mc, tw⟩
        simp only [hup1] at hev
        cases hup2 : unpackPairProof mc with
        | none => simp [hup2] at hev
        | some pr2 =>
            rcases pr2 with ⟨mW, cW⟩
            simp only [hup2, Bool.and_eq_true, decide_eq_true_eq, List.length_replicate] at hev
            rcases hev with ⟨hpk, htpred⟩
            simp only [tallyCertPred, hup2] at htpred
            cases hup3 : unpackPairProof tw with
            | none => simp [hup3] at htpred
            | some pr3 =>
                rcases pr3 with ⟨tbl, ws⟩
                simp only [hup3, Bool.and_eq_true, decide_eq_true_eq] at htpred
                rcases htpred with ⟨⟨htbl_len, hc_le⟩, hck⟩
                have hsnd := checkTallyCert_sound p₁ cw₁ kw₁ ct₁ kt₁ 0 tbl ws hck
                have hsub : ∀ i : Nat, i < mW.length →
                    (fun k => tbl.getD k false) i = true → T₁ (List.replicate i true) = true := by
                  intro i hi hget
                  have hi_t : i < tbl.length := by omega
                  have hsome : tbl[i]? = some true := by
                    simpa [List.getD, List.getElem?_eq_getElem hi_t] using hget
                  obtain ⟨wi, hwi_len, hwi_ev⟩ := hsnd i hi_t hsome
                  simp only [Nat.zero_add] at hwi_len hwi_ev
                  exact (hp₁ (List.replicate i true)).mpr
                    ⟨wi, by simpa using hwi_len, by simpa using hwi_ev⟩
                have hcnt_tbl : tbl.count true = (List.range mW.length).countP (fun k => tbl.getD k false) := by
                  rw [← htbl_len]
                  exact count_true_eq_countP_getD tbl
                have hle_cnt : cW.length ≤ (List.range mW.length).countP (fun i => T₁ (List.replicate i true)) :=
                  le_trans (by simpa [hcnt_tbl] using hc_le) (countP_range_le mW.length hsub)
                rw [← hpk, censusTallyLang_pack2]
                simp [hle_cnt]

open Classical in
/-- Tally language encoding certified query-simulation acceptance of an oracle machine `M` on
unary inputs `1^{pack2 n c}` with query horizon `CQ * (n + 1) ^ KQ` (Hirsch `TR26-352`
Lemma 2.7). -/
noncomputable def evalCertTallyLang (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat)
    (M : ClockedOracleMachine) (cw kw CQ KQ : Nat) (z : Word) : Bool :=
  let s := Nat.sqrt z.length
  let c := z.length - s * s
  let n := s - c
  decide (z = List.replicate z.length true) &&
    decide (c ≤ s) &&
    decide (∃ (v tbl ws : Word),
      v.length ≤ cw * (n + 1) ^ kw ∧
      tbl.length = CQ * (n + 1) ^ KQ ∧
      c ≤ tbl.count true ∧
      checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ 0 tbl ws = true ∧
      M.eval (fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false)
        (pairPacket (List.replicate n true) v) = some true)

open Classical in
/-- Exact evaluation of `evalCertTallyLang` on `1^{pack2 n c}`. -/
theorem evalCertTallyLang_pack2 (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat)
    (M : ClockedOracleMachine) (cw kw CQ KQ n c : Nat) :
    evalCertTallyLang p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ (List.replicate (pack2 n c) true) =
      decide (∃ (v tbl ws : Word),
        v.length ≤ cw * (n + 1) ^ kw ∧
        tbl.length = CQ * (n + 1) ^ KQ ∧
        c ≤ tbl.count true ∧
        checkTallyCert p₁ cw₁ kw₁ ct₁ kt₁ 0 tbl ws = true ∧
        M.eval (fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false)
          (pairPacket (List.replicate n true) v) = some true) := by
  obtain ⟨hsq, hsub⟩ := natSqrt_pack2 n c
  rw [hsq] at hsub
  simp only [evalCertTallyLang, List.length_replicate, hsq, hsub,
    show c ≤ n + c by omega, decide_true, Bool.true_and, show n + c - c = n by omega]

private abbrev evX : Fin 40 := ⟨12, by omega⟩
private abbrev evW : Fin 40 := ⟨13, by omega⟩
private abbrev evFuel : Fin 40 := ⟨21, by omega⟩
private abbrev evTbl : Fin 40 := ⟨24, by omega⟩
private abbrev evN : Fin 40 := ⟨25, by omega⟩
private abbrev evC : Fin 40 := ⟨26, by omega⟩
private abbrev evV : Fin 40 := ⟨27, by omega⟩
private abbrev evTW : Fin 40 := ⟨28, by omega⟩
private abbrev evNCV : Fin 40 := ⟨29, by omega⟩
private abbrev evMC : Fin 40 := ⟨30, by omega⟩
private abbrev evQ : Fin 40 := ⟨31, by omega⟩
private abbrev evOut1 : Fin 40 := ⟨32, by omega⟩
private abbrev evOut2 : Fin 40 := ⟨33, by omega⟩
private abbrev evBase : Fin 40 := ⟨34, by omega⟩
private abbrev evPow : Fin 40 := ⟨35, by omega⟩
private abbrev evScr1 : Fin 40 := ⟨36, by omega⟩
private abbrev evScr2 : Fin 40 := ⟨37, by omega⟩
private abbrev evWS : Fin 40 := ⟨38, by omega⟩

private def evalCertVerPred (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat)
    (M : ClockedOracleMachine) (cw kw CQ KQ : Nat) (xN w : Word) : Bool :=
  match unpackPairProof w with
  | none => false
  | some (ncv, tw) =>
      match unpackPairProof ncv with
      | none => false
      | some (mc, v) =>
          match unpackPairProof mc with
          | none => false
          | some (nW, cW) =>
              decide (pack2 nW.length cW.length = xN.length) &&
              decide (nW = List.replicate nW.length true) &&
              decide (v.length ≤ cw * (nW.length + 1) ^ kw) &&
              tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁
                (pairPacket (List.replicate (CQ * (nW.length + 1) ^ KQ) true) cW) tw &&
              match unpackPairProof tw with
              | none => false
              | some (tbl, _) =>
                  decide (M.eval
                    (fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false)
                    (pairPacket nW v) = some true)

private def evMidState (nW cW v tw : Word) : SBState 40 :=
  fun r : Fin 40 =>
    if r.val = 25 then nW else if r.val = 26 then cW else if r.val = 27 then v else
      if r.val = 28 then tw else []

private def evalCertPrefix (cw kw : Nat) : StackBlock 40 2 :=
  sbSeq2 (sbUnpackPairTotal 40 evW evNCV evTW evScr1)
    (sbSeq2 (sbUnpackPairTotal 40 evNCV evMC evV evScr1)
      (sbSeq2 (sbUnpackPairTotal 40 evMC evN evC evScr1)
        (sbSeq2 (sbCheckPack2Eq 40 evN evC evX evOut1 evOut2 evBase evScr1)
          (sbSeq1 (sbCopyWord 40 evN evOut1 evScr1)
            (sbSeq2 (sbAllTrueDestr 40 evOut1 evOut2)
              (sbCheckPolyLen true 40 cw kw evN evV evOut1 evOut2 evBase evPow evScr1 evScr2)
              (sbRet (1 : Fin 2))))
          (sbRet (1 : Fin 2)))
        (sbRet (1 : Fin 2)))
      (sbRet (1 : Fin 2)))
    (sbRet (1 : Fin 2))

private def evalCertCertPhase (p_chk : BinaryMachine.Program) (c_chk k_chk CQ KQ : Nat) :
    StackBlock 40 2 :=
  sbSeq1 (sbPolyP 40 CQ KQ 1 evN evQ evBase evPow evScr1 evScr2)
    (sbSeq1 (sbPackPair 40 evQ evC evMC evScr1)
      (sbSeq1 (sbPackPair 40 evMC evTW evW evScr1)
        (sbSeq1 (sbCopyWord 40 evW evFuel evScr1)
          (sbSeq1 (.push evFuel true)
            (sbSeq3 (sbRunFuelBM p_chk c_chk k_chk 28 evW evFuel)
              (sbSeq1 (sbClear 40 evW)
                (sbSeq1 (sbClear 40 evFuel)
                  (sbSeq1 (sbClear 40 evMC)
                    (sbSeq1 (sbClear 40 evQ)
                      (sbSeq1 (sbClear 40 evC) (sbRet (0 : Fin 2)))))))
              (sbRet (1 : Fin 2))
              (sbRet (1 : Fin 2)))))))

private def evalCertEvalPhase (M : ClockedOracleMachine) : StackBlock 40 2 :=
  sbSeq2 (sbUnpackPairTotal 40 evTW evTbl evWS evScr1)
    (sbSeq1 (sbClear 40 evWS)
      (sbSeq1 (sbPackPair 40 evN evV evX evScr1)
        (sbSeq1 (sbClear 40 evN)
          (sbSeq1 (sbClear 40 evV)
            (sbSeq2 (sbEvalOracle M 15 (sbTallyLookup 15))
              (sbRet (0 : Fin 2)) (sbRet (1 : Fin 2)))))))
    (sbRet (1 : Fin 2))

private def evalCertSuffix (p_chk : BinaryMachine.Program) (c_chk k_chk : Nat)
    (M : ClockedOracleMachine) (CQ KQ : Nat) : StackBlock 40 2 :=
  sbSeq2 (evalCertCertPhase p_chk c_chk k_chk CQ KQ)
    (evalCertEvalPhase M)
    (sbRet (1 : Fin 2))

private theorem evalCertPrefix_spec (cw kw : Nat) :
    ∃ C D : Nat, ∀ xN w : Word,
      let st0 : SBState 40 := fun r => if r.val = 12 then xN else if r.val = 13 then w else []
      match unpackPairProof w with
      | some (ncv, tw) =>
          match unpackPairProof ncv with
          | some (mc, v) =>
              match unpackPairProof mc with
              | some (nW, cW) =>
                  if pack2 nW.length cW.length = xN.length ∧
                      nW = List.replicate nW.length true ∧
                      v.length ≤ cw * (nW.length + 1) ^ kw then
                    SB (evalCertPrefix cw kw) st0 0 (evMidState nW cW v tw)
                      (C * (xN.length + w.length + 2) ^ D)
                  else
                    ∃ st', SB (evalCertPrefix cw kw) st0 1 st'
                      (C * (xN.length + w.length + 2) ^ D)
              | none =>
                  ∃ st', SB (evalCertPrefix cw kw) st0 1 st' (C * (xN.length + w.length + 2) ^ D)
          | none =>
              ∃ st', SB (evalCertPrefix cw kw) st0 1 st' (C * (xN.length + w.length + 2) ^ D)
      | none =>
          ∃ st', SB (evalCertPrefix cw kw) st0 1 st' (C * (xN.length + w.length + 2) ^ D) := by
  obtain ⟨Cp, Dp, hPL⟩ := sb_checkPolyLen true 40 cw kw
    (rX := evN) (rW := evV) (rOut1 := evOut1) (rOut2 := evOut2)
    (rBase := evBase) (rPow := evPow) (rScr1 := evScr1) (rScr2 := evScr2) (by decide)
  refine ⟨Cp + 200, max Dp 2, fun xN w => ?_⟩
  let Q := xN.length + w.length + 2
  have hQ2 : 2 ≤ Q := by omega
  have hQ1 : Q ≤ Q ^ (max Dp 2) := Nat.le_self_pow (by omega) Q
  have hQ2_pow : Q ^ 2 ≤ Q ^ (max Dp 2) := Nat.pow_le_pow_right (by omega) (le_max_right Dp 2)
  have hQ_dp : Q ^ Dp ≤ Q ^ (max Dp 2) := Nat.pow_le_pow_right (by omega) (le_max_left Dp 2)
  have hQ_sq : Q ≤ Q ^ 2 := by
    have := Nat.mul_le_mul_right Q hQ2
    simpa [Nat.pow_two] using le_trans (by omega : Q ≤ 2 * Q) this
  let st0 : SBState 40 := fun r => if r.val = 12 then xN else if r.val = 13 then w else []
  dsimp only [evalCertPrefix]
  obtain ⟨s1, eu1, hu1_s, hu1_n⟩ := sb_unpackPairTotal (k := 40) (pkt := evW) (rU := evNCV)
    (rV := evTW) (rScr := evScr1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) st0 (by simp [st0]) (by simp [st0]) (by simp [st0])
  cases hup1 : unpackPairProof w with
  | none =>
      rw [show st0 evW = w by simp [st0], hup1] at eu1
      refine ⟨s1, sb_weaken (sb_seq2_1 eu1 (sb_ret (1 : Fin 2) s1)) ?_⟩
      have h1 : 20 * w.length + 30 + 1 ≤ 200 * Q := by dsimp [Q]; omega
      calc 20 * w.length + 30 + 1 ≤ 200 * Q := h1
        _ ≤ 200 * Q ^ max Dp 2 := Nat.mul_le_mul_left 200 hQ1
        _ ≤ (Cp + 200) * Q ^ max Dp 2 := Nat.mul_le_mul_right _ (by omega)
  | some pr1 =>
      rcases pr1 with ⟨ncv, tw⟩
      dsimp only
      rw [show st0 evW = w by simp [st0], hup1] at eu1 hu1_s
      have hs1_eq := hu1_s ncv tw rfl
      have hlen1 := unpackPairProof_len_le' hup1
      have hs1_NCV : s1 evNCV = ncv := by rw [hs1_eq, sbUpd_val_ne _ _ (by decide), sbUpd_self]
      have hs1_MC : s1 evMC = [] := by
        rw [hs1_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]; simp [st0]
      have hs1_V : s1 evV = [] := by
        rw [hs1_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]; simp [st0]
      have hs1_Scr1 : s1 evScr1 = [] := by
        rw [hs1_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]; simp [st0]
      obtain ⟨s2, eu2, hu2_s, hu2_n⟩ := sb_unpackPairTotal (k := 40) (pkt := evNCV) (rU := evMC)
        (rV := evV) (rScr := evScr1) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) s1 hs1_MC hs1_V hs1_Scr1
      cases hup2 : unpackPairProof ncv with
      | none =>
          rw [hs1_NCV, hup2] at eu2
          refine ⟨s2, sb_weaken (sb_seq2_0 eu1 (sb_seq2_1 eu2 (sb_ret (1 : Fin 2) s2))) ?_⟩
          have h1 : (20 * w.length + 30) + ((20 * ncv.length + 30) + 1) ≤ 200 * Q := by
            dsimp [Q]; omega
          calc _ ≤ 200 * Q := h1
            _ ≤ 200 * Q ^ max Dp 2 := Nat.mul_le_mul_left 200 hQ1
            _ ≤ (Cp + 200) * Q ^ max Dp 2 := Nat.mul_le_mul_right _ (by omega)
      | some pr2 =>
          rcases pr2 with ⟨mc, v⟩
          dsimp only
          rw [hs1_NCV, hup2] at eu2 hu2_s
          have hs2_eq := hu2_s mc v rfl
          have hlen2 := unpackPairProof_len_le' hup2
          have hs2_MC : s2 evMC = mc := by rw [hs2_eq, sbUpd_val_ne _ _ (by decide), sbUpd_self]
          have hs2_N : s2 evN = [] := by
            rw [hs2_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hs1_eq, sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; simp [st0]
          have hs2_C : s2 evC = [] := by
            rw [hs2_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hs1_eq, sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; simp [st0]
          have hs2_Scr1 : s2 evScr1 = [] := by
            rw [hs2_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hs1_eq, sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; simp [st0]
          obtain ⟨s3, eu3, hu3_s, hu3_n⟩ := sb_unpackPairTotal (k := 40) (pkt := evMC) (rU := evN)
            (rV := evC) (rScr := evScr1) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) s2 hs2_N hs2_C hs2_Scr1
          cases hup3 : unpackPairProof mc with
          | none =>
              rw [hs2_MC, hup3] at eu3
              refine ⟨s3, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2
                (sb_seq2_1 eu3 (sb_ret (1 : Fin 2) s3)))) ?_⟩
              have h1 : (20 * w.length + 30) + ((20 * ncv.length + 30) +
                  ((20 * mc.length + 30) + 1)) ≤ 200 * Q := by dsimp [Q]; omega
              calc _ ≤ 200 * Q := h1
                _ ≤ 200 * Q ^ max Dp 2 := Nat.mul_le_mul_left 200 hQ1
                _ ≤ (Cp + 200) * Q ^ max Dp 2 := Nat.mul_le_mul_right _ (by omega)
          | some pr3 =>
              rcases pr3 with ⟨nW, cW⟩
              dsimp only
              rw [hs2_MC, hup3] at eu3 hu3_s
              have hs3_eq := hu3_s nW cW rfl
              have hlen3 := unpackPairProof_len_le' hup3
              have hs3_all : ∀ r : Fin 40, r.val ≠ 12 → r.val ≠ 25 → r.val ≠ 26 →
                  r.val ≠ 27 → r.val ≠ 28 → s3 r = [] := by
                intro r h12 h25 h26 h27 h28
                rw [hs3_eq, sbUpd_val_ne _ _ h26, sbUpd_val_ne _ _ h25]
                by_cases h30 : r.val = 30
                · simp [sbUpd_val, h30]
                · rw [sbUpd_val_ne _ _ h30, hs2_eq, sbUpd_val_ne _ _ h27, sbUpd_val_ne _ _ h30]
                  by_cases h29 : r.val = 29
                  · simp [sbUpd_val, h29]
                  · rw [sbUpd_val_ne _ _ h29, hs1_eq, sbUpd_val_ne _ _ h28, sbUpd_val_ne _ _ h29]
                    by_cases h13 : r.val = 13
                    · simp [sbUpd_val, h13]
                    · rw [sbUpd_val_ne _ _ h13]; simp [st0, h12, h13]
              have hs3_N : s3 evN = nW := by rw [hs3_eq, sbUpd_val_ne _ _ (by decide), sbUpd_self]
              have hs3_C : s3 evC = cW := by rw [hs3_eq, sbUpd_self]
              have hs3_V : s3 evV = v := by
                rw [hs3_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide), hs2_eq, sbUpd_self]
              have hs3_TW : s3 evTW = tw := by
                rw [hs3_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide), hs2_eq, sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs1_eq, sbUpd_self]
              have hs3_X : s3 evX = xN := by
                rw [hs3_eq, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide), hs2_eq, sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs1_eq,
                  sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide)]; simp [st0]
              have e_pk := sb_checkPack2Eq (k := 40) (rM := evN) (rC := evC) (rN := evX)
                (rOut := evOut1) (rTmp1 := evOut2) (rTmp2 := evBase) (rScr := evScr1)
                (by decide) s3 (hs3_all evOut1 (by decide) (by decide) (by decide) (by decide)
                  (by decide))
                (hs3_all evOut2 (by decide) (by decide) (by decide) (by decide) (by decide))
                (hs3_all evBase (by decide) (by decide) (by decide) (by decide) (by decide))
                (hs3_all evScr1 (by decide) (by decide) (by decide) (by decide) (by decide))
              rw [hs3_N, hs3_C, hs3_X] at e_pk
              let s4 := sbUpd s3 evX []
              have hs4_all : ∀ r : Fin 40, r.val ≠ 25 → r.val ≠ 26 → r.val ≠ 27 →
                  r.val ≠ 28 → s4 r = [] := by
                intro r h25 h26 h27 h28
                by_cases h12 : r.val = 12
                · dsimp [s4]; simp [sbUpd_val, h12]
                · dsimp [s4]; rw [sbUpd_val_ne _ _ h12]; exact hs3_all r h12 h25 h26 h27 h28
              have hs4_N : s4 evN = nW := by dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3_N]
              have hs4_C : s4 evC = cW := by dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3_C]
              have hs4_V : s4 evV = v := by dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3_V]
              have hs4_TW : s4 evTW = tw := by dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3_TW]
              have hs4_eq : s4 = evMidState nW cW v tw := by
                funext r; dsimp [evMidState]
                by_cases h25 : r.val = 25
                · have : r = evN := Fin.ext h25; simp [this, hs4_N]
                · by_cases h26 : r.val = 26
                  · have : r = evC := Fin.ext h26; simp [this, hs4_C]
                  · by_cases h27 : r.val = 27
                    · have : r = evV := Fin.ext h27; simp [this, hs4_V]
                    · by_cases h28 : r.val = 28
                      · have : r = evTW := Fin.ext h28; simp [this, hs4_TW]
                      · simp [h25, h26, h27, h28, hs4_all r h25 h26 h27 h28]
              have hpk_step : 45 * (nW.length + cW.length + xN.length + 2) ^ 2 ≤ 45 * Q ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [Q]; omega) 2)
              by_cases hpk : pack2 nW.length cW.length = xN.length
              · simp only [hpk, decide_true] at e_pk
                have e_cp := sb_copyWord (k := 40) (src := evN) (dst := evOut1) (scr := evScr1)
                  (by decide) (by decide) (by decide) s4
                  (hs4_all evScr1 (by decide) (by decide) (by decide) (by decide))
                let s5 := sbUpd s4 evOut1 (s4 evN ++ s4 evOut1)
                have hs4_O1 : s4 evOut1 = [] :=
                  hs4_all evOut1 (by decide) (by decide) (by decide) (by decide)
                have hs4_O2 : s4 evOut2 = [] :=
                  hs4_all evOut2 (by decide) (by decide) (by decide) (by decide)
                have e_at := sb_allTrueDestr (k := 40) (rIn := evOut1) (rFlag := evOut2)
                  (by decide) s5 (by dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_O2])
                have hs5_O1 : s5 evOut1 = nW := by
                  dsimp [s5]; rw [sbUpd_self, hs4_N, hs4_O1, List.append_nil]
                have hs5_clear : sbUpd s5 evOut1 [] = s4 := by
                  funext r; by_cases h32 : r.val = 32
                  · have hr : r = evOut1 := Fin.ext h32
                    rw [hr, sbUpd_self, hs4_O1]
                  · dsimp [s5]; rw [sbUpd_val_ne _ _ h32, sbUpd_val_ne _ _ h32]
                rw [hs5_O1, hs5_clear] at e_at
                by_cases hat : nW = List.replicate nW.length true
                · rw [decide_eq_true hat] at e_at
                  have e_pl := hPL s4
                    (hs4_all evOut1 (by decide) (by decide) (by decide) (by decide))
                    (hs4_all evOut2 (by decide) (by decide) (by decide) (by decide))
                    (hs4_all evBase (by decide) (by decide) (by decide) (by decide))
                    (hs4_all evPow (by decide) (by decide) (by decide) (by decide))
                    (hs4_all evScr1 (by decide) (by decide) (by decide) (by decide))
                    (hs4_all evScr2 (by decide) (by decide) (by decide) (by decide))
                  rw [hs4_N, hs4_V] at e_pl
                  have hpl_step : Cp * (nW.length + v.length + 2) ^ Dp ≤ Cp * Q ^ max Dp 2 := by
                    have h1 := Nat.mul_le_mul_left Cp
                      (Nat.pow_le_pow_left (by dsimp [Q]; omega : nW.length + v.length + 2 ≤ Q) Dp)
                    exact le_trans h1 (Nat.mul_le_mul_left Cp hQ_dp)
                  by_cases hlenV : v.length ≤ cw * (nW.length + 1) ^ kw
                  · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hpk, hat, hlenV⟩ hn)]
                    simp only [hlenV, decide_true, ↓reduceIte] at e_pl
                    rw [← hs4_eq]
                    refine sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 eu3
                      (sb_seq2_0 e_pk (sb_seq1 e_cp (sb_seq2_0 e_at e_pl)))))) ?_
                    have hlin : (20 * w.length + 30) + ((20 * ncv.length + 30) +
                        ((20 * mc.length + 30) + ((7 * (s4 evN).length + 5) +
                          (3 * nW.length + 5)))) ≤ 155 * Q := by
                      rw [hs4_N]; dsimp [Q]; omega
                    calc _ ≤ 155 * Q + 45 * Q ^ 2 + Cp * Q ^ max Dp 2 := by omega
                      _ ≤ 155 * Q ^ max Dp 2 + 45 * Q ^ max Dp 2 + Cp * Q ^ max Dp 2 :=
                          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 155 hQ1)
                            (Nat.mul_le_mul_left 45 hQ2_pow)) le_rfl
                      _ = (Cp + 200) * Q ^ max Dp 2 := by ring
                  · rw [ite_eq_right_iff.mpr (fun h => absurd h.2.2 hlenV)]
                    simp only [hlenV, decide_false] at e_pl
                    refine ⟨s4, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 eu3
                      (sb_seq2_0 e_pk (sb_seq1 e_cp (sb_seq2_0 e_at e_pl)))))) ?_⟩
                    have hlin : (20 * w.length + 30) + ((20 * ncv.length + 30) +
                        ((20 * mc.length + 30) + ((7 * (s4 evN).length + 5) +
                          (3 * nW.length + 5)))) ≤ 155 * Q := by
                      rw [hs4_N]; dsimp [Q]; omega
                    calc _ ≤ 155 * Q + 45 * Q ^ 2 + Cp * Q ^ max Dp 2 := by omega
                      _ ≤ 155 * Q ^ max Dp 2 + 45 * Q ^ max Dp 2 + Cp * Q ^ max Dp 2 :=
                          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 155 hQ1)
                            (Nat.mul_le_mul_left 45 hQ2_pow)) le_rfl
                      _ = (Cp + 200) * Q ^ max Dp 2 := by ring
                · rw [decide_eq_false hat] at e_at
                  rw [ite_eq_right_iff.mpr (fun h => absurd h.2.1 hat)]
                  refine ⟨s4, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 eu3
                    (sb_seq2_0 e_pk (sb_seq1 e_cp (sb_seq2_1 e_at (sb_ret (1 : Fin 2) s4))))))) ?_⟩
                  have hlin : (20 * w.length + 30) + ((20 * ncv.length + 30) +
                      ((20 * mc.length + 30) + ((7 * (s4 evN).length + 5) +
                        ((3 * nW.length + 5) + 1)))) ≤ 155 * Q := by
                    rw [hs4_N]; dsimp [Q]; omega
                  calc _ ≤ 155 * Q + 45 * Q ^ 2 := by omega
                    _ ≤ 155 * Q ^ max Dp 2 + 45 * Q ^ max Dp 2 :=
                        Nat.add_le_add (Nat.mul_le_mul_left 155 hQ1)
                          (Nat.mul_le_mul_left 45 hQ2_pow)
                    _ = 200 * Q ^ max Dp 2 := by ring
                    _ ≤ (Cp + 200) * Q ^ max Dp 2 :=
                        Nat.mul_le_mul_right _ (by omega)
              · rw [decide_eq_false hpk] at e_pk
                rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hpk)]
                refine ⟨s4, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 eu3
                  (sb_seq2_1 e_pk (sb_ret (1 : Fin 2) s4))))) ?_⟩
                have hlin : (20 * w.length + 30) + ((20 * ncv.length + 30) +
                    ((20 * mc.length + 30) + 1)) ≤ 155 * Q := by dsimp [Q]; omega
                calc _ ≤ 155 * Q + 45 * Q ^ 2 := by omega
                  _ ≤ 155 * Q ^ max Dp 2 + 45 * Q ^ max Dp 2 :=
                      Nat.add_le_add (Nat.mul_le_mul_left 155 hQ1) (Nat.mul_le_mul_left 45 hQ2_pow)
                  _ = 200 * Q ^ max Dp 2 := by ring
                  _ ≤ (Cp + 200) * Q ^ max Dp 2 :=
                      Nat.mul_le_mul_right _ (by omega)

private theorem evalCertCertPhase_spec (p₁ p_chk : BinaryMachine.Program)
    (cw₁ kw₁ ct₁ kt₁ c_chk k_chk CQ KQ : Nat)
    (hp_chk : ∀ mc tw, BinaryMachine.evaluate p_chk (pairPacket mc tw)
      (bmClock c_chk k_chk (pairPacket mc tw)) = some (tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw)) :
    ∃ C D : Nat, ∀ nW cW v tw : Word,
      let mcT := pairPacket (List.replicate (CQ * (nW.length + 1) ^ KQ) true) cW
      if tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mcT tw then
        SB (evalCertCertPhase p_chk c_chk k_chk CQ KQ) (evMidState nW cW v tw)
          0 (evMidState nW [] v tw)
          (C * (nW.length + cW.length + v.length + tw.length + 2) ^ D)
      else
        ∃ st', SB (evalCertCertPhase p_chk c_chk k_chk CQ KQ) (evMidState nW cW v tw)
          1 st' (C * (nW.length + cW.length + v.length + tw.length + 2) ^ D) := by
  obtain ⟨C1, D1, hPoly⟩ := sb_polyP_poly (k := 40) CQ KQ 1 (by omega)
    (rX := evN) (rOut := evQ) (rBase := evBase) (rPow := evPow) (rScr1 := evScr1) (rScr2 := evScr2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Cbm, Dbm, hBM⟩ := sb_runFuelBM_poly p_chk c_chk k_chk 28 evW evFuel
    (by decide) (by decide)
  let Kmax := max KQ 1
  let K_S := max (max (Dbm * Kmax) Kmax) (max D1 2)
  let C_S := Cbm * (8 * CQ + 16) ^ Dbm + C1 + 160 * CQ + 600
  refine ⟨C_S, K_S, fun nW cW v tw => ?_⟩
  let Q := nW.length + cW.length + v.length + tw.length + 2
  have hQ2 : 2 ≤ Q := by omega
  have hQK1 : 1 ≤ Q ^ Kmax := Nat.one_le_pow _ _ (by omega)
  have hQ_Kmax : Q ^ Kmax ≤ Q ^ K_S :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hQ_D1 : Q ^ D1 ≤ Q ^ K_S :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hQ_Dbm : Q ^ (Dbm * Kmax) ≤ Q ^ K_S :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hQ_1 : Q ≤ Q ^ Kmax := Nat.le_self_pow (by dsimp [Kmax]; omega) Q
  let st0 := evMidState nW cW v tw
  dsimp only [evalCertCertPhase]
  have e_poly := hPoly st0 (by simp [st0, evMidState]) (by simp [st0, evMidState])
    (by simp [st0, evMidState]) (by simp [st0, evMidState]) (by simp [st0, evMidState])
  have hst0_N : st0 evN = nW := by simp [st0, evMidState]
  rw [hst0_N] at e_poly
  let qW := List.replicate (CQ * (nW.length + 1) ^ KQ) true
  let s1 := sbUpd st0 evQ qW
  have hqW_len : qW.length = CQ * (nW.length + 1) ^ KQ := List.length_replicate
  have hqW_bd : qW.length ≤ CQ * Q ^ Kmax := by
    rw [hqW_len]
    have h1 : nW.length + 1 ≤ Q := by dsimp [Q]; omega
    have h2 := Nat.pow_le_pow_left h1 KQ
    have h3 : Q ^ KQ ≤ Q ^ Kmax := Nat.pow_le_pow_right (by omega) (le_max_left KQ 1)
    exact Nat.mul_le_mul_left CQ (le_trans h2 h3)
  have e_p1 := sb_packPair (k := 40) (u := evQ) (r_v := evC) (out := evMC) (scr := evScr1)
    (by decide) (by decide) (by decide) (by decide) (by decide) s1
    (by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; simp [st0, evMidState])
  let mcT := pairProof qW cW
  let s2 := sbUpd s1 evMC (pairProof (s1 evQ) (s1 evC) ++ s1 evMC)
  have hs1_Q : s1 evQ = qW := by dsimp [s1]; rw [sbUpd_self]
  have hs1_C : s1 evC = cW := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; simp [st0, evMidState]
  have hs1_MC : s1 evMC = [] := by
    dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; simp [st0, evMidState]
  have hs2_MC : s2 evMC = mcT := by
    dsimp [s2]; rw [sbUpd_self, hs1_Q, hs1_C, hs1_MC, List.append_nil]
  have hmcT_len : mcT.length ≤ (2 * CQ + 2) * Q ^ Kmax := by
    dsimp [mcT]; rw [pairProof_length]
    have hcW : cW.length ≤ Q := by dsimp [Q]; omega
    have := le_trans hcW hQ_1
    calc 2 * qW.length + cW.length + 1
        ≤ 2 * (CQ * Q ^ Kmax) + Q ^ Kmax + Q ^ Kmax := by omega
      _ = (2 * CQ + 2) * Q ^ Kmax := by ring
  have e_p2 := sb_packPair (k := 40) (u := evMC) (r_v := evTW) (out := evW) (scr := evScr1)
    (by decide) (by decide) (by decide) (by decide) (by decide) s2
    (by dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
        simp [st0, evMidState])
  let certW := pairProof mcT tw
  let s3 := sbUpd s2 evW (pairProof (s2 evMC) (s2 evTW) ++ s2 evW)
  have hs2_TW : s2 evTW = tw := by
    dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
    simp [st0, evMidState]
  have hs2_W : s2 evW = [] := by
    dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
    simp [st0, evMidState]
  have hs3_W : s3 evW = certW := by
    dsimp [s3]; rw [sbUpd_self, hs2_MC, hs2_TW, hs2_W, List.append_nil]
  have hcertW_len : certW.length ≤ (4 * CQ + 6) * Q ^ Kmax := by
    dsimp [certW]; rw [pairProof_length]
    have htw : tw.length ≤ Q := by dsimp [Q]; omega
    have := le_trans htw hQ_1
    calc 2 * mcT.length + tw.length + 1
        ≤ 2 * ((2 * CQ + 2) * Q ^ Kmax) + Q ^ Kmax + Q ^ Kmax := by omega
      _ = (4 * CQ + 6) * Q ^ Kmax := by ring
  have hs3_Scr1 : s3 evScr1 = [] := by
    dsimp [s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide)]; simp [st0, evMidState]
  have hs3_F : s3 evFuel = [] := by
    dsimp [s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide)]; simp [st0, evMidState]
  have e_cp := sb_copyWord (k := 40) (src := evW) (dst := evFuel) (scr := evScr1)
    (by decide) (by decide) (by decide) s3 hs3_Scr1
  let s4 := sbUpd s3 evFuel (s3 evW ++ s3 evFuel)
  have e_pf := sb_push evFuel true s4
  let s5 := sbUpd s4 evFuel (true :: s4 evFuel)
  have hs5_W : s5 evW = certW := by
    dsimp [s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs3_W]
  have hs5_F : s5 evFuel = true :: certW := by
    dsimp [s5, s4]; rw [sbUpd_self, sbUpd_self, hs3_W, hs3_F, List.append_nil]
  have ebm := hBM s5 (fun r hr => by
    have hr13 : r.val ≠ 13 := by omega
    have hr21 : r.val ≠ 21 := by omega
    have hr30 : r.val ≠ 30 := by omega
    have hr31 : r.val ≠ 31 := by omega
    dsimp [s5, s4, s3, s2, s1]
    rw [sbUpd_val_ne _ _ hr21, sbUpd_val_ne _ _ hr21, sbUpd_val_ne _ _ hr13,
      sbUpd_val_ne _ _ hr30, sbUpd_val_ne _ _ hr31]
    have hr25 : r.val ≠ 25 := by omega
    have hr26 : r.val ≠ 26 := by omega
    have hr27 : r.val ≠ 27 := by omega
    have hr28 : r.val ≠ 28 := by omega
    simp [st0, evMidState, hr25, hr26, hr27, hr28])
  have hchk_eval := hp_chk mcT tw
  have hcert_pkt : certW = pairPacket mcT tw := rfl
  rw [← hcert_pkt] at hchk_eval
  change BinaryMachine.evaluate p_chk certW (c_chk * (certW.length + 2) ^ k_chk) =
    some (tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mcT tw) at hchk_eval
  rw [hs5_W, hs5_F, List.length_cons] at ebm
  rw [show certW.length + 1 + 1 = certW.length + 2 by omega, hchk_eval] at ebm
  have hpoly_bd : C1 * (nW.length + 1) ^ D1 ≤ C1 * Q ^ K_S := by
    have h1 : nW.length + 1 ≤ Q := by dsimp [Q]; omega
    exact le_trans (Nat.mul_le_mul_left C1 (Nat.pow_le_pow_left h1 D1)) (Nat.mul_le_mul_left C1 hQ_D1)
  have hbm_bd : Cbm * (certW.length + (certW.length + 1) + 2) ^ Dbm ≤
      Cbm * (8 * CQ + 16) ^ Dbm * Q ^ K_S := by
    have h1 : certW.length + (certW.length + 1) + 2 ≤ (8 * CQ + 16) * Q ^ Kmax := by
      have : 3 ≤ 4 * Q ^ Kmax := by omega
      calc certW.length + (certW.length + 1) + 2 = 2 * certW.length + 3 := by omega
        _ ≤ 2 * ((4 * CQ + 6) * Q ^ Kmax) + 4 * Q ^ Kmax := by omega
        _ = (8 * CQ + 16) * Q ^ Kmax := by ring
    have h2 := Nat.mul_le_mul_left Cbm (Nat.pow_le_pow_left h1 Dbm)
    rw [Nat.mul_pow, ← Nat.pow_mul] at h2
    calc _ ≤ Cbm * ((8 * CQ + 16) ^ Dbm * Q ^ (Kmax * Dbm)) := h2
      _ ≤ Cbm * ((8 * CQ + 16) ^ Dbm * Q ^ K_S) := by
          rw [Nat.mul_comm Kmax Dbm]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ_Dbm)
      _ = Cbm * (8 * CQ + 16) ^ Dbm * Q ^ K_S := (Nat.mul_assoc _ _ _).symm
  have hlin_p1 : (14 * (s1 evQ).length + 7 * (s1 evC).length + 20) +
      ((14 * (s2 evMC).length + 7 * (s2 evTW).length + 20) +
        ((7 * (s3 evW).length + 5) + 1)) ≤ (80 * CQ + 200) * Q ^ Kmax := by
    rw [hs1_Q, hs1_C, hs2_MC, hs2_TW, hs3_W]
    have hc : cW.length ≤ Q ^ Kmax := le_trans (by dsimp [Q]; omega) hQ_1
    have htw : tw.length ≤ Q ^ Kmax := le_trans (by dsimp [Q]; omega) hQ_1
    have h14q : 14 * qW.length ≤ 14 * (CQ * Q ^ Kmax) := Nat.mul_le_mul_left 14 hqW_bd
    have h7c : 7 * cW.length ≤ 7 * Q ^ Kmax := Nat.mul_le_mul_left 7 hc
    have h14m : 14 * mcT.length ≤ 14 * ((2 * CQ + 2) * Q ^ Kmax) := Nat.mul_le_mul_left 14 hmcT_len
    have h7t : 7 * tw.length ≤ 7 * Q ^ Kmax := Nat.mul_le_mul_left 7 htw
    have h7cw : 7 * certW.length ≤ 7 * ((4 * CQ + 6) * Q ^ Kmax) :=
      Nat.mul_le_mul_left 7 hcertW_len
    have h20 : 20 ≤ 20 * Q ^ Kmax := Nat.le_mul_of_pos_right 20 hQK1
    have h6 : 6 ≤ 6 * Q ^ Kmax := Nat.le_mul_of_pos_right 6 hQK1
    calc _ ≤ 14 * (CQ * Q ^ Kmax) + 7 * Q ^ Kmax + 20 * Q ^ Kmax +
          14 * ((2 * CQ + 2) * Q ^ Kmax) + 7 * Q ^ Kmax + 20 * Q ^ Kmax +
          7 * ((4 * CQ + 6) * Q ^ Kmax) + 6 * Q ^ Kmax := by omega
      _ = (70 * CQ + 130) * Q ^ Kmax := by ring
      _ ≤ (80 * CQ + 200) * Q ^ Kmax := Nat.mul_le_mul_right _ (by omega)
  cases ht : tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mcT tw with
  | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at ebm ⊢
      refine ⟨s5, sb_weaken (sb_seq1 e_poly (sb_seq1 e_p1 (sb_seq1 e_p2 (sb_seq1 e_cp
        (sb_seq1 e_pf (sb_seq3_1 ebm (sb_ret (1 : Fin 2) s5))))))) ?_⟩
      have hl : (14 * (s1 evQ).length + 7 * (s1 evC).length + 20) +
          ((14 * (s2 evMC).length + 7 * (s2 evTW).length + 20) +
            ((7 * (s3 evW).length + 5) + (1 + 1))) ≤ (80 * CQ + 200) * Q ^ Kmax + 1 := by
        omega
      have hq1 : 1 ≤ Q ^ K_S := Nat.one_le_pow _ _ (by omega)
      calc _ ≤ C1 * Q ^ K_S + ((80 * CQ + 200) * Q ^ K_S + 1) +
            Cbm * (8 * CQ + 16) ^ Dbm * Q ^ K_S := by
            have := Nat.mul_le_mul_left (80 * CQ + 200) hQ_Kmax; omega
        _ ≤ C1 * Q ^ K_S + ((80 * CQ + 200) * Q ^ K_S + Q ^ K_S) +
            Cbm * (8 * CQ + 16) ^ Dbm * Q ^ K_S := by omega
        _ = (Cbm * (8 * CQ + 16) ^ Dbm + C1 + 80 * CQ + 201) * Q ^ K_S := by ring
        _ ≤ C_S * Q ^ K_S := Nat.mul_le_mul_right _ (by dsimp [C_S]; omega)
  | true =>
      simp only [ht, ↓reduceIte] at ebm ⊢
      have e_cw := sb_clear evW s5
      let s6 := sbUpd s5 evW []
      have e_cf := sb_clear evFuel s6
      let s7 := sbUpd s6 evFuel []
      have e_cmc := sb_clear evMC s7
      let s8 := sbUpd s7 evMC []
      have e_cq := sb_clear evQ s8
      let s9 := sbUpd s8 evQ []
      have e_cc := sb_clear evC s9
      let s10 := sbUpd s9 evC []
      have hs10_eq : s10 = evMidState nW [] v tw := by
        funext r
        by_cases h26 : r.val = 26
        · dsimp [s10, evMidState]; simp [sbUpd_val, h26]
        · dsimp [s10]; rw [sbUpd_val_ne _ _ h26]
          by_cases h31 : r.val = 31
          · dsimp [s9]; simp [sbUpd_val, h31, evMidState]
          · dsimp [s9]; rw [sbUpd_val_ne _ _ h31]
            by_cases h30 : r.val = 30
            · dsimp [s8]; simp [sbUpd_val, h30, evMidState]
            · dsimp [s8]; rw [sbUpd_val_ne _ _ h30]
              by_cases h21 : r.val = 21
              · dsimp [s7]; simp [sbUpd_val, h21, evMidState]
              · dsimp [s7]; rw [sbUpd_val_ne _ _ h21]
                by_cases h13 : r.val = 13
                · dsimp [s6]; simp [sbUpd_val, h13, evMidState]
                · dsimp [s6, s5, s4, s3, s2, s1]
                  rw [sbUpd_val_ne _ _ h13, sbUpd_val_ne _ _ h21, sbUpd_val_ne _ _ h21,
                    sbUpd_val_ne _ _ h13, sbUpd_val_ne _ _ h30, sbUpd_val_ne _ _ h31]
                  simp [st0, evMidState, h26]
      have hs5_F' : s5 evFuel = true :: certW := hs5_F
      have hs6_F : s6 evFuel = true :: certW := by
        dsimp [s6]; rw [sbUpd_val_ne _ _ (by decide), hs5_F']
      have hs7_MC : s7 evMC = mcT := by
        dsimp [s7, s6, s5, s4, s3]; rw [sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs2_MC]
      have hs8_Q : s8 evQ = qW := by
        dsimp [s8, s7, s6, s5, s4, s3, s2]; rw [sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs1_Q]
      have hs9_C : s9 evC = cW := by
        dsimp [s9, s8, s7, s6, s5, s4, s3, s2]; rw [sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), hs1_C]
      have hlin_cl : (2 * (s5 evW).length + 2) + ((2 * (s6 evFuel).length + 2) +
          ((2 * (s7 evMC).length + 2) + ((2 * (s8 evQ).length + 2) +
            ((2 * (s9 evC).length + 2) + 1)))) ≤ (80 * CQ + 200) * Q ^ Kmax := by
        rw [hs5_W, hs6_F, hs7_MC, hs8_Q, hs9_C, List.length_cons]
        have hc : 2 * cW.length ≤ 2 * Q ^ Kmax :=
          Nat.mul_le_mul_left 2 (le_trans (by dsimp [Q]; omega) hQ_1)
        have h2cw : 2 * certW.length ≤ 2 * ((4 * CQ + 6) * Q ^ Kmax) :=
          Nat.mul_le_mul_left 2 hcertW_len
        have h2mc : 2 * mcT.length ≤ 2 * ((2 * CQ + 2) * Q ^ Kmax) :=
          Nat.mul_le_mul_left 2 hmcT_len
        have h2q : 2 * qW.length ≤ 2 * (CQ * Q ^ Kmax) := Nat.mul_le_mul_left 2 hqW_bd
        have h20 : 20 ≤ 20 * Q ^ Kmax := Nat.le_mul_of_pos_right 20 hQK1
        calc _ ≤ 2 * ((4 * CQ + 6) * Q ^ Kmax) + 2 * ((4 * CQ + 6) * Q ^ Kmax) +
              2 * ((2 * CQ + 2) * Q ^ Kmax) + 2 * (CQ * Q ^ Kmax) + 2 * Q ^ Kmax +
              20 * Q ^ Kmax := by omega
          _ = (22 * CQ + 50) * Q ^ Kmax := by ring
          _ ≤ (80 * CQ + 200) * Q ^ Kmax := Nat.mul_le_mul_right _ (by omega)
      set tPoly := C1 * (nW.length + 1) ^ D1
      set tP1a := 14 * (s1 evQ).length + 7 * (s1 evC).length + 20
      set tP1b := 14 * (s2 evMC).length + 7 * (s2 evTW).length + 20
      set tP1c := 7 * (s3 evW).length + 5
      set tBm := Cbm * (certW.length + (certW.length + 1) + 2) ^ Dbm
      set tClA := 2 * (s5 evW).length + 2
      set tClB := 2 * (s6 evFuel).length + 2
      set tClC := 2 * (s7 evMC).length + 2
      set tClD := 2 * (s8 evQ).length + 2
      set tClE := 2 * (s9 evC).length + 2
      have hl1 : tP1a + (tP1b + (tP1c + 1)) ≤ (80 * CQ + 200) * Q ^ K_S :=
        le_trans hlin_p1 (Nat.mul_le_mul_left (80 * CQ + 200) hQ_Kmax)
      have hl2 : tClA + (tClB + (tClC + (tClD + (tClE + 1)))) ≤ (80 * CQ + 200) * Q ^ K_S :=
        le_trans hlin_cl (Nat.mul_le_mul_left (80 * CQ + 200) hQ_Kmax)
      have htot_bd : tPoly + (tP1a + (tP1b + (tP1c + (1 + (tBm +
          (tClA + (tClB + (tClC + (tClD + (tClE + 1)))))))))) ≤ C_S * Q ^ K_S := by
        calc _ ≤ C1 * Q ^ K_S + (80 * CQ + 200) * Q ^ K_S +
              Cbm * (8 * CQ + 16) ^ Dbm * Q ^ K_S + (80 * CQ + 200) * Q ^ K_S := by omega
          _ = (Cbm * (8 * CQ + 16) ^ Dbm + C1 + 160 * CQ + 400) * Q ^ K_S := by ring
          _ ≤ C_S * Q ^ K_S := Nat.mul_le_mul_right _ (by dsimp [C_S]; omega)
      rw [← hs10_eq]
      exact sb_weaken (sb_seq1 e_poly (sb_seq1 e_p1 (sb_seq1 e_p2 (sb_seq1 e_cp (sb_seq1 e_pf
        (sb_seq3_0 ebm (sb_seq1 e_cw (sb_seq1 e_cf (sb_seq1 e_cmc (sb_seq1 e_cq
          (sb_seq1 e_cc (sb_ret (0 : Fin 2) s10)))))))))))) htot_bd

private theorem evalCertEvalPhase_spec (M : ClockedOracleMachine) :
    ∃ C D : Nat, ∀ nW v tw : Word,
      ∃ st',
        let ok :=
          match unpackPairProof tw with
          | none => false
          | some (tbl, _) =>
              decide (M.eval
                (fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false)
                (pairPacket nW v) = some true)
        SB (evalCertEvalPhase M) (evMidState nW [] v tw) (if ok then 0 else 1) st'
          (C * (nW.length + v.length + tw.length + 2) ^ D) := by
  obtain ⟨CE', DE', hEvT⟩ := sb_evalTallyTable M 15 (by omega)
  let K_E := max DE' 2
  let C_E := CE' * 3 ^ DE' + 200
  refine ⟨C_E, K_E, fun nW v tw => ?_⟩
  let Q := nW.length + v.length + tw.length + 2
  have hQ2 : 2 ≤ Q := by omega
  have hQ1 : Q ≤ Q ^ K_E := Nat.le_self_pow (by dsimp [K_E]; omega) Q
  have hQ_DE : Q ^ DE' ≤ Q ^ K_E := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  let s10 := evMidState nW [] v tw
  dsimp only [evalCertEvalPhase]
  obtain ⟨s11, e_utw, hu_tw, _⟩ := sb_unpackPairTotal (k := 40) (pkt := evTW)
    (rU := evTbl) (rV := evWS) (rScr := evScr1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) s10
    (by simp [s10, evMidState]) (by simp [s10, evMidState]) (by simp [s10, evMidState])
  have hs10_TW : s10 evTW = tw := by simp [s10, evMidState]
  cases hup_tw : unpackPairProof tw with
  | none =>
      rw [hs10_TW, hup_tw] at e_utw
      refine ⟨s11, sb_weaken (sb_seq2_1 e_utw (sb_ret (1 : Fin 2) s11)) ?_⟩
      have h1 : 20 * tw.length + 30 + 1 ≤ 200 * Q := by dsimp [Q]; omega
      calc _ ≤ 200 * Q := h1
        _ ≤ 200 * Q ^ K_E := Nat.mul_le_mul_left 200 hQ1
        _ ≤ C_E * Q ^ K_E := Nat.mul_le_mul_right _ (by dsimp [C_E]; omega)
  | some pr_tw =>
      rcases pr_tw with ⟨tbl, ws⟩
      have htw_len := unpackPairProof_len_le' hup_tw
      rw [hs10_TW, hup_tw] at e_utw hu_tw
      have hs11_eq := hu_tw tbl ws rfl
      have e_cws := sb_clear evWS s11
      let s12 := sbUpd s11 evWS []
      have hs12_N : s12 evN = nW := by
        dsimp [s12]; rw [sbUpd_val_ne _ _ (by decide), hs11_eq, sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; simp [s10, evMidState]
      have hs12_V : s12 evV = v := by
        dsimp [s12]; rw [sbUpd_val_ne _ _ (by decide), hs11_eq, sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; simp [s10, evMidState]
      have hs12_X : s12 evX = [] := by
        dsimp [s12]; rw [sbUpd_val_ne _ _ (by decide), hs11_eq, sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; simp [s10, evMidState]
      have hs12_Scr1 : s12 evScr1 = [] := by
        dsimp [s12]; rw [sbUpd_val_ne _ _ (by decide), hs11_eq, sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; simp [s10, evMidState]
      have e_pnv := sb_packPair (k := 40) (u := evN) (r_v := evV) (out := evX) (scr := evScr1)
        (by decide) (by decide) (by decide) (by decide) (by decide) s12 hs12_Scr1
      let s13 := sbUpd s12 evX (pairProof (s12 evN) (s12 evV) ++ s12 evX)
      have e_cn := sb_clear evN s13
      let s14 := sbUpd s13 evN []
      have e_cv := sb_clear evV s14
      let s15 := sbUpd s14 evV []
      have hs13_N : s13 evN = nW := by dsimp [s13]; rw [sbUpd_val_ne _ _ (by decide), hs12_N]
      have hs14_V : s14 evV = v := by
        dsimp [s14, s13]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs12_V]
      have e_ev := hEvT s15
        (fun r hr => by
          have hr25 : r.val ≠ 25 := by omega
          have hr27 : r.val ≠ 27 := by omega
          have hr12 : r.val ≠ 12 := by omega
          have hr38 : r.val ≠ 38 := by omega
          have hr24 : r.val ≠ 24 := by omega
          have hr28 : r.val ≠ 28 := by omega
          dsimp [s15, s14, s13, s12]
          rw [sbUpd_val_ne _ _ hr27, sbUpd_val_ne _ _ hr25, sbUpd_val_ne _ _ hr12,
            sbUpd_val_ne _ _ hr38, hs11_eq, sbUpd_val_ne _ _ hr38, sbUpd_val_ne _ _ hr24,
            sbUpd_val_ne _ _ hr28]; simp [s10, evMidState, hr25, hr27, hr28])
        (fun r hr1 hr2 => by
          have hr25 : r.val ≠ 25 := by omega
          have hr27 : r.val ≠ 27 := by omega
          have hr12 : r.val ≠ 12 := by omega
          have hr38 : r.val ≠ 38 := by omega
          have hr24 : r.val ≠ 24 := by omega
          have hr28 : r.val ≠ 28 := by omega
          dsimp [s15, s14, s13, s12]
          rw [sbUpd_val_ne _ _ hr27, sbUpd_val_ne _ _ hr25, sbUpd_val_ne _ _ hr12,
            sbUpd_val_ne _ _ hr38, hs11_eq, sbUpd_val_ne _ _ hr38, sbUpd_val_ne _ _ hr24,
            sbUpd_val_ne _ _ hr28]; simp [s10, evMidState, hr25, hr27, hr28])
      have hs15_Tbl : s15 evTbl = tbl := by
        dsimp [s15, s14, s13, s12]
        rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          hs11_eq, sbUpd_val_ne _ _ (by decide), sbUpd_self]
      have hs15_X : s15 evX = pairPacket nW v := by
        dsimp [s15, s14, s13]
        rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self,
          hs12_N, hs12_V, hs12_X, List.append_nil]
      dsimp only at e_ev
      change SB (sbEvalOracle M 15 (sbTallyLookup 15)) s15 _ s15 _ at e_ev
      rw [hs15_Tbl, hs15_X] at e_ev
      have hev_bd : CE' * ((pairPacket nW v).length + tbl.length + 2) ^ DE' ≤
          CE' * 3 ^ DE' * Q ^ K_E := by
        have h1 : (pairPacket nW v).length + tbl.length + 2 ≤ 3 * Q := by
          rw [show (pairPacket nW v).length = 2 * nW.length + v.length + 1 from pairProof_length _ _]
          dsimp [Q]; omega
        have h2 := Nat.mul_le_mul_left CE' (Nat.pow_le_pow_left h1 DE')
        rw [Nat.mul_pow] at h2
        calc _ ≤ CE' * (3 ^ DE' * Q ^ DE') := h2
          _ ≤ CE' * (3 ^ DE' * Q ^ K_E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ_DE)
          _ = CE' * 3 ^ DE' * Q ^ K_E := (Nat.mul_assoc _ _ _).symm
      have hs11_WS : s11 evWS = ws := by rw [hs11_eq, sbUpd_self]
      have hlin : (20 * (s10 evTW).length + 30) + ((2 * (s11 evWS).length + 2) +
          ((14 * (s12 evN).length + 7 * (s12 evV).length + 20) +
            ((2 * (s13 evN).length + 2) + ((2 * (s14 evV).length + 2) + 1)))) ≤
          200 * Q := by
        rw [hs10_TW, hs11_WS, hs12_N, hs12_V, hs13_N, hs14_V]
        dsimp [Q]; omega
      have htot : (20 * (s10 evTW).length + 30) + ((2 * (s11 evWS).length + 2) +
          ((14 * (s12 evN).length + 7 * (s12 evV).length + 20) +
            ((2 * (s13 evN).length + 2) + ((2 * (s14 evV).length + 2) +
              (CE' * ((pairPacket nW v).length + tbl.length + 2) ^ DE' + 1))))) ≤
          C_E * Q ^ K_E := by
        have h200 := Nat.mul_le_mul_left 200 hQ1
        calc _ ≤ 200 * Q + CE' * 3 ^ DE' * Q ^ K_E := by omega
          _ ≤ 200 * Q ^ K_E + CE' * 3 ^ DE' * Q ^ K_E := by omega
          _ = C_E * Q ^ K_E := by dsimp [C_E]; ring
      refine ⟨s15, sb_weaken ?_ htot⟩
      cases hev_b : decide (M.eval
          (fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false)
          (pairPacket nW v) = some true) with
      | false =>
          simp only [hev_b, Bool.false_eq_true, ↓reduceIte] at e_ev ⊢
          exact sb_seq2_0 e_utw (sb_seq1 e_cws (sb_seq1 e_pnv (sb_seq1 e_cn (sb_seq1 e_cv
            (sb_seq2_1 e_ev (sb_ret (1 : Fin 2) s15))))))
      | true =>
          simp only [hev_b, ↓reduceIte] at e_ev ⊢
          exact sb_seq2_0 e_utw (sb_seq1 e_cws (sb_seq1 e_pnv (sb_seq1 e_cn (sb_seq1 e_cv
            (sb_seq2_0 e_ev (sb_ret (0 : Fin 2) s15))))))

private theorem evalCertSuffix_spec (p₁ p_chk : BinaryMachine.Program)
    (cw₁ kw₁ ct₁ kt₁ c_chk k_chk : Nat) (M : ClockedOracleMachine) (CQ KQ : Nat)
    (hp_chk : ∀ mc tw, BinaryMachine.evaluate p_chk (pairPacket mc tw)
      (bmClock c_chk k_chk (pairPacket mc tw)) = some (tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw)) :
    ∃ C D : Nat, ∀ nW cW v tw : Word,
      ∃ st',
        let mcT := pairPacket (List.replicate (CQ * (nW.length + 1) ^ KQ) true) cW
        let ok :=
          tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mcT tw &&
          match unpackPairProof tw with
          | none => false
          | some (tbl, _) =>
              decide (M.eval
                (fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false)
                (pairPacket nW v) = some true)
        SB (evalCertSuffix p_chk c_chk k_chk M CQ KQ) (evMidState nW cW v tw)
          (if ok then 0 else 1) st'
          (C * (nW.length + cW.length + v.length + tw.length + 2) ^ D) := by
  obtain ⟨Cc, Dc, hCert⟩ := evalCertCertPhase_spec p₁ p_chk cw₁ kw₁ ct₁ kt₁ c_chk k_chk CQ KQ hp_chk
  obtain ⟨Ce, De, hEval⟩ := evalCertEvalPhase_spec M
  refine ⟨Cc + Ce + 2, max Dc De, fun nW cW v tw => ?_⟩
  let Q := nW.length + cW.length + v.length + tw.length + 2
  have hQ2 : 2 ≤ Q := by omega
  have hQ_dc : Q ^ Dc ≤ Q ^ max Dc De := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hQ_de : Q ^ De ≤ Q ^ max Dc De := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hQ1 : 1 ≤ Q ^ max Dc De := Nat.one_le_pow _ _ (by omega)
  have hc := hCert nW cW v tw
  dsimp only at hc ⊢
  dsimp only [evalCertSuffix]
  cases ht : tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁
      (pairPacket (List.replicate (CQ * (nW.length + 1) ^ KQ) true) cW) tw with
  | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hc ⊢
      rcases hc with ⟨st1, e1⟩
      refine ⟨st1, sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) st1)) ?_⟩
      calc Cc * Q ^ Dc + 1 ≤ Cc * Q ^ max Dc De + Q ^ max Dc De :=
            Nat.add_le_add (Nat.mul_le_mul_left Cc hQ_dc) hQ1
        _ = (Cc + 1) * Q ^ max Dc De := by ring
        _ ≤ (Cc + Ce + 2) * Q ^ max Dc De := Nat.mul_le_mul_right _ (by omega)
  | true =>
      simp only [ht, ↓reduceIte, Bool.true_and] at hc ⊢
      obtain ⟨st2, e2⟩ := hEval nW v tw
      dsimp only at e2
      have hsub : nW.length + v.length + tw.length + 2 ≤ Q := by dsimp [Q]; omega
      have he_bd : Ce * (nW.length + v.length + tw.length + 2) ^ De ≤ Ce * Q ^ max Dc De :=
        le_trans (Nat.mul_le_mul_left Ce (Nat.pow_le_pow_left hsub De))
          (Nat.mul_le_mul_left Ce hQ_de)
      have htot : Cc * Q ^ Dc + Ce * (nW.length + v.length + tw.length + 2) ^ De ≤
          (Cc + Ce + 2) * Q ^ max Dc De := by
        calc _ ≤ Cc * Q ^ max Dc De + Ce * Q ^ max Dc De :=
              Nat.add_le_add (Nat.mul_le_mul_left Cc hQ_dc) he_bd
          _ = (Cc + Ce) * Q ^ max Dc De := by ring
          _ ≤ (Cc + Ce + 2) * Q ^ max Dc De := Nat.mul_le_mul_right _ (by omega)
      cases hok : match unpackPairProof tw with
          | none => false
          | some (tbl, _) =>
              decide (M.eval
                (fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false)
                (pairPacket nW v) = some true) with
      | false =>
          simp only [hok, Bool.false_eq_true, ↓reduceIte] at e2 ⊢
          exact ⟨st2, sb_weaken (sb_seq2_0 hc e2) htot⟩
      | true =>
          simp only [hok, ↓reduceIte] at e2 ⊢
          exact ⟨st2, sb_weaken (sb_seq2_0 hc e2) htot⟩

private theorem evalCertVer_compile (p₁ p_chk : BinaryMachine.Program)
    (cw₁ kw₁ ct₁ kt₁ c_chk k_chk : Nat) (M : ClockedOracleMachine) (cw kw CQ KQ : Nat)
    (hp_chk : ∀ mc tw, BinaryMachine.evaluate p_chk (pairPacket mc tw)
      (bmClock c_chk k_chk (pairPacket mc tw)) = some (tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁ mc tw)) :
    ∃ (pE : BinaryMachine.Program) (ce ke : Nat), ∀ xN w : Word,
      BinaryMachine.evaluate pE (pairPacket xN w) (bmClock ce ke (pairPacket xN w)) =
        some (evalCertVerPred p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ xN w) := by
  obtain ⟨Cp, Dp, hPre⟩ := evalCertPrefix_spec cw kw
  obtain ⟨Cs, Ds, hSuf⟩ := evalCertSuffix_spec p₁ p_chk cw₁ kw₁ ct₁ kt₁ c_chk k_chk M CQ KQ hp_chk
  let B_E : StackBlock 40 2 :=
    sbSeq2 (evalCertPrefix cw kw)
      (sbSeq2 (evalCertSuffix p_chk c_chk k_chk M CQ KQ) (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2)))
      (sbRet (0 : Fin 2))
  refine sbCompilePairDecider 25 B_E
    (evalCertVerPred p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ) (Cp + Cs + 10) (max Dp Ds) (fun xN w => ?_)
  let Q := xN.length + w.length + 2
  have hQ2 : 2 ≤ Q := by omega
  have hQ_dp : Q ^ Dp ≤ Q ^ max Dp Ds := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hQ_ds : Q ^ Ds ≤ Q ^ max Dp Ds := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hQ1 : 1 ≤ Q ^ max Dp Ds := Nat.one_le_pow _ _ (by omega)
  have hpre := hPre xN w
  dsimp only at hpre
  cases hup1 : unpackPairProof w with
  | none =>
      simp only [hup1] at hpre
      rcases hpre with ⟨st1, e1⟩
      have hpred : evalCertVerPred p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ xN w = false := by
        simp [evalCertVerPred, hup1]
      rw [hpred]
      refine ⟨st1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) st1)) ?_⟩
      calc Cp * Q ^ Dp + 1 ≤ Cp * Q ^ max Dp Ds + 1 * Q ^ max Dp Ds :=
            Nat.add_le_add (Nat.mul_le_mul_left Cp hQ_dp) (by omega)
        _ = (Cp + 1) * Q ^ max Dp Ds := by ring
        _ ≤ (Cp + Cs + 10) * Q ^ max Dp Ds := Nat.mul_le_mul_right _ (by omega)
  | some pr1 =>
      rcases pr1 with ⟨ncv, tw⟩
      simp only [hup1] at hpre
      have hlen1 := unpackPairProof_len_le' hup1
      cases hup2 : unpackPairProof ncv with
      | none =>
          simp only [hup2] at hpre
          rcases hpre with ⟨st1, e1⟩
          have hpred : evalCertVerPred p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ xN w = false := by
            simp [evalCertVerPred, hup1, hup2]
          rw [hpred]
          refine ⟨st1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) st1)) ?_⟩
          calc Cp * Q ^ Dp + 1 ≤ Cp * Q ^ max Dp Ds + 1 * Q ^ max Dp Ds :=
                Nat.add_le_add (Nat.mul_le_mul_left Cp hQ_dp) (by omega)
            _ = (Cp + 1) * Q ^ max Dp Ds := by ring
            _ ≤ (Cp + Cs + 10) * Q ^ max Dp Ds := Nat.mul_le_mul_right _ (by omega)
      | some pr2 =>
          rcases pr2 with ⟨mc, v⟩
          simp only [hup2] at hpre
          have hlen2 := unpackPairProof_len_le' hup2
          cases hup3 : unpackPairProof mc with
          | none =>
              simp only [hup3] at hpre
              rcases hpre with ⟨st1, e1⟩
              have hpred : evalCertVerPred p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ xN w = false := by
                simp [evalCertVerPred, hup1, hup2, hup3]
              rw [hpred]
              refine ⟨st1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) st1)) ?_⟩
              calc Cp * Q ^ Dp + 1 ≤ Cp * Q ^ max Dp Ds + 1 * Q ^ max Dp Ds :=
                    Nat.add_le_add (Nat.mul_le_mul_left Cp hQ_dp) (by omega)
                _ = (Cp + 1) * Q ^ max Dp Ds := by ring
                _ ≤ (Cp + Cs + 10) * Q ^ max Dp Ds := Nat.mul_le_mul_right _ (by omega)
          | some pr3 =>
              rcases pr3 with ⟨nW, cW⟩
              simp only [hup3] at hpre
              have hlen3 := unpackPairProof_len_le' hup3
              by_cases hcond : pack2 nW.length cW.length = xN.length ∧
                  nW = List.replicate nW.length true ∧
                  v.length ≤ cw * (nW.length + 1) ^ kw
              · rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)] at hpre
                obtain ⟨st2, esuf⟩ := hSuf nW cW v tw
                dsimp only at esuf
                have hQ_sub : nW.length + cW.length + v.length + tw.length + 2 ≤ Q := by
                  dsimp [Q]; omega
                have hsub_bd : Cs * (nW.length + cW.length + v.length + tw.length + 2) ^ Ds ≤
                    Cs * Q ^ max Dp Ds :=
                  le_trans (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left hQ_sub Ds))
                    (Nat.mul_le_mul_left Cs hQ_ds)
                have hpred : evalCertVerPred p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ xN w =
                    (tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁
                        (pairPacket (List.replicate (CQ * (nW.length + 1) ^ KQ) true) cW) tw &&
                      match unpackPairProof tw with
                      | none => false
                      | some (tbl, _) =>
                          decide (M.eval
                            (fun q => decide (q = List.replicate q.length true) &&
                              tbl.getD q.length false)
                            (pairPacket nW v) = some true)) := by
                  dsimp only [evalCertVerPred]
                  rw [hup1]; dsimp only; rw [hup2]; dsimp only; rw [hup3]; dsimp only
                  rw [decide_eq_true hcond.1, decide_eq_true hcond.2.1, decide_eq_true hcond.2.2]
                  simp only [Bool.true_and]
                rw [hpred]
                have htot : Cp * Q ^ Dp +
                    (Cs * (nW.length + cW.length + v.length + tw.length + 2) ^ Ds + 1) ≤
                    (Cp + Cs + 10) * Q ^ max Dp Ds := by
                  calc _ ≤ Cp * Q ^ max Dp Ds + (Cs * Q ^ max Dp Ds + 1 * Q ^ max Dp Ds) :=
                        Nat.add_le_add (Nat.mul_le_mul_left Cp hQ_dp) (by omega)
                    _ = (Cp + Cs + 1) * Q ^ max Dp Ds := by ring
                    _ ≤ (Cp + Cs + 10) * Q ^ max Dp Ds := Nat.mul_le_mul_right _ (by omega)
                cases hok : tallyCertPred p₁ cw₁ kw₁ ct₁ kt₁
                    (pairPacket (List.replicate (CQ * (nW.length + 1) ^ KQ) true) cW) tw &&
                    match unpackPairProof tw with
                    | none => false
                    | some (tbl, _) =>
                        decide (M.eval
                          (fun q => decide (q = List.replicate q.length true) &&
                            tbl.getD q.length false)
                          (pairPacket nW v) = some true) with
                | false =>
                    simp only [hok, Bool.false_eq_true, ↓reduceIte] at esuf ⊢
                    exact ⟨st2, sb_weaken (sb_seq2_0 hpre (sb_seq2_1 esuf (sb_ret (0 : Fin 2) st2))) htot⟩
                | true =>
                    simp only [hok, ↓reduceIte] at esuf ⊢
                    exact ⟨st2, sb_weaken (sb_seq2_0 hpre (sb_seq2_0 esuf (sb_ret (1 : Fin 2) st2))) htot⟩
              · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcond)] at hpre
                rcases hpre with ⟨st1, e1⟩
                have hpred : evalCertVerPred p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ xN w = false := by
                  dsimp only [evalCertVerPred]
                  rw [hup1]; dsimp only; rw [hup2]; dsimp only; rw [hup3]; dsimp only
                  by_cases h1 : pack2 nW.length cW.length = xN.length
                  · by_cases h2 : nW = List.replicate nW.length true
                    · have h3 : ¬ (v.length ≤ cw * (nW.length + 1) ^ kw) :=
                        fun hv => hcond ⟨h1, h2, hv⟩
                      rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3]
                      simp only [Bool.true_and, Bool.and_false, Bool.false_and]
                    · rw [decide_eq_true h1, decide_eq_false h2]
                      simp only [Bool.true_and, Bool.false_and]
                  · rw [decide_eq_false h1]
                    simp only [Bool.false_and]
                rw [hpred]
                refine ⟨st1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) st1)) ?_⟩
                calc Cp * Q ^ Dp + 1 ≤ Cp * Q ^ max Dp Ds + 1 * Q ^ max Dp Ds :=
                      Nat.add_le_add (Nat.mul_le_mul_left Cp hQ_dp) (by omega)
                  _ = (Cp + 1) * Q ^ max Dp Ds := by ring
                  _ ≤ (Cp + Cs + 10) * Q ^ max Dp Ds := Nat.mul_le_mul_right _ (by omega)

open Classical in
/-- `evalCertTallyLang` lies in `InBM_Tally_NP` whenever `(p₁, ...)` verifies `T₁` (Hirsch
`TR26-352` Lemma 2.7). -/
theorem evalCertTally_inBM_Tally_NP (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat)
    (M : ClockedOracleMachine) (cw kw CQ KQ : Nat) :
    InBM_Tally_NP (evalCertTallyLang p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ) := by
  have hE_tally : InBM_Tally (evalCertTallyLang p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ) := by
    intro z hz
    simp only [evalCertTallyLang, Bool.and_eq_true, decide_eq_true_eq] at hz
    exact ⟨z.length, hz.1.1⟩
  refine ⟨hE_tally, ?_⟩
  obtain ⟨p_chk, c_chk, k_chk, hp_chk⟩ := buildVerifyTallyProg p₁ cw₁ kw₁ ct₁ kt₁
  obtain ⟨pE, ce, ke, hpE⟩ := evalCertVer_compile p₁ p_chk cw₁ kw₁ ct₁ kt₁ c_chk k_chk
    M cw kw CQ KQ hp_chk
  let kwE := max (max kw 1) (KQ * (kw₁ + 1)) + 1
  let cwE := 2 * (cw + 7) + 3 * CQ + CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) + 4
  refine inNP_tally_of_pairVerifier hE_tally pE cwE kwE ce ke (fun N => ?_)
  constructor
  · intro hEN
    simp only [evalCertTallyLang, List.length_replicate, decide_true, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq] at hEN
    let s := Nat.sqrt N
    let c := N - s * s
    let n := s - c
    have hcs : c ≤ s := hEN.1
    rcases hEN.2 with ⟨v, tbl, ws0, hv_bd, htbl_len, hcnt, hck0, hevM⟩
    have hN_pk : pack2 n c = N := by
      have hsq_le : s * s ≤ N := Nat.sqrt_le N
      dsimp [pack2, n, c]
      have h1 : s - c + c = s := Nat.sub_add_cancel hcs
      rw [h1]; omega
    have hn_le : n ≤ N := le_trans (pack2_le_left n c) (le_of_eq hN_pk)
    let W := cw₁ * (CQ * (N + 1) ^ KQ + 1) ^ kw₁
    have hsnd := checkTallyCert_sound p₁ cw₁ kw₁ ct₁ kt₁ 0 tbl ws0 hck0
    have hw_each : ∀ j : Nat, j < tbl.length → tbl[j]? = some true →
        ∃ w : Word, w.length = cw₁ * (0 + j + 1) ^ kw₁ ∧ w.length ≤ W ∧
          BinaryMachine.evaluate p₁ (List.replicate (0 + j) true ++ w)
            (ct₁ * (0 + j + 1) ^ kt₁) = some true := by
      intro j hj hbit
      obtain ⟨wj, hwj_eq, hwj_ev⟩ := hsnd j hj hbit
      have hj_bd : 0 + j + 1 ≤ CQ * (N + 1) ^ KQ + 1 := by
        have h1 : (n + 1) ^ KQ ≤ (N + 1) ^ KQ := Nat.pow_le_pow_left (Nat.succ_le_succ hn_le) KQ
        have h2 := Nat.mul_le_mul_left CQ h1
        calc 0 + j + 1 ≤ tbl.length := by omega
          _ = CQ * (n + 1) ^ KQ := htbl_len
          _ ≤ CQ * (N + 1) ^ KQ := h2
          _ ≤ CQ * (N + 1) ^ KQ + 1 := Nat.le_succ _
      have hwj_W : wj.length ≤ W := by
        rw [hwj_eq]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj_bd kw₁)
      exact ⟨wj, hwj_eq, hwj_W, hwj_ev⟩
    obtain ⟨ws, hws_len, hws_ck⟩ := checkTallyCert_complete p₁ cw₁ kw₁ ct₁ kt₁ 0 W tbl hw_each
    let mc := pairPacket (List.replicate n true) (List.replicate c true)
    let ncv := pairPacket mc v
    let tw := pairPacket tbl ws
    let w := pairPacket ncv tw
    have hw_bd : w.length ≤ cwE * (N + 1) ^ kwE := by
      have hmc_len : mc.length = 2 * n + c + 1 := by dsimp [mc]; rw [pairPacket_length]; simp
      have hmc_le : mc.length ≤ 3 * (N + 1) := by omega
      have h1_kw : 1 ≤ (N + 1) ^ kwE := Nat.one_le_pow _ _ (by omega)
      have hN1_kw : N + 1 ≤ (N + 1) ^ kwE := Nat.le_self_pow (by dsimp [kwE]; omega) _
      have hv_N : v.length ≤ cw * (N + 1) ^ kwE := by
        have h1 : (n + 1) ^ kw ≤ (N + 1) ^ kw := Nat.pow_le_pow_left (Nat.succ_le_succ hn_le) kw
        have h2 : (N + 1) ^ kw ≤ (N + 1) ^ kwE :=
          Nat.pow_le_pow_right (by omega) (by dsimp [kwE]; omega)
        exact le_trans hv_bd (Nat.mul_le_mul_left _ (le_trans h1 h2))
      have hncv_le : ncv.length ≤ (cw + 7) * (N + 1) ^ kwE := by
        dsimp [ncv]; rw [pairPacket_length]
        calc 2 * mc.length + v.length + 1
            ≤ 6 * (N + 1) + cw * (N + 1) ^ kwE + 1 := by omega
          _ ≤ 6 * (N + 1) ^ kwE + cw * (N + 1) ^ kwE + (N + 1) ^ kwE := by
              have := Nat.mul_le_mul_left 6 hN1_kw; omega
          _ = (cw + 7) * (N + 1) ^ kwE := by ring
      have htbl_N : tbl.length ≤ CQ * (N + 1) ^ KQ := by
        rw [htbl_len]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn_le) KQ)
      have htbl_kw : tbl.length ≤ CQ * (N + 1) ^ kwE := by
        have h1 : KQ ≤ kwE := by
          have : KQ ≤ KQ * (kw₁ + 1) := Nat.le_mul_of_pos_right KQ (by omega)
          dsimp [kwE]; omega
        exact le_trans htbl_N (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h1))
      have hW_bd : 2 * W + 1 ≤ (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) * (N + 1) ^ (KQ * kw₁) := by
        have hbase : CQ * (N + 1) ^ KQ + 1 ≤ (CQ + 1) * (N + 1) ^ KQ := by
          have := Nat.one_le_pow KQ (N + 1) (by omega)
          calc CQ * (N + 1) ^ KQ + 1 ≤ CQ * (N + 1) ^ KQ + (N + 1) ^ KQ := by omega
            _ = (CQ + 1) * (N + 1) ^ KQ := by ring
        have hpow := Nat.pow_le_pow_left hbase kw₁
        rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
        have h1 : 1 ≤ (N + 1) ^ (KQ * kw₁) := Nat.one_le_pow _ _ (by omega)
        calc 2 * W + 1 = 2 * (cw₁ * (CQ * (N + 1) ^ KQ + 1) ^ kw₁) + 1 := rfl
          _ ≤ 2 * (cw₁ * ((CQ + 1) ^ kw₁ * (N + 1) ^ (KQ * kw₁))) + 1 := by
              exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left cw₁ hpow))
          _ ≤ 2 * cw₁ * (CQ + 1) ^ kw₁ * (N + 1) ^ (KQ * kw₁) + (N + 1) ^ (KQ * kw₁) := by
              have hmul : 2 * (cw₁ * ((CQ + 1) ^ kw₁ * (N + 1) ^ (KQ * kw₁))) =
                  2 * cw₁ * (CQ + 1) ^ kw₁ * (N + 1) ^ (KQ * kw₁) := by ring
              omega
          _ = (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) * (N + 1) ^ (KQ * kw₁) := by ring
      have hws_bd : ws.length ≤ CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) * (N + 1) ^ kwE := by
        have hcnt_le : tbl.count true ≤ CQ * (N + 1) ^ KQ :=
          le_trans (List.count_le_length) htbl_N
        have hmul := Nat.mul_le_mul hcnt_le hW_bd
        have hexp : KQ + KQ * kw₁ = KQ * (kw₁ + 1) := by ring
        have hpow : (N + 1) ^ (KQ * (kw₁ + 1)) ≤ (N + 1) ^ kwE :=
          Nat.pow_le_pow_right (by omega) (by dsimp [kwE]; omega)
        calc ws.length ≤ tbl.count true * (2 * W + 1) := hws_len
          _ ≤ (CQ * (N + 1) ^ KQ) * ((2 * cw₁ * (CQ + 1) ^ kw₁ + 1) * (N + 1) ^ (KQ * kw₁)) := hmul
          _ = CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) * ((N + 1) ^ KQ * (N + 1) ^ (KQ * kw₁)) := by ring
          _ = CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) * (N + 1) ^ (KQ * (kw₁ + 1)) := by
              rw [← Nat.pow_add, hexp]
          _ ≤ CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) * (N + 1) ^ kwE :=
              Nat.mul_le_mul_left _ hpow
      have htw_bd : tw.length ≤ (3 * CQ + CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) + 1) * (N + 1) ^ kwE := by
        dsimp [tw]; rw [pairPacket_length]
        calc 2 * tbl.length + ws.length + 1
            ≤ 2 * (CQ * (N + 1) ^ kwE) +
                CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) * (N + 1) ^ kwE + (N + 1) ^ kwE := by omega
          _ ≤ (3 * CQ + CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) + 1) * (N + 1) ^ kwE := by
              have hq : CQ * (N + 1) ^ kwE ≥ 0 := Nat.zero_le _
              calc _ = (2 * CQ + CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) + 1) * (N + 1) ^ kwE := by
                      ring
                _ ≤ (3 * CQ + CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) + 1) * (N + 1) ^ kwE :=
                    Nat.mul_le_mul_right _ (by omega)
      dsimp [w]; rw [pairPacket_length]
      calc 2 * ncv.length + tw.length + 1
          ≤ 2 * ((cw + 7) * (N + 1) ^ kwE) +
              (3 * CQ + CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) + 1) * (N + 1) ^ kwE +
              (N + 1) ^ kwE := by omega
        _ = (2 * (cw + 7) + (3 * CQ + CQ * (2 * cw₁ * (CQ + 1) ^ kw₁ + 1) + 1) + 1) *
              (N + 1) ^ kwE := by ring
        _ ≤ cwE * (N + 1) ^ kwE := Nat.mul_le_mul_right _ (by dsimp [cwE]; omega)
    have hv_bd' : v.length ≤ cw * (n + 1) ^ kw := by simpa [n, c, s] using hv_bd
    have htbl_len' : tbl.length = CQ * (n + 1) ^ KQ := by simpa [n, c, s] using htbl_len
    have hcnt' : c ≤ tbl.count true := by simpa [n, c, s] using hcnt
    have hevM' : M.eval (fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false)
        (pairPacket (List.replicate n true) v) = some true := by simpa [n, c, s] using hevM
    refine ⟨w, hw_bd, ?_⟩
    rw [hpE (List.replicate N true) w]
    dsimp only [evalCertVerPred, w, ncv, mc, tw]
    rw [unpackPairProof_pairPacket]; dsimp only
    rw [unpackPairProof_pairPacket]; dsimp only
    rw [unpackPairProof_pairPacket]; dsimp only
    simp only [List.length_replicate, hN_pk, decide_true, Bool.true_and]
    rw [decide_eq_true hv_bd']
    simp only [tallyCertPred, unpackPairProof_pairPacket, List.length_replicate,
      htbl_len', decide_eq_true hcnt', hws_ck, decide_true, Bool.true_and]
    rw [decide_eq_true hevM']
  · rintro ⟨w, _, hev⟩
    rw [hpE (List.replicate N true) w] at hev
    simp only [evalCertVerPred, Option.some.injEq] at hev
    cases hup1 : unpackPairProof w with
    | none => simp [hup1] at hev
    | some pr1 =>
        rcases pr1 with ⟨ncv, tw⟩
        simp only [hup1] at hev
        cases hup2 : unpackPairProof ncv with
        | none => simp [hup2] at hev
        | some pr2 =>
            rcases pr2 with ⟨mc, v⟩
            simp only [hup2] at hev
            cases hup3 : unpackPairProof mc with
            | none => simp [hup3] at hev
            | some pr3 =>
                rcases pr3 with ⟨nW, cW⟩
                simp only [hup3, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hev
                rcases hev with ⟨⟨⟨⟨hpk, hn_rep⟩, hv_bd⟩, htpred⟩, hevM⟩
                simp only [tallyCertPred, unpackPairProof_pairPacket] at htpred
                cases hup4 : unpackPairProof tw with
                | none => simp [hup4] at htpred
                | some pr4 =>
                    rcases pr4 with ⟨tbl, ws⟩
                    simp only [hup4, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq]
                      at htpred hevM
                    rcases htpred with ⟨⟨htbl_len, hc_le⟩, hck⟩
                    rw [← hpk, evalCertTallyLang_pack2]
                    rw [decide_eq_true_eq]
                    refine ⟨v, tbl, ws, hv_bd, htbl_len, hc_le, hck, ?_⟩
                    simpa only [← hn_rep] using hevM

private lemma countP_range_decide_le :
    ∀ m c₀ : Nat, c₀ ≤ m → (List.range m).countP (fun t => decide (t + 1 ≤ c₀)) = c₀
  | 0, c₀, h => by
      have hc0 : c₀ = 0 := by omega
      subst hc0; simp
  | k + 1, c₀, h => by
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
      by_cases hc : c₀ = k + 1
      · subst hc
        have hlen : (List.range k).countP (fun t => decide (t + 1 ≤ k + 1)) = k := by
          have hall : ∀ t ∈ List.range k, decide (t + 1 ≤ k + 1) = true := fun t ht => by
            rw [List.mem_range] at ht; simp; omega
          rw [List.countP_eq_length.mpr hall, List.length_range]
        rw [hlen]; simp
      · have hk : c₀ ≤ k := by omega
        have hih := countP_range_decide_le k c₀ hk
        rw [hih]; simp [show ¬ (k + 1 ≤ c₀) by omega]

private lemma countP_range_succ_shift (m : Nat) (f : Nat → Bool) :
    (List.range (m + 1)).countP f =
      (if f 0 then 1 else 0) + (List.range m).countP (fun t => f (t + 1)) := by
  induction m generalizing f with
  | zero => simp
  | succ k ihk =>
      conv_lhs =>
        rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ihk]
      conv_rhs =>
        rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
      cases f (k + 1) with
      | false => simp
      | true => simp; omega

private def sbPack2Ones (k : Nat) (rM rC rOut rTmp1 rTmp2 rTmp3 rScr : Fin k) : StackBlock k 1 :=
  sbSeq1 (sbPack2Len k rM rC rTmp1 rTmp2 rTmp3 rScr)
    (sbSeq1 (sbPushLenOnes k rTmp1 rOut rScr) (sbClear k rTmp1))

private theorem sb_pack2Ones {k : Nat} {rM rC rOut rTmp1 rTmp2 rTmp3 rScr : Fin k}
    (hnodup : ([rM, rC, rOut, rTmp1, rTmp2, rTmp3, rScr].map Fin.val).Nodup)
    (st : SBState k) (ho : st rOut = []) (ht1 : st rTmp1 = []) (ht2 : st rTmp2 = [])
    (ht3 : st rTmp3 = []) (hs : st rScr = []) :
    SB (sbPack2Ones k rM rC rOut rTmp1 rTmp2 rTmp3 rScr) st 0
      (sbUpd st rOut (List.replicate (pack2 (st rM).length (st rC).length) true))
      (20 * ((st rM).length + (st rC).length + 2) ^ 2 +
        9 * pack2 (st rM).length (st rC).length + 10) := by
  have hnodup_p : ([rM, rC, rTmp1, rTmp2, rTmp3, rScr].map Fin.val).Nodup := by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup ⊢
    rcases hnodup with ⟨⟨hMC, _, hMT1, hMT2, hMT3, hMS⟩,
      ⟨_, hCT1, hCT2, hCT3, hCS⟩, _, ⟨hT12, hT13, hT1S⟩, ⟨hT23, hT2S⟩, hT3S⟩
    exact ⟨⟨hMC, hMT1, hMT2, hMT3, hMS⟩, ⟨hCT1, hCT2, hCT3, hCS⟩,
      ⟨hT12, hT13, hT1S⟩, ⟨hT23, hT2S⟩, hT3S⟩
  have hne : rTmp1 ≠ rOut ∧ rTmp1 ≠ rScr ∧ rOut ≠ rScr := by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
    rcases hnodup with ⟨_, _, ⟨hOT1, _, _, hOS⟩, ⟨_, _, hT1S⟩, _, _⟩
    exact ⟨fun h => hOT1 (congrArg Fin.val h).symm,
      fun h => hT1S (congrArg Fin.val h), fun h => hOS (congrArg Fin.val h)⟩
  obtain ⟨s1, e1, hs1_len, hs1_eq⟩ := sb_pack2Len hnodup_p st ht1 ht2 ht3 hs
  have hs1_O : s1 rOut = [] := by rw [hs1_eq rOut hne.1.symm, ho]
  have hs1_S : s1 rScr = [] := by rw [hs1_eq rScr hne.2.1.symm, hs]
  have e2 := sb_pushLenOnes hne.1 hne.2.1 hne.2.2 s1 hs1_S
  let s2 := sbUpd s1 rOut (List.replicate (s1 rTmp1).length true ++ s1 rOut)
  have e3 := sb_clear rTmp1 s2
  have hs_fin : sbUpd s2 rTmp1 [] =
      sbUpd st rOut (List.replicate (pack2 (st rM).length (st rC).length) true) := by
    funext r
    by_cases h1 : r = rTmp1
    · rw [h1, sbUpd_self, sbUpd_val_ne _ _ (fun h => hne.1 (Fin.ext h)), ht1]
    · rw [sbUpd_val_ne _ _ (fun h => h1 (Fin.ext h))]
      by_cases h2 : r = rOut
      · rw [h2]; dsimp [s2]; rw [sbUpd_self, hs1_O, List.append_nil, hs1_len, sbUpd_self]
      · dsimp [s2]
        rw [sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h)), hs1_eq r h1,
          sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h))]
  have h2_cost : 7 * (s1 rTmp1).length + 7 + (2 * (s2 rTmp1).length + 2) ≤
      9 * pack2 (st rM).length (st rC).length + 9 := by
    have hs2_T1 : s2 rTmp1 = s1 rTmp1 := by
      dsimp [s2]; exact sbUpd_val_ne _ _ (fun h => hne.1 (Fin.ext h))
    rw [hs2_T1, hs1_len]; omega
  rw [← hs_fin]
  refine sb_weaken (sb_seq1 e1 (sb_seq1 e2 e3)) ?_
  omega

private abbrev csX : Fin 25 := ⟨12, by omega⟩
private abbrev csTbl : Fin 25 := ⟨13, by omega⟩
private abbrev csC : Fin 25 := ⟨14, by omega⟩
private abbrev csCnt : Fin 25 := ⟨15, by omega⟩
private abbrev csIdx : Fin 25 := ⟨16, by omega⟩
private abbrev csFlag : Fin 25 := ⟨17, by omega⟩
private abbrev csRem : Fin 25 := ⟨18, by omega⟩
private abbrev csT1 : Fin 25 := ⟨19, by omega⟩
private abbrev csT2 : Fin 25 := ⟨20, by omega⟩
private abbrev csScr : Fin 25 := ⟨21, by omega⟩
private abbrev csTcp : Fin 25 := ⟨22, by omega⟩
private abbrev csO1 : Fin 25 := ⟨23, by omega⟩
private abbrev csO2 : Fin 25 := ⟨24, by omega⟩

private def csState (x tbl c cnt rem : Word) : SBState 25 :=
  fun r : Fin 25 =>
    if r.val = 12 then x else if r.val = 13 then tbl else if r.val = 14 then c else
      if r.val = 15 then cnt else if r.val = 18 then rem else []

private def csStepBlock : StackBlock 25 2 :=
  let body : StackBlock 25 2 :=
    sbSeq1 (.push csC true)
      (sbSeq1 (sbPack2Len 25 csX csC csIdx csT1 csT2 csScr)
        (sbSeq1 (sbCopyWord 25 csTbl csTcp csScr)
          (sbSeq2 (sbIndexBoolList 25 csIdx csTcp csFlag)
            (sbSeq1 (.push csCnt true) (sbRet (1 : Fin 2)))
            (sbRet (1 : Fin 2)))))
  sbIfPop csRem (sbRet (0 : Fin 2)) body body

private def csMainBlock : StackBlock 25 2 :=
  sbSeq1 (sbCopyWord 25 csX csO1 csScr)
    (sbSeq2 (sbAllTrueDestr 25 csO1 csO2)
      (sbSeq1 (sbCopyWord 25 csX csRem csScr)
        (sbSeq1 (.loop csStepBlock)
          (sbSeq1 (.push csX true)
            (sbSeq1 (.push csCnt true)
              (sbSeq1 (sbPack2Len 25 csX csCnt csIdx csT1 csT2 csScr)
                (sbSeq1 (sbCopyWord 25 csTbl csTcp csScr)
                  (sbSeq2 (sbIndexBoolList 25 csIdx csTcp csFlag)
                    (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2)))))))))
      (sbRet (0 : Fin 2)))

private theorem csLoop_spec (x tbl : Word) :
    ∀ (rem c cnt : Word), c.length + rem.length = x.length →
      SB (.loop csStepBlock) (csState x tbl c cnt rem) 0
        (csState x tbl (List.replicate rem.length true ++ c)
          (List.replicate ((List.range rem.length).countP
            (fun t => tbl.getD (pack2 x.length (c.length + t + 1)) false)) true ++ cnt) [])
        (rem.length * (150 * (x.length + 2) ^ 2 + 10 * tbl.length + 60) + 2) := by
  intro rem
  induction rem with
  | nil =>
      intro c cnt _
      have he : csState x tbl c cnt [] csRem = [] := by simp [csState]
      have e_exit : SB csStepBlock (csState x tbl c cnt []) 0 (csState x tbl c cnt []) 2 := by
        dsimp only [csStepBlock]; exact sb_ifPop_empty he (sb_ret (0 : Fin 2) _)
      simpa using sb_loop_exit e_exit
  | cons b tl ih =>
      intro c cnt hlen
      let s0 := csState x tbl c cnt (b :: tl)
      have hs0_rem : s0 csRem = b :: tl := by simp [s0, csState]
      let s1 := sbUpd s0 csRem tl
      have hs1_eq : s1 = csState x tbl c cnt tl := by
        funext r; by_cases h18 : r.val = 18
        · have hr : r = csRem := Fin.ext h18; rw [hr]; simp [s1, csState]
        · dsimp [s1]; rw [sbUpd_val_ne _ _ h18]; simp [s0, csState, h18]
      let s2 := sbUpd s1 csC (true :: s1 csC)
      have hs2_eq : s2 = csState x tbl (true :: c) cnt tl := by
        funext r; by_cases h14 : r.val = 14
        · have hr : r = csC := Fin.ext h14
          rw [hr]; dsimp [s2]; rw [sbUpd_self, hs1_eq]; simp [csState]
        · dsimp [s2]; rw [sbUpd_val_ne _ _ h14, hs1_eq]; simp [csState, h14]
      have e_pushC := sb_push csC true s1
      have hs2_Idx : s2 csIdx = [] := by rw [hs2_eq]; simp [csState]
      have hs2_T1 : s2 csT1 = [] := by rw [hs2_eq]; simp [csState]
      have hs2_T2 : s2 csT2 = [] := by rw [hs2_eq]; simp [csState]
      have hs2_Scr : s2 csScr = [] := by rw [hs2_eq]; simp [csState]
      obtain ⟨s3, e_pk, hs3_len, hs3_other⟩ := sb_pack2Len (k := 25) (rM := csX) (rC := csC)
        (rOut := csIdx) (rTmp1 := csT1) (rTmp2 := csT2) (rScr := csScr)
        (by decide) s2 hs2_Idx hs2_T1 hs2_T2 hs2_Scr
      have hs2_X : s2 csX = x := by rw [hs2_eq]; simp [csState]
      have hs2_C : s2 csC = true :: c := by rw [hs2_eq]; simp [csState]
      rw [hs2_X, hs2_C, List.length_cons] at hs3_len e_pk
      have hs3_Scr : s3 csScr = [] := by rw [hs3_other csScr (by decide), hs2_Scr]
      have hs3_Tbl : s3 csTbl = tbl := by
        rw [hs3_other csTbl (by decide), hs2_eq]; simp [csState]
      have e_cp := sb_copyWord (k := 25) (src := csTbl) (dst := csTcp) (scr := csScr)
        (by decide) (by decide) (by decide) s3 hs3_Scr
      let s4 := sbUpd s3 csTcp (s3 csTbl ++ s3 csTcp)
      have hs4_Flag : s4 csFlag = [] := by
        dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3_other csFlag (by decide), hs2_eq]
        simp [csState]
      have hs4_Tcp : s4 csTcp = tbl := by
        dsimp [s4]; rw [sbUpd_self, hs3_Tbl, hs3_other csTcp (by decide), hs2_eq]; simp [csState]
      have hs4_Idx : s4 csIdx = s3 csIdx := by
        dsimp [s4]; exact sbUpd_val_ne _ _ (by decide)
      have e_idx := sb_indexBoolList (k := 25) (rIdx := csIdx) (rLst := csTcp) (rFlag := csFlag)
        (by decide) (by decide) (by decide) s4 hs4_Flag
      rw [hs4_Tcp, hs4_Idx, hs3_len] at e_idx
      let s5 := sbUpd (sbUpd s4 csIdx []) csTcp []
      have hs5_eq : s5 = csState x tbl (true :: c) cnt tl := by
        funext r
        by_cases h22 : r.val = 22
        · have hr : r = csTcp := Fin.ext h22; rw [hr]; simp [s5, csState]
        · dsimp [s5]; rw [sbUpd_val_ne _ _ h22]
          by_cases h16 : r.val = 16
          · have hr : r = csIdx := Fin.ext h16; rw [hr]; simp [csState]
          · have hr16 : r ≠ csIdx := fun he => h16 (congrArg Fin.val he)
            rw [sbUpd_val_ne _ _ h16]; dsimp [s4]; rw [sbUpd_val_ne _ _ h22, hs3_other r hr16]
            rw [hs2_eq]
      have hc_bd : c.length + 1 ≤ x.length := by simp at hlen; omega
      have hpk_bd : pack2 x.length (c.length + 1) ≤ 5 * (x.length + 2) ^ 2 := by
        dsimp [pack2]
        have h1 : (x.length + (c.length + 1)) ≤ 2 * (x.length + 2) := by omega
        have h2 := Nat.mul_le_mul h1 h1
        have : 2 * (x.length + 2) * (2 * (x.length + 2)) = 4 * (x.length + 2) ^ 2 := by ring
        have hsq : x.length + 2 ≤ (x.length + 2) ^ 2 := Nat.le_self_pow (by omega) _
        omega
      have hstep_cost : 1 + (1 + (20 * (x.length + (c.length + 1) + 2) ^ 2 +
          ((7 * (s3 csTbl).length + 5) +
            ((3 * pack2 x.length (c.length + 1) + 2 * tbl.length + 9) + 2)))) ≤
          150 * (x.length + 2) ^ 2 + 10 * tbl.length + 60 := by
        rw [hs3_Tbl]
        have hxc : x.length + (c.length + 1) + 2 ≤ 2 * (x.length + 2) := by omega
        have hxc2 : (x.length + (c.length + 1) + 2) ^ 2 ≤ 4 * (x.length + 2) ^ 2 := by
          calc _ ≤ (2 * (x.length + 2)) ^ 2 := Nat.pow_le_pow_left hxc 2
            _ = 4 * (x.length + 2) ^ 2 := by ring
        omega
      have hif_step : ∀ {B0 body : StackBlock 25 2} {st' : SBState 25} {bd : Nat},
          SB body s1 (1 : Fin 2) st' bd →
          SB (sbIfPop csRem B0 body body) s0 (1 : Fin 2) st' (1 + bd) := by
        intro B0 body st' bd hB
        cases b with
        | false => exact sb_ifPop_false hs0_rem hB
        | true => exact sb_ifPop_true hs0_rem hB
      have hcnt_step : (List.range (b :: tl).length).countP
          (fun t => tbl.getD (pack2 x.length (c.length + t + 1)) false) =
          (if tbl.getD (pack2 x.length (c.length + 1)) false then 1 else 0) +
            (List.range tl.length).countP
              (fun t => tbl.getD (pack2 x.length ((true :: c).length + t + 1)) false) := by
        rw [List.length_cons, countP_range_succ_shift tl.length]
        simp only [Nat.add_zero, List.length_cons]
        congr 1; refine List.countP_congr (fun t _ => by simp only [show c.length + (t + 1) + 1 =
          c.length + 1 + t + 1 by omega])
      have htl_cost : (b :: tl).length * (150 * (x.length + 2) ^ 2 + 10 * tbl.length + 60) + 2 =
          (150 * (x.length + 2) ^ 2 + 10 * tbl.length + 60) +
            (tl.length * (150 * (x.length + 2) ^ 2 + 10 * tbl.length + 60) + 2) := by
        simp only [List.length_cons]; ring
      have hrep_c : List.replicate tl.length true ++ (true :: c) =
          List.replicate (b :: tl).length true ++ c := by
        rw [List.length_cons, List.replicate_add]; simp
      rw [htl_cost]
      cases hbit : tbl.getD (pack2 x.length (c.length + 1)) false with
      | false =>
          simp only [hbit, Bool.false_eq_true, ↓reduceIte] at e_idx hcnt_step
          have e_step : SB csStepBlock s0 (1 : Fin 2) s5
              (150 * (x.length + 2) ^ 2 + 10 * tbl.length + 60) :=
            sb_weaken (hif_step (sb_seq1 e_pushC (sb_seq1 e_pk (sb_seq1 e_cp
              (sb_seq2_1 e_idx (sb_ret (1 : Fin 2) s5)))))) (by omega)
          have e_rest := ih (true :: c) cnt (by simp only [List.length_cons] at hlen ⊢; omega)
          rw [← hs5_eq] at e_rest
          have hfin := sb_loop_step e_step e_rest
          have hcnt0 : 0 + (List.range tl.length).countP (fun t =>
              tbl.getD (pack2 x.length ((true :: c).length + t + 1)) false) =
              (List.range (b :: tl).length).countP (fun t =>
                tbl.getD (pack2 x.length (c.length + t + 1)) false) := by
            rw [hcnt_step]
          rw [Nat.zero_add] at hcnt0
          rwa [hrep_c, hcnt0] at hfin
      | true =>
          simp only [hbit, ↓reduceIte] at e_idx hcnt_step
          have e_pushCnt := sb_push csCnt true s5
          let s6 := sbUpd s5 csCnt (true :: s5 csCnt)
          have hs6_eq : s6 = csState x tbl (true :: c) (true :: cnt) tl := by
            funext r; by_cases h15 : r.val = 15
            · have hr : r = csCnt := Fin.ext h15
              rw [hr]; dsimp [s6]; rw [sbUpd_self, hs5_eq]; simp [csState]
            · dsimp [s6]; rw [sbUpd_val_ne _ _ h15, hs5_eq]; simp [csState, h15]
          have e_step : SB csStepBlock s0 (1 : Fin 2) s6
              (150 * (x.length + 2) ^ 2 + 10 * tbl.length + 60) :=
            sb_weaken (hif_step (sb_seq1 e_pushC (sb_seq1 e_pk (sb_seq1 e_cp
              (sb_seq2_0 e_idx (sb_seq1 e_pushCnt (sb_ret (1 : Fin 2) s6))))))) hstep_cost
          have e_rest := ih (true :: c) (true :: cnt)
            (by simp only [List.length_cons] at hlen ⊢; omega)
          rw [← hs6_eq] at e_rest
          have hfin := sb_loop_step e_step e_rest
          have hrep_cnt : List.replicate ((List.range tl.length).countP (fun t =>
              tbl.getD (pack2 x.length ((true :: c).length + t + 1)) false)) true ++ (true :: cnt) =
              List.replicate ((List.range (b :: tl).length).countP (fun t =>
                tbl.getD (pack2 x.length (c.length + t + 1)) false)) true ++ cnt := by
            rw [hcnt_step, Nat.add_comm 1 _, List.replicate_add]; simp
          rwa [hrep_c, hrep_cnt] at hfin

/-- `T₁` is polynomial-time Turing reducible to its census tally language `censusTallyLang T₁`. -/
theorem inBM_P_Lang_census_self {T₁ : Word → Bool} (hT₁ : InBM_Tally T₁) :
    InBM_P_Lang (censusTallyLang T₁) T₁ := by
  let fn : Word → Word → Bool := fun x tbl =>
    decide (x = List.replicate x.length true) &&
      tbl.getD (pack2 (x.length + 1)
        ((List.range x.length).countP
          (fun t => tbl.getD (pack2 x.length (t + 1)) false) + 1)) false
  have hcomp : ∃ (p_dec : BinaryMachine.Program) (cd kd : Nat), ∀ x tbl : Word,
      BinaryMachine.evaluate p_dec (pairPacket x tbl) (bmClock cd kd (pairPacket x tbl)) =
        some (fn x tbl) := by
    refine sbCompilePairDecider 10 csMainBlock fn 500 3 (fun x tbl => ?_)
    let Q := x.length + tbl.length + 2
    have hQ2 : 2 ≤ Q := by omega
    have hQ1 : Q ≤ Q ^ 3 := Nat.le_self_pow (by omega) Q
    have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    let st0 : SBState 25 := fun r => if r.val = 12 then x else if r.val = 13 then tbl else []
    have hst0_eq : st0 = csState x tbl [] [] [] := by
      funext r; dsimp [st0, csState]
      by_cases h12 : r.val = 12
      · simp [h12]
      · by_cases h13 : r.val = 13 <;> simp [h12, h13]
    dsimp only [csMainBlock]
    have e_cp1 := sb_copyWord (k := 25) (src := csX) (dst := csO1) (scr := csScr)
      (by decide) (by decide) (by decide) st0 (by simp [st0])
    let s1 := sbUpd st0 csO1 (st0 csX ++ st0 csO1)
    have hs1_O1 : s1 csO1 = x := by dsimp [s1]; rw [sbUpd_self]; simp [st0]
    have hs1_clear : sbUpd s1 csO1 [] = st0 := by
      funext r; by_cases h23 : r.val = 23
      · have hr : r = csO1 := Fin.ext h23; rw [hr, sbUpd_self]; simp [st0]
      · dsimp [s1]; rw [sbUpd_val_ne _ _ h23, sbUpd_val_ne _ _ h23]
    have e_at := sb_allTrueDestr (k := 25) (rIn := csO1) (rFlag := csO2)
      (by decide) s1 (by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; simp [st0])
    rw [hs1_O1, hs1_clear] at e_at
    by_cases hx : x = List.replicate x.length true
    · rw [decide_eq_true hx] at e_at
      have hfn : fn x tbl = tbl.getD (pack2 (x.length + 1)
          ((List.range x.length).countP (fun t => tbl.getD (pack2 x.length (t + 1)) false) + 1))
          false := by
        dsimp only [fn]; rw [decide_eq_true hx, Bool.true_and]
      rw [hfn]
      have e_cp2 := sb_copyWord (k := 25) (src := csX) (dst := csRem) (scr := csScr)
        (by decide) (by decide) (by decide) st0 (by simp [st0])
      let s2 := sbUpd st0 csRem (st0 csX ++ st0 csRem)
      have hs2_eq : s2 = csState x tbl [] [] x := by
        funext r; by_cases h18 : r.val = 18
        · have hr : r = csRem := Fin.ext h18; rw [hr]; simp [s2, st0, csState]
        · dsimp [s2]; rw [sbUpd_val_ne _ _ h18, hst0_eq]; simp [csState, h18]
      have e_lp := csLoop_spec x tbl x [] [] (by simp)
      rw [← hs2_eq] at e_lp
      simp only [List.append_nil, List.length_nil, Nat.zero_add] at e_lp
      let c₀ := (List.range x.length).countP (fun t => tbl.getD (pack2 x.length (t + 1)) false)
      let s3 := csState x tbl (List.replicate x.length true) (List.replicate c₀ true) []
      have e_px := sb_push csX true s3
      let s4 := sbUpd s3 csX (true :: s3 csX)
      have e_pcnt := sb_push csCnt true s4
      let s5 := sbUpd s4 csCnt (true :: s4 csCnt)
      have hs5_eq : s5 = sbUpd
          (csState x tbl (List.replicate x.length true) (true :: List.replicate c₀ true) [])
          csX (true :: x) := by
        funext r; by_cases h15 : r.val = 15
        · have hr : r = csCnt := Fin.ext h15; rw [hr]; dsimp [s5, s4]; rw [sbUpd_self,
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; simp [s3, csState]
        · by_cases h12 : r.val = 12
          · have hr : r = csX := Fin.ext h12; rw [hr]; dsimp [s5, s4]
            rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]; simp [s3, csState]
          · dsimp [s5, s4]; rw [sbUpd_val_ne _ _ h15, sbUpd_val_ne _ _ h12, sbUpd_val_ne _ _ h12]
            simp [s3, csState, h15, h12]
      have hs5_X : s5 csX = true :: x := by rw [hs5_eq]; simp
      have hs5_Cnt : s5 csCnt = true :: List.replicate c₀ true := by
        rw [hs5_eq, sbUpd_val_ne _ _ (by decide)]; simp [csState]
      have hs5_Tbl : s5 csTbl = tbl := by
        rw [hs5_eq, sbUpd_val_ne _ _ (by decide)]; simp [csState]
      have hs5_Idx : s5 csIdx = [] := by
        rw [hs5_eq, sbUpd_val_ne _ _ (by decide)]; simp [csState]
      have hs5_T1 : s5 csT1 = [] := by
        rw [hs5_eq, sbUpd_val_ne _ _ (by decide)]; simp [csState]
      have hs5_T2 : s5 csT2 = [] := by
        rw [hs5_eq, sbUpd_val_ne _ _ (by decide)]; simp [csState]
      have hs5_Scr : s5 csScr = [] := by
        rw [hs5_eq, sbUpd_val_ne _ _ (by decide)]; simp [csState]
      obtain ⟨s6, e_pk, hs6_len, hs6_other⟩ := sb_pack2Len (k := 25) (rM := csX) (rC := csCnt)
        (rOut := csIdx) (rTmp1 := csT1) (rTmp2 := csT2) (rScr := csScr)
        (by decide) s5 hs5_Idx hs5_T1 hs5_T2 hs5_Scr
      rw [hs5_X, hs5_Cnt, List.length_cons, List.length_cons, List.length_replicate]
        at hs6_len e_pk
      have hs6_Tbl : s6 csTbl = tbl := by rw [hs6_other csTbl (by decide), hs5_Tbl]
      have hs6_Scr : s6 csScr = [] := by rw [hs6_other csScr (by decide), hs5_Scr]
      have e_cp3 := sb_copyWord (k := 25) (src := csTbl) (dst := csTcp) (scr := csScr)
        (by decide) (by decide) (by decide) s6 hs6_Scr
      let s7 := sbUpd s6 csTcp (s6 csTbl ++ s6 csTcp)
      have hs7_Flag : s7 csFlag = [] := by
        dsimp [s7]; rw [sbUpd_val_ne _ _ (by decide), hs6_other csFlag (by decide), hs5_eq,
          sbUpd_val_ne _ _ (by decide)]; simp [csState]
      have hs7_Tcp : s7 csTcp = tbl := by
        dsimp [s7]; rw [sbUpd_self, hs6_Tbl, hs6_other csTcp (by decide), hs5_eq,
          sbUpd_val_ne _ _ (by decide)]; simp [csState]
      have hs7_Idx : s7 csIdx = s6 csIdx := by dsimp [s7]; exact sbUpd_val_ne _ _ (by decide)
      have e_idx := sb_indexBoolList (k := 25) (rIdx := csIdx) (rLst := csTcp) (rFlag := csFlag)
        (by decide) (by decide) (by decide) s7 hs7_Flag
      rw [hs7_Tcp, hs7_Idx, hs6_len] at e_idx
      have hc0_le : c₀ ≤ x.length := by
        simpa [c₀] using (List.countP_le_length (p := fun t => tbl.getD (pack2 x.length (t + 1)) false)
          (l := List.range x.length) |>.trans (by simp))
      have hpk2_bd : pack2 (x.length + 1) (c₀ + 1) ≤ 5 * Q ^ 2 := by
        dsimp [pack2]
        have h1 : x.length + 1 + (c₀ + 1) ≤ 2 * Q := by dsimp [Q]; omega
        have h2 := Nat.mul_le_mul h1 h1
        have : 2 * Q * (2 * Q) = 4 * Q ^ 2 := by ring
        have hsq : Q ≤ Q ^ 2 := Nat.le_self_pow (by omega) Q
        omega
      have hcost : (7 * (st0 csX).length + 5) + ((3 * x.length + 5) +
          ((7 * (st0 csX).length + 5) + ((x.length * (150 * (x.length + 2) ^ 2 + 10 * tbl.length + 60) + 2) +
            (1 + (1 + (20 * ((x.length + 1) + (c₀ + 1) + 2) ^ 2 +
              ((7 * (s6 csTbl).length + 5) +
                ((3 * pack2 (x.length + 1) (c₀ + 1) + 2 * tbl.length + 9) + 1)))))))) ≤
          500 * Q ^ 3 := by
        have hx0 : st0 csX = x := by simp [st0]
        rw [hx0, hs6_Tbl]
        have h1 : x.length * (150 * (x.length + 2) ^ 2 + 10 * tbl.length + 60) ≤
            150 * Q ^ 3 + 10 * Q ^ 2 + 60 * Q := by
          have hxq : x.length ≤ Q := by dsimp [Q]; omega
          have hx2 : x.length + 2 ≤ Q := by dsimp [Q]; omega
          have hxp : (x.length + 2) ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hx2 2
          have htq : tbl.length ≤ Q := by dsimp [Q]; omega
          calc _ ≤ Q * (150 * Q ^ 2 + 10 * Q + 60) :=
                Nat.mul_le_mul hxq (by omega)
            _ = 150 * Q ^ 3 + 10 * Q ^ 2 + 60 * Q := by ring
        have h2 : ((x.length + 1) + (c₀ + 1) + 2) ^ 2 ≤ 4 * Q ^ 2 := by
          have ha : (x.length + 1) + (c₀ + 1) + 2 ≤ 2 * Q := by dsimp [Q]; omega
          calc _ ≤ (2 * Q) ^ 2 := Nat.pow_le_pow_left ha 2
            _ = 4 * Q ^ 2 := by ring
        have hlin : 7 * x.length + 5 + (3 * x.length + 5) + (7 * x.length + 5) +
            (7 * tbl.length + 5) + 2 * tbl.length + 13 ≤ 40 * Q := by dsimp [Q]; omega
        calc _ ≤ 40 * Q + 150 * Q ^ 3 + 10 * Q ^ 2 + 60 * Q + 80 * Q ^ 2 + 15 * Q ^ 2 := by omega
          _ ≤ 100 * Q ^ 3 + 150 * Q ^ 3 + 105 * Q ^ 3 := by
              have := Nat.mul_le_mul_left 100 hQ1
              have := Nat.mul_le_mul_left 105 hQ2_3
              omega
          _ ≤ 500 * Q ^ 3 := by omega
      dsimp only [c₀] at e_lp e_px e_pcnt e_pk e_cp3 e_idx hcost
      cases hfin : tbl.getD (pack2 (x.length + 1)
          ((List.range x.length).countP (fun t => tbl.getD (pack2 x.length (t + 1)) false) + 1))
          false with
      | false =>
          simp only [hfin, Bool.false_eq_true, ↓reduceIte] at e_idx ⊢
          exact ⟨_, sb_weaken (sb_seq1 e_cp1 (sb_seq2_0 e_at (sb_seq1 e_cp2 (sb_seq1 e_lp
            (sb_seq1 e_px (sb_seq1 e_pcnt (sb_seq1 e_pk (sb_seq1 e_cp3
              (sb_seq2_1 e_idx (sb_ret (0 : Fin 2) _)))))))))) hcost⟩
      | true =>
          simp only [hfin, ↓reduceIte] at e_idx ⊢
          exact ⟨_, sb_weaken (sb_seq1 e_cp1 (sb_seq2_0 e_at (sb_seq1 e_cp2 (sb_seq1 e_lp
            (sb_seq1 e_px (sb_seq1 e_pcnt (sb_seq1 e_pk (sb_seq1 e_cp3
              (sb_seq2_0 e_idx (sb_ret (1 : Fin 2) _)))))))))) hcost⟩
    · rw [decide_eq_false hx] at e_at
      have hfn : fn x tbl = false := by dsimp only [fn]; rw [decide_eq_false hx]; rfl
      rw [hfn]
      refine ⟨st0, sb_weaken (sb_seq1 e_cp1 (sb_seq2_1 e_at (sb_ret (0 : Fin 2) st0))) ?_⟩
      have hx0 : st0 csX = x := by simp [st0]
      rw [hx0]
      have h1 : (7 * x.length + 5) + ((3 * x.length + 5) + 1) ≤ 500 * Q := by dsimp [Q]; omega
      exact le_trans h1 (Nat.mul_le_mul_left 500 hQ1)
  obtain ⟨p_dec, cd, kd, hp_dec⟩ := hcomp
  obtain ⟨M, _, _, hM⟩ := buildTallyQueryMachine false p_dec cd kd 6 2
  refine ⟨M, fun O hO x => ?_⟩
  have hOeq : ∀ q, O q = censusTallyLang T₁ q := fun q => by
    cases hc : censusTallyLang T₁ q with
    | true => exact (hO q).1 hc
    | false => exact (hO q).2 (by simp [hc])
  have hm := hM O x
  simp only [Bool.false_eq_true, ↓reduceIte] at hm
  rw [hm, hp_dec]
  dsimp only [fn]
  by_cases hx : x = List.replicate x.length true
  · rw [decide_eq_true hx, Bool.true_and]
    let Q_m := (6 + 1) * (x.length + 1) ^ 2
    let tbl := (List.range Q_m).map (fun r => O (List.replicate r true))
    have hlt_pk : ∀ m c : Nat, m ≤ x.length + 1 → c ≤ x.length + 1 → pack2 m c < Q_m := by
      intro m c hm_l hc_l
      dsimp [pack2, Q_m]
      have h1 : m + c ≤ 2 * (x.length + 1) := by omega
      have h2 : (m + c) * (m + c) ≤ 4 * (x.length + 1) ^ 2 := by
        calc _ ≤ (2 * (x.length + 1)) * (2 * (x.length + 1)) := Nat.mul_le_mul h1 h1
          _ = 4 * (x.length + 1) ^ 2 := by ring
      have h3 : x.length + 1 ≤ (x.length + 1) ^ 2 := Nat.le_self_pow (by omega) _
      omega
    have htbl_val : ∀ m c : Nat, m ≤ x.length + 1 → c ≤ x.length + 1 →
        tbl.getD (pack2 m c) false =
          decide (c ≤ (List.range m).countP (fun i => T₁ (List.replicate i true))) := by
      intro m c hm_l hc_l
      have hlt := hlt_pk m c hm_l hc_l
      simp only [tbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
        Option.map_some, Option.getD_some, hOeq, censusTallyLang_pack2]
    let c₀ := (List.range x.length).countP (fun i => T₁ (List.replicate i true))
    have hc0_eq : (List.range x.length).countP (fun t => tbl.getD (pack2 x.length (t + 1)) false) =
        c₀ := by
      have hcong : (List.range x.length).countP (fun t => tbl.getD (pack2 x.length (t + 1)) false) =
          (List.range x.length).countP (fun t => decide (t + 1 ≤ c₀)) := by
        refine List.countP_congr (fun t ht => ?_)
        have ht_lt : t < x.length := by simpa using ht
        rw [htbl_val x.length (t + 1) (by omega) (by omega)]
      rw [hcong]
      exact countP_range_decide_le x.length c₀
        (by simpa [c₀] using (List.countP_le_length.trans (by simp)))
    rw [hc0_eq]
    have hc0_le1 : c₀ + 1 ≤ x.length + 1 := by
      have := List.countP_le_length (p := fun i => T₁ (List.replicate i true))
        (l := List.range x.length)
      simp only [List.length_range] at this
      omega
    rw [htbl_val (x.length + 1) (c₀ + 1) (le_refl _) hc0_le1]
    have hcnt_succ : (List.range (x.length + 1)).countP (fun i => T₁ (List.replicate i true)) =
        c₀ + (if T₁ (List.replicate x.length true) then 1 else 0) := by
      simp only [c₀, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
      cases T₁ (List.replicate x.length true) <;> simp
    rw [hcnt_succ]
    conv_rhs => rw [hx]
    cases hTx : T₁ (List.replicate x.length true) <;> simp
  · rw [decide_eq_false hx, Bool.false_and]
    have hTf : T₁ x = false := by
      cases hTx : T₁ x with
      | false => rfl
      | true => obtain ⟨m, hm⟩ := hT₁ x hTx; exact absurd (hm ▸ by simp) hx
    simp [hTf]

private abbrev uX : Fin 36 := ⟨12, by omega⟩
private abbrev uTblIn : Fin 36 := ⟨13, by omega⟩
private abbrev uTbl24 : Fin 36 := ⟨24, by omega⟩
private abbrev uN : Fin 36 := ⟨25, by omega⟩
private abbrev uM : Fin 36 := ⟨26, by omega⟩
private abbrev uC : Fin 36 := ⟨27, by omega⟩
private abbrev uCnt : Fin 36 := ⟨28, by omega⟩
private abbrev uRem : Fin 36 := ⟨29, by omega⟩
private abbrev uT1 : Fin 36 := ⟨30, by omega⟩
private abbrev uT2 : Fin 36 := ⟨31, by omega⟩
private abbrev uT3 : Fin 36 := ⟨32, by omega⟩
private abbrev uBase : Fin 36 := ⟨33, by omega⟩
private abbrev uPow : Fin 36 := ⟨34, by omega⟩
private abbrev uScr1 : Fin 36 := ⟨35, by omega⟩

private def uState (tbl nW mW c cnt rem : Word) : SBState 36 :=
  fun r : Fin 36 =>
    if r.val = 24 then tbl else if r.val = 25 then nW else if r.val = 26 then mW else
      if r.val = 27 then c else if r.val = 28 then cnt else if r.val = 29 then rem else []

private def uStepBlock (M_D : ClockedOracleMachine) : StackBlock 36 2 :=
  let body : StackBlock 36 2 :=
    sbSeq1 (.push uC true)
      (sbSeq1 (sbPack2Ones 36 uM uC uX uT1 uT2 uT3 uScr1)
        (sbSeq2 (sbEvalOracle M_D 11 (sbTallyLookup 11))
          (sbSeq1 (sbClear 36 uX) (sbSeq1 (.push uCnt true) (sbRet (1 : Fin 2))))
          (sbSeq1 (sbClear 36 uX) (sbRet (1 : Fin 2)))))
  sbIfPop uRem (sbRet (0 : Fin 2)) body body

private def uMainBlock (M_D M_E : ClockedOracleMachine) (CQ KQ : Nat) : StackBlock 36 2 :=
  sbSeq1 (sbCopyWord 36 uX uT1 uScr1)
    (sbSeq2 (sbAllTrueDestr 36 uT1 uT2)
      (sbSeq1 (sbMoveWord 36 uTblIn uTbl24 uScr1)
        (sbSeq1 (sbMoveWord 36 uX uN uScr1)
          (sbSeq1 (sbPolyP 36 CQ KQ 1 uN uM uBase uPow uScr1 uT1)
            (sbSeq1 (sbCopyWord 36 uM uRem uScr1)
              (sbSeq1 (.loop (uStepBlock M_D))
                (sbSeq1 (sbPack2Ones 36 uN uCnt uX uT1 uT2 uT3 uScr1)
                  (sbSeq2 (sbEvalOracle M_E 11 (sbTallyLookup 11))
                    (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2)))))))))
      (sbRet (0 : Fin 2)))

private theorem uLoop_spec (M_D : ClockedOracleMachine) :
    ∃ CU DU : Nat, ∀ (tbl nW mW : Word) (rem c cnt : Word),
      c.length + rem.length = mW.length → nW.length ≤ mW.length →
      let tallyO : Word → Bool := fun q =>
        decide (q = List.replicate q.length true) && tbl.getD q.length false
      let c_add := (List.range rem.length).countP (fun t =>
        decide (M_D.eval tallyO (List.replicate (pack2 mW.length (c.length + t + 1)) true) =
          some true))
      SB (.loop (uStepBlock M_D)) (uState tbl nW mW c cnt rem) 0
        (uState tbl nW mW (List.replicate rem.length true ++ c) (List.replicate c_add true ++ cnt) [])
        (rem.length * (CU * (mW.length + tbl.length + 2) ^ DU) + 2) := by
  obtain ⟨CE, DE, hEvD⟩ := sb_evalTallyTable M_D 11 (by omega)
  let DU := max (2 * DE) 2
  let CU := CE * 6 ^ DE + 200
  refine ⟨CU, DU, fun tbl nW mW rem => ?_⟩
  induction rem with
  | nil =>
      intro c cnt _ _
      have he : uState tbl nW mW c cnt [] uRem = [] := by simp [uState]
      have e_exit : SB (uStepBlock M_D) (uState tbl nW mW c cnt []) 0
          (uState tbl nW mW c cnt []) 2 := by
        dsimp only [uStepBlock]; exact sb_ifPop_empty he (sb_ret (0 : Fin 2) _)
      simpa using sb_loop_exit e_exit
  | cons b tl ih =>
      intro c cnt hlen _
      let tallyO : Word → Bool := fun q =>
        decide (q = List.replicate q.length true) && tbl.getD q.length false
      let Q := mW.length + tbl.length + 2
      have hQ2 : 2 ≤ Q := by omega
      have hQ2_du : Q ^ 2 ≤ Q ^ DU := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hQ1 : Q ≤ Q ^ DU := Nat.le_self_pow (by dsimp [DU]; omega) Q
      have hQ_2de : Q ^ (2 * DE) ≤ Q ^ DU := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      let s0 := uState tbl nW mW c cnt (b :: tl)
      have hs0_rem : s0 uRem = b :: tl := by simp [s0, uState]
      let s1 := sbUpd s0 uRem tl
      have hs1_eq : s1 = uState tbl nW mW c cnt tl := by
        funext r; by_cases h29 : r.val = 29
        · have hr : r = uRem := Fin.ext h29; rw [hr]; simp [s1, uState]
        · dsimp [s1]; rw [sbUpd_val_ne _ _ h29]; simp [s0, uState, h29]
      have e_pushC := sb_push uC true s1
      let s2 := sbUpd s1 uC (true :: s1 uC)
      have hs2_eq : s2 = uState tbl nW mW (true :: c) cnt tl := by
        funext r; by_cases h27 : r.val = 27
        · have hr : r = uC := Fin.ext h27; rw [hr]
          dsimp [s2]; rw [sbUpd_self, hs1_eq]; simp [uState]
        · dsimp [s2]; rw [sbUpd_val_ne _ _ h27, hs1_eq]; simp [uState, h27]
      have e_pk := sb_pack2Ones (k := 36) (rM := uM) (rC := uC) (rOut := uX)
        (rTmp1 := uT1) (rTmp2 := uT2) (rTmp3 := uT3) (rScr := uScr1) (by decide) s2
        (by rw [hs2_eq]; simp [uState]) (by rw [hs2_eq]; simp [uState])
        (by rw [hs2_eq]; simp [uState]) (by rw [hs2_eq]; simp [uState])
        (by rw [hs2_eq]; simp [uState])
      have hs2_M : s2 uM = mW := by rw [hs2_eq]; simp [uState]
      have hs2_C : s2 uC = true :: c := by rw [hs2_eq]; simp [uState]
      rw [hs2_M, hs2_C, List.length_cons] at e_pk
      let pkt := List.replicate (pack2 mW.length (c.length + 1)) true
      let s3 := sbUpd s2 uX pkt
      have hs3_ne : ∀ r : Fin 36, r.val ≠ 12 → s3 r = s2 r := by
        intro r hr; dsimp [s3]; exact sbUpd_val_ne _ _ hr
      have e_ev := hEvD s3
        (fun r hr => by rw [hs3_ne r (by omega), hs2_eq]; simp [uState, show r.val ≠ 24 ∧
          r.val ≠ 25 ∧ r.val ≠ 26 ∧ r.val ≠ 27 ∧ r.val ≠ 28 ∧ r.val ≠ 29 by omega])
        (fun r hr1 hr2 => by rw [hs3_ne r (by omega), hs2_eq]; simp [uState, show r.val ≠ 24 ∧
          r.val ≠ 25 ∧ r.val ≠ 26 ∧ r.val ≠ 27 ∧ r.val ≠ 28 ∧ r.val ≠ 29 by omega])
      have hs3_Tbl : s3 ⟨24, by decide⟩ = tbl := by
        rw [hs3_ne ⟨24, by decide⟩ (by decide), hs2_eq]; simp [uState]
      have hs3_X : s3 ⟨12, by decide⟩ = pkt := by
        have hr : (⟨12, by decide⟩ : Fin 36) = uX := rfl
        rw [hr]; simp [s3]
      change SB (sbEvalOracle M_D 11 (sbTallyLookup 11)) s3
          (if decide (M_D.eval tallyO pkt = some true) = true then 0 else 1) s3
          (CE * (pkt.length + tbl.length + 2) ^ DE) at e_ev
      have e_cx := sb_clear uX s3
      let s4 := sbUpd s3 uX []
      have hs4_eq : s4 = uState tbl nW mW (true :: c) cnt tl := by
        funext r; by_cases h12 : r.val = 12
        · have hr : r = uX := Fin.ext h12; rw [hr]; dsimp [s4]; rw [sbUpd_self]; simp [uState]
        · dsimp [s4]; rw [sbUpd_val_ne _ _ h12, hs3_ne r h12, hs2_eq]
      have hc_bd : c.length + 1 ≤ mW.length := by simp at hlen; omega
      have hpk_bd : pkt.length ≤ 5 * Q ^ 2 := by
        dsimp [pkt]; rw [List.length_replicate]; dsimp [pack2]
        have h1 : mW.length + (c.length + 1) ≤ 2 * Q := by dsimp [Q]; omega
        have h2 := Nat.mul_le_mul h1 h1
        have : 2 * Q * (2 * Q) = 4 * Q ^ 2 := by ring
        have hm_sq : mW.length ≤ Q ^ 2 :=
          le_trans (by dsimp [Q]; omega) (Nat.le_self_pow (by omega) Q)
        omega
      have hstep_cost : 1 + (1 + ((20 * (mW.length + (c.length + 1) + 2) ^ 2 +
          9 * pack2 mW.length (c.length + 1) + 10) +
          (CE * (pkt.length + tbl.length + 2) ^ DE + (2 * (s3 uX).length + 2 + 2)))) ≤
          CU * Q ^ DU := by
        have hx_p : s3 uX = pkt := hs3_X
        rw [hx_p]
        have hmc2 : (mW.length + (c.length + 1) + 2) ^ 2 ≤ 4 * Q ^ 2 := by
          have h1 : mW.length + (c.length + 1) + 2 ≤ 2 * Q := by dsimp [Q]; omega
          calc _ ≤ (2 * Q) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 4 * Q ^ 2 := by ring
        have hpkt_tbl : pkt.length + tbl.length + 2 ≤ 6 * Q ^ 2 := by
          have h1 : tbl.length + 2 ≤ Q := by dsimp [Q]; omega
          have hqsq : Q ≤ Q ^ 2 := by
            have := Nat.mul_le_mul_right Q hQ2
            simpa [Nat.pow_two] using le_trans (by omega : Q ≤ 2 * Q) this
          omega
        have hev_bd : CE * (pkt.length + tbl.length + 2) ^ DE ≤ CE * 6 ^ DE * Q ^ DU := by
          have h1 := Nat.mul_le_mul_left CE (Nat.pow_le_pow_left hpkt_tbl DE)
          rw [Nat.mul_pow, ← Nat.pow_mul] at h1
          calc _ ≤ CE * (6 ^ DE * Q ^ (2 * DE)) := h1
            _ ≤ CE * (6 ^ DE * Q ^ DU) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ_2de)
            _ = CE * 6 ^ DE * Q ^ DU := (Nat.mul_assoc _ _ _).symm
        have hpk_q : 9 * pack2 mW.length (c.length + 1) ≤ 45 * Q ^ 2 := by
          have : pkt.length = pack2 mW.length (c.length + 1) := List.length_replicate
          omega
        have h2x : 2 * pkt.length ≤ 10 * Q ^ 2 := by omega
        have hq_pow : Q ^ 2 ≤ Q ^ DU := hQ2_du
        have hq_1 : 1 ≤ Q ^ DU := Nat.one_le_pow _ _ (by omega)
        calc _ ≤ 20 * (4 * Q ^ 2) + 45 * Q ^ 2 + CE * 6 ^ DE * Q ^ DU + 10 * Q ^ 2 + 16 := by
              omega
          _ ≤ 135 * Q ^ DU + CE * 6 ^ DE * Q ^ DU + 16 * Q ^ DU := by
              have := Nat.mul_le_mul_left 135 hq_pow
              have := Nat.mul_le_mul_left 16 hq_1
              omega
          _ = (CE * 6 ^ DE + 151) * Q ^ DU := by ring
          _ ≤ CU * Q ^ DU := Nat.mul_le_mul_right _ (by dsimp [CU]; omega)
      have hif_step : ∀ {B0 body : StackBlock 36 2} {st' : SBState 36} {bd : Nat},
          SB body s1 (1 : Fin 2) st' bd →
          SB (sbIfPop uRem B0 body body) s0 (1 : Fin 2) st' (1 + bd) := by
        intro B0 body st' bd hB
        cases b with
        | false => exact sb_ifPop_false hs0_rem hB
        | true => exact sb_ifPop_true hs0_rem hB
      have hcnt_step : (List.range (b :: tl).length).countP (fun t =>
            decide (M_D.eval tallyO (List.replicate (pack2 mW.length (c.length + t + 1)) true) =
              some true)) =
          (if decide (M_D.eval tallyO pkt = some true) then 1 else 0) +
            (List.range tl.length).countP (fun t =>
              decide (M_D.eval tallyO
                (List.replicate (pack2 mW.length ((true :: c).length + t + 1)) true) =
                some true)) := by
        rw [List.length_cons, countP_range_succ_shift tl.length]
        simp only [Nat.add_zero, List.length_cons]
        congr 1; refine List.countP_congr (fun t _ => by simp only [show c.length + (t + 1) + 1 =
          c.length + 1 + t + 1 by omega])
      have htl_cost : (b :: tl).length * (CU * Q ^ DU) + 2 =
          CU * Q ^ DU + (tl.length * (CU * Q ^ DU) + 2) := by
        simp only [List.length_cons]; ring
      have hrep_c : List.replicate tl.length true ++ (true :: c) =
          List.replicate (b :: tl).length true ++ c := by
        rw [List.length_cons, List.replicate_add]; simp
      rw [htl_cost]
      cases hmD : decide (M_D.eval tallyO pkt = some true) with
      | false =>
          have hifD : (if decide (M_D.eval tallyO pkt = some true) = true then (0 : Fin 2) else 1) = 1 := by
            rw [hmD]; rfl
          rw [hifD] at e_ev
          rw [hmD] at hcnt_step
          simp only [Bool.false_eq_true, ↓reduceIte] at hcnt_step
          have e_step : SB (uStepBlock M_D) s0 (1 : Fin 2) s4 (CU * Q ^ DU) :=
            sb_weaken (hif_step (sb_seq1 e_pushC (sb_seq1 e_pk
              (sb_seq2_1 e_ev (sb_seq1 e_cx (sb_ret (1 : Fin 2) s4)))))) (by omega)
          have e_rest := ih (true :: c) cnt (by simp only [List.length_cons] at hlen ⊢; omega) (by assumption)
          rw [← hs4_eq] at e_rest
          have hfin := sb_loop_step e_step e_rest
          have hcnt0 : 0 + (List.range tl.length).countP (fun t =>
              decide (M_D.eval tallyO (List.replicate (pack2 mW.length ((true :: c).length + t + 1)) true) =
                some true)) =
              (List.range (b :: tl).length).countP (fun t =>
                decide (M_D.eval tallyO (List.replicate (pack2 mW.length (c.length + t + 1)) true) =
                  some true)) := by
            rw [hcnt_step]
          rw [Nat.zero_add] at hcnt0
          rwa [hrep_c, hcnt0] at hfin
      | true =>
          have hifD : (if decide (M_D.eval tallyO pkt = some true) = true then (0 : Fin 2) else 1) = 0 := by
            rw [hmD]; rfl
          rw [hifD] at e_ev
          rw [hmD] at hcnt_step
          simp only [↓reduceIte] at hcnt_step
          have e_pushCnt := sb_push uCnt true s4
          let s5 := sbUpd s4 uCnt (true :: s4 uCnt)
          have hs5_eq : s5 = uState tbl nW mW (true :: c) (true :: cnt) tl := by
            funext r; by_cases h28 : r.val = 28
            · have hr : r = uCnt := Fin.ext h28; rw [hr]
              dsimp [s5]; rw [sbUpd_self, hs4_eq]; simp [uState]
            · dsimp [s5]; rw [sbUpd_val_ne _ _ h28, hs4_eq]; simp [uState, h28]
          have e_step : SB (uStepBlock M_D) s0 (1 : Fin 2) s5 (CU * Q ^ DU) :=
            sb_weaken (hif_step (sb_seq1 e_pushC (sb_seq1 e_pk
              (sb_seq2_0 e_ev (sb_seq1 e_cx (sb_seq1 e_pushCnt (sb_ret (1 : Fin 2) s5)))))))
              hstep_cost
          have e_rest := ih (true :: c) (true :: cnt)
            (by simp only [List.length_cons] at hlen ⊢; omega) (by assumption)
          rw [← hs5_eq] at e_rest
          have hfin := sb_loop_step e_step e_rest
          have hrep_cnt : List.replicate ((List.range tl.length).countP (fun t =>
              decide (M_D.eval tallyO (List.replicate (pack2 mW.length ((true :: c).length + t + 1)) true) =
                some true))) true ++ (true :: cnt) =
              List.replicate ((List.range (b :: tl).length).countP (fun t =>
                decide (M_D.eval tallyO (List.replicate (pack2 mW.length (c.length + t + 1)) true) =
                  some true))) true ++ cnt := by
            rw [hcnt_step, Nat.add_comm 1 _, List.replicate_add]; simp
          rwa [hrep_c, hrep_cnt] at hfin

private theorem inBM_P_Lang_evalCert_U {T₀ T₁ U : Word → Bool}
    (hT₀ : InBM_Tally T₀) (hU : InBM_Tally U)
    (p₁ : BinaryMachine.Program) (cw₁ kw₁ ct₁ kt₁ : Nat)
    (M : ClockedOracleMachine) (cw kw CQ KQ : Nat)
    (hCQ_pos : 1 ≤ CQ) (hKQ_pos : 1 ≤ KQ)
    (h_equiv : ∀ n : Nat,
      let m := CQ * (n + 1) ^ KQ
      let c_star := (List.range m).countP (fun i => T₁ (List.replicate i true))
      U (List.replicate n true) =
        evalCertTallyLang p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ
          (List.replicate (pack2 n c_star) true))
    (hD_T0 : InBM_P_Lang T₀ (censusTallyLang T₁))
    (hE_T0 : InBM_P_Lang T₀ (evalCertTallyLang p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ)) :
    InBM_P_Lang T₀ U := by
  rcases hD_T0 with ⟨M_D, hMD⟩
  rcases hE_T0 with ⟨M_E, hME⟩
  obtain ⟨Cp, Dp, hPoly⟩ := sb_polyP_poly (k := 36) CQ KQ 1 (by omega)
    (rX := uN) (rOut := uM) (rBase := uBase) (rPow := uPow) (rScr1 := uScr1) (rScr2 := uT1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨CU, DU, hLp⟩ := uLoop_spec M_D
  obtain ⟨CE, DE, hEvE⟩ := sb_evalTallyTable M_E 11 (by omega)
  let Kmax := max (max KQ 1) (max DU (max Dp (2 * DE))) + 1
  let K_M := max (KQ + DU * max KQ 1) (max (2 * max KQ 1 * max DE 1) Kmax) + 1
  let C_M := Cp + CU * (CQ + 1) ^ DU * CQ + 250 * (CQ + 1) ^ 2 +
    CE * (6 * (CQ + 1) ^ 2) ^ DE + 100
  have hcomp : ∃ (p_dec : BinaryMachine.Program) (cd kd : Nat), ∀ x tbl : Word,
      let tallyO : Word → Bool := fun q =>
        decide (q = List.replicate q.length true) && tbl.getD q.length false
      let m := CQ * (x.length + 1) ^ KQ
      let c_cnt := (List.range m).countP (fun t =>
        decide (M_D.eval tallyO (List.replicate (pack2 m (t + 1)) true) = some true))
      BinaryMachine.evaluate p_dec (pairPacket x tbl) (bmClock cd kd (pairPacket x tbl)) =
        some (decide (x = List.replicate x.length true) &&
          decide (M_E.eval tallyO (List.replicate (pack2 x.length c_cnt) true) = some true)) := by
    refine sbCompilePairDecider 21 (uMainBlock M_D M_E CQ KQ)
      (fun x tbl =>
        let tallyO : Word → Bool := fun q =>
          decide (q = List.replicate q.length true) && tbl.getD q.length false
        let m := CQ * (x.length + 1) ^ KQ
        let c_cnt := (List.range m).countP (fun t =>
          decide (M_D.eval tallyO (List.replicate (pack2 m (t + 1)) true) = some true))
        decide (x = List.replicate x.length true) &&
          decide (M_E.eval tallyO (List.replicate (pack2 x.length c_cnt) true) = some true))
      C_M K_M (fun x tbl => ?_)
    let Q := x.length + tbl.length + 2
    have hQ2 : 2 ≤ Q := by omega
    have hQ_pos : 1 ≤ Q := by omega
    have hQ_K : Q ≤ Q ^ K_M := Nat.le_self_pow (by dsimp [K_M]; omega) Q
    have hQ_2 : Q ^ 2 ≤ Q ^ K_M := Nat.pow_le_pow_right (by omega) (by dsimp [K_M, Kmax]; omega)
    have hQ_dp : Q ^ Dp ≤ Q ^ K_M :=
      Nat.pow_le_pow_right (by omega) (by dsimp [K_M, Kmax]; omega)
    let st0 : SBState 36 := fun r => if r.val = 12 then x else if r.val = 13 then tbl else []
    dsimp only [uMainBlock]
    have e_cp1 := sb_copyWord (k := 36) (src := uX) (dst := uT1) (scr := uScr1)
      (by decide) (by decide) (by decide) st0 (by simp [st0])
    let s1 := sbUpd st0 uT1 (st0 uX ++ st0 uT1)
    have hs1_T1 : s1 uT1 = x := by dsimp [s1]; rw [sbUpd_self]; simp [st0]
    have hs1_clear : sbUpd s1 uT1 [] = st0 := by
      funext r; by_cases h30 : r.val = 30
      · have hr : r = uT1 := Fin.ext h30; rw [hr, sbUpd_self]; simp [st0]
      · dsimp [s1]; rw [sbUpd_val_ne _ _ h30, sbUpd_val_ne _ _ h30]
    have e_at := sb_allTrueDestr (k := 36) (rIn := uT1) (rFlag := uT2)
      (by decide) s1 (by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; simp [st0])
    rw [hs1_T1, hs1_clear] at e_at
    by_cases hx : x = List.replicate x.length true
    · rw [decide_eq_true hx] at e_at ⊢
      simp only [Bool.true_and]
      have e_mv1 := sb_moveWord (k := 36) (src := uTblIn) (dst := uTbl24) (scr := uScr1)
        (by decide) (by decide) (by decide) st0 (by simp [st0]) (by simp [st0])
      let s2 := sbUpd (sbUpd st0 uTblIn []) uTbl24 tbl
      have hs2_eq : s2 = sbUpd (sbUpd st0 uTblIn []) uTbl24 (st0 uTblIn) := by
        simp [s2, st0]
      rw [← hs2_eq] at e_mv1
      have e_mv2 := sb_moveWord (k := 36) (src := uX) (dst := uN) (scr := uScr1)
        (by decide) (by decide) (by decide) s2 (by dsimp [s2]; simp [st0]) (by dsimp [s2]; simp [st0])
      let s3 := sbUpd (sbUpd s2 uX []) uN x
      have hs3_eq : s3 = sbUpd (sbUpd s2 uX []) uN (s2 uX) := by
        have hx2 : s2 uX = x := by dsimp [s2]; simp [st0]
        simp [s3, hx2]
      rw [← hs3_eq] at e_mv2
      have hs3_flat : s3 = uState tbl x [] [] [] [] := by
        funext r; by_cases h25 : r.val = 25
        · have hr : r = uN := Fin.ext h25; rw [hr]; simp [s3, uState]
        · dsimp [s3]; rw [sbUpd_val_ne _ _ h25]
          by_cases h12 : r.val = 12
          · have hr : r = uX := Fin.ext h12; rw [hr]; simp [uState]
          · rw [sbUpd_val_ne _ _ h12]; dsimp [s2]
            by_cases h24 : r.val = 24
            · have hr : r = uTbl24 := Fin.ext h24; rw [hr]; simp [uState]
            · rw [sbUpd_val_ne _ _ h24]
              by_cases h13 : r.val = 13
              · have hr : r = uTblIn := Fin.ext h13; rw [hr]; simp [uState]
              · rw [sbUpd_val_ne _ _ h13]; simp [st0, uState, h12, h13, h24, h25]
      have e_poly := hPoly s3 (by rw [hs3_flat]; simp [uState]) (by rw [hs3_flat]; simp [uState])
        (by rw [hs3_flat]; simp [uState]) (by rw [hs3_flat]; simp [uState])
        (by rw [hs3_flat]; simp [uState])
      have hs3_N : s3 uN = x := by rw [hs3_flat]; simp [uState]
      rw [hs3_N] at e_poly
      let m := CQ * (x.length + 1) ^ KQ
      let mW := List.replicate m true
      let s4 := sbUpd s3 uM mW
      have hs4_flat : s4 = uState tbl x mW [] [] [] := by
        funext r; by_cases h26 : r.val = 26
        · have hr : r = uM := Fin.ext h26; rw [hr]; simp [s4, uState]
        · dsimp [s4]; rw [sbUpd_val_ne _ _ h26, hs3_flat]; simp [uState, h26]
      have e_cp2 := sb_copyWord (k := 36) (src := uM) (dst := uRem) (scr := uScr1)
        (by decide) (by decide) (by decide) s4 (by rw [hs4_flat]; simp [uState])
      let s5 := sbUpd s4 uRem (s4 uM ++ s4 uRem)
      have hs5_flat : s5 = uState tbl x mW [] [] mW := by
        funext r; by_cases h29 : r.val = 29
        · have hr : r = uRem := Fin.ext h29; rw [hr]
          dsimp [s5]; rw [hs4_flat]; simp [uState]
        · dsimp [s5]; rw [sbUpd_val_ne _ _ h29, hs4_flat]; simp [uState, h29]
      have e_lp := hLp tbl x mW mW [] [] (by simp) (by
        rw [List.length_replicate]
        dsimp [m]
        by_cases hk : KQ = 0
        · subst hk; simp; have := hCQ_pos; nlinarith
        · have hkx := Nat.le_self_pow hk (x.length + 1)
          have := hCQ_pos; nlinarith)
      rw [← hs5_flat] at e_lp
      simp only [List.append_nil, List.length_nil, Nat.zero_add] at e_lp
      let tallyO : Word → Bool := fun q =>
        decide (q = List.replicate q.length true) && tbl.getD q.length false
      let c_cnt := (List.range m).countP (fun t =>
        decide (M_D.eval tallyO (List.replicate (pack2 m (t + 1)) true) = some true))
      let s6 := uState tbl x mW (List.replicate m true) (List.replicate c_cnt true) []
      have hs6_eq : uState tbl x mW (List.replicate mW.length true)
          (List.replicate ((List.range mW.length).countP (fun t =>
            decide (M_D.eval tallyO (List.replicate (pack2 mW.length (t + 1)) true) =
              some true))) true) [] = s6 := by
        simp [mW, s6, c_cnt]
      rw [hs6_eq] at e_lp
      have e_pk := sb_pack2Ones (k := 36) (rM := uN) (rC := uCnt) (rOut := uX)
        (rTmp1 := uT1) (rTmp2 := uT2) (rTmp3 := uT3) (rScr := uScr1) (by decide) s6
        (by simp [s6, uState]) (by simp [s6, uState]) (by simp [s6, uState])
        (by simp [s6, uState]) (by simp [s6, uState])
      have hs6_N : s6 uN = x := by simp [s6, uState]
      have hs6_Cnt : s6 uCnt = List.replicate c_cnt true := by simp [s6, uState]
      rw [hs6_N, hs6_Cnt, List.length_replicate] at e_pk
      let pktE := List.replicate (pack2 x.length c_cnt) true
      let s7 := sbUpd s6 uX pktE
      have hs7_ne : ∀ r : Fin 36, r.val ≠ 12 → s7 r = s6 r := by
        intro r hr; dsimp [s7]; exact sbUpd_val_ne _ _ hr
      have e_evE := hEvE s7
        (fun r hr => by rw [hs7_ne r (by omega)]; simp [s6, uState, show r.val ≠ 24 ∧
          r.val ≠ 25 ∧ r.val ≠ 26 ∧ r.val ≠ 27 ∧ r.val ≠ 28 ∧ r.val ≠ 29 by omega])
        (fun r hr1 hr2 => by rw [hs7_ne r (by omega)]; simp [s6, uState, show r.val ≠ 24 ∧
          r.val ≠ 25 ∧ r.val ≠ 26 ∧ r.val ≠ 27 ∧ r.val ≠ 28 ∧ r.val ≠ 29 by omega])
      have hs7_Tbl : s7 ⟨24, by decide⟩ = tbl := by
        dsimp [s7]; rw [sbUpd_val_ne _ _ (by decide)]; simp [s6, uState]
      have hs7_X : s7 ⟨12, by decide⟩ = pktE := by
        have hr : (⟨12, by decide⟩ : Fin 36) = uX := rfl
        rw [hr]; simp [s7]
      change SB (sbEvalOracle M_E 11 (sbTallyLookup 11)) s7
          (if decide (M_E.eval tallyO pktE = some true) = true then 0 else 1) s7
          (CE * (pktE.length + tbl.length + 2) ^ DE) at e_evE
      have htot : (7 * (st0 uX).length + 5) + ((3 * x.length + 5) +
          ((6 * (st0 uTblIn).length + 4) +
            ((6 * (s2 uX).length + 4) +
              (Cp * (x.length + 1) ^ Dp + ((7 * (s4 uM).length + 5) +
                ((mW.length * (CU * (mW.length + tbl.length + 2) ^ DU) + 2) +
                  ((20 * (x.length + c_cnt + 2) ^ 2 + 9 * pack2 x.length c_cnt + 10) +
                    (CE * (pktE.length + tbl.length + 2) ^ DE + 1)))))))) ≤ C_M * Q ^ K_M := by
        have hst0_X : st0 uX = x := by simp [st0]
        have hst0_T : st0 uTblIn = tbl := by simp [st0]
        have hs2_X : s2 uX = x := by dsimp [s2]; simp [st0]
        have hs4_M : s4 uM = mW := by rw [hs4_flat]; simp [uState]
        rw [hst0_X, hst0_T, hs2_X, hs4_M]
        have hmW_len : mW.length = m := List.length_replicate
        have hm_bd : m ≤ CQ * Q ^ KQ :=
          Nat.mul_le_mul_left CQ (Nat.pow_le_pow_left (by dsimp [Q]; omega) KQ)
        have hc_le : c_cnt ≤ m := by
          simpa [c_cnt] using List.countP_le_length.trans (by simp)
        have hqx2 : x.length + 2 ≤ Q := by dsimp [Q]; omega
        have htb2 : tbl.length + 2 ≤ Q := by dsimp [Q]; omega
        have hq_mx : Q ≤ Q ^ max KQ 1 := Nat.le_self_pow (by omega) Q
        have hk_mx : Q ^ KQ ≤ Q ^ max KQ 1 :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        have hmx_bd : mW.length + tbl.length + 2 ≤ (CQ + 1) * Q ^ max KQ 1 := by
          have := Nat.mul_le_mul_left CQ hk_mx
          calc mW.length + tbl.length + 2 ≤ CQ * Q ^ max KQ 1 + Q ^ max KQ 1 := by omega
            _ = (CQ + 1) * Q ^ max KQ 1 := by ring
        have hlp_bd : mW.length * (CU * (mW.length + tbl.length + 2) ^ DU) ≤
            CU * (CQ + 1) ^ DU * CQ * Q ^ K_M := by
          have h1 := Nat.mul_le_mul_left CU (Nat.pow_le_pow_left hmx_bd DU)
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (max KQ 1) DU] at h1
          have hpow : Q ^ (KQ + DU * max KQ 1) ≤ Q ^ K_M :=
            Nat.pow_le_pow_right (by omega) (by dsimp [K_M]; omega)
          calc _ ≤ (CQ * Q ^ KQ) * (CU * ((CQ + 1) ^ DU * Q ^ (DU * max KQ 1))) :=
                Nat.mul_le_mul (by rw [hmW_len]; exact hm_bd) h1
            _ = CU * (CQ + 1) ^ DU * CQ * Q ^ (KQ + DU * max KQ 1) := by rw [Nat.pow_add]; ring
            _ ≤ CU * (CQ + 1) ^ DU * CQ * Q ^ K_M := Nat.mul_le_mul_left _ hpow
        have hcq_sq : CQ ≤ (CQ + 1) ^ 2 := by
          rw [Nat.pow_two]; exact le_trans (by omega : CQ ≤ CQ + 1) (Nat.le_mul_of_pos_right _ (by omega))
        have hcq1 : 1 ≤ (CQ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hq2' : Q ^ max KQ 1 ≤ Q ^ (2 * max KQ 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hm_sq : m ≤ (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) :=
          le_trans hm_bd (le_trans (Nat.mul_le_mul_left CQ hk_mx) (Nat.mul_le_mul hcq_sq hq2'))
        have hq_2mx : Q ≤ Q ^ (2 * max KQ 1) := le_trans hq_mx hq2'
        have hxcm : x.length + c_cnt + 2 ≤ 3 * (CQ + 1) * Q ^ max KQ 1 := by
          have hm1 : c_cnt ≤ CQ * Q ^ max KQ 1 := le_trans hc_le (le_trans hm_bd (Nat.mul_le_mul_left CQ hk_mx))
          calc x.length + c_cnt + 2 ≤ Q ^ max KQ 1 + CQ * Q ^ max KQ 1 := by omega
            _ = (CQ + 1) * Q ^ max KQ 1 := by ring
            _ ≤ 3 * ((CQ + 1) * Q ^ max KQ 1) := Nat.le_mul_of_pos_left _ (by omega)
            _ = 3 * (CQ + 1) * Q ^ max KQ 1 := by ring
        have hpk_bd : pack2 x.length c_cnt ≤ 5 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) := by
          have hxc2 : x.length + c_cnt ≤ 2 * (CQ + 1) * Q ^ max KQ 1 := by
            have hm1 : c_cnt ≤ CQ * Q ^ max KQ 1 := le_trans hc_le (le_trans hm_bd (Nat.mul_le_mul_left CQ hk_mx))
            calc x.length + c_cnt ≤ Q ^ max KQ 1 + CQ * Q ^ max KQ 1 := by omega
              _ = (CQ + 1) * Q ^ max KQ 1 := by ring
              _ ≤ 2 * ((CQ + 1) * Q ^ max KQ 1) := Nat.le_mul_of_pos_left _ (by omega)
              _ = 2 * (CQ + 1) * Q ^ max KQ 1 := by ring
          have hsq' := Nat.mul_le_mul hxc2 hxc2
          have hq4 : 2 * (CQ + 1) * Q ^ max KQ 1 * (2 * (CQ + 1) * Q ^ max KQ 1) =
              4 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) := by
            rw [show 2 * max KQ 1 = max KQ 1 + max KQ 1 by omega, Nat.pow_add]; ring
          calc pack2 x.length c_cnt
              = (x.length + c_cnt) * (x.length + c_cnt) + c_cnt := rfl
            _ ≤ 4 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) + (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) :=
                Nat.add_le_add (by rw [← hq4]; exact hsq') (le_trans hc_le hm_sq)
            _ = 5 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) := by ring
        have hpow_2max : Q ^ (2 * max KQ 1) ≤ Q ^ K_M := by
          have : 2 * max KQ 1 ≤ 2 * max KQ 1 * max DE 1 :=
            Nat.le_mul_of_pos_right _ (by omega : 0 < max DE 1)
          exact Nat.pow_le_pow_right (by omega) (by dsimp [K_M]; omega)
        have hev_bd : CE * (pktE.length + tbl.length + 2) ^ DE ≤
            CE * (6 * (CQ + 1) ^ 2) ^ DE * Q ^ K_M := by
          have hbase : pktE.length + tbl.length + 2 ≤ 6 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) := by
            have hpl : pktE.length = pack2 x.length c_cnt := List.length_replicate
            have hqq : Q ^ (2 * max KQ 1) ≤ (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) := by
              simpa only [Nat.one_mul] using Nat.mul_le_mul_right (Q ^ (2 * max KQ 1)) hcq1
            calc pktE.length + tbl.length + 2
                ≤ 5 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) + (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) := by omega
              _ = 6 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) := by ring
          have h1 := Nat.mul_le_mul_left CE (Nat.pow_le_pow_left hbase DE)
          rw [Nat.mul_pow, ← Nat.pow_mul] at h1
          have hpow : Q ^ (2 * max KQ 1 * DE) ≤ Q ^ K_M :=
            Nat.pow_le_pow_right (by omega)
              (by have := Nat.mul_le_mul_left (2 * max KQ 1) (le_max_left DE 1); dsimp [K_M]; omega)
          calc _ ≤ CE * ((6 * (CQ + 1) ^ 2) ^ DE * Q ^ (2 * max KQ 1 * DE)) := h1
            _ ≤ CE * ((6 * (CQ + 1) ^ 2) ^ DE * Q ^ K_M) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
            _ = CE * (6 * (CQ + 1) ^ 2) ^ DE * Q ^ K_M := (Nat.mul_assoc _ _ _).symm
        have hpk_qkm : 20 * (x.length + c_cnt + 2) ^ 2 + 9 * pack2 x.length c_cnt + 10 ≤
            240 * (CQ + 1) ^ 2 * Q ^ K_M := by
          have hsq : (x.length + c_cnt + 2) ^ 2 ≤ 9 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) := by
            have := Nat.pow_le_pow_left hxcm 2
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (max KQ 1) 2] at this
            calc _ ≤ (3 * (CQ + 1)) ^ 2 * Q ^ (2 * max KQ 1) := this
              _ = 9 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) := by ring
          have h10 : 10 ≤ 10 * ((CQ + 1) ^ 2 * Q ^ (2 * max KQ 1)) :=
            Nat.mul_le_mul_left 10 (Nat.mul_le_mul hcq1 (Nat.one_le_pow _ _ (by omega)))
          have : 20 * (x.length + c_cnt + 2) ^ 2 + 9 * pack2 x.length c_cnt + 10 ≤
              240 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) := by
            calc _ ≤ 20 * (9 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1)) +
                  9 * (5 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1)) +
                  10 * ((CQ + 1) ^ 2 * Q ^ (2 * max KQ 1)) := by omega
              _ = 235 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) := by ring
              _ ≤ 240 * (CQ + 1) ^ 2 * Q ^ (2 * max KQ 1) :=
                  Nat.mul_le_mul_right _ (by omega)
          exact le_trans this (Nat.mul_le_mul_left _ hpow_2max)
        have hsmall : 7 * x.length + 5 + (3 * x.length + 5 + (6 * tbl.length + 4 + (6 * x.length + 4 +
            (7 * mW.length + 5 + 3)))) ≤ 50 * Q + 7 * m := by
          rw [hmW_len]; dsimp [Q]; omega
        have h7m_km : 7 * m ≤ 7 * (CQ + 1) ^ 2 * Q ^ K_M := by
          have hkq_km : Q ^ KQ ≤ Q ^ K_M :=
            Nat.pow_le_pow_right (by omega) (by dsimp [K_M]; omega)
          have h1 := Nat.mul_le_mul_left 7 (le_trans hm_bd (Nat.mul_le_mul_left CQ hkq_km))
          have h2 : 7 * (CQ * Q ^ K_M) = (7 * CQ) * Q ^ K_M := by ring
          have h3 : (7 * CQ) * Q ^ K_M ≤ (7 * (CQ + 1) ^ 2) * Q ^ K_M :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hcq_sq)
          linarith only [h1, h2, h3]
        have hpoly_km : Cp * (x.length + 1) ^ Dp ≤ Cp * Q ^ K_M :=
          Nat.mul_le_mul_left Cp (le_trans (Nat.pow_le_pow_left (by omega) Dp) hQ_dp)
        have hsum_top : (7 * x.length + 5) + ((3 * x.length + 5) + ((6 * tbl.length + 4) +
            ((6 * x.length + 4) + (Cp * (x.length + 1) ^ Dp + ((7 * mW.length + 5) +
            ((mW.length * (CU * (mW.length + tbl.length + 2) ^ DU) + 2) +
            ((20 * (x.length + c_cnt + 2) ^ 2 + 9 * pack2 x.length c_cnt + 10) +
            (CE * (pktE.length + tbl.length + 2) ^ DE + 1)))))))) =
            (7 * x.length + 5 + (3 * x.length + 5 + (6 * tbl.length + 4 + (6 * x.length + 4 +
              (7 * mW.length + 5 + 3))))) + Cp * (x.length + 1) ^ Dp +
              mW.length * (CU * (mW.length + tbl.length + 2) ^ DU) +
              (20 * (x.length + c_cnt + 2) ^ 2 + 9 * pack2 x.length c_cnt + 10) +
              CE * (pktE.length + tbl.length + 2) ^ DE := by omega
        rw [hsum_top]
        have h50q : 50 * Q ≤ 50 * Q ^ K_M := Nat.mul_le_mul_left 50 hQ_K
        calc _ ≤ 50 * Q ^ K_M + 7 * (CQ + 1) ^ 2 * Q ^ K_M + Cp * Q ^ K_M +
              CU * (CQ + 1) ^ DU * CQ * Q ^ K_M + 240 * (CQ + 1) ^ 2 * Q ^ K_M +
              CE * (6 * (CQ + 1) ^ 2) ^ DE * Q ^ K_M := by omega
          _ = (Cp + CU * (CQ + 1) ^ DU * CQ + 247 * (CQ + 1) ^ 2 +
                CE * (6 * (CQ + 1) ^ 2) ^ DE + 50) * Q ^ K_M := by ring
          _ ≤ C_M * Q ^ K_M := Nat.mul_le_mul_right _ (by dsimp [C_M]; omega)
      dsimp only [m, c_cnt] at e_lp e_pk e_evE htot
      cases hevb : decide (M_E.eval tallyO pktE = some true) with
      | false =>
          have hifE : (if decide (M_E.eval tallyO pktE = some true) = true then (0 : Fin 2) else 1) = 1 := by
            rw [hevb]; rfl
          rw [hifE] at e_evE
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, sb_weaken (sb_seq1 e_cp1 (sb_seq2_0 e_at (sb_seq1 e_mv1 (sb_seq1 e_mv2
            (sb_seq1 e_poly (sb_seq1 e_cp2 (sb_seq1 e_lp (sb_seq1 e_pk
              (sb_seq2_1 e_evE (sb_ret (0 : Fin 2) _)))))))))) htot⟩
      | true =>
          have hifE : (if decide (M_E.eval tallyO pktE = some true) = true then (0 : Fin 2) else 1) = 0 := by
            rw [hevb]; rfl
          rw [hifE] at e_evE
          simp only [↓reduceIte]
          exact ⟨_, sb_weaken (sb_seq1 e_cp1 (sb_seq2_0 e_at (sb_seq1 e_mv1 (sb_seq1 e_mv2
            (sb_seq1 e_poly (sb_seq1 e_cp2 (sb_seq1 e_lp (sb_seq1 e_pk
              (sb_seq2_0 e_evE (sb_ret (1 : Fin 2) _)))))))))) htot⟩
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte] at e_at ⊢
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨st0, sb_weaken (sb_seq1 e_cp1 (sb_seq2_1 e_at (sb_ret (0 : Fin 2) st0))) ?_⟩
      have hx0 : st0 uX = x := by simp [st0]
      rw [hx0]
      have h1 : (7 * x.length + 5) + ((3 * x.length + 5) + 1) ≤ 100 * Q := by dsimp [Q]; omega
      calc _ ≤ 100 * Q := h1
        _ ≤ 100 * Q ^ K_M := Nat.mul_le_mul_left 100 hQ_K
        _ ≤ C_M * Q ^ K_M := Nat.mul_le_mul_right _ (by dsimp [C_M]; omega)
  obtain ⟨p_dec, cd, kd, hp_dec⟩ := hcomp
  let KmaxL := max M_D.kL M_E.kL
  let kHU := 2 * KQ * KmaxL
  let cHU := (M_D.cL + M_E.cL + 1) * (5 * CQ ^ 2 + 1) ^ KmaxL + 1
  obtain ⟨M_out, _, _, hMout⟩ := buildTallyQueryMachine false p_dec cd kd cHU kHU
  refine ⟨M_out, fun O hO x => ?_⟩
  have hOeq : ∀ q, O q = T₀ q := fun q => by
    cases hc : T₀ q with
    | true => exact (hO q).1 hc
    | false => exact (hO q).2 (by simp [hc])
  have hm := hMout O x
  simp only [Bool.false_eq_true, ↓reduceIte] at hm
  rw [hm, hp_dec]
  let Q_tbl := (cHU + 1) * (x.length + 1) ^ kHU
  let tbl := (List.range Q_tbl).map (fun r => O (List.replicate r true))
  let tallyO : Word → Bool := fun q =>
    decide (q = List.replicate q.length true) && tbl.getD q.length false
  have hlt_Q : ∀ pkt : Word, pkt.length ≤ 5 * (CQ * (x.length + 1) ^ KQ) ^ 2 →
      M_D.maxQueryLen pkt < Q_tbl ∧ M_E.maxQueryLen pkt < Q_tbl := by
    intro pkt hpkt
    have hpow_max : (5 * (CQ * (x.length + 1) ^ KQ) ^ 2 + 1) ≤
        (5 * CQ ^ 2 + 1) * (x.length + 1) ^ (2 * KQ) := by
      have h1 : (CQ * (x.length + 1) ^ KQ) ^ 2 = CQ ^ 2 * (x.length + 1) ^ (2 * KQ) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm KQ 2]
      have h2 : 1 ≤ (x.length + 1) ^ (2 * KQ) := Nat.one_le_pow _ _ (by omega)
      calc _ ≤ 5 * (CQ ^ 2 * (x.length + 1) ^ (2 * KQ)) + (x.length + 1) ^ (2 * KQ) := by
            omega
        _ = (5 * CQ ^ 2 + 1) * (x.length + 1) ^ (2 * KQ) := by ring
    have h_gen : ∀ cL kL : Nat, cL ≤ M_D.cL + M_E.cL → kL ≤ KmaxL →
        cL * (pkt.length + 1) ^ kL < Q_tbl := by
      intro cL kL hcL hkL
      have hbase := Nat.pow_le_pow_left
        (le_trans (Nat.add_le_add_right hpkt 1) hpow_max) kL
      rw [Nat.mul_pow, ← Nat.pow_mul] at hbase
      have hp1 : (5 * CQ ^ 2 + 1) ^ kL ≤ (5 * CQ ^ 2 + 1) ^ KmaxL :=
        Nat.pow_le_pow_right (by omega) hkL
      have hp2 : (x.length + 1) ^ (2 * KQ * kL) ≤ (x.length + 1) ^ kHU :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left (2 * KQ) hkL)
      have h1 : 1 ≤ (x.length + 1) ^ kHU := Nat.one_le_pow _ _ (by omega)
      have hmul := Nat.mul_le_mul hcL (Nat.mul_le_mul hp1 hp2)
      calc cL * (pkt.length + 1) ^ kL
          ≤ cL * ((5 * CQ ^ 2 + 1) ^ kL * (x.length + 1) ^ (2 * KQ * kL)) :=
            Nat.mul_le_mul_left cL hbase
        _ ≤ (M_D.cL + M_E.cL) * ((5 * CQ ^ 2 + 1) ^ KmaxL * (x.length + 1) ^ kHU) := hmul
        _ = (M_D.cL + M_E.cL) * (5 * CQ ^ 2 + 1) ^ KmaxL * (x.length + 1) ^ kHU := by ring
        _ < cHU * (x.length + 1) ^ kHU := by
            have hstep : (M_D.cL + M_E.cL) * (5 * CQ ^ 2 + 1) ^ KmaxL + 1 ≤ cHU := by
              dsimp [cHU]; nlinarith [Nat.one_le_pow KmaxL (5 * CQ ^ 2 + 1) (by omega)]
            calc _ < ((M_D.cL + M_E.cL) * (5 * CQ ^ 2 + 1) ^ KmaxL + 1) *
                  (x.length + 1) ^ kHU := by nlinarith
              _ ≤ cHU * (x.length + 1) ^ kHU := Nat.mul_le_mul_right _ hstep
        _ ≤ Q_tbl := by dsimp [Q_tbl]; nlinarith
    exact ⟨h_gen M_D.cL M_D.kL (by omega) (le_max_left _ _),
      h_gen M_E.cL M_E.kL (by omega) (le_max_right _ _)⟩
  have hagree : ∀ q : Word, q.length < Q_tbl → tallyO q = T₀ q := by
    intro q hq
    dsimp [tallyO]
    by_cases hqu : q = List.replicate q.length true
    · rw [decide_eq_true hqu, Bool.true_and]
      simp only [tbl, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hq, Option.map_some, Option.getD_some, hOeq]
      conv_rhs => rw [hqu]
    · simp only [decide_eq_false hqu, Bool.false_and]
      cases hTq : T₀ q with
      | false => rfl
      | true => obtain ⟨m, hm⟩ := hT₀ q hTq; exact absurd (hm ▸ by simp) hqu
  have hPV0 : PromiseValid T₀ (fun q => !T₀ q) T₀ := fun q => ⟨id, fun h => by simpa using h⟩
  by_cases hx : x = List.replicate x.length true
  · rw [decide_eq_true hx, Bool.true_and]
    let m := CQ * (x.length + 1) ^ KQ
    have hm_pk : ∀ t : Nat, t < m →
        pack2 m (t + 1) ≤ 5 * m ^ 2 := by
      intro t ht
      dsimp [pack2]
      have h1 : m + (t + 1) ≤ 2 * m := by omega
      have h2 := Nat.mul_le_mul h1 h1
      have : 2 * m * (2 * m) = 4 * m ^ 2 := by ring
      have : t + 1 ≤ m ^ 2 := le_trans (by omega) (Nat.le_self_pow (by omega) m)
      omega
    have hMD_eq : ∀ t : Nat, t < m →
        M_D.eval tallyO (List.replicate (pack2 m (t + 1)) true) =
          some (censusTallyLang T₁ (List.replicate (pack2 m (t + 1)) true)) := by
      intro t ht
      have hqlt := (hlt_Q (List.replicate (pack2 m (t + 1)) true) (by
        simpa using hm_pk t ht)).1
      have heq := (M_D.eval_eq_of_agree (O₁ := tallyO) (O₂ := T₀)
        (List.replicate (pack2 m (t + 1)) true) (fun q hq => hagree q (by omega))).1
      rw [heq, hMD T₀ hPV0]
    let c_star := (List.range m).countP (fun i => T₁ (List.replicate i true))
    have hcnt_eq : (List.range m).countP (fun t =>
        decide (M_D.eval tallyO (List.replicate (pack2 m (t + 1)) true) = some true)) =
        c_star := by
      have hcong : (List.range m).countP (fun t =>
          decide (M_D.eval tallyO (List.replicate (pack2 m (t + 1)) true) = some true)) =
          (List.range m).countP (fun t => decide (t + 1 ≤ c_star)) := by
        refine List.countP_congr (fun t ht => ?_)
        have ht_lt : t < m := by simpa using ht
        rw [hMD_eq t ht_lt, censusTallyLang_pack2]
        simp [c_star]
      rw [hcong]
      exact countP_range_decide_le m c_star
        (by simpa [c_star] using List.countP_le_length.trans (by simp))
    rw [hcnt_eq]
    have hc_star_le : c_star ≤ m := by
      simpa [c_star] using List.countP_le_length.trans (by simp)
    have hxm : x.length ≤ m := by
      have := Nat.le_self_pow (by omega : KQ ≠ 0) (x.length + 1)
      dsimp [m]; nlinarith
    have hpkE : (List.replicate (pack2 x.length c_star) true).length ≤ 5 * m ^ 2 := by
      rw [List.length_replicate]
      dsimp [pack2]
      have h1 : x.length + c_star ≤ 2 * m := by omega
      have h2 := Nat.mul_le_mul h1 h1
      have : 2 * m * (2 * m) = 4 * m ^ 2 := by ring
      have : c_star ≤ m ^ 2 := le_trans hc_star_le (Nat.le_self_pow (by omega) m)
      omega
    have hqltE := (hlt_Q (List.replicate (pack2 x.length c_star) true) hpkE).2
    have heqE := (M_E.eval_eq_of_agree (O₁ := tallyO) (O₂ := T₀)
      (List.replicate (pack2 x.length c_star) true) (fun q hq => hagree q (by omega))).1
    rw [heqE, hME T₀ hPV0]
    have heqU := h_equiv x.length
    dsimp only at heqU
    conv_rhs => rw [hx, heqU]
    dsimp only [c_star, m]
    cases evalCertTallyLang p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ
        (List.replicate (pack2 x.length
          ((List.range (CQ * (x.length + 1) ^ KQ)).countP (fun i => T₁ (List.replicate i true))))
          true) <;>
      simp
  · rw [decide_eq_false hx, Bool.false_and]
    have hUf : U x = false := by
      cases hUx : U x with
      | false => rfl
      | true => obtain ⟨m, hm⟩ := hU x hUx; exact absurd (hm ▸ by simp) hx
    simp [hUf]

open Classical in
/-- **Hirsch (`ECCC TR26-352`, Lemma 2.7 — Tally `NP` Closure)**: for every tally language
`T₁ ∈ TALLY ∩ NP` and every tally language `U ∈ TALLY ∩ NP^{T₁}`, there exists a single
tally language `T₀ ∈ TALLY ∩ NP` such that `T₁ ∈ P^{T₀}` and `U ∈ P^{T₀}`. -/
theorem lem_2_7_tally_NP_closure {T₁ U : Word → Bool}
    (hT₁ : InBM_Tally_NP T₁) (hU : InBM_Tally_NP_Oracle T₁ U) :
    ∃ T₀ : Word → Bool, InBM_Tally_NP T₀ ∧ InBM_P_Lang T₀ T₁ ∧ InBM_P_Lang T₀ U := by
  have hD := censusTally_inBM_Tally_NP hT₁
  rcases hT₁ with ⟨hT₁_tally, p₁, cw₁, kw₁, ct₁, kt₁, hp₁⟩
  rcases hU with ⟨hU_tally, M, cw, kw, hU_ver⟩
  let CQ := M.cL * (cw + 2) ^ M.kL + 1
  let KQ := max kw 1 * max M.kL 1
  have hCQ_pos : 1 ≤ CQ := by dsimp [CQ]; omega
  have hKQ_pos : 1 ≤ KQ := by
    dsimp [KQ]; exact Nat.mul_pos (by omega) (by omega)
  let E := evalCertTallyLang p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ
  have hE : InBM_Tally_NP E := evalCertTally_inBM_Tally_NP p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ
  obtain ⟨T₀, hT₀, hT₀_D, hT₀_E⟩ := join_tally_NP hD hE
  have hT₀_T1 : InBM_P_Lang T₀ T₁ :=
    inBM_P_Lang_trans_tally hT₀.1 hT₀_D (inBM_P_Lang_census_self hT₁_tally)
  have h_equiv : ∀ n : Nat,
      let m := CQ * (n + 1) ^ KQ
      let c_star := (List.range m).countP (fun i => T₁ (List.replicate i true))
      U (List.replicate n true) = E (List.replicate (pack2 n c_star) true) := by
    intro n
    dsimp only [E]
    let m := CQ * (n + 1) ^ KQ
    let c_star := (List.range m).countP (fun i => T₁ (List.replicate i true))
    have hm_bound : ∀ v : Word, v.length ≤ cw * (n + 1) ^ kw →
        M.maxQueryLen (pairPacket (List.replicate n true) v) < m := by
      intro v hv
      dsimp [ClockedOracleMachine.maxQueryLen, m]
      have hlen : (pairPacket (List.replicate n true) v).length + 1 ≤
          (cw + 2) * (n + 1) ^ max kw 1 := by
        rw [pairPacket_length, List.length_replicate]
        have h1 : (n + 1) ^ kw ≤ (n + 1) ^ max kw 1 := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        have h2 : n + 1 ≤ (n + 1) ^ max kw 1 := Nat.le_self_pow (by omega) (n + 1)
        have hv1 : v.length ≤ cw * (n + 1) ^ max kw 1 :=
          le_trans hv (Nat.mul_le_mul_left cw h1)
        calc 2 * n + v.length + 1 + 1 ≤ 2 * (n + 1) + cw * (n + 1) ^ max kw 1 := by omega
          _ ≤ 2 * (n + 1) ^ max kw 1 + cw * (n + 1) ^ max kw 1 := by nlinarith
          _ = (cw + 2) * (n + 1) ^ max kw 1 := by ring
      have hpow := Nat.mul_le_mul_left M.cL (Nat.pow_le_pow_left hlen M.kL)
      rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
      have hpow_kq : (n + 1) ^ (max kw 1 * M.kL) ≤ (n + 1) ^ KQ :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (le_max_left _ _))
      have h1 : 1 ≤ (n + 1) ^ KQ := Nat.one_le_pow _ _ (by omega)
      calc M.cL * ((pairPacket (List.replicate n true) v).length + 1) ^ M.kL
          ≤ M.cL * ((cw + 2) ^ M.kL * (n + 1) ^ (max kw 1 * M.kL)) := hpow
        _ ≤ M.cL * ((cw + 2) ^ M.kL * (n + 1) ^ KQ) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_kq)
        _ = M.cL * (cw + 2) ^ M.kL * (n + 1) ^ KQ := by ring
        _ < (M.cL * (cw + 2) ^ M.kL + 1) * (n + 1) ^ KQ := by nlinarith
        _ = CQ * (n + 1) ^ KQ := rfl
    rw [evalCertTallyLang_pack2]
    cases hUn : U (List.replicate n true) with
    | true =>
        symm; rw [decide_eq_true_eq]
        obtain ⟨v, hv_bd, hev⟩ := (hU_ver (List.replicate n true)).mp hUn
        simp only [List.length_replicate] at hv_bd
        let tbl := (List.range m).map (fun i => T₁ (List.replicate i true))
        have htbl_len : tbl.length = m := by simp [tbl]
        have htbl_cnt : tbl.count true = c_star :=
          count_true_map_range (fun i => T₁ (List.replicate i true)) m
        let W := cw₁ * (m + 1) ^ kw₁
        have hw_each : ∀ j : Nat, j < tbl.length → tbl[j]? = some true →
            ∃ w : Word, w.length = cw₁ * (0 + j + 1) ^ kw₁ ∧ w.length ≤ W ∧
              BinaryMachine.evaluate p₁ (List.replicate (0 + j) true ++ w)
                (ct₁ * (0 + j + 1) ^ kt₁) = some true := by
          intro j hj hbit
          have hj_m : j < m := by simpa [tbl] using hj
          have hT1j : T₁ (List.replicate j true) = true := by
            simpa [tbl, List.getElem?_map, hj_m] using hbit
          obtain ⟨wj, hwj_eq, hwj_ev⟩ := (hp₁ (List.replicate j true)).mp hT1j
          simp only [List.length_replicate] at hwj_eq hwj_ev
          have hwj_W : wj.length ≤ W := by
            rw [hwj_eq]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) kw₁)
          exact ⟨wj, by simpa using hwj_eq, hwj_W, by simpa using hwj_ev⟩
        obtain ⟨ws, _, hws_ck⟩ := checkTallyCert_complete p₁ cw₁ kw₁ ct₁ kt₁ 0 W tbl hw_each
        let tallyO : Word → Bool := fun q =>
          decide (q = List.replicate q.length true) && tbl.getD q.length false
        have hagree : ∀ q : Word, q.length ≤ M.maxQueryLen (pairPacket (List.replicate n true) v) →
            tallyO q = T₁ q := by
          intro q hq
          have hq_m : q.length < m := lt_of_le_of_lt hq (hm_bound v hv_bd)
          dsimp [tallyO]
          by_cases hqu : q = List.replicate q.length true
          · rw [decide_eq_true hqu, Bool.true_and]
            simp only [tbl, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hq_m, Option.map_some, Option.getD_some]
            conv_rhs => rw [hqu]
          · simp only [decide_eq_false hqu, Bool.false_and]
            cases hTq : T₁ q with
            | false => rfl
            | true => obtain ⟨r, hr⟩ := hT₁_tally q hTq; exact absurd (hr ▸ by simp) hqu
        have hevO := (M.eval_eq_of_agree (O₁ := tallyO) (O₂ := T₁)
          (pairPacket (List.replicate n true) v) hagree).1
        have hcnt_le : c_star ≤ tbl.count true := by
          dsimp only [c_star, m] at htbl_cnt ⊢; exact htbl_cnt.symm.le
        exact ⟨v, tbl, ws, hv_bd, htbl_len, hcnt_le, hws_ck, hevO.trans hev⟩
    | false =>
        symm; rw [decide_eq_false_iff_not]
        rintro ⟨v, tbl, ws, hv_bd, htbl_len, hc_le, hck, hevO⟩
        have hsnd := checkTallyCert_sound p₁ cw₁ kw₁ ct₁ kt₁ 0 tbl ws hck
        have hsub : ∀ i : Nat, i < m →
            (fun k => tbl.getD k false) i = true → T₁ (List.replicate i true) = true := by
          intro i hi hget
          have hi_t : i < tbl.length := by omega
          have hsome : tbl[i]? = some true := by
            simpa [List.getD, List.getElem?_eq_getElem hi_t] using hget
          obtain ⟨wi, hwi_len, hwi_ev⟩ := hsnd i hi_t hsome
          simp only [Nat.zero_add] at hwi_len hwi_ev
          exact (hp₁ (List.replicate i true)).mpr
            ⟨wi, by simpa using hwi_len, by simpa using hwi_ev⟩
        have htbl_len_m : tbl.length = m := htbl_len
        have hcnt_tbl : tbl.count true = (List.range m).countP (fun k => tbl.getD k false) := by
          rw [← htbl_len_m]; exact count_true_eq_countP_getD tbl
        have hagree_i : ∀ i : Nat, i < m → tbl.getD i false = T₁ (List.replicate i true) :=
          bool_agree_of_le_countP m hsub (by simpa [c_star, hcnt_tbl] using hc_le)
        let tallyO : Word → Bool := fun q =>
          decide (q = List.replicate q.length true) && tbl.getD q.length false
        have hagree : ∀ q : Word, q.length ≤ M.maxQueryLen (pairPacket (List.replicate n true) v) →
            tallyO q = T₁ q := by
          intro q hq
          have hq_m : q.length < m := lt_of_le_of_lt hq (hm_bound v hv_bd)
          dsimp [tallyO]
          by_cases hqu : q = List.replicate q.length true
          · rw [decide_eq_true hqu, Bool.true_and, hagree_i q.length hq_m, ← hqu]
          · rw [decide_eq_false hqu, Bool.false_and]
            cases hTq : T₁ q with
            | false => rfl
            | true => obtain ⟨r, hr⟩ := hT₁_tally q hTq; exact absurd (hr ▸ by simp) hqu
        have hev1 := (M.eval_eq_of_agree (O₁ := tallyO) (O₂ := T₁)
          (pairPacket (List.replicate n true) v) hagree).1
        have hUt : U (List.replicate n true) = true :=
          (hU_ver (List.replicate n true)).mpr ⟨v, by simpa using hv_bd, hev1.symm.trans hevO⟩
        rw [hUn] at hUt; cases hUt
  have hT₀_U : InBM_P_Lang T₀ U :=
    inBM_P_Lang_evalCert_U hT₀.1 hU_tally p₁ cw₁ kw₁ ct₁ kt₁ M cw kw CQ KQ hCQ_pos hKQ_pos
      h_equiv hT₀_D hT₀_E
  exact ⟨T₀, hT₀, hT₀_T1, hT₀_U⟩

/-- Table agreement for tally languages: a `Q_tbl`-entry map table `tbl` realizes `T` on all
words shorter than `Q_tbl`. -/
lemma tallyTable_agree {T : Word → Bool} (hT : InBM_Tally T) (Q_tbl : Nat) :
    let tbl := (List.range Q_tbl).map (fun r => T (List.replicate r true))
    let tallyO : Word → Bool := fun q =>
      decide (q = List.replicate q.length true) && tbl.getD q.length false
    ∀ q : Word, q.length < Q_tbl → tallyO q = T q := by
  intro tbl tallyO q hq
  dsimp [tallyO]
  by_cases hqu : q = List.replicate q.length true
  · rw [decide_eq_true hqu, Bool.true_and]
    simp only [tbl, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hq, Option.map_some, Option.getD_some]
    conv_rhs => rw [hqu]
  · simp only [decide_eq_false hqu, Bool.false_and]
    cases hTq : T q with
    | false => rfl
    | true => obtain ⟨m, hm⟩ := hT q hTq; exact absurd (hm ▸ by simp) hqu

/-- The empty language `fun _ => false` belongs to `TALLY ∩ NP`. -/
theorem false_inBM_Tally_NP : InBM_Tally_NP (fun _ => false) := by
  have hTally : InBM_Tally (fun _ => false) := fun _ h => absurd h Bool.false_ne_true
  obtain ⟨pF, ctF, ktF, hpF⟩ := sbCompileDecider 0 (sbRet (0 : Fin 2)) (fun _ => false) 1 0
    (fun _ => ⟨_, sb_weaken (sb_ret (0 : Fin 2) _) (by simp)⟩)
  refine ⟨hTally, pF, 0, 0, ctF, ktF, fun x => ⟨fun h => absurd h Bool.false_ne_true, ?_⟩⟩
  rintro ⟨w, hw, hev⟩
  have hwnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
  subst hwnil
  have hF := hpF x
  have hle : ctF * (x.length + 1) ^ ktF ≤ bmClock ctF ktF x :=
    Nat.mul_le_mul_left ctF (Nat.pow_le_pow_left (by omega : x.length + 1 ≤ x.length + 2) ktF)
  have hev' : BinaryMachine.evaluate pF x (bmClock ctF ktF x) = some true :=
    evaluate_mono' hle (by simpa using hev)
  rw [hev'] at hF
  cases hF

/-- Every language in `P` belongs to `P^{∅}` relative to the empty tally oracle. -/
theorem inBM_P_Clocked_implies_P_Lang_false {L : Word → Bool} (h : InBM_P_Clocked L) :
    InBM_P_Lang (fun _ => false) L := by
  rcases h with ⟨p, ct, kt, hp⟩
  obtain ⟨M, hM⟩ := clockedProgramToIgnoreOracle p ct kt
  exact ⟨M, fun O _ x => by rw [hM O x, hp x]; simp⟩

/-- Composition of `OUP^A` with `A ∈ P^T` for a tally oracle `T`: `OUP^{P^T} ⊆ OUP^T`. -/
theorem inBM_OUP_Lang_comp_tally {T A L : Word → Bool}
    (hT : InBM_Tally T) (hA : InBM_P_Lang T A) (hL : InBM_OUP_Lang A L) :
    InBM_OUP_Lang T L := by
  rcases hL with ⟨hdisj, M_B, cw, kw, hOUP⟩
  rcases hA with ⟨M_A, hMA⟩
  let rTbl : Fin 30 := ⟨13, by omega⟩
  let rScr : Fin 30 := ⟨15, by omega⟩
  let rTbl24 : Fin 30 := ⟨24, by omega⟩
  let decB : StackBlock 30 2 :=
    sbSeq1 (sbMoveWord 30 rTbl rTbl24 rScr)
      (sbSeq2 (sbComposeOracleTally M_B M_A 5 (le_refl 5)) (sbRet 1) (sbRet 0))
  obtain ⟨CE, DE, hEv⟩ := sb_composeOracleTally M_B M_A 5 (le_refl 5)
  obtain ⟨p_dec, cd, kd, hp_dec⟩ := sbCompilePairDecider 15 decB
    (fun pkt tbl =>
      let tallyO : Word → Bool := fun q' =>
        decide (q' = List.replicate q'.length true) && tbl.getD q'.length false
      decide (M_B.eval (fun q => decide (M_A.eval tallyO q = some true)) pkt = some true))
    (CE + 12) (max DE 1) (fun pkt tbl => by
      let st0 : SBState 30 := fun i => if i.val = 12 then pkt else if i.val = 13 then tbl else []
      have e_mv := sb_moveWord (k := 30) (src := rTbl) (dst := rTbl24) (scr := rScr)
        (by decide) (by decide) (by decide) st0 (by simp [st0, rTbl24]) (by simp [st0, rScr])
      let s1 := sbUpd (sbUpd st0 rTbl []) rTbl24 (st0 rTbl)
      have hs1_tbl : s1 ⟨24, by omega⟩ = tbl := by
        change s1 rTbl24 = tbl; dsimp [s1]; rw [sbUpd_self]; simp [st0, rTbl]
      have hs1_pkt : s1 ⟨12, by omega⟩ = pkt := by
        dsimp [s1]; rw [sbUpd_val_ne _ _ (by dsimp [rTbl24]; omega),
          sbUpd_val_ne _ _ (by dsimp [rTbl]; omega)]; simp [st0]
      have e_comp := hEv s1
        (fun r hr => by dsimp [s1]; rw [sbUpd_val_ne _ _ (by dsimp [rTbl24]; omega),
                          sbUpd_val_ne _ _ (by dsimp [rTbl]; omega)]
                        simp [st0, show r.val ≠ 12 ∧ r.val ≠ 13 by omega])
        (fun r hr1 hr2 => by
          dsimp [s1]; rw [sbUpd_val_ne _ _ (by dsimp [rTbl24]; omega)]
          by_cases h13 : r.val = 13
          · rw [show r = rTbl from Fin.ext h13, sbUpd_self]
          · rw [sbUpd_val_ne _ _ (by dsimp [rTbl]; exact h13)]
            simp [st0, show r.val ≠ 12 by omega, h13])
        (fun r hr1 hr2 => by dsimp [s1]; rw [sbUpd_val_ne _ _ (by dsimp [rTbl24]; omega),
                               sbUpd_val_ne _ _ (by dsimp [rTbl]; omega)]
                             simp [st0, show r.val ≠ 12 ∧ r.val ≠ 13 by omega])
      dsimp only at e_comp
      rw [hs1_tbl, hs1_pkt] at e_comp
      let Q := pkt.length + tbl.length + 2
      have hQ1 : Q ≤ Q ^ max DE 1 := Nat.le_self_pow (by omega) Q
      have hQde : Q ^ DE ≤ Q ^ max DE 1 := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hbd : 6 * (st0 rTbl).length + 4 + (CE * Q ^ DE + 1) ≤ (CE + 12) * Q ^ max DE 1 := by
        have hst0_t : (st0 rTbl).length ≤ Q := by simp [st0, rTbl, Q]; omega
        have h1 : 1 ≤ Q ^ max DE 1 := Nat.one_le_pow _ _ (by omega)
        have hce := Nat.mul_le_mul_left CE hQde
        calc _ ≤ 6 * Q ^ max DE 1 + CE * Q ^ max DE 1 + 5 * Q ^ max DE 1 := by omega
          _ = (CE + 11) * Q ^ max DE 1 := by ring
          _ ≤ (CE + 12) * Q ^ max DE 1 := Nat.mul_le_mul_right _ (by omega)
      cases hMb : decide (M_B.eval (fun q => decide (M_A.eval (fun q' =>
          decide (q' = List.replicate q'.length true) && tbl.getD q'.length false) q = some true))
          pkt = some true) with
      | false =>
          have hifB : (if decide (M_B.eval (fun q => decide (M_A.eval (fun q' =>
              decide (q' = List.replicate q'.length true) && tbl.getD q'.length false) q =
                some true)) pkt = some true) = true then (0 : Fin 2) else 1) = 1 := by
            rw [hMb]; rfl
          rw [hifB] at e_comp
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, sb_weaken (sb_seq1 e_mv (sb_seq2_1 e_comp (sb_ret 0 _))) (by omega)⟩
      | true =>
          have hifB : (if decide (M_B.eval (fun q => decide (M_A.eval (fun q' =>
              decide (q' = List.replicate q'.length true) && tbl.getD q'.length false) q =
                some true)) pkt = some true) = true then (0 : Fin 2) else 1) = 0 := by
            rw [hMb]; rfl
          rw [hifB] at e_comp
          simp only [↓reduceIte]
          exact ⟨_, sb_weaken (sb_seq1 e_mv (sb_seq2_0 e_comp (sb_ret 1 _))) (by omega)⟩)
  let cH := M_A.cL * (M_B.cL + 2) ^ M_A.kL + 1
  let kH := M_B.kL * M_A.kL
  obtain ⟨M_comp, _, _, hMc⟩ := buildTallyQueryMachine false p_dec cd kd cH kH
  refine ⟨hdisj, M_comp, cw, kw, fun n => ?_⟩
  obtain ⟨w_n, hw_n, hwn⟩ := hOUP n
  refine ⟨w_n, hw_n, fun x hx O hO => ?_⟩
  have hOeq : ∀ q, O q = T q := fun q => by
    cases hc : T q with
    | true => exact (hO q).1 hc
    | false => exact (hO q).2 (by simp [hc])
  have hPV : PromiseValid T (fun q => !T q) T := fun q => ⟨id, fun h => by simpa using h⟩
  have heval_eq : ∀ pkt : Word, M_comp.eval O pkt = some (decide (M_B.eval A pkt = some true)) := by
    intro pkt
    have hm := hMc O pkt
    simp only [Bool.false_eq_true, ↓reduceIte] at hm
    rw [hm, hp_dec]
    refine congrArg (fun r => some (decide (r = some true))) ?_
    let Q_tbl := (cH + 1) * (pkt.length + 1) ^ kH
    let tbl := (List.range Q_tbl).map (fun r => O (List.replicate r true))
    let tallyO : Word → Bool := fun q' =>
      decide (q' = List.replicate q'.length true) && tbl.getD q'.length false
    have htbl_eq : tbl = (List.range Q_tbl).map (fun r => T (List.replicate r true)) :=
      List.map_congr_left (fun r _ => hOeq _)
    have hagree_t : ∀ q', q'.length < Q_tbl → tallyO q' = T q' := by
      intro q' hq'; dsimp only [tallyO]; rw [htbl_eq]
      exact tallyTable_agree hT Q_tbl q' hq'
    have hagree_A : ∀ q : Word, q.length ≤ M_B.maxQueryLen pkt →
        decide (M_A.eval tallyO q = some true) = A q := by
      intro q hq
      have hq' : M_A.maxQueryLen q < Q_tbl := by
        have hlen : q.length + 1 ≤ (M_B.cL + 2) * (pkt.length + 1) ^ M_B.kL := by
          have : M_B.maxQueryLen pkt = M_B.cL * (pkt.length + 1) ^ M_B.kL := rfl
          have h1p : 1 ≤ (pkt.length + 1) ^ M_B.kL := Nat.one_le_pow _ _ (by omega)
          calc q.length + 1 ≤ M_B.cL * (pkt.length + 1) ^ M_B.kL + (pkt.length + 1) ^ M_B.kL := by omega
            _ = (M_B.cL + 1) * (pkt.length + 1) ^ M_B.kL := by ring
            _ ≤ (M_B.cL + 2) * (pkt.length + 1) ^ M_B.kL := Nat.mul_le_mul_right _ (by omega)
        have hp := Nat.mul_le_mul_left M_A.cL (Nat.pow_le_pow_left hlen M_A.kL)
        rw [Nat.mul_pow, ← Nat.pow_mul] at hp
        have h1 : 1 ≤ (pkt.length + 1) ^ kH := Nat.one_le_pow _ _ (by omega)
        calc M_A.maxQueryLen q
            ≤ M_A.cL * (M_B.cL + 2) ^ M_A.kL * (pkt.length + 1) ^ kH := by
                change M_A.cL * (q.length + 1) ^ M_A.kL ≤ _; linarith only [hp]
          _ < cH * (pkt.length + 1) ^ kH := by
                have hc : M_A.cL * (M_B.cL + 2) ^ M_A.kL < cH := by dsimp [cH]; omega
                exact Nat.mul_lt_mul_of_pos_right hc h1
          _ ≤ (cH + 1) * (pkt.length + 1) ^ kH := Nat.mul_le_mul_right _ (by omega)
          _ = Q_tbl := rfl
      have hev := (M_A.eval_eq_of_agree (O₁ := tallyO) (O₂ := T) q
        (fun q' hq'' => hagree_t q' (lt_of_le_of_lt hq'' hq'))).1
      rw [hev, hMA T hPV q]; simp
    exact (M_B.eval_eq_of_agree (O₁ := fun q => decide (M_A.eval tallyO q = some true)) (O₂ := A)
      pkt hagree_A).1
  have hPV_A : PromiseValid A (fun q => !A q) A := fun q => ⟨id, fun h => by simpa using h⟩
  have hspec := hwn x hx A hPV_A
  refine ⟨fun hLx => ⟨?_, fun w' hw' hne => ?_⟩, fun hLnx w' hw' => ?_⟩
  · rw [heval_eq, (hspec.1 hLx).1]; rfl
  · rw [heval_eq, (hspec.1 hLx).2 w' hw' hne]; rfl
  · rw [heval_eq, hspec.2 hLnx w' hw']; rfl

end TallyNPClosureAndOUHCollapse

end PNP.UniformOUHTallyClosure
