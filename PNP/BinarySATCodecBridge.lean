import PNP.BinarySATCodecReverse
import PNP.GrandBarrierSynthesis

/-!
# Binary-Indexed CNF SAT Bridge: Tseitin Reduction, Complexity Equivalences, and Crossing Bounds

`PNP.SATCertificate` encodes propositional formulas in reverse-Polish notation using unary variable indices
(`O(m)` bits per literal), whereas standard DIMACS-style CNF uses self-delimiting binary variable indices
(`O(\log(n + 2))` bits per literal, formalized as `satWordBin` in `PNP.BinarySATCodecCore`).
`PNP.BinarySATCodecForward` established `satWordBin ≤_p satWord` (`polyTimeReduces_satWordBin_satWord`) via
variable compression, and `PNP.BinarySATCodecReverse` compiled unary formula validation
(`isWellFormedUnaryBlock`) and unary-to-binary RPN tokenization (`uLexBlock`).

This module completes the bidirectional complexity-theoretic and barrier bridge:

1. **Reverse Polynomial-Time Reduction (`satWord ≤_p satWordBin`):**
   - `tseitinBodyBlock` folds the reversed RPN token stream into `encodeFormulaBin (formulaToBinCNF f)` via
     bounded-stack Tseitin transformation on `BinaryMachine`.
   - `unaryToBinBlock` packs validation, lexing, and Tseitin folding into the complete polynomial-time
     reduction `polyTimeReduces_satWord_satWordBin : PolyTimeReduces SATCertificate.satWord satWordBin`.
2. **Constructive Class Equivalences (`InP` and `InPPoly`):**
   - Downward closure of `SATCertificate.InP` (`inP_of_polyTimeReduces`) and non-uniform
     `ConstructiveKarpLipton.InPPoly` (`inPPoly_of_polyTimeReduces`) yields `inP_satWordBin_iff_inP_satWord`
     and `inPPoly_satWordBin_iff_inPPoly_satWord` via computable clocked reductions.
3. **Single-Tape Crossing-Sequence Lower Bounds for `satWordBin`:**
   - Embedding `blockEqWord` into binary-indexed CNF via `echoBinCNF` yields unconditional `BinaryMachine`
     crossing lower bounds (`satWordBin_near_quadratic_lower_bound`, `satWordBin_three_halves_lower_bound`,
     `not_constant_time_satWordBin`, `not_linear_time_satWordBin`, `not_nlogn_time_satWordBin`).
4. **Eight-Way Barrier Transport:**
   - Transports `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` to
     `eight_way_not_inP_binary_sat_equivalence`.
-/

namespace PNP.BinarySATCodecBridge

open BinaryMachine ClockedSearch BinaryBlock FramedCallLayout SATUniversalSearch OptimalProofSystems

/-! ## Section 1 (cont.): Tseitin Fold and Reverse Reduction (`satWord ≤_p satWordBin`) -/

private def tseitinAndValidArm : Block 1 :=
  (copyFieldEnd 10 8).seq
    ((pushNewTseitinStk 5 14 18 1 20).seq
      ((pushFieldIrred 21).seq
        ((incBinAppendBlock 5 15).seq
          ((copyFieldEnd 7 14).seq
            ((appendNewOldClause 5 16 14 7 22 false true).seq
              ((appendNewOldClause 5 16 17 4 22 false true).seq
                ((appendConstIrred 22 [true]).seq
                  ((appendNewLit 5 16 true).seq
                    ((appendOldLit 14 7 false).seq
                      ((appendOldLit 17 4 false).seq
                        ((appendConstIrred 22 [false]).seq (pack4FromEndBlock 19))))))))))))

private theorem tseitinAndValidArm_len_pos : 0 < tseitinAndValidArm.len := by
  simp [tseitinAndValidArm, copyFieldEnd_len_pos]

private theorem tseitinAndValidArm_exec {p : Program} (S nv a b : Nat)
    (p0 remP p1 stkP p2 p3 clsP remP' tokW remTail tl1 tl2 stkP' stkTl stkTl' stkTl2 : Word)
    (hS : fieldsCost [p0, remP, p1, stkP, p2, natToBits nv, p3, clsP, remP', tokW, remTail,
      tl1, tl2, stkP', natToBits a, stkTl, stkTl', natToBits b, stkTl2] +
      2 * (natToBits nv).length + 2 * (natToBits a).length + 2 * (natToBits b).length + 50 ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed tseitinAndValidArm p base exits) (L : List Symbol) (M : Nat) :
    let pre := [p0, remP, p1, stkP, p2, natToBits nv, p3, clsP, remP', tokW, remTail,
      tl1, tl2, stkP', natToBits a, stkTl, stkTl', natToBits b, stkTl2]
    ∃ t M', t ≤ 9000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields pre ++ blanks M) t
        (exits 0, L, none,
          encodeFields [packFields [remTail, encField (natToBits (2 * nv + 1)) ++ stkTl2,
            natToBits (nv + 1),
            clsP ++
              ([true, true, false, true, true] ++ encField (natToBits nv) ++
                [true, true] ++ encField (natToBits a) ++ [false]) ++
              ([true, true, false, true, true] ++ encField (natToBits nv) ++
                [true, true] ++ encField (natToBits b) ++ [false]) ++
              ([true, true, true, true, true] ++ encField (natToBits nv) ++
                [true, false] ++ encField (natToBits a) ++
                [true, false] ++ encField (natToBits b) ++ [false])]] ++ blanks M') := by
  dsimp only
  set nvW := natToBits nv; set aW := natToBits a; set bW := natToBits b
  set q5 := [p0, remP, p1, stkP, p2]
  set q6 := [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, stkTl', bW, stkTl2]
  set q7 := [p0, remP, p1, stkP, p2, nvW, p3]
  set q8 := [remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, stkTl', bW, stkTl2]
  set q10 := [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW]
  set m8 := [tl1, tl2, stkP', aW, stkTl, stkTl', bW, stkTl2]
  set q14 := [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail, tl1, tl2, stkP']
  set m15 := [stkTl, stkTl', bW, stkTl2]
  set q17 := [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, stkTl']
  set pre := [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail,
    tl1, tl2, stkP', aW, stkTl, stkTl', bW, stkTl2]
  have hS50 : 50 ≤ S := by clear * - hS; omega
  have hS1 : 1 ≤ S := by clear * - hS50; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hfc_pre : fieldsCost pre ≤ S := by clear * - hS; omega
  have h_rem : remTail.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_nv : nvW.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_aW : aW.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_bW : bW.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_cls : clsP.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_stk2 : stkTl2.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_nv_len : (natToBits nv).length = nvW.length := rfl
  have h_extra : 2 * nvW.length + 2 * aW.length + 2 * bW.length + 50 ≤ S := by clear * - hS; omega
  have h_nv1 : (natToBits (nv + 1)).length ≤ S := by
    have := natToBits_succ_length_le nv; rw [h_nv_len] at this; clear * - this h_extra; omega
  have h_fc10 : fieldsCost q10 ≤ S := Nat.le_trans (fc_left_le q10 (remTail :: m8)) hfc_pre
  have h_mid8 : fieldsCost m8 ≤ S := Nat.le_trans (fc_right_le (q10 ++ [remTail]) m8) hfc_pre
  have h_fc5 : fieldsCost q5 ≤ S := Nat.le_trans (fc_left_le q5 (nvW :: q6)) hfc_pre
  have h_tail6 : fieldsCost q6 ≤ S := Nat.le_trans (fc_right_le (q5 ++ [nvW]) q6) hfc_pre
  have h_fc7 : fieldsCost q7 ≤ S := Nat.le_trans (fc_left_le q7 (clsP :: q8)) hfc_pre
  have h_tail8 : fieldsCost q8 ≤ S := Nat.le_trans (fc_right_le (q7 ++ [clsP]) q8) hfc_pre
  have h_fc14 : fieldsCost q14 ≤ S := Nat.le_trans (fc_left_le q14 (aW :: m15)) hfc_pre
  have h_tail15 : fieldsCost m15 ≤ S := Nat.le_trans (fc_right_le (q14 ++ [aW]) m15) hfc_pre
  have h_fc17 : fieldsCost q17 ≤ S := Nat.le_trans (fc_left_le q17 [bW, stkTl2]) hfc_pre
  unfold tseitinAndValidArm at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have r7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have i7 := sl r7; have i8 := sl r7.seq_right; have i9 := sl r7.seq_right.seq_right
  have i10 := sl r7.seq_right.seq_right.seq_right
  have i11 := sl r7.seq_right.seq_right.seq_right.seq_right
  have i12 := sl r7.seq_right.seq_right.seq_right.seq_right.seq_right
  have i13 := r7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldEnd_exec q10 remTail m8 i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (pushNewTseitinStk_len_pos 5 14 18 1 20)] at e1
  rw [show q10 ++ remTail :: m8 ++ [remTail] = pre ++ [remTail] from rfl] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushNewTseitinStk_exec nv q5 (q6 ++ [remTail]) (q17 ++ [bW])
    stkTl2 [remTail] (pre ++ [remTail]) rfl rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 21)] at e2
  set stk' := encField (natToBits (2 * nv + 1)) ++ stkTl2
  have hstk'_len : stk'.length ≤ 4 * S := by
    dsimp only [stk']; rw [natToBits_succ_double, encField_cons_true, List.length_append,
      List.length_append, List.length_cons, List.length_cons, List.length_nil, encField_length, h_nv_len]
    clear * - h_nv h_stk2 hS50; omega
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec ((pre ++ [remTail]) ++ [stk']) rfl i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (incBinAppendBlock_len_pos 5 15)] at e3
  rw [show ((pre ++ [remTail]) ++ [stk']) ++ [[]] =
    q5 ++ natToBits nv :: (q6 ++ [remTail, stk']) ++ [[]] from rfl] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := incBinAppendBlock_exec q5 (q6 ++ [remTail, stk']) nv [] i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 7 14)] at e4
  set nv' := natToBits (nv + 1)
  rw [show q5 ++ natToBits nv :: (q6 ++ [remTail, stk']) ++ [[] ++ nv'] =
    q7 ++ clsP :: (q8 ++ [remTail, stk', nv']) from rfl] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := copyFieldEnd_exec q7 clsP (q8 ++ [remTail, stk', nv']) i5 L M4
  rw [exits1_app, entry_seq, entry_of_pos (appendNewOldClause_len_pos 5 16 14 7 22 false true)] at e5
  set all22 := pre ++ [remTail, stk', nv']
  rw [show q7 ++ clsP :: (q8 ++ [remTail, stk', nv']) ++ [clsP] = all22 ++ [clsP] from rfl] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := appendNewOldClause_exec q5 nvW (q6 ++ [remTail, stk', nv']) q14 aW
    (m15 ++ [remTail, stk', nv']) all22 clsP false true rfl rfl i6 L M5
  rw [exits1_app, entry_seq, entry_of_pos (appendNewOldClause_len_pos 5 16 17 4 22 false true)] at e6
  set cls1 := clsP ++ [true, true, false, true, true] ++ encField nvW ++ [true, true] ++ encField aW ++ [false]
  obtain ⟨t7, M7, ht7, e7⟩ := appendNewOldClause_exec q5 nvW (q6 ++ [remTail, stk', nv']) q17 bW
    [stkTl2, remTail, stk', nv'] all22 cls1 false true rfl rfl i7 L M6
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 22 [true])] at e7
  set cls2 := cls1 ++ [true, true, false, true, true] ++ encField nvW ++ [true, true] ++ encField bW ++ [false]
  obtain ⟨t8, M8, ht8, e8⟩ := appendConstIrred_exec all22 cls2 [true] rfl i8 L M7
  rw [exits1_app, entry_seq, entry_of_pos (appendNewLit_len_pos 5 16 true)] at e8
  rw [show all22 ++ [cls2 ++ [true]] =
    q5 ++ nvW :: (q6 ++ [remTail, stk', nv']) ++ [cls2 ++ [true]] from rfl] at e8
  obtain ⟨t9, M9, ht9, e9⟩ := appendNewLit_exec q5 nvW (q6 ++ [remTail, stk', nv']) (cls2 ++ [true]) true i9 L M8
  rw [exits1_app, entry_seq, entry_of_pos (appendOldLit_len_pos 14 7 false)] at e9
  set cls2a := (cls2 ++ [true]) ++ [true, true, true, true] ++ encField nvW
  rw [show q5 ++ nvW :: (q6 ++ [remTail, stk', nv']) ++ [cls2a] =
    q14 ++ aW :: (m15 ++ [remTail, stk', nv']) ++ [cls2a] from rfl] at e9
  obtain ⟨t10, M10, ht10, e10⟩ := appendOldLit_exec q14 aW (m15 ++ [remTail, stk', nv']) cls2a false i10 L M9
  rw [exits1_app, entry_seq, entry_of_pos (appendOldLit_len_pos 17 4 false)] at e10
  set cls2b := cls2a ++ [true, false] ++ encField aW
  rw [show q14 ++ aW :: (m15 ++ [remTail, stk', nv']) ++ [cls2b] =
    q17 ++ bW :: [stkTl2, remTail, stk', nv'] ++ [cls2b] from rfl] at e10
  obtain ⟨t11, M11, ht11, e11⟩ := appendOldLit_exec q17 bW [stkTl2, remTail, stk', nv'] cls2b false i11 L M10
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 22 [false])] at e11
  set cls2c := cls2b ++ [true, false] ++ encField bW
  rw [show q17 ++ bW :: [stkTl2, remTail, stk', nv'] ++ [cls2c] = all22 ++ [cls2c] from rfl] at e11
  obtain ⟨t12, M12, ht12, e12⟩ := appendConstIrred_exec all22 cls2c [false] rfl i12 L M11
  rw [exits1_app, entry_of_pos (pack4FromEndBlock_len_pos 19)] at e12
  rw [show all22 ++ [cls2c ++ [false]] = pre ++ [remTail, stk', nv', cls2c ++ [false]] from rfl] at e12
  obtain ⟨t13, M13, ht13, e13⟩ := pack4FromEndBlock_exec pre remTail stk' nv' (cls2c ++ [false]) i13 L M12
  have hcls1_len : cls1.length ≤ clsP.length + S := by
    simp only [cls1, List.length_append, List.length_cons, List.length_nil, encField_length]
    clear * - h_extra; omega
  have hcls2_len : cls2.length ≤ clsP.length + 2 * S := by
    simp only [cls2, List.length_append, List.length_cons, List.length_nil, encField_length]
    clear * - hcls1_len h_extra; omega
  have hcls2a_len : cls2a.length ≤ clsP.length + 2 * S + 2 * nvW.length + 6 := by
    simp only [cls2a, List.length_append, List.length_cons, List.length_nil, encField_length]
    clear * - hcls2_len; omega
  have hcls2b_len : cls2b.length ≤ clsP.length + 2 * S + 2 * nvW.length + 2 * aW.length + 9 := by
    simp only [cls2b, List.length_append, List.length_cons, List.length_nil, encField_length]
    clear * - hcls2a_len; omega
  have hcls2c_len : cls2c.length ≤ clsP.length + 3 * S := by
    simp only [cls2c, List.length_append, List.length_cons, List.length_nil, encField_length]
    clear * - hcls2b_len h_extra; omega
  have hall20_le : fieldsCost (pre ++ [remTail]) ≤ 3 * S := by
    rw [fc_app, fc_1]; clear * - hfc_pre h_rem hS50; omega
  have hall22_le : fieldsCost all22 ≤ 8 * S := by
    dsimp only [all22]; rw [fc_app, fc_3]; clear * - hfc_pre h_rem hstk'_len h_nv1 hS50; omega
  have ht1_b : t1 ≤ 4 * S + 320 * S ^ 2 := by
    have hm : fieldsCost q10 + remTail.length + fieldsCost m8 + 10 ≤ 4 * S := by
      clear * - h_fc10 h_rem h_mid8 hS50; omega
    exact scale_sq_mul 4 320 ht1 h_fc10 hm (by decide)
  have ht2_b : t2 ≤ 4 * (3 * S) + 8330 * S ^ 2 := by
    have hm : fieldsCost (pre ++ [remTail]) + 2 * (natToBits nv).length + stkTl2.length + 16 ≤ 7 * S := by
      rw [h_nv_len]; clear * - hall20_le h_nv h_stk2 hS50; omega
    exact scale_sq_mul 7 8330 ht2 hall20_le hm (by decide)
  have ht3_b : t3 ≤ 15 * S := by
    rw [fc_app, fc_1] at ht3; clear * - ht3 hall20_le hstk'_len hS50; omega
  have ht4_b : t4 ≤ 2 * S + 2430 * S ^ 2 := by
    have hm : fieldsCost q5 + fieldsCost (q6 ++ [remTail, stk']) + (natToBits nv).length +
        ([] : Word).length + 10 ≤ 9 * S := by
      rw [fc_app, fc_2, List.length_nil, h_nv_len]; clear * - h_fc5 h_tail6 h_rem hstk'_len h_nv hS50; omega
    exact scale_sq_mul 9 2430 ht4 h_fc5 hm (by decide)
  have ht5_b : t5 ≤ 4 * S + 2000 * S ^ 2 := by
    have hm : fieldsCost q7 + clsP.length + fieldsCost (q8 ++ [remTail, stk', nv']) + 10 ≤ 10 * S := by
      rw [fc_app, fc_3]; clear * - h_fc7 h_cls h_tail8 h_rem hstk'_len h_nv1 hS50; omega
    exact scale_sq_mul 10 2000 ht5 h_fc7 hm (by decide)
  have ht6_b : t6 ≤ 8 * (8 * S) + 30240 * S ^ 2 :=
    scale_sq_mul 12 30240 ht6 hall22_le (by clear * - hall22_le h_nv h_aW h_cls hS50; omega) (by decide)
  have ht7_b : t7 ≤ 8 * (8 * S) + 35490 * S ^ 2 :=
    scale_sq_mul 13 35490 ht7 hall22_le (by clear * - hall22_le h_nv h_bW hcls1_len h_cls hS50; omega) (by decide)
  have ht8_b : t8 ≤ 24 * S := by
    simp only [List.length_cons, List.length_nil] at ht8
    clear * - ht8 hall22_le hcls2_len h_cls hS50; omega
  have ht9_b : t9 ≤ 4 * S + 4225 * S ^ 2 := by
    have hm : fieldsCost q5 + nvW.length + fieldsCost (q6 ++ [remTail, stk', nv']) +
        (cls2 ++ [true]).length + 14 ≤ 13 * S := by
      rw [fc_app, fc_3]; simp only [List.length_append, List.length_cons, List.length_nil]
      clear * - h_fc5 h_nv h_tail6 h_rem hstk'_len h_nv1 hcls2_len h_cls hS50; omega
    exact scale_sq_mul 13 4225 ht9 h_fc5 hm (by decide)
  have ht10_b : t10 ≤ 4 * S + 5625 * S ^ 2 := by
    have hm : fieldsCost q14 + aW.length + fieldsCost (m15 ++ [remTail, stk', nv']) +
        cls2a.length + 12 ≤ 15 * S := by
      rw [fc_app, fc_3]; clear * - h_fc14 h_aW h_tail15 h_rem hstk'_len h_nv1 hcls2a_len h_cls h_nv hS50; omega
    exact scale_sq_mul 15 5625 ht10 h_fc14 hm (by decide)
  have ht11_b : t11 ≤ 4 * S + 7225 * S ^ 2 := by
    have hm : fieldsCost q17 + bW.length + fieldsCost [stkTl2, remTail, stk', nv'] +
        cls2b.length + 12 ≤ 17 * S := by
      rw [fc_4]; clear * - h_fc17 h_bW h_stk2 h_rem hstk'_len h_nv1 hcls2b_len h_cls h_nv h_aW hS50; omega
    exact scale_sq_mul 17 7225 ht11 h_fc17 hm (by decide)
  have ht12_b : t12 ≤ 26 * S := by
    simp only [List.length_cons, List.length_nil] at ht12
    clear * - ht12 hall22_le hcls2c_len h_cls hS50; omega
  have ht13_b : t13 ≤ 8640000 * S ^ 3 := by
    have h4 : fieldsCost pre + fieldsCost [remTail, stk', nv', cls2c ++ [false]] + 10 ≤ 12 * S := by
      rw [fc_4]; simp only [List.length_append, List.length_cons, List.length_nil]
      clear * - hfc_pre h_rem hstk'_len h_nv1 hcls2c_len h_cls hS50; omega
    exact scale_cube_mul 12 8640000 ht13 h4 (by decide)
  have ht_all : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 +
      (t11 + (t12 + t13))))))))))) ≤ 9000000 * S ^ 3 := by
    clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b ht7_b ht8_b ht9_b ht10_b ht11_b ht12_b ht13_b
    omega
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 +
    (t11 + (t12 + t13))))))))))), M13, ht_all, ?_⟩
  have hpre_rw : q10 ++ remTail :: m8 = pre := rfl
  have hcls_eq : cls2c ++ [false] =
      clsP ++
        ([true, true, false, true, true] ++ encField nvW ++ [true, true] ++ encField aW ++ [false]) ++
        ([true, true, false, true, true] ++ encField nvW ++ [true, true] ++ encField bW ++ [false]) ++
        ([true, true, true, true, true] ++ encField nvW ++ [true, false] ++ encField aW ++
          [true, false] ++ encField bW ++ [false]) := by
    simp only [cls2c, cls2b, cls2a, cls2, cls1, List.append_assoc, List.cons_append, List.nil_append]
  rw [hpre_rw] at e1
  rw [hcls_eq] at e12 e13
  exact execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6
    (execComp e7 (execComp e8 (execComp e9 (execComp e10 (execComp e11 (execComp e12 e13)))))))))))

attribute [irreducible] tseitinAndValidArm

private theorem sqK_mul (K c R : Nat) {t A B : Nat}
    (ht : t ≤ K * A ^ 2) (hA : A ≤ c * B) (hR : K * c ^ 2 ≤ R) : t ≤ R * B ^ 2 := by
  have h1 : K * A ^ 2 ≤ K * (c * B) ^ 2 := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hA 2)
  have h2 : K * (c * B) ^ 2 = (K * c ^ 2) * B ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  exact Nat.le_trans ht (Nat.le_trans h1 (h2 ▸ Nat.mul_le_mul_right (B ^ 2) hR))

private def tseitinUnaryPopArm (rest : Block 1) : Block 1 :=
  (nonemptyBranchBlock 3 9).seq2
    (tseitinNoopArm 2)
    ((copyFieldEnd 3 9).seq ((unpackNext 13).seq rest))

private theorem tseitinUnaryPopArm_len_pos (rest : Block 1) :
    0 < (tseitinUnaryPopArm rest).len := by
  simp [tseitinUnaryPopArm, nonemptyBranchBlock_len_pos]

private theorem stepBoolPrefix_exec {p : Program} {arm0 arm1 arm2 : Block 1}
    (harm1 : 0 < arm1.len) (harm2 : 0 < arm2.len)
    (S : Nat) (hS60 : 60 ≤ S) (p0 remP p1 stkP p2 nvW p3 clsP tokW remTailW : Word)
    (hfc11 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW] ≤ 18 * S)
    (tag : Bool) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed ((pushFieldIrred 12).seq (seq3 (popHeadBranchBlock 11 0) arm0 arm1 arm2)) p base exits)
    (L : List Symbol) (M6 : Nat) :
    let pre11 := [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW]
    ∃ t M6c iArm,
      t ≤ 40 * S + (2 * (18 * S) + 8000 * S ^ 2) ∧
      Installed (if tag then arm2 else arm1) p iArm exits ∧
      Executes (step p) (base, L, none, encodeFields (pre11 ++ [[tag]]) ++ blanks M6) t
        (iArm, L, none, encodeFields (pre11 ++ [[tag], []]) ++ blanks M6c) := by
  dsimp only
  set pre11 := [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW]
  have k1 := sl h
  obtain ⟨kPop2, _, kNot, kAnd⟩ := s3p h.seq_right
  obtain ⟨t6b, M6b, ht6b, e6b⟩ := pushFieldIrred_exec (pre11 ++ [[tag]]) rfl k1 L M6
  rw [exits1_app, entry_of_pos (by simp [seq3_len, popHeadBranchBlock_len_pos])] at e6b
  rw [show (pre11 ++ [[tag]]) ++ [[]] = pre11 ++ [tag] :: [] ++ [[]] from rfl] at e6b
  obtain ⟨t6c, M6c, ht6c, e6c⟩ := popHeadBranchBlock_exec pre11 [] [tag] [] kPop2 L M6b
  have ht6b_b : t6b ≤ 40 * S := by
    rw [fc_app, fc_1] at ht6b
    simp only [List.length_cons, List.length_nil] at ht6b
    clear * - ht6b hfc11 hS60; omega
  have ht6c_b : t6c ≤ 2 * (18 * S) + 8000 * S ^ 2 := by
    have hm : fieldsCost pre11 + fieldsCost ([] : List Word) + ([tag] : Word).length +
        ([] : Word).length + 10 ≤ 20 * S := by
      rw [show fieldsCost ([] : List Word) = 0 from rfl]
      simp only [List.length_cons, List.length_nil]; clear * - hfc11 hS60; omega
    exact scale_sq_mul 20 8000 ht6c hfc11 hm (by decide)
  cases tag
  · simp only [exits3_one, entry_of_pos harm1, List.tail_cons, List.nil_append] at e6c
    exact ⟨t6b + t6c, M6c, _, by clear * - ht6b_b ht6c_b; omega, kNot, execComp e6b e6c⟩
  · simp only [exits3_two, entry_of_pos harm2, List.tail_cons, List.nil_append] at e6c
    exact ⟨t6b + t6c, M6c, _, by clear * - ht6b_b ht6c_b; omega, kAnd, execComp e6b e6c⟩

private theorem tseitinUnaryPopArm_exec {p : Program} (rest : Block 1) (hrest : 0 < rest.len)
    (S : Nat) (hS60 : 60 ≤ S) (p0 remP p1 stkP p2 nvW p3 clsP tokW remTailW : Word)
    (tag : Bool) (stk : List Nat) (out : Word)
    (hstk_eq : stkP = packFields (stk.map natToBits))
    (hfc3 : fieldsCost [p0, remP, p1] ≤ 7 * S)
    (hc9 : fieldsCost [p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] ≤ 14 * S)
    (hfc12 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW] ≤ 18 * S)
    (hstk_le : stkP.length ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (tseitinUnaryPopArm rest) p base exits) (L : List Symbol) (M : Nat)
    (h_nil : stk = [] → out = packFields [remTailW, [], nvW, clsP])
    (h_cons : ∀ (a : Nat) (stkTl : List Nat), stk = a :: stkTl →
      let stkTlW := packFields (stkTl.map natToBits)
      (natToBits a).length ≤ S → stkTlW.length ≤ S →
      fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW,
        [tag], [], stkP, natToBits a, stkTlW] ≤ 24 * S →
      ∀ {bR : Nat}, Installed rest p bR exits → ∀ (MR : Nat),
        ∃ tR M', tR ≤ 298000000000 * S ^ 3 ∧
          Executes (step p) (bR, L, none, encodeFields [p0, remP, p1, stkP, p2, nvW, p3,
            clsP, remP, tokW, remTailW, [tag], [], stkP, natToBits a, stkTlW] ++ blanks MR) tR
            (exits 0, L, none, encodeFields [out] ++ blanks M')) :
    ∃ t M', t ≤ 299000000000 * S ^ 3 ∧
      Executes (step p) (base, L, none,
        encodeFields [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] ++
          blanks M) t
        (exits 0, L, none, encodeFields [out] ++ blanks M') := by
  have hS1 : 1 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  obtain ⟨mBr, mNoop, mValid⟩ := s2p h
  rw [show [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] =
    [p0, remP, p1] ++ stkP :: [p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] from rfl]
  obtain ⟨t7, M7, ht7, e7⟩ := nonemptyBranchBlock_exec [p0, remP, p1] stkP
    [p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] mBr L M
  have ht7_b : t7 ≤ 6 * (7 * S) + 13225 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1] + stkP.length +
        fieldsCost [p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] + 10 ≤ 23 * S := by
      clear * - hfc3 hstk_le hc9 hS60; omega
    exact scale_sq_mul 23 13225 ht7 hfc3 hm (by decide)
  cases hstk : stk with
  | nil =>
      have hstk_e : stkP = [] := by simp [hstk_eq, hstk, packFields_nil]
      have hne_s : stkP.isEmpty = true := by simp [hstk_e]
      rw [hne_s] at e7
      simp only [ite_true, exits2_zero, entry_of_pos (tseitinNoopArm_len_pos 2)] at e7
      have hS_no : fieldsCost ([p0, remP, p1, stkP, p2] ++ nvW :: p3 :: clsP :: [remP, tokW] ++
          remTailW :: [[tag], []]) + 20 ≤ 32 * S := by
        rw [show [p0, remP, p1, stkP, p2] ++ nvW :: p3 :: clsP :: [remP, tokW] ++
            remTailW :: [[tag], []] =
          [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW] ++ [[tag], []] from rfl,
          fc_app, fc_2]
        simp only [List.length_cons, List.length_nil]; clear * - hfc12 hS60; omega
      obtain ⟨t8, M8, ht8, e8⟩ := tseitinNoopArm_exec (32 * S) [p0, remP, p1, stkP, p2] rfl nvW p3 clsP
        [remP, tokW] rfl remTailW [[tag], []] hS_no mNoop L M7
      have ht8_b : t8 ≤ 25000000000 * S ^ 3 := by
        have : 700000 * (32 * S) ^ 3 = 22937600000 * S ^ 3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
        clear * - ht8 this; omega
      rw [h_nil hstk]
      refine ⟨t7 + t8, M8, by clear * - ht7_b ht8_b hS1 hS2 hS3; omega, execComp e7 e8⟩
  | cons a stkTl =>
      set stkTlW := packFields (stkTl.map natToBits)
      have hstk_e : stkP = encField (natToBits a) ++ stkTlW := by
        simp [hstk_eq, hstk, packFields_cons, stkTlW]
      have hne_s : stkP.isEmpty = false := by
        rw [hstk_e]; exact encField_append_nonempty (natToBits a) stkTlW
      have haW_le : (natToBits a).length ≤ S := by
        have h1 : (encField (natToBits a)).length + stkTlW.length = stkP.length := by
          rw [← List.length_append, ← hstk_e]
        rw [encField_length] at h1; clear * - h1 hstk_le; omega
      have hstkTlW_le : stkTlW.length ≤ S := by
        have h1 : (encField (natToBits a)).length + stkTlW.length = stkP.length := by
          rw [← List.length_append, ← hstk_e]
        clear * - h1 hstk_le; omega
      rw [hne_s] at e7
      simp only [Bool.false_eq_true, ite_false, exits2_one,
        entry_seq, entry_of_pos (copyFieldEnd_len_pos 3 9)] at e7
      have k1_v := sl mValid; have k2_v := sl mValid.seq_right; have k3_v := mValid.seq_right.seq_right
      obtain ⟨t8, M8, ht8, e8⟩ := copyFieldEnd_exec [p0, remP, p1] stkP
        [p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] k1_v L M7
      rw [exits1_app, entry_seq, entry_of_pos (unpackNext_len_pos 13)] at e8
      rw [show [p0, remP, p1] ++ stkP :: [p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] ++ [stkP] =
        [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] ++
          [encField (natToBits a) ++ stkTlW] by rw [← hstk_e]; rfl] at e8
      obtain ⟨t9, M9, ht9, e9⟩ := unpackNext_exec
        [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []]
        (natToBits a) stkTlW k2_v L M8
      rw [exits1_app, entry_of_pos hrest] at e9
      rw [show [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] ++
          [encField (natToBits a) ++ stkTlW, natToBits a, stkTlW] =
        [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], [],
          stkP, natToBits a, stkTlW] by rw [← hstk_e]; rfl] at e9
      have hfc16_le : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW,
          [tag], [], stkP, natToBits a, stkTlW] ≤ 24 * S := by
        rw [show [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW,
            [tag], [], stkP, natToBits a, stkTlW] =
          ([p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW] ++ [[tag], []]) ++
            [stkP, natToBits a, stkTlW] from rfl, fc_app, fc_app, fc_2, fc_3]
        simp only [List.length_cons, List.length_nil]
        clear * - hfc12 hstk_le haW_le hstkTlW_le hS60; omega
      have ht8_b : t8 ≤ 4 * (7 * S) + 10580 * S ^ 2 := by
        have hm : fieldsCost [p0, remP, p1] + stkP.length +
            fieldsCost [p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] + 10 ≤ 23 * S := by
          clear * - hfc3 hstk_le hc9 hS60; omega
        exact scale_sq_mul 23 10580 ht8 hfc3 hm (by decide)
      have ht9_b : t9 ≤ 46080 * S ^ 2 := by
        have hm : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] +
            (encField (natToBits a) ++ stkTlW).length + 10 ≤ 24 * S := by
          rw [show [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, [tag], []] =
            [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW] ++ [[tag], []] from rfl,
            fc_app, fc_2, ← hstk_e]
          simp only [List.length_cons, List.length_nil]; clear * - hfc12 hstk_le hS60; omega
        exact sqK_mul 80 24 46080 ht9 hm (by decide)
      obtain ⟨tR, M', htR, eR⟩ := h_cons a stkTl hstk haW_le hstkTlW_le hfc16_le k3_v M9
      refine ⟨t7 + (t8 + (t9 + tR)), M', by clear * - ht7_b ht8_b ht9_b htR hS1 hS2 hS3; omega,
        execComp e7 (execComp e8 (execComp e9 eR))⟩

private def tseitinStepBlock : Block 1 :=
  lookupUnpack4.seq
    ((nonemptyBranchBlock 1 6).seq2
      ((copyFieldEnd 0 7).seq (dropPrefixFields 8))
      ((copyFieldEnd 1 6).seq
        ((unpackNext 8).seq
          ((pushFieldIrred 11).seq
            (seq3 (popHeadBranchBlock 9 1)
              tseitinZeroArm
              ((pushFieldIrred 12).seq
                (seq3 (popHeadBranchBlock 11 0)
                  (tseitinNoopArm 2)
                  (tseitinUnaryPopArm tseitinNotValidArm)
                  (tseitinUnaryPopArm
                    ((nonemptyBranchBlock 15 0).seq2
                      (tseitinNoopArm 5)
                      ((copyFieldEnd 15 0).seq ((unpackNext 16).seq tseitinAndValidArm))))))
              tseitinVarArm)))))

private theorem tseitinStepBlock_len_pos : 0 < tseitinStepBlock.len := by
  simp [tseitinStepBlock, lookupUnpack4_len_pos]

private theorem tseitinStepBlock_exec {p : Program} (st : TState)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed tseitinStepBlock p base exits) (L : List Symbol) (M : Nat) :
    let S := fieldsCost [tRem st, tStk st, tNv st, tCls st] + 60
    ∃ t M', t ≤ 300000000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [encodeTState st] ++ blanks M) t
        (exits 0, L, none, encodeFields [encodeTState (tseitinFoldStep st)] ++ blanks M') := by
  dsimp only
  set S := fieldsCost [tRem st, tStk st, tNv st, tCls st] + 60
  set SA := 32 * S
  set remP := tRem st; set stkP := tStk st; set nvW := tNv st; set clsP := tCls st
  set p3 := encField clsP
  set p2 := packFields [nvW, clsP]
  set p1 := packFields [stkP, nvW, clsP]
  set p0 := packFields [remP, stkP, nvW, clsP]
  have hS60 : 60 ≤ S := by clear * -; omega
  have hS1 : 1 ≤ S := by clear * - hS60; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hfc4 : fieldsCost [remP, stkP, nvW, clsP] ≤ S := by
    dsimp only [remP, stkP, nvW, clsP, S]; omega
  have h_rem : remP.length ≤ S := Nat.le_trans (fc_mem_le (by simp)) hfc4
  have h_stk : stkP.length ≤ S := Nat.le_trans (fc_mem_le (by simp)) hfc4
  have h_nv : nvW.length ≤ S := Nat.le_trans (fc_mem_le (by simp)) hfc4
  have h_cls : clsP.length ≤ S := Nat.le_trans (fc_mem_le (by simp)) hfc4
  have hp3 : p3.length ≤ 2 * S := by
    have hc := packFields_cost_le [clsP]
    have hcl : p3.length ≤ (packFields [clsP]).length := by
      simp [p3, packFields_cons, packFields_nil]
    have hf : fieldsCost [clsP] ≤ S :=
      Nat.le_trans (fc_right_le [remP, stkP, nvW] [clsP]) hfc4
    clear * - hc hcl hf; omega
  have hp2 : p2.length ≤ 2 * S := by
    have hc := packFields_cost_le [nvW, clsP]
    change p2.length ≤ 2 * fieldsCost [nvW, clsP] at hc
    have hf : fieldsCost [nvW, clsP] ≤ S :=
      Nat.le_trans (fc_right_le [remP, stkP] [nvW, clsP]) hfc4
    clear * - hc hf; omega
  have hp1 : p1.length ≤ 2 * S := by
    have hc := packFields_cost_le [stkP, nvW, clsP]
    change p1.length ≤ 2 * fieldsCost [stkP, nvW, clsP] at hc
    have hf : fieldsCost [stkP, nvW, clsP] ≤ S :=
      Nat.le_trans (fc_right_le [remP] [stkP, nvW, clsP]) hfc4
    clear * - hc hf; omega
  have hp0 : p0.length ≤ 2 * S := by
    have hc := packFields_cost_le [remP, stkP, nvW, clsP]
    change p0.length ≤ 2 * fieldsCost [remP, stkP, nvW, clsP] at hc
    clear * - hc hfc4; omega
  have hfc_8 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP] ≤ 13 * S := by
    simp only [fieldsCost]; clear * - hp0 h_rem hp1 h_stk hp2 h_nv hp3 h_cls hS60; omega
  have hfc_p0 : fieldsCost [p0] ≤ 3 * S := by rw [fc_1]; clear * - hp0 hS60; omega
  have hfc_6 : fieldsCost [p1, stkP, p2, nvW, p3, clsP] ≤ 10 * S := by
    simp only [fieldsCost]; clear * - hp1 h_stk hp2 h_nv hp3 h_cls hS60; omega
  unfold tseitinStepBlock at h
  have i1 := sl h
  obtain ⟨iBr0, iDone, iStep⟩ := s2p h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := lookupUnpack4_exec remP stkP nvW clsP i1 L M
  rw [exits1_app, entry_of_pos (seq2_len_pos (nonemptyBranchBlock_len_pos 1 6))] at e1
  set ws8 := [p0, remP, p1, stkP, p2, nvW, p3, clsP]
  rw [show ws8 = [p0] ++ remP :: [p1, stkP, p2, nvW, p3, clsP] from rfl] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := nonemptyBranchBlock_exec [p0] remP [p1, stkP, p2, nvW, p3, clsP] iBr0 L M1
  have ht1_b : t1 ≤ 30000 * S ^ 2 :=
    mul_pow_le ht1 (by dsimp only [remP, stkP, nvW, clsP, S]; omega)
  have ht2_b : t2 ≤ 6 * (3 * S) + 5625 * S ^ 2 := by
    have hm : fieldsCost [p0] + remP.length + fieldsCost [p1, stkP, p2, nvW, p3, clsP] + 10 ≤
        15 * S := by
      clear * - hfc_p0 h_rem hfc_6 hS60; omega
    exact scale_sq_mul 15 5625 ht2 hfc_p0 hm (by decide)
  cases htoks : st.remToks with
  | nil =>
      have hrem_nil : remP = [] := by simp [remP, tRem, htoks, packFields_nil]
      have hne : remP.isEmpty = true := by simp [hrem_nil]
      rw [hne] at e2
      simp only [ite_true, exits2_zero, entry_seq, entry_of_pos (copyFieldEnd_len_pos 0 7)] at e2
      have j1 := sl iDone; have j2 := iDone.seq_right
      rw [show [p0] ++ remP :: [p1, stkP, p2, nvW, p3, clsP] =
        [] ++ p0 :: [remP, p1, stkP, p2, nvW, p3, clsP] from rfl] at e2
      obtain ⟨t3, M3, ht3, e3⟩ := copyFieldEnd_exec [] p0 [remP, p1, stkP, p2, nvW, p3, clsP] j1 L M2
      rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 8)] at e3
      obtain ⟨t4, M4, ht4, e4⟩ := dropPrefixFields_anyL_exec 8 ws8 rfl p0 j2 L M3
      have hfc_tail7 : fieldsCost [remP, p1, stkP, p2, nvW, p3, clsP] ≤ 13 * S :=
        Nat.le_trans (fc_right_le [p0] [remP, p1, stkP, p2, nvW, p3, clsP]) hfc_8
      have ht3_b : t3 ≤ 5120 * S ^ 2 := by
        have h0 : fieldsCost ([] : List Word) = 0 := rfl
        rw [h0, Nat.mul_zero, Nat.zero_add] at ht3
        exact sqK_mul 20 16 5120 ht3 (by clear * - h0 hp0 hfc_tail7 hS60; omega) (by decide)
      have ht4_b : t4 ≤ 163840 * S ^ 3 := by
        have hm : fieldsCost ws8 + p0.length + 10 ≤ 16 * S := by
          clear * - hfc_8 hp0 hS60; omega
        exact scale_cube_mul 16 163840 ht4 hm (by decide)
      refine ⟨t1 + (t2 + (t3 + t4)), M4, ?_, ?_⟩
      · have : t1 + (t2 + (t3 + t4)) ≤ 300000000000 * S ^ 3 := by
          clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b; omega
        exact this
      · rw [show [] ++ p0 :: [remP, p1, stkP, p2, nvW, p3, clsP] ++ [p0] = ws8 ++ [p0] from rfl] at e3
        have hst' : encodeTState (tseitinFoldStep st) = p0 := by
          simp [encodeTState, tseitinFoldStep, htoks, p0, remP, stkP, nvW, clsP, tRem, tStk, tNv, tCls]
        rw [hst']
        exact execComp e1 (execComp e2 (execComp e3 e4))
  | cons tok remTail =>
      set remTailW := tRem ⟨remTail, st.stk, st.nv, st.cls⟩
      set tokW := tokWord tok
      have hrem_eq : remP = encField tokW ++ remTailW := by
        simp [remP, tRem, htoks, packFields_cons, tokW, remTailW]
      have hne : remP.isEmpty = false := by rw [hrem_eq]; exact encField_append_nonempty tokW remTailW
      have htokW_le : tokW.length ≤ S := by
        have h1 : encField tokW ++ remTailW = remP := hrem_eq.symm
        have h2 : (encField tokW).length + remTailW.length = remP.length := by
          rw [← List.length_append, h1]
        rw [encField_length] at h2; clear * - h2 h_rem; omega
      have hremTail_le : remTailW.length ≤ S := by
        have h1 : (encField tokW).length + remTailW.length = remP.length := by
          rw [← List.length_append, ← hrem_eq]
        clear * - h1 h_rem; omega
      rw [hne] at e2
      simp only [Bool.false_eq_true, ite_false, exits2_one,
        entry_seq, entry_of_pos (copyFieldEnd_len_pos 1 6)] at e2
      have j1 := sl iStep; have j2 := sl iStep.seq_right; have j3 := sl iStep.seq_right.seq_right
      obtain ⟨jPop1, jZero, jOne, jVar⟩ := s3p iStep.seq_right.seq_right.seq_right
      obtain ⟨t3, M3, ht3, e3⟩ := copyFieldEnd_exec [p0] remP [p1, stkP, p2, nvW, p3, clsP] j1 L M2
      rw [exits1_app, entry_seq, entry_of_pos (unpackNext_len_pos 8)] at e3
      rw [show [p0] ++ remP :: [p1, stkP, p2, nvW, p3, clsP] ++ [remP] =
        ws8 ++ [encField tokW ++ remTailW] by rw [← hrem_eq]; rfl] at e3
      obtain ⟨t4, M4, ht4, e4⟩ := unpackNext_exec ws8 tokW remTailW j2 L M3
      rw [← hrem_eq] at e3 e4
      rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 11)] at e4
      obtain ⟨t5, M5, ht5, e5⟩ := pushFieldIrred_exec (ws8 ++ [remP, tokW, remTailW]) rfl j3 L M4
      rw [exits1_app, entry_of_pos (by simp [seq3_len, popHeadBranchBlock_len_pos])] at e5
      rw [show (ws8 ++ [remP, tokW, remTailW]) ++ [[]] =
        [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP] ++ tokW :: [remTailW] ++ [[]] from rfl] at e5
      obtain ⟨t6, M6, ht6, e6⟩ := popHeadBranchBlock_exec
        [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP] [remTailW] tokW [] jPop1 L M5
      have ht3_b : t3 ≤ 12 * S + 5120 * S ^ 2 := by
        have hm : fieldsCost [p0] + remP.length + fieldsCost [p1, stkP, p2, nvW, p3, clsP] + 10 ≤
            16 * S := by
          clear * - hfc_p0 h_rem hfc_6 hS60; omega
        have hsq : 20 * (fieldsCost [p0] + remP.length + fieldsCost [p1, stkP, p2, nvW, p3, clsP] + 10) ^ 2 ≤
            20 * (16 * S) ^ 2 := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hm 2)
        have h20 : 20 * (16 * S) ^ 2 = 5120 * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
        clear * - ht3 hfc_p0 hsq h20; omega
      have ht4_b : t4 ≤ 20480 * S ^ 2 :=
        sqK_mul 80 16 20480 ht4 (by rw [← hrem_eq]; clear * - hfc_8 h_rem hS60; omega) (by decide)
      have ht5_b : t5 ≤ 36 * S := by
        rw [fc_app, fc_3] at ht5; clear * - ht5 hfc_8 h_rem htokW_le hremTail_le hS60; omega
      have ht6_b : t6 ≤ 32 * S + 8000 * S ^ 2 := by
        have hfc9 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP] ≤ 16 * S := by
          rw [show [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP] = ws8 ++ [remP] from rfl, fc_app, fc_1]
          clear * - hfc_8 h_rem hS60; omega
        have hm : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP] + fieldsCost [remTailW] +
            tokW.length + ([] : Word).length + 10 ≤ 20 * S := by
          rw [fc_1, List.length_nil]; clear * - hfc9 hremTail_le htokW_le hS60; omega
        have h6 := scale_sq_mul 20 8000 ht6 hfc9 hm (by decide)
        rw [← Nat.mul_assoc 2 16 S] at h6; exact h6
      have hlen_m1 : 0 < ((pushFieldIrred 12).seq
          (seq3 (popHeadBranchBlock 11 0) (tseitinNoopArm 2)
            (tseitinUnaryPopArm tseitinNotValidArm)
            (tseitinUnaryPopArm
              ((nonemptyBranchBlock 15 0).seq2 (tseitinNoopArm 5)
                ((copyFieldEnd 15 0).seq ((unpackNext 16).seq tseitinAndValidArm)))))).len := by
        simp [pushFieldIrred_len_pos]
      have hfc12_le : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW] ≤
          18 * S := by
        rw [show [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW] =
          ws8 ++ [remP, tokW, remTailW] from rfl, fc_app, fc_3]
        clear * - hfc_8 h_rem htokW_le hremTail_le hS60; omega
      have hfc3 : fieldsCost [p0, remP, p1] ≤ 7 * S := by
        rw [fc_3]; clear * - hp0 h_rem hp1 hS60; omega
      have hc9_fn : ∀ (b : Word), b.length ≤ 1 →
          fieldsCost [p2, nvW, p3, clsP, remP, tokW, remTailW, b, []] ≤ 14 * S := by
        intro b hb
        rw [show [p2, nvW, p3, clsP, remP, tokW, remTailW, b, []] =
          [p2, nvW, p3] ++ [clsP, remP, tokW] ++ [remTailW, b, []] from rfl,
          fc_app, fc_app, fc_3, fc_3, fc_3]
        simp only [List.length_nil]
        clear * - hp2 h_nv hp3 h_cls h_rem htokW_le hremTail_le hb hS60; omega
      have htpre_b : t1 + (t2 + (t3 + (t4 + (t5 + t6)))) ≤ 80000 * S ^ 2 := by
        clear * - hS1 hS2 ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b; omega
      have htpre3 : t1 + (t2 + (t3 + (t4 + (t5 + t6)))) ≤ 80000 * S ^ 3 :=
        Nat.le_trans htpre_b (Nat.mul_le_mul_left 80000 hS3)
      rcases tok with _ | _ | _ | v
      · -- tok = 0
        have htok0 : tokW = [] := rfl
        have e5' := e5
        rw [htok0] at e5'
        have e6' := e6
        simp only [htok0, exits3_zero, entry_of_pos tseitinZeroArm_len_pos, List.tail_nil,
          List.append_nil] at e6'
        have hSZ : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, []] +
            2 * nvW.length + 30 ≤ SA := by
          rw [show [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, []] =
            [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW] ++ [[]] from rfl,
            fc_app, fc_1, List.length_nil]
          clear * - hfc12_le h_nv hS60 SA; omega
        obtain ⟨t7, M7, ht7, e7⟩ := tseitinZeroArm_exec SA st.nv p0 remP p1 stkP p2 p3 clsP remP
          tokW remTailW [] hSZ jZero L M6
        rw [htok0] at e7
        have ht7_b : t7 ≤ 299000000000 * S ^ 3 := by
          have : 7000000 * SA ^ 3 = 7000000 * 32768 * S ^ 3 := by
            dsimp only [SA]; rw [Nat.mul_pow, ← Nat.mul_assoc]
          clear * - ht7 this; omega
        refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))), M7, by clear * - htpre3 ht7_b; omega, ?_⟩
        have hres : encodeTState (tseitinFoldStep st) = packFields [remTailW,
            encField (natToBits (2 * st.nv + 1)) ++ stkP, natToBits (st.nv + 1),
            clsP ++ [true, true, false, true, true] ++ encField (natToBits st.nv) ++ [false]] := by
          simp only [tseitinFoldStep, htoks, tseitinStep, encodeTState, tRem, tStk,
            tNv, tCls, List.map_cons, packFields_cons, tseitinStep_cls_0]
          simp [remTailW, stkP, clsP, tRem, tStk, tCls]
        rw [hres]
        exact execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5' (execComp e6' e7)))))
      · -- tok = 1
        have htok1 : tokW = [false, false] := rfl
        have e6' := e6
        simp only [htok1, exits3_one, entry_of_pos hlen_m1, List.tail_cons, List.nil_append] at e6'
        rw [← htok1] at e6'
        obtain ⟨t6bc, M6c, iNot, ht6bc, hiNot, e6bc⟩ := stepBoolPrefix_exec
          (tseitinUnaryPopArm_len_pos _) (tseitinUnaryPopArm_len_pos _)
          S hS60 p0 remP p1 stkP p2 nvW p3 clsP tokW remTailW hfc12_le false jOne L M6
        simp only [Bool.false_eq_true, ↓reduceIte] at hiNot
        obtain ⟨t7p, M10, ht7p, e7p⟩ := tseitinUnaryPopArm_exec tseitinNotValidArm
          tseitinNotValidArm_len_pos S hS60 p0 remP p1 stkP p2 nvW p3 clsP tokW remTailW
          false st.stk (encodeTState (tseitinFoldStep st)) rfl hfc3
          (hc9_fn [false] (by simp)) hfc12_le h_stk hiNot L M6c
          (fun hstk => by
            simp [tseitinFoldStep, htoks, hstk, tseitinStep, encodeTState, remTailW,
              nvW, clsP, tRem, tStk, tNv, tCls, packFields_nil])
          (fun a stkTl hstk haW_le _ hfc16_le bR k3_v M9 => by
            set stkTlW := packFields (stkTl.map natToBits)
            have hS_not : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW,
                [false], [], stkP, natToBits a, stkTlW] +
                2 * (natToBits st.nv).length + 2 * (natToBits a).length + 40 ≤ SA := by
              change fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW,
                  [false], [], stkP, natToBits a, stkTlW] +
                  2 * nvW.length + 2 * (natToBits a).length + 40 ≤ SA
              clear * - hfc16_le h_nv haW_le hS60 SA; omega
            obtain ⟨t10, M10, ht10, e10⟩ := tseitinNotValidArm_exec SA st.nv a p0 remP p1 stkP p2 p3
              clsP remP tokW remTailW [false] [] stkP stkTlW hS_not k3_v L M9
            have ht10_b : t10 ≤ 298000000000 * S ^ 3 := by
              have : 7000000 * SA ^ 3 = 229376000000 * S ^ 3 := by
                dsimp only [SA]; rw [Nat.mul_pow, ← Nat.mul_assoc]
              clear * - ht10 this; omega
            have hres : encodeTState (tseitinFoldStep st) = packFields [remTailW,
                encField (natToBits (2 * st.nv + 1)) ++ stkTlW, natToBits (st.nv + 1),
                clsP ++ ([true, true, true, true, true] ++ encField (natToBits st.nv) ++
                  [true, true] ++ encField (natToBits a) ++ [false]) ++
                  ([true, true, false, true, true] ++ encField (natToBits st.nv) ++
                  [true, false] ++ encField (natToBits a) ++ [false])] := by
              simp only [tseitinFoldStep, htoks, hstk, tseitinStep, encodeTState, tRem, tStk,
                tNv, tCls, tseitinStep_cls_1, remTailW, stkTlW, clsP, List.map_cons,
                packFields_cons, List.append_assoc]
            rw [hres]
            exact ⟨t10, M10, ht10_b, e10⟩)
        refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t6bc + t7p)))))), M10,
          by clear * - htpre3 ht6bc ht7p hS1 hS2 hS3; omega,
          execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6'
            (execComp e6bc e7p))))))⟩
      · -- tok = 2
        have htok2 : tokW = [false, true] := rfl
        have e6' := e6
        simp only [htok2, exits3_one, entry_of_pos hlen_m1, List.tail_cons, List.nil_append] at e6'
        rw [← htok2] at e6'
        obtain ⟨t6bc, M6c, iAnd, ht6bc, hiAnd, e6bc⟩ := stepBoolPrefix_exec
          (tseitinUnaryPopArm_len_pos _) (tseitinUnaryPopArm_len_pos _)
          S hS60 p0 remP p1 stkP p2 nvW p3 clsP tokW remTailW hfc12_le true jOne L M6
        simp only [↓reduceIte] at hiAnd
        obtain ⟨t7p, M13, ht7p, e7p⟩ := tseitinUnaryPopArm_exec _ (by simp [nonemptyBranchBlock_len_pos])
          S hS60 p0 remP p1 stkP p2 nvW p3 clsP tokW remTailW true st.stk
          (encodeTState (tseitinFoldStep st)) rfl hfc3 (hc9_fn [true] (by simp)) hfc12_le h_stk
          hiAnd L M6c
          (fun hstk => by
            simp [tseitinFoldStep, htoks, hstk, tseitinStep, encodeTState, remTailW,
              nvW, clsP, tRem, tStk, tNv, tCls, packFields_nil])
          (fun a stkTl hstk haW_le hstkTlW_le hfc16_le bR nOne M9 => by
            set stkTlW := packFields (stkTl.map natToBits)
            set ws15 := [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW,
              [true], [], stkP, natToBits a]
            set ws16 := ws15 ++ [stkTlW]
            have hfc15 : fieldsCost ws15 ≤ 24 * S := Nat.le_trans (fc_left_le ws15 [stkTlW]) hfc16_le
            obtain ⟨nBr2, nNoop2, nTwo⟩ := s2p nOne
            obtain ⟨t10, M10, ht10, e10⟩ := nonemptyBranchBlock_exec ws15 stkTlW [] nBr2 L M9
            have ht10_b : t10 ≤ 6 * (24 * S) + 16900 * S ^ 2 := by
              have hm : fieldsCost ws15 + stkTlW.length + fieldsCost ([] : List Word) + 10 ≤ 26 * S := by
                rw [show fieldsCost ([] : List Word) = 0 from rfl]; clear * - hfc15 hstkTlW_le hS60; omega
              exact scale_sq_mul 26 16900 ht10 hfc15 hm (by decide)
            cases hstk2 : stkTl with
            | nil =>
                have hst2_e : stkTlW = [] := by simp [stkTlW, hstk2, packFields_nil]
                have hne_s2 : stkTlW.isEmpty = true := by simp [hst2_e]
                rw [hne_s2] at e10
                simp only [ite_true, exits2_zero, entry_of_pos (tseitinNoopArm_len_pos 5)] at e10
                have hS_no : fieldsCost ([p0, remP, p1, stkP, p2] ++ nvW :: p3 :: clsP :: [remP, tokW] ++
                    remTailW :: [[true], [], stkP, natToBits a, []]) + 20 ≤ SA := by
                  rw [show [p0, remP, p1, stkP, p2] ++ nvW :: p3 :: clsP :: [remP, tokW] ++
                      remTailW :: [[true], [], stkP, natToBits a, []] =
                    [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW,
                      [true], [], stkP, natToBits a, stkTlW] by rw [hst2_e]; rfl]
                  clear * - hfc16_le hS60 SA; omega
                obtain ⟨t11, M11, ht11, e11⟩ := tseitinNoopArm_exec SA [p0, remP, p1, stkP, p2] rfl
                  nvW p3 clsP [remP, tokW] rfl remTailW [[true], [], stkP, natToBits a, []]
                  hS_no nNoop2 L M10
                have ht11_b : t11 ≤ 25000000000 * S ^ 3 := by
                  have : 700000 * SA ^ 3 = 22937600000 * S ^ 3 := by
                    dsimp only [SA]; rw [Nat.mul_pow, ← Nat.mul_assoc]
                  clear * - ht11 this; omega
                have he10_s : encodeFields (ws15 ++ stkTlW :: []) ++ blanks M10 =
                  encodeFields ([p0, remP, p1, stkP, p2] ++ nvW :: p3 :: clsP :: [remP, tokW] ++
                    remTailW :: [[true], [], stkP, natToBits a, []]) ++ blanks M10 := by
                  rw [hst2_e]; rfl
                rw [← he10_s] at e11
                have hres : encodeTState (tseitinFoldStep st) = packFields [remTailW, [], nvW, clsP] := by
                  simp [tseitinFoldStep, htoks, tseitinStep, hstk, hstk2, encodeTState,
                    remTailW, nvW, clsP, tRem, tStk, tNv, tCls, packFields_nil]
                rw [hres]
                exact ⟨t10 + t11, M11, by clear * - ht10_b ht11_b hS1 hS2 hS3; omega, execComp e10 e11⟩
            | cons b stkTl2 =>
                set stkTl2W := packFields (stkTl2.map natToBits)
                set ws19 := ws16 ++ [stkTlW, natToBits b, stkTl2W]
                have hstk2_eq : stkTlW = encField (natToBits b) ++ stkTl2W := by
                  simp [stkTlW, hstk2, packFields_cons, stkTl2W]
                have hne_s2 : stkTlW.isEmpty = false := by
                  rw [hstk2_eq]; exact encField_append_nonempty (natToBits b) stkTl2W
                have hbW_le : (natToBits b).length ≤ S := by
                  have h1 : (encField (natToBits b)).length + stkTl2W.length = stkTlW.length := by
                    rw [← List.length_append, ← hstk2_eq]
                  rw [encField_length] at h1; clear * - h1 hstkTlW_le; omega
                have hstkTl2W_le : stkTl2W.length ≤ S := by
                  have h1 : (encField (natToBits b)).length + stkTl2W.length = stkTlW.length := by
                    rw [← List.length_append, ← hstk2_eq]
                  clear * - h1 hstkTlW_le; omega
                rw [hne_s2] at e10
                simp only [Bool.false_eq_true, ite_false, exits2_one,
                  entry_seq, entry_of_pos (copyFieldEnd_len_pos 15 0)] at e10
                have m1_a := sl nTwo; have m2_a := sl nTwo.seq_right; have m3_a := nTwo.seq_right.seq_right
                obtain ⟨t11, M11, ht11, e11⟩ := copyFieldEnd_exec ws15 stkTlW [] m1_a L M10
                rw [exits1_app, entry_seq, entry_of_pos (unpackNext_len_pos 16)] at e11
                rw [show ws15 ++ stkTlW :: [] ++ [stkTlW] =
                  ws16 ++ [encField (natToBits b) ++ stkTl2W] by rw [← hstk2_eq]] at e11
                obtain ⟨t12, M12, ht12, e12⟩ := unpackNext_exec ws16 (natToBits b) stkTl2W m2_a L M11
                rw [exits1_app, entry_of_pos tseitinAndValidArm_len_pos] at e12
                rw [show ws16 ++ [encField (natToBits b) ++ stkTl2W, natToBits b, stkTl2W] = ws19 by
                  rw [← hstk2_eq]] at e12
                have hfc19_le : fieldsCost ws19 ≤ 25 * S := by
                  rw [show ws19 = (([p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW] ++
                      [[true], []]) ++ [stkP, natToBits a, stkTlW]) ++
                      [stkTlW, natToBits b, stkTl2W] from rfl, fc_app, fc_app, fc_app, fc_2, fc_3, fc_3]
                  have hlt : ([true] : Word).length = 1 := rfl
                  have hl0 : ([] : Word).length = 0 := rfl
                  clear * - hfc12_le h_stk haW_le hstkTlW_le hbW_le hstkTl2W_le hS60 hlt hl0; omega
                have hS_and : fieldsCost ws19 + 2 * (natToBits st.nv).length +
                    2 * (natToBits a).length + 2 * (natToBits b).length + 50 ≤ SA := by
                  change fieldsCost ws19 + 2 * nvW.length + 2 * (natToBits a).length +
                      2 * (natToBits b).length + 50 ≤ SA
                  clear * - hfc19_le h_nv haW_le hbW_le hS60 SA; omega
                obtain ⟨t13, M13, ht13, e13⟩ := tseitinAndValidArm_exec SA st.nv a b p0 remP p1
                  stkP p2 p3 clsP remP tokW remTailW [true] [] stkP stkTlW stkTlW stkTl2W hS_and m3_a L M12
                have ht11_b : t11 ≤ 4 * (24 * S) + 16900 * S ^ 2 := by
                  have hm : fieldsCost ws15 + stkTlW.length + fieldsCost ([] : List Word) + 10 ≤ 26 * S := by
                    rw [show fieldsCost ([] : List Word) = 0 from rfl]; clear * - hfc15 hstkTlW_le hS60; omega
                  exact scale_sq_mul 26 16900 ht11 hfc15 hm (by decide)
                have ht12_b : t12 ≤ 54080 * S ^ 2 := by
                  have hfc16' : fieldsCost ws16 ≤ 24 * S := hfc16_le
                  have hm : fieldsCost ws16 + (encField (natToBits b) ++ stkTl2W).length + 10 ≤ 26 * S := by
                    rw [← hstk2_eq]; clear * - hfc16' hstkTlW_le hS60; omega
                  exact sqK_mul 80 26 54080 ht12 hm (by decide)
                have ht13_b : t13 ≤ 295000000000 * S ^ 3 := by
                  have : 9000000 * SA ^ 3 = 294912000000 * S ^ 3 := by
                    dsimp only [SA]; rw [Nat.mul_pow, ← Nat.mul_assoc]
                  clear * - ht13 this; omega
                have hres : encodeTState (tseitinFoldStep st) = packFields [remTailW,
                    encField (natToBits (2 * st.nv + 1)) ++ stkTl2W, natToBits (st.nv + 1),
                    clsP ++ ([true, true, false, true, true] ++ encField (natToBits st.nv) ++
                      [true, true] ++ encField (natToBits a) ++ [false]) ++
                      ([true, true, false, true, true] ++ encField (natToBits st.nv) ++
                      [true, true] ++ encField (natToBits b) ++ [false]) ++
                      ([true, true, true, true, true] ++ encField (natToBits st.nv) ++
                      [true, false] ++ encField (natToBits a) ++
                      [true, false] ++ encField (natToBits b) ++ [false])] := by
                  simp only [tseitinFoldStep, htoks, hstk, hstk2, tseitinStep, encodeTState,
                    tRem, tStk, tNv, tCls, tseitinStep_cls_2, remTailW, stkTl2W, clsP,
                    List.map_cons, packFields_cons, List.append_assoc]
                rw [hres]
                exact ⟨t10 + (t11 + (t12 + t13)), M13,
                  by clear * - ht10_b ht11_b ht12_b ht13_b hS1 hS2 hS3; omega,
                  execComp e10 (execComp e11 (execComp e12 e13))⟩)
        refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t6bc + t7p)))))), M13,
          by clear * - htpre3 ht6bc ht7p hS1 hS2 hS3; omega,
          execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6'
            (execComp e6bc e7p))))))⟩
      · -- tok = v + 3
        have htokV : tokW = true :: natToBits v := rfl
        have e6' := e6
        simp only [htokV, exits3_two, entry_of_pos tseitinVarArm_len_pos, List.tail_cons,
          List.nil_append] at e6'
        rw [← htokV] at e6'
        have hSV : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, natToBits v] +
            2 * (natToBits v).length + 30 ≤ SA := by
          rw [show [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW, natToBits v] =
            [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP, tokW, remTailW] ++ [natToBits v] from rfl,
            fc_app, fc_1]
          have hvW : (natToBits v).length ≤ tokW.length := by simp [htokV]
          clear * - hfc12_le hvW htokW_le hS60 SA; omega
        obtain ⟨t7, M7, ht7, e7⟩ := tseitinVarArm_exec SA v p0 remP p1 stkP p2 nvW p3 clsP remP
          tokW remTailW hSV jVar L M6
        have ht7_b : t7 ≤ 299000000000 * S ^ 3 := by
          have : 4000000 * SA ^ 3 = 4000000 * 32768 * S ^ 3 := by
            dsimp only [SA]; rw [Nat.mul_pow, ← Nat.mul_assoc]
          clear * - ht7 this; omega
        refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))), M7, by clear * - htpre3 ht7_b; omega, ?_⟩
        have hres : encodeTState (tseitinFoldStep st) = packFields [remTailW,
            encField (natToBits (2 * v)) ++ stkP, nvW, clsP] := by
          simp [tseitinFoldStep, htoks, tseitinStep, encodeTState, remTailW, stkP,
            nvW, clsP, tRem, tStk, tNv, tCls, packFields_cons]
        rw [hres]
        exact execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6' e7)))))

attribute [irreducible] tseitinStepBlock

private def tseitinFinishBlock : Block 1 :=
  lookupUnpack4.seq
    ((appendConstIrred 7 [true, true, true]).seq
      ((rawAppendField 3 3).seq
        ((appendConstIrred 7 [false, false]).seq (dropPrefixFields 7))))

private theorem tseitinFinishBlock_len_pos : 0 < tseitinFinishBlock.len := by
  simp [tseitinFinishBlock, lookupUnpack4_len_pos]

private theorem tseitinFinishBlock_exec {p : Program} (r nv : Nat) (cls : BinCNF)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed tseitinFinishBlock p base exits) (L : List Symbol) (M : Nat) :
    let st := TState.mk [] [r] nv cls
    let S := fieldsCost [tRem st, tStk st, tNv st, tCls st] + 30
    ∃ t M', t ≤ 200000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [encodeTState st] ++ blanks M) t
        (exits 0, L, none, encodeFields [encodeFormulaBin (cls ++ [[⟨r, true⟩]])] ++ blanks M') := by
  dsimp only
  set st := TState.mk [] [r] nv cls
  set S := fieldsCost [tRem st, tStk st, tNv st, tCls st] + 30
  set remP := tRem st; set stkP := tStk st; set nvW := tNv st; set clsP := tCls st
  set p3 := encField clsP; set p2 := packFields [nvW, clsP]
  set p1 := packFields [stkP, nvW, clsP]; set p0 := packFields [remP, stkP, nvW, clsP]
  have hS30 : 30 ≤ S := by clear * -; omega
  have hS1 : 1 ≤ S := by clear * - hS30; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hfc4 : fieldsCost [remP, stkP, nvW, clsP] ≤ S := by
    dsimp only [remP, stkP, nvW, clsP, S]; omega
  have h_rem : remP.length ≤ S := Nat.le_trans (fc_mem_le (by simp)) hfc4
  have h_stk : stkP.length ≤ S := Nat.le_trans (fc_mem_le (by simp)) hfc4
  have h_nv : nvW.length ≤ S := Nat.le_trans (fc_mem_le (by simp)) hfc4
  have h_cls : clsP.length ≤ S := Nat.le_trans (fc_mem_le (by simp)) hfc4
  have hp3 : p3.length ≤ 2 * S := by
    have hc := packFields_cost_le [clsP]
    have hcl : p3.length ≤ (packFields [clsP]).length := by
      simp [p3, packFields_cons, packFields_nil]
    have hf : fieldsCost [clsP] ≤ S :=
      Nat.le_trans (fc_right_le [remP, stkP, nvW] [clsP]) hfc4
    clear * - hc hcl hf; omega
  have hp2 : p2.length ≤ 2 * S := by
    have hc := packFields_cost_le [nvW, clsP]
    change p2.length ≤ 2 * fieldsCost [nvW, clsP] at hc
    have hf : fieldsCost [nvW, clsP] ≤ S :=
      Nat.le_trans (fc_right_le [remP, stkP] [nvW, clsP]) hfc4
    clear * - hc hf; omega
  have hp1 : p1.length ≤ 2 * S := by
    have hc := packFields_cost_le [stkP, nvW, clsP]
    change p1.length ≤ 2 * fieldsCost [stkP, nvW, clsP] at hc
    have hf : fieldsCost [stkP, nvW, clsP] ≤ S :=
      Nat.le_trans (fc_right_le [remP] [stkP, nvW, clsP]) hfc4
    clear * - hc hf; omega
  have hp0 : p0.length ≤ 2 * S := by
    have hc := packFields_cost_le [remP, stkP, nvW, clsP]
    change p0.length ≤ 2 * fieldsCost [remP, stkP, nvW, clsP] at hc
    clear * - hc hfc4; omega
  have hfc7 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3] ≤ 12 * S := by
    simp only [fieldsCost]; clear * - hp0 h_rem hp1 h_stk hp2 h_nv hp3 hS30; omega
  unfold tseitinFinishBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right; have i5 := h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := lookupUnpack4_exec remP stkP nvW clsP i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 7 [true, true, true])] at e1
  set ws7 := [p0, remP, p1, stkP, p2, nvW, p3]
  obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec ws7 clsP [true, true, true] rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (rawAppendField_len_pos 3 3)] at e2
  rw [show ws7 ++ [clsP ++ [true, true, true]] =
    [p0, remP, p1] ++ stkP :: [p2, nvW, p3] ++ [clsP ++ [true, true, true]] from rfl] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := rawAppendField_exec [p0, remP, p1] [p2, nvW, p3] stkP
    (clsP ++ [true, true, true]) i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 7 [false, false])] at e3
  set cls1 := (clsP ++ [true, true, true]) ++ stkP
  rw [show [p0, remP, p1] ++ stkP :: ([p2, nvW, p3] ++ [cls1]) = ws7 ++ [cls1] from rfl] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := appendConstIrred_exec ws7 cls1 [false, false] rfl i4 L M3
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 7)] at e4
  set out := cls1 ++ [false, false]
  obtain ⟨t5, M5, ht5, e5⟩ := dropPrefixFields_anyL_exec 7 ws7 rfl out i5 L M4
  have hout_eq : out = encodeFormulaBin (cls ++ [[⟨r, true⟩]]) := by
    simp only [out, cls1, clsP, stkP, tCls, tStk, st, List.map_cons, List.map_nil,
      packFields_cons, packFields_nil, List.append_nil]
    rw [encodeFormulaBin_eq_pref, binClausesPref_append]
    simp only [binClausesPref, encodeClauseBin, encodeLiteralBin, natBinPrefix_eq_encField,
      List.append_nil, List.nil_append, List.cons_append, List.append_assoc]
  have ht1_b : t1 ≤ 30000 * S ^ 2 :=
    mul_pow_le ht1 (by dsimp only [remP, stkP, nvW, clsP, S]; omega)
  have ht2_b : t2 ≤ 28 * S := by
    simp only [List.length_cons, List.length_nil] at ht2; clear * - ht2 hfc7 h_cls hS30; omega
  have ht3_b : t3 ≤ 2 * (7 * S) + 8000 * S ^ 2 := by
    have hfc3 : fieldsCost [p0, remP, p1] ≤ 7 * S := by
      simp only [fieldsCost]; clear * - hp0 h_rem hp1 hS30; omega
    have hm : fieldsCost [p0, remP, p1] + fieldsCost [p2, nvW, p3] + stkP.length +
        (clsP ++ [true, true, true]).length + 10 ≤ 20 * S := by
      rw [fc_3 p2 nvW p3]; simp only [List.length_append, List.length_cons, List.length_nil]
      clear * - hfc3 hp2 h_nv hp3 h_stk h_cls hS30; omega
    exact scale_sq_mul 20 8000 ht3 hfc3 hm (by decide)
  have ht4_b : t4 ≤ 32 * S := by
    simp only [cls1, List.length_append, List.length_cons, List.length_nil] at ht4
    clear * - ht4 hfc7 h_cls h_stk hS30; omega
  have ht5_b : t5 ≤ 135000 * S ^ 3 := by
    have hm : fieldsCost ws7 + out.length + 10 ≤ 15 * S := by
      simp only [out, cls1, List.length_append, List.length_cons, List.length_nil]
      clear * - hfc7 h_cls h_stk hS30; omega
    exact scale_cube_mul 15 135000 ht5 hm (by decide)
  have ht_all : t1 + (t2 + (t3 + (t4 + t5))) ≤ 200000 * S ^ 3 := by
    clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b; omega
  refine ⟨t1 + (t2 + (t3 + (t4 + t5))), M5, ht_all, ?_⟩
  rw [← hout_eq]
  exact execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))

attribute [irreducible] tseitinFinishBlock

private def tseitinInitBlock : Block 1 :=
  (pushFieldIrred 2).seq
    ((appendConstIrred 2 [true]).seq
      ((mapScanIrred 0 1 (fun _ => [true])).seq
        ((pushFieldIrred 3).seq
          ((appendEncFieldEnd 1 1).seq
            (appendConstIrred 3 (encField [] ++ encField [] ++ encField []))))))

private theorem tseitinInitBlock_len_pos : 0 < tseitinInitBlock.len := by
  simp [tseitinInitBlock, pushFieldIrred_len_pos]

private theorem replicate_succ_true_append (xs : Word) :
    [true] ++ xs.flatMap (fun _ => [true]) = List.replicate (xs.length + 1) true := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
      rw [List.length_cons, List.replicate_succ, ← ih]
      simp [List.flatMap_cons]

private theorem tseitinInitBlock_exec {p : Program} (xs toksP : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed tseitinInitBlock p base exits) (L : List Symbol) (M : Nat) :
    let wU := List.replicate (xs.length + 1) true
    let st0 := packFields [toksP, [], [], []]
    let S := xs.length + toksP.length + 20
    ∃ t M', t ≤ 2000 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [xs, toksP] ++ blanks M) t
        (exits 0, L, none, encodeFields [xs, toksP, wU, st0] ++ blanks M') := by
  dsimp only
  set wU := List.replicate (xs.length + 1) true
  set st0 := packFields [toksP, [], [], []]
  set S := xs.length + toksP.length + 20
  have hS20 : 20 ≤ S := by clear * -; omega
  have hS1 : 1 ≤ S := by clear * - hS20; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold tseitinInitBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [xs, toksP] rfl i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 2 [true])] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec [xs, toksP] [] [true] rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 1 _)] at e2
  rw [show [xs, toksP] ++ [[] ++ [true]] = [] ++ xs :: [toksP] ++ [[true]] from rfl] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec [] [toksP] (fun _ => [true]) xs [true] rfl rfl i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 3)] at e3
  rw [replicate_succ_true_append,
    show [] ++ xs :: ([toksP] ++ [wU]) = [xs, toksP, wU] from rfl] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec [xs, toksP, wU] rfl i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos 1 1)] at e4
  rw [show [xs, toksP, wU] ++ [[]] = [xs] ++ toksP :: [wU] ++ [[]] from rfl] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := appendEncFieldEnd_exec [xs] toksP [wU] [] i5 L M4
  rw [exits1_app, entry_of_pos (appendConstIrred_len_pos 3 _)] at e5
  rw [show [xs] ++ toksP :: [wU] ++ [[] ++ encField toksP] =
    [xs, toksP, wU] ++ [encField toksP] from rfl] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := appendConstIrred_exec [xs, toksP, wU] (encField toksP)
    (encField [] ++ encField [] ++ encField []) rfl i6 L M5
  have hst0 : encField toksP ++ (encField [] ++ encField [] ++ encField []) = st0 := by
    simp [st0, packFields_cons, packFields_nil, List.append_assoc]
  have ht1_b : t1 ≤ 3 * S := by rw [fc_2] at ht1; clear * - ht1 hS20; omega
  have ht2_b : t2 ≤ 3 * S := by
    rw [fc_2] at ht2; simp only [List.length_nil, List.length_cons] at ht2; clear * - ht2 hS20; omega
  have ht3_b : t3 ≤ 80 * S ^ 2 := by
    rw [show max ([true] : Word).length ([true] : Word).length + 1 = 2 from rfl, fc_1] at ht3
    simp only [List.length_cons, List.length_nil] at ht3
    have hfac1 : xs.length + 1 ≤ S := by clear * -; omega
    have hfac2 : 2 * xs.length + 2 * (toksP.length + 2) + 2 * (0 + 1 + xs.length * 2) +
        3 * 2 + 16 ≤ 6 * S := by clear * - hS20; omega
    have hmul : (xs.length + 1) * (2 * xs.length + 2 * (toksP.length + 2) +
        2 * (0 + 1 + xs.length * 2) + 3 * 2 + 16) ≤ S * (6 * S) := Nat.mul_le_mul hfac1 hfac2
    have h6s : S * (6 * S) = 6 * S ^ 2 := by rw [Nat.mul_left_comm, ← Nat.pow_two]
    have hfc0 : fieldsCost ([] : List Word) = 0 := rfl
    clear * - ht3 hmul h6s hfc0; omega
  have ht4_b : t4 ≤ 5 * S := by
    rw [fc_3] at ht4; simp only [wU, List.length_replicate] at ht4; clear * - ht4 hS20; omega
  have ht5_b : t5 ≤ 4 * S + 180 * S ^ 2 := by
    have hm : fieldsCost [xs] + toksP.length + fieldsCost [wU] + ([] : Word).length + 10 ≤ 3 * S := by
      rw [fc_1, fc_1]; simp only [wU, List.length_replicate, List.length_nil]; clear * - hS20; omega
    have hfc1 : fieldsCost [xs] ≤ S := by rw [fc_1]; clear * - hS20; omega
    exact scale_sq_mul 3 180 ht5 hfc1 hm (by decide)
  have ht6_b : t6 ≤ 12 * S := by
    rw [fc_3, show (encField ([] : Word) ++ encField ([] : Word) ++ encField ([] : Word)).length = 3
      from rfl, encField_length] at ht6
    simp only [wU, List.length_replicate] at ht6
    clear * - ht6 hS20; omega
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6,
    by clear * - hS1 hS2 ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b; omega, ?_⟩
  rw [hst0] at e6
  exact execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))

attribute [irreducible] tseitinInitBlock

private theorem tseitin_body_singleton {n : Nat} (f : FiniteSearch.Formula n) :
    ∀ (stk : List Nat) (nv : Nat) (cls : BinCNF),
      ∃ r, ((SATCertificate.bodyTokens f).reverse.foldl tseitinStep (stk, nv, cls)).1 = r :: stk := by
  induction f with
  | falsum => intro stk nv cls; exact ⟨2 * nv + 1, rfl⟩
  | neg g ih =>
      intro stk nv cls
      obtain ⟨r, hr⟩ := ih stk nv cls
      simp only [SATCertificate.bodyTokens, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      cases hres : (SATCertificate.bodyTokens g).reverse.foldl tseitinStep (stk, nv, cls) with
      | mk s1 p1 =>
          simp only [hres] at hr; rw [hr]
          exact ⟨2 * p1.1 + 1, rfl⟩
  | conj g₁ g₂ ih₁ ih₂ =>
      intro stk nv cls
      simp only [SATCertificate.bodyTokens, List.reverse_cons, List.reverse_append,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨r₂, hr₂⟩ := ih₂ stk nv cls
      cases hres2 : (SATCertificate.bodyTokens g₂).reverse.foldl tseitinStep (stk, nv, cls) with
      | mk s2 p2 =>
          simp only [hres2] at hr₂; rw [hr₂]
          obtain ⟨r₁, hr₁⟩ := ih₁ (r₂ :: stk) p2.1 p2.2
          cases hres1 : (SATCertificate.bodyTokens g₁).reverse.foldl tseitinStep
              (r₂ :: stk, p2.1, p2.2) with
          | mk s1 p1 =>
              simp only [hres1] at hr₁; rw [hr₁]
              exact ⟨2 * p1.1 + 1, rfl⟩
  | var i => intro stk nv cls; exact ⟨2 * i.val, rfl⟩

private theorem bodyTokens_len_le_encodeBody {n : Nat} (f : FiniteSearch.Formula n) :
    (SATCertificate.bodyTokens f).length ≤ (SATCertificate.encodeBody f).length := by
  induction f with
  | falsum => simp [SATCertificate.bodyTokens, SATCertificate.encodeBody]
  | neg g ih => simp [SATCertificate.bodyTokens, SATCertificate.encodeBody]; omega
  | conj g₁ g₂ ih₁ ih₂ => simp [SATCertificate.bodyTokens, SATCertificate.encodeBody]; omega
  | var i => simp [SATCertificate.bodyTokens, SATCertificate.encodeBody]

private theorem varTok_le_encodeBody {n : Nat} (f : FiniteSearch.Formula n) :
    ∀ v, v + 3 ∈ SATCertificate.bodyTokens f → v + 4 ≤ (SATCertificate.encodeBody f).length := by
  induction f with
  | falsum => simp [SATCertificate.bodyTokens]
  | neg g ih =>
      intro v hv
      simp only [SATCertificate.bodyTokens, List.mem_cons] at hv
      rcases hv with h | h
      · omega
      · simp only [SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil]
        have := ih v h; omega
  | conj g₁ g₂ ih₁ ih₂ =>
      intro v hv
      simp only [SATCertificate.bodyTokens, List.mem_cons, List.mem_append] at hv
      rcases hv with h | h | h
      · omega
      · simp only [SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil]
        have := ih₁ v h; omega
      · simp only [SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil]
        have := ih₂ v h; omega
  | var i =>
      intro v hv
      simp only [SATCertificate.bodyTokens, List.mem_singleton] at hv
      have hvi : v = i.val := by omega
      subst hvi
      simp [SATCertificate.encodeBody, SATCertificate.unary_length]

private theorem drop_eq_cons_props {α : Type} :
    ∀ (xs : List α) (k : Nat) (x : α) (rest : List α),
      xs.drop k = x :: rest → k < xs.length ∧ x ∈ xs ∧ xs.drop (k + 1) = rest
  | [], k, _, _, h => by cases k <;> simp at h
  | _ :: _, 0, _, _, h => by
      simp only [List.drop_zero, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨Nat.zero_lt_succ _, List.mem_cons_self, rfl⟩
  | a :: as, k + 1, x, rest, h => by
      simp only [List.drop_succ_cons] at h
      obtain ⟨hk, hm, hd⟩ := drop_eq_cons_props as k x rest h
      exact ⟨Nat.succ_lt_succ hk, List.mem_cons_of_mem a hm, hd⟩

private theorem packFields_drop_le {α : Type} (f : α → Word) :
    ∀ (xs : List α) (k : Nat),
      (packFields ((xs.drop k).map f)).length ≤ (packFields (xs.map f)).length
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, k + 1 => by
      simp only [List.drop_succ_cons, List.map_cons, packFields_cons, List.length_append]
      exact Nat.le_trans (packFields_drop_le f xs k) (Nat.le_add_left _ _)

private theorem flatMap_length_reverse {α β : Type} (g : α → List β) (xs : List α) :
    (xs.reverse.flatMap g).length = (xs.flatMap g).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih]
      omega

private theorem tseitinFoldStep_iter_eq :
    ∀ (toks : List Nat) (stk : List Nat) (nv : Nat) (cls : BinCNF) (k : Nat),
      toks.length ≤ k →
      let res := toks.foldl tseitinStep (stk, nv, cls)
      Nat.iterate tseitinFoldStep k ⟨toks, stk, nv, cls⟩ = ⟨[], res.1, res.2.1, res.2.2⟩
  | [], stk, nv, cls, k, _ => by
      induction k with
      | zero => rfl
      | succ k ih => simp [Function.iterate_succ_apply', tseitinFoldStep, ih]
  | t :: ts, stk, nv, cls, 0, hk => by simp at hk
  | t :: ts, stk, nv, cls, k + 1, hk => by
      rw [Function.iterate_succ_apply]
      dsimp only [tseitinFoldStep, List.foldl_cons]
      exact tseitinFoldStep_iter_eq ts _ _ _ k (by simp at hk; omega)

private theorem drop_succ_nil {α : Type} :
    ∀ (xs : List α) (k : Nat), xs.drop k = [] → xs.drop (k + 1) = []
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp at h
  | _ :: as, k + 1, h => by
      simp only [List.drop_succ_cons] at h ⊢
      exact drop_succ_nil as k h

private theorem natToBits_le_id (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · unfold natToBits; simp
      · have h_lt : n / 2 < n := Nat.div_lt_self hpos (by decide)
        have ih2 := ih (n / 2) h_lt
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · have hne : n / 2 ≠ 0 := by omega
          have heq : 2 * (n / 2) = n := by omega
          have hbits : natToBits n = false :: natToBits (n / 2) := by
            rw [← heq, natToBits_double]; simp [hne]
          rw [hbits, List.length_cons]
          omega
        · have heq : 2 * (n / 2) + 1 = n := by omega
          rw [← heq, natToBits_succ_double, List.length_cons]
          omega

private theorem add_16_step {a d k B : Nat} (h1 : a ≤ 16 * k * (B + 4)) (h2 : d ≤ 16 * B + 64) :
    a + d ≤ 16 * (k + 1) * (B + 4) := by
  have hmul : 16 * (k + 1) * (B + 4) = 16 * k * (B + 4) + (16 * B + 64) := by
    have h1 : 16 * (k + 1) * (B + 4) = 16 * ((k + 1) * (B + 4)) := Nat.mul_assoc 16 (k + 1) (B + 4)
    have h2 : (k + 1) * (B + 4) = k * (B + 4) + (B + 4) := Nat.add_one_mul k (B + 4)
    have h3 : 16 * (k * (B + 4) + (B + 4)) = 16 * (k * (B + 4)) + 16 * (B + 4) :=
      Nat.mul_add 16 _ _
    have h4 : 16 * (k * (B + 4)) = 16 * k * (B + 4) := (Nat.mul_assoc 16 k (B + 4)).symm
    omega
  omega

private theorem add_16_zero {a k B : Nat} (h1 : a ≤ 16 * k * (B + 4)) :
    a ≤ 16 * (k + 1) * (B + 4) := by
  have h := add_16_step h1 (Nat.zero_le (16 * B + 64))
  omega

private theorem tseitinFoldStep_inv {n : Nat} (f : FiniteSearch.Formula n) :
    let toks := (SATCertificate.bodyTokens f).reverse
    let B := (SATCertificate.encodeBody f).length
    ∀ k,
      let st := Nat.iterate tseitinFoldStep k ⟨toks, [], 0, []⟩
      st.remToks = toks.drop k ∧
      st.nv ≤ k ∧
      st.stk.length ≤ k ∧
      (∀ v ∈ st.stk, (natToBits v).length ≤ B + 2) ∧
      (binClausesPref st.cls).length ≤ 16 * k * (B + 4) := by
  dsimp only
  set toks := (SATCertificate.bodyTokens f).reverse
  set B := (SATCertificate.encodeBody f).length
  have htoks_len : toks.length ≤ B := by
    dsimp only [toks]; rw [List.length_reverse]; exact bodyTokens_len_le_encodeBody f
  have hvar : ∀ v, v + 3 ∈ toks → v + 4 ≤ B := by
    intro v hv
    dsimp only [toks] at hv
    exact varTok_le_encodeBody f v (List.mem_reverse.mp hv)
  intro k
  induction k with
  | zero =>
      simp only [List.drop_zero, Nat.mul_zero, Nat.zero_mul]
      exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ h => False.elim ((List.mem_nil_iff _).mp h),
        Nat.le_refl _⟩
  | succ k ih =>
      obtain ⟨hdrop, hnv, hstk_len, hstk_mem, hcls_len⟩ := ih
      set r := Nat.iterate tseitinFoldStep k ⟨toks, [], 0, []⟩
      rw [Function.iterate_succ_apply']
      cases hd : toks.drop k with
      | nil =>
          have hr_nil : r.remToks = [] := hdrop.trans hd
          have hstep : tseitinFoldStep r = r := by simp [tseitinFoldStep, hr_nil]
          have hd1 : toks.drop (k + 1) = [] := drop_succ_nil toks k hd
          rw [hstep, hd1]
          exact ⟨hr_nil, by omega, by omega, hstk_mem, add_16_zero hcls_len⟩
      | cons tok rem =>
          obtain ⟨hk_lt, htok_mem, hd1⟩ := drop_eq_cons_props toks k tok rem hd
          have hkB : k + 1 ≤ B := Nat.le_trans hk_lt htoks_len
          have hnv_bits : (natToBits r.nv).length ≤ B :=
            Nat.le_trans (natToBits_length_le r.nv)
              (Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self r.nv) hnv)) hkB)
          have hnv1_bits : (natToBits (2 * r.nv + 1)).length ≤ B + 2 := by
            rw [natToBits_succ_double, List.length_cons]; omega
          have hr_cons : r.remToks = tok :: rem := hdrop.trans hd
          have hts : tseitinFoldStep r =
              let res := tseitinStep (r.stk, r.nv, r.cls) tok
              ⟨rem, res.1, res.2.1, res.2.2⟩ := by
            simp only [tseitinFoldStep, hr_cons]
          rw [hts]
          rcases tok with _ | _ | _ | v
          · -- tok = 0
            simp only [tseitinStep]
            refine ⟨hd1.symm, by clear * - hnv; omega,
              by simp only [List.length_cons]; clear * - hstk_len; omega, ?_, ?_⟩
            · intro v hv
              simp only [List.mem_cons] at hv
              rcases hv with rfl | hv
              · exact hnv1_bits
              · exact hstk_mem v hv
            · rw [tseitinStep_cls_0]
              simp only [List.length_append, List.length_cons, List.length_nil, encField_length]
              have hstep := add_16_step hcls_len (d := 2 * (natToBits r.nv).length + 7)
                (by clear * - hnv_bits; omega)
              clear * - hstep; omega
          · -- tok = 1
            cases hs : r.stk with
            | nil =>
                simp only [tseitinStep]
                refine ⟨hd1.symm, by clear * - hnv; omega, by simp,
                  fun _ h => False.elim ((List.mem_nil_iff _).mp h), add_16_zero hcls_len⟩
            | cons a tl =>
                have ha_bits : (natToBits a).length ≤ B + 2 := hstk_mem a (by simp [hs])
                simp only [tseitinStep]
                refine ⟨hd1.symm, by clear * - hnv; omega, ?_, ?_, ?_⟩
                · simp only [hs, List.length_cons] at hstk_len
                  simp only [List.length_cons]; clear * - hstk_len; omega
                · intro v hv
                  simp only [List.mem_cons] at hv
                  rcases hv with rfl | hv
                  · exact hnv1_bits
                  · exact hstk_mem v (by simp [hs, hv])
                · rw [tseitinStep_cls_1]
                  simp only [List.length_append, List.length_cons, List.length_nil, encField_length]
                  have hstep := add_16_step hcls_len
                    (d := 4 * (natToBits r.nv).length + 4 * (natToBits a).length + 20)
                    (by clear * - hnv_bits ha_bits; omega)
                  clear * - hstep; omega
          · -- tok = 2
            cases hs : r.stk with
            | nil =>
                simp only [tseitinStep]
                refine ⟨hd1.symm, by clear * - hnv; omega, by simp,
                  fun _ h => False.elim ((List.mem_nil_iff _).mp h), add_16_zero hcls_len⟩
            | cons a tl =>
                cases tl with
                | nil =>
                    simp only [tseitinStep]
                    refine ⟨hd1.symm, by clear * - hnv; omega, by simp,
                      fun _ h => False.elim ((List.mem_nil_iff _).mp h), add_16_zero hcls_len⟩
                | cons b tl2 =>
                    have ha_bits : (natToBits a).length ≤ B + 2 := hstk_mem a (by simp [hs])
                    have hb_bits : (natToBits b).length ≤ B + 2 := hstk_mem b (by simp [hs])
                    simp only [tseitinStep]
                    refine ⟨hd1.symm, by clear * - hnv; omega, ?_, ?_, ?_⟩
                    · simp only [hs, List.length_cons] at hstk_len
                      simp only [List.length_cons]; clear * - hstk_len; omega
                    · intro v hv
                      simp only [List.mem_cons] at hv
                      rcases hv with rfl | hv
                      · exact hnv1_bits
                      · exact hstk_mem v (by simp [hs, hv])
                    · rw [tseitinStep_cls_2]
                      simp only [List.length_append, List.length_cons, List.length_nil,
                        encField_length]
                      have hstep := add_16_step hcls_len
                        (d := 6 * (natToBits r.nv).length + 4 * (natToBits a).length +
                          4 * (natToBits b).length + 33)
                        (by clear * - hnv_bits ha_bits hb_bits; omega)
                      clear * - hstep; omega
          · -- tok = v + 3
            have hvB : v + 4 ≤ B := hvar v htok_mem
            have hv_bits : (natToBits (2 * v)).length ≤ B + 2 := by
              have h1 : (natToBits v).length ≤ v + 1 :=
                Nat.le_trans (natToBits_length_le v) (Nat.succ_le_succ (Nat.log2_le_self v))
              rw [natToBits_double]; split_ifs
              · simp
              · rw [List.length_cons]; omega
            simp only [tseitinStep]
            refine ⟨hd1.symm, by clear * - hnv; omega,
              by simp only [List.length_cons]; clear * - hstk_len; omega,
              ?_, add_16_zero hcls_len⟩
            intro w hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact hv_bits
            · exact hstk_mem w hw

/-- Clocked Tseitin CNF fold block converting `[xs, packFields ((bodyTokens f).reverse.map tokWord)]`
into `[xs, encodeFormulaBin (formulaToBinCNF f)]` for arbitrary left-stack context `L`. -/
def tseitinBodyBlock : Block 1 :=
  tseitinInitBlock.seq
    ((acrossFields1_irred 2 (runWheel tseitinStepBlock)).seq
      ((acrossFields1_irred 3 tseitinFinishBlock).seq
        (acrossFields1_irred 1 (dropPrefixFields 2))))

/-- `tseitinBodyBlock` has strictly positive instruction block length. -/
theorem tseitinBodyBlock_len_pos : 0 < tseitinBodyBlock.len := by
  simp [tseitinBodyBlock, tseitinInitBlock_len_pos]

/-- Execution specification for `tseitinBodyBlock` in `O(|xs|^7)` physical steps. -/
theorem tseitinBodyBlock_exec {p : Program} {n : Nat} (f : FiniteSearch.Formula n)
    (xs : Word) (hxs_le : (SATCertificate.encodeBody f).length ≤ xs.length)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed tseitinBodyBlock p base exits) (L : List Symbol) (M : Nat) :
    let toksP := packFields ((SATCertificate.bodyTokens f).reverse.map tokWord)
    let S := xs.length + 14
    ∃ t M', t ≤ 5000000000000000 * S ^ 7 ∧
      Executes (step p) (base, L, none, encodeFields [xs, toksP] ++ blanks M) t
        (exits 0, L, none, encodeFields [xs, encodeFormulaBin (formulaToBinCNF f)] ++ blanks M') := by
  dsimp only
  set toks := (SATCertificate.bodyTokens f).reverse
  set B := (SATCertificate.encodeBody f).length
  set toksP := packFields (toks.map tokWord)
  set S := xs.length + 14
  set U := xs.length + 1
  set wU := List.replicate U true
  have hS14 : 14 ≤ S := by clear * -; omega
  have hS1 : 1 ≤ S := by clear * - hS14; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hS6 : S ^ 3 ≤ S ^ 6 := Nat.pow_le_pow_right hS1 (by decide)
  have hS7 : S ^ 6 ≤ S ^ 7 := Nat.pow_le_pow_right hS1 (by decide)
  have hB_S : B ≤ S := by clear * - hxs_le; omega
  have htoks_len : toks.length ≤ B := by
    dsimp only [toks]; rw [List.length_reverse]; exact bodyTokens_len_le_encodeBody f
  have htoksP_len : toksP.length ≤ 3 * B := by
    have h1 := packFields_tokWord_length_le toks
    have h2 : (toks.flatMap SATCertificate.encodeToken).length = B := by
      dsimp only [toks, B]
      rw [flatMap_length_reverse, flatMap_bodyTokens]
    rw [h2] at h1; exact h1
  have hU_S : U ≤ S := by clear * -; omega
  unfold tseitinBodyBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := tseitinInitBlock_exec xs toksP i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 2 _)] at e1
  set st0 : TState := ⟨toks, [], 0, []⟩
  have hst0_eq : packFields [toksP, [], [], []] = encodeTState st0 := by
    simp [encodeTState, tRem, tStk, tNv, tCls, st0, toksP, toks, packFields_nil]
  rw [hst0_eq] at e1
  let Rel : Nat → List Symbol → Prop := fun k R =>
    ∃ M_k, R = encodeFields [encodeTState (Nat.iterate tseitinFoldStep k st0)] ++ blanks M_k
  set Bnd := 2400000000000000 * S ^ 6
  obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields1_irred_exec [xs, toksP] i2
    (L := L) (R := encodeFields [wU] ++ (encodeFields [encodeTState st0] ++ blanks M1))
    (P := fun R' => ∃ M', R' = encodeFields [wU] ++
      (encodeFields [encodeTState (Nat.iterate tseitinFoldStep U st0)] ++ blanks M'))
    (Bnd := (U + 1) * (Bnd + 4 * U + 12))
    (fun {bW eW} hiW => by
      obtain ⟨tw, Rw, htw, ⟨Mw, hRw⟩, hexw⟩ := runWheel_exec U Rel Bnd
        (fun idx {bI eI} hidx hiI L' R_in hRel => by
          obtain ⟨M_k, rfl⟩ := hRel
          set r := Nat.iterate tseitinFoldStep idx st0
          obtain ⟨hdrop, hnv, hstk_len, hstk_mem, hcls_len⟩ := tseitinFoldStep_inv f idx
          change r.remToks = toks.drop idx at hdrop
          change r.nv ≤ idx at hnv
          change r.stk.length ≤ idx at hstk_len
          change ∀ v ∈ r.stk, (natToBits v).length ≤ B + 2 at hstk_mem
          change (binClausesPref r.cls).length ≤ 16 * idx * (B + 4) at hcls_len
          have hrem_le : (tRem r).length ≤ 3 * B := by
            dsimp only [tRem]; rw [hdrop]
            exact Nat.le_trans (packFields_drop_le tokWord toks idx) htoksP_len
          have hstk_w : (tStk r).length ≤ idx * (2 * B + 5) :=
            Nat.le_trans (packFields_map_length_le natToBits (B + 2) r.stk hstk_mem)
              (Nat.mul_le_mul_right _ hstk_len)
          have hnv_w : (tNv r).length ≤ idx :=
            Nat.le_trans (natToBits_le_id r.nv) hnv
          have hidx_S : idx ≤ xs.length := by clear * - hidx U; omega
          have hmul1 : idx * (2 * B + 5) ≤ xs.length * (2 * xs.length + 5) :=
            Nat.mul_le_mul hidx_S (by clear * - hxs_le; omega)
          have hmul2 : idx * (B + 4) ≤ xs.length * (xs.length + 4) :=
            Nat.mul_le_mul hidx_S (by clear * - hxs_le; omega)
          have hS_step : fieldsCost [tRem r, tStk r, tNv r, tCls r] + 60 ≤ 20 * S ^ 2 := by
            simp only [fieldsCost, tCls]
            have h2a : xs.length * (2 * xs.length + 5) = 2 * xs.length ^ 2 + 5 * xs.length := by
              rw [Nat.mul_add, Nat.mul_left_comm, ← Nat.pow_two]; omega
            have h2b : xs.length * (xs.length + 4) = xs.length ^ 2 + 4 * xs.length := by
              rw [Nat.mul_add, ← Nat.pow_two]; omega
            have hS_sq : S ^ 2 = xs.length ^ 2 + 28 * xs.length + 196 := by
              dsimp only [S]; rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.pow_two]
              omega
            have h16 : 16 * idx * (B + 4) ≤ 16 * (xs.length ^ 2 + 4 * xs.length) := by
              rw [Nat.mul_assoc 16 idx (B + 4), ← h2b]; exact Nat.mul_le_mul_left 16 hmul2
            clear * - hrem_le hstk_w hnv_w hcls_len hmul1 h2a h16 hxs_le hS_sq hidx_S; omega
          obtain ⟨ti, Mi, hti, ei⟩ := tseitinStepBlock_exec r hiI L' M_k
          have hti_b : ti ≤ Bnd := by
            have hcube : (fieldsCost [tRem r, tStk r, tNv r, tCls r] + 60) ^ 3 ≤
                (20 * S ^ 2) ^ 3 := Nat.pow_le_pow_left hS_step 3
            have hpow : (20 * S ^ 2) ^ 3 = 8000 * S ^ 6 := by rw [Nat.mul_pow, ← Nat.pow_mul]
            have hBnd_eq : Bnd = 300000000000 * (8000 * S ^ 6) := by
              dsimp only [Bnd]; rw [← Nat.mul_assoc]
            rw [hpow] at hcube
            exact Nat.le_trans hti (by rw [hBnd_eq]; exact Nat.mul_le_mul_left _ hcube)
          dsimp only [Rel]
          rw [Function.iterate_succ_apply']
          refine ⟨ti, _, hti_b, ⟨Mi, rfl⟩, ?_⟩
          rw [entry_of_pos tseitinStepBlock_len_pos]; exact ei)
        hiW (leftStack [xs, toksP] L) (encodeFields [encodeTState st0] ++ blanks M1) ⟨M1, rfl⟩
      exact ⟨tw, encodeFields [wU] ++ Rw, htw, ⟨Mw, by rw [hRw]⟩, hexw⟩)
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 3 _)] at e2
  set stF := Nat.iterate tseitinFoldStep U st0
  obtain ⟨r, hr_stk⟩ := tseitin_body_singleton f [] 0 []
  set res := toks.foldl tseitinStep ([], 0, [])
  have hres_eq : stF = ⟨[], res.1, res.2.1, res.2.2⟩ :=
    tseitinFoldStep_iter_eq toks [] 0 [] U (by clear * - htoks_len hxs_le U; omega)
  cases hres_p : res with
  | mk s1 p1 =>
      cases p1 with
      | mk nvF clsF =>
          simp only [hres_p] at hr_stk hres_eq
          have hs1_eq : s1 = [r] := hr_stk
          subst hs1_eq
          have hstF_mk : stF = TState.mk [] [r] nvF clsF := hres_eq
          have hdef_bin : formulaToBinCNF f = clsF ++ [[⟨r, true⟩]] := by
            unfold formulaToBinCNF
            have h1 : (SATCertificate.bodyTokens f).reverse.foldl tseitinStep ([], 0, []) =
                ([r], nvF, clsF) := hres_p
            simp only [h1]
          have h14s : 14 * S ≤ S ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul_right S hS14
          obtain ⟨_, hnvF, hstkF_len, hstkF_mem, hclsF_len⟩ := tseitinFoldStep_inv f U
          change stF.nv ≤ U at hnvF
          change stF.stk.length ≤ U at hstkF_len
          change ∀ v ∈ stF.stk, (natToBits v).length ≤ B + 2 at hstkF_mem
          change (binClausesPref stF.cls).length ≤ 16 * U * (B + 4) at hclsF_len
          rw [hstF_mk] at hnvF hstkF_mem hclsF_len
          have hS_fin : fieldsCost [tRem ⟨[], [r], nvF, clsF⟩, tStk ⟨[], [r], nvF, clsF⟩,
              tNv ⟨[], [r], nvF, clsF⟩, tCls ⟨[], [r], nvF, clsF⟩] + 30 ≤ 22 * S ^ 2 := by
            have hr_b : (natToBits r).length ≤ B + 2 := hstkF_mem r List.mem_cons_self
            have hrem0 : (tRem ⟨[], [r], nvF, clsF⟩).length = 0 := rfl
            have hstk0 : (tStk ⟨[], [r], nvF, clsF⟩).length ≤ 2 * B + 5 := by
              simp [tStk, packFields_cons, packFields_nil, encField_length]; omega
            have hnv0 : (tNv ⟨[], [r], nvF, clsF⟩).length ≤ U :=
              Nat.le_trans (natToBits_le_id nvF) hnvF
            have hcls0 : (tCls ⟨[], [r], nvF, clsF⟩).length ≤ 16 * U * (B + 4) := hclsF_len
            have hmul : U * (B + 4) ≤ S * (S + 4) := Nat.mul_le_mul hU_S (by clear * - hB_S; omega)
            have hS_sq : S * (S + 4) = S ^ 2 + 4 * S := by rw [Nat.mul_add, ← Nat.pow_two, Nat.mul_comm S 4]
            have h16 : 16 * (U * (B + 4)) ≤ 16 * (S ^ 2 + 4 * S) := by
              rw [← hS_sq]; exact Nat.mul_le_mul_left 16 hmul
            rw [Nat.mul_assoc 16 U (B + 4)] at hcls0
            simp only [fieldsCost, hrem0]
            clear * - hstk0 hnv0 hcls0 h16 hB_S hU_S hS14 hS2 h14s; omega
          set stFin := TState.mk [] [r] nvF clsF
          have hSfin_Bnd : 200000 * (fieldsCost [tRem stFin, tStk stFin, tNv stFin, tCls stFin] + 30) ^ 3 ≤
              2200000000 * S ^ 6 := by
            have hc := Nat.pow_le_pow_left hS_fin 3
            have hp : (22 * S ^ 2) ^ 3 = 10648 * S ^ 6 := by rw [Nat.mul_pow, ← Nat.pow_mul]
            rw [hp] at hc
            exact Nat.le_trans (Nat.mul_le_mul_left _ hc) (by omega)
          rw [show encodeFields [xs, toksP] ++ (encodeFields [wU] ++
              (encodeFields [encodeTState stF] ++ blanks M2)) =
            encodeFields [xs, toksP, wU] ++ (encodeFields [encodeTState stFin] ++ blanks M2) by
            rw [hstF_mk, show [xs, toksP, wU] = [xs, toksP] ++ [wU] from rfl, encodeFields_append,
              List.append_assoc]] at e2
          obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields1_irred_exec [xs, toksP, wU] i3
            (L := L) (R := encodeFields [encodeTState stFin] ++ blanks M2)
            (P := fun R' => ∃ M', R' =
              encodeFields [encodeFormulaBin (formulaToBinCNF f)] ++ blanks M')
            (Bnd := 2200000000 * S ^ 6)
            (fun {bF eF} hF => by
              obtain ⟨tf, Mf, htf, ef⟩ := tseitinFinishBlock_exec r nvF clsF hF
                (leftStack [xs, toksP, wU] L) M2
              have ef' : Executes (step p) (bF, leftStack [xs, toksP, wU] L, none,
                  encodeFields [encodeTState stFin] ++ blanks M2) tf
                  (eF 0, leftStack [xs, toksP, wU] L, none,
                    encodeFields [encodeFormulaBin (formulaToBinCNF f)] ++ blanks Mf) := by
                rw [hdef_bin]; exact ef
              refine ⟨tf, _, Nat.le_trans htf hSfin_Bnd, ⟨Mf, rfl⟩, ?_⟩
              rw [entry_of_pos tseitinFinishBlock_len_pos]; exact ef')
          rw [exits1_app, entry_of_pos (acrossFields1_irred_len_pos 1 _)] at e3
          set outW := encodeFormulaBin (formulaToBinCNF f)
          have hout_len : outW.length ≤ 22 * S ^ 2 := by
            simp only [outW, hdef_bin]
            rw [encodeFormulaBin_eq_pref, binClausesPref_append]
            have hr_b : (natToBits r).length ≤ B + 2 := hstkF_mem r List.mem_cons_self
            have h1 : (binClausesPref clsF).length ≤ 16 * U * (B + 4) := hclsF_len
            have hmul : U * (B + 4) ≤ S * (S + 4) := Nat.mul_le_mul hU_S (by clear * - hB_S; omega)
            have hS_sq : S * (S + 4) = S ^ 2 + 4 * S := by rw [Nat.mul_add, ← Nat.pow_two, Nat.mul_comm S 4]
            have h16 : 16 * (U * (B + 4)) ≤ 16 * (S ^ 2 + 4 * S) := by
              rw [← hS_sq]; exact Nat.mul_le_mul_left 16 hmul
            rw [Nat.mul_assoc 16 U (B + 4)] at h1
            simp only [binClausesPref, encodeClauseBin, encodeLiteralBin, natBinPrefix_eq_encField,
              encField_length, List.length_append, List.length_cons, List.length_nil]
            clear * - h1 h16 hr_b hB_S hS14 hS2 h14s; omega
          rw [show encodeFields [xs, toksP, wU] ++ (encodeFields [outW] ++ blanks M3) =
            encodeFields [xs] ++ (encodeFields ([toksP, wU] ++ [outW]) ++ blanks M3) by
            rw [show [xs, toksP, wU] = [xs] ++ [toksP, wU] from rfl, encodeFields_append,
              List.append_assoc, ← List.append_assoc (encodeFields [toksP, wU]),
              ← encodeFields_append]] at e3
          have hS_drop : fieldsCost [toksP, wU] + outW.length + 10 ≤ 28 * S ^ 2 := by
            rw [fc_2]; simp only [wU, List.length_replicate]
            clear * - htoksP_len hB_S hout_len hS14 hS2; omega
          have hSdrop_Bnd : 40 * (fieldsCost [toksP, wU] + outW.length + 10) ^ 3 ≤
              900000 * S ^ 6 := by
            have hc := Nat.pow_le_pow_left hS_drop 3
            have hp : (28 * S ^ 2) ^ 3 = 21952 * S ^ 6 := by rw [Nat.mul_pow, ← Nat.pow_mul]
            rw [hp] at hc
            exact Nat.le_trans (Nat.mul_le_mul_left _ hc) (by omega)
          obtain ⟨t4, R4, ht4, ⟨M4, rfl⟩, e4⟩ := acrossFields1_irred_exec [xs] i4
            (L := L) (R := encodeFields ([toksP, wU] ++ [outW]) ++ blanks M3)
            (P := fun R' => ∃ M', R' = encodeFields [outW] ++ blanks M')
            (Bnd := 900000 * S ^ 6)
            (fun {bD eD} hD => by
              obtain ⟨td, Md, htd, ed⟩ := dropPrefixFields_anyL_exec 2 [toksP, wU] rfl outW hD
                (leftStack [xs] L) M3
              refine ⟨td, _, Nat.le_trans htd hSdrop_Bnd, ⟨Md, rfl⟩, ?_⟩
              rw [entry_of_pos (dropPrefixFields_len_pos 2)]; exact ed)
          have ht1_b : t1 ≤ 2000 * (5 * S) ^ 2 := by
            have : xs.length + toksP.length + 20 ≤ 5 * S := by
              clear * - htoksP_len hB_S hS14; omega
            exact Nat.le_trans ht1 (Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left this 2))
          have ht2_b : t2 ≤ 4900000000000000 * S ^ 7 := by
            have hp : (U + 1) * (Bnd + 4 * U + 12) ≤ (S + 1) * (2400000000000000 * S ^ 6 + 4 * S + 12) :=
              Nat.mul_le_mul (by clear * - hU_S; omega) (by clear * - hU_S; omega)
            have h4 : 4 * S + 12 ≤ 5 * S := by clear * - hS14; omega
            have hj_k : (S + 1) * (2400000000000000 * S ^ 6 + 4 * S + 12) ≤
                (S + 1) * (2400000000000000 * S ^ 6 + 5 * S) :=
              Nat.mul_le_mul_left (S + 1) (by clear * - h4; omega)
            have hprod : (S + 1) * (2400000000000000 * S ^ 6 + 5 * S) ≤
                (S + S) * (2400000000000005 * S ^ 6) :=
              Nat.mul_le_mul (by clear * - hS1; omega) (by
                have := Nat.mul_le_mul_left 5 (Nat.le_trans hS2 (Nat.le_trans hS3 hS6))
                omega)
            have hrw : (S + S) * (2400000000000005 * S ^ 6) = 4800000000000010 * S ^ 7 := by
              have h2s : S + S = 2 * S := by omega
              rw [h2s, Nat.mul_assoc, Nat.mul_left_comm S 2400000000000005 (S ^ 6), ← Nat.mul_assoc 2,
                ← Nat.pow_succ']
            have hfc_2 : fieldsCost [xs, toksP] ≤ 10 * S := by
              rw [fc_2]; clear * - htoksP_len hB_S hS14; omega
            have hS_7 : S ≤ S ^ 7 := Nat.le_trans hS2 (Nat.le_trans hS3 (Nat.le_trans hS6 hS7))
            clear * - ht2 hp hj_k hprod hrw hfc_2 hS_7; omega
          have ht_all : t1 + (t2 + (t3 + t4)) ≤ 5000000000000000 * S ^ 7 := by
            have h5s : 2000 * (5 * S) ^ 2 = 50000 * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
            rw [h5s] at ht1_b
            have ht1_7 : t1 ≤ 50000 * S ^ 7 :=
              Nat.le_trans ht1_b (Nat.mul_le_mul_left 50000 (Nat.le_trans hS3 (Nat.le_trans hS6 hS7)))
            have ht3_7 : t3 ≤ 2300000000 * S ^ 7 := by
              have hfc_3 : fieldsCost [xs, toksP, wU] ≤ 15 * S := by
                rw [fc_3]; simp only [wU, List.length_replicate]
                clear * - htoksP_len hB_S hS14; omega
              have hS_7 : S ≤ S ^ 7 := Nat.le_trans hS2 (Nat.le_trans hS3 (Nat.le_trans hS6 hS7))
              have h67 := Nat.mul_le_mul_left 2200000000 hS7
              clear * - ht3 hfc_3 hS14 hS_7 h67; omega
            have ht4_7 : t4 ≤ 1000000 * S ^ 7 := by
              have hfc_1 : fieldsCost [xs] ≤ 3 * S := by rw [fc_1]; clear * - hS14; omega
              have hS_7 : S ≤ S ^ 7 := Nat.le_trans hS2 (Nat.le_trans hS3 (Nat.le_trans hS6 hS7))
              have h67 := Nat.mul_le_mul_left 900000 hS7
              clear * - ht4 hfc_1 hS14 hS_7 h67; omega
            clear * - ht1_7 ht2_b ht3_7 ht4_7; omega
          refine ⟨t1 + (t2 + (t3 + t4)), M4, ht_all, ?_⟩
          rw [show encodeFields [xs, toksP, List.replicate (xs.length + 1) true, encodeTState st0] =
            encodeFields [xs, toksP] ++ (encodeFields [wU] ++ (encodeFields [encodeTState st0])) by
            rw [show [xs, toksP, List.replicate (xs.length + 1) true, encodeTState st0] =
              [xs, toksP] ++ ([wU] ++ [encodeTState st0]) from rfl, encodeFields_append,
              encodeFields_append], List.append_assoc, List.append_assoc] at e1
          rw [show encodeFields [xs] ++ (encodeFields [outW] ++ blanks M4) =
            encodeFields [xs, outW] ++ blanks M4 by
            rw [show [xs, outW] = [xs] ++ [outW] from rfl, encodeFields_append,
              List.append_assoc]] at e4
          exact execComp e1 (execComp e2 (execComp e3 e4))

attribute [irreducible] tseitinBodyBlock

/-! ### Section 1D: End-to-End Reverse Reduction (`satWord ≤_p satWordBin`) -/

/-- Polynomial-time computable map translating unary-indexed propositional formulas (`SATCertificate.satWord`)
into equisatisfiable binary-indexed CNF instances (`satWordBin`). -/
def unaryToBinMap (xs : Word) : Word :=
  match SATCertificate.decodeFormula xs with
  | none => badBin
  | some ⟨_, f⟩ => encodeFormulaBin (formulaToBinCNF f)

/-- Complete `BinaryMachine` transducer block computing `unaryToBinMap` on `[xs]`. -/
def unaryToBinBlock : Block 1 :=
  isWellFormedUnaryBlock.seq2
    ((pushFieldIrred 1).seq (dropPrefixFields 1))
    (uLexBlock.seq (tseitinBodyBlock.seq (dropPrefixFields 1)))

/-- `unaryToBinBlock` has strictly positive instruction block length. -/
theorem unaryToBinBlock_len_pos : 0 < unaryToBinBlock.len := by
  simp [unaryToBinBlock, isWellFormedUnaryBlock_len_pos]

/-- `unaryToBinBlock` computes `unaryToBinMap` on every word `xs` in `O(|xs|^7)` steps. -/
theorem unaryToBinBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed unaryToBinBlock p base exits) (L : List Symbol) (M : Nat) (xs : Word) :
    ∃ t M', t ≤ 1000000000000000000 * (xs.length + 10) ^ 7 ∧
      Executes (step p) (base, L, none, encodeFields [xs] ++ blanks M) t
        (exits 0, L, none, encodeFields [unaryToBinMap xs] ++ blanks M') := by
  set S := xs.length + 14
  have hS14 : 14 ≤ S := by clear * -; omega
  have hS1 : 1 ≤ S := by clear * - hS14; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hS4 : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  have hS7 : S ^ 4 ≤ S ^ 7 := Nat.pow_le_pow_right hS1 (by decide)
  have hS_pow : S ^ 7 ≤ 128 * (xs.length + 10) ^ 7 := by
    have h2 : S ≤ 2 * (xs.length + 10) := by dsimp only [S]; omega
    have hp := Nat.pow_le_pow_left h2 7
    have h27 : (2 * (xs.length + 10)) ^ 7 = 128 * (xs.length + 10) ^ 7 := by rw [Nat.mul_pow]
    rw [h27] at hp; exact hp
  unfold unaryToBinBlock at h
  obtain ⟨iWF, iBad, iGood⟩ := s2p h
  obtain ⟨t1, M1, ht1, e1⟩ := isWellFormedUnaryBlock_exec iWF xs L M
  cases hdec : SATCertificate.decodeFormula xs with
  | none =>
      simp only [hdec] at e1
      rw [exits2_zero, entry_seq, entry_of_pos (pushFieldIrred_len_pos 1)] at e1
      have j1 := sl iBad; have j2 := iBad.seq_right
      obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [xs] rfl j1 L M1
      rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 1)] at e2
      obtain ⟨t3, M3, ht3, e3⟩ := dropPrefixFields_anyL_exec 1 [xs] rfl [] j2 L M2
      have hbad : unaryToBinMap xs = [] := by simp [unaryToBinMap, hdec, badBin]
      rw [hbad]
      have ht1_7 : t1 ≤ 100000 * S ^ 7 :=
        Nat.le_trans ht1 (Nat.mul_le_mul_left _ (Nat.le_trans hS4 hS7))
      have ht2_7 : t2 ≤ 2 * S := by rw [fc_1] at ht2; clear * - ht2 hS14; omega
      have ht3_7 : t3 ≤ 40 * S ^ 3 := by
        have hm : fieldsCost [xs] + ([] : Word).length + 10 ≤ S := by
          rw [fc_1]; simp only [List.length_nil]; clear * - hS14; omega
        exact mul_pow_le ht3 hm
      have ht_all : t1 + (t2 + t3) ≤ 1000000000000000000 * (xs.length + 10) ^ 7 := by
        have ht2_s : t2 ≤ 2 * S ^ 7 :=
          Nat.le_trans ht2_7 (Nat.mul_le_mul_left 2 (Nat.le_trans hS2 (Nat.le_trans hS3 (Nat.le_trans hS4 hS7))))
        have ht3_s : t3 ≤ 40 * S ^ 7 :=
          Nat.le_trans ht3_7 (Nat.mul_le_mul_left 40 (Nat.le_trans hS4 hS7))
        clear * - ht1_7 ht2_s ht3_s hS_pow; omega
      exact ⟨t1 + (t2 + t3), M3, ht_all, execComp e1 (execComp e2 e3)⟩
  | some p_f =>
      rcases p_f with ⟨n, f⟩
      simp only [hdec] at e1
      have hxs_enc : xs = SATCertificate.encodeFormula f := SATCertificate.decodeFormula_sound hdec
      have hxs_body : (SATCertificate.encodeBody f).length ≤ xs.length := by
        rw [hxs_enc]; simp only [SATCertificate.encodeFormula, List.length_append]
        omega
      rw [exits2_one, entry_seq, entry_of_pos uLexBlock_len_pos] at e1
      have j1 := sl iGood; have j2 := sl iGood.seq_right; have j3 := iGood.seq_right.seq_right
      obtain ⟨t2, M2, ht2, e2⟩ := uLexBlock_exec f xs hxs_body j1 L M1
      rw [exits1_app, entry_seq, entry_of_pos tseitinBodyBlock_len_pos] at e2
      obtain ⟨t3, M3, ht3, e3⟩ := tseitinBodyBlock_exec f xs hxs_body j2 L M2
      rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 1)] at e3
      set out := encodeFormulaBin (formulaToBinCNF f)
      obtain ⟨t4, M4, ht4, e4⟩ := dropPrefixFields_anyL_exec 1 [xs] rfl out j3 L M3
      have hout_len : out.length ≤ 100 * S ^ 2 := by
        have hlen := encodeFormulaBin_formulaToBinCNF_length_le f
        have hlog : Nat.log2 (2 * xs.length + 4) ≤ 2 * xs.length + 4 := Nat.log2_le_self _
        rw [← hxs_enc] at hlen
        have h_in : 2 + 3 * (2 * Nat.log2 (2 * xs.length + 4) + 5) ≤ 12 * xs.length + 42 := by
          clear * - hlog; omega
        have hm := Nat.mul_le_mul_left (3 * xs.length + 1) h_in
        have hxx : (3 * xs.length + 1) * (12 * xs.length + 42) + 1 ≤
            100 * (xs.length ^ 2 + 28 * xs.length + 196) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 3 xs.length (12 * xs.length),
            Nat.mul_left_comm xs.length 12 xs.length, ← Nat.mul_assoc 3 12, ← Nat.pow_two]
          omega
        have hS_sq : S ^ 2 = xs.length ^ 2 + 28 * xs.length + 196 := by
          dsimp only [S]; rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.pow_two]; omega
        dsimp only [out]
        clear * - hlen hm hxx hS_sq; omega
      have ht1_7 : t1 ≤ 100000 * S ^ 7 :=
        Nat.le_trans ht1 (Nat.mul_le_mul_left _ (Nat.le_trans hS4 hS7))
      have ht2_7 : t2 ≤ 4000000000000 * S ^ 7 :=
        Nat.le_trans ht2 (Nat.mul_le_mul_left _ hS7)
      have ht4_7 : t4 ≤ 4000000000 * S ^ 7 := by
        have hm : fieldsCost [xs] + out.length + 10 ≤ 101 * S ^ 2 := by
          rw [fc_1]; clear * - hout_len hS14 hS2; omega
        have hc := Nat.pow_le_pow_left hm 3
        have hp : (101 * S ^ 2) ^ 3 = 1030301 * S ^ 6 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        rw [hp] at hc
        have ht4_6 : t4 ≤ 4000000000 * S ^ 6 := Nat.le_trans ht4 (by
          have := Nat.mul_le_mul_left 40 hc; clear * - this; omega)
        have hS6_7 : S ^ 6 ≤ S ^ 7 := Nat.pow_le_pow_right hS1 (by decide)
        exact Nat.le_trans ht4_6 (Nat.mul_le_mul_left _ hS6_7)
      have ht3_7 : t3 ≤ 5000000000000000 * S ^ 7 := ht3
      have ht_all : t1 + (t2 + (t3 + t4)) ≤ 1000000000000000000 * (xs.length + 10) ^ 7 := by
        clear * - ht1_7 ht2_7 ht3_7 ht4_7 hS_pow; omega
      refine ⟨t1 + (t2 + (t3 + t4)), M4, ht_all, ?_⟩
      have hmap : unaryToBinMap xs = out := by simp [unaryToBinMap, hdec, out]
      rw [hmap]
      exact execComp e1 (execComp e2 (execComp e3 e4))

attribute [irreducible] unaryToBinBlock

/-- Polynomial bit-length upper bound (`≤ 1000 * (|xs| + 1)^7`) for `unaryToBinMap xs`. -/
theorem unaryToBinMap_length_le (xs : Word) :
    (unaryToBinMap xs).length ≤ 1000 * (xs.length + 1) ^ 7 := by
  cases hdec : SATCertificate.decodeFormula xs with
  | none => simp [unaryToBinMap, hdec, badBin]
  | some p_f =>
      rcases p_f with ⟨n, f⟩
      have hxs := SATCertificate.decodeFormula_sound hdec
      have hlen := encodeFormulaBin_formulaToBinCNF_length_le f
      have hlog : Nat.log2 (2 * xs.length + 4) ≤ 2 * xs.length + 4 := Nat.log2_le_self _
      rw [← hxs] at hlen
      have h_in : 2 + 3 * (2 * Nat.log2 (2 * xs.length + 4) + 5) ≤ 12 * xs.length + 42 := by
        clear * - hlog; omega
      have hm := Nat.mul_le_mul_left (3 * xs.length + 1) h_in
      have h2 : (3 * xs.length + 1) * (12 * xs.length + 42) + 1 ≤ 1000 * (xs.length + 1) ^ 2 := by
        have hprod : (3 * xs.length + 1) * (12 * xs.length + 42) + 1 =
            36 * (xs.length * xs.length) + 138 * xs.length + 43 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 3 xs.length (12 * xs.length),
            Nat.mul_left_comm xs.length 12 xs.length, ← Nat.mul_assoc 3 12]
          omega
        have hsq1 : (xs.length + 1) ^ 2 = xs.length * xs.length + 2 * xs.length + 1 := by
          rw [Nat.pow_two, Nat.add_mul, Nat.mul_add]; omega
        rw [hprod, hsq1]; omega
      have h3 : 1000 * (xs.length + 1) ^ 2 ≤ 1000 * (xs.length + 1) ^ 7 :=
        Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_right (by omega) (by decide))
      simp only [unaryToBinMap, hdec]
      clear * - hlen hm h2 h3; omega

/-- Exact satisfiability preservation: `SATCertificate.satWord xs = satWordBin (unaryToBinMap xs)`. -/
theorem satWord_eq_satWordBin_unaryToBinMap (xs : Word) :
    SATCertificate.satWord xs = satWordBin (unaryToBinMap xs) := by
  cases hdec : SATCertificate.decodeFormula xs with
  | none =>
      simp only [unaryToBinMap, hdec, SATCertificate.satWord_malformed hdec, satWordBin_badBin]
  | some p_f =>
      rcases p_f with ⟨n, f⟩
      have hxs := SATCertificate.decodeFormula_sound hdec
      apply Bool.eq_iff_iff.mpr
      simp only [unaryToBinMap, hdec]
      rw [hxs, SATCertificate.satWord_encodeFormula_iff, satWordBin_encodeFormulaBin_iff]
      exact tseitin_equisatisfiable f

/-- Unconditional polynomial-time many-one reduction from unary-indexed propositional `SAT`
(`SATCertificate.satWord`) to binary-indexed CNF `SAT` (`satWordBin`) on `BinaryMachine`. -/
theorem polyTimeReduces_satWord_satWordBin :
    PolyTimeReduces SATCertificate.satWord satWordBin :=
  ⟨unaryToBinMap,
    ⟨unaryToBinBlock, 1000000000000000000, 7, unaryToBinBlock_len_pos,
      fun x => Nat.le_trans (unaryToBinMap_length_le x) (Nat.mul_le_mul_right _ (by decide)),
      fun L M hi x => unaryToBinBlock_exec hi L M x⟩,
    satWord_eq_satWordBin_unaryToBinMap⟩

/-! ## Section 2: Constructive `P` and `P/poly` Closure & Class Equivalences -/

/-- Downward closure of `SATCertificate.InP` under `PolyTimeReduces`. Given a clocked block
reducer `B` running in `c₁ * (|x| + 10)^k₁` steps and output-length bound `|f x| ≤ c₁ * (|x| + 1)^k₁`,
composing `B` with a polynomial-time decider `p₂` for `L₂` via `branchPreprocessProgramBool`
yields a clocked polynomial-time `BinaryMachine` decider for `L₁`. -/
theorem inP_of_polyTimeReduces {L₁ L₂ : Word → Bool}
    (hRed : PolyTimeReduces L₁ L₂) (hP : SATCertificate.InP L₂) : SATCertificate.InP L₁ := by
  rcases hRed with ⟨f, ⟨B, c₁, k₁, hB_pos, hf_len, hB_exec⟩, h_eq⟩
  rcases hP with ⟨p₂, c₂, k₂, hp₂⟩
  let K := k₁ + k₁ * k₂ + 1
  let C := c₁ * 10 ^ k₁ + c₂ * (c₁ + 1) ^ k₂ + 3
  refine ⟨branchPreprocessProgramBool (B.retarget (fun _ => 0)) p₂ false, C, K, fun x => ?_⟩
  have hM1 : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h1_K : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow K _ hM1
  have hk1_K : k₁ ≤ K := by clear * -; omega
  have hkk_K : k₁ * k₂ ≤ K := by clear * -; omega
  have hpow1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K := Nat.pow_le_pow_right hM1 hk1_K
  have hpow_mul : ((x.length + 1) ^ k₁) ^ k₂ ≤ (x.length + 1) ^ K := by
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right hM1 hkk_K
  have h10 : x.length + 10 ≤ 10 * (x.length + 1) := by omega
  have hfx_1 : (f x).length + 1 ≤ (c₁ + 1) * (x.length + 1) ^ k₁ := by
    have hfx := hf_len x
    have h1 : 1 ≤ (x.length + 1) ^ k₁ := Nat.one_le_pow k₁ _ hM1
    rw [Nat.add_one_mul]
    exact Nat.add_le_add hfx h1
  have hfuel_ok : c₁ * (x.length + 10) ^ k₁ + 2 + c₂ * ((f x).length + 1) ^ k₂ ≤
      C * (x.length + 1) ^ K := by
    have ht1 : c₁ * (x.length + 10) ^ k₁ ≤ c₁ * 10 ^ k₁ * (x.length + 1) ^ K := by
      have h1 := Nat.pow_le_pow_left h10 k₁
      rw [Nat.mul_pow] at h1
      calc
        c₁ * (x.length + 10) ^ k₁ ≤ c₁ * (10 ^ k₁ * (x.length + 1) ^ k₁) :=
          Nat.mul_le_mul_left c₁ h1
        _ = (c₁ * 10 ^ k₁) * (x.length + 1) ^ k₁ := (Nat.mul_assoc _ _ _).symm
        _ ≤ (c₁ * 10 ^ k₁) * (x.length + 1) ^ K := Nat.mul_le_mul_left _ hpow1
    have ht2 : c₂ * ((f x).length + 1) ^ k₂ ≤ c₂ * (c₁ + 1) ^ k₂ * (x.length + 1) ^ K := by
      have h1 := Nat.pow_le_pow_left hfx_1 k₂
      rw [Nat.mul_pow] at h1
      calc
        c₂ * ((f x).length + 1) ^ k₂ ≤ c₂ * ((c₁ + 1) ^ k₂ * ((x.length + 1) ^ k₁) ^ k₂) :=
          Nat.mul_le_mul_left c₂ h1
        _ = (c₂ * (c₁ + 1) ^ k₂) * ((x.length + 1) ^ k₁) ^ k₂ := (Nat.mul_assoc _ _ _).symm
        _ ≤ (c₂ * (c₁ + 1) ^ k₂) * (x.length + 1) ^ K := Nat.mul_le_mul_left _ hpow_mul
    have h2 : 2 ≤ 3 * (x.length + 1) ^ K := by omega
    dsimp only [C]; simp only [Nat.add_mul]
    clear * - ht1 ht2 h2; omega
  have hev := branchPreprocessBool_exit0 (B := B.retarget (fun _ => 0)) hB_pos p₂ false
    (x := x) (y := f x) (t₁ := c₂ * ((f x).length + 1) ^ k₂) (fuel := C * (x.length + 1) ^ K)
    (fun {exB} hinst => by
      obtain ⟨tf, M', htf, hex⟩ := hB_exec [] 0 hinst.retarget x
      refine ⟨tf, M', Nat.le_trans (by clear * - htf hfuel_ok; omega) hfuel_ok, hex⟩)
    (hp₂ (f x))
  simpa only [h_eq x] using hev

private def jumpExit0 : Block 2 := Block.nop.retarget (fun _ => 0)

private theorem jumpExit0_len : jumpExit0.len = 0 := rfl

private theorem entry_jumpExit0 (base : Nat) (exits : Fin 2 → Nat) :
    entry jumpExit0 base exits = exits 0 := by
  simp [entry, jumpExit0, Block.nop, Block.retarget]

private def popBitBlock : Block 3 :=
  (Block.atom 2).seq (Block.branch3 (0, 3) (1, 3) (2, 3))

private theorem popBitBlock_len : popBitBlock.len = 2 := rfl

private theorem popBitBlock_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed popBitBlock p base exits) (L : List Symbol) (s₀ : Symbol) (y : Word)
    (R : List Symbol) :
    match y with
    | [] => Executes (step p) (base, L, s₀, encodeFields [[]] ++ R) 2
        (exits 0, s₀ :: L, none, R)
    | false :: tl => Executes (step p) (base, L, s₀, encodeFields [false :: tl] ++ R) 2
        (exits 1, s₀ :: L, none, encodeFields [tl] ++ R)
    | true :: tl => Executes (step p) (base, L, s₀, encodeFields [true :: tl] ++ R) 2
        (exits 2, s₀ :: L, none, encodeFields [tl] ++ R) := by
  have h1 := h.seq_left (Or.inl (by decide : 0 < 3))
  have h2 := h.seq_right
  have ha := Block.atom_exec h1 (t := (L, s₀, encodeFields [y] ++ R))
    (t' := right (L, s₀, encodeFields [y] ++ R)) (by simp [action])
  rw [exits1_app, entry_of_pos (by decide : 0 < (Block.branch3 (0, 3) (1, 3) (2, 3)).len),
    Block.atom_len] at ha
  cases y with
  | nil =>
      simp only [encodeFields, List.map_nil, List.nil_append, List.singleton_append, right,
        List.head?_cons, Option.getD_some, List.tail_cons] at ha ⊢
      have hb := Block.branch3_exec h2 (t := (s₀ :: L, none, R)) (t' := (s₀ :: L, none, R))
        (by simp [action, write])
      rw [Block.atom_len] at hb
      exact execComp ha hb
  | cons b tl =>
      have ht_eq : encodeFields [b :: tl] ++ R = some b :: (encodeFields [tl] ++ R) := by
        simp [encodeFields]
      have hr : right (L, s₀, encodeFields [b :: tl] ++ R) =
          (s₀ :: L, some b, encodeFields [tl] ++ R) := by
        rw [ht_eq]; rfl
      cases b with
      | false =>
          rw [hr] at ha
          have hb := Block.branch3_exec h2 (t := (s₀ :: L, some false, encodeFields [tl] ++ R))
            (t' := (s₀ :: L, none, encodeFields [tl] ++ R)) (by simp [action, write])
          rw [Block.atom_len] at hb
          exact execComp ha hb
      | true =>
          rw [hr] at ha
          have hb := Block.branch3_exec h2 (t := (s₀ :: L, some true, encodeFields [tl] ++ R))
            (t' := (s₀ :: L, none, encodeFields [tl] ++ R)) (by simp [action, write])
          rw [Block.atom_len] at hb
          exact execComp ha hb

private def popBit011 : Block 2 :=
  popBitBlock.retarget fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1

private def popBit001 : Block 2 :=
  popBitBlock.retarget fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1

private theorem popBit011_len : popBit011.len = 2 := rfl
private theorem popBit001_len : popBit001.len = 2 := rfl

private theorem popBit011_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed popBit011 p base exits) (L : List Symbol) (s₀ : Symbol) (y : Word)
    (R : List Symbol) :
    match y with
    | [] => Executes (step p) (base, L, s₀, encodeFields [[]] ++ R) 2
        (exits 0, s₀ :: L, none, R)
    | _ :: tl => Executes (step p) (base, L, s₀, encodeFields [y] ++ R) 2
        (exits 1, s₀ :: L, none, encodeFields [tl] ++ R) := by
  have hp := popBitBlock_exec h.retarget L s₀ y R
  cases y with
  | nil => exact hp
  | cons b tl => cases b <;> exact hp

private theorem popBit001_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed popBit001 p base exits) (L : List Symbol) (s₀ : Symbol) (y : Word)
    (R : List Symbol) :
    match y with
    | [] => Executes (step p) (base, L, s₀, encodeFields [[]] ++ R) 2
        (exits 0, s₀ :: L, none, R)
    | false :: tl => Executes (step p) (base, L, s₀, encodeFields [false :: tl] ++ R) 2
        (exits 0, s₀ :: L, none, encodeFields [tl] ++ R)
    | true :: tl => Executes (step p) (base, L, s₀, encodeFields [true :: tl] ++ R) 2
        (exits 1, s₀ :: L, none, encodeFields [tl] ++ R) :=
  popBitBlock_exec h.retarget L s₀ y R

private def lenEqHead : Block 2 :=
  popBit011.retarget fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0

private def lenEqBlock : Nat → Block 2
  | 0 => lenEqHead
  | m + 1 => Block.seq2 popBit011 jumpExit0 (lenEqBlock m)

private theorem lenEqBlock_len_le : ∀ m, (lenEqBlock m).len ≤ 2 * (m + 1)
  | 0 => by simp [lenEqBlock, lenEqHead, Block.retarget, popBit011_len]
  | m + 1 => by
      have ih := lenEqBlock_len_le m
      simp only [lenEqBlock, Block.seq2, popBit011_len, jumpExit0_len]; omega

private theorem lenEqBlock_len_pos : ∀ m, 0 < (lenEqBlock m).len
  | 0 => by simp [lenEqBlock, lenEqHead, Block.retarget, popBit011_len]
  | m + 1 => by simp [lenEqBlock, Block.seq2, popBit011_len]

private theorem lenEqBlock_exec : ∀ (m : Nat) {p : Program} {base : Nat} {exits : Fin 2 → Nat},
    Installed (lenEqBlock m) p base exits →
    ∀ (L : List Symbol) (s₀ : Symbol) (y : Word) (R : List Symbol),
      ∃ t td, t ≤ 2 * (m + 1) ∧
        Executes (step p) (base, L, s₀, encodeFields [y] ++ R) t
          (exits (if y.length == m then 1 else 0), td)
  | 0, p, base, exits, h, L, s₀, y, R => by
      have hp := popBit011_exec h.retarget L s₀ y R
      cases y with
      | nil => exact ⟨2, _, by omega, hp⟩
      | cons _ tl => exact ⟨2, _, by omega, hp⟩
  | m + 1, p, base, exits, h, L, s₀, y, R => by
      obtain ⟨hPop, _, hC1⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
      have hp := popBit011_exec hPop L s₀ y R
      cases y with
      | nil => exact ⟨2, _, by omega, by simpa [exits2_zero, entry_jumpExit0] using hp⟩
      | cons _ tl =>
          obtain ⟨t', td, ht', hrest⟩ := lenEqBlock_exec m hC1 (s₀ :: L) none tl R
          rw [exits2_one, entry_of_pos (lenEqBlock_len_pos m)] at hp
          simp only [popBit011_len, jumpExit0_len, Nat.add_zero] at hp hrest
          exact ⟨2 + t', td, by omega, by simpa [List.length_cons] using execComp hp hrest⟩

private def bitGetBlock : Nat → Block 2
  | 0 => popBit001
  | j + 1 => Block.seq2 popBit011 jumpExit0 (bitGetBlock j)

private theorem bitGetBlock_len_le : ∀ j, (bitGetBlock j).len ≤ 2 * (j + 1)
  | 0 => by simp [bitGetBlock, popBit001_len]
  | j + 1 => by
      have ih := bitGetBlock_len_le j
      simp only [bitGetBlock, Block.seq2, popBit011_len, jumpExit0_len]; omega

private theorem bitGetBlock_len_pos : ∀ j, 0 < (bitGetBlock j).len
  | 0 => by simp [bitGetBlock, popBit001_len]
  | j + 1 => by simp [bitGetBlock, Block.seq2, popBit011_len]

private theorem bitGetBlock_exec : ∀ (j : Nat) {p : Program} {base : Nat} {exits : Fin 2 → Nat},
    Installed (bitGetBlock j) p base exits →
    ∀ (L : List Symbol) (s₀ : Symbol) (y : Word) (R : List Symbol),
      ∃ t td, t ≤ 2 * (j + 1) ∧
        Executes (step p) (base, L, s₀, encodeFields [y] ++ R) t
          (exits (if y[j]? == some true then 1 else 0), td)
  | 0, p, base, exits, h, L, s₀, y, R => by
      have hp := popBit001_exec h L s₀ y R
      cases y with
      | nil => exact ⟨2, _, by omega, hp⟩
      | cons b tl => cases b with | false => exact ⟨2, _, by omega, hp⟩ | true => exact ⟨2, _, by omega, hp⟩
  | j + 1, p, base, exits, h, L, s₀, y, R => by
      obtain ⟨hPop, _, hC1⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
      have hp := popBit011_exec hPop L s₀ y R
      cases y with
      | nil => exact ⟨2, _, by omega, by simpa [exits2_zero, entry_jumpExit0] using hp⟩
      | cons _ tl =>
          obtain ⟨t', td, ht', hrest⟩ := bitGetBlock_exec j hC1 (s₀ :: L) none tl R
          rw [exits2_one, entry_of_pos (bitGetBlock_len_pos j)] at hp
          simp only [popBit011_len, jumpExit0_len, Nat.add_zero] at hp hrest
          exact ⟨2 + t', td, by omega, by simpa using execComp hp hrest⟩

private theorem runBoolBlock_length (C : Block 2) : (runBoolBlock C).length = C.len + 5 := by
  simp only [runBoolBlock, runFromInitial, Block.toProgram, Block.rows_length, Block.seq_len,
    enterFieldBlock_len, Block.seq2, Block.haltBool]
  omega

private theorem evalGates_length (A : Word → Bool) (z : Word) :
    ∀ gs acc, (OracleCircuit.evalGates A z gs acc).length = acc.length + gs.length
  | [], _ => by simp [OracleCircuit.evalGates]
  | g :: gs, acc => by
      simp only [OracleCircuit.evalGates, evalGates_length A z gs, List.length_append,
        List.length_cons, List.length_nil]
      omega

private theorem evalGates_prefix_eq (A : Word → Bool) (z : Word) (gs₁ gs₂ : List OracleCircuit.Gate) :
    ∀ (i : Nat), i < gs₁.length →
      GetElem?.getElem? (OracleCircuit.evalGates A z (gs₁ ++ gs₂) []) i =
        GetElem?.getElem? (OracleCircuit.evalGates A z gs₁ []) i := by
  intro i hi
  rw [OracleCircuit.evalGates_append]
  have h1 : ∀ hs acc, i < acc.length →
      GetElem?.getElem? (OracleCircuit.evalGates A z hs acc) i = acc[i]? := by
    intro hs
    induction hs with
    | nil => intro _ _; rfl
    | cons h hs ih =>
        intro acc hacc
        rw [OracleCircuit.evalGates, ih _ (by simp; omega), List.getElem?_append_left hacc]
  exact h1 gs₂ _ (by simpa [evalGates_length] using hi)

private def substGate (wires : List Nat) (off : Nat) : OracleCircuit.Gate → OracleCircuit.Gate
  | .falsum | .oracle _ => .falsum
  | .verum => .verum
  | .input i => .conj (wires[i]?.getD 0) (wires[i]?.getD 0)
  | .neg i => .neg (off + i)
  | .conj i j => .conj (off + i) (off + j)

private theorem substGate_pure (wires : List Nat) (off : Nat) (g : OracleCircuit.Gate) (us : List Nat) :
    substGate wires off g ≠ .oracle us := by
  cases g <;> simp [substGate]

private theorem substGate_valid {n m off k : Nat} {wires : List Nat} {g : OracleCircuit.Gate}
    (hw : wires.length = m) (hw_lt : ∀ w ∈ wires, w < off)
    (hg : g.valid m k = true) : (substGate wires off g).valid n (off + k) = true := by
  cases g with
  | falsum | verum | oracle _ => simp [substGate, OracleCircuit.Gate.valid]
  | input i =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      have hwi : wires[i]?.getD 0 < off := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hw_lt _ (List.getElem_mem _)
      simp [substGate, OracleCircuit.Gate.valid]; omega
  | neg i =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      simp [substGate, OracleCircuit.Gate.valid]; omega
  | conj i j =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      simp [substGate, OracleCircuit.Gate.valid]; omega

private theorem substGates_eval {z y vals : Word} {wires : List Nat} {m off : Nat}
    (hoff : vals.length = off) (hw : wires.length = m) (hw_lt : ∀ w ∈ wires, w < off)
    (hmap : ∀ i (_hi : i < m), OracleCircuit.lookup vals (wires[i]?.getD 0) = OracleCircuit.lookup y i) :
    ∀ (gs : List OracleCircuit.Gate) (acc₀ : List Bool),
      (∀ j (hj : j < gs.length), gs[j].valid m (acc₀.length + j) = true) →
      OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z (gs.map (substGate wires off)) (vals ++ acc₀) =
        vals ++ OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle y gs acc₀
  | [], _, _ => rfl
  | g :: gs, acc₀, hvalid => by
      have hg0 : g.valid m acc₀.length = true := by simpa using hvalid 0 (Nat.zero_lt_succ _)
      have htail : ∀ j (hj : j < gs.length), gs[j].valid m ((acc₀.length + 1) + j) = true := by
        intro j hj; simpa [Nat.add_assoc, Nat.add_comm 1 j] using hvalid (j + 1) (Nat.succ_lt_succ hj)
      have hge : (substGate wires off g).eval ConstructiveKarpLipton.emptyOracle z (vals ++ acc₀) =
          g.eval ConstructiveKarpLipton.emptyOracle y acc₀ := by
        cases g with
        | falsum | verum | oracle _ => rfl
        | input i =>
            simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg0
            have hwi : wires[i]?.getD 0 < vals.length := by
              rw [hoff, List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact hw_lt _ (List.getElem_mem _)
            simp only [substGate, OracleCircuit.Gate.eval, OracleCircuit.lookup,
              List.getElem?_append_left hwi, Bool.and_self]
            exact hmap i hg0
        | neg i =>
            simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg0
            simp only [substGate, OracleCircuit.Gate.eval, OracleCircuit.lookup]
            rw [List.getElem?_append_right (by omega), hoff, Nat.add_sub_cancel_left]
        | conj i j =>
            simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg0
            simp only [substGate, OracleCircuit.Gate.eval, OracleCircuit.lookup]
            rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
              hoff, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      simp only [List.map_cons, OracleCircuit.evalGates, hge, List.append_assoc]
      exact substGates_eval hoff hw hw_lt hmap gs (acc₀ ++ [g.eval ConstructiveKarpLipton.emptyOracle y acc₀])
        (by simpa [List.length_append] using htail)

private theorem encodePure_length_le {n : Nat} (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ .oracle us) :
    (OracleCircuit.encode C).length ≤ 8 * (n + C.gates.length + 1) ^ 2 := by
  set N := n + C.gates.length
  have hgate : ∀ g ∈ C.gates, (OracleCircuit.encodeGate g).length ≤ 5 * (N + 1) := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hval := hwf.2 ⟨i, hi⟩
    have hno := hpure C.gates[i] hg
    cases hgi : C.gates[i] with
    | falsum | verum => simp [OracleCircuit.encodeGate]; omega
    | input u | neg u | conj u v =>
        rw [hgi] at hval; try rw [hvc] at hval
        simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hval
        simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
          List.length_nil, OracleCircuit.unary_length]
        clear * - hval hi; omega
    | oracle us => exact absurd hgi (hno us)
  have hgs : (OracleCircuit.encodeGates C.gates).length ≤ C.gates.length * (5 * (N + 1)) := by
    clear * - hgate; revert hgate; induction C.gates with
    | nil => intro _; simp [OracleCircuit.encodeGates]
    | cons g gs ih =>
        intro hg_all
        have hg := hg_all g (by simp)
        have hgs' := ih fun x hx => hg_all x (by simp [hx])
        simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append, List.length_cons,
          Nat.add_one_mul] at hgs' ⊢
        omega
  have h1 : C.gates.length * (5 * (N + 1)) ≤ 5 * (N + 1) ^ 2 := by
    have := Nat.mul_le_mul_right (5 * (N + 1)) (Nat.le_succ_of_le (Nat.le_add_left C.gates.length n))
    simpa only [Nat.pow_two, Nat.mul_left_comm] using this
  have h2 : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by decide) (N + 1)
  have hout := hwf.1
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length, hvc]
  clear * - hgs h1 h2 hout; omega

private def muxOr4 (a b c k : Nat) : List OracleCircuit.Gate :=
  [.conj a b, .neg k, .neg c, .conj (k + 1) (k + 2), .neg (k + 3)]

private theorem muxOr4_eval (z : Word) (a b c : Nat) (vals : List Bool)
    (ha : a < vals.length) (hb : b < vals.length) (hc : c < vals.length) :
    let out := OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z
      (muxOr4 a b c vals.length) vals
    out.length = vals.length + 5 ∧
      out[vals.length + 4]? = some ((vals[a] && vals[b]) || vals[c]) := by
  dsimp only
  set k := vals.length
  set u := vals[a] && vals[b]
  have h1 : OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z
      [.conj a b] vals = vals ++ [u] := by
    simp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval, OracleCircuit.lookup,
      List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some]; rfl
  have h2 : OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z
      [.neg k] (vals ++ [u]) = vals ++ [u, !u] := by
    simp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval, OracleCircuit.lookup, k,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some, List.append_assoc]; rfl
  have h3 : OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z
      [.neg c] (vals ++ [u, !u]) = vals ++ [u, !u, !vals[c]] := by
    simp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval, OracleCircuit.lookup,
      List.getElem?_append_left hc, List.getElem?_eq_getElem hc, Option.getD_some,
      List.append_assoc]; rfl
  set v3 := vals ++ [u, !u, !vals[c]]
  have h4 : OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z
      [.conj (k + 1) (k + 2)] v3 = v3 ++ [!u && !vals[c]] := by
    have hk1 : v3[k + 1]? = some (!u) := by
      dsimp only [v3]; rw [List.getElem?_append_right (by omega)]; simp [k]
    have hk2 : v3[k + 2]? = some (!vals[c]) := by
      dsimp only [v3]; rw [List.getElem?_append_right (by omega)]; simp [k]
    simp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval, OracleCircuit.lookup,
      hk1, hk2, Option.getD_some]
  set v4 := v3 ++ [!u && !vals[c]]
  have h5 : OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z
      [.neg (k + 3)] v4 = v4 ++ [!(!u && !vals[c])] := by
    have hk3 : v4[k + 3]? = some (!u && !vals[c]) := by
      dsimp only [v4, v3]; rw [List.append_assoc, List.getElem?_append_right (by omega)]; simp [k]
    simp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval, OracleCircuit.lookup,
      hk3, Option.getD_some]
  have hall : OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z
      (muxOr4 a b c k) vals = v4 ++ [!(!u && !vals[c])] := by
    rw [show muxOr4 a b c k = [.conj a b] ++ ([.neg k] ++ ([.neg c] ++
      ([.conj (k + 1) (k + 2)] ++ [.neg (k + 3)]))) from rfl]
    rw [OracleCircuit.evalGates_append, h1, OracleCircuit.evalGates_append, h2,
      OracleCircuit.evalGates_append, h3, OracleCircuit.evalGates_append, h4, h5]
  rw [hall]
  refine ⟨by simp [v4, v3, k], ?_⟩
  simp only [v4, v3, List.append_assoc]
  rw [List.getElem?_append_right (by omega)]
  have hb_or : (!(!u && !vals[c])) = (u || vals[c]) := by cases u <;> cases vals[c] <;> rfl
  simp [k, hb_or]

private theorem muxOr4_valid {n a b c k : Nat} (ha : a < k) (hb : b < k) (hc : c < k) :
    ∀ j (hj : j < (muxOr4 a b c k).length),
      let mxs := muxOr4 a b c k
      let g := mxs[j]
      g.valid n (k + j) = true ∧ ∀ us, g ≠ .oracle us := by
  intro j hj
  rcases j with _ | _ | _ | _ | _ | j
  · simp [muxOr4, OracleCircuit.Gate.valid, ha, hb]
  · simp [muxOr4, OracleCircuit.Gate.valid]
  · simp [muxOr4, OracleCircuit.Gate.valid]; omega
  · simp [muxOr4, OracleCircuit.Gate.valid]
  · simp [muxOr4, OracleCircuit.Gate.valid]
  · simp [muxOr4] at hj; omega

private def PureValid (n : Nat) (gs : List OracleCircuit.Gate) : Prop :=
  (∀ i (hi : i < gs.length), gs[i].valid n i = true) ∧
  (∀ g ∈ gs, ∀ us, g ≠ .oracle us)

private theorem pureValid_inputs (n : Nat) :
    PureValid n ((List.range n).map OracleCircuit.Gate.input) := by
  refine ⟨fun i hi => ?_, fun g hg us h => ?_⟩
  · simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, OracleCircuit.Gate.valid, decide_eq_true_eq]
    exact hi
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg; cases h

private theorem pureValid_append {n : Nat} {gs hs : List OracleCircuit.Gate}
    (hg : PureValid n gs)
    (hh : ∀ j (hj : j < hs.length),
      hs[j].valid n (gs.length + j) = true ∧ ∀ us, hs[j] ≠ .oracle us) :
    PureValid n (gs ++ hs) := by
  refine ⟨fun i hi => ?_, fun g hg_mem us h => ?_⟩
  · simp only [List.length_append] at hi
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]; exact hg.1 i hlt
    · rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
      simpa [Nat.add_sub_of_le (Nat.not_lt.mp hlt)] using (hh (i - gs.length) (by omega)).1
  · rcases List.mem_append.mp hg_mem with h1 | h2
    · exact hg.2 g h1 us h
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2
      exact (hh j hj).2 us h

private theorem pureValid_subst {n : Nat} {gs : List OracleCircuit.Gate} {C : OracleCircuit.Circuit}
    {wires : List Nat} (hg : PureValid n gs) (hC : C.WellFormed)
    (hw : wires.length = C.varCount) (hw_lt : ∀ w ∈ wires, w < gs.length) :
    PureValid n (gs ++ C.gates.map (substGate wires gs.length)) :=
  pureValid_append hg fun j hj => by
    simp only [List.length_map] at hj
    simp only [List.getElem_map]
    exact ⟨substGate_valid hw hw_lt (hC.2 ⟨j, hj⟩), substGate_pure wires gs.length _⟩

private theorem pureValid_muxOr4 {n a b c : Nat} {gs : List OracleCircuit.Gate}
    (hg : PureValid n gs) (ha : a < gs.length) (hb : b < gs.length) (hc : c < gs.length) :
    PureValid n (gs ++ muxOr4 a b c gs.length) :=
  pureValid_append hg fun j hj => muxOr4_valid ha hb hc j hj

private theorem encodeGates_length_ge :
    ∀ gs : List OracleCircuit.Gate, gs.length ≤ (OracleCircuit.encodeGates gs).length
  | [] => by simp [OracleCircuit.encodeGates]
  | g :: gs => by
      have h3 : 3 ≤ (OracleCircuit.encodeGate g).length := by
        cases g <;> simp [OracleCircuit.encodeGate]
      have ih := encodeGates_length_ge gs
      simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append,
        List.length_cons] at ih ⊢
      omega

private theorem map_range_bit_eq (y : Word) :
    (List.range y.length).map (fun j => y[j]? == some true) = y := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi2]
  cases y[i] <;> rfl

private theorem substCircuit_lookup_eval {z y : Word} {gs : List OracleCircuit.Gate}
    {C : OracleCircuit.Circuit} {wires : List Nat}
    (hC : C.WellFormed) (hw : wires.length = C.varCount) (_hy : y.length = C.varCount)
    (hw_lt : ∀ w ∈ wires, w < gs.length)
    (hmap : ∀ i (_hi : i < C.varCount),
      OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z gs [])
        (wires[i]?.getD 0) = OracleCircuit.lookup y i) :
    OracleCircuit.lookup
      (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z
        (gs ++ C.gates.map (substGate wires gs.length)) [])
      (gs.length + C.output) =
    ConstructiveKarpLipton.evalPure C y := by
  set vals := OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z gs []
  have hlen : vals.length = gs.length := by simp [vals, evalGates_length]
  rw [OracleCircuit.evalGates_append]
  have hev := substGates_eval (z := z) hlen hw hw_lt hmap C.gates [] (fun j hj => by
    simpa only [List.length_nil, Nat.zero_add] using hC.2 ⟨j, hj⟩)
  rw [List.append_nil] at hev
  rw [hev]
  simp only [OracleCircuit.lookup, ConstructiveKarpLipton.evalPure, OracleCircuit.evaluate]
  rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _),
    hlen, Nat.add_sub_cancel_left]

private theorem lenEqProg_eval {f : Word → Word} {B : Block 1} {c₁ k₁ : Nat}
    (hB_pos : 0 < B.len)
    (hB_exec : ∀ {p base exits} (L : List Symbol) (M : Nat), Installed B p base exits →
      ∀ x : Word, ∃ t M', t ≤ c₁ * (x.length + 10) ^ k₁ ∧
        Executes (step p) (base, L, none, encodeFields [x] ++ blanks M) t
          (exits 0, L, none, encodeFields [f x] ++ blanks M'))
    (x : Word) : ∀ m₀ : Nat,
    evaluate (runBoolBlock (B.seq (lenEqBlock m₀))) x
      (1 + (c₁ * (x.length + 10) ^ k₁ + 2 * (m₀ + 1) + 1)) =
      some (decide ((f x).length = m₀)) := by
  intro m₀
  have hPos : 0 < (B.seq (lenEqBlock m₀)).len := Nat.lt_of_lt_of_le hB_pos (by simp)
  simpa only [beq_iff_eq] using runBoolBlock_eval hPos (x := x)
    (ans := decide ((f x).length = m₀)) (fun {exB} hInst => by
      have iB := hInst.seq_left (Or.inl (by decide : 0 < 2))
      have iL := hInst.seq_right
      obtain ⟨tf, M', htf, eB⟩ := hB_exec [] 0 iB x
      rw [exits1_app, entry_of_pos (lenEqBlock_len_pos m₀)] at eB
      obtain ⟨tl, td, htl, eL⟩ := lenEqBlock_exec m₀ iL [] none (f x) (blanks M')
      refine ⟨tf + tl, td, by clear * - htf htl; omega, ?_⟩
      simpa only [beq_iff_eq, decide_eq_true_eq] using execComp eB eL)

private theorem bitGetProg_eval {f : Word → Word} {B : Block 1} {c₁ k₁ : Nat}
    (hB_pos : 0 < B.len)
    (hB_exec : ∀ {p base exits} (L : List Symbol) (M : Nat), Installed B p base exits →
      ∀ x : Word, ∃ t M', t ≤ c₁ * (x.length + 10) ^ k₁ ∧
        Executes (step p) (base, L, none, encodeFields [x] ++ blanks M) t
          (exits 0, L, none, encodeFields [f x] ++ blanks M'))
    (j : Nat) (x : Word) :
    evaluate (runBoolBlock (B.seq (bitGetBlock j))) x
      (1 + (c₁ * (x.length + 10) ^ k₁ + 2 * (j + 1) + 1)) =
      some (GetElem?.getElem? (f x) j == some true) := by
  have hPos : 0 < (B.seq (bitGetBlock j)).len := Nat.lt_of_lt_of_le hB_pos (by simp)
  exact runBoolBlock_eval hPos (x := x)
    (ans := (GetElem?.getElem? (f x) j == some true)) (fun {exB} hInst => by
      have iB := hInst.seq_left (Or.inl (by decide : 0 < 2))
      have iG := hInst.seq_right
      obtain ⟨tf, M', htf, eB⟩ := hB_exec [] 0 iB x
      rw [exits1_app, entry_of_pos (bitGetBlock_len_pos j)] at eB
      obtain ⟨tg, td, htg, eG⟩ := bitGetBlock_exec j iG [] none (f x) (blanks M')
      refine ⟨tf + tg, td, by clear * - htf htg; omega, ?_⟩
      simpa using execComp eB eG)

private theorem tableauDAG_subcircuit_spec (prog : Program) (n T : Nat) (gs : List OracleCircuit.Gate)
    (hgs_len : n ≤ gs.length) (hgs_pv : PureValid n gs) :
    let dag := SATCertificate.tableauDAG prog [] n T
    let C := ConstructiveKarpLipton.dagToCircuit n dag.1 dag.2
    let gs' := gs ++ C.gates.map (substGate (List.range n) gs.length)
    let w := gs.length + C.output
    PureValid n gs' ∧ w < gs'.length ∧
      gs'.length ≤ gs.length + n + 1320 * (prog.length + n + T + 1) ^ 3 ∧
      ∀ (x : Word), x.length = n →
        (∀ i (_hi : i < n),
          OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs []) i =
            OracleCircuit.lookup x i) →
        OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs' []) w =
          decide (evaluate prog x T = some true) := by
  dsimp only
  set dag := SATCertificate.tableauDAG prog [] n T
  set C := ConstructiveKarpLipton.dagToCircuit n dag.1 dag.2
  obtain ⟨hwfD, houtD, hlenD, hevD⟩ := SATCertificate.tableauDAG_spec prog [] n T
  have hwfC : C.WellFormed := ConstructiveKarpLipton.dagToCircuit_wellFormed hwfD houtD
  have hw_lt : ∀ w ∈ List.range n, w < gs.length := fun w hw =>
    Nat.lt_of_lt_of_le (List.mem_range.mp hw) hgs_len
  refine ⟨pureValid_subst hgs_pv hwfC (by simp [C, ConstructiveKarpLipton.dagToCircuit]) hw_lt, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    exact Nat.add_lt_add_left hwfC.1 _
  · simp only [List.length_append, List.length_map, C, ConstructiveKarpLipton.dagToCircuit,
      List.length_range, List.length_reverse]
    simp only [List.length_nil, Nat.add_zero] at hlenD
    dsimp only [dag]
    clear * - hlenD; omega
  · intro x hx hinp
    have hmap : ∀ i (hi : i < C.varCount),
        OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs [])
          ((GetElem?.getElem? (List.range n) i).getD 0) = OracleCircuit.lookup x i := by
      intro i hi
      simp only [C, ConstructiveKarpLipton.dagToCircuit] at hi
      rw [List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.getElem_range]
      exact hinp i hi
    rw [substCircuit_lookup_eval hwfC (by simp [C, ConstructiveKarpLipton.dagToCircuit])
      (by simpa [C, ConstructiveKarpLipton.dagToCircuit] using hx) hw_lt hmap]
    rw [ConstructiveKarpLipton.evalPure_dagToCircuit n dag.1 dag.2 x hx]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact hevD x hx

private def addBitWires (B : Block 1) (n T : Nat) :
    Nat → List OracleCircuit.Gate → List OracleCircuit.Gate × List Nat
  | 0, gs => (gs, [])
  | j + 1, gs =>
      let prev := addBitWires B n T j gs
      let dag := SATCertificate.tableauDAG (runBoolBlock (B.seq (bitGetBlock j))) [] n T
      let C := ConstructiveKarpLipton.dagToCircuit n dag.1 dag.2
      (prev.1 ++ C.gates.map (substGate (List.range n) prev.1.length),
        prev.2 ++ [prev.1.length + C.output])

private theorem addBitWires_spec {f : Word → Word} {B : Block 1} {c₁ k₁ : Nat}
    (hB_pos : 0 < B.len)
    (hB_exec : ∀ {p base exits} (L : List Symbol) (M : Nat), Installed B p base exits →
      ∀ x : Word, ∃ t M', t ≤ c₁ * (x.length + 10) ^ k₁ ∧
        Executes (step p) (base, L, none, encodeFields [x] ++ blanks M) t
          (exits 0, L, none, encodeFields [f x] ++ blanks M'))
    (n M T : Nat) (hT : ∀ j < M, ∀ x : Word, x.length = n →
      1 + (c₁ * (x.length + 10) ^ k₁ + 2 * (j + 1) + 1) ≤ T)
    (gs₀ : List OracleCircuit.Gate) (hgs₀_len : n ≤ gs₀.length) (hgs₀_pv : PureValid n gs₀)
    (hgs₀_inp : ∀ x : Word, x.length = n → ∀ i (_hi : i < n),
      OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs₀ []) i =
        OracleCircuit.lookup x i) :
    ∀ k ≤ M,
      let res := addBitWires B n T k gs₀
      PureValid n res.1 ∧
      gs₀.length ≤ res.1.length ∧
      res.2.length = k ∧
      (∀ w ∈ res.2, w < res.1.length) ∧
      res.1.length ≤ gs₀.length + k * (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3) ∧
      (∀ x : Word, x.length = n →
        (∀ i (_hi : i < n),
          OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x res.1 []) i =
            OracleCircuit.lookup x i) ∧
        (∀ j (_hj : j < k),
          OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x res.1 [])
            (res.2[j]?.getD 0) = (GetElem?.getElem? (f x) j == some true))) := by
  intro k hk
  induction k with
  | zero =>
      have h0 : addBitWires B n T 0 gs₀ = (gs₀, []) := rfl
      refine ⟨by simpa only [h0] using hgs₀_pv, by simp [h0], by simp [h0],
        fun _ hw => by simp [h0] at hw, by simp [h0], fun x hx => ?_⟩
      simpa only [h0] using ⟨hgs₀_inp x hx, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ j ih =>
      obtain ⟨hPV, hLen, hWLen, hWLt, hSize, hEval⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only [addBitWires]
      set prev := addBitWires B n T j gs₀
      set prog := runBoolBlock (B.seq (bitGetBlock j))
      set dag := SATCertificate.tableauDAG prog [] n T
      set C := ConstructiveKarpLipton.dagToCircuit n dag.1 dag.2
      have hsub := tableauDAG_subcircuit_spec prog n T prev.1 (Nat.le_trans hgs₀_len hLen) hPV
      dsimp only at hsub
      obtain ⟨hPV', hOutLt, hSubLen, hSubEval⟩ := hsub
      have hProgLen : prog.length ≤ B.len + 2 * M + 7 := by
        have h1 : (bitGetBlock j).len ≤ 2 * (j + 1) := bitGetBlock_len_le j
        have h2 : prog.length = B.len + (bitGetBlock j).len + 5 := by
          simp [prog, runBoolBlock_length]
        omega
      have hStepSize : (prev.1 ++ C.gates.map (substGate (List.range n) prev.1.length)).length ≤
          gs₀.length + (j + 1) * (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3) := by
        have hpow : (prog.length + n + T + 1) ^ 3 ≤ (B.len + 2 * M + 7 + n + T + 1) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
        have hmul1 : 1320 * (prog.length + n + T + 1) ^ 3 ≤
            1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3 :=
          Nat.mul_le_mul_left 1320 hpow
        have hmul2 : (j + 1) * (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3) =
            j * (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3) +
              (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3) := Nat.add_one_mul _ _
        dsimp only [C, dag]
        clear * - hSize hSubLen hmul1 hmul2; omega
      refine ⟨hPV', Nat.le_trans hLen (by simp), by simp [hWLen], ?_, hStepSize, ?_⟩
      · intro w hw
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw' | rfl
        · exact Nat.lt_of_lt_of_le (hWLt w hw') (by simp)
        · exact hOutLt
      · intro x hx
        obtain ⟨hInp, hBits⟩ := hEval x hx
        refine ⟨?_, ?_⟩
        · intro i hi
          have hpi : i < prev.1.length := Nat.lt_of_lt_of_le hi (Nat.le_trans hgs₀_len hLen)
          have hpre := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x
            prev.1 (C.gates.map (substGate (List.range n) prev.1.length)) i hpi
          simpa only [OracleCircuit.lookup, hpre] using hInp i hi
        · intro i hi
          by_cases hlt : i < j
          · have hwi : prev.2[i]?.getD 0 < prev.1.length := by
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact hWLt _ (List.getElem_mem _)
            have hpre := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x
              prev.1 (C.gates.map (substGate (List.range n) prev.1.length)) _ hwi
            let ws' := prev.2 ++ [prev.1.length + C.output]
            have heq : ws'[i]? = prev.2[i]? := List.getElem?_append_left (by omega)
            change OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x
              (prev.1 ++ C.gates.map (substGate (List.range n) prev.1.length)) [])
              (ws'[i]?.getD 0) = (GetElem?.getElem? (f x) i == some true)
            rw [heq]
            simpa only [OracleCircuit.lookup, hpre] using hBits i hlt
          · have hij : i = j := by omega
            subst hij
            let ws' := prev.2 ++ [prev.1.length + C.output]
            have heq : ws'[i]? = some (prev.1.length + C.output) := by
              dsimp only [ws']; rw [List.getElem?_append_right (by omega), hWLen, Nat.sub_self]; rfl
            change OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x
              (prev.1 ++ C.gates.map (substGate (List.range n) prev.1.length)) [])
              (ws'[i]?.getD 0) = (GetElem?.getElem? (f x) i == some true)
            rw [heq, Option.getD_some, hSubEval x hx hInp]
            have hbg := bitGetProg_eval hB_pos hB_exec i x
            have hmono := evaluate_mono_fuel (hT i hk x hx) hbg
            rw [hmono]
            cases GetElem?.getElem? (f x) i with
            | none => rfl
            | some b => cases b <;> rfl

private def addBranches (n T : Nat) (B : Block 1) (bitWires : List Nat)
    (Cs : List OracleCircuit.Circuit) :
    Nat → List OracleCircuit.Gate → List OracleCircuit.Gate × Nat
  | 0, gs => (gs ++ [.falsum], gs.length)
  | m + 1, gs =>
      let prev := addBranches n T B bitWires Cs m gs
      let dag := SATCertificate.tableauDAG (runBoolBlock (B.seq (lenEqBlock m))) [] n T
      let L_m := ConstructiveKarpLipton.dagToCircuit n dag.1 dag.2
      let gs2 := prev.1 ++ L_m.gates.map (substGate (List.range n) prev.1.length)
      let wLen := prev.1.length + L_m.output
      let C_m := Cs[m]?.getD ⟨m, [], 0⟩
      let gs3 := gs2 ++ C_m.gates.map (substGate (bitWires.take m) gs2.length)
      let wRes := gs2.length + C_m.output
      (gs3 ++ muxOr4 wLen wRes prev.2 gs3.length, gs3.length + 4)

private theorem addBranches_spec {f : Word → Word} {L₂ : Word → Bool} {B : Block 1}
    {c₁ k₁ C_max M T : Nat} (hB_pos : 0 < B.len)
    (hB_exec : ∀ {p base exits} (L : List Symbol) (M : Nat), Installed B p base exits →
      ∀ x : Word, ∃ t M', t ≤ c₁ * (x.length + 10) ^ k₁ ∧
        Executes (step p) (base, L, none, encodeFields [x] ++ blanks M) t
          (exits 0, L, none, encodeFields [f x] ++ blanks M'))
    (n : Nat) (hT : ∀ m ≤ M, ∀ x : Word, x.length = n →
      1 + (c₁ * (x.length + 10) ^ k₁ + 2 * (m + 1) + 1) ≤ T)
    (bitWires : List Nat) (hBW_len : bitWires.length = M)
    (Cs : List OracleCircuit.Circuit) (hCs_len : Cs.length = M + 1)
    (hCs_ok : ∀ m (hm : m < Cs.length),
      Cs[m].gates.length ≤ C_max ∧ ConstructiveKarpLipton.ComputesSlice Cs[m] L₂ m)
    (gs₀ : List OracleCircuit.Gate) (hgs₀_len : n ≤ gs₀.length) (hgs₀_pv : PureValid n gs₀)
    (hBW_lt : ∀ w ∈ bitWires, w < gs₀.length)
    (hgs₀_eval : ∀ x : Word, x.length = n →
      (∀ i (_hi : i < n),
        OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs₀ []) i =
          OracleCircuit.lookup x i) ∧
      (∀ j (_hj : j < M),
        OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs₀ [])
          (bitWires[j]?.getD 0) = (GetElem?.getElem? (f x) j == some true))) :
    ∀ k ≤ M + 1,
      let res := addBranches n T B bitWires Cs k gs₀
      PureValid n res.1 ∧
      gs₀.length ≤ res.1.length ∧
      res.2 < res.1.length ∧
      res.1.length ≤ gs₀.length + 1 +
        k * (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3 + C_max + 5) ∧
      ∀ x : Word, x.length = n →
        (∀ i (_hi : i < n),
          OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x res.1 []) i =
            OracleCircuit.lookup x i) ∧
        (∀ j (_hj : j < M),
          OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x res.1 [])
            (bitWires[j]?.getD 0) = (GetElem?.getElem? (f x) j == some true)) ∧
        OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x res.1 []) res.2 =
          (decide ((f x).length < k) && L₂ (f x)) := by
  intro k hk
  induction k with
  | zero =>
      dsimp only [addBranches]
      have hPV : PureValid n (gs₀ ++ [.falsum]) :=
        pureValid_append hgs₀_pv fun j hj => by
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0; simp [OracleCircuit.Gate.valid]
      refine ⟨hPV, by simp, by simp, by simp, ?_⟩
      intro x hx
      obtain ⟨hInp, hBits⟩ := hgs₀_eval x hx
      refine ⟨fun i hi => ?_, fun j hj => ?_, ?_⟩
      · have hpre := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x gs₀ [.falsum] i
          (Nat.lt_of_lt_of_le hi hgs₀_len)
        simpa only [OracleCircuit.lookup, hpre] using hInp i hi
      · have hwi : bitWires[j]?.getD 0 < gs₀.length := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact hBW_lt _ (List.getElem_mem _)
        have hpre := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x gs₀ [.falsum] _ hwi
        simpa only [OracleCircuit.lookup, hpre] using hBits j hj
      · simp only [OracleCircuit.lookup, OracleCircuit.evalGates_append, OracleCircuit.evalGates,
          OracleCircuit.Gate.eval]
        have hlen : (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs₀ []).length =
            gs₀.length := by simp [evalGates_length]
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
  | succ m ih =>
      obtain ⟨hPV1, hLen1, hAccLt, hSize1, hEval1⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only [addBranches]
      set prev := addBranches n T B bitWires Cs m gs₀
      set prog := runBoolBlock (B.seq (lenEqBlock m))
      set dag := SATCertificate.tableauDAG prog [] n T
      set L_m := ConstructiveKarpLipton.dagToCircuit n dag.1 dag.2
      set gs2 := prev.1 ++ L_m.gates.map (substGate (List.range n) prev.1.length)
      set wLen := prev.1.length + L_m.output
      set C_m := Cs[m]?.getD ⟨m, [], 0⟩
      set gs3 := gs2 ++ C_m.gates.map (substGate (bitWires.take m) gs2.length)
      set wRes := gs2.length + C_m.output
      set gs4 := gs3 ++ muxOr4 wLen wRes prev.2 gs3.length
      have hsub := tableauDAG_subcircuit_spec prog n T prev.1 (Nat.le_trans hgs₀_len hLen1) hPV1
      dsimp only at hsub
      obtain ⟨hPV2, hLenLt2, hSubLen2, hSubEval2⟩ := hsub
      have hm_lt : m < Cs.length := by omega
      have hCm_eq : C_m = Cs[m] := by simp [C_m, hm_lt]
      obtain ⟨hCm_len, hCm_wf, hCm_vc, hCm_ev⟩ := hCs_ok m hm_lt
      rw [← hCm_eq] at hCm_len hCm_wf hCm_vc hCm_ev
      have hTakeLen : (bitWires.take m).length = m := by simp [hBW_len]; omega
      have hTakeLt : ∀ w ∈ bitWires.take m, w < gs2.length := fun w hw =>
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hBW_lt w (List.mem_of_mem_take hw)) hLen1)
          (by simp [gs2])
      have hPV3 : PureValid n gs3 := pureValid_subst hPV2 hCm_wf (by rw [hCm_vc, hTakeLen]) hTakeLt
      have hAccLt3 : prev.2 < gs3.length := by
        have h23 : prev.1.length ≤ gs2.length := by simp [gs2]
        have h34 : gs2.length ≤ gs3.length := by simp [gs3]
        exact Nat.lt_of_lt_of_le hAccLt (Nat.le_trans h23 h34)
      have hLenLt3 : wLen < gs3.length := by
        have hLen2' : wLen < gs2.length := by
          dsimp only [wLen, gs2, L_m, dag]; exact hLenLt2
        exact Nat.lt_of_lt_of_le hLen2' (by simp [gs3])
      have hResLt3 : wRes < gs3.length := by simp [gs3]; exact Nat.add_lt_add_left hCm_wf.1 _
      have hPV4 : PureValid n gs4 := pureValid_muxOr4 hPV3 hLenLt3 hResLt3 hAccLt3
      have hOutLt4 : gs3.length + 4 < gs4.length := by simp [gs4, muxOr4]
      have hProgLen : prog.length ≤ B.len + 2 * M + 7 := by
        have h1 : (lenEqBlock m).len ≤ 2 * (m + 1) := lenEqBlock_len_le m
        have h2 : prog.length = B.len + (lenEqBlock m).len + 5 := by
          simp [prog, runBoolBlock_length]
        omega
      have hSize4 : gs4.length ≤ gs₀.length + 1 +
          (m + 1) * (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3 + C_max + 5) := by
        have hgs4_len : gs4.length = gs3.length + 5 := by simp [gs4, muxOr4]
        have hgs3_len : gs3.length ≤ gs2.length + C_max := by
          simp [gs3]; exact hCm_len
        have hgs2_len : gs2.length ≤ prev.1.length + n + 1320 * (prog.length + n + T + 1) ^ 3 := by
          dsimp only [gs2, L_m, dag]; exact hSubLen2
        have hpow : (prog.length + n + T + 1) ^ 3 ≤ (B.len + 2 * M + 7 + n + T + 1) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
        have hmul1 : 1320 * (prog.length + n + T + 1) ^ 3 ≤
            1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3 := Nat.mul_le_mul_left 1320 hpow
        have hmul2 : (m + 1) * (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3 + C_max + 5) =
            m * (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3 + C_max + 5) +
              (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3 + C_max + 5) := Nat.add_one_mul _ _
        clear * - hSize1 hgs2_len hgs3_len hgs4_len hmul1 hmul2; omega
      refine ⟨hPV4, Nat.le_trans hLen1 (by simp [gs4, gs3, gs2]), hOutLt4, hSize4, ?_⟩
      intro x hx
      obtain ⟨hInp1, hBits1, hAcc1⟩ := hEval1 x hx
      have hInp2 : ∀ i (hi : i < n),
          OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs2 []) i =
            OracleCircuit.lookup x i := fun i hi => by
        have hpre := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x
          prev.1 (L_m.gates.map (substGate (List.range n) prev.1.length)) i
          (Nat.lt_of_lt_of_le hi (Nat.le_trans hgs₀_len hLen1))
        simp only [OracleCircuit.lookup, gs2]; rw [hpre]; exact hInp1 i hi
      have hInp3 : ∀ i (hi : i < n),
          OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs3 []) i =
            OracleCircuit.lookup x i := fun i hi => by
        have hpre := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x
          gs2 (C_m.gates.map (substGate (bitWires.take m) gs2.length)) i
          (Nat.lt_of_lt_of_le hi (Nat.le_trans hgs₀_len (Nat.le_trans hLen1 (by simp [gs2]))))
        simp only [OracleCircuit.lookup, gs3]; rw [hpre]; exact hInp2 i hi
      have hBits2 : ∀ j (hj : j < M),
          OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs2 [])
            (bitWires[j]?.getD 0) = (GetElem?.getElem? (f x) j == some true) := fun j hj => by
        have hwi : bitWires[j]?.getD 0 < prev.1.length := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact Nat.lt_of_lt_of_le (hBW_lt _ (List.getElem_mem _)) hLen1
        have hpre := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x
          prev.1 (L_m.gates.map (substGate (List.range n) prev.1.length)) _ hwi
        simp only [OracleCircuit.lookup, gs2]; rw [hpre]; exact hBits1 j hj
      have hBits3 : ∀ j (hj : j < M),
          OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs3 [])
            (bitWires[j]?.getD 0) = (GetElem?.getElem? (f x) j == some true) := fun j hj => by
        have hwi : bitWires[j]?.getD 0 < gs2.length := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hBW_lt _ (List.getElem_mem _)) hLen1)
            (by simp [gs2])
        have hpre := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x
          gs2 (C_m.gates.map (substGate (bitWires.take m) gs2.length)) _ hwi
        simp only [OracleCircuit.lookup, gs3]; rw [hpre]; exact hBits2 j hj
      refine ⟨fun i hi => ?_, fun j hj => ?_, ?_⟩
      · have hpre := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x
          gs3 (muxOr4 wLen wRes prev.2 gs3.length) i
          (Nat.lt_of_lt_of_le hi (Nat.le_trans hgs₀_len (Nat.le_trans hLen1 (by simp [gs3, gs2]))))
        simp only [OracleCircuit.lookup, gs4]; rw [hpre]; exact hInp3 i hi
      · have hwi : bitWires[j]?.getD 0 < gs3.length := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hBW_lt _ (List.getElem_mem _)) hLen1)
            (by simp [gs3, gs2])
        have hpre := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x
          gs3 (muxOr4 wLen wRes prev.2 gs3.length) _ hwi
        simp only [OracleCircuit.lookup, gs4]; rw [hpre]; exact hBits3 j hj
      · set vals3 := OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs3 []
        have hvals3_len : vals3.length = gs3.length := by simp [vals3, evalGates_length]
        have hmux := muxOr4_eval x wLen wRes prev.2 vals3
          (by simpa [hvals3_len] using hLenLt3)
          (by simpa [hvals3_len] using hResLt3)
          (by simpa [hvals3_len] using hAccLt3)
        dsimp only at hmux
        let out4 := OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x
          (muxOr4 wLen wRes prev.2 gs3.length) vals3
        have hmux' : out4[gs3.length + 4]? =
            some ((vals3[wLen] && vals3[wRes]) || vals3[prev.2]) := by
          dsimp only [out4]
          simpa only [hvals3_len] using hmux.2
        have hgate4 : OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs4 [])
            (gs3.length + 4) = ((vals3[wLen] && vals3[wRes]) || vals3[prev.2]) := by
          simp only [OracleCircuit.lookup, gs4, OracleCircuit.evalGates_append]
          change (out4[gs3.length + 4]?).getD false = _
          rw [hmux']; rfl
        have getSome : ∀ {vals : List Bool} {i : Nat} {b : Bool},
            i < vals.length → OracleCircuit.lookup vals i = b → vals[i]? = some b :=
          fun hi h => by
            unfold OracleCircuit.lookup at h
            rw [List.getElem?_eq_getElem hi] at h ⊢
            simpa only [Option.getD_some] using congrArg some h
        have hAcc3 : vals3[prev.2] = (decide ((f x).length < m) && L₂ (f x)) := by
          have hp2 : prev.2 < gs2.length := Nat.lt_of_lt_of_le hAccLt (by simp [gs2])
          have hpre23 := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x
            gs2 (C_m.gates.map (substGate (bitWires.take m) gs2.length)) prev.2 hp2
          have hpre12 := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x
            prev.1 (L_m.gates.map (substGate (List.range n) prev.1.length)) prev.2 hAccLt
          have h1 := getSome (by simp [evalGates_length]; exact hAccLt) hAcc1
          have hget : vals3[prev.2]? = some (decide ((f x).length < m) && L₂ (f x)) := by
            dsimp only [vals3]
            rw [show gs3 = gs2 ++ C_m.gates.map (substGate (bitWires.take m) gs2.length) from rfl, hpre23]
            rw [show gs2 = prev.1 ++ L_m.gates.map (substGate (List.range n) prev.1.length) from rfl, hpre12]
            exact h1
          have hopt : vals3[prev.2]? = some vals3[prev.2] :=
            List.getElem?_eq_getElem (by rw [hvals3_len]; exact hAccLt3)
          exact Option.some.inj (hopt.symm.trans hget)
        have hwLen3 : vals3[wLen]'(by rw [hvals3_len]; exact hLenLt3) = decide ((f x).length = m) := by
          have hLen2' : wLen < gs2.length := by
            dsimp only [wLen, gs2, L_m, dag]; exact hLenLt2
          have hpre := evalGates_prefix_eq ConstructiveKarpLipton.emptyOracle x
            gs2 (C_m.gates.map (substGate (bitWires.take m) gs2.length)) wLen hLen2'
          have hle := hSubEval2 x hx hInp1
          have hle' : OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs2 [])
              wLen = decide (evaluate prog x T = some true) := by
            dsimp only [wLen, gs2, L_m, dag]; exact hle
          have h1 := getSome (by simpa [evalGates_length] using hLen2') hle'
          have heq := lenEqProg_eval hB_pos hB_exec x m
          have hmono := evaluate_mono_fuel (hT m (by omega) x hx) heq
          have hwopt : vals3[wLen]? = some (decide ((f x).length = m)) := by
            dsimp only [vals3]
            rw [show gs3 = gs2 ++ C_m.gates.map (substGate (bitWires.take m) gs2.length) from rfl,
              hpre, h1, hmono]
            cases decide ((f x).length = m) <;> rfl
          have hopt : vals3[wLen]? = some (vals3[wLen]'(by rw [hvals3_len]; exact hLenLt3)) :=
            List.getElem?_eq_getElem (by rw [hvals3_len]; exact hLenLt3)
          exact Option.some.inj (hopt.symm.trans hwopt)
        rw [hgate4, hwLen3, hAcc3]
        by_cases hm_eq : (f x).length = m
        · let bm := bitWires.take m
          let fx := f x
          have hy : (fx.take m).length = C_m.varCount := by simp [fx, hCm_vc, hm_eq]
          have hmapC : ∀ i (hi : i < C_m.varCount),
              OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs2 [])
                (bm[i]?.getD 0) = OracleCircuit.lookup (fx.take m) i := by
            intro i hi
            have him : i < m := by omega
            have hget : bm[i]? = bitWires[i]? := List.getElem?_take_of_lt him
            rw [hget, hBits2 i (by omega)]
            simp only [OracleCircuit.lookup, List.getElem?_take_of_lt him]
            have hfx_lt : i < fx.length := by simp [fx]; omega
            rw [List.getElem?_eq_getElem hfx_lt]
            cases fx[i] <;> rfl
          have hwRes3 : vals3[wRes]'(by rw [hvals3_len]; exact hResLt3) =
              ConstructiveKarpLipton.evalPure C_m (fx.take m) := by
            have hev := substCircuit_lookup_eval hCm_wf (by rw [hCm_vc, hTakeLen]) hy hTakeLt hmapC
            have hopt : vals3[wRes]? = some (vals3[wRes]'(by rw [hvals3_len]; exact hResLt3)) :=
              List.getElem?_eq_getElem (by rw [hvals3_len]; exact hResLt3)
            have hwopt : vals3[wRes]? = some (ConstructiveKarpLipton.evalPure C_m (fx.take m)) :=
              getSome (by simp [vals3, evalGates_length]; exact hResLt3) hev
            exact Option.some.inj (hopt.symm.trans hwopt)
          have hL2 : ConstructiveKarpLipton.evalPure C_m (fx.take m) = L₂ (f x) := by
            have htake : fx.take m = f x := List.take_of_length_le (by simp [fx, hm_eq])
            rw [htake]; exact hCm_ev (f x) hm_eq
          rw [hwRes3, hL2, hm_eq]
          simp [Bool.or_false]
        · have hne : decide ((f x).length = m) = false := decide_eq_false hm_eq
          have hlt_iff : decide ((f x).length < m + 1) = decide ((f x).length < m) := by
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
          rw [hne, Bool.false_and, Bool.false_or, hlt_iff]

private theorem inPPoly_size_bound
    (n N c₁ k₁ c₂ k₂ Blen T M C_max gslen encLen : Nat)
    (K_T A₁ A₂ K_sub K_tot A_tot : Nat)
    (hN_def : N = n + 1)
    (hT_def : T = 1 + (c₁ * (10 * N) ^ k₁ + 2 * (M + 1) + 1))
    (hM_def : M = c₁ * N ^ k₁)
    (hC_def : C_max = c₂ * (M + 1) ^ k₂)
    (hKT_def : K_T = k₁ + 1)
    (hA1_def : A₁ = Blen + c₁ * 10 ^ k₁ + 4 * c₁ + 12)
    (hA2_def : A₂ = c₂ * (c₁ + 1) ^ k₂)
    (hKs_def : K_sub = 3 * K_T + k₁ * k₂)
    (hKt_def : K_tot = K_T + K_sub)
    (hAt_def : A_tot = (2 * c₁ + 3) * (1320 * A₁ ^ 3 + A₂ + 8))
    (hb_le : gslen ≤ n + M * (n + 1320 * (Blen + 2 * M + 7 + n + T + 1) ^ 3) + 1 +
      (M + 1) * (n + 1320 * (Blen + 2 * M + 7 + n + T + 1) ^ 3 + C_max + 5))
    (henc : encLen ≤ 8 * (n + gslen + 1) ^ 2) :
    encLen ≤ 8 * A_tot ^ 2 * N ^ (2 * K_tot) := by
  have hN1 : 1 ≤ N := by rw [hN_def]; omega
  have h1_Nk1 : 1 ≤ N ^ k₁ := Nat.one_le_pow k₁ N hN1
  have hNk_KT : N ^ k₁ ≤ N ^ K_T := Nat.pow_le_pow_right hN1 (by rw [hKT_def]; omega)
  have hN_KT : N ≤ N ^ K_T := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (by rw [hKT_def]; omega : 1 ≤ K_T)
  have h1_KT : 1 ≤ N ^ K_T := Nat.one_le_pow K_T N hN1
  have hT_eq : T = (c₁ * 10 ^ k₁) * N ^ k₁ + (2 * c₁) * N ^ k₁ + 4 := by
    rw [hT_def, hM_def, Nat.mul_pow]; ring
  have hT_le : T ≤ (c₁ * 10 ^ k₁) * N ^ K_T + (2 * c₁) * N ^ K_T + 4 * N ^ K_T := by
    have hm1 := Nat.mul_le_mul_left (c₁ * 10 ^ k₁) hNk_KT
    have hm2 := Nat.mul_le_mul_left (2 * c₁) hNk_KT
    rw [hT_eq]; clear * - hm1 hm2 h1_KT; omega
  have hArg_le : Blen + 2 * M + 7 + n + T + 1 ≤ A₁ * N ^ K_T := by
    have hM2_eq : 2 * M = (2 * c₁) * N ^ k₁ := by rw [hM_def]; ring
    have hM_KT : 2 * M ≤ (2 * c₁) * N ^ K_T := by
      rw [hM2_eq]; exact Nat.mul_le_mul_left (2 * c₁) hNk_KT
    have hm_B : Blen ≤ Blen * N ^ K_T := Nat.le_mul_of_pos_right Blen h1_KT
    have h4c : (2 * c₁) * N ^ K_T + (2 * c₁) * N ^ K_T = (4 * c₁) * N ^ K_T := by ring
    have hA1 : A₁ * N ^ K_T =
        Blen * N ^ K_T + (c₁ * 10 ^ k₁) * N ^ K_T + (4 * c₁) * N ^ K_T + 12 * N ^ K_T := by
      rw [hA1_def]; ring
    clear * - hT_le hM_KT hm_B hN_KT h1_KT h4c hA1 hN_def; omega
  have hD_le : 1320 * (Blen + 2 * M + 7 + n + T + 1) ^ 3 ≤ 1320 * A₁ ^ 3 * N ^ (3 * K_T) := by
    have hc := Nat.pow_le_pow_left hArg_le 3
    rw [Nat.mul_pow, ← Nat.pow_mul N K_T 3, Nat.mul_comm K_T 3] at hc
    calc
      1320 * (Blen + 2 * M + 7 + n + T + 1) ^ 3 ≤ 1320 * (A₁ ^ 3 * N ^ (3 * K_T)) :=
        Nat.mul_le_mul_left 1320 hc
      _ = 1320 * A₁ ^ 3 * N ^ (3 * K_T) := by ring
  have hC_le : C_max ≤ A₂ * N ^ (k₁ * k₂) := by
    have hM1 : M + 1 ≤ (c₁ + 1) * N ^ k₁ := by
      rw [hM_def, Nat.add_one_mul]; exact Nat.add_le_add_left h1_Nk1 _
    have hc := Nat.pow_le_pow_left hM1 k₂
    rw [Nat.mul_pow, ← Nat.pow_mul] at hc
    calc
      C_max = c₂ * (M + 1) ^ k₂ := hC_def
      _ ≤ c₂ * ((c₁ + 1) ^ k₂ * N ^ (k₁ * k₂)) := Nat.mul_le_mul_left c₂ hc
      _ = A₂ * N ^ (k₁ * k₂) := by rw [hA2_def]; ring
  have h1_sub : 1 ≤ N ^ K_sub := Nat.one_le_pow K_sub N hN1
  have hSub_le : n + 1320 * (Blen + 2 * M + 7 + n + T + 1) ^ 3 + C_max + 5 ≤
      (1320 * A₁ ^ 3 + A₂ + 5) * N ^ K_sub := by
    have hD2 : 1320 * A₁ ^ 3 * N ^ (3 * K_T) ≤ 1320 * A₁ ^ 3 * N ^ K_sub :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by rw [hKs_def]; omega))
    have hC2 : A₂ * N ^ (k₁ * k₂) ≤ A₂ * N ^ K_sub :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by rw [hKs_def]; omega))
    have hn2 : n + 1 ≤ N ^ K_sub := by
      have h1_k : 1 ≤ K_sub := by rw [hKs_def, hKT_def]; omega
      simpa only [Nat.pow_one, hN_def] using Nat.pow_le_pow_right hN1 h1_k
    have hS : (1320 * A₁ ^ 3 + A₂ + 5) * N ^ K_sub =
        1320 * A₁ ^ 3 * N ^ K_sub + A₂ * N ^ K_sub + 5 * N ^ K_sub := by ring
    clear * - hD_le hD2 hC_le hC2 hn2 h1_sub hS; omega
  have hG_le : n + gslen + 1 ≤ A_tot * N ^ K_tot := by
    set W := n + 1320 * (Blen + 2 * M + 7 + n + T + 1) ^ 3 + C_max + 5
    have hTot1 : n + gslen + 1 ≤ (2 * M + 2) * W + (n + 2) := by
      have hW_bw : n + 1320 * (Blen + 2 * M + 7 + n + T + 1) ^ 3 ≤ W := by dsimp only [W]; omega
      have hM_mul : M * (n + 1320 * (Blen + 2 * M + 7 + n + T + 1) ^ 3) ≤ M * W :=
        Nat.mul_le_mul_left M hW_bw
      have h2m : (2 * M + 2) * W = M * W + (M + 1) * W + W := by ring
      have hW_n : 1 ≤ W := by dsimp only [W]; omega
      clear * - hb_le hM_mul h2m hW_n; omega
    have h2M : 2 * M + 3 ≤ (2 * c₁ + 3) * N ^ K_T := by
      have h1 : 2 * M ≤ (2 * c₁) * N ^ K_T := by
        rw [hM_def, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * c₁) hNk_KT
      have hS : (2 * c₁ + 3) * N ^ K_T = (2 * c₁) * N ^ K_T + 3 * N ^ K_T := by ring
      clear * - h1 h1_KT hS; omega
    have hW_bnd : W + (n + 2) ≤ (1320 * A₁ ^ 3 + A₂ + 8) * N ^ K_sub := by
      have hn_s : n + 1 ≤ N ^ K_sub := by
        have h1_k : 1 ≤ K_sub := by rw [hKs_def, hKT_def]; omega
        simpa only [Nat.pow_one, hN_def] using Nat.pow_le_pow_right hN1 h1_k
      have hS : (1320 * A₁ ^ 3 + A₂ + 8) * N ^ K_sub =
          (1320 * A₁ ^ 3 + A₂ + 5) * N ^ K_sub + 3 * N ^ K_sub := by ring
      clear * - hSub_le hn_s h1_sub hS; omega
    have hprod : (2 * M + 2) * W + (n + 2) ≤ (2 * M + 3) * (W + (n + 2)) := by
      calc
        (2 * M + 2) * W + (n + 2) ≤ (2 * M + 2) * (W + (n + 2)) + (W + (n + 2)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
        _ = (2 * M + 3) * (W + (n + 2)) := by ring
    have hmul := Nat.mul_le_mul h2M hW_bnd
    have hAssoc : ((2 * c₁ + 3) * N ^ K_T) * ((1320 * A₁ ^ 3 + A₂ + 8) * N ^ K_sub) =
        A_tot * N ^ K_tot := by
      calc
        ((2 * c₁ + 3) * N ^ K_T) * ((1320 * A₁ ^ 3 + A₂ + 8) * N ^ K_sub) =
            (2 * c₁ + 3) * (1320 * A₁ ^ 3 + A₂ + 8) * (N ^ K_T * N ^ K_sub) := by ring
        _ = A_tot * N ^ K_tot := by rw [← hAt_def, ← Nat.pow_add N K_T K_sub, ← hKt_def]
    exact Nat.le_trans hTot1 (Nat.le_trans hprod (hAssoc ▸ hmul))
  have hsq := Nat.pow_le_pow_left hG_le 2
  rw [Nat.mul_pow, ← Nat.pow_mul N K_tot 2, Nat.mul_comm K_tot 2] at hsq
  calc
    encLen ≤ 8 * (n + gslen + 1) ^ 2 := henc
    _ ≤ 8 * (A_tot ^ 2 * N ^ (2 * K_tot)) := Nat.mul_le_mul_left 8 hsq
    _ = 8 * A_tot ^ 2 * N ^ (2 * K_tot) := by ring

/-- Downward closure of `ConstructiveKarpLipton.InPPoly` under `PolyTimeReduces`. Given a
clocked block reduction `PolyTimeReduces L₁ L₂` and a polynomial-size circuit family for `L₂`,
we construct a uniform polynomial-size pure circuit for `L₁` at input length `n` by computing
the output-length indicator `|(f x)| = m` and output bits `(f x)[j]` via `SATCertificate.tableauDAG`,
substituting the `C_m` family wires cleanly, and multiplexing over `0 ≤ m ≤ M`. -/
theorem inPPoly_of_polyTimeReduces {L₁ L₂ : Word → Bool}
    (hRed : PolyTimeReduces L₁ L₂) (hP : ConstructiveKarpLipton.InPPoly L₂) :
    ConstructiveKarpLipton.InPPoly L₁ := by
  rcases hRed with ⟨f, ⟨B, c₁, k₁, hB_pos, hf_len, hB_exec⟩, h_eq⟩
  rcases hP with ⟨c₂, k₂, hC₂⟩
  let K_T := k₁ + 1
  let A₁ := B.len + c₁ * 10 ^ k₁ + 4 * c₁ + 12
  let A₂ := c₂ * (c₁ + 1) ^ k₂
  let K_sub := 3 * K_T + k₁ * k₂
  let K_tot := K_T + K_sub
  let A_tot := (2 * c₁ + 3) * (1320 * A₁ ^ 3 + A₂ + 8)
  refine ⟨8 * A_tot ^ 2, 2 * K_tot, fun n => ?_⟩
  let N := n + 1
  let M := c₁ * N ^ k₁
  let C_max := c₂ * (M + 1) ^ k₂
  obtain ⟨Cs, hCs_len, hCs_ok⟩ := ConstructiveKarpLipton.finite_choice_list
    (P := fun m C => C.gates.length ≤ C_max ∧ ConstructiveKarpLipton.ComputesSlice C L₂ m)
    (M + 1) (fun m _hm => by
      obtain ⟨C, hClen, hCcomp⟩ := hC₂ m
      have hCg : C.gates.length ≤ C_max := by
        have h1 : C.gates.length ≤ (OracleCircuit.encode C).length := by
          refine Nat.le_trans (encodeGates_length_ge C.gates) ?_
          simp only [OracleCircuit.encode, List.length_append]
          exact Nat.le_add_left _ _
        have h2 : (m + 1) ^ k₂ ≤ (M + 1) ^ k₂ := Nat.pow_le_pow_left (by omega) k₂
        exact Nat.le_trans h1 (Nat.le_trans hClen (Nat.mul_le_mul_left c₂ h2))
      exact ⟨C, hCg, hCcomp⟩)
  let T := 1 + (c₁ * (10 * N) ^ k₁ + 2 * (M + 1) + 1)
  have hT_ok : ∀ m ≤ M, ∀ x : Word, x.length = n →
      1 + (c₁ * (x.length + 10) ^ k₁ + 2 * (m + 1) + 1) ≤ T := by
    intro m hm x hx
    have h10 : x.length + 10 ≤ 10 * N := by omega
    have hpow := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left h10 k₁)
    clear * - hm hpow; omega
  let gs0 := (List.range n).map OracleCircuit.Gate.input
  have hgs0_inp : ∀ x : Word, x.length = n → ∀ i (hi : i < n),
      OracleCircuit.lookup (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs0 []) i =
        OracleCircuit.lookup x i := by
    intro x hx i hi
    simp only [gs0, OracleCircuit.evalGates_inputs, ← hx, OracleCircuit.lookup_range]
  let bw := addBitWires B n T M gs0
  have hBW := addBitWires_spec hB_pos hB_exec n M T (fun j hj => hT_ok j (Nat.le_of_lt hj))
    gs0 (by simp [gs0]) (pureValid_inputs n) hgs0_inp M (Nat.le_refl M)
  dsimp only at hBW
  obtain ⟨hBW_pv, hBW_gsLen, hBW_wLen, hBW_lt, hBW_size, hBW_eval⟩ := hBW
  let br := addBranches n T B bw.2 Cs (M + 1) bw.1
  have hBR := addBranches_spec hB_pos hB_exec n hT_ok bw.2 hBW_wLen Cs hCs_len hCs_ok
    bw.1 (Nat.le_trans (by simp [gs0]) hBW_gsLen) hBW_pv hBW_lt hBW_eval (M + 1) (Nat.le_refl _)
  dsimp only at hBR
  obtain ⟨hBR_pv, _, hBR_out, hBR_size, hBR_eval⟩ := hBR
  let C_out : OracleCircuit.Circuit := ⟨n, br.1, br.2⟩
  have hwf_out : C_out.WellFormed := ⟨hBR_out, fun ⟨i, hi⟩ => hBR_pv.1 i hi⟩
  have henc_out := encodePure_length_le C_out hwf_out rfl hBR_pv.2
  have hgs0_l : gs0.length = n := by simp [gs0]
  have hbw_l : bw.1.length ≤ n + M * (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3) := by
    simpa only [hgs0_l] using hBW_size
  have hb_tot : br.1.length ≤ n + M * (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3) + 1 +
      (M + 1) * (n + 1320 * (B.len + 2 * M + 7 + n + T + 1) ^ 3 + C_max + 5) :=
    Nat.le_trans hBR_size (Nat.add_le_add_right (Nat.add_le_add_right hbw_l 1) _)
  have hEnc_bnd : (OracleCircuit.encode C_out).length ≤ 8 * A_tot ^ 2 * N ^ (2 * K_tot) :=
    inPPoly_size_bound n N c₁ k₁ c₂ k₂ B.len T M C_max br.1.length (OracleCircuit.encode C_out).length
      K_T A₁ A₂ K_sub K_tot A_tot rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hb_tot henc_out
  refine ⟨C_out, hEnc_bnd, hwf_out, rfl, fun x hx => ?_⟩
  have hfx_lt : (f x).length < M + 1 := Nat.lt_succ_of_le (by
    simpa [hx, M, N] using hf_len x)
  have hev := (hBR_eval x hx).2.2
  simp only [ConstructiveKarpLipton.evalPure, OracleCircuit.evaluate, C_out]
  rw [hev, decide_eq_true hfx_lt, Bool.true_and, h_eq x]

/-- Bidirectional complexity equivalence for uniform polynomial time: `satWordBin` is in `P`
(`SATCertificate.InP`) if and only if unary `SATCertificate.satWord` is in `P`. -/
theorem inP_satWordBin_iff_inP_satWord :
    SATCertificate.InP satWordBin ↔ SATCertificate.InP SATCertificate.satWord :=
  ⟨fun h => inP_of_polyTimeReduces polyTimeReduces_satWord_satWordBin h,
   fun h => inP_of_polyTimeReduces polyTimeReduces_satWordBin_satWord h⟩

/-- Bidirectional complexity equivalence for non-uniform polynomial-size circuits: `satWordBin`
belongs to `ConstructiveKarpLipton.InPPoly` if and only if `SATCertificate.satWord` does. -/
theorem inPPoly_satWordBin_iff_inPPoly_satWord :
    ConstructiveKarpLipton.InPPoly satWordBin ↔
      ConstructiveKarpLipton.InPPoly SATCertificate.satWord :=
  ⟨fun h => inPPoly_of_polyTimeReduces polyTimeReduces_satWord_satWordBin h,
   fun h => inPPoly_of_polyTimeReduces polyTimeReduces_satWordBin_satWord h⟩

/-! ## Section 3: Unconditional Single-Tape Crossing Lower Bounds for `satWordBin` -/

private def assignBinAux (k : Nat) : Word → BinCNF
  | [] => []
  | b :: bs => [⟨k, b⟩] :: assignBinAux (k + 1) bs

private theorem log2_mono_le {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_contra hlt
  have h1 : Nat.log2 b + 1 ≤ Nat.log2 a := Nat.not_le.mp hlt
  have h2 : a < 2 ^ (Nat.log2 b + 1) :=
    Nat.lt_of_le_of_lt h (BinaryCrossingLowerBound.lt_pow2_log2_succ b)
  have hlt2 := BinaryCrossingLowerBound.log2_lt_of_lt_pow2 (Nat.succ_pos _) h2
  omega

private theorem evalFormula_append (σ : Nat → Bool) (f₁ f₂ : BinCNF) :
    evalFormula σ (f₁ ++ f₂) = (evalFormula σ f₁ && evalFormula σ f₂) := by
  simp [evalFormula, List.all_append]

private theorem evalFormula_assignBinAux (σ : Nat → Bool) :
    ∀ (k : Nat) (xs : Word),
      evalFormula σ (assignBinAux k xs) = true ↔ ∀ i (hi : i < xs.length), σ (k + i) = xs[i]
  | _, [] => by simp [assignBinAux, evalFormula]
  | k, b :: bs => by
      have ih := evalFormula_assignBinAux σ (k + 1) bs
      simp only [assignBinAux, evalFormula, List.all_cons, Bool.and_eq_true, evalClause,
        List.any_cons, List.any_nil, Bool.or_false, evalLiteral]
      constructor
      · rintro ⟨hb, hbs⟩ i hi
        rcases i with _ | i
        · cases b <;> cases hσk : σ k <;> simp_all
        · have h1 := ih.mp hbs i (by simp at hi; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1
      · intro h
        refine ⟨?_, ih.mpr fun i hi => by
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (Nat.succ_lt_succ hi)⟩
        have h0 := h 0 (Nat.zero_lt_succ _)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        cases b <;> cases hσk : σ k <;> simp_all

private theorem assignBinAux_binClausesPref_len_eq (k : Nat) :
    ∀ xs₁ xs₂ : Word, xs₁.length = xs₂.length →
      (binClausesPref (assignBinAux k xs₁)).length = (binClausesPref (assignBinAux k xs₂)).length
  | [], [], _ => rfl
  | _ :: t₁, _ :: t₂, h => by
      have ih := assignBinAux_binClausesPref_len_eq (k + 1) t₁ t₂ (by simp at h; omega)
      simp only [assignBinAux, binClausesPref, encodeClauseBin, encodeLiteralBin,
        natBinPrefix_eq_encField, encField_length, List.length_cons, List.length_append] at ih ⊢
      omega

private theorem assignBinAux_binClausesPref_len_le :
    ∀ (k : Nat) (xs : Word),
      (binClausesPref (assignBinAux k xs)).length ≤
        xs.length * (2 * Nat.log2 (k + xs.length + 1) + 7)
  | _, [] => by simp [assignBinAux]
  | k, b :: bs => by
      have ih := assignBinAux_binClausesPref_len_le (k + 1) bs
      have hlog1 : Nat.log2 (k + 1 + bs.length + 1) = Nat.log2 (k + (bs.length + 1) + 1) := by
        congr 1; omega
      rw [hlog1] at ih
      have hk_le : (natToBits k).length ≤ Nat.log2 (k + (bs.length + 1) + 1) + 1 := by
        refine Nat.le_trans (natToBits_length_le k) (Nat.succ_le_succ ?_)
        exact log2_mono_le (by omega)
      have hmul : (bs.length + 1) * (2 * Nat.log2 (k + (bs.length + 1) + 1) + 7) =
          bs.length * (2 * Nat.log2 (k + (bs.length + 1) + 1) + 7) +
            (2 * Nat.log2 (k + (bs.length + 1) + 1) + 7) := Nat.add_one_mul _ _
      simp only [assignBinAux, binClausesPref, encodeClauseBin, encodeLiteralBin,
        natBinPrefix_eq_encField, encField_length, List.length_cons, List.length_append,
        List.length_nil]
      clear * - ih hk_le hmul; omega

private def spacerBinCNF : Nat → BinCNF
  | 0 => []
  | L + 1 => [⟨0, true⟩, ⟨0, false⟩] :: spacerBinCNF L

private theorem evalFormula_spacerBinCNF (σ : Nat → Bool) :
    ∀ L : Nat, evalFormula σ (spacerBinCNF L) = true
  | 0 => rfl
  | L + 1 => by
      have ih := evalFormula_spacerBinCNF σ L
      have hc : evalClause σ [⟨0, true⟩, ⟨0, false⟩] = true := by
        cases h0 : σ 0 <;> simp [evalClause, evalLiteral, h0]
      unfold evalFormula at ih
      unfold spacerBinCNF evalFormula
      rw [List.all_cons, hc, ih]
      rfl

private theorem spacerBinCNF_binClausesPref_len :
    ∀ L : Nat, (binClausesPref (spacerBinCNF L)).length = 8 * L
  | 0 => rfl
  | L + 1 => by
      have ih := spacerBinCNF_binClausesPref_len L
      simp only [spacerBinCNF, binClausesPref, encodeClauseBin, encodeLiteralBin,
        natBinPrefix_eq_encField, List.length_cons, List.length_append, List.length_nil, ih]
      have he0 : (encField (natToBits 0)).length = 1 := by
        rw [show natToBits 0 = [] from by unfold natToBits; simp]; rfl
      rw [he0]; omega

/-- Gadget binary-indexed CNF formula encoding `assignBinAux 0 a ++ spacerBinCNF L ++ assignBinAux 0 b`
for crossing-sequence communication lower bounds. On equal-length words `|a| = |b| = m`, it is
satisfiable if and only if `a = b`. -/
def echoBinCNF (m L : Nat) (a b : Word) : BinCNF :=
  assignBinAux 0 (a.take m) ++ spacerBinCNF L ++ assignBinAux 0 (b.take m)

/-- Satisfiability characterization of `echoBinCNF`: for `|a| = |b| = m`,
`satWordBin (encodeFormulaBin (echoBinCNF m L a b)) = decide (a = b)`. -/
theorem satWordBin_echoBinCNF_eq {m L : Nat} {a b : Word}
    (ha : a.length = m) (hb : b.length = m) :
    satWordBin (encodeFormulaBin (echoBinCNF m L a b)) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  rw [satWordBin_encodeFormulaBin_iff]
  simp only [decide_eq_true_eq, echoBinCNF, List.take_of_length_le (by omega : a.length ≤ m),
    List.take_of_length_le (by omega : b.length ≤ m)]
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [evalFormula_append, Bool.and_eq_true] at hσ
    have haσ := (evalFormula_assignBinAux σ 0 a).mp hσ.1.1
    have hbσ := (evalFormula_assignBinAux σ 0 b).mp hσ.2
    refine List.ext_getElem (ha.trans hb.symm) fun i hi1 hi2 => ?_
    exact (haσ i hi1).symm.trans (hbσ i hi2)
  · rintro rfl
    refine ⟨fun i => a[i]?.getD false, ?_⟩
    simp only [evalFormula_append, Bool.and_eq_true, evalFormula_spacerBinCNF, and_true]
    constructor <;> exact (evalFormula_assignBinAux _ 0 a).mpr fun i hi => by
      rw [Nat.zero_add, List.getElem?_eq_getElem hi]; rfl

private def echoBinLeftWord (m : Nat) (a : Word) : Word :=
  binClausesPref (assignBinAux 0 (a.take m) ++ spacerBinCNF 1)

private def echoBinSpacerWord (L : Nat) : Word :=
  binClausesPref (spacerBinCNF L)

private def echoBinRightWord (m : Nat) (b : Word) : Word :=
  binClausesPref (assignBinAux 0 (b.take m)) ++ [false]

private theorem encodeFormulaBin_echoBinCNF (m L : Nat) (a b : Word) :
    encodeFormulaBin (echoBinCNF m (L + 1) a b) =
      echoBinLeftWord m a ++ echoBinSpacerWord L ++ echoBinRightWord m b := by
  have hsp : spacerBinCNF (L + 1) = spacerBinCNF 1 ++ spacerBinCNF L := by
    simp [spacerBinCNF, List.cons_append]
  rw [echoBinCNF, encodeFormulaBin_eq_pref, hsp]
  simp only [binClausesPref_append, echoBinLeftWord, echoBinSpacerWord, echoBinRightWord,
    List.append_assoc]

private theorem succ_le_pow2 : ∀ k : Nat, k + 1 ≤ 2 ^ k
  | 0 => by decide
  | k + 1 => by
      have ih := succ_le_pow2 k
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [Nat.pow_succ]; omega

private theorem natLog2_succ_le_self : ∀ n : Nat, 1 ≤ n → Nat.log2 n + 1 ≤ n
  | 0, h => by omega
  | n + 1, _ =>
      Nat.le_trans (succ_le_pow2 (Nat.log2 (n + 1))) (Nat.log2_self_le (Nat.succ_ne_zero n))

private theorem satWordBin_crossing_core (p : Program) (m L : Nat)
    (hm : 30 ≤ m) (hL1 : 1 ≤ L) (hLW : 8 * L ≤ 10 * m ^ 2) :
    ∃ a b : Word, a.length = m ∧ b.length = m ∧
      let x := encodeFormulaBin (echoBinCNF m (L + 1) a b)
      x.length ≤ 2 * m * (2 * Nat.log2 (m + 1) + 7) + 8 * L + 10 ∧
      evaluate p x ((8 * L) * (m / (2 * (Nat.log2 (p.length + 1) + 1)))) ≠ some (satWordBin x) := by
  let B := Nat.log2 (p.length + 1) + 1
  let W := 8 * L
  let F := W * (m / (2 * B))
  have hW1 : 1 ≤ W := by clear * - hL1; omega
  have hcard : 2 * W * (p.length + 1) ^ (F / W) < 2 ^ m := by
    apply BinaryCrossingLowerBound.crossing_card_lt_pow2 hm hLW
    dsimp only [F]; rw [Nat.mul_div_cancel_left _ hW1]
  let L₀ := (echoBinLeftWord m (List.replicate m false)).length
  have hL₀1 : 1 ≤ L₀ := by
    simp only [L₀, echoBinLeftWord, binClausesPref_append, List.length_append,
      spacerBinCNF_binClausesPref_len]
    omega
  have hlenL : ∀ a ∈ BinaryCrossingLowerBound.wordsOfLen m, (echoBinLeftWord m a).length = L₀ := by
    intro a ha
    have haL : a.length = m := (BinaryCrossingLowerBound.mem_wordsOfLen_iff m a).mp ha
    simp only [echoBinLeftWord, binClausesPref_append, List.length_append, L₀]
    have ht1 : (a.take m).length = (List.replicate m false).length := by simp [haL]
    have ht2 : ((List.replicate m false).take m).length = (List.replicate m false).length := by simp
    rw [assignBinAux_binClausesPref_len_eq 0 (a.take m) (List.replicate m false) ht1,
      assignBinAux_binClausesPref_len_eq 0 ((List.replicate m false).take m) (List.replicate m false) ht2]
  have hlenS : (echoBinSpacerWord L).length = W := spacerBinCNF_binClausesPref_len L
  have hnot := BinaryCrossingLowerBound.crossing_diagonal_refutation p m L₀ W F hL₀1 hW1
    (echoBinLeftWord m) (echoBinRightWord m) (echoBinSpacerWord L) hlenL hlenS hcard
  by_contra hAll
  apply hnot; intro a ha b hb
  have haL := (BinaryCrossingLowerBound.mem_wordsOfLen_iff m a).mp ha
  have hbL := (BinaryCrossingLowerBound.mem_wordsOfLen_iff m b).mp hb
  by_contra hNe
  refine hAll ⟨a, b, haL, hbL, ?_, ?_⟩
  · have hsp1 : spacerBinCNF (L + 1) = spacerBinCNF 1 ++ spacerBinCNF L := by
      simp [spacerBinCNF, List.cons_append]
    rw [encodeFormulaBin_eq_pref, echoBinCNF, hsp1]
    simp only [binClausesPref_append, List.length_append, spacerBinCNF_binClausesPref_len,
      List.length_cons, List.length_nil]
    have ha1 := assignBinAux_binClausesPref_len_le 0 (a.take m)
    have hb1 := assignBinAux_binClausesPref_len_le 0 (b.take m)
    have hta : (a.take m).length = m := by simp [haL]
    have htb : (b.take m).length = m := by simp [hbL]
    rw [hta, Nat.zero_add] at ha1
    rw [htb, Nat.zero_add] at hb1
    have h2m : m * (2 * Nat.log2 (m + 1) + 7) + m * (2 * Nat.log2 (m + 1) + 7) =
        2 * m * (2 * Nat.log2 (m + 1) + 7) := by ring
    clear * - ha1 hb1 h2m; omega
  · rw [← encodeFormulaBin_echoBinCNF] at hNe
    rw [satWordBin_echoBinCNF_eq haL hbL]
    exact hNe

/-- Unconditional near-quadratic single-tape crossing lower bound for `satWordBin`: every
`BinaryMachine` program `p` fails to decide `satWordBin` on at least one `echoBinCNF` instance of
bit-length `≤ 20 * m * (log₂ m + 2)` within `(8 * m * (log₂ m + 1)) * ⌊m / (2 * (log₂(|p| + 1) + 1))⌋`
steps (`Ω(N² / (log N)²)`). -/
theorem satWordBin_near_quadratic_lower_bound (p : Program) (m : Nat) (hm : 30 ≤ m) :
    ∃ a b : Word, a.length = m ∧ b.length = m ∧
      let x := encodeFormulaBin (echoBinCNF m (m * (Nat.log2 m + 1) + 1) a b)
      x.length ≤ 20 * m * (Nat.log2 m + 2) ∧
      evaluate p x (8 * m * (Nat.log2 m + 1) * (m / (2 * (Nat.log2 (p.length + 1) + 1)))) ≠
        some (satWordBin x) := by
  let L := m * (Nat.log2 m + 1)
  have hL1 : 1 ≤ L := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hLW : 8 * L ≤ 10 * m ^ 2 := by
    have hlog := natLog2_succ_le_self m (by omega)
    have hm_sq : m * (Nat.log2 m + 1) ≤ m * m := Nat.mul_le_mul_left m hlog
    rw [← Nat.pow_two] at hm_sq
    dsimp only [L]; omega
  obtain ⟨a, b, ha, hb, hxLen, hxNe⟩ := satWordBin_crossing_core p m L hm hL1 hLW
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · have hlog1 : Nat.log2 (m + 1) ≤ Nat.log2 m + 1 := by
      have hm2 : m + 1 ≤ 2 * m := by omega
      have hmono := log2_mono_le hm2
      have h2m : Nat.log2 (2 * m) = Nat.log2 m + 1 := Nat.log2_two_mul (by omega)
      omega
    have hmul : 2 * m * (2 * Nat.log2 (m + 1) + 7) + 8 * L + 10 ≤ 20 * m * (Nat.log2 m + 2) := by
      have h1 : 2 * m * (2 * Nat.log2 (m + 1) + 7) ≤ 2 * m * (2 * Nat.log2 m + 9) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 * m * (2 * Nat.log2 m + 9) = 4 * (m * Nat.log2 m) + 18 * m := by ring
      have h3 : 8 * (m * (Nat.log2 m + 1)) = 8 * (m * Nat.log2 m) + 8 * m := by ring
      have h4 : 20 * m * (Nat.log2 m + 2) = 20 * (m * Nat.log2 m) + 40 * m := by ring
      dsimp only [L]
      clear * - hm h1 h2 h3 h4; omega
    exact Nat.le_trans hxLen hmul
  · simpa only [L, Nat.mul_assoc] using hxNe

private theorem four_mul_le_pow2 : ∀ k : Nat, 4 ≤ k → 4 * k ≤ 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | k + 5, _ => by
      have ih := four_mul_le_pow2 (k + 4) (by omega)
      rw [Nat.pow_succ]; omega

/-- Direct `Ω(N^{3/2} / log |p|)` single-tape crossing lower bound analogue of
`BinaryCrossingLowerBound.satWord_three_halves_lower_bound` for `satWordBin`. -/
theorem satWordBin_three_halves_lower_bound (p : Program) (m : Nat) (hm : 30 ≤ m) :
    ∃ a b : Word, a.length = m ∧ b.length = m ∧
      let x := encodeFormulaBin (echoBinCNF m (m ^ 2 + 1) a b)
      x.length ≤ 10 * m ^ 2 ∧
      evaluate p x (8 * m ^ 2 * (m / (2 * (Nat.log2 (p.length + 1) + 1)))) ≠ some (satWordBin x) := by
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
  obtain ⟨a, b, ha, hb, hxLen, hxNe⟩ :=
    satWordBin_crossing_core p m (m ^ 2) hm hm2 (by omega)
  refine ⟨a, b, ha, hb, ?_, hxNe⟩
  have hlog : 4 * Nat.log2 (m + 1) ≤ m + 1 := by
    by_cases h16 : Nat.log2 (m + 1) < 4
    · omega
    · exact Nat.le_trans (four_mul_le_pow2 (Nat.log2 (m + 1)) (by omega))
        (Nat.log2_self_le (Nat.succ_ne_zero m))
  have hm4 : 4 * m * Nat.log2 (m + 1) ≤ m * (m + 1) := by
    calc
      4 * m * Nat.log2 (m + 1) = m * (4 * Nat.log2 (m + 1)) := by ring
      _ ≤ m * (m + 1) := Nat.mul_le_mul_left m hlog
  have hmul : 2 * m * (2 * Nat.log2 (m + 1) + 7) = 4 * m * Nat.log2 (m + 1) + 14 * m := by ring
  have hm_sq : m * (m + 1) = m ^ 2 + m := by rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_two]
  have h15 : 15 * m + 10 ≤ m ^ 2 := by
    have : 16 * m ≤ m ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right m (by omega)
    omega
  clear * - hxLen hm4 hmul hm_sq h15; omega

private theorem sq_le_pow2 : ∀ k : Nat, 4 ≤ k → k ^ 2 ≤ 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | k + 5, _ => by
      have ih := sq_le_pow2 (k + 4) (by omega)
      have hk : (k + 5) ^ 2 ≤ 2 * (k + 4) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; nlinarith
      have h2 : 2 * (k + 4) ^ 2 ≤ 2 ^ (k + 5) := by
        rw [Nat.pow_succ 2 (k + 4)]; omega
      exact Nat.le_trans hk h2

private theorem nlogn_lower_aux (B c k m xlen : Nat)
    (hB1 : 1 ≤ B) (hk : k = 32 * ((c + 1) * B) + 10) (hm : m = 2 ^ k)
    (hxLen : xlen ≤ 20 * m * (k + 2)) :
    c * (xlen + 1) * Nat.log2 (xlen + 2) ≤ 8 * m * (k + 1) * (m / (2 * B)) := by
  have hk10 : 10 ≤ k := by omega
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.pow_pos (by decide)
  have hk2_pow : k + 2 ≤ m := by
    rw [hm]
    have : k + 2 ≤ k ^ 2 := by rw [Nat.pow_two]; clear * - hk10; nlinarith
    exact Nat.le_trans this (sq_le_pow2 k (by omega))
  have hm_k2 : 2 ≤ m * (k + 2) := by
    have : 1 ≤ m * 1 := by omega
    have h1 : 1 * 2 ≤ m * (k + 2) := Nat.mul_le_mul hm1 (by omega)
    omega
  have hx1 : xlen + 1 ≤ 21 * m * (k + 2) := by
    have hmk : xlen + 1 ≤ 20 * (m * (k + 2)) + 1 := by
      rw [← Nat.mul_assoc]; exact Nat.add_le_add_right hxLen 1
    have : 20 * (m * (k + 2)) + 1 ≤ 21 * (m * (k + 2)) := by omega
    rw [Nat.mul_assoc 21]; exact Nat.le_trans hmk this
  have hx2 : xlen + 2 < 2 ^ (2 * k + 5) := by
    have h1 : xlen + 2 ≤ 21 * m * (k + 2) := by
      have hmk : xlen + 2 ≤ 20 * (m * (k + 2)) + 2 := by
        rw [← Nat.mul_assoc]; exact Nat.add_le_add_right hxLen 2
      have : 20 * (m * (k + 2)) + 2 ≤ 21 * (m * (k + 2)) := by omega
      rw [Nat.mul_assoc 21]; exact Nat.le_trans hmk this
    have h2 : 21 * m * (k + 2) < 32 * m * m := by
      have hlt : 21 * m * (k + 2) ≤ 21 * m * m := Nat.mul_le_mul_left (21 * m) hk2_pow
      have hpos : 0 < m * m := Nat.mul_pos hm1 hm1
      have hlt2 : 21 * (m * m) < 32 * (m * m) := by omega
      exact Nat.lt_of_le_of_lt hlt (by simpa only [Nat.mul_assoc] using hlt2)
    have hpow : 32 * m * m = 2 ^ (2 * k + 5) := by
      rw [hm, Nat.mul_assoc 32, ← Nat.pow_add, show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_add]
      congr 1; omega
    exact Nat.lt_of_le_of_lt h1 (hpow ▸ h2)
  have hlogx : Nat.log2 (xlen + 2) ≤ 2 * (k + 2) := by
    have hlt := BinaryCrossingLowerBound.log2_lt_of_lt_pow2 (by omega) hx2
    omega
  have hdiv : 11 * c * (k + 2) + 1 ≤ m / (2 * B) := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have hc_le : c * B ≤ (c + 1) * B := Nat.mul_le_mul_right B (Nat.le_succ c)
    have h1 : (11 * c * (k + 2) + 1) * (2 * B) ≤
        22 * ((c + 1) * B) * (k + 2) + 2 * ((c + 1) * B) := by
      rw [Nat.add_mul, show 11 * c * (k + 2) * (2 * B) = 22 * (c * B) * (k + 2) by ring]
      have ha1 := Nat.mul_le_mul_right (k + 2) (Nat.mul_le_mul_left 22 hc_le)
      have ha2 : 2 * B ≤ 2 * ((c + 1) * B) := by
        have : B ≤ (c + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos c)
        omega
      omega
    have h2 : 22 * ((c + 1) * B) * (k + 2) + 2 * ((c + 1) * B) ≤ k ^ 2 := by
      rw [hk, Nat.pow_two]; nlinarith
    exact Nat.le_trans h1 (Nat.le_trans h2 (hm ▸ sq_le_pow2 k (by omega)))
  have hle1 : c * (xlen + 1) * Nat.log2 (xlen + 2) ≤
      c * (21 * m * (k + 2)) * (2 * (k + 2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left c hx1) hlogx
  have hk_ratio : k + 2 ≤ 2 * (k + 1) := by omega
  have hle2 : c * (21 * m * (k + 2)) * (2 * (k + 2)) ≤ 84 * c * m * (k + 1) * (k + 2) := by
    have := Nat.mul_le_mul_left (42 * c * m * (k + 2)) hk_ratio
    calc
      c * (21 * m * (k + 2)) * (2 * (k + 2)) = 42 * c * m * (k + 2) * (k + 2) := by ring
      _ ≤ 42 * c * m * (k + 2) * (2 * (k + 1)) := this
      _ = 84 * c * m * (k + 1) * (k + 2) := by ring
  have hle3 : 84 * c * (k + 2) ≤ 8 * (m / (2 * B)) := by
    have h84 : 84 * (c * (k + 2)) ≤ 8 * (11 * (c * (k + 2)) + 1) := by omega
    have h84' : 84 * c * (k + 2) ≤ 8 * (11 * c * (k + 2) + 1) := by
      calc
        84 * c * (k + 2) = 84 * (c * (k + 2)) := by ring
        _ ≤ 8 * (11 * (c * (k + 2)) + 1) := h84
        _ = 8 * (11 * c * (k + 2) + 1) := by ring
    exact Nat.le_trans h84' (Nat.mul_le_mul_left 8 hdiv)
  have hle4 : 84 * c * m * (k + 1) * (k + 2) ≤ 8 * m * (k + 1) * (m / (2 * B)) := by
    have := Nat.mul_le_mul_left (m * (k + 1)) hle3
    calc
      84 * c * m * (k + 1) * (k + 2) = m * (k + 1) * (84 * c * (k + 2)) := by ring
      _ ≤ m * (k + 1) * (8 * (m / (2 * B))) := this
      _ = 8 * m * (k + 1) * (m / (2 * B)) := by ring
  exact Nat.le_trans hle1 (Nat.le_trans hle2 hle4)

/-- No clocked `BinaryMachine` program can decide `satWordBin` in `O(n log n)` time. -/
theorem not_nlogn_time_satWordBin :
    ¬∃ (p : Program) (c : Nat),
      ∀ x : Word, evaluate p x (c * (x.length + 1) * Nat.log2 (x.length + 2)) = some (satWordBin x) := by
  rintro ⟨p, c, hp⟩
  let B := Nat.log2 (p.length + 1) + 1
  let k := 32 * ((c + 1) * B) + 10
  let m := 2 ^ k
  have hk10 : 10 ≤ k := by omega
  have hm30 : 30 ≤ m :=
    Nat.le_trans (by decide : 30 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) hk10)
  obtain ⟨a, b, _, _, hxLen, hxNe⟩ := satWordBin_near_quadratic_lower_bound p m hm30
  set x := encodeFormulaBin (echoBinCNF m (m * (Nat.log2 m + 1) + 1) a b)
  have hlogm : Nat.log2 m = k := Nat.log2_two_pow
  rw [hlogm] at hxLen hxNe
  have hfuel : c * (x.length + 1) * Nat.log2 (x.length + 2) ≤
      8 * m * (k + 1) * (m / (2 * B)) :=
    nlogn_lower_aux B c k m x.length (Nat.succ_pos _) rfl rfl hxLen
  exact hxNe (evaluate_mono_fuel hfuel (hp x))

/-- No clocked `BinaryMachine` program can decide `satWordBin` in linear time. -/
theorem not_linear_time_satWordBin :
    ¬∃ (p : Program) (c : Nat),
      ∀ x : Word, evaluate p x (c * (x.length + 1) ^ 1) = some (satWordBin x) := by
  rintro ⟨p, c, hp⟩
  refine not_nlogn_time_satWordBin ⟨p, c, fun x => ?_⟩
  have hlog : 1 ≤ Nat.log2 (x.length + 2) :=
    Nat.le_trans (by decide : 1 ≤ Nat.log2 2) (log2_mono_le (by omega))
  have hfuel : c * (x.length + 1) ^ 1 ≤ c * (x.length + 1) * Nat.log2 (x.length + 2) := by
    have := Nat.mul_le_mul_left (c * (x.length + 1)) hlog
    simpa only [Nat.pow_one, Nat.mul_one] using this
  exact evaluate_mono_fuel hfuel (hp x)

/-- No clocked `BinaryMachine` program can decide `satWordBin` in constant time. -/
theorem not_constant_time_satWordBin :
    ¬∃ (p : Program) (c : Nat),
      ∀ x : Word, evaluate p x (c * (x.length + 1) ^ 0) = some (satWordBin x) := by
  rintro ⟨p, c, hp⟩
  refine not_linear_time_satWordBin ⟨p, c, fun x => ?_⟩
  have hfuel : c * (x.length + 1) ^ 0 ≤ c * (x.length + 1) ^ 1 :=
    Nat.mul_le_mul_left c (by simp)
  exact evaluate_mono_fuel hfuel (hp x)

/-! ## Section 4: Eight-Way Binary-SAT Barrier Equivalence -/

/-- Eight-way equivalence connecting binary-indexed CNF satisfiability (`¬ InP satWordBin`) to all
seven uniform-refutation and proof-theoretic characterizations of `P ≠ NP` established in
`PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`. -/
theorem eight_way_not_inP_binary_sat_equivalence :
    ((¬SATCertificate.InP satWordBin) ↔ (¬SATCertificate.InP SATCertificate.satWord)) ∧
    ((¬SATCertificate.InP SATCertificate.satWord) ↔
      (¬SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    ((¬SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
      PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
    (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
      ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
    (ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck) ↔
      ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
        PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
    ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
        PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ↔
      (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs))) ∧
    ((∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
      (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.UniformSATRefuter.hasLocalDefect w xs = true)) :=
  ⟨not_congr inP_satWordBin_iff_inP_satWord,
   GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence⟩








