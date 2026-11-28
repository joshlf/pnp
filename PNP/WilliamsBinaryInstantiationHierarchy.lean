/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.WilliamsBinaryInstantiationDiag

/-!
# Concrete Physical `BinaryMachine` Nondeterministic Time Hierarchy

This intermediate module builds the concrete physical `PNP.BinaryMachine` diagonal simulator
`diagProg` and proves the witness-separated nondeterministic time hierarchy theorem extending
`PNP.WilliamsBinaryInstantiationDiag`:

1. **Concrete Diagonal Parameter Computation (`Section 3D`):**
   - `diagComputeParamsBlock` and `diagComputeParamsBlock_exec` compute `(W, diagShift nb c, mPad)`
     onto left-tape registers `(r4, r5, r6)` in `O((v0.length + nb + 100)^3 + nb * W * (nb + W))`
     transitions.
2. **Non-Boundary & Boundary Universal Simulators (`Sections 3E–3F`):**
   - `diagBranch0Block` simulates `diagLang` on `diagA e c ≤ k < diagB e c` via `sbBoundedReadInput`
     and `paddedBaselineEvalBlock`.
   - `diagBranch1Block` decides the boundary complement `k = diagB e c` by exhaustively scanning all
     `y` of length `≤ diagWBound na c` in shortlex order via `loop2`, `prepFramedCallRight`, and
     `framedCallBlock ExternalInitializerCandidate.baselineProgram` without reading the witness tape.
3. **Complete Program `diagProg` & Concrete Hierarchies:**
   - `diagLang_in_bm_ntime_2pow` proves `diagLang ∈ InBM_NTIME (2^n)` with concrete program
     `diagProg`, yielding unconditional concrete `BinaryMachine` separations
     `bm_ntime_witness_hierarchy` and `bm_ntime_hierarchy` consumed by
     `PNP.WilliamsBinaryInstantiation` (standard Lean axioms; `Classical.choice` enters only via
     upstream `BinaryMachine.lookup`).
-/

namespace PNP.WilliamsBinaryInstantiation

open PNP.BinaryMachine
open PNP.BinaryBlock
open PNP.BinarySubroutineComposition
open PNP.ClockedSearch
open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.EasyWitnessWilliamsBridge
open PNP.WilliamsPolynomialMethod
open PNP.WilliamsACC0Bridge
open PNP.WilliamsTC0AndNonUniformBarrier

/-! ### Section 3D: Diagonal Parameter Computation & Concrete Universal Simulator -/

private theorem dl_binLen_le_nb_succ {z nb : Nat} (hnb : 10 ≤ nb) (hz : z ≤ 6 * (nb + 12)) :
    binLen z ≤ nb + 1 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [binLen]
  · have h2 : 2 ^ Nat.log2 z ≤ z := Nat.log2_self_le hz0
    have hp7 : Nat.log2 z ≤ nb := by
      by_contra hgt
      have hpow : 2 ^ nb < 2 ^ Nat.log2 z := Nat.pow_lt_pow_right (by decide) (by omega)
      have hlin2 : 10 * nb + 100 ≤ 2 ^ nb := by
        clear * - hnb
        induction nb, hnb using Nat.le_induction with
        | base => decide
        | succ m _ ihm => rw [Nat.pow_succ]; omega
      clear * - h2 hz hpow hlin2; omega
    simp only [binLen, hz0, ↓reduceIte]; clear * - hp7; omega

private theorem dl_binLen_le_half_nb {c nb : Nat} (hnb : 10 ≤ nb) (hcn : c ≤ nb) :
    binLen c ≤ nb / 2 + 2 := by
  by_cases hc0 : c = 0
  · subst hc0; simp only [binLen, ↓reduceIte]; clear * - hnb; omega
  · have h2 : 2 ^ Nat.log2 c ≤ c := Nat.log2_self_le hc0
    have hlog : Nat.log2 c ≤ nb / 2 + 1 := by
      by_contra hgt
      have hpow : 2 ^ (nb / 2 + 1) < 2 ^ Nat.log2 c := Nat.pow_lt_pow_right (by decide) (by omega)
      have hlin : nb < 2 ^ (nb / 2 + 1) := by
        have hlin5 : ∀ m, 5 ≤ m → 2 * m + 1 < 2 ^ (m + 1) := fun m hm => by
          clear * - hm
          induction m, hm using Nat.le_induction with
          | base => decide
          | succ r _ ihr => rw [Nat.pow_succ]; omega
        have := hlin5 (nb / 2) (by clear * - hnb; omega)
        clear * - this; omega
      clear * - h2 hcn hpow hlin; omega
    simp only [binLen, hc0, ↓reduceIte]; clear * - hlog; omega

private theorem dl_K_pow_bounds {K : Nat} (hK : 110 ≤ K) :
    K ≤ K ^ 2 ∧ K ^ 2 ≤ K ^ 3 ∧ K ≤ K ^ 3 := by
  have h12 : K ≤ K ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left K (by omega)
  have h23 : K ^ 2 ≤ K ^ 3 := by rw [Nat.pow_succ K 2]; exact Nat.le_mul_of_pos_right (K ^ 2) (by omega)
  exact ⟨h12, h23, le_trans h12 h23⟩

private def diagWExpBlock : LStackBlock 16 1 :=
  .seq (sbCopy r3 r8 r15) (.seq (sbDivConst 3 r8 r7)
    (.seq (sbBinLen r1 r8 r11 r12 r13 r15) (.seq (sbRevMove r8 r7) (sbPushUnary r7 3))))

private theorem diagWExpBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagWExpBlock) p base exits)
    (v0 : Word) (e c nb M : Nat) (hcn : c ≤ nb) (_hen : e ≤ nb) (hnb : 10 ≤ nb) (hM : 2 ≤ M)
    (R : List Symbol) :
    let wExp := nb / 3 + binLen c + 3
    let rg0 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate nb true)
      [] [] [] [] [] [] [] [] [] [] [] []
    let rgEnd := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate nb true)
      [] [] [] (List.replicate wExp true) [] [] [] [] [] [] [] []
    ∃ t ≤ 10 ^ 6 * (v0.length + nb + 100) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rg0 M R) t (exits 0, stLeftTape rgEnd M' R) := by
  intro wExp rg0 rgEnd
  let K := 100 + (v0.length + nb)
  have hK_sym : v0.length + nb + 100 = K := Nat.add_comm _ 100
  have hK : 110 ≤ K := by dsimp only [K]; omega
  have hblc : binLen c ≤ nb + 1 := dl_binLen_le_nb_succ hnb (by clear * - hcn; omega)
  let rg1 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate nb true)
    [] [] [] [] (List.replicate nb true) [] [] [] [] [] [] []
  let rg2 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate nb true)
    [] [] [] (List.replicate (nb / 3) true) [] [] [] [] [] [] [] []
  let rg3 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate nb true)
    [] [] [] (List.replicate (nb / 3) true) (List.replicate (binLen c) true) [] [] [] [] [] [] []
  let rg4 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate nb true)
    [] [] [] (List.replicate (binLen c + nb / 3) true) [] [] [] [] [] [] [] []
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1
  have hr3 := dlSeq_right hr2; have hr4 := dlSeq_right hr3
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopy_exec (by decide : r3 ≠ r8) (by decide : r3 ≠ r15)
    (by decide : r8 ≠ r15) (dlSeq_left hinst) rg0 rfl rfl M hM R
  have g0_3 : ∀ ha, rg0[r3.val]'ha = List.replicate nb true := fun _ => rfl
  have g0_8 : ∀ hb, rg0[r8.val]'hb = [] := fun _ => rfl
  have hc1 : ∀ ha hb, rg0.set r8.val (rg0[r3.val]'ha ++ rg0[r8.val]'hb) = rg1 := fun ha hb => by
    rw [g0_3 ha, g0_8 hb, List.append_nil]; rfl
  rw [hc1] at s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbDivConst_exec 3 (by decide) (by decide : r8 ≠ r7)
    (dlSeq_left hr1) rg1 rfl M₁ hM₁ R
  have g1_8 : ∀ ha, rg1[r8.val]'ha = List.replicate nb true := fun _ => rfl
  have g1_7 : ∀ hb, rg1[r7.val]'hb = [] := fun _ => rfl
  have hc2 : ∀ ha hb, (rg1.set r8.val []).set r7.val
      (List.replicate ((rg1[r8.val]'ha).length / 3) true ++ rg1[r7.val]'hb) = rg2 := fun ha hb => by
    rw [g1_8 ha, g1_7 hb, List.length_replicate, List.append_nil]; rfl
  rw [hc2] at s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbBinLen_exec (by decide : r1 ≠ r8) (by decide : r1 ≠ r11)
    (by decide : r1 ≠ r12) (by decide : r1 ≠ r13) (by decide : r1 ≠ r15) (by decide : r8 ≠ r11)
    (by decide : r8 ≠ r12) (by decide : r8 ≠ r13) (by decide : r8 ≠ r15) (by decide : r11 ≠ r12)
    (by decide : r11 ≠ r13) (by decide : r11 ≠ r15) (by decide : r12 ≠ r13) (by decide : r12 ≠ r15)
    (by decide : r13 ≠ r15) (dlSeq_left hr2) rg2 rfl rfl rfl rfl rfl rfl M₂ hM₂ R
  have g2_1 : ∀ ha, rg2[r1.val]'ha = List.replicate c true := fun _ => rfl
  have hc3 : ∀ ha, rg2.set r8.val (List.replicate (binLen (rg2[r1.val]'ha).length) true) = rg3 :=
    fun ha => by rw [g2_1 ha, List.length_replicate]; rfl
  rw [hc3] at s₃
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbRevMove_exec (by decide : r8 ≠ r7) (dlSeq_left hr3) rg3 rfl M₃ hM₃ R
  have g3_8 : ∀ ha, rg3[r8.val]'ha = List.replicate (binLen c) true := fun _ => rfl
  have g3_7 : ∀ hb, rg3[r7.val]'hb = List.replicate (nb / 3) true := fun _ => rfl
  have hc4 : ∀ ha hb, (rg3.set r8.val []).set r7.val
      ((rg3[r8.val]'ha).reverse ++ rg3[r7.val]'hb) = rg4 := fun ha hb => by
    rw [g3_8 ha, g3_7 hb, List.reverse_replicate, ← List.replicate_add]; rfl
  rw [hc4] at s₄
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := sbPushUnary_exec r7 3 hr4 rg4 rfl M₄ hM₄ R
  have g4_7 : ∀ ha, rg4[r7.val]'ha = List.replicate (binLen c + nb / 3) true := fun _ => rfl
  have hw_eq : 3 + (binLen c + nb / 3) = wExp := by dsimp only [wExp]; clear * -; omega
  have hc5 : ∀ ha, rg4.set r7.val (List.replicate 3 true ++ rg4[r7.val]'ha) = rgEnd := fun ha => by
    rw [g4_7 ha, ← List.replicate_add, hw_eq]; rfl
  rw [hc5] at s₅
  have hrt0 : regsTotalLen rg0 ≤ 4 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen; dsimp only [K]; omega
  have hrt1 : regsTotalLen rg1 ≤ 5 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen; dsimp only [K]; omega
  have hrt2 : regsTotalLen rg2 ≤ 5 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    have := Nat.div_le_self nb 3; clear * - hcn _hen this; dsimp only [K]; omega
  have hrt3 : regsTotalLen rg3 ≤ 6 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    have := Nat.div_le_self nb 3; clear * - hcn _hen hblc this; dsimp only [K]; omega
  have hrt4 : regsTotalLen rg4 ≤ 6 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    have := Nat.div_le_self nb 3; clear * - hcn _hen hblc this; dsimp only [K]; omega
  obtain ⟨hK12, hK23, hK13⟩ := dl_K_pow_bounds hK
  have hb1 : t₁ ≤ 5 * 10 ^ 3 * K ^ 2 := by
    rw [g0_3, List.length_replicate] at ht₁
    have hnbK : nb ≤ K := by dsimp only [K]; clear * -; omega
    clear * - ht₁ hrt0 hnbK hK; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 5 * 10 ^ 3 * K ^ 2 := by
    rw [g1_8, List.length_replicate] at ht₂
    have hdiv : nb / 3 + 1 ≤ K := by have := Nat.div_le_self nb 3; dsimp only [K]; clear * - this; omega
    clear * - ht₂ hrt1 hdiv hK; rw [Nat.pow_two]; nlinarith
  have hb3 : t₃ ≤ 9 * 10 ^ 5 * K ^ 3 := by
    rw [g2_1, List.length_replicate] at ht₃
    let T3 := regsTotalLen rg2 + 6 * c + 5
    have hT3 : T3 ≤ 12 * K := by dsimp only [T3, K] at hrt2 ⊢; clear * - hrt2 hcn; omega
    have hinner : 600 * (T3 * T3) + 800 * T3 * 16 + 1500 * T3 + 700 * 16 + 1200 ≤ 10 ^ 5 * K ^ 2 := by
      clear * - hT3 hK; rw [Nat.pow_two]; nlinarith
    have hc2K : c + 2 ≤ K := by dsimp only [K]; clear * - hcn; omega
    change t₃ ≤ (c + 2) * (600 * T3 * T3 + 800 * T3 * 16 + 1500 * T3 + 700 * 16 + 1200) at ht₃
    rw [Nat.mul_assoc 600 T3 T3] at ht₃
    clear * - ht₃ hinner hc2K; rw [Nat.pow_succ K 2]; nlinarith
  have hb4 : t₄ ≤ 10 ^ 4 * K ^ 2 := by
    rw [g3_8, List.length_replicate] at ht₄
    have hbcK : binLen c ≤ K := by clear * - hblc; dsimp only [K]; omega
    clear * - ht₄ hrt3 hbcK hK; rw [Nat.pow_two]; nlinarith
  have hb5 : t₅ ≤ 10 ^ 3 * K := by clear * - ht₅ hrt4 hK; omega
  rw [exits1_app] at s₁ s₂ s₃ s₄
  exact ⟨t₁ + t₂ + t₃ + t₄ + t₅, by rw [hK_sym]; clear * - hb1 hb2 hb3 hb4 hb5 hK13 hK23; omega,
    M₅, hM₅, execComp (execComp (execComp (execComp s₁ s₂) s₃) s₄) s₅⟩

private def diagShiftABlock : LStackBlock 16 1 :=
  .seq (sbCopy r3 r5 r15) (.seq (sbPushUnary r3 1) (.seq (sbBinLen r3 r8 r11 r12 r13 r15)
    (.seq (sbPushUnary r3 11) (.seq (sbMulTo 6 r3 r9)
      (.seq (sbBinLen r9 r10 r11 r12 r13 r15) (sbClear r9))))))

private theorem diagShiftABlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagShiftABlock) p base exits)
    (v0 : Word) (e c nb wExp M : Nat) (hcn : c ≤ nb) (_hen : e ≤ nb) (hnb : 10 ≤ nb)
    (hwExp : wExp ≤ nb + 10) (hM : 2 ≤ M) (R : List Symbol) :
    let rg0 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate nb true)
      [] [] [] (List.replicate wExp true) [] [] [] [] [] [] [] []
    let rgEnd := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
      [] (List.replicate nb true) [] (List.replicate wExp true) (List.replicate (binLen (nb + 1)) true)
      [] (List.replicate (binLen (6 * (nb + 12))) true) [] [] [] [] []
    ∃ t ≤ 11 * 10 ^ 6 * (v0.length + nb + 100) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rg0 M R) t (exits 0, stLeftTape rgEnd M' R) := by
  intro rg0 rgEnd
  let K := 100 + (v0.length + nb)
  have hK_sym : v0.length + nb + 100 = K := Nat.add_comm _ 100
  have hK : 110 ≤ K := by dsimp only [K]; omega
  have hbl1 : binLen (nb + 1) ≤ nb + 1 := dl_binLen_le_nb_succ hnb (by clear * -; omega)
  have hbl6 : binLen (6 * (nb + 12)) ≤ nb + 1 := dl_binLen_le_nb_succ hnb (le_refl _)
  let rg1 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate nb true)
    [] (List.replicate nb true) [] (List.replicate wExp true) [] [] [] [] [] [] [] []
  let rg2 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate (nb + 1) true)
    [] (List.replicate nb true) [] (List.replicate wExp true) [] [] [] [] [] [] [] []
  let rg3 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate (nb + 1) true)
    [] (List.replicate nb true) [] (List.replicate wExp true) (List.replicate (binLen (nb + 1)) true)
    [] [] [] [] [] [] []
  let rg4 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate (nb + 12) true)
    [] (List.replicate nb true) [] (List.replicate wExp true) (List.replicate (binLen (nb + 1)) true)
    [] [] [] [] [] [] []
  let rg5 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate nb true) [] (List.replicate wExp true) (List.replicate (binLen (nb + 1)) true)
    (List.replicate (6 * (nb + 12)) true) [] [] [] [] [] []
  let rg6 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate nb true) [] (List.replicate wExp true) (List.replicate (binLen (nb + 1)) true)
    (List.replicate (6 * (nb + 12)) true) (List.replicate (binLen (6 * (nb + 12))) true) [] [] [] [] []
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1; have hr3 := dlSeq_right hr2
  have hr4 := dlSeq_right hr3; have hr5 := dlSeq_right hr4; have hr6 := dlSeq_right hr5
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopy_exec (by decide : r3 ≠ r5) (by decide : r3 ≠ r15)
    (by decide : r5 ≠ r15) (dlSeq_left hinst) rg0 rfl rfl M hM R
  have g0_3 : ∀ ha, rg0[r3.val]'ha = List.replicate nb true := fun _ => rfl
  have g0_5 : ∀ hb, rg0[r5.val]'hb = [] := fun _ => rfl
  have hc1 : ∀ ha hb, rg0.set r5.val (rg0[r3.val]'ha ++ rg0[r5.val]'hb) = rg1 := fun ha hb => by
    rw [g0_3 ha, g0_5 hb, List.append_nil]; rfl
  rw [hc1] at s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbPushUnary_exec r3 1 (dlSeq_left hr1) rg1 rfl M₁ hM₁ R
  have g1_3 : ∀ ha, rg1[r3.val]'ha = List.replicate nb true := fun _ => rfl
  have hc2 : ∀ ha, rg1.set r3.val (List.replicate 1 true ++ rg1[r3.val]'ha) = rg2 := fun ha => by
    rw [g1_3 ha, ← List.replicate_add, show 1 + nb = nb + 1 by omega]; rfl
  rw [hc2] at s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbBinLen_exec (by decide : r3 ≠ r8) (by decide : r3 ≠ r11)
    (by decide : r3 ≠ r12) (by decide : r3 ≠ r13) (by decide : r3 ≠ r15) (by decide : r8 ≠ r11)
    (by decide : r8 ≠ r12) (by decide : r8 ≠ r13) (by decide : r8 ≠ r15) (by decide : r11 ≠ r12)
    (by decide : r11 ≠ r13) (by decide : r11 ≠ r15) (by decide : r12 ≠ r13) (by decide : r12 ≠ r15)
    (by decide : r13 ≠ r15) (dlSeq_left hr2) rg2 rfl rfl rfl rfl rfl rfl M₂ hM₂ R
  have g2_3 : ∀ ha, rg2[r3.val]'ha = List.replicate (nb + 1) true := fun _ => rfl
  have hc3 : ∀ ha, rg2.set r8.val (List.replicate (binLen (rg2[r3.val]'ha).length) true) = rg3 :=
    fun ha => by rw [g2_3 ha, List.length_replicate]; rfl
  rw [hc3] at s₃
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbPushUnary_exec r3 11 (dlSeq_left hr3) rg3 rfl M₃ hM₃ R
  have g3_3 : ∀ ha, rg3[r3.val]'ha = List.replicate (nb + 1) true := fun _ => rfl
  have hc4 : ∀ ha, rg3.set r3.val (List.replicate 11 true ++ rg3[r3.val]'ha) = rg4 := fun ha => by
    rw [g3_3 ha, ← List.replicate_add, show 11 + (nb + 1) = nb + 12 by omega]; rfl
  rw [hc4] at s₄
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := sbMulTo_exec 6 (by decide : r3 ≠ r9) (dlSeq_left hr4) rg4 rfl M₄ hM₄ R
  have g4_3 : ∀ ha, rg4[r3.val]'ha = List.replicate (nb + 12) true := fun _ => rfl
  have g4_9 : ∀ hb, rg4[r9.val]'hb = [] := fun _ => rfl
  have hc5 : ∀ ha hb, (rg4.set r3.val []).set r9.val
      (List.replicate (6 * (rg4[r3.val]'ha).length) true ++ rg4[r9.val]'hb) = rg5 := fun ha hb => by
    rw [g4_3 ha, g4_9 hb, List.length_replicate, List.append_nil]; rfl
  rw [hc5] at s₅
  obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := sbBinLen_exec (by decide : r9 ≠ r10) (by decide : r9 ≠ r11)
    (by decide : r9 ≠ r12) (by decide : r9 ≠ r13) (by decide : r9 ≠ r15) (by decide : r10 ≠ r11)
    (by decide : r10 ≠ r12) (by decide : r10 ≠ r13) (by decide : r10 ≠ r15) (by decide : r11 ≠ r12)
    (by decide : r11 ≠ r13) (by decide : r11 ≠ r15) (by decide : r12 ≠ r13) (by decide : r12 ≠ r15)
    (by decide : r13 ≠ r15) (dlSeq_left hr5) rg5 rfl rfl rfl rfl rfl rfl M₅ hM₅ R
  have g5_9 : ∀ ha, rg5[r9.val]'ha = List.replicate (6 * (nb + 12)) true := fun _ => rfl
  have hc6 : ∀ ha, rg5.set r10.val (List.replicate (binLen (rg5[r9.val]'ha).length) true) = rg6 :=
    fun ha => by rw [g5_9 ha, List.length_replicate]; rfl
  rw [hc6] at s₆
  obtain ⟨t₇, ht₇, M₇, hM₇, s₇⟩ := sbClear_exec r9 hr6 rg6 rfl M₆ hM₆ R
  have g6_9 : ∀ ha, rg6[r9.val]'ha = List.replicate (6 * (nb + 12)) true := fun _ => rfl
  have hc7 : rg6.set r9.val [] = rgEnd := rfl
  rw [hc7] at s₇
  have hrt0 : regsTotalLen rg0 ≤ 5 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp; dsimp only [K]; omega
  have hrt1 : regsTotalLen rg1 ≤ 6 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp; dsimp only [K]; omega
  have hrt2 : regsTotalLen rg2 ≤ 6 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp; dsimp only [K]; omega
  have hrt3 : regsTotalLen rg3 ≤ 7 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp hbl1; dsimp only [K]; omega
  have hrt4 : regsTotalLen rg4 ≤ 7 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp hbl1; dsimp only [K]; omega
  have hrt5 : regsTotalLen rg5 ≤ 12 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp hbl1; dsimp only [K]; omega
  have hrt6 : regsTotalLen rg6 ≤ 13 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp hbl1 hbl6; dsimp only [K]; omega
  obtain ⟨hK12, hK23, hK13⟩ := dl_K_pow_bounds hK
  have hb1 : t₁ ≤ 5 * 10 ^ 3 * K ^ 2 := by
    rw [g0_3, List.length_replicate] at ht₁
    have hnbK : nb ≤ K := by dsimp only [K]; clear * -; omega
    clear * - ht₁ hrt0 hnbK hK; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 10 ^ 3 * K := by clear * - ht₂ hrt1 hK; omega
  have hb3 : t₃ ≤ 9 * 10 ^ 5 * K ^ 3 := by
    rw [g2_3, List.length_replicate] at ht₃
    let T3 := regsTotalLen rg2 + 6 * (nb + 1) + 5
    have hT3 : T3 ≤ 13 * K := by dsimp only [T3, K] at hrt2 ⊢; clear * - hrt2; omega
    have hinner : 600 * (T3 * T3) + 800 * T3 * 16 + 1500 * T3 + 700 * 16 + 1200 ≤ 12 * 10 ^ 4 * K ^ 2 := by
      clear * - hT3 hK; rw [Nat.pow_two]; nlinarith
    have hnb3K : nb + 3 ≤ K := by dsimp only [K]; clear * -; omega
    change t₃ ≤ (nb + 3) * (600 * T3 * T3 + 800 * T3 * 16 + 1500 * T3 + 700 * 16 + 1200) at ht₃
    rw [Nat.mul_assoc 600 T3 T3] at ht₃
    clear * - ht₃ hinner hnb3K; rw [Nat.pow_succ K 2]; nlinarith
  have hb4 : t₄ ≤ 10 ^ 3 * K := by clear * - ht₄ hrt3 hK; omega
  have hb5 : t₅ ≤ 5 * 10 ^ 4 * K ^ 2 := by
    rw [g4_3, List.length_replicate] at ht₅
    have hnb12K : nb + 12 ≤ K := by dsimp only [K]; clear * -; omega
    clear * - ht₅ hrt4 hnb12K hK; rw [Nat.pow_two]; nlinarith
  have hb6 : t₆ ≤ 9 * 10 ^ 6 * K ^ 3 := by
    rw [g5_9, List.length_replicate] at ht₆
    let T6 := regsTotalLen rg5 + 6 * (6 * (nb + 12)) + 5
    have hT6 : T6 ≤ 48 * K := by dsimp only [T6, K] at hrt5 ⊢; clear * - hrt5; omega
    have hinner : 600 * (T6 * T6) + 800 * T6 * 16 + 1500 * T6 + 700 * 16 + 1200 ≤ 15 * 10 ^ 5 * K ^ 2 := by
      clear * - hT6 hK; rw [Nat.pow_two]; nlinarith
    have h6K : 6 * (nb + 12) + 2 ≤ 6 * K := by dsimp only [K]; clear * -; omega
    change t₆ ≤ (6 * (nb + 12) + 2) * (600 * T6 * T6 + 800 * T6 * 16 + 1500 * T6 + 700 * 16 + 1200) at ht₆
    rw [Nat.mul_assoc 600 T6 T6] at ht₆
    clear * - ht₆ hinner h6K; rw [Nat.pow_succ K 2]; nlinarith
  have hb7 : t₇ ≤ 5 * 10 ^ 4 * K ^ 2 := by
    rw [g6_9, List.length_replicate] at ht₇
    have h6K : 6 * (nb + 12) ≤ 6 * K := by dsimp only [K]; clear * -; omega
    clear * - ht₇ hrt6 h6K hK; rw [Nat.pow_two]; nlinarith
  rw [exits1_app] at s₁ s₂ s₃ s₄ s₅ s₆
  exact ⟨t₁ + t₂ + t₃ + t₄ + t₅ + t₆ + t₇,
    by rw [hK_sym]; clear * - hb1 hb2 hb3 hb4 hb5 hb6 hb7 hK13 hK23; omega, M₇, hM₇,
    execComp (execComp (execComp (execComp (execComp (execComp s₁ s₂) s₃) s₄) s₅) s₆) s₇⟩

private def diagShiftBBlock : LStackBlock 16 1 :=
  .seq (sbMulTo 14 r8 r9) (.seq (sbSubClamp r5 r9) (.seq (sbBinLen r1 r8 r11 r12 r13 r15)
    (.seq (sbRevMove r8 r5) (sbPushUnary r5 6))))

private theorem diagShiftBBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagShiftBBlock) p base exits)
    (v0 : Word) (e c nb wExp b6 M : Nat) (hcn : c ≤ nb) (_hen : e ≤ nb) (hnb : 10 ≤ nb)
    (hwExp : wExp ≤ nb + 10) (hb6 : b6 ≤ nb + 1) (hM : 2 ≤ M) (R : List Symbol) :
    let s := diagShift nb c
    let rg0 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
      [] (List.replicate nb true) [] (List.replicate wExp true) (List.replicate (binLen (nb + 1)) true)
      [] (List.replicate b6 true) [] [] [] [] []
    let rgEnd := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
      [] (List.replicate s true) [] (List.replicate wExp true) []
      [] (List.replicate b6 true) [] [] [] [] []
    ∃ t ≤ 2 * 10 ^ 6 * (v0.length + nb + 100) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rg0 M R) t (exits 0, stLeftTape rgEnd M' R) := by
  intro s rg0 rgEnd
  let K := 100 + (v0.length + nb)
  have hK_sym : v0.length + nb + 100 = K := Nat.add_comm _ 100
  have hK : 110 ≤ K := by dsimp only [K]; omega
  have hblc : binLen c ≤ nb + 1 := dl_binLen_le_nb_succ hnb (by clear * - hcn; omega)
  have hbl1 : binLen (nb + 1) ≤ nb + 1 := dl_binLen_le_nb_succ hnb (by clear * -; omega)
  let rg1 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate nb true) [] (List.replicate wExp true) []
    (List.replicate (14 * binLen (nb + 1)) true) (List.replicate b6 true) [] [] [] [] []
  let rg2 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate (nb - 14 * binLen (nb + 1)) true) [] (List.replicate wExp true) []
    [] (List.replicate b6 true) [] [] [] [] []
  let rg3 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate (nb - 14 * binLen (nb + 1)) true) [] (List.replicate wExp true)
    (List.replicate (binLen c) true) [] (List.replicate b6 true) [] [] [] [] []
  let rg4 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate (binLen c + (nb - 14 * binLen (nb + 1))) true) [] (List.replicate wExp true) []
    [] (List.replicate b6 true) [] [] [] [] []
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1
  have hr3 := dlSeq_right hr2; have hr4 := dlSeq_right hr3
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbMulTo_exec 14 (by decide : r8 ≠ r9) (dlSeq_left hinst) rg0 rfl M hM R
  have g0_8 : ∀ ha, rg0[r8.val]'ha = List.replicate (binLen (nb + 1)) true := fun _ => rfl
  have g0_9 : ∀ hb, rg0[r9.val]'hb = [] := fun _ => rfl
  have hc1 : ∀ ha hb, (rg0.set r8.val []).set r9.val
      (List.replicate (14 * (rg0[r8.val]'ha).length) true ++ rg0[r9.val]'hb) = rg1 := fun ha hb => by
    rw [g0_8 ha, g0_9 hb, List.length_replicate, List.append_nil]; rfl
  rw [hc1] at s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbSubClamp_exec (by decide : r5 ≠ r9) (dlSeq_left hr1) rg1 rfl M₁ hM₁ R
  have g1_5 : ∀ ha, rg1[r5.val]'ha = List.replicate nb true := fun _ => rfl
  have g1_9 : ∀ hb, rg1[r9.val]'hb = List.replicate (14 * binLen (nb + 1)) true := fun _ => rfl
  have hc2 : ∀ ha hb, (rg1.set r5.val ((rg1[r5.val]'ha).drop (rg1[r9.val]'hb).length)).set r9.val [] =
      rg2 := fun ha hb => by
    rw [g1_5 ha, g1_9 hb, List.length_replicate, dl_drop_replicate]; rfl
  rw [hc2] at s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbBinLen_exec (by decide : r1 ≠ r8) (by decide : r1 ≠ r11)
    (by decide : r1 ≠ r12) (by decide : r1 ≠ r13) (by decide : r1 ≠ r15) (by decide : r8 ≠ r11)
    (by decide : r8 ≠ r12) (by decide : r8 ≠ r13) (by decide : r8 ≠ r15) (by decide : r11 ≠ r12)
    (by decide : r11 ≠ r13) (by decide : r11 ≠ r15) (by decide : r12 ≠ r13) (by decide : r12 ≠ r15)
    (by decide : r13 ≠ r15) (dlSeq_left hr2) rg2 rfl rfl rfl rfl rfl rfl M₂ hM₂ R
  have g2_1 : ∀ ha, rg2[r1.val]'ha = List.replicate c true := fun _ => rfl
  have hc3 : ∀ ha, rg2.set r8.val (List.replicate (binLen (rg2[r1.val]'ha).length) true) = rg3 :=
    fun ha => by rw [g2_1 ha, List.length_replicate]; rfl
  rw [hc3] at s₃
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbRevMove_exec (by decide : r8 ≠ r5) (dlSeq_left hr3) rg3 rfl M₃ hM₃ R
  have g3_8 : ∀ ha, rg3[r8.val]'ha = List.replicate (binLen c) true := fun _ => rfl
  have g3_5 : ∀ hb, rg3[r5.val]'hb = List.replicate (nb - 14 * binLen (nb + 1)) true := fun _ => rfl
  have hc4 : ∀ ha hb, (rg3.set r8.val []).set r5.val
      ((rg3[r8.val]'ha).reverse ++ rg3[r5.val]'hb) = rg4 := fun ha hb => by
    rw [g3_8 ha, g3_5 hb, List.reverse_replicate, ← List.replicate_add]; rfl
  rw [hc4] at s₄
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := sbPushUnary_exec r5 6 hr4 rg4 rfl M₄ hM₄ R
  have g4_5 : ∀ ha, rg4[r5.val]'ha = List.replicate (binLen c + (nb - 14 * binLen (nb + 1))) true :=
    fun _ => rfl
  have hs_eq : 6 + (binLen c + (nb - 14 * binLen (nb + 1))) = s := by
    dsimp only [s, diagShift]; clear * -; omega
  have hc5 : ∀ ha, rg4.set r5.val (List.replicate 6 true ++ rg4[r5.val]'ha) = rgEnd := fun ha => by
    rw [g4_5 ha, ← List.replicate_add, hs_eq]; rfl
  rw [hc5] at s₅
  have h14_real : 14 * binLen (nb + 1) ≤ K := by
    have hpow4 : 14 * (Nat.log2 (nb + 1) + 1) ≤ nb + 100 := by
      by_cases hl : Nat.log2 (nb + 1) ≤ 6
      · clear * - hl; omega
      · have h2 : 2 ^ Nat.log2 (nb + 1) ≤ nb + 1 := Nat.log2_self_le (Nat.succ_ne_zero nb)
        have hlin : 14 * (Nat.log2 (nb + 1) + 1) ≤ 2 ^ Nat.log2 (nb + 1) := by
          have aux : ∀ l, 7 ≤ l → 14 * (l + 1) ≤ 2 ^ l := fun l hgl => by
            induction l, hgl using Nat.le_induction with
            | base => decide
            | succ m _ ihm => rw [Nat.pow_succ]; omega
          exact aux _ (by clear * - hl; omega)
        clear * - h2 hlin; omega
    simp only [binLen, Nat.succ_ne_zero, ↓reduceIte, K]; clear * - hpow4; omega
  have hrt0 : regsTotalLen rg0 ≤ 7 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp hbl1 hb6; dsimp only [K]; omega
  have hrt1 : regsTotalLen rg1 ≤ 8 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp h14_real hb6; dsimp only [K] at h14_real ⊢; omega
  have hrt2 : regsTotalLen rg2 ≤ 7 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp hb6; dsimp only [K]; omega
  have hrt3 : regsTotalLen rg3 ≤ 8 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp hblc hb6; dsimp only [K]; omega
  have hrt4 : regsTotalLen rg4 ≤ 8 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hwExp hblc hb6; dsimp only [K]; omega
  obtain ⟨hK12, hK23, hK13⟩ := dl_K_pow_bounds hK
  have hb1 : t₁ ≤ 5 * 10 ^ 4 * K ^ 2 := by
    rw [g0_8, List.length_replicate] at ht₁
    have hblK : binLen (nb + 1) ≤ K := by dsimp only [K]; clear * - hbl1; omega
    clear * - ht₁ hrt0 hblK hK; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 5 * 10 ^ 3 * K ^ 2 := by
    rw [g1_9, List.length_replicate] at ht₂
    clear * - ht₂ hrt1 h14_real hK; rw [Nat.pow_two]; nlinarith
  have hb3 : t₃ ≤ 9 * 10 ^ 5 * K ^ 3 := by
    rw [g2_1, List.length_replicate] at ht₃
    let T3 := regsTotalLen rg2 + 6 * c + 5
    have hT3 : T3 ≤ 14 * K := by dsimp only [T3, K] at hrt2 ⊢; clear * - hrt2 hcn; omega
    have hinner : 600 * (T3 * T3) + 800 * T3 * 16 + 1500 * T3 + 700 * 16 + 1200 ≤ 15 * 10 ^ 4 * K ^ 2 := by
      clear * - hT3 hK; rw [Nat.pow_two]; nlinarith
    have hc2K : c + 2 ≤ K := by dsimp only [K]; clear * - hcn; omega
    change t₃ ≤ (c + 2) * (600 * T3 * T3 + 800 * T3 * 16 + 1500 * T3 + 700 * 16 + 1200) at ht₃
    rw [Nat.mul_assoc 600 T3 T3] at ht₃
    clear * - ht₃ hinner hc2K; rw [Nat.pow_succ K 2]; nlinarith
  have hb4 : t₄ ≤ 10 ^ 4 * K ^ 2 := by
    rw [g3_8, List.length_replicate] at ht₄
    have hbcK : binLen c ≤ K := by dsimp only [K]; clear * - hblc; omega
    clear * - ht₄ hrt3 hbcK hK; rw [Nat.pow_two]; nlinarith
  have hb5 : t₅ ≤ 10 ^ 3 * K := by clear * - ht₅ hrt4 hK; omega
  rw [exits1_app] at s₁ s₂ s₃ s₄
  exact ⟨t₁ + t₂ + t₃ + t₄ + t₅, by rw [hK_sym]; clear * - hb1 hb2 hb3 hb4 hb5 hK13 hK23; omega,
    M₅, hM₅, execComp (execComp (execComp (execComp s₁ s₂) s₃) s₄) s₅⟩

private def diagK1Block : LStackBlock 16 1 :=
  .seq (sbCopy r7 r14 r15) (.seq (sbPushUnary r14 1) (.seq (sbMaxUnary r10 r14 r11 r12 r15)
    (.seq (sbMulTo 2 r14 r9) (sbPushUnary r9 12))))

private theorem diagK1Block_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagK1Block) p base exits)
    (v0 : Word) (e c s wExp nb M : Nat) (hcn : c ≤ nb) (_hen : e ≤ nb) (hsle : s ≤ 2 * nb + 10)
    (hwle : wExp ≤ nb + 10) (hnb : 10 ≤ nb) (hM : 2 ≤ M) (R : List Symbol) :
    let k1 := max (binLen (6 * (nb + 12))) (wExp + 1)
    let rg0 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
      [] (List.replicate s true) [] (List.replicate wExp true) []
      [] (List.replicate (binLen (6 * (nb + 12))) true) [] [] [] [] []
    let rgEnd := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
      [] (List.replicate s true) [] (List.replicate wExp true) []
      (List.replicate (2 * k1 + 12) true) [] [] [] [] [] []
    ∃ t ≤ 10 ^ 6 * (v0.length + nb + 100) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rg0 M R) t (exits 0, stLeftTape rgEnd M' R) := by
  intro k1 rg0 rgEnd
  let K := 100 + (v0.length + nb)
  have hK_sym : v0.length + nb + 100 = K := Nat.add_comm _ 100
  have hK : 110 ≤ K := by dsimp only [K]; omega
  have hbl6 : binLen (6 * (nb + 12)) ≤ nb + 1 := dl_binLen_le_nb_succ hnb (le_refl _)
  let rg1 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) [] (List.replicate wExp true) [] [] (List.replicate (binLen (6 * (nb + 12))) true)
    [] [] [] (List.replicate wExp true) []
  let rg2 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) [] (List.replicate wExp true) [] [] (List.replicate (binLen (6 * (nb + 12))) true)
    [] [] [] (List.replicate (wExp + 1) true) []
  let rg3 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) [] (List.replicate wExp true) [] [] []
    [] [] [] (List.replicate k1 true) []
  let rg4 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) [] (List.replicate wExp true) [] (List.replicate (2 * k1) true) []
    [] [] [] [] []
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1
  have hr3 := dlSeq_right hr2; have hr4 := dlSeq_right hr3
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopy_exec (by decide : r7 ≠ r14) (by decide : r7 ≠ r15)
    (by decide : r14 ≠ r15) (dlSeq_left hinst) rg0 rfl rfl M hM R
  have g0_7 : ∀ ha, rg0[r7.val]'ha = List.replicate wExp true := fun _ => rfl
  have g0_14 : ∀ hb, rg0[r14.val]'hb = [] := fun _ => rfl
  have hc1 : ∀ ha hb, rg0.set r14.val (rg0[r7.val]'ha ++ rg0[r14.val]'hb) = rg1 := fun ha hb => by
    rw [g0_7 ha, g0_14 hb, List.append_nil]; rfl
  rw [hc1] at s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbPushUnary_exec r14 1 (dlSeq_left hr1) rg1 rfl M₁ hM₁ R
  have g1_14 : ∀ ha, rg1[r14.val]'ha = List.replicate wExp true := fun _ => rfl
  have hc2 : ∀ ha, rg1.set r14.val (List.replicate 1 true ++ rg1[r14.val]'ha) = rg2 := fun ha => by
    rw [g1_14 ha, ← List.replicate_add, show 1 + wExp = wExp + 1 by omega]; rfl
  rw [hc2] at s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbMaxUnary_exec (by decide : r10 ≠ r14) (by decide : r10 ≠ r11)
    (by decide : r10 ≠ r15) (by decide : r14 ≠ r11) (by decide : r14 ≠ r12) (by decide : r14 ≠ r15)
    (by decide : r11 ≠ r12) (by decide : r11 ≠ r15) (by decide : r12 ≠ r15) (dlSeq_left hr2)
    rg2 rfl (binLen (6 * (nb + 12))) (wExp + 1) rfl rfl rfl rfl rfl M₂ hM₂ R
  have hc3 : (rg2.set r10.val []).set r14.val (List.replicate k1 true) = rg3 := rfl
  rw [hc3] at s₃
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbMulTo_exec 2 (by decide : r14 ≠ r9) (dlSeq_left hr3) rg3 rfl M₃ hM₃ R
  have g3_14 : ∀ ha, rg3[r14.val]'ha = List.replicate k1 true := fun _ => rfl
  have g3_9 : ∀ hb, rg3[r9.val]'hb = [] := fun _ => rfl
  have hc4 : ∀ ha hb, (rg3.set r14.val []).set r9.val
      (List.replicate (2 * (rg3[r14.val]'ha).length) true ++ rg3[r9.val]'hb) = rg4 := fun ha hb => by
    rw [g3_14 ha, g3_9 hb, List.length_replicate, List.append_nil]; rfl
  rw [hc4] at s₄
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := sbPushUnary_exec r9 12 hr4 rg4 rfl M₄ hM₄ R
  have g4_9 : ∀ ha, rg4[r9.val]'ha = List.replicate (2 * k1) true := fun _ => rfl
  have hc5 : ∀ ha, rg4.set r9.val (List.replicate 12 true ++ rg4[r9.val]'ha) = rgEnd := fun ha => by
    rw [g4_9 ha, ← List.replicate_add, show 12 + 2 * k1 = 2 * k1 + 12 by omega]; rfl
  rw [hc5] at s₅
  have hk1 : k1 ≤ K := by dsimp only [k1, K]; clear * - hbl6 hwle; omega
  have hrt0 : regsTotalLen rg0 ≤ 7 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hsle hwle hbl6; dsimp only [K]; omega
  have hrt1 : regsTotalLen rg1 ≤ 8 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hsle hwle hbl6; dsimp only [K]; omega
  have hrt2 : regsTotalLen rg2 ≤ 8 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hsle hwle hbl6; dsimp only [K]; omega
  have hrt3 : regsTotalLen rg3 ≤ 8 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hsle hwle hk1; dsimp only [K] at hk1 ⊢; omega
  have hrt4 : regsTotalLen rg4 ≤ 9 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn _hen hsle hwle hk1; dsimp only [K] at hk1 ⊢; omega
  obtain ⟨hK12, hK23, hK13⟩ := dl_K_pow_bounds hK
  have hb1 : t₁ ≤ 10 ^ 4 * K ^ 2 := by
    rw [g0_7, List.length_replicate] at ht₁
    have hwK : wExp ≤ K := by dsimp only [K]; clear * - hwle; omega
    clear * - ht₁ hrt0 hwK hK; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 10 ^ 3 * K := by clear * - ht₂ hrt1 hK; omega
  have hb3 : t₃ ≤ 10 ^ 5 * K ^ 2 := by
    let Tm := regsTotalLen rg2 + binLen (6 * (nb + 12)) + (wExp + 1)
    have hTm : Tm ≤ 10 * K := by dsimp only [Tm, K] at hrt2 ⊢; clear * - hrt2 hbl6 hwle; omega
    have hTmK : Tm + 2 ≤ 11 * K := by clear * - hTm hK; omega
    change t₃ ≤ (Tm + 2) * (190 * Tm + 330 * 16 + 500) at ht₃
    clear * - ht₃ hTm hTmK hK; rw [Nat.pow_two]; nlinarith
  have hb4 : t₄ ≤ 10 ^ 5 * K ^ 2 := by
    rw [g3_14, List.length_replicate] at ht₄
    clear * - ht₄ hrt3 hk1 hK; rw [Nat.pow_two]; nlinarith
  have hb5 : t₅ ≤ 10 ^ 3 * K := by clear * - ht₅ hrt4 hK; omega
  rw [exits1_app] at s₁ s₂ s₃ s₄
  exact ⟨t₁ + t₂ + t₃ + t₄ + t₅, by rw [hK_sym]; clear * - hb1 hb2 hb3 hb4 hb5 hK13 hK23; omega,
    M₅, hM₅, execComp (execComp (execComp (execComp s₁ s₂) s₃) s₄) s₅⟩

private def diagK2MPadBlock : LStackBlock 16 1 :=
  .seq (sbCopy r2 r10 r15) (.seq (sbCopy r5 r10 r15) (.seq (sbPushUnary r10 16)
    (.seq (sbBinLen r10 r14 r11 r12 r13 r15) (.seq (sbClear r10) (.seq (sbMulTo 4 r14 r6)
      (.seq (sbCopy r5 r6 r15) (.seq (sbPushUnary r6 15)
        (.seq (sbMaxUnary r9 r6 r11 r12 r15) (sbPushUnary r6 2)))))))))

private theorem diagK2MPadBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagK2MPadBlock) p base exits)
    (v0 : Word) (e c s wExp nb M : Nat) (hcn : c ≤ nb) (hen : e ≤ nb) (hsle : s ≤ 2 * nb + 10)
    (hwle : wExp ≤ nb + 10) (hnb : 10 ≤ nb) (hM : 2 ≤ M) (R : List Symbol) :
    let k1 := max (binLen (6 * (nb + 12))) (wExp + 1)
    let k2 := binLen (e + s + 16)
    let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
    let rg0 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
      [] (List.replicate s true) [] (List.replicate wExp true) []
      (List.replicate (2 * k1 + 12) true) [] [] [] [] [] []
    let rgEnd := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
      [] (List.replicate s true) (List.replicate mPad true) (List.replicate wExp true)
      [] [] [] [] [] [] [] []
    ∃ t ≤ 3 * 10 ^ 6 * (v0.length + nb + 100) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rg0 M R) t (exits 0, stLeftTape rgEnd M' R) := by
  intro k1 k2 mPad rg0 rgEnd
  let K := 100 + (v0.length + nb)
  have hK_sym : v0.length + nb + 100 = K := Nat.add_comm _ 100
  have hK : 110 ≤ K := by dsimp only [K]; omega
  have hbl6 : binLen (6 * (nb + 12)) ≤ nb + 1 := dl_binLen_le_nb_succ hnb (le_refl _)
  have hk1 : k1 ≤ nb + 11 := by dsimp only [k1]; clear * - hbl6 hwle; omega
  have hk2 : k2 ≤ nb + 1 := dl_binLen_le_nb_succ hnb (by clear * - hen hsle; omega)
  let rg1 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) [] (List.replicate wExp true) []
    (List.replicate (2 * k1 + 12) true) (List.replicate e true) [] [] [] [] []
  let rg2 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) [] (List.replicate wExp true) []
    (List.replicate (2 * k1 + 12) true) (List.replicate (s + e) true) [] [] [] [] []
  let rg3 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) [] (List.replicate wExp true) []
    (List.replicate (2 * k1 + 12) true) (List.replicate (e + s + 16) true) [] [] [] [] []
  let rg4 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) [] (List.replicate wExp true) []
    (List.replicate (2 * k1 + 12) true) (List.replicate (e + s + 16) true) [] [] [] (List.replicate k2 true) []
  let rg5 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) [] (List.replicate wExp true) []
    (List.replicate (2 * k1 + 12) true) [] [] [] [] (List.replicate k2 true) []
  let rg6 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) (List.replicate (4 * k2) true) (List.replicate wExp true) []
    (List.replicate (2 * k1 + 12) true) [] [] [] [] [] []
  let rg7 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) (List.replicate (s + 4 * k2) true) (List.replicate wExp true) []
    (List.replicate (2 * k1 + 12) true) [] [] [] [] [] []
  let rg8 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) (List.replicate (s + 4 * k2 + 15) true) (List.replicate wExp true) []
    (List.replicate (2 * k1 + 12) true) [] [] [] [] [] []
  let rg9 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) (List.replicate (max (2 * k1 + 12) (s + 4 * k2 + 15)) true)
    (List.replicate wExp true) [] [] [] [] [] [] [] []
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1; have hr3 := dlSeq_right hr2
  have hr4 := dlSeq_right hr3; have hr5 := dlSeq_right hr4; have hr6 := dlSeq_right hr5
  have hr7 := dlSeq_right hr6; have hr8 := dlSeq_right hr7; have hr9 := dlSeq_right hr8
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopy_exec (by decide : r2 ≠ r10) (by decide : r2 ≠ r15)
    (by decide : r10 ≠ r15) (dlSeq_left hinst) rg0 rfl rfl M hM R
  have g0_2 : ∀ ha, rg0[r2.val]'ha = List.replicate e true := fun _ => rfl
  have g0_10 : ∀ hb, rg0[r10.val]'hb = [] := fun _ => rfl
  have hc1 : ∀ ha hb, rg0.set r10.val (rg0[r2.val]'ha ++ rg0[r10.val]'hb) = rg1 := fun ha hb => by
    rw [g0_2 ha, g0_10 hb, List.append_nil]; rfl
  rw [hc1] at s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbCopy_exec (by decide : r5 ≠ r10) (by decide : r5 ≠ r15)
    (by decide : r10 ≠ r15) (dlSeq_left hr1) rg1 rfl rfl M₁ hM₁ R
  have g1_5 : ∀ ha, rg1[r5.val]'ha = List.replicate s true := fun _ => rfl
  have g1_10 : ∀ hb, rg1[r10.val]'hb = List.replicate e true := fun _ => rfl
  have hc2 : ∀ ha hb, rg1.set r10.val (rg1[r5.val]'ha ++ rg1[r10.val]'hb) = rg2 := fun ha hb => by
    rw [g1_5 ha, g1_10 hb, ← List.replicate_add]; rfl
  rw [hc2] at s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbPushUnary_exec r10 16 (dlSeq_left hr2) rg2 rfl M₂ hM₂ R
  have g2_10 : ∀ ha, rg2[r10.val]'ha = List.replicate (s + e) true := fun _ => rfl
  have hc3 : ∀ ha, rg2.set r10.val (List.replicate 16 true ++ rg2[r10.val]'ha) = rg3 := fun ha => by
    rw [g2_10 ha, ← List.replicate_add, show 16 + (s + e) = e + s + 16 by omega]; rfl
  rw [hc3] at s₃
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbBinLen_exec (by decide : r10 ≠ r14) (by decide : r10 ≠ r11)
    (by decide : r10 ≠ r12) (by decide : r10 ≠ r13) (by decide : r10 ≠ r15) (by decide : r14 ≠ r11)
    (by decide : r14 ≠ r12) (by decide : r14 ≠ r13) (by decide : r14 ≠ r15) (by decide : r11 ≠ r12)
    (by decide : r11 ≠ r13) (by decide : r11 ≠ r15) (by decide : r12 ≠ r13) (by decide : r12 ≠ r15)
    (by decide : r13 ≠ r15) (dlSeq_left hr3) rg3 rfl rfl rfl rfl rfl rfl M₃ hM₃ R
  have g3_10 : ∀ ha, rg3[r10.val]'ha = List.replicate (e + s + 16) true := fun _ => rfl
  have hc4 : ∀ ha, rg3.set r14.val (List.replicate (binLen (rg3[r10.val]'ha).length) true) = rg4 :=
    fun ha => by rw [g3_10 ha, List.length_replicate]; rfl
  rw [hc4] at s₄
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := sbClear_exec r10 (dlSeq_left hr4) rg4 rfl M₄ hM₄ R
  have g4_10 : ∀ ha, rg4[r10.val]'ha = List.replicate (e + s + 16) true := fun _ => rfl
  have hc5 : rg4.set r10.val [] = rg5 := rfl
  rw [hc5] at s₅
  obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := sbMulTo_exec 4 (by decide : r14 ≠ r6) (dlSeq_left hr5) rg5 rfl M₅ hM₅ R
  have g5_14 : ∀ ha, rg5[r14.val]'ha = List.replicate k2 true := fun _ => rfl
  have g5_6 : ∀ hb, rg5[r6.val]'hb = [] := fun _ => rfl
  have hc6 : ∀ ha hb, (rg5.set r14.val []).set r6.val
      (List.replicate (4 * (rg5[r14.val]'ha).length) true ++ rg5[r6.val]'hb) = rg6 := fun ha hb => by
    rw [g5_14 ha, g5_6 hb, List.length_replicate, List.append_nil]; rfl
  rw [hc6] at s₆
  obtain ⟨t₇, ht₇, M₇, hM₇, s₇⟩ := sbCopy_exec (by decide : r5 ≠ r6) (by decide : r5 ≠ r15)
    (by decide : r6 ≠ r15) (dlSeq_left hr6) rg6 rfl rfl M₆ hM₆ R
  have g6_5 : ∀ ha, rg6[r5.val]'ha = List.replicate s true := fun _ => rfl
  have g6_6 : ∀ hb, rg6[r6.val]'hb = List.replicate (4 * k2) true := fun _ => rfl
  have hc7 : ∀ ha hb, rg6.set r6.val (rg6[r5.val]'ha ++ rg6[r6.val]'hb) = rg7 := fun ha hb => by
    rw [g6_5 ha, g6_6 hb, ← List.replicate_add]; rfl
  rw [hc7] at s₇
  obtain ⟨t₈, ht₈, M₈, hM₈, s₈⟩ := sbPushUnary_exec r6 15 (dlSeq_left hr7) rg7 rfl M₇ hM₇ R
  have g7_6 : ∀ ha, rg7[r6.val]'ha = List.replicate (s + 4 * k2) true := fun _ => rfl
  have hc8 : ∀ ha, rg7.set r6.val (List.replicate 15 true ++ rg7[r6.val]'ha) = rg8 := fun ha => by
    rw [g7_6 ha, ← List.replicate_add, show 15 + (s + 4 * k2) = s + 4 * k2 + 15 by omega]; rfl
  rw [hc8] at s₈
  obtain ⟨t₉, ht₉, M₉, hM₉, s₉⟩ := sbMaxUnary_exec (by decide : r9 ≠ r6) (by decide : r9 ≠ r11)
    (by decide : r9 ≠ r15) (by decide : r6 ≠ r11) (by decide : r6 ≠ r12) (by decide : r6 ≠ r15)
    (by decide : r11 ≠ r12) (by decide : r11 ≠ r15) (by decide : r12 ≠ r15) (dlSeq_left hr8)
    rg8 rfl (2 * k1 + 12) (s + 4 * k2 + 15) rfl rfl rfl rfl rfl M₈ hM₈ R
  have hc9 : (rg8.set r9.val []).set r6.val (List.replicate (max (2 * k1 + 12) (s + 4 * k2 + 15)) true) = rg9 := rfl
  rw [hc9] at s₉
  obtain ⟨t₁₀, ht₁₀, M₁₀, hM₁₀, s₁₀⟩ := sbPushUnary_exec r6 2 hr9 rg9 rfl M₉ hM₉ R
  have g9_6 : ∀ ha, rg9[r6.val]'ha = List.replicate (max (2 * k1 + 12) (s + 4 * k2 + 15)) true :=
    fun _ => rfl
  have hc10 : ∀ ha, rg9.set r6.val (List.replicate 2 true ++ rg9[r6.val]'ha) = rgEnd := fun ha => by
    rw [g9_6 ha, ← List.replicate_add, show 2 + max (2 * k1 + 12) (s + 4 * k2 + 15) = mPad by
      dsimp only [mPad]; clear * -; omega]
    rfl
  rw [hc10] at s₁₀
  have hrt0 : regsTotalLen rg0 ≤ 8 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn hen hsle hwle hk1; dsimp only [K]; omega
  have hrt1 : regsTotalLen rg1 ≤ 9 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn hen hsle hwle hk1; dsimp only [K]; omega
  have hrt2 : regsTotalLen rg2 ≤ 12 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn hen hsle hwle hk1; dsimp only [K]; omega
  have hrt3 : regsTotalLen rg3 ≤ 12 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn hen hsle hwle hk1; dsimp only [K]; omega
  have hrt4 : regsTotalLen rg4 ≤ 13 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn hen hsle hwle hk1 hk2; dsimp only [K]; omega
  have hrt5 : regsTotalLen rg5 ≤ 10 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn hen hsle hwle hk1 hk2; dsimp only [K]; omega
  have hrt6 : regsTotalLen rg6 ≤ 13 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn hen hsle hwle hk1 hk2; dsimp only [K]; omega
  have hrt7 : regsTotalLen rg7 ≤ 15 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn hen hsle hwle hk1 hk2; dsimp only [K]; omega
  have hrt8 : regsTotalLen rg8 ≤ 15 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn hen hsle hwle hk1 hk2; dsimp only [K]; omega
  have hrt9 : regsTotalLen rg9 ≤ 13 * K := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hcn hen hsle hwle hk1 hk2; dsimp only [K]; omega
  obtain ⟨hK12, hK23, hK13⟩ := dl_K_pow_bounds hK
  have hb1 : t₁ ≤ 5 * 10 ^ 3 * K ^ 2 := by
    rw [g0_2, List.length_replicate] at ht₁
    have heK : e ≤ K := by dsimp only [K]; clear * - hen; omega
    clear * - ht₁ hrt0 heK hK; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 2 * 10 ^ 4 * K ^ 2 := by
    rw [g1_5, List.length_replicate] at ht₂
    have hsK : s ≤ 3 * K := by dsimp only [K]; clear * - hsle; omega
    clear * - ht₂ hrt1 hsK hK; rw [Nat.pow_two]; nlinarith
  have hb3 : t₃ ≤ 10 ^ 3 * K := by clear * - ht₃ hrt2 hK; omega
  have hb4 : t₄ ≤ 2 * 10 ^ 6 * K ^ 3 := by
    rw [g3_10, List.length_replicate] at ht₄
    let T4 := regsTotalLen rg3 + 6 * (e + s + 16) + 5
    have hT4 : T4 ≤ 31 * K := by dsimp only [T4, K] at hrt3 ⊢; clear * - hrt3 hen hsle; omega
    have hinner : 600 * (T4 * T4) + 800 * T4 * 16 + 1500 * T4 + 700 * 16 + 1200 ≤ 6 * 10 ^ 5 * K ^ 2 := by
      clear * - hT4 hK; rw [Nat.pow_two]; nlinarith
    have hesK : e + s + 18 ≤ 3 * K := by dsimp only [K]; clear * - hen hsle; omega
    change t₄ ≤ (e + s + 18) * (600 * T4 * T4 + 800 * T4 * 16 + 1500 * T4 + 700 * 16 + 1200) at ht₄
    rw [Nat.mul_assoc 600 T4 T4] at ht₄
    clear * - ht₄ hinner hesK; rw [Nat.pow_succ K 2]; nlinarith
  have hb5 : t₅ ≤ 10 ^ 4 * K ^ 2 := by
    rw [g4_10, List.length_replicate] at ht₅
    have hesK : e + s + 16 ≤ 3 * K := by dsimp only [K]; clear * - hen hsle; omega
    clear * - ht₅ hrt4 hesK hK; rw [Nat.pow_two]; nlinarith
  have hb6 : t₆ ≤ 10 ^ 4 * K ^ 2 := by
    rw [g5_14, List.length_replicate] at ht₆
    have hk2K : k2 ≤ K := by dsimp only [K]; clear * - hk2; omega
    clear * - ht₆ hrt5 hk2K hK; rw [Nat.pow_two]; nlinarith
  have hb7 : t₇ ≤ 10 ^ 4 * K ^ 2 := by
    rw [g6_5, List.length_replicate] at ht₇
    have hsK : s ≤ 3 * K := by dsimp only [K]; clear * - hsle; omega
    clear * - ht₇ hrt6 hsK hK; rw [Nat.pow_two]; nlinarith
  have hb8 : t₈ ≤ 2 * 10 ^ 3 * K := by clear * - ht₈ hrt7 hK; omega
  have hb9 : t₉ ≤ 2 * 10 ^ 5 * K ^ 2 := by
    let Tm := regsTotalLen rg8 + (2 * k1 + 12) + (s + 4 * k2 + 15)
    have hTm : Tm ≤ 24 * K := by dsimp only [Tm, K] at hrt8 ⊢; clear * - hrt8 hk1 hk2 hsle; omega
    have hTmK : Tm + 2 ≤ 25 * K := by clear * - hTm hK; omega
    change t₉ ≤ (Tm + 2) * (190 * Tm + 330 * 16 + 500) at ht₉
    clear * - ht₉ hTm hTmK hK; rw [Nat.pow_two]; nlinarith
  have hb10 : t₁₀ ≤ 10 ^ 3 * K := by clear * - ht₁₀ hrt9 hK; omega
  rw [exits1_app] at s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉
  exact ⟨t₁ + t₂ + t₃ + t₄ + t₅ + t₆ + t₇ + t₈ + t₉ + t₁₀,
    by rw [hK_sym]; clear * - hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hK13 hK23; omega,
    M₁₀, hM₁₀, execComp (execComp (execComp (execComp (execComp (execComp (execComp (execComp
      (execComp s₁ s₂) s₃) s₄) s₅) s₆) s₇) s₈) s₉) s₁₀⟩

/-- Computes `(diagWBound nb c, diagShift nb c, mPad)` into `(r4, r5, r6)` from `(c, e, nb)` in
`(r1, r2, r3)` while preserving `r0, r1, r2` and zeroing `r3, r7..r15`. -/
def diagComputeParamsBlock : LStackBlock 16 1 :=
  .seq diagWExpBlock (.seq diagShiftABlock (.seq diagShiftBBlock
    (.seq diagK1Block (.seq diagK2MPadBlock (sbUnaryPow2 r7 r4 r15)))))

/-- Execution and complexity theorem for `diagComputeParamsBlock`. -/
theorem diagComputeParamsBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagComputeParamsBlock) p base exits)
    (v0 : Word) (e c nb M : Nat) (hcn : c ≤ nb) (hen : e ≤ nb) (hnb : 10 ≤ nb) (hM : 2 ≤ M)
    (R : List Symbol) :
    let wExp := nb / 3 + binLen c + 3
    let W := diagWBound nb c
    let s := diagShift nb c
    let k1 := max (binLen (6 * (nb + 12))) (wExp + 1)
    let k2 := binLen (e + s + 16)
    let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
    let rg0 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) (List.replicate nb true)
      [] [] [] [] [] [] [] [] [] [] [] []
    let rgEnd := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
      (List.replicate W true) (List.replicate s true) (List.replicate mPad true)
      [] [] [] [] [] [] [] [] []
    ∃ t ≤ 2 * 10 ^ 7 * (v0.length + nb + 100) ^ 3 +
        3000 * (nb + 1) * W * (v0.length + nb + W + 100), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rg0 M R) t (exits 0, stLeftTape rgEnd M' R) := by
  intro wExp W s k1 k2 mPad rg0 rgEnd
  have hW_eq : W = 2 ^ wExp := rfl
  let K := 100 + (v0.length + nb)
  have hK_sym : v0.length + nb + 100 = K := Nat.add_comm _ 100
  have hblc : binLen c ≤ nb / 2 + 2 := dl_binLen_le_half_nb hnb hcn
  have hbl6 : binLen (6 * (nb + 12)) ≤ nb + 1 := dl_binLen_le_nb_succ hnb (le_refl _)
  have hwExp : wExp ≤ nb + 10 := by
    have h3 : nb / 3 ≤ nb := Nat.div_le_self _ _
    dsimp only [wExp]; clear * - hblc h3 hnb; omega
  have hsle : s ≤ 2 * nb + 10 := by dsimp only [s, diagShift]; clear * - hblc; omega
  have hk2 : k2 ≤ nb + 1 := dl_binLen_le_nb_succ hnb (by clear * - hen hsle; omega)
  have hk1 : k1 ≤ nb + 11 := by dsimp only [k1]; clear * - hbl6 hwExp; omega
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1; have hr3 := dlSeq_right hr2
  have hr4 := dlSeq_right hr3; have hr5 := dlSeq_right hr4
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := diagWExpBlock_exec (dlSeq_left hinst) v0 e c nb M hcn hen hnb hM R
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := diagShiftABlock_exec (dlSeq_left hr1) v0 e c nb wExp M₁ hcn hen hnb hwExp hM₁ R
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := diagShiftBBlock_exec (dlSeq_left hr2) v0 e c nb wExp (binLen (6 * (nb + 12))) M₂
    hcn hen hnb hwExp hbl6 hM₂ R
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := diagK1Block_exec (dlSeq_left hr3) v0 e c s wExp nb M₃ hcn hen hsle hwExp hnb hM₃ R
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := diagK2MPadBlock_exec (dlSeq_left hr4) v0 e c s wExp nb M₄
    hcn hen hsle hwExp hnb hM₄ R
  let rg5 := mkRegs16 v0 (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) (List.replicate mPad true) (List.replicate wExp true)
    [] [] [] [] [] [] [] []
  obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := sbUnaryPow2_exec (by decide : r7 ≠ r4) (by decide : r7 ≠ r15)
    (by decide : r4 ≠ r15) hr5 rg5 rfl rfl rfl M₅ hM₅ R
  have g5_7 : ∀ ha, rg5[r7.val]'ha = List.replicate wExp true := fun _ => rfl
  have hc6 : ∀ ha, (rg5.set r7.val []).set r4.val (List.replicate (2 ^ (rg5[r7.val]'ha).length) true) = rgEnd :=
    fun ha => by rw [g5_7 ha, List.length_replicate, ← hW_eq]; rfl
  rw [hc6] at s₆
  have hb₆ : t₆ ≤ 3000 * (nb + 1) * W * (v0.length + nb + W + 100) := by
    rw [g5_7, List.length_replicate, ← hW_eq] at ht₆
    let Tp := regsTotalLen rg5 + W
    have hmP : mPad ≤ 7 * nb + 50 := by dsimp only [mPad]; clear * - hk1 hk2 hsle; omega
    have hrt5 : regsTotalLen rg5 ≤ v0.length + 12 * nb + 70 := by
      rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
      clear * - hcn hen hsle hmP hwExp; omega
    let X := 100 + (v0.length + nb + W)
    have hX_sym : v0.length + nb + W + 100 = X := Nat.add_comm _ 100
    have hW1 : 1 ≤ W := by rw [hW_eq]; exact Nat.one_le_two_pow
    have hinner1 : 83 * Tp + 222 * 16 + 347 ≤ 1000 * X := by
      dsimp only [Tp, X]; clear * - hrt5 hW1; omega
    have hinner2 : 16 * Tp + 64 * 16 + 105 ≤ 200 * W * X := by
      have hlin : 16 * Tp + 64 * 16 + 105 ≤ 200 * X := by dsimp only [Tp, X]; clear * - hrt5; omega
      clear * - hlin hW1; nlinarith
    have hw_nb : wExp + 1 ≤ 2 * (nb + 1) := by clear * - hwExp hnb; omega
    have htail : 9 * Tp + 26 * 16 + 41 ≤ 600 * (nb + 1) * W * X := by
      have hlin : 9 * Tp + 26 * 16 + 41 ≤ 120 * X := by dsimp only [Tp, X]; clear * - hrt5 hnb; omega
      have hnbW : 1 ≤ (nb + 1) * W := Nat.mul_pos (Nat.succ_pos _) hW1
      clear * - hlin hnbW; nlinarith
    change t₆ ≤ (wExp + 1) * (W * (83 * Tp + 222 * 16 + 347) + (16 * Tp + 64 * 16 + 105)) +
      9 * Tp + 26 * 16 + 41 at ht₆
    have hm1 : W * (83 * Tp + 222 * 16 + 347) ≤ 1000 * W * X := by clear * - hinner1; nlinarith
    have hm2 : (wExp + 1) * (W * (83 * Tp + 222 * 16 + 347) + (16 * Tp + 64 * 16 + 105)) ≤
        2400 * (nb + 1) * W * X := by clear * - hm1 hinner2 hw_nb; nlinarith
    have hsum : 2400 * (nb + 1) * W * X + 600 * (nb + 1) * W * X = 3000 * (nb + 1) * W * X := by ring
    rw [hX_sym]; clear * - ht₆ hm2 htail hsum; omega
  rw [hK_sym] at ht₁ ht₂ ht₃ ht₄ ht₅
  rw [exits1_app] at s₁ s₂ s₃ s₄ s₅
  exact ⟨t₁ + t₂ + t₃ + t₄ + t₅ + t₆, by rw [hK_sym]; clear * - ht₁ ht₂ ht₃ ht₄ ht₅ hb₆; omega, M₆, hM₆,
    execComp (execComp (execComp (execComp (execComp s₁ s₂) s₃) s₄) s₅) s₆⟩

/-! ### Section 3E: Universal Branch Blocks, Diagonal Simulator, & Concrete Time Hierarchy -/

private theorem loop2_early_exec {p : Program} (body : Block 3) (hpos : 0 < (loop2 body).len)
    {base : Nat} {exits : Fin 2 → Nat} (_hinst : Installed (loop2 body) p base exits)
    (inv : Nat → TapeData → Prop) (post0 post1 : TapeData → Prop) (bound : Nat → Nat)
    (hstep : ∀ k t, inv (k + 1) t →
      (∃ st ≤ bound (k + 1) - bound k, ∃ t',
        Executes (step p) (base, t) st (base, t') ∧ inv k t' ∧ bound k ≤ bound (k + 1)) ∨
      (∃ st ≤ bound (k + 1), ∃ t', Executes (step p) (base, t) st (exits 0, t') ∧ post0 t') ∨
      (∃ st ≤ bound (k + 1), ∃ t', Executes (step p) (base, t) st (exits 1, t') ∧ post1 t'))
    (hstop : ∀ t, inv 0 t →
      (∃ st ≤ bound 0, ∃ t', Executes (step p) (base, t) st (exits 0, t') ∧ post0 t') ∨
      (∃ st ≤ bound 0, ∃ t', Executes (step p) (base, t) st (exits 1, t') ∧ post1 t')) :
    ∀ k t₀, inv k t₀ →
      (∃ total ≤ bound k, ∃ t_end,
        Executes (step p) (entry (loop2 body) base exits, t₀) total (exits 0, t_end) ∧ post0 t_end) ∨
      (∃ total ≤ bound k, ∃ t_end,
        Executes (step p) (entry (loop2 body) base exits, t₀) total (exits 1, t_end) ∧ post1 t_end) := by
  intro k
  induction k with
  | zero => intro t₀ ht₀; rw [entry_of_pos hpos]; exact hstop t₀ ht₀
  | succ k ih =>
      intro t₀ ht₀
      rcases hstep k t₀ ht₀ with ⟨st, hst, t₁, he₁, hinv₁, hmono⟩ | ⟨st, hst, t₁, he₁, hp⟩ |
          ⟨st, hst, t₁, he₁, hp⟩
      · rw [entry_of_pos hpos]
        rcases ih t₁ hinv₁ with ⟨rem, hrem, te, he₂, hp⟩ | ⟨rem, hrem, te, he₂, hp⟩
        · rw [entry_of_pos hpos] at he₂
          exact Or.inl ⟨st + rem, by clear * - hst hrem hmono; omega, te, execComp he₁ he₂, hp⟩
        · rw [entry_of_pos hpos] at he₂
          exact Or.inr ⟨st + rem, by clear * - hst hrem hmono; omega, te, execComp he₁ he₂, hp⟩
      · rw [entry_of_pos hpos]; exact Or.inl ⟨st, hst, t₁, he₁, hp⟩
      · rw [entry_of_pos hpos]; exact Or.inr ⟨st, hst, t₁, he₁, hp⟩

private def exits4 (e0 e1 e2 e3 : Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => e0 | ⟨1, _⟩ => e1 | ⟨2, _⟩ => e2 | ⟨_ + 3, _⟩ => e3

private def seq4Closed (B : Block 4) (C₀ C₁ C₂ C₃ : Block 0) : Block 0 :=
  ⟨B.len + C₀.len + C₁.len + C₂.len + C₃.len,
   fun base _ =>
     B.rows base (exits4 (base + B.len) (base + B.len + C₀.len)
       (base + B.len + C₀.len + C₁.len) (base + B.len + C₀.len + C₁.len + C₂.len)) ++
     C₀.rows (base + B.len) Fin.elim0 ++
     C₁.rows (base + B.len + C₀.len) Fin.elim0 ++
     C₂.rows (base + B.len + C₀.len + C₁.len) Fin.elim0 ++
     C₃.rows (base + B.len + C₀.len + C₁.len + C₂.len) Fin.elim0,
   fun _ _ => by simp only [List.length_append, B.rows_length, C₀.rows_length,
     C₁.rows_length, C₂.rows_length, C₃.rows_length, Nat.add_assoc]⟩

private theorem seq4Closed_parts {B : Block 4} {C₀ C₁ C₂ C₃ : Block 0} {p : Program} {base : Nat}
    (h : Installed (seq4Closed B C₀ C₁ C₂ C₃) p base (fun i => i.elim0))
    (hC0 : 0 < C₀.len) (hC1 : 0 < C₁.len) (hC2 : 0 < C₂.len) (hC3 : 0 < C₃.len) :
    Installed B p base (exits4 (base + B.len) (base + B.len + C₀.len)
      (base + B.len + C₀.len + C₁.len) (base + B.len + C₀.len + C₁.len + C₂.len)) ∧
    Installed C₀ p (base + B.len) (fun i => i.elim0) ∧
    Installed C₁ p (base + B.len + C₀.len) (fun i => i.elim0) ∧
    Installed C₂ p (base + B.len + C₀.len + C₁.len) (fun i => i.elim0) ∧
    Installed C₃ p (base + B.len + C₀.len + C₁.len + C₂.len) (fun i => i.elim0) := by
  obtain ⟨_, hb, hg⟩ := h
  change base + (B.len + C₀.len + C₁.len + C₂.len + C₃.len) ≤ p.length at hb
  have hb' : base + B.len + C₀.len + C₁.len + C₂.len + C₃.len ≤ p.length := by clear * - hb; omega
  let rows := B.rows base (exits4 (base + B.len) (base + B.len + C₀.len)
      (base + B.len + C₀.len + C₁.len) (base + B.len + C₀.len + C₁.len + C₂.len)) ++
    C₀.rows (base + B.len) Fin.elim0 ++
    C₁.rows (base + B.len + C₀.len) Fin.elim0 ++
    C₂.rows (base + B.len + C₀.len + C₁.len) Fin.elim0 ++
    C₃.rows (base + B.len + C₀.len + C₁.len + C₂.len) Fin.elim0
  have hrow : ∀ j < B.len + C₀.len + C₁.len + C₂.len + C₃.len, p[base + j]? = rows[j]? :=
    fun j hj => hg j hj
  have hB : Installed B p base (exits4 (base + B.len) (base + B.len + C₀.len)
      (base + B.len + C₀.len + C₁.len) (base + B.len + C₀.len + C₁.len + C₂.len)) :=
    ⟨fun i => by fin_cases i <;> dsimp only [exits4] <;> clear * - hb' hC0 hC1 hC2 hC3 <;> omega,
     by omega, fun j hj => by
      rw [hrow j (by omega)]; dsimp only [rows]
      simp only [List.append_assoc]
      exact List.getElem?_append_left (by rw [B.rows_length]; exact hj)⟩
  have hC0' : Installed C₀ p (base + B.len) (fun i => i.elim0) := ⟨fun i => i.elim0, by omega, fun j hj => by
    rw [Nat.add_assoc, hrow (B.len + j) (by omega)]; dsimp only [rows]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by rw [B.rows_length]; omega), B.rows_length,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [C₀.rows_length]; exact hj)]⟩
  have hC1' : Installed C₁ p (base + B.len + C₀.len) (fun i => i.elim0) := ⟨fun i => i.elim0, by omega, fun j hj => by
    rw [show base + B.len + C₀.len + j = base + (B.len + C₀.len + j) by omega,
      hrow (B.len + C₀.len + j) (by omega)]; dsimp only [rows]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right]
    · simp only [List.length_append, B.rows_length, C₀.rows_length,
        show B.len + C₀.len + j - (B.len + C₀.len) = j by omega]
      exact List.getElem?_append_left (by rw [C₁.rows_length]; exact hj)
    · simp only [List.length_append, B.rows_length, C₀.rows_length]; omega⟩
  have hC2' : Installed C₂ p (base + B.len + C₀.len + C₁.len) (fun i => i.elim0) :=
    ⟨fun i => i.elim0, by omega, fun j hj => by
      rw [show base + B.len + C₀.len + C₁.len + j = base + (B.len + C₀.len + C₁.len + j) by omega,
        hrow (B.len + C₀.len + C₁.len + j) (by omega)]; dsimp only [rows]
      rw [List.append_assoc, List.getElem?_append_right]
      · simp only [List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length,
          show B.len + C₀.len + C₁.len + j - (B.len + C₀.len + C₁.len) = j by omega]
        exact List.getElem?_append_left (by rw [C₂.rows_length]; exact hj)
      · simp only [List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length]; omega⟩
  have hC3' : Installed C₃ p (base + B.len + C₀.len + C₁.len + C₂.len) (fun i => i.elim0) :=
    ⟨fun i => i.elim0, hb', fun j _ => by
      rw [show base + B.len + C₀.len + C₁.len + C₂.len + j =
          base + (B.len + C₀.len + C₁.len + C₂.len + j) by omega,
        hrow (B.len + C₀.len + C₁.len + C₂.len + j) (by omega)]; dsimp only [rows]
      rw [List.getElem?_append_right]
      · simp only [List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length, C₂.rows_length,
          show B.len + C₀.len + C₁.len + C₂.len + j - (B.len + C₀.len + C₁.len + C₂.len) = j by omega]
      · simp only [List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length,
          C₂.rows_length]; omega⟩
  exact ⟨hB, hC0', hC1', hC2', hC3'⟩

private theorem dl_twentyFour_binLen {nb : Nat} (hnb : 514 ≤ nb) :
    24 * binLen (nb + 1) ≤ nb ∧ 10 ≤ binLen (nb + 1) := by
  have hpow9 : ∀ l, 9 ≤ l → 24 * (l + 1) ≤ 2 ^ l - 1 := fun l hl => by
    induction l, hl using Nat.le_induction with
    | base => decide
    | succ r _ ihr => rw [Nat.pow_succ]; omega
  have hlog : 9 ≤ Nat.log2 (nb + 1) := by
    by_contra hlt
    have hlt2 : nb + 1 < 2 ^ (Nat.log2 (nb + 1) + 1) := Nat.lt_log2_self
    have hpow : 2 ^ (Nat.log2 (nb + 1) + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
    clear * - hnb hlt2 hpow; omega
  have hself : 2 ^ Nat.log2 (nb + 1) ≤ nb + 1 := Nat.log2_self_le (Nat.succ_ne_zero nb)
  have h1 := hpow9 _ hlog
  simp only [binLen, Nat.succ_ne_zero, ↓reduceIte]
  clear * - hself h1 hlog; omega

private theorem dl_shift_le_nb {c nb : Nat} (hcn : c ≤ nb) (hnb : 514 ≤ nb) :
    diagShift nb c ≤ nb := by
  obtain ⟨h24, h10⟩ := dl_twentyFour_binLen hnb
  have hbc : binLen c ≤ binLen (nb + 1) := dl_binLen_le_mono (by omega)
  dsimp only [diagShift]; clear * - h24 h10 hbc; omega

private theorem dl_binLen_le_of_lt_two_pow {x d : Nat} (hd : 1 ≤ d) (hx : x < 2 ^ d) :
    binLen x ≤ d := by
  by_cases hx0 : x = 0
  · subst hx0; simp only [binLen, ↓reduceIte]; exact hd
  · have h2 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hx0
    have hpow : 2 ^ Nat.log2 x < 2 ^ d := lt_of_le_of_lt h2 hx
    have hlg : Nat.log2 x < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    simp only [binLen, hx0, ↓reduceIte]; clear * - hlg; omega

private theorem dl_poly_mul_W_le_two_pow {n nb c : Nat} (hn : 514 ≤ n) (hnb : 514 ≤ nb)
    (hnb_le : nb ≤ n + 1) (hcn : c ≤ nb) :
    2 * 10 ^ 7 * (2 * n + 200) ^ 3 +
      10 ^ 7 * (nb + 1) * (nb + diagWBound nb c + 200) ^ 2 ≤ 2 * 10 ^ 7 * 2 ^ n := by
  have h24_n : 24 * binLen (n + 1) ≤ n := (dl_twentyFour_binLen hn).1
  have h24_nb : 24 * binLen (nb + 1) ≤ nb := (dl_twentyFour_binLen hnb).1
  have hbc : binLen c ≤ binLen (nb + 1) := dl_binLen_le_mono (by omega)
  have hn_lt : n + 2 ≤ 2 ^ binLen (n + 1) := lt_two_pow_binLen (n + 1)
  have h2n_le : 2 * n + 200 ≤ 4 * 2 ^ binLen (n + 1) := by clear * - hn hn_lt; omega
  have hcube : (2 * n + 200) ^ 3 ≤ 64 * 2 ^ (3 * binLen (n + 1)) := by
    have hp := Nat.pow_le_pow_left h2n_le 3
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm _ 3] at hp
    exact hp
  have hn3_exp : 3 * binLen (n + 1) + 31 ≤ n := by clear * - hn h24_n; omega
  have hpoly : 2 * 10 ^ 7 * (2 * n + 200) ^ 3 ≤ 10 ^ 7 * 2 ^ n := by
    have h64 : 2 * 10 ^ 7 * 64 ≤ 2 ^ 31 := by decide
    have hm := Nat.mul_le_mul_left (2 * 10 ^ 7) hcube
    have hp1 : 2 * 10 ^ 7 * (64 * 2 ^ (3 * binLen (n + 1))) ≤ 2 ^ 31 * 2 ^ (3 * binLen (n + 1)) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h64
    rw [← Nat.pow_add, Nat.add_comm 31 _] at hp1
    exact le_trans hm (le_trans hp1 (le_trans (Nat.pow_le_pow_right (by decide) hn3_exp)
      (Nat.le_mul_of_pos_left _ (by decide))))
  have hwexp : nb / 3 + binLen c + 3 ≤ n / 3 + n / 24 + 5 := by clear * - hnb_le h24_nb hbc; omega
  have hW : diagWBound nb c ≤ 2 ^ (n / 3 + n / 24 + 5) := Nat.pow_le_pow_right (by decide) hwexp
  have hnb1_2 : nb + 1 ≤ 2 ^ binLen (n + 1) := by clear * - hnb_le hn_lt; omega
  have hnb_ub : nb + 200 ≤ 2 ^ (n / 3 + n / 24 + 5) := by
    have h2b : 2 ^ binLen (n + 1) ≤ 2 ^ (n / 24) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2_3 : 2 ^ (n / 24 + 2) ≤ 2 ^ (n / 3 + n / 24 + 5) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : nb + 200 ≤ 4 * 2 ^ binLen (n + 1) := by clear * - hn hnb_le hn_lt; omega
    have h2 : 4 * 2 ^ binLen (n + 1) ≤ 2 ^ (n / 24 + 2) := by
      rw [Nat.pow_add, show 2 ^ 2 = 4 by rfl, Nat.mul_comm _ 4]; exact Nat.mul_le_mul_left 4 h2b
    exact le_trans h1 (le_trans h2 h2_3)
  have hsumW : nb + diagWBound nb c + 200 ≤ 2 ^ (n / 3 + n / 24 + 6) := by
    rw [Nat.pow_succ 2 _]; clear * - hW hnb_ub; omega
  have hsqW : (nb + diagWBound nb c + 200) ^ 2 ≤ 2 ^ (2 * (n / 3 + n / 24 + 6)) := by
    have hp := Nat.pow_le_pow_left hsumW 2
    rwa [← Nat.pow_mul, Nat.mul_comm _ 2] at hp
  have hmW : 10 ^ 7 * (nb + 1) * (nb + diagWBound nb c + 200) ^ 2 ≤ 10 ^ 7 * 2 ^ n := by
    have hp : (nb + 1) * (nb + diagWBound nb c + 200) ^ 2 ≤ 2 ^ n := by
      have hm := Nat.mul_le_mul hnb1_2 hsqW
      rw [← Nat.pow_add] at hm
      have hexp : binLen (n + 1) + 2 * (n / 3 + n / 24 + 6) ≤ n := by clear * - hn h24_n; omega
      exact le_trans hm (Nat.pow_le_pow_right (by decide) hexp)
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp
  clear * - hpoly hmW; omega

private theorem dl_b0_eval_le_two_pow {e c n ylen : Nat} (hn : 514 ≤ n) (hen : e ≤ n + 1)
    (hcn : c ≤ n + 1) (hylen : ylen ≤ diagWBound (n + 1) c) :
    let nb := n + 1
    let wExp := nb / 3 + binLen c + 3
    let s := diagShift nb c
    let k1 := max (binLen (6 * (nb + 12))) (wExp + 1)
    let k2 := binLen (e + s + 16)
    let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
    (12 * mPad + 40) * 2 ^ mPad + 20 * (e + 2 * (2 * nb + ylen) + s + 8) + 150 ≤ 2 * 2 ^ n := by
  intro nb wExp s k1 k2 mPad
  have hnb : 515 ≤ nb := by dsimp only [nb]; clear * - hn; omega
  obtain ⟨h24, h10⟩ := dl_twentyFour_binLen (by clear * - hnb; omega : 514 ≤ nb)
  have hbc : binLen c ≤ binLen (nb + 1) := dl_binLen_le_mono (by omega)
  have hs_le : s ≤ nb := dl_shift_le_nb hcn (by clear * - hnb; omega)
  have hnb_lt : nb + 2 ≤ 2 ^ binLen (nb + 1) := lt_two_pow_binLen (nb + 1)
  have hk1a : binLen (6 * (nb + 12)) ≤ binLen (nb + 1) + 3 := by
    refine dl_binLen_le_of_lt_two_pow (by omega) ?_
    rw [Nat.pow_add, show 2 ^ 3 = 8 by rfl, Nat.mul_comm _ 8]; clear * - hnb hnb_lt; omega
  have hk2_le : k2 ≤ binLen (nb + 1) + 2 := by
    refine dl_binLen_le_of_lt_two_pow (by omega) ?_
    rw [Nat.pow_add, show 2 ^ 2 = 4 by rfl, Nat.mul_comm _ 4]; clear * - hnb hen hs_le hnb_lt; omega
  have hmPad_le : mPad + (binLen (nb + 1) + 4) ≤ n := by
    have hk1_ub : k1 ≤ nb / 3 + binLen (nb + 1) + 4 := by
      dsimp only [k1, wExp]; clear * - hk1a hbc; omega
    dsimp only [mPad, s, diagShift] at hk1_ub hk2_le h24 h10 hbc hnb ⊢
    clear * - hk1_ub hk2_le h24 h10 hbc hnb; omega
  have hmPad_nb : mPad ≤ nb := by clear * - hmPad_le; dsimp only [nb]; omega
  have hm12_le : 12 * mPad + 40 ≤ 2 ^ (binLen (nb + 1) + 4) := by
    rw [Nat.pow_add, show 2 ^ 4 = 16 by rfl, Nat.mul_comm _ 16]; clear * - hmPad_nb hnb_lt; omega
  have heval1 : (12 * mPad + 40) * 2 ^ mPad ≤ 2 ^ n := by
    have hm := Nat.mul_le_mul_right (2 ^ mPad) hm12_le
    rw [← Nat.pow_add, Nat.add_comm _ mPad] at hm
    exact le_trans hm (Nat.pow_le_pow_right (by decide) hmPad_le)
  have henc_le : 20 * (e + 2 * (2 * nb + ylen) + s + 8) + 150 ≤ 2 ^ n := by
    have hwexp : nb / 3 + binLen c + 3 ≤ n / 3 + n / 24 + 5 := by clear * - h24 hbc; dsimp only [nb]; omega
    have hW : diagWBound nb c ≤ 2 ^ (n / 3 + n / 24 + 5) := Nat.pow_le_pow_right (by decide) hwexp
    have hnb_2 : 20 * (6 * nb + 200) ≤ 2 ^ 11 * 2 ^ binLen (nb + 1) := by
      have h211 : 2 ^ 11 = 2048 := by decide
      clear * - hnb_lt h211; omega
    have hb1 : 2 ^ (11 + binLen (nb + 1)) ≤ 2 ^ (n - 1) := by
      refine Nat.pow_le_pow_right (by decide) ?_
      clear * - h24 hnb; dsimp only [nb] at *; omega
    have hb2 : 40 * 2 ^ (n / 3 + n / 24 + 5) ≤ 2 ^ (n - 1) := by
      have h40 : 40 ≤ 2 ^ 6 := by decide
      have hp := Nat.mul_le_mul_right (2 ^ (n / 3 + n / 24 + 5)) h40
      rw [← Nat.pow_add] at hp
      refine le_trans hp (Nat.pow_le_pow_right (by decide) ?_)
      clear * - hn; omega
    have hs1 : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
      have hn1 : n = (n - 1) + 1 := by clear * - hn; omega
      conv_rhs => rw [hn1, Nat.pow_succ, Nat.mul_two]
    rw [← Nat.pow_add] at hnb_2
    have htot1 := le_trans hnb_2 hb1
    have htot2 : 40 * ylen ≤ 2 ^ (n - 1) :=
      le_trans (Nat.mul_le_mul_left 40 hylen) (le_trans (Nat.mul_le_mul_left 40 hW) hb2)
    clear * - htot1 htot2 hs1 hen hs_le; omega
  clear * - heval1 henc_le; omega

private theorem dl_mark_encodeDelimX (w : Word) :
    (encodeDelimX w).flatMap (fun b => [some b, some false]) =
      w.flatMap (fun b => [some true, some false, some b, some false]) ++
        [some false, some false, some false, some false] := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
      simp only [encodeDelimX, List.flatMap_cons, ih, List.cons_append, List.nil_append]

private theorem dl_truePair_encodeDelimX (w : Word) :
    (encodeDelimX w).flatMap (fun b => [some true, some b]) =
      w.flatMap (fun b => [some true, some true, some true, some b]) ++
        [some true, some false, some true, some false] := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
      simp only [encodeDelimX, List.flatMap_cons, ih, List.cons_append, List.nil_append]

private theorem dl_regsTotalLen_set_le (regs : List Word) (i : Nat) (w : Word) :
    regsTotalLen (regs.set i w) ≤ regsTotalLen regs + w.length := by
  induction regs generalizing i with
  | nil => simp [regsTotalLen]
  | cons r rs ih =>
      cases i with
      | zero => simp [List.set, regsTotalLen]; omega
      | succ i => have := ih i; simp only [List.set_cons_succ, regsTotalLen]; omega

private theorem dl_getElem_length_le_regsTotalLen (regs : List Word) {i : Nat} (hi : i < regs.length) :
    regs[i].length ≤ regsTotalLen regs := by
  induction regs generalizing i with
  | nil => cases hi
  | cons r rs ih =>
      cases i with
      | zero => simp [regsTotalLen]
      | succ i =>
          have hi' : i < rs.length := Nat.lt_of_succ_lt_succ hi
          have := ih hi'
          simp only [List.getElem_cons_succ, regsTotalLen]; omega

private def diagPrepNbDst (rDst : Fin 16) : LStackBlock 16 1 :=
  .seq (sbCopy r0 rDst r15) (.seq (sbCopy r1 rDst r15) (.seq (sbCopy r2 rDst r15) (sbPushUnary rDst 2)))

private theorem diagPrepNbDst_exec {rDst : Fin 16} (h0 : r0 ≠ rDst) (h1 : r1 ≠ rDst) (h2 : r2 ≠ rDst)
    (h15 : rDst ≠ r15) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (diagPrepNbDst rDst)) p base exits)
    (rg0 : List Word) (hlen : rg0.length = 16) (k' e c M : Nat)
    (hr0 : rg0[r0.val]'(dl_rlt hlen r0) = List.replicate k' true)
    (hr1 : rg0[r1.val]'(dl_rlt hlen r1) = List.replicate c true)
    (hr2 : rg0[r2.val]'(dl_rlt hlen r2) = List.replicate e true)
    (hrD : rg0[rDst.val]'(dl_rlt hlen rDst) = [])
    (hr15 : rg0[r15.val]'(dl_rlt hlen r15) = [])
    (hM : 2 ≤ M) (R : List Symbol) :
    let nb := e + c + k' + 2
    let T := regsTotalLen rg0 + nb
    ∃ t ≤ 10 ^ 3 * (T + 10) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rg0 M R) t
        (exits 0, stLeftTape (rg0.set rDst.val (List.replicate nb true)) M' R) := by
  intro nb T
  have h15_0 : r0 ≠ r15 := by decide
  have h15_1 : r1 ≠ r15 := by decide
  have h15_2 : r2 ≠ r15 := by decide
  have hr_1 := dlSeq_right hinst; have hr_2 := dlSeq_right hr_1; have hr_3 := dlSeq_right hr_2
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopy_exec h0 h15_0 h15 (dlSeq_left hinst) rg0 hlen hr15 M hM R
  let rg1 := rg0.set rDst.val (List.replicate k' true)
  have hrg1 : rg0.set rDst.val (rg0[r0.val]'(dl_rlt hlen r0) ++ rg0[rDst.val]'(dl_rlt hlen rDst)) = rg1 := by
    rw [hr0, hrD, List.append_nil]
  rw [hrg1] at s₁
  have hlen1 : rg1.length = 16 := by simp [rg1, hlen]
  have hn0D : r0.val ≠ rDst.val := fun h => h0 (Fin.ext h)
  have hn1D : r1.val ≠ rDst.val := fun h => h1 (Fin.ext h)
  have hn2D : r2.val ≠ rDst.val := fun h => h2 (Fin.ext h)
  have hn15D : r15.val ≠ rDst.val := fun h => h15.symm (Fin.ext h)
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbCopy_exec h1 h15_1 h15 (dlSeq_left hr_1) rg1 hlen1
    (by simp only [rg1, List.getElem_set_of_ne hn15D.symm, hr15]) M₁ hM₁ R
  let rg2 := rg0.set rDst.val (List.replicate (c + k') true)
  have hrg2 : rg1.set rDst.val (rg1[r1.val]'(dl_rlt hlen1 r1) ++ rg1[rDst.val]'(dl_rlt hlen1 rDst)) = rg2 := by
    simp only [rg1, List.getElem_set_of_ne hn1D.symm, List.getElem_set_self, List.set_set]
    rw [hr1, ← List.replicate_add]
  rw [hrg2] at s₂
  have hlen2 : rg2.length = 16 := by simp [rg2, hlen]
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbCopy_exec h2 h15_2 h15 (dlSeq_left hr_2) rg2 hlen2
    (by simp only [rg2, List.getElem_set_of_ne hn15D.symm, hr15]) M₂ hM₂ R
  let rg3 := rg0.set rDst.val (List.replicate (e + c + k') true)
  have hrg3 : rg2.set rDst.val (rg2[r2.val]'(dl_rlt hlen2 r2) ++ rg2[rDst.val]'(dl_rlt hlen2 rDst)) = rg3 := by
    simp only [rg2, List.getElem_set_of_ne hn2D.symm, List.getElem_set_self, List.set_set]
    rw [hr2, ← List.replicate_add, ← Nat.add_assoc]
  rw [hrg3] at s₃
  have hlen3 : rg3.length = 16 := by simp [rg3, hlen]
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbPushUnary_exec rDst 2 hr_3 rg3 hlen3 M₃ hM₃ R
  have hrg4 : rg3.set rDst.val (List.replicate 2 true ++ rg3[rDst.val]'(dl_rlt hlen3 rDst)) =
      rg0.set rDst.val (List.replicate nb true) := by
    simp only [rg3, List.getElem_set_self, List.set_set, ← List.replicate_add,
      show 2 + (e + c + k') = nb by dsimp only [nb]; omega]
  rw [hrg4] at s₄
  have hrt0 : regsTotalLen rg0 ≤ T := by dsimp only [T]; omega
  have hrt1 : regsTotalLen rg1 ≤ T := by
    have := dl_regsTotalLen_set_le rg0 rDst.val (List.replicate k' true)
    simp only [List.length_replicate] at this
    dsimp only [rg1, T, nb] at hrt0 ⊢; clear * - this hrt0; omega
  have hrt2 : regsTotalLen rg2 ≤ T := by
    have := dl_regsTotalLen_set_le rg0 rDst.val (List.replicate (c + k') true)
    simp only [List.length_replicate] at this
    dsimp only [rg2, T, nb] at hrt0 ⊢; clear * - this hrt0; omega
  have hrt3 : regsTotalLen rg3 ≤ T := by
    have := dl_regsTotalLen_set_le rg0 rDst.val (List.replicate (e + c + k') true)
    simp only [List.length_replicate] at this
    dsimp only [rg3, T, nb] at hrt0 ⊢; clear * - this hrt0; omega
  have hk_le : k' ≤ T := by
    have := dl_getElem_length_le_regsTotalLen rg0 (dl_rlt hlen r0)
    rw [hr0, List.length_replicate] at this; dsimp only [T]; clear * - this; omega
  have hc_le : c ≤ T := by
    have := dl_getElem_length_le_regsTotalLen rg0 (dl_rlt hlen r1)
    rw [hr1, List.length_replicate] at this; dsimp only [T]; clear * - this; omega
  have he_le : e ≤ T := by
    have := dl_getElem_length_le_regsTotalLen rg0 (dl_rlt hlen r2)
    rw [hr2, List.length_replicate] at this; dsimp only [T]; clear * - this; omega
  have hK12 : T + 10 ≤ (T + 10) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hb1 : t₁ ≤ 300 * (T + 10) ^ 2 := by
    rw [hr0, List.length_replicate] at ht₁
    clear * - ht₁ hrt0 hk_le; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 300 * (T + 10) ^ 2 := by
    have hr1' : rg1[r1.val]'(dl_rlt hlen1 r1) = List.replicate c true := by
      simp only [rg1, List.getElem_set_of_ne hn1D.symm, hr1]
    rw [hr1', List.length_replicate] at ht₂
    clear * - ht₂ hrt1 hc_le; rw [Nat.pow_two]; nlinarith
  have hb3 : t₃ ≤ 300 * (T + 10) ^ 2 := by
    have hr2' : rg2[r2.val]'(dl_rlt hlen2 r2) = List.replicate e true := by
      simp only [rg2, List.getElem_set_of_ne hn2D.symm, hr2]
    rw [hr2', List.length_replicate] at ht₃
    clear * - ht₃ hrt2 he_le; rw [Nat.pow_two]; nlinarith
  have hb4 : t₄ ≤ 100 * (T + 10) := by clear * - ht₄ hrt3; omega
  rw [exits1_app] at s₁ s₂ s₃
  exact ⟨t₁ + t₂ + t₃ + t₄, by clear * - hb1 hb2 hb3 hb4 hK12; omega, M₄, hM₄,
    execComp (execComp (execComp s₁ s₂) s₃) s₄⟩

private def diagPushPair (b : Bool) : LStackBlock 16 1 :=
  .seq (.pushRight false) (.pushRight b)

private theorem diagPushPair_exec (b : Bool) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (diagPushPair b)) p base exits)
    (regs : List Word) (hlen : regs.length = 16) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 14 * regsTotalLen regs + 600, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' ([some b, some false] ++ R)) := by
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := lstack_pushRight_exec (k := 16) false (dlSeq_left hinst) regs hlen M hM R
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ :=
    lstack_pushRight_exec (k := 16) b (dlSeq_right hinst) regs hlen M₁ hM₁ (some false :: R)
  rw [exits1_app] at s₁
  exact ⟨t₁ + t₂, by clear * - ht₁ ht₂; omega, M₂, hM₂, execComp s₁ s₂⟩

private def diagPushMarkedPair (b : Bool) : LStackBlock 16 1 :=
  .seq (.pushRight b) (.pushRight true)

private theorem diagPushMarkedPair_exec (b : Bool) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (diagPushMarkedPair b)) p base exits)
    (regs : List Word) (hlen : regs.length = 16) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 14 * regsTotalLen regs + 600, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' ([some true, some b] ++ R)) := by
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := lstack_pushRight_exec (k := 16) b (dlSeq_left hinst) regs hlen M hM R
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ :=
    lstack_pushRight_exec (k := 16) true (dlSeq_right hinst) regs hlen M₁ hM₁ (some b :: R)
  rw [exits1_app] at s₁
  exact ⟨t₁ + t₂, by clear * - ht₁ ht₂; omega, M₂, hM₂, execComp s₁ s₂⟩

private def diagPushDoubleFalse : LStackBlock 16 1 :=
  .seq (diagPushPair false) (diagPushPair false)

private theorem diagPushDoubleFalse_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagPushDoubleFalse) p base exits)
    (regs : List Word) (hlen : regs.length = 16) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 28 * regsTotalLen regs + 1200, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' ([some false, some false, some false, some false] ++ R)) := by
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := diagPushPair_exec false (dlSeq_left hinst) regs hlen M hM R
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ :=
    diagPushPair_exec false (dlSeq_right hinst) regs hlen M₁ hM₁ ([some false, some false] ++ R)
  rw [exits1_app] at s₁
  exact ⟨t₁ + t₂, by clear * - ht₁ ht₂; omega, M₂, hM₂, execComp s₁ s₂⟩

private def diagPushDelimFalse0 : LStackBlock 16 1 :=
  .seq (diagPushPair false) (diagPushPair true)

private theorem diagPushDelimFalse0_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagPushDelimFalse0) p base exits)
    (regs : List Word) (hlen : regs.length = 16) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 28 * regsTotalLen regs + 1200, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' ([some true, some false, some false, some false] ++ R)) := by
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := diagPushPair_exec false (dlSeq_left hinst) regs hlen M hM R
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ :=
    diagPushPair_exec true (dlSeq_right hinst) regs hlen M₁ hM₁ ([some false, some false] ++ R)
  rw [exits1_app] at s₁
  exact ⟨t₁ + t₂, by clear * - ht₁ ht₂; omega, M₂, hM₂, execComp s₁ s₂⟩

private def diagBranch0BuildPayload : LStackBlock 16 1 :=
  .seq (sbClear r4)
    (.seq (diagPrepNbDst r8)
      (.seq (sbMulTo 2 r8 r3)
        (.seq (sbPushUnary r3 2)
          (.seq (sbCopy r11 r3 r15)
          (.seq (sbCopy r2 r7 r15)
            (.seq (diagPushPair false)
              (.seq (dlPushConstFalsePairs r5 true)
                (.seq (dlRevPushMarkedFalsePairs r11)
                  (.seq diagPushDoubleFalse
                    (.seq (dlPushConstDelimFalsePairs r0 false)
                      (.seq diagPushDelimFalse0
                        (.seq (dlPushConstDelimFalsePairs r1 true)
                          (.seq diagPushDelimFalse0
                            (.seq (dlPushConstDelimFalsePairs r2 true)
                              (.seq (diagPushPair false)
                                (.seq (dlPushConstFalsePairs r3 true)
                                  (.seq (diagPushPair false)
                                    (.seq (dlPushConstFalsePairs r7 true)
                                      (.seq (diagPushPair false) (dlTrueToFalseMove r6 r0))))))))))))))))))))

private theorem diagBranch0BuildPayload_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagBranch0BuildPayload) p base exits)
    (e c k M : Nat) (hka : diagA e c ≤ k) (y : Word) (hy : y.length ≤ diagWBound (e + c + k + 3) c)
    (hM : 2 ≤ M) (r4' : Word)
    (hr4' : r4'.length ≤ 4 * (e + c + (k + 1) + 2) + diagWBound (e + c + (k + 1) + 2) c + 1) :
    let k' := k + 1
    let nb := e + c + k' + 2
    let W := diagWBound nb c
    let s := diagShift nb c
    let wExp := nb / 3 + binLen c + 3
    let k1 := max (binLen (6 * (nb + 12))) (wExp + 1)
    let k2 := binLen (e + s + 16)
    let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
    let rgIn := mkRegs16 (List.replicate k' true) (List.replicate c true) (List.replicate e true) []
      r4' (List.replicate s true) (List.replicate mPad true) [] [] [] [] y.reverse
      [] [] [] []
    let rgEnd := List.replicate mPad false :: List.replicate 15 []
    let enc := BoundedAcceptance.encode e (bmPairWord (diagWord e c k') y) s
    ∃ t ≤ 10 ^ 6 * (5 * nb + W + 100) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rgIn M []) t
        (exits 0, stLeftTape rgEnd M' (FramedCallCandidate.markedInput enc)) := by
  intro k' nb W s wExp k1 k2 mPad rgIn rgEnd enc
  let n := e + c + k + 2
  have hn : 514 ≤ n := by dsimp only [n, diagA] at hka ⊢; clear * - hka; omega
  have hnb : 515 ≤ nb := by dsimp only [nb, k', n] at hn ⊢; clear * - hn; omega
  have hen : e ≤ nb := by dsimp only [nb, k']; clear * -; omega
  have hcn : c ≤ nb := by dsimp only [nb, k']; clear * -; omega
  have hs_le : s ≤ nb := dl_shift_le_nb hcn (by clear * - hnb; omega)
  have hblc : binLen c ≤ nb + 1 := dl_binLen_le_nb_succ (by clear * - hnb; omega) (by clear * - hcn; omega)
  have hwExp : wExp ≤ nb + 10 := by
    have h3 : nb / 3 ≤ nb := Nat.div_le_self _ _
    have hbh := dl_binLen_le_half_nb (by clear * - hnb; omega) hcn
    dsimp only [wExp]; clear * - h3 hbh hnb; omega
  have hmPad_le : mPad ≤ nb := by
    obtain ⟨h24, h10⟩ := dl_twentyFour_binLen (by clear * - hnb; omega : 514 ≤ nb)
    have hbc := dl_binLen_le_mono (by omega : c ≤ nb + 1)
    have hnb_lt : nb + 2 ≤ 2 ^ binLen (nb + 1) := lt_two_pow_binLen (nb + 1)
    have hk1a : binLen (6 * (nb + 12)) ≤ binLen (nb + 1) + 3 := by
      refine dl_binLen_le_of_lt_two_pow (by omega) ?_
      rw [Nat.pow_add, show 2 ^ 3 = 8 by rfl, Nat.mul_comm _ 8]; clear * - hnb hnb_lt; omega
    have hk2 : k2 ≤ binLen (nb + 1) + 2 := by
      refine dl_binLen_le_of_lt_two_pow (by omega) ?_
      rw [Nat.pow_add, show 2 ^ 2 = 4 by rfl, Nat.mul_comm _ 4]; clear * - hnb hen hs_le hnb_lt; omega
    have hk1_ub : k1 ≤ nb / 3 + binLen (nb + 1) + 4 := by dsimp only [k1, wExp]; clear * - hk1a hbc; omega
    dsimp only [mPad, s, diagShift] at hk1_ub hk2 h24 h10 hbc hnb ⊢
    clear * - hk1_ub hk2 h24 h10 hbc hnb; omega
  have hyW : y.length ≤ W := hy
  let X := 100 + (5 * nb + W)
  have hX_sym : 5 * nb + W + 100 = X := Nat.add_comm _ 100
  have hX : 600 ≤ X := by dsimp only [X]; clear * - hnb; omega
  let u := bmPairWord (diagWord e c k') y
  have hu_len : u.length = 2 * nb + y.length + 2 := by
    simp only [u, bmPairWord, List.length_append, encodeDelimX_length, diagWord_length, nb, k']; omega
  -- Helper register states after steps 1..5
  let rg1 := mkRegs16 (List.replicate k' true) (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) (List.replicate mPad true) [] [] [] [] y.reverse [] [] [] []
  let rg2 := mkRegs16 (List.replicate k' true) (List.replicate c true) (List.replicate e true) []
    [] (List.replicate s true) (List.replicate mPad true) [] (List.replicate nb true) [] [] y.reverse [] [] [] []
  let rg3 := mkRegs16 (List.replicate k' true) (List.replicate c true) (List.replicate e true)
    (List.replicate (2 * nb) true) [] (List.replicate s true) (List.replicate mPad true) [] [] [] [] y.reverse
    [] [] [] []
  let rg3b := mkRegs16 (List.replicate k' true) (List.replicate c true) (List.replicate e true)
    (List.replicate (2 * nb + 2) true) [] (List.replicate s true) (List.replicate mPad true) [] [] [] [] y.reverse
    [] [] [] []
  let rg4 := mkRegs16 (List.replicate k' true) (List.replicate c true) (List.replicate e true)
    (y.reverse ++ List.replicate (2 * nb + 2) true) [] (List.replicate s true) (List.replicate mPad true) [] [] []
    [] y.reverse [] [] [] []
  let rg5 := mkRegs16 (List.replicate k' true) (List.replicate c true) (List.replicate e true)
    (y.reverse ++ List.replicate (2 * nb + 2) true) [] (List.replicate s true) (List.replicate mPad true)
    (List.replicate e true) [] [] [] y.reverse [] [] [] []
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1; have hr3 := dlSeq_right hr2
  have hr3b := dlSeq_right hr3; have hr4 := dlSeq_right hr3b; have hr5 := dlSeq_right hr4
  have hr6 := dlSeq_right hr5; have hr7 := dlSeq_right hr6; have hr8 := dlSeq_right hr7
  have hr9 := dlSeq_right hr8; have hr10 := dlSeq_right hr9; have hr11 := dlSeq_right hr10
  have hr12 := dlSeq_right hr11; have hr13 := dlSeq_right hr12; have hr14 := dlSeq_right hr13
  have hr15 := dlSeq_right hr14; have hr16 := dlSeq_right hr15; have hr17 := dlSeq_right hr16
  have hr18 := dlSeq_right hr17; have hr19 := dlSeq_right hr18
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbClear_exec r4 (dlSeq_left hinst) rgIn rfl M hM []
  have hc1 : rgIn.set r4.val [] = rg1 := rfl
  rw [hc1] at s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := diagPrepNbDst_exec (by decide : r0 ≠ r8) (by decide : r1 ≠ r8)
    (by decide : r2 ≠ r8) (by decide : r8 ≠ r15) (dlSeq_left hr1) rg1 rfl k' e c M₁ rfl rfl rfl rfl rfl hM₁ []
  have hc2 : rg1.set r8.val (List.replicate nb true) = rg2 := rfl
  rw [hc2] at s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbMulTo_exec 2 (by decide : r8 ≠ r3) (dlSeq_left hr2) rg2 rfl M₂ hM₂ []
  have g2_8 : ∀ ha, rg2[r8.val]'ha = List.replicate nb true := fun _ => rfl
  have g2_3 : ∀ hb, rg2[r3.val]'hb = [] := fun _ => rfl
  have hc3 : ∀ ha hb, (rg2.set r8.val []).set r3.val
      (List.replicate (2 * (rg2[r8.val]'ha).length) true ++ rg2[r3.val]'hb) = rg3 := fun ha hb => by
    rw [g2_8 ha, g2_3 hb, List.length_replicate, List.append_nil]; rfl
  rw [hc3] at s₃
  obtain ⟨t₃b, ht₃b, M₃b, hM₃b, s₃b⟩ := sbPushUnary_exec r3 2 (dlSeq_left hr3) rg3 rfl M₃ hM₃ []
  have g3_3 : ∀ ha, rg3[r3.val]'ha = List.replicate (2 * nb) true := fun _ => rfl
  have hc3b : ∀ ha, rg3.set r3.val (List.replicate 2 true ++ rg3[r3.val]'ha) = rg3b := fun ha => by
    rw [g3_3 ha, ← List.replicate_add, show 2 + 2 * nb = 2 * nb + 2 by omega]; rfl
  rw [hc3b] at s₃b
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbCopy_exec (by decide : r11 ≠ r3) (by decide : r11 ≠ r15)
    (by decide : r3 ≠ r15) (dlSeq_left hr3b) rg3b rfl rfl M₃b hM₃b []
  have g3_11 : ∀ ha, rg3b[r11.val]'ha = y.reverse := fun _ => rfl
  have g3b_3 : ∀ hb, rg3b[r3.val]'hb = List.replicate (2 * nb + 2) true := fun _ => rfl
  have hc4 : ∀ ha hb, rg3b.set r3.val (rg3b[r11.val]'ha ++ rg3b[r3.val]'hb) = rg4 := fun ha hb => by
    rw [g3_11 ha, g3b_3 hb]; rfl
  rw [hc4] at s₄
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := sbCopy_exec (by decide : r2 ≠ r7) (by decide : r2 ≠ r15)
    (by decide : r7 ≠ r15) (dlSeq_left hr4) rg4 rfl rfl M₄ hM₄ []
  have g4_2 : ∀ ha, rg4[r2.val]'ha = List.replicate e true := fun _ => rfl
  have g4_7 : ∀ hb, rg4[r7.val]'hb = [] := fun _ => rfl
  have hc5 : ∀ ha hb, rg4.set r7.val (rg4[r2.val]'ha ++ rg4[r7.val]'hb) = rg5 := fun ha hb => by
    rw [g4_2 ha, g4_7 hb, List.append_nil]; rfl
  rw [hc5] at s₅
  -- Push right-to-left segments using named tape slices
  let R6 := [some false, some false]
  let R7 := (List.replicate s true).flatMap (fun c => [some c, some false]) ++ R6
  let R8 := y.flatMap (fun b => [some b, some false]) ++ R7
  let R9 := [some false, some false, some false, some false] ++ R8
  let R10 := (List.replicate k' false).flatMap (fun d => [some true, some false, some d, some false]) ++ R9
  let R11 := [some true, some false, some false, some false] ++ R10
  let R12 := (List.replicate c true).flatMap (fun d => [some true, some false, some d, some false]) ++ R11
  let R13 := [some true, some false, some false, some false] ++ R12
  let R14 := (List.replicate e true).flatMap (fun d => [some true, some false, some d, some false]) ++ R13
  let R15 := [some false, some false] ++ R14
  let R16 := (List.replicate u.length true).flatMap (fun c => [some c, some false]) ++ R15
  let R17 := [some false, some false] ++ R16
  let R18 := (List.replicate e true).flatMap (fun c => [some c, some false]) ++ R17
  let R19 := [some false, some false] ++ R18
  obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := diagPushPair_exec false (dlSeq_left hr5) rg5 rfl M₅ hM₅ []
  rw [List.append_nil] at s₆
  obtain ⟨t₇, ht₇, M₇, hM₇, s₇⟩ := dlPushConstFalsePairs_exec r5 true (dlSeq_left hr6) rg5 rfl M₆ hM₆ R6
  let rg7 := rg5.set r5.val []
  obtain ⟨t₈, ht₈, M₈, hM₈, s₈⟩ := dlRevPushMarkedFalsePairs_exec r11 (dlSeq_left hr7) rg7 rfl M₇ hM₇ R7
  let rg8 := rg7.set r11.val []
  obtain ⟨t₉, ht₉, M₉, hM₉, s₉⟩ := diagPushDoubleFalse_exec (dlSeq_left hr8) rg8 rfl M₈ hM₈ R8
  obtain ⟨t₁₀, ht₁₀, M₁₀, hM₁₀, s₁₀⟩ := dlPushConstDelimFalsePairs_exec r0 false (dlSeq_left hr9) rg8 rfl M₉ hM₉ R9
  let rg10 := rg8.set r0.val []
  obtain ⟨t₁₁, ht₁₁, M₁₁, hM₁₁, s₁₁⟩ := diagPushDelimFalse0_exec (dlSeq_left hr10) rg10 rfl M₁₀ hM₁₀ R10
  obtain ⟨t₁₂, ht₁₂, M₁₂, hM₁₂, s₁₂⟩ := dlPushConstDelimFalsePairs_exec r1 true (dlSeq_left hr11) rg10 rfl M₁₁ hM₁₁ R11
  let rg12 := rg10.set r1.val []
  obtain ⟨t₁₃, ht₁₃, M₁₃, hM₁₃, s₁₃⟩ := diagPushDelimFalse0_exec (dlSeq_left hr12) rg12 rfl M₁₂ hM₁₂ R12
  obtain ⟨t₁₄, ht₁₄, M₁₄, hM₁₄, s₁₄⟩ := dlPushConstDelimFalsePairs_exec r2 true (dlSeq_left hr13) rg12 rfl M₁₃ hM₁₃ R13
  let rg14 := rg12.set r2.val []
  obtain ⟨t₁₅, ht₁₅, M₁₅, hM₁₅, s₁₅⟩ := diagPushPair_exec false (dlSeq_left hr14) rg14 rfl M₁₄ hM₁₄ R14
  obtain ⟨t₁₆, ht₁₆, M₁₆, hM₁₆, s₁₆⟩ := dlPushConstFalsePairs_exec r3 true (dlSeq_left hr15) rg14 rfl M₁₅ hM₁₅ R15
  let rg16 := rg14.set r3.val []
  obtain ⟨t₁₇, ht₁₇, M₁₇, hM₁₇, s₁₇⟩ := diagPushPair_exec false (dlSeq_left hr16) rg16 rfl M₁₆ hM₁₆ R16
  obtain ⟨t₁₈, ht₁₈, M₁₈, hM₁₈, s₁₈⟩ := dlPushConstFalsePairs_exec r7 true (dlSeq_left hr17) rg16 rfl M₁₇ hM₁₇ R17
  let rg18 := rg16.set r7.val []
  obtain ⟨t₁₉, ht₁₉, M₁₉, hM₁₉, s₁₉⟩ := diagPushPair_exec false (dlSeq_left hr18) rg18 rfl M₁₈ hM₁₈ R18
  obtain ⟨t₂₀, ht₂₀, M₂₀, hM₂₀, s₂₀⟩ := dlTrueToFalseMove_exec (by decide : r6 ≠ r0) hr19 rg18 rfl M₁₉ hM₁₉ R19
  have hc20 : ∀ ha hb, (rg18.set r6.val []).set r0.val
      (List.replicate (rg18[r6.val]'ha).length false ++ rg18[r0.val]'hb) = rgEnd := fun ha hb => by
    have g6 : rg18[r6.val]'ha = List.replicate mPad true := rfl
    have g0 : rg18[r0.val]'hb = [] := rfl
    rw [g6, g0, List.length_replicate, List.append_nil]; rfl
  rw [hc20] at s₂₀
  have hr4_le : r4'.length ≤ 4 * nb + W + 1 := hr4'
  have hk'n : k' ≤ nb := by dsimp only [nb]; clear * -; omega
  -- Arithmetic bounds relative to X
  have hrtIn : regsTotalLen rgIn ≤ 6 * X := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil, List.length_reverse]
    dsimp only [X]; clear * - hk'n hen hcn hs_le hmPad_le hyW hr4_le; omega
  have hrt1 : regsTotalLen rg1 ≤ 5 * X := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil, List.length_reverse]
    dsimp only [X]; clear * - hk'n hen hcn hs_le hmPad_le hyW; omega
  have hrt2 : regsTotalLen rg2 ≤ 6 * X := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil, List.length_reverse]
    dsimp only [X]; clear * - hk'n hen hcn hs_le hmPad_le hyW; omega
  have hrt3 : regsTotalLen rg3 ≤ 8 * X := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil, List.length_reverse]
    dsimp only [X]; clear * - hk'n hen hcn hs_le hmPad_le hyW; omega
  have hrt3b : regsTotalLen rg3b ≤ 8 * X := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil, List.length_reverse]
    dsimp only [X]; clear * - hk'n hen hcn hs_le hmPad_le hyW; omega
  have hrt4 : regsTotalLen rg4 ≤ 9 * X := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil, List.length_append, List.length_reverse]
    dsimp only [X]; clear * - hk'n hen hcn hs_le hmPad_le hyW; omega
  have hrt5 : regsTotalLen rg5 ≤ 10 * X := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil, List.length_append, List.length_reverse]
    dsimp only [X]; clear * - hk'n hen hcn hs_le hmPad_le hyW; omega
  have hrt7 : regsTotalLen rg7 ≤ 10 * X := by
    have := dl_regsTotalLen_set_le rg5 r5.val []
    simp only [List.length_nil, Nat.add_zero] at this; dsimp only [rg7]; clear * - this hrt5; omega
  have hrt8 : regsTotalLen rg8 ≤ 10 * X := by
    have := dl_regsTotalLen_set_le rg7 r11.val []
    simp only [List.length_nil, Nat.add_zero] at this; dsimp only [rg8]; clear * - this hrt7; omega
  have hrt10 : regsTotalLen rg10 ≤ 10 * X := by
    have := dl_regsTotalLen_set_le rg8 r0.val []
    simp only [List.length_nil, Nat.add_zero] at this; dsimp only [rg10]; clear * - this hrt8; omega
  have hrt12 : regsTotalLen rg12 ≤ 10 * X := by
    have := dl_regsTotalLen_set_le rg10 r1.val []
    simp only [List.length_nil, Nat.add_zero] at this; dsimp only [rg12]; clear * - this hrt10; omega
  have hrt14 : regsTotalLen rg14 ≤ 10 * X := by
    have := dl_regsTotalLen_set_le rg12 r2.val []
    simp only [List.length_nil, Nat.add_zero] at this; dsimp only [rg14]; clear * - this hrt12; omega
  have hrt16 : regsTotalLen rg16 ≤ 10 * X := by
    have := dl_regsTotalLen_set_le rg14 r3.val []
    simp only [List.length_nil, Nat.add_zero] at this; dsimp only [rg16]; clear * - this hrt14; omega
  have hrt18 : regsTotalLen rg18 ≤ 10 * X := by
    have := dl_regsTotalLen_set_le rg16 r7.val []
    simp only [List.length_nil, Nat.add_zero] at this; dsimp only [rg18]; clear * - this hrt16; omega
  have hX12 : X ≤ X ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left X (by omega)
  have hnbX : nb ≤ X := by dsimp only [X]; clear * -; omega
  have hW_X : W ≤ X := by dsimp only [X]; clear * -; omega
  have hyX : y.length ≤ X := le_trans hyW hW_X
  have hX_sym' : X + 10 ≤ 2 * X := by clear * - hX; omega
  have hb1 : t₁ ≤ 5 * 10 ^ 3 * X ^ 2 := by
    have g : ∀ h, rgIn[r4.val]'h = r4' := fun _ => rfl
    have hr4X : r4'.length ≤ X := by dsimp only [X]; clear * - hr4_le; omega
    rw [g] at ht₁
    clear * - ht₁ hrtIn hr4X hX; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 5 * 10 ^ 4 * X ^ 2 := by
    have hT2 : regsTotalLen rg1 + nb + 10 ≤ 7 * X := by
      clear * - hrt1 hnbX hX; omega
    have hsq := Nat.pow_le_pow_left hT2 2
    have hm := Nat.mul_le_mul_left (10 ^ 3) hsq
    rw [Nat.mul_pow] at hm
    have hle : t₂ ≤ 10 ^ 3 * (regsTotalLen rg1 + nb + 10) ^ 2 := ht₂
    clear * - hle hm; omega
  have hb3 : t₃ ≤ 5 * 10 ^ 3 * X ^ 2 := by
    rw [g2_8, List.length_replicate] at ht₃
    clear * - ht₃ hrt2 hnbX hX; rw [Nat.pow_two]; nlinarith
  have hb3b : t₃b ≤ 10 ^ 3 * X := by clear * - ht₃b hrt3 hX; omega
  have hb4 : t₄ ≤ 10 ^ 4 * X ^ 2 := by
    rw [g3_11, List.length_reverse] at ht₄
    clear * - ht₄ hrt3b hyX hX; rw [Nat.pow_two]; nlinarith
  have hb5 : t₅ ≤ 10 ^ 4 * X ^ 2 := by
    rw [g4_2, List.length_replicate] at ht₅
    have heX : e ≤ X := le_trans hen hnbX
    clear * - ht₅ hrt4 heX hX; rw [Nat.pow_two]; nlinarith
  have hb6 : t₆ ≤ 10 ^ 3 * X := by clear * - ht₆ hrt5 hX; omega
  have hb7 : t₇ ≤ 10 ^ 4 * X ^ 2 := by
    have g : ∀ h, rg5[r5.val]'h = List.replicate s true := fun _ => rfl
    rw [g, List.length_replicate] at ht₇
    have hsX : s ≤ X := le_trans hs_le hnbX
    clear * - ht₇ hrt5 hsX hX; rw [Nat.pow_two]; nlinarith
  have hb8 : t₈ ≤ 10 ^ 4 * X ^ 2 := by
    have g : ∀ h, rg7[r11.val]'h = y.reverse := fun _ => rfl
    rw [g, List.length_reverse] at ht₈
    clear * - ht₈ hrt7 hyX hX; rw [Nat.pow_two]; nlinarith
  have hb9 : t₉ ≤ 10 ^ 3 * X := by clear * - ht₉ hrt8 hX; omega
  have hb10 : t₁₀ ≤ 2 * 10 ^ 4 * X ^ 2 := by
    have g : ∀ h, rg8[r0.val]'h = List.replicate k' true := fun _ => rfl
    rw [g, List.length_replicate] at ht₁₀
    have hkX : k' ≤ X := by dsimp only [X, nb]; clear * -; omega
    clear * - ht₁₀ hrt8 hkX hX; rw [Nat.pow_two]; nlinarith
  have hb11 : t₁₁ ≤ 10 ^ 3 * X := by clear * - ht₁₁ hrt10 hX; omega
  have hb12 : t₁₂ ≤ 2 * 10 ^ 4 * X ^ 2 := by
    have g : ∀ h, rg10[r1.val]'h = List.replicate c true := fun _ => rfl
    rw [g, List.length_replicate] at ht₁₂
    have hcX : c ≤ X := le_trans hcn hnbX
    clear * - ht₁₂ hrt10 hcX hX; rw [Nat.pow_two]; nlinarith
  have hb13 : t₁₃ ≤ 10 ^ 3 * X := by clear * - ht₁₃ hrt12 hX; omega
  have hb14 : t₁₄ ≤ 2 * 10 ^ 4 * X ^ 2 := by
    have g : ∀ h, rg12[r2.val]'h = List.replicate e true := fun _ => rfl
    rw [g, List.length_replicate] at ht₁₄
    have heX : e ≤ X := le_trans hen hnbX
    clear * - ht₁₄ hrt12 heX hX; rw [Nat.pow_two]; nlinarith
  have hb15 : t₁₅ ≤ 10 ^ 3 * X := by clear * - ht₁₅ hrt14 hX; omega
  have hb16 : t₁₆ ≤ 3 * 10 ^ 4 * X ^ 2 := by
    have g : ∀ h, rg14[r3.val]'h = y.reverse ++ List.replicate (2 * nb + 2) true := fun _ => rfl
    rw [g, List.length_append, List.length_reverse, List.length_replicate] at ht₁₆
    have huX : y.length + (2 * nb + 2) ≤ 3 * X := by clear * - hyX hnbX hX; omega
    clear * - ht₁₆ hrt14 huX hX; rw [Nat.pow_two]; nlinarith
  have hb17 : t₁₇ ≤ 10 ^ 3 * X := by clear * - ht₁₇ hrt16 hX; omega
  have hb18 : t₁₈ ≤ 10 ^ 4 * X ^ 2 := by
    have g : ∀ h, rg16[r7.val]'h = List.replicate e true := fun _ => rfl
    rw [g, List.length_replicate] at ht₁₈
    have heX : e ≤ X := le_trans hen hnbX
    clear * - ht₁₈ hrt16 heX hX; rw [Nat.pow_two]; nlinarith
  have hb19 : t₁₉ ≤ 10 ^ 3 * X := by clear * - ht₁₉ hrt18 hX; omega
  have hb20 : t₂₀ ≤ 10 ^ 4 * X ^ 2 := by
    have g : ∀ h, rg18[r6.val]'h = List.replicate mPad true := fun _ => rfl
    rw [g, List.length_replicate] at ht₂₀
    have hmX : mPad ≤ X := le_trans hmPad_le hnbX
    clear * - ht₂₀ hrt18 hmX hX; rw [Nat.pow_two]; nlinarith
  -- Rewrite small step ends BEFORE chaining `execComp` to keep terms small
  have g5_5 : ∀ h, rg5[r5.val]'h = List.replicate s true := fun _ => rfl
  have g7_11 : ∀ h, rg7[r11.val]'h = y.reverse := fun _ => rfl
  have g8_0 : ∀ h, rg8[r0.val]'h = List.replicate k' true := fun _ => rfl
  have g10_1 : ∀ h, rg10[r1.val]'h = List.replicate c true := fun _ => rfl
  have g12_2 : ∀ h, rg12[r2.val]'h = List.replicate e true := fun _ => rfl
  have g14_3 : ∀ h, rg14[r3.val]'h = y.reverse ++ List.replicate (2 * nb + 2) true := fun _ => rfl
  have g16_7 : ∀ h, rg16[r7.val]'h = List.replicate e true := fun _ => rfl
  have hlenU' : y.length + (2 * nb + 2) = u.length := by clear * - hu_len; omega
  rw [g5_5, List.length_replicate] at s₇
  rw [g7_11, List.reverse_reverse] at s₈
  rw [g8_0, List.length_replicate] at s₁₀
  rw [g10_1, List.length_replicate] at s₁₂
  rw [g12_2, List.length_replicate] at s₁₄
  rw [g14_3, List.length_append, List.length_reverse, List.length_replicate, hlenU'] at s₁₆
  rw [g16_7, List.length_replicate] at s₁₈
  have hR_eq : R19 = FramedCallCandidate.markedInput enc := by
    have hmark_un : ∀ m, (unary m).flatMap (fun b => [some b, some false]) =
        (List.replicate m true).flatMap (fun c => [some c, some false]) ++ [some false, some false] := fun m => by
      simp only [unary, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hdx := dl_mark_encodeDelimX (diagWord e c k')
    dsimp only [R19, R18, R17, R16, R15, R14, R13, R12, R11, R10, R9, R8, R7, R6,
      enc, BoundedAcceptance.encode, FramedCallCandidate.markedInput, u, bmPairWord]
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      List.flatMap_append, hmark_un e, hmark_un (encodeDelimX (diagWord e c k') ++ y).length,
      hmark_un s, hdx]
    simp only [diagWord, diagPref, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
  rw [exits1_app] at s₁ s₂ s₃ s₃b s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈ s₁₉
  have hcomb := execComp (execComp (execComp (execComp (execComp (execComp (execComp (execComp
    (execComp (execComp (execComp (execComp (execComp (execComp (execComp (execComp
    (execComp (execComp (execComp (execComp s₁ s₂) s₃) s₃b) s₄) s₅) s₆) s₇) s₈) s₉) s₁₀) s₁₁) s₁₂)
    s₁₃) s₁₄) s₁₅) s₁₆) s₁₇) s₁₈) s₁₉) s₂₀
  rw [hR_eq] at hcomb
  have htot : t₁ + t₂ + t₃ + t₃b + t₄ + t₅ + t₆ + t₇ + t₈ + t₉ + t₁₀ + t₁₁ + t₁₂ + t₁₃ +
      t₁₄ + t₁₅ + t₁₆ + t₁₇ + t₁₈ + t₁₉ + t₂₀ ≤ 10 ^ 6 * (5 * nb + W + 100) ^ 2 := by
    rw [hX_sym]
    clear * - hb1 hb2 hb3 hb3b hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13
      hb14 hb15 hb16 hb17 hb18 hb19 hb20 hX12
    omega
  exact ⟨_, htot, M₂₀, hM₂₀, hcomb⟩

private def diagBranch0Prep : LStackBlock 16 2 :=
  .seq (sbPushUnary r0 1) (.seq (diagPrepNbDst r3) (.seq diagComputeParamsBlock
    (dlSeq2 (by decide : 0 < 2) (sbBoundedReadInput r4 r11 r12)
      (.seq diagBranch0BuildPayload (.jump 1)) (.jump 0))))

private theorem mkRegs16_boundedRead_eq (v0 v1 v2 v4 v5 v6 v11 : Word) (regs' : List Word)
    (hlen : regs'.length = 16)
    (h11 : regs'[r11.val]? = some v11) (h12 : regs'[r12.val]? = some [])
    (hother : ∀ i : Fin 16, i ≠ r4 → i ≠ r11 → i ≠ r12 →
      regs'[i.val]? = getElem? (mkRegs16 v0 v1 v2 [] v4 v5 v6 [] [] [] [] [] [] [] [] []) i.val) :
    ∃ r4' : Word,
      regs' = mkRegs16 v0 v1 v2 [] r4' v5 v6 [] [] [] [] v11 [] [] [] [] := by
  refine ⟨regs'[r4.val]'(dl_rlt hlen r4), List.ext_getElem (by rw [hlen]; rfl) fun idx hi₁ hi₂ => ?_⟩
  let fi : Fin 16 := ⟨idx, hlen ▸ hi₁⟩
  have hget : regs'[idx]? = some (regs'[idx]'hi₁) := List.getElem?_eq_getElem hi₁
  by_cases h4 : fi = r4
  · have hidx : idx = 4 := congrArg Fin.val h4; subst hidx; rfl
  · by_cases h11' : fi = r11
    · have hidx : idx = 11 := congrArg Fin.val h11'; subst hidx
      exact Option.some.inj (hget.symm.trans h11)
    · by_cases h12' : fi = r12
      · have hidx : idx = 12 := congrArg Fin.val h12'; subst hidx
        exact Option.some.inj (hget.symm.trans h12)
      · have ho := hother fi h4 h11' h12'
        let mk := mkRegs16 v0 v1 v2 [] v4 v5 v6 [] [] [] [] [] [] [] [] []
        have hi₂' : idx < mk.length := by rw [show mk.length = 16 from rfl, ← hlen]; exact hi₁
        have hmk : mk[idx]? = some (mk[idx]'hi₂') := List.getElem?_eq_getElem hi₂'
        change regs'[idx]? = mk[idx]? at ho
        rw [hget, hmk] at ho
        have hinj := Option.some.inj ho
        have hlt16 : idx < 16 := hlen ▸ hi₁
        have h4v : idx ≠ 4 := fun h => h4 (Fin.ext h)
        have h11v : idx ≠ 11 := fun h => h11' (Fin.ext h)
        have h12v : idx ≠ 12 := fun h => h12' (Fin.ext h)
        match idx, hlt16 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 13, _ | 14, _ | 15, _ =>
            exact hinj
        | 4, _ => exact absurd rfl h4v
        | 11, _ => exact absurd rfl h11v
        | 12, _ => exact absurd rfl h12v

private theorem diagBranch0Prep_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed (compileLStackBlock diagBranch0Prep) p base exits)
    (e c k M : Nat) (hka : diagA e c ≤ k) (hM : 2 ≤ M) (y : Word) :
    let k' := k + 1
    let nb := e + c + k' + 2
    let W := diagWBound nb c
    let s := diagShift nb c
    let wExp := nb / 3 + binLen c + 3
    let k1 := max (binLen (6 * (nb + 12))) (wExp + 1)
    let k2 := binLen (e + s + 16)
    let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
    let rgClean := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
      [] [] [] [] [] [] [] [] [] [] [] [] []
    let rgEnd := List.replicate mPad false :: List.replicate 15 []
    let enc := BoundedAcceptance.encode e (bmPairWord (diagWord e c k') y) s
    ∃ t ≤ 2 * 10 ^ 7 * (k' + nb + 100) ^ 3 + 10 ^ 7 * (nb + 1) * (nb + W + 200) ^ 2,
      if y.length ≤ W then
        ∃ M' ≥ 2, Executes (step p) (base, stLeftTape rgClean M (y.map some)) t
          (exits 1, stLeftTape rgEnd M' (FramedCallCandidate.markedInput enc))
      else ∃ td', Executes (step p) (base, stLeftTape rgClean M (y.map some)) t (exits 0, td') := by
  intro k' nb W s wExp k1 k2 mPad rgClean rgEnd enc
  let n := e + c + k + 2
  have hn : 514 ≤ n := by dsimp only [n, diagA] at hka ⊢; clear * - hka; omega
  have hnb : 515 ≤ nb := by dsimp only [nb, k', n] at hn ⊢; clear * - hn; omega
  have hen : e ≤ nb := by dsimp only [nb, k']; clear * -; omega
  have hcn : c ≤ nb := by dsimp only [nb, k']; clear * -; omega
  have hs_le : s ≤ nb := dl_shift_le_nb hcn (by clear * - hnb; omega)
  have hmPad_le : mPad ≤ nb := by
    obtain ⟨h24, h10⟩ := dl_twentyFour_binLen (by clear * - hnb; omega : 514 ≤ nb)
    have hbc := dl_binLen_le_mono (by omega : c ≤ nb + 1)
    have hnb_lt : nb + 2 ≤ 2 ^ binLen (nb + 1) := lt_two_pow_binLen (nb + 1)
    have hk1a : binLen (6 * (nb + 12)) ≤ binLen (nb + 1) + 3 := by
      refine dl_binLen_le_of_lt_two_pow (by omega) ?_
      rw [Nat.pow_add, show 2 ^ 3 = 8 by rfl, Nat.mul_comm _ 8]; clear * - hnb hnb_lt; omega
    have hk2 : k2 ≤ binLen (nb + 1) + 2 := by
      refine dl_binLen_le_of_lt_two_pow (by omega) ?_
      rw [Nat.pow_add, show 2 ^ 2 = 4 by rfl, Nat.mul_comm _ 4]; clear * - hnb hen hs_le hnb_lt; omega
    have hk1_ub : k1 ≤ nb / 3 + binLen (nb + 1) + 4 := by dsimp only [k1, wExp]; clear * - hk1a hbc; omega
    dsimp only [mPad, s, diagShift] at hk1_ub hk2 h24 h10 hbc hnb ⊢
    clear * - hk1_ub hk2 h24 h10 hbc hnb; omega
  let rg1 := mkRegs16 (List.replicate k' true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] [] [] [] [] [] []
  let rg2 := mkRegs16 (List.replicate k' true) (List.replicate c true) (List.replicate e true)
    (List.replicate nb true) [] [] [] [] [] [] [] [] [] [] [] []
  let rg3 := mkRegs16 (List.replicate k' true) (List.replicate c true) (List.replicate e true) []
    (List.replicate W true) (List.replicate s true) (List.replicate mPad true) [] [] [] [] [] [] [] [] []
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1; have hr3 := dlSeq_right hr2
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbPushUnary_exec r0 1 (dlSeq_left hinst) rgClean rfl M hM (y.map some)
  have hc1 : ∀ ha, rgClean.set r0.val (List.replicate 1 true ++ rgClean[r0.val]'ha) = rg1 := fun ha => by
    have g : rgClean[r0.val]'ha = List.replicate k true := rfl
    rw [g, ← List.replicate_add, show 1 + k = k' by omega]; rfl
  rw [hc1] at s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := diagPrepNbDst_exec (by decide : r0 ≠ r3) (by decide : r1 ≠ r3)
    (by decide : r2 ≠ r3) (by decide : r3 ≠ r15) (dlSeq_left hr1) rg1 rfl k' e c M₁
    rfl rfl rfl rfl rfl hM₁ (y.map some)
  have hc2 : rg1.set r3.val (List.replicate nb true) = rg2 := rfl
  rw [hc2] at s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := diagComputeParamsBlock_exec (dlSeq_left hr2)
    (List.replicate k' true) e c nb M₂ hcn hen (by clear * - hnb; omega) hM₂ (y.map some)
  obtain ⟨hRd, hOk, hRej⟩ := dlSeq2_parts (by decide : 0 < 2) hr3
  obtain ⟨t₄, ht₄, regs', hlen', hrt', hother, M₄, hM₄, hRd_ok, hRd_rej⟩ :=
    sbBoundedReadInput_exec (by decide : r4 ≠ r11) (by decide : r4 ≠ r12) (by decide : r11 ≠ r12)
      hRd rg3 rfl rfl rfl M₃ hM₃ y
  have g3_4 : ∀ h, (rg3[r4.val]'h).length = W := fun _ => List.length_replicate
  rw [g3_4] at ht₄ hRd_ok hRd_rej
  have hrt3 : regsTotalLen rg3 ≤ 4 * nb + W := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hen hcn hs_le hmPad_le; omega
  have hrtC : regsTotalLen rgClean ≤ nb := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * -; omega
  have hrt1 : regsTotalLen rg1 ≤ nb := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * -; omega
  let A := 100 + (k' + nb)
  have hA_sym : k' + nb + 100 = A := Nat.add_comm _ 100
  let B := 200 + (nb + W)
  have hB_sym : nb + W + 200 = B := Nat.add_comm _ 200
  have hA : 600 ≤ A := by dsimp only [A]; clear * - hnb; omega
  have hA12 : A ≤ A ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hA23 : A ^ 2 ≤ A ^ 3 := by rw [Nat.pow_succ A 2]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hA13 : A ≤ A ^ 3 := le_trans hA12 hA23
  have hB : 700 ≤ B := by dsimp only [B]; clear * - hnb; omega
  have hB12 : B ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hnb_B : 1 ≤ nb + 1 := Nat.succ_pos nb
  have hB2_nb : B ^ 2 ≤ (nb + 1) * B ^ 2 := Nat.le_mul_of_pos_left _ hnb_B
  have hb1 : t₁ ≤ 10 ^ 2 * A := by clear * - ht₁ hrtC hA; dsimp only [A] at *; omega
  have hb2 : t₂ ≤ 10 ^ 4 * A ^ 2 := by
    have hk'n : k' ≤ nb := by dsimp only [nb]; clear * -; omega
    have hT2 : regsTotalLen rg1 + nb + 10 ≤ 2 * A := by clear * - hrt1 hk'n hA; dsimp only [A] at *; omega
    have hsq := Nat.pow_le_pow_left hT2 2
    rw [Nat.mul_pow] at hsq
    have hle : t₂ ≤ 10 ^ 3 * (regsTotalLen rg1 + nb + 10) ^ 2 := ht₂
    clear * - hle hsq; nlinarith
  have hb3 : t₃ ≤ 2 * 10 ^ 7 * A ^ 3 + 6000 * (nb + 1) * B ^ 2 := by
    rw [List.length_replicate, hA_sym] at ht₃
    change t₃ ≤ 2 * 10 ^ 7 * A ^ 3 + 3000 * (nb + 1) * W * (k' + nb + W + 100) at ht₃
    have hW_B : W ≤ B := by dsimp only [B]; clear * -; omega
    have hX_B : k' + nb + W + 100 ≤ 2 * B := by dsimp only [B, nb]; clear * -; omega
    have hmul : 3000 * (nb + 1) * W * (k' + nb + W + 100) ≤ 6000 * (nb + 1) * B ^ 2 := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (3000 * (nb + 1)) hW_B) hX_B
      rw [Nat.pow_two]; clear * - hm; nlinarith
    clear * - ht₃ hmul; omega
  have hb4 : t₄ ≤ 10 ^ 5 * B ^ 2 := by
    have hW_B : W + 2 ≤ B := by dsimp only [B]; clear * -; omega
    have hT_B : 15 * (regsTotalLen rg3 + 1) + 36 * 16 + 60 ≤ 100 * B := by
      dsimp only [B]; clear * - hrt3 hB; omega
    have hmul := Nat.mul_le_mul hW_B hT_B
    rw [Nat.pow_two]; clear * - ht₄ hmul; nlinarith
  have hA_B : A ^ 2 ≤ 4 * B ^ 2 := by
    have h1 : A ≤ 2 * B := by dsimp only [A, B, nb]; clear * -; omega
    have h2 := Nat.pow_le_pow_left h1 2; rwa [Nat.mul_pow] at h2
  rw [exits1_app] at s₁ s₂ s₃
  have hpre123 := execComp (execComp s₁ s₂) s₃
  by_cases hy : y.length ≤ W
  · simp only [hy, ↓reduceIte]
    obtain ⟨hr11_ok, hr12_ok, s₄_ok⟩ := hRd_ok hy
    obtain ⟨r4', hr4'⟩ := mkRegs16_boundedRead_eq (List.replicate k' true) (List.replicate c true)
      (List.replicate e true) (List.replicate W true) (List.replicate s true)
      (List.replicate mPad true) y.reverse regs' hlen' hr11_ok hr12_ok hother
    rw [hr4'] at s₄_ok
    have hr4'_len : r4'.length ≤ 4 * nb + W + 1 := by
      have htot := mkRegs16_totalLen (List.replicate k' true) (List.replicate c true) (List.replicate e true) []
        r4' (List.replicate s true) (List.replicate mPad true) [] [] [] [] y.reverse [] [] [] []
      rw [← hr4'] at htot; clear * - htot hrt' hrt3; omega
    have hOk1 := dlSeq_left hOk
    have hJ1 := dlSeq_right hOk
    obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := diagBranch0BuildPayload_exec hOk1 e c k M₄ hka y hy hM₄ r4' hr4'_len
    dsimp only [exits2] at s₄_ok
    rw [exits1_app] at s₅
    have hpre1234 := execComp hpre123 s₄_ok
    have hpre12345 := execComp hpre1234 s₅
    have hj := lstack_jump_exec (k := 16) (m := 2) 1 hJ1
      (stLeftTape rgEnd M₅ (FramedCallCandidate.markedInput enc))
    have hb5 : t₅ ≤ 25 * 10 ^ 6 * B ^ 2 := by
      have h5B : 5 * nb + W + 100 ≤ 5 * B := by dsimp only [B]; clear * -; omega
      have hsq := Nat.pow_le_pow_left h5B 2
      rw [Nat.mul_pow] at hsq
      have hm := Nat.mul_le_mul_left (10 ^ 6) hsq
      have ht₅' : t₅ ≤ 10 ^ 6 * (5 * nb + W + 100) ^ 2 := ht₅
      clear * - ht₅' hm; omega
    have h26 : 26 * 10 ^ 6 * B ^ 2 ≤ 10 ^ 6 * ((nb + 1) * B ^ 2) := by
      have hm := Nat.mul_le_mul_right (B ^ 2) (by clear * - hnb; omega : 26 * 10 ^ 6 ≤ 10 ^ 6 * (nb + 1))
      simpa only [Nat.mul_assoc] using hm
    refine ⟨t₁ + t₂ + t₃ + t₄ + t₅ + 1, ?_, M₅, hM₅, execComp hpre12345 hj⟩
    rw [hA_sym, hB_sym, Nat.mul_assoc (10 ^ 7) (nb + 1) (B ^ 2)]
    rw [Nat.mul_assoc 6000 (nb + 1) (B ^ 2)] at hb3
    clear * - hb1 hb2 hb3 hb4 hb5 h26 hA12 hA_B hB12 hB2_nb; omega
  · simp only [hy, ↓reduceIte]
    obtain ⟨R', s₄_rej⟩ := hRd_rej (Nat.lt_of_not_ge hy)
    dsimp only [exits2] at s₄_rej
    have hpre1234 := execComp hpre123 s₄_rej
    have hj := lstack_jump_exec (k := 16) (m := 2) 0 hRej (stLeftTape regs' M₄ R')
    refine ⟨t₁ + t₂ + t₃ + t₄ + 1, ?_, _, execComp hpre1234 hj⟩
    rw [hA_sym, hB_sym, Nat.mul_assoc (10 ^ 7) (nb + 1) (B ^ 2)]
    rw [Nat.mul_assoc 6000 (nb + 1) (B ^ 2)] at hb3
    clear * - hb1 hb2 hb3 hb4 hA12 hA_B hB12 hB2_nb; omega

private def diagBranch0Block : Block 2 :=
  (compileLStackBlock diagBranch0Prep).seq2 (jumpExit 0) paddedBaselineEvalBlock

private theorem diagBranch0Block_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed diagBranch0Block p base exits)
    (e c k M : Nat) (hka : diagA e c ≤ k) (hM : 2 ≤ M) (y : Word) :
    let n := e + c + k + 2
    let W := diagWBound (n + 1) c
    let s := diagShift (n + 1) c
    let rgClean := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
      [] [] [] [] [] [] [] [] [] [] [] [] []
    let ans := decide (y.length ≤ W ∧
      BinaryMachine.evalCode e (bmPairWord (diagWord e c (k + 1)) y) (2 ^ s) = some true)
    ∃ t ≤ 10 ^ 8 * 2 ^ n, ∃ td',
      Executes (step p) (base, stLeftTape rgClean M (y.map some)) t
        (exits (if ans then 1 else 0), td') := by
  intro n W s rgClean ans
  have hcomp := hinst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨hPrep, hJ0, hEval⟩ := hcomp
  have hn : 514 ≤ n := by dsimp only [n, diagA] at hka ⊢; clear * - hka; omega
  have hnb : 514 ≤ n + 1 := by clear * - hn; omega
  have hcn : c ≤ n + 1 := by dsimp only [n]; clear * -; omega
  have hen : e ≤ n + 1 := by dsimp only [n]; clear * -; omega
  have h_prep := diagBranch0Prep_exec hPrep e c k M hka hM y
  obtain ⟨tₚ, htₚ, hbranch⟩ := h_prep
  have hpolyW := dl_poly_mul_W_le_two_pow hn hnb (le_refl _) hcn
  have hnb_eq : e + c + (k + 1) + 2 = n + 1 := by dsimp only [n]; omega
  by_cases hy : y.length ≤ W
  · have hy' : y.length ≤ diagWBound (e + c + (k + 1) + 2) c := by rwa [hnb_eq]
    simp only [hy', ↓reduceIte] at hbranch
    obtain ⟨M', hM', sₚ⟩ := hbranch
    let wExp := (n + 1) / 3 + binLen c + 3
    let k1 := max (binLen (6 * (n + 1 + 12))) (wExp + 1)
    let k2 := binLen (e + s + 16)
    let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
    have hm2 : 2 ≤ mPad := by dsimp only [mPad]; clear * -; omega
    have hs_le : s ≤ n + 1 := dl_shift_le_nb hcn hnb
    have htight : 256 * ((BoundedAcceptance.encode e (bmPairWord (diagWord e c (k + 1)) y) s).length + 1) ^ 2 +
        (2 ^ s + 1) * (256 * (2 * e + 4) ^ 4 + 35 * e + 9 * s + 96) + 2 ≤ 2 ^ (mPad - 1) := by
      have hk1a : binLen (6 * (n + 1 + 10)) ≤ k1 := le_trans (dl_binLen_le_mono (by omega)) (le_max_left _ _)
      have hlen_u : (bmPairWord (diagWord e c (k + 1)) y).length ≤ 2 * (n + 1) + y.length + 2 := by
        simp only [bmPairWord, List.length_append, encodeDelimX_length, diagWord_length, n]; omega
      exact le_of_lt (tight_clock_lt_two_pow hlen_u hy hen hs_le hk1a (le_max_right _ _) (le_refl _) (le_refl _))
    rw [hnb_eq] at sₚ
    obtain ⟨tₑ, htₑ, td', sₑ⟩ := paddedBaselineEvalBlock_exec hEval e s mPad M'
      (bmPairWord (diagWord e c (k + 1)) y) hm2 htight
    have hcomb := execComp sₚ sₑ
    have hev_bd := dl_b0_eval_le_two_pow hn hen hcn hy
    have henc_l : (BoundedAcceptance.encode e (bmPairWord (diagWord e c (k + 1)) y) s).length =
        e + 2 * (2 * (n + 1) + y.length) + s + 8 := by
      simp only [BoundedAcceptance.encode, List.length_cons, List.length_append, unary_length,
        bmPairWord, encodeDelimX_length, diagWord_length, n]; omega
    rw [henc_l] at htₑ
    have hans : (if BinaryMachine.evalCode e (bmPairWord (diagWord e c (k + 1)) y) (2 ^ s) = some true
        then (1 : Fin 2) else 0) = (if ans then 1 else 0) := by
      dsimp only [ans]; simp only [hy, true_and, decide_eq_true_eq]
    rw [hans] at hcomb
    refine ⟨tₚ + tₑ, ?_, td', hcomb⟩
    have htₚ' : tₚ ≤ 2 * 10 ^ 7 * (2 * n + 200) ^ 3 +
        10 ^ 7 * (n + 1 + 1) * (n + 1 + diagWBound (n + 1) c + 200) ^ 2 := by
      have hk_2n : k + 1 + (n + 1) + 100 ≤ 2 * n + 200 := by dsimp only [n]; clear * -; omega
      have hcb := Nat.pow_le_pow_left hk_2n 3
      rw [hnb_eq] at htₚ; clear * - htₚ hcb; nlinarith
    have hev_bd' : (12 * mPad + 40) * 2 ^ mPad +
        20 * (e + 2 * (2 * (n + 1) + y.length) + s + 8) + 150 ≤ 2 * 2 ^ n := hev_bd
    clear * - htₚ' htₑ hpolyW hev_bd'; omega
  · have hy' : ¬ y.length ≤ diagWBound (e + c + (k + 1) + 2) c := by rwa [hnb_eq]
    simp only [hy', ↓reduceIte] at hbranch
    obtain ⟨td', sₚ⟩ := hbranch
    have sj := jumpExit_exec (0 : Fin 2) hJ0 td'
    rw [entry_of_pos (by decide : 0 < (jumpExit (k := 2) 0).len)] at sj
    have hans : ans = false := by dsimp only [ans]; simp [hy]
    rw [hans]
    refine ⟨tₚ + 1, ?_, td', execComp sₚ sj⟩
    have htₚ' : tₚ ≤ 2 * 10 ^ 7 * (2 * n + 200) ^ 3 +
        10 ^ 7 * (n + 1 + 1) * (n + 1 + diagWBound (n + 1) c + 200) ^ 2 := by
      have hk_2n : k + 1 + (n + 1) + 100 ≤ 2 * n + 200 := by dsimp only [n]; clear * -; omega
      have hcb := Nat.pow_le_pow_left hk_2n 3
      rw [hnb_eq] at htₚ; clear * - htₚ hcb; nlinarith
    have h2pow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    clear * - htₚ' hpolyW h2pow; omega

/-! ### Section 3F: Branch 1 (Exhaustive Complementation Loop) & Complete `diagProg` -/

private theorem dl_flatMap_truePair_replicate (m : Nat) :
    (List.replicate m true).flatMap (fun b => [some true, some b]) =
      List.replicate (2 * m) (some true) := by
  induction m with
  | zero => rfl
  | succ r ih =>
      simp only [List.replicate_succ, List.flatMap_cons, ih, Nat.mul_succ,
        show 2 * r + 2 = (2 * r + 1) + 1 by omega]
      rfl

private def diagCopyPushConst (rSrc rTmp : Fin 16) (b : Bool) : LStackBlock 16 1 :=
  .seq (sbCopy rSrc rTmp r15) (dlPushConstRight rTmp b)

private theorem diagCopyPushConst_exec {rSrc rTmp : Fin 16} (hST : rSrc ≠ rTmp)
    (hS15 : rSrc ≠ r15) (hT15 : rTmp ≠ r15) (b : Bool)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (diagCopyPushConst rSrc rTmp b)) p base exits)
    (regs : List Word) (hlen : regs.length = 16)
    (hT : regs[rTmp.val]'(dl_rlt hlen rTmp) = [])
    (h15 : regs[r15.val]'(dl_rlt hlen r15) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[rSrc.val]'(dl_rlt hlen rSrc)
    ∃ t ≤ 10 ^ 3 * (regsTotalLen regs + w.length + 10) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' (List.replicate w.length (some b) ++ R)) := by
  intro w
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopy_exec hST hS15 hT15 (dlSeq_left hinst) regs hlen h15 M hM R
  let rg1 := regs.set rTmp.val w
  have hc1 : regs.set rTmp.val (w ++ regs[rTmp.val]'(dl_rlt hlen rTmp)) = rg1 := by
    rw [hT, List.append_nil]
  rw [hc1] at s₁
  have hlen1 : rg1.length = 16 := by simp [rg1, hlen]
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := dlPushConstRight_exec rTmp b (dlSeq_right hinst) rg1 hlen1 M₁ hM₁ R
  have hg1 : rg1[rTmp.val]'(dl_rlt hlen1 rTmp) = w := by simp [rg1]
  have hc2 : rg1.set rTmp.val [] = regs := by
    dsimp only [rg1]; rw [List.set_set, ← hT, List.set_getElem_self]
  rw [hg1, hc2] at s₂
  rw [hg1] at ht₂
  have hrt1 : regsTotalLen rg1 ≤ regsTotalLen regs + w.length := dl_regsTotalLen_set_le regs rTmp.val w
  let T := 10 + (regsTotalLen regs + w.length)
  have hT_sym : regsTotalLen regs + w.length + 10 = T := Nat.add_comm _ 10
  have hb1 : t₁ ≤ 500 * T ^ 2 := by dsimp only [T]; clear * - ht₁; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 500 * T ^ 2 := by dsimp only [T]; clear * - ht₂ hrt1; rw [Nat.pow_two]; nlinarith
  rw [exits1_app] at s₁
  exact ⟨t₁ + t₂, by rw [hT_sym]; clear * - hb1 hb2; omega, M₂, hM₂, execComp s₁ s₂⟩

private def diagCopyPush2True (rSrc rTmp1 rTmp2 : Fin 16) : LStackBlock 16 1 :=
  .seq (sbCopy rSrc rTmp1 r15) (.seq (sbMulTo 2 rTmp1 rTmp2) (dlPushConstRight rTmp2 true))

private theorem diagCopyPush2True_exec {rSrc rTmp1 rTmp2 : Fin 16} (hS1 : rSrc ≠ rTmp1)
    (hS15 : rSrc ≠ r15) (h115 : rTmp1 ≠ r15) (h12 : rTmp1 ≠ rTmp2)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (diagCopyPush2True rSrc rTmp1 rTmp2)) p base exits)
    (regs : List Word) (hlen : regs.length = 16)
    (hT1 : regs[rTmp1.val]'(dl_rlt hlen rTmp1) = [])
    (hT2 : regs[rTmp2.val]'(dl_rlt hlen rTmp2) = [])
    (h15 : regs[r15.val]'(dl_rlt hlen r15) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[rSrc.val]'(dl_rlt hlen rSrc)
    ∃ t ≤ 2 * 10 ^ 3 * (regsTotalLen regs + 2 * w.length + 10) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' (List.replicate (2 * w.length) (some true) ++ R)) := by
  intro w
  have hr1 := dlSeq_right hinst
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopy_exec hS1 hS15 h115 (dlSeq_left hinst) regs hlen h15 M hM R
  let rg1 := regs.set rTmp1.val w
  have hc1 : regs.set rTmp1.val (w ++ regs[rTmp1.val]'(dl_rlt hlen rTmp1)) = rg1 := by
    rw [hT1, List.append_nil]
  rw [hc1] at s₁
  have hlen1 : rg1.length = 16 := by simp [rg1, hlen]
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbMulTo_exec 2 h12 (dlSeq_left hr1) rg1 hlen1 M₁ hM₁ R
  have hg1_1 : rg1[rTmp1.val]'(dl_rlt hlen1 rTmp1) = w := by simp [rg1]
  have hn12 : rTmp1.val ≠ rTmp2.val := fun h => h12 (Fin.ext h)
  have hg1_2 : rg1[rTmp2.val]'(dl_rlt hlen1 rTmp2) = [] := by
    simp only [rg1, List.getElem_set_of_ne hn12, hT2]
  let rg2 := regs.set rTmp2.val (List.replicate (2 * w.length) true)
  have hc2 : (rg1.set rTmp1.val []).set rTmp2.val
      (List.replicate (2 * (rg1[rTmp1.val]'(dl_rlt hlen1 rTmp1)).length) true ++
        rg1[rTmp2.val]'(dl_rlt hlen1 rTmp2)) = rg2 := by
    rw [hg1_1, hg1_2, List.append_nil]; dsimp only [rg1, rg2]
    rw [List.set_set, ← hT1, List.set_getElem_self]
  rw [hc2] at s₂
  rw [hg1_1] at ht₂
  have hlen2 : rg2.length = 16 := by simp [rg2, hlen]
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := dlPushConstRight_exec rTmp2 true (dlSeq_right hr1) rg2 hlen2 M₂ hM₂ R
  have hg2_2 : rg2[rTmp2.val]'(dl_rlt hlen2 rTmp2) = List.replicate (2 * w.length) true := by simp [rg2]
  have hc3 : rg2.set rTmp2.val [] = regs := by
    dsimp only [rg2]; rw [List.set_set, ← hT2, List.set_getElem_self]
  rw [hg2_2, List.length_replicate, hc3] at s₃
  rw [hg2_2, List.length_replicate] at ht₃
  have hrt1 : regsTotalLen rg1 ≤ regsTotalLen regs + w.length := dl_regsTotalLen_set_le regs rTmp1.val w
  have hrt2 : regsTotalLen rg2 ≤ regsTotalLen regs + 2 * w.length := by
    simpa only [List.length_replicate] using
      dl_regsTotalLen_set_le regs rTmp2.val (List.replicate (2 * w.length) true)
  let T := 10 + (regsTotalLen regs + 2 * w.length)
  have hT_sym : regsTotalLen regs + 2 * w.length + 10 = T := Nat.add_comm _ 10
  have hb1 : t₁ ≤ 500 * T ^ 2 := by dsimp only [T]; clear * - ht₁; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 500 * T ^ 2 := by dsimp only [T]; clear * - ht₂ hrt1; rw [Nat.pow_two]; nlinarith
  have hb3 : t₃ ≤ 500 * T ^ 2 := by dsimp only [T]; clear * - ht₃ hrt2; rw [Nat.pow_two]; nlinarith
  rw [exits1_app] at s₁ s₂
  exact ⟨t₁ + t₂ + t₃, by rw [hT_sym]; clear * - hb1 hb2 hb3; omega, M₃, hM₃,
    execComp (execComp s₁ s₂) s₃⟩

private def diagCopyPushDelimTrue (rSrc rTmp : Fin 16) (b : Bool) : LStackBlock 16 1 :=
  .seq (sbCopy rSrc rTmp r15) (dlPushConstDelimTruePairs rTmp b)

private theorem diagCopyPushDelimTrue_exec {rSrc rTmp : Fin 16} (hST : rSrc ≠ rTmp)
    (hS15 : rSrc ≠ r15) (hT15 : rTmp ≠ r15) (b : Bool)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (diagCopyPushDelimTrue rSrc rTmp b)) p base exits)
    (regs : List Word) (hlen : regs.length = 16)
    (hT : regs[rTmp.val]'(dl_rlt hlen rTmp) = [])
    (h15 : regs[r15.val]'(dl_rlt hlen r15) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[rSrc.val]'(dl_rlt hlen rSrc)
    ∃ t ≤ 2 * 10 ^ 3 * (regsTotalLen regs + w.length + 10) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M'
          ((List.replicate w.length b).flatMap (fun d => [some true, some true, some true, some d]) ++ R)) := by
  intro w
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopy_exec hST hS15 hT15 (dlSeq_left hinst) regs hlen h15 M hM R
  let rg1 := regs.set rTmp.val w
  have hc1 : regs.set rTmp.val (w ++ regs[rTmp.val]'(dl_rlt hlen rTmp)) = rg1 := by
    rw [hT, List.append_nil]
  rw [hc1] at s₁
  have hlen1 : rg1.length = 16 := by simp [rg1, hlen]
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ :=
    dlPushConstDelimTruePairs_exec rTmp b (dlSeq_right hinst) rg1 hlen1 M₁ hM₁ R
  have hg1 : rg1[rTmp.val]'(dl_rlt hlen1 rTmp) = w := by simp [rg1]
  have hc2 : rg1.set rTmp.val [] = regs := by
    dsimp only [rg1]; rw [List.set_set, ← hT, List.set_getElem_self]
  rw [hg1, hc2] at s₂
  rw [hg1] at ht₂
  have hrt1 : regsTotalLen rg1 ≤ regsTotalLen regs + w.length := dl_regsTotalLen_set_le regs rTmp.val w
  let T := 10 + (regsTotalLen regs + w.length)
  have hT_sym : regsTotalLen regs + w.length + 10 = T := Nat.add_comm _ 10
  have hb1 : t₁ ≤ 500 * T ^ 2 := by dsimp only [T]; clear * - ht₁; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 10 ^ 3 * T ^ 2 := by dsimp only [T]; clear * - ht₂ hrt1; rw [Nat.pow_two]; nlinarith
  rw [exits1_app] at s₁
  exact ⟨t₁ + t₂, by rw [hT_sym]; clear * - hb1 hb2; omega, M₂, hM₂, execComp s₁ s₂⟩

private def diagCopyPushWordTrue (rSrc rTmp1 rTmp2 : Fin 16) : LStackBlock 16 1 :=
  .seq (sbCopy rSrc rTmp1 r15) (.seq (sbRevMove rTmp1 rTmp2) (sbRevPushMarkedPairsRight rTmp2))

private theorem diagCopyPushWordTrue_exec {rSrc rTmp1 rTmp2 : Fin 16} (hS1 : rSrc ≠ rTmp1)
    (hS15 : rSrc ≠ r15) (h115 : rTmp1 ≠ r15) (h12 : rTmp1 ≠ rTmp2)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (diagCopyPushWordTrue rSrc rTmp1 rTmp2)) p base exits)
    (regs : List Word) (hlen : regs.length = 16)
    (hT1 : regs[rTmp1.val]'(dl_rlt hlen rTmp1) = [])
    (hT2 : regs[rTmp2.val]'(dl_rlt hlen rTmp2) = [])
    (h15 : regs[r15.val]'(dl_rlt hlen r15) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[rSrc.val]'(dl_rlt hlen rSrc)
    ∃ t ≤ 2 * 10 ^ 3 * (regsTotalLen regs + w.length + 10) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' (w.flatMap (fun b => [some true, some b]) ++ R)) := by
  intro w
  have hr1 := dlSeq_right hinst
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopy_exec hS1 hS15 h115 (dlSeq_left hinst) regs hlen h15 M hM R
  let rg1 := regs.set rTmp1.val w
  have hc1 : regs.set rTmp1.val (w ++ regs[rTmp1.val]'(dl_rlt hlen rTmp1)) = rg1 := by
    rw [hT1, List.append_nil]
  rw [hc1] at s₁
  have hlen1 : rg1.length = 16 := by simp [rg1, hlen]
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbRevMove_exec h12 (dlSeq_left hr1) rg1 hlen1 M₁ hM₁ R
  have hg1_1 : rg1[rTmp1.val]'(dl_rlt hlen1 rTmp1) = w := by simp [rg1]
  have hn12 : rTmp1.val ≠ rTmp2.val := fun h => h12 (Fin.ext h)
  have hg1_2 : rg1[rTmp2.val]'(dl_rlt hlen1 rTmp2) = [] := by
    simp only [rg1, List.getElem_set_of_ne hn12, hT2]
  let rg2 := regs.set rTmp2.val w.reverse
  have hc2 : (rg1.set rTmp1.val []).set rTmp2.val
      ((rg1[rTmp1.val]'(dl_rlt hlen1 rTmp1)).reverse ++ rg1[rTmp2.val]'(dl_rlt hlen1 rTmp2)) = rg2 := by
    rw [hg1_1, hg1_2, List.append_nil]; dsimp only [rg1, rg2]
    rw [List.set_set, ← hT1, List.set_getElem_self]
  rw [hc2] at s₂
  rw [hg1_1] at ht₂
  have hlen2 : rg2.length = 16 := by simp [rg2, hlen]
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbRevPushMarkedPairsRight_exec rTmp2 (dlSeq_right hr1) rg2 hlen2 M₂ hM₂ R
  have hg2_2 : rg2[rTmp2.val]'(dl_rlt hlen2 rTmp2) = w.reverse := by simp [rg2]
  have hc3 : rg2.set rTmp2.val [] = regs := by
    dsimp only [rg2]; rw [List.set_set, ← hT2, List.set_getElem_self]
  rw [hg2_2, List.reverse_reverse, hc3] at s₃
  rw [hg2_2, List.length_reverse] at ht₃
  have hrt1 : regsTotalLen rg1 ≤ regsTotalLen regs + w.length := dl_regsTotalLen_set_le regs rTmp1.val w
  have hrt2 : regsTotalLen rg2 ≤ regsTotalLen regs + w.length := by
    simpa only [List.length_reverse] using dl_regsTotalLen_set_le regs rTmp2.val w.reverse
  let T := 10 + (regsTotalLen regs + w.length)
  have hT_sym : regsTotalLen regs + w.length + 10 = T := Nat.add_comm _ 10
  have hb1 : t₁ ≤ 500 * T ^ 2 := by dsimp only [T]; clear * - ht₁; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 500 * T ^ 2 := by dsimp only [T]; clear * - ht₂ hrt1; rw [Nat.pow_two]; nlinarith
  have hb3 : t₃ ≤ 500 * T ^ 2 := by dsimp only [T]; clear * - ht₃ hrt2; rw [Nat.pow_two]; nlinarith
  rw [exits1_app] at s₁ s₂
  exact ⟨t₁ + t₂ + t₃, by rw [hT_sym]; clear * - hb1 hb2 hb3; omega, M₃, hM₃,
    execComp (execComp s₁ s₂) s₃⟩

private def diagB1PushULen : LStackBlock 16 1 :=
  .seq (diagPrepNbDst r8)
    (.seq (sbMulTo 2 r8 r9)
      (.seq (sbPushUnary r9 2)
        (.seq (sbCopy r11 r9 r15)
          (.seq (sbMulTo 2 r9 r8) (dlPushConstRight r8 true)))))

private theorem diagB1PushULen_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagB1PushULen) p base exits)
    (a c e W s hPad : Nat) (y : Word) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let na := e + c + a + 2
    let uLen := 2 * na + y.length + 2
    let rg := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
      (List.replicate W true) (List.replicate s true) [] (List.replicate hPad true) [] [] [] y [] [] [] []
    ∃ t ≤ 10 ^ 5 * (regsTotalLen rg + uLen + 10) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rg M R) t
        (exits 0, stLeftTape rg M' (List.replicate (2 * uLen) (some true) ++ R)) := by
  intro na uLen rg
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1; have hr3 := dlSeq_right hr2
  have hr4 := dlSeq_right hr3; have hr5 := dlSeq_right hr4
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := diagPrepNbDst_exec (by decide : r0 ≠ r8) (by decide : r1 ≠ r8)
    (by decide : r2 ≠ r8) (by decide : r8 ≠ r15) (dlSeq_left hinst) rg rfl a e c M
    rfl rfl rfl rfl rfl hM R
  let rg1 := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
    (List.replicate W true) (List.replicate s true) [] (List.replicate hPad true)
    (List.replicate na true) [] [] y [] [] [] []
  have hc1 : rg.set r8.val (List.replicate na true) = rg1 := rfl
  rw [hc1] at s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbMulTo_exec 2 (by decide : r8 ≠ r9) (dlSeq_left hr1) rg1 rfl M₁ hM₁ R
  let rg2 := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
    (List.replicate W true) (List.replicate s true) [] (List.replicate hPad true)
    [] (List.replicate (2 * na) true) [] y [] [] [] []
  have g1_8 : ∀ ha, rg1[r8.val]'ha = List.replicate na true := fun _ => rfl
  have g1_9 : ∀ hb, rg1[r9.val]'hb = [] := fun _ => rfl
  have hc2 : ∀ ha hb, (rg1.set r8.val []).set r9.val
      (List.replicate (2 * (rg1[r8.val]'ha).length) true ++ rg1[r9.val]'hb) = rg2 := fun ha hb => by
    rw [g1_8 ha, g1_9 hb, List.length_replicate, List.append_nil]; rfl
  rw [hc2] at s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbPushUnary_exec r9 2 (dlSeq_left hr2) rg2 rfl M₂ hM₂ R
  let rg3 := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
    (List.replicate W true) (List.replicate s true) [] (List.replicate hPad true)
    [] (List.replicate (2 * na + 2) true) [] y [] [] [] []
  have g2_9 : ∀ ha, rg2[r9.val]'ha = List.replicate (2 * na) true := fun _ => rfl
  have hc3 : ∀ ha, rg2.set r9.val (List.replicate 2 true ++ rg2[r9.val]'ha) = rg3 := fun ha => by
    rw [g2_9 ha, ← List.replicate_add, show 2 + 2 * na = 2 * na + 2 by omega]; rfl
  rw [hc3] at s₃
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbCopy_exec (by decide : r11 ≠ r9) (by decide : r11 ≠ r15)
    (by decide : r9 ≠ r15) (dlSeq_left hr3) rg3 rfl rfl M₃ hM₃ R
  let rg4 := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
    (List.replicate W true) (List.replicate s true) [] (List.replicate hPad true)
    [] (y ++ List.replicate (2 * na + 2) true) [] y [] [] [] []
  have g3_11 : ∀ ha, rg3[r11.val]'ha = y := fun _ => rfl
  have g3_9 : ∀ hb, rg3[r9.val]'hb = List.replicate (2 * na + 2) true := fun _ => rfl
  have hc4 : ∀ ha hb, rg3.set r9.val (rg3[r11.val]'ha ++ rg3[r9.val]'hb) = rg4 := fun ha hb => by
    rw [g3_11 ha, g3_9 hb]; rfl
  rw [hc4] at s₄
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := sbMulTo_exec 2 (by decide : r9 ≠ r8) (dlSeq_left hr4) rg4 rfl M₄ hM₄ R
  let rg5 := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
    (List.replicate W true) (List.replicate s true) [] (List.replicate hPad true)
    (List.replicate (2 * uLen) true) [] [] y [] [] [] []
  have g4_9 : ∀ ha, rg4[r9.val]'ha = y ++ List.replicate (2 * na + 2) true := fun _ => rfl
  have g4_8 : ∀ hb, rg4[r8.val]'hb = [] := fun _ => rfl
  have hlen4 : (y ++ List.replicate (2 * na + 2) true).length = uLen := by
    simp only [List.length_append, List.length_replicate, uLen]; omega
  have hc5 : ∀ ha hb, (rg4.set r9.val []).set r8.val
      (List.replicate (2 * (rg4[r9.val]'ha).length) true ++ rg4[r8.val]'hb) = rg5 := fun ha hb => by
    rw [g4_9 ha, g4_8 hb, hlen4, List.append_nil]; rfl
  rw [hc5] at s₅
  obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := dlPushConstRight_exec r8 true hr5 rg5 rfl M₅ hM₅ R
  have g5_8 : ∀ ha, rg5[r8.val]'ha = List.replicate (2 * uLen) true := fun _ => rfl
  have hc6 : rg5.set r8.val [] = rg := rfl
  rw [g5_8, List.length_replicate, hc6] at s₆
  rw [g5_8, List.length_replicate] at ht₆
  let T := 10 + (regsTotalLen rg + uLen)
  have hT_sym : regsTotalLen rg + uLen + 10 = T := Nat.add_comm _ 10
  have hna_u : na ≤ uLen := by dsimp only [uLen]; omega
  have hy_u : y.length ≤ uLen := by dsimp only [uLen]; omega
  have hrt1 : regsTotalLen rg1 ≤ 2 * T := by
    have := dl_regsTotalLen_set_le rg r8.val (List.replicate na true)
    simp only [List.length_replicate] at this
    change regsTotalLen rg1 ≤ _ at this; dsimp only [T]; clear * - this hna_u; omega
  have hrt2 : regsTotalLen rg2 ≤ 2 * T := by
    have := dl_regsTotalLen_set_le rg r9.val (List.replicate (2 * na) true)
    simp only [List.length_replicate] at this
    change regsTotalLen rg2 ≤ _ at this; dsimp only [T, uLen]; clear * - this; omega
  have hrt3 : regsTotalLen rg3 ≤ 2 * T := by
    have := dl_regsTotalLen_set_le rg r9.val (List.replicate (2 * na + 2) true)
    simp only [List.length_replicate] at this
    change regsTotalLen rg3 ≤ _ at this; dsimp only [T, uLen]; clear * - this; omega
  have hrt4 : regsTotalLen rg4 ≤ 2 * T := by
    have := dl_regsTotalLen_set_le rg r9.val (y ++ List.replicate (2 * na + 2) true)
    rw [hlen4] at this; change regsTotalLen rg4 ≤ _ at this; dsimp only [T]; clear * - this; omega
  have hrt5 : regsTotalLen rg5 ≤ 3 * T := by
    have := dl_regsTotalLen_set_le rg r8.val (List.replicate (2 * uLen) true)
    simp only [List.length_replicate] at this
    change regsTotalLen rg5 ≤ _ at this; dsimp only [T]; clear * - this; omega
  have hT12 : T ≤ T ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by dsimp only [T]; omega)
  have hb1 : t₁ ≤ 2 * 10 ^ 3 * T ^ 2 := by
    have h1 : regsTotalLen rg + na + 10 ≤ T := by dsimp only [T]; clear * - hna_u; omega
    have hsq := Nat.pow_le_pow_left h1 2
    have hle : t₁ ≤ 10 ^ 3 * (regsTotalLen rg + na + 10) ^ 2 := ht₁
    clear * - hle hsq; nlinarith
  have hb2 : t₂ ≤ 2 * 10 ^ 3 * T ^ 2 := by
    rw [g1_8, List.length_replicate] at ht₂
    dsimp only [T] at hrt1 ⊢; clear * - ht₂ hrt1 hna_u; rw [Nat.pow_two]; nlinarith
  have hb3 : t₃ ≤ 10 ^ 3 * T := by dsimp only [T] at hrt2 ⊢; clear * - ht₃ hrt2; omega
  have hb4 : t₄ ≤ 2 * 10 ^ 3 * T ^ 2 := by
    rw [g3_11] at ht₄
    dsimp only [T] at hrt3 ⊢; clear * - ht₄ hrt3 hy_u; rw [Nat.pow_two]; nlinarith
  have hb5 : t₅ ≤ 2 * 10 ^ 3 * T ^ 2 := by
    rw [g4_9, hlen4] at ht₅
    dsimp only [T] at hrt4 ⊢; clear * - ht₅ hrt4; rw [Nat.pow_two]; nlinarith
  have hb6 : t₆ ≤ 2 * 10 ^ 3 * T ^ 2 := by
    dsimp only [T] at hrt5 ⊢; clear * - ht₆ hrt5; rw [Nat.pow_two]; nlinarith
  rw [exits1_app] at s₁ s₂ s₃ s₄ s₅
  exact ⟨t₁ + t₂ + t₃ + t₄ + t₅ + t₆,
    by rw [hT_sym]; clear * - hb1 hb2 hb3 hb4 hb5 hb6 hT12; omega, M₆, hM₆,
    execComp (execComp (execComp (execComp (execComp s₁ s₂) s₃) s₄) s₅) s₆⟩

private theorem mkRegs16_get0 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Word)
    (h : r0.val < (mkRegs16 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15).length) :
    getElem (mkRegs16 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) r0.val h = v0 := rfl

private def diagBranch1Setup : LStackBlock 16 1 :=
  .seq (sbClear r0)
    (.seq (sbCopy r1 r0 r15)
      (.seq (sbCopy r2 r0 r15)
        (.seq (sbPushUnary r0 256)
          (.seq (sbPushUnary r0 256)
            (.seq (diagPrepNbDst r3)
              (.seq diagComputeParamsBlock
                (.seq (sbUnaryPow2 r6 r7 r15)
                  (.seq (sbPushUnary r8 1) (sbSubClamp r7 r8)))))))))

private theorem dl_b1_mPad_le (e c : Nat) :
    let a := diagA e c
    let na := e + c + a + 2
    let wExp := na / 3 + binLen c + 3
    let s := diagShift na c
    let k1 := max (binLen (6 * (na + 12))) (wExp + 1)
    let k2 := binLen (e + s + 16)
    let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
    mPad ≤ na ∧ 2 ≤ mPad ∧ s ≤ na ∧ diagWBound na c ≤ 2 ^ mPad ∧ na ≤ 2 ^ mPad ∧
      mPad + 486 ≤ diagM e c ∧ 2 ^ mPad ≤ diagB e c := by
  intro a na wExp s k1 k2 mPad
  have hna : 514 ≤ na := by dsimp only [na, a, diagA]; omega
  have hen : e ≤ na := by dsimp only [na, a, diagA]; omega
  have hcn : c ≤ na := by dsimp only [na, a, diagA]; omega
  have hs_le : s ≤ na := dl_shift_le_nb hcn hna
  obtain ⟨h24, h10⟩ := dl_twentyFour_binLen hna
  have hbc : binLen c ≤ binLen (na + 1) := dl_binLen_le_mono (by omega)
  have hna_lt : na + 2 ≤ 2 ^ binLen (na + 1) := lt_two_pow_binLen (na + 1)
  have hk1a : binLen (6 * (na + 12)) ≤ binLen (na + 1) + 3 := by
    refine dl_binLen_le_of_lt_two_pow (by omega) ?_
    rw [Nat.pow_add, show 2 ^ 3 = 8 by rfl, Nat.mul_comm _ 8]; clear * - hna hna_lt; omega
  have hk2 : k2 ≤ binLen (na + 1) + 2 := by
    refine dl_binLen_le_of_lt_two_pow (by omega) ?_
    rw [Nat.pow_add, show 2 ^ 2 = 4 by rfl, Nat.mul_comm _ 4]; clear * - hna hen hs_le hna_lt; omega
  have hk1_ub : k1 ≤ na / 3 + binLen (na + 1) + 4 := by dsimp only [k1, wExp]; clear * - hk1a hbc; omega
  have hmPad_le : mPad ≤ na := by
    dsimp only [mPad, s, diagShift] at hk1_ub hk2 h24 h10 hbc hna ⊢
    clear * - hk1_ub hk2 h24 h10 hbc hna; omega
  have hm2 : 2 ≤ mPad := by dsimp only [mPad]; omega
  have hW_le : diagWBound na c ≤ 2 ^ mPad := by
    refine Nat.pow_le_pow_right (by decide) ?_
    dsimp only [mPad, k1, wExp]; omega
  have hna_pow : na ≤ 2 ^ mPad := by
    have h1 : na ≤ 2 ^ binLen (na + 1) := by clear * - hna_lt; omega
    have h2 : binLen (na + 1) ≤ mPad := by
      have := dl_binLen_le_mono (by omega : na + 1 ≤ 6 * (na + 12))
      dsimp only [mPad, k1]; clear * - this; omega
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) h2)
  have hgap : mPad + 486 ≤ diagM e c := by
    dsimp only [diagM, na, a, diagA] at hmPad_le ⊢; clear * - hmPad_le; omega
  have hB_le : 2 ^ mPad ≤ diagB e c := Nat.pow_le_pow_right (by decide) (by clear * - hgap; omega)
  exact ⟨hmPad_le, hm2, hs_le, hW_le, hna_pow, hgap, hB_le⟩

private theorem diagBranch1Setup_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagBranch1Setup) p base exits)
    (e c M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let k := diagB e c
    let n := e + c + k + 2
    let a := diagA e c
    let na := e + c + a + 2
    let W := diagWBound na c
    let s := diagShift na c
    let wExp := na / 3 + binLen c + 3
    let k1 := max (binLen (6 * (na + 12))) (wExp + 1)
    let k2 := binLen (e + s + 16)
    let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
    let rgClean := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
      [] [] [] [] [] [] [] [] [] [] [] [] []
    let rgLoop0 := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
      (List.replicate W true) (List.replicate s true) [] (List.replicate (2 ^ mPad - 1) true)
      [] [] [] [] [] [] [] []
    ∃ t ≤ 10 ^ 8 * (n + 200) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rgClean M R) t (exits 0, stLeftTape rgLoop0 M' R) := by
  intro k n a na W s wExp k1 k2 mPad rgClean rgLoop0
  obtain ⟨hmPad_le, hm2, hs_le, hW_le, hna_pow, hgap, hB_le⟩ := dl_b1_mPad_le e c
  have hmPad_le' : mPad ≤ na := hmPad_le
  have hs_le' : s ≤ na := hs_le
  have hW_le' : W ≤ 2 ^ mPad := hW_le
  have hna_pow' : na ≤ 2 ^ mPad := hna_pow
  have hgap' : mPad + 486 ≤ diagM e c := hgap
  have hB_le' : 2 ^ mPad ≤ k := hB_le
  have hna : 514 ≤ na := by dsimp only [na, a, diagA]; omega
  have hen : e ≤ na := by dsimp only [na, a, diagA]; omega
  have hcn : c ≤ na := by dsimp only [na, a, diagA]; omega
  have hna_eq : a + c + e ≤ na := by dsimp only [na]; omega
  have h2m_n : 2 ^ mPad ≤ n := by dsimp only [n]; clear * - hB_le'; omega
  have hna_n : na ≤ n := le_trans hna_pow' h2m_n
  have h2na_n : 2 * na ≤ n := by
    have h2m : 2 * 2 ^ mPad ≤ k := by
      rw [show 2 * 2 ^ mPad = 2 ^ (mPad + 1) by rw [Nat.pow_succ 2 mPad, Nat.mul_comm]]
      exact Nat.pow_le_pow_right (by decide) (by clear * - hgap'; omega)
    dsimp only [n]; clear * - hna_pow' h2m; omega
  have hW_n : W ≤ n := le_trans hW_le' h2m_n
  have ha_na : a ≤ na := by dsimp only [na]; omega
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1; have hr3 := dlSeq_right hr2
  have hr3b := dlSeq_right hr3; have hr4 := dlSeq_right hr3b; have hr5 := dlSeq_right hr4
  have hr6 := dlSeq_right hr5; have hr7 := dlSeq_right hr6; have hr8 := dlSeq_right hr7
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbClear_exec r0 (dlSeq_left hinst) rgClean rfl M hM R
  let rg1 := mkRegs16 [] (List.replicate c true) (List.replicate e true) [] [] [] [] [] [] [] [] [] [] [] [] []
  have hc1 : rgClean.set r0.val [] = rg1 := rfl
  rw [hc1] at s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbCopy_exec (by decide : r1 ≠ r0) (by decide : r1 ≠ r15)
    (by decide : r0 ≠ r15) (dlSeq_left hr1) rg1 rfl rfl M₁ hM₁ R
  let rg2 := mkRegs16 (List.replicate c true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] [] [] [] [] [] []
  have g1_1 : ∀ ha, rg1[r1.val]'ha = List.replicate c true := fun _ => rfl
  have g1_0 : ∀ hb, rg1[r0.val]'hb = [] := fun _ => rfl
  have hc2 : ∀ ha hb, rg1.set r0.val (rg1[r1.val]'ha ++ rg1[r0.val]'hb) = rg2 := fun ha hb => by
    rw [g1_1 ha, g1_0 hb, List.append_nil]; rfl
  rw [hc2] at s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbCopy_exec (by decide : r2 ≠ r0) (by decide : r2 ≠ r15)
    (by decide : r0 ≠ r15) (dlSeq_left hr2) rg2 rfl rfl M₂ hM₂ R
  let rg3 := mkRegs16 (List.replicate (e + c) true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] [] [] [] [] [] []
  have g2_2 : ∀ ha, rg2[r2.val]'ha = List.replicate e true := fun _ => rfl
  have g2_0 : ∀ hb, rg2[r0.val]'hb = List.replicate c true := fun _ => rfl
  have hc3 : ∀ ha hb, rg2.set r0.val (rg2[r2.val]'ha ++ rg2[r0.val]'hb) = rg3 := fun ha hb => by
    rw [g2_2 ha, g2_0 hb, ← List.replicate_add]; rfl
  rw [hc3] at s₃
  obtain ⟨t₄a, ht₄a, M₄a, hM₄a, s₄a⟩ := sbPushUnary_exec r0 256 (dlSeq_left hr3) rg3 rfl M₃ hM₃ R
  let rg3b := mkRegs16 (List.replicate (256 + (e + c)) true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] [] [] [] [] [] []
  have g3_0 : ∀ ha, rg3[r0.val]'ha = List.replicate (e + c) true := fun _ => rfl
  have hc4a : ∀ ha, rg3.set r0.val (List.replicate 256 true ++ rg3[r0.val]'ha) = rg3b := fun ha => by
    rw [g3_0 ha, ← List.replicate_add]; rfl
  rw [hc4a] at s₄a
  obtain ⟨t₄b, ht₄b, M₄, hM₄, s₄b⟩ := sbPushUnary_exec r0 256 (dlSeq_left hr3b) rg3b rfl M₄a hM₄a R
  let rg4 := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] [] [] [] [] [] []
  have g3b_0 : ∀ ha, rg3b[r0.val]'ha = List.replicate (256 + (e + c)) true := fun _ => rfl
  have hc4b : ∀ ha, rg3b.set r0.val (List.replicate 256 true ++ rg3b[r0.val]'ha) = rg4 := fun ha => by
    rw [g3b_0 ha, ← List.replicate_add, show 256 + (256 + (e + c)) = a by dsimp only [a, diagA]; omega]; rfl
  rw [hc4b] at s₄b
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := diagPrepNbDst_exec (by decide : r0 ≠ r3) (by decide : r1 ≠ r3)
    (by decide : r2 ≠ r3) (by decide : r3 ≠ r15) (dlSeq_left hr4) rg4 rfl a e c M₄
    rfl rfl rfl rfl rfl hM₄ R
  let rg5 := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true)
    (List.replicate na true) [] [] [] [] [] [] [] [] [] [] [] []
  have hc5 : rg4.set r3.val (List.replicate na true) = rg5 := rfl
  rw [hc5] at s₅
  obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := diagComputeParamsBlock_exec (dlSeq_left hr5)
    (List.replicate a true) e c na M₅ hcn hen (by clear * - hna; omega) hM₅ R
  let rg6 := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
    (List.replicate W true) (List.replicate s true) (List.replicate mPad true) [] [] [] [] [] [] [] [] []
  obtain ⟨t₇, ht₇, M₇, hM₇, s₇⟩ := sbUnaryPow2_exec (by decide : r6 ≠ r7) (by decide : r6 ≠ r15)
    (by decide : r7 ≠ r15) (dlSeq_left hr6) rg6 rfl rfl rfl M₆ hM₆ R
  let rg7 := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
    (List.replicate W true) (List.replicate s true) [] (List.replicate (2 ^ mPad) true)
    [] [] [] [] [] [] [] []
  have g6_6 : ∀ ha, rg6[r6.val]'ha = List.replicate mPad true := fun _ => rfl
  have hc7 : ∀ ha, (rg6.set r6.val []).set r7.val (List.replicate (2 ^ (rg6[r6.val]'ha).length) true) =
      rg7 := fun ha => by rw [g6_6 ha, List.length_replicate]; rfl
  rw [hc7] at s₇
  obtain ⟨t₈, ht₈, M₈, hM₈, s₈⟩ := sbPushUnary_exec r8 1 (dlSeq_left hr7) rg7 rfl M₇ hM₇ R
  let rg8 := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
    (List.replicate W true) (List.replicate s true) [] (List.replicate (2 ^ mPad) true)
    (List.replicate 1 true) [] [] [] [] [] [] []
  have hc8 : ∀ ha, rg7.set r8.val (List.replicate 1 true ++ rg7[r8.val]'ha) = rg8 := fun ha => by
    have g : rg7[r8.val]'ha = [] := rfl
    rw [g, List.append_nil]; rfl
  rw [hc8] at s₈
  obtain ⟨t₉, ht₉, M₉, hM₉, s₉⟩ := sbSubClamp_exec (by decide : r7 ≠ r8) hr8 rg8 rfl M₈ hM₈ R
  have g8_7 : ∀ ha, rg8[r7.val]'ha = List.replicate (2 ^ mPad) true := fun _ => rfl
  have g8_8 : ∀ hb, rg8[r8.val]'hb = List.replicate 1 true := fun _ => rfl
  have hc9 : ∀ ha hb, (rg8.set r7.val ((rg8[r7.val]'ha).drop (rg8[r8.val]'hb).length)).set r8.val [] =
      rgLoop0 := fun ha hb => by
    rw [g8_7 ha, g8_8 hb, List.length_replicate, dl_drop_replicate]; rfl
  rw [hc9] at s₉
  -- Arithmetic bounds in terms of opaque N = 200 + n (avoids unfolding `diagB` inside `omega`)
  obtain ⟨N, hN_eq⟩ : ∃ N, N = 200 + n := ⟨_, rfl⟩
  have hN_sym : n + 200 = N := by rw [hN_eq]; exact Nat.add_comm _ 200
  have hN : 700 ≤ N := by clear * - hN_eq hna hna_n; omega
  have hN12 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hN23 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ N 2]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hN13 : N ≤ N ^ 3 := le_trans hN12 hN23
  have hkN : k ≤ N := by
    have h : k ≤ n := by dsimp only [n]; omega
    clear * - h hN_eq; omega
  have heN : e ≤ N := by
    have h : e ≤ n := by dsimp only [n]; omega
    clear * - h hN_eq; omega
  have hcN : c ≤ N := by
    have h : c ≤ n := by dsimp only [n]; omega
    clear * - h hN_eq; omega
  have hceN : e + c ≤ N := by
    have h : e + c ≤ n := by dsimp only [n]; omega
    clear * - h hN_eq; omega
  have hnaN : na ≤ N := by clear * - hna_n hN_eq; omega
  have hW_N : W ≤ N := by clear * - hW_n hN_eq; omega
  have h2m_N : 2 ^ mPad ≤ N := by clear * - h2m_n hN_eq; omega
  have hrtC : regsTotalLen rgClean ≤ N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    have h1 : k + c + e ≤ n := by dsimp only [n]; omega
    clear * - h1 hN_eq; omega
  have hrt1 : regsTotalLen rg1 ≤ N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    have h1 : c + e ≤ n := by dsimp only [n]; omega
    clear * - h1 hN_eq; omega
  have hrt2 : regsTotalLen rg2 ≤ 2 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hceN hcN; omega
  have hrt3 : regsTotalLen rg3 ≤ 2 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hceN; omega
  have hrt3b : regsTotalLen rg3b ≤ 3 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hceN hN; omega
  have hrt4 : regsTotalLen rg4 ≤ 2 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hna_eq hnaN; omega
  have hrt6 : regsTotalLen rg6 ≤ 5 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hna_eq hW_N hs_le' hmPad_le' hnaN; omega
  have hrt7 : regsTotalLen rg7 ≤ 5 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hna_eq hW_N hs_le' h2m_N hnaN; omega
  have hrt8 : regsTotalLen rg8 ≤ 6 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hna_eq hW_N hs_le' h2m_N hnaN hN; omega
  have hb1 : t₁ ≤ 10 ^ 3 * N ^ 2 := by
    rw [mkRegs16_get0, List.length_replicate] at ht₁
    clear * - ht₁ hrtC hkN hN; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 10 ^ 3 * N ^ 2 := by
    rw [g1_1, List.length_replicate] at ht₂
    clear * - ht₂ hrt1 hcN hN; rw [Nat.pow_two]; nlinarith
  have hb3 : t₃ ≤ 10 ^ 3 * N ^ 2 := by
    rw [g2_2, List.length_replicate] at ht₃
    clear * - ht₃ hrt2 heN hN; rw [Nat.pow_two]; nlinarith
  have hb4a : t₄a ≤ 10 ^ 5 * N := by clear * - ht₄a hrt3 hN; omega
  have hb4b : t₄b ≤ 10 ^ 5 * N := by clear * - ht₄b hrt3b hN; omega
  have hb5 : t₅ ≤ 2 * 10 ^ 4 * N ^ 2 := by
    have h1 : regsTotalLen rg4 + na + 10 ≤ 4 * N := by clear * - hrt4 hnaN hN; omega
    have hsq := Nat.pow_le_pow_left h1 2; rw [Nat.mul_pow] at hsq
    have hle : t₅ ≤ 10 ^ 3 * (regsTotalLen rg4 + na + 10) ^ 2 := ht₅
    clear * - hle hsq; nlinarith
  have hb6 : t₆ ≤ 3 * 10 ^ 7 * N ^ 3 := by
    rw [List.length_replicate] at ht₆
    change t₆ ≤ 2 * 10 ^ 7 * (a + na + 100) ^ 3 + 3000 * (na + 1) * W * (a + na + W + 100) at ht₆
    have h1 : a + na + 100 ≤ N := by clear * - ha_na h2na_n hN_eq; omega
    have hcb := Nat.pow_le_pow_left h1 3
    have hna_N : na + 1 ≤ N := by clear * - hna_n hN_eq; omega
    have hsum : a + na + W + 100 ≤ 2 * N := by clear * - h1 hW_N; omega
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul hna_N hW_N) hsum
    have hpow3 : N * N * (2 * N) = 2 * N ^ 3 := by ring
    rw [hpow3] at hm1
    have hm2 := Nat.mul_le_mul_left 3000 hm1
    rw [← Nat.mul_assoc 3000, ← Nat.mul_assoc 3000] at hm2
    clear * - ht₆ hcb hm2; omega
  have hb7 : t₇ ≤ 10 ^ 6 * N ^ 3 := by
    rw [g6_6, List.length_replicate] at ht₇
    obtain ⟨Tp, hTp_eq⟩ : ∃ Tp, Tp = regsTotalLen rg6 + 2 ^ mPad := ⟨_, rfl⟩
    have hTp : Tp ≤ 6 * N := by clear * - hTp_eq hrt6 h2m_N; omega
    have hmN : mPad + 1 ≤ N := by clear * - hmPad_le' hna_n hN_eq; omega
    have hA : 83 * Tp + 222 * 16 + 347 ≤ 600 * N := by clear * - hTp hN; omega
    have hB : 16 * Tp + 64 * 16 + 105 ≤ 200 * N := by clear * - hTp hN; omega
    have hC : 9 * Tp + 26 * 16 + 41 ≤ 100 * N := by clear * - hTp hN; omega
    have hm1 : 2 ^ mPad * (83 * Tp + 222 * 16 + 347) ≤ 600 * N ^ 2 := by
      have := Nat.mul_le_mul h2m_N hA; rw [Nat.pow_two]; clear * - this; nlinarith
    have hm2 : (mPad + 1) * (2 ^ mPad * (83 * Tp + 222 * 16 + 347) + (16 * Tp + 64 * 16 + 105)) ≤
        800 * N ^ 3 := by
      have hs : 2 ^ mPad * (83 * Tp + 222 * 16 + 347) + (16 * Tp + 64 * 16 + 105) ≤ 800 * N ^ 2 := by
        have hB2 : 16 * Tp + 64 * 16 + 105 ≤ 200 * N ^ 2 :=
          le_trans hB (Nat.mul_le_mul_left 200 hN12)
        have hsum := Nat.add_le_add hm1 hB2
        rw [show 600 * N ^ 2 + 200 * N ^ 2 = 800 * N ^ 2 by ring] at hsum
        exact hsum
      have := Nat.mul_le_mul hmN hs; rw [Nat.pow_succ N 2]; clear * - this; nlinarith
    obtain ⟨v, hv⟩ : ∃ v, v = (mPad + 1) * (2 ^ mPad * (83 * Tp + 222 * 16 + 347) +
        (16 * Tp + 64 * 16 + 105)) := ⟨_, rfl⟩
    have hm2' : v ≤ 800 * N ^ 3 := hv ▸ hm2
    have ht₇' : t₇ ≤ v + 9 * Tp + 26 * 16 + 41 := by
      have heq : (mPad + 1) * (2 ^ mPad * (83 * (regsTotalLen rg6 + 2 ^ mPad) + 222 * 16 + 347) +
          (16 * (regsTotalLen rg6 + 2 ^ mPad) + 64 * 16 + 105)) +
          9 * (regsTotalLen rg6 + 2 ^ mPad) + 26 * 16 + 41 = v + 9 * Tp + 26 * 16 + 41 := by
        rw [hv, hTp_eq]
      exact le_trans ht₇ (le_of_eq heq)
    clear * - ht₇' hm2' hC hN13; omega
  have hb8 : t₈ ≤ 10 ^ 3 * N := by clear * - ht₈ hrt7 hN; omega
  have hb9 : t₉ ≤ 10 ^ 3 * N := by
    rw [g8_8, List.length_replicate] at ht₉
    clear * - ht₉ hrt8 hN; omega
  rw [exits1_app] at s₁ s₂ s₃ s₄a s₄b s₅ s₆ s₇ s₈
  exact ⟨t₁ + t₂ + t₃ + t₄a + t₄b + t₅ + t₆ + t₇ + t₈ + t₉,
    by rw [hN_sym]; clear * - hb1 hb2 hb3 hb4a hb4b hb5 hb6 hb7 hb8 hb9 hN13 hN23; omega, M₉, hM₉,
    execComp (execComp (execComp (execComp (execComp (execComp (execComp (execComp
      (execComp s₁ s₂) s₃) s₄a) s₄b) s₅) s₆) s₇) s₈) s₉⟩

private def diagB1IterPrep : LStackBlock 16 1 :=
  .seq (.pushRight false)
    (.seq (diagCopyPushConst r7 r8 true)
      (.seq (.pushRight false)
        (.seq (.pushRight false)
          (.seq (diagPushMarkedPair false)
            (.seq (diagCopyPush2True r5 r9 r8)
              (.seq (diagCopyPushWordTrue r11 r10 r9)
                (.seq (diagPushMarkedPair false)
                  (.seq (diagPushMarkedPair false)
                    (.seq (diagCopyPushDelimTrue r0 r8 false)
                      (.seq (diagPushMarkedPair false)
                        (.seq (diagPushMarkedPair true)
                          (.seq (diagCopyPushDelimTrue r1 r8 true)
                            (.seq (diagPushMarkedPair false)
                              (.seq (diagPushMarkedPair true)
                                (.seq (diagCopyPushDelimTrue r2 r8 true)
                                  (.seq (diagPushMarkedPair false)
                                    (.seq diagB1PushULen
                                      (.seq (diagPushMarkedPair false)
                                        (.seq (diagCopyPush2True r2 r9 r8)
                                          (.seq (diagPushMarkedPair false)
                                            (.seq (.pushRight false)
                                              (.seq (diagCopyPushConst r7 r8 true)
                                                (.pushRight true)))))))))))))))))))))))

private theorem diagB1IterPrep_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagB1IterPrep) p base exits)
    (e c M : Nat) (y : Word) (hy : y.length ≤ diagWBound (e + c + diagA e c + 2) c)
    (hM : 2 ≤ M) (R : List Symbol) :
    let a := diagA e c
    let na := e + c + a + 2
    let W := diagWBound na c
    let s := diagShift na c
    let wExp := na / 3 + binLen c + 3
    let k1 := max (binLen (6 * (na + 12))) (wExp + 1)
    let k2 := binLen (e + s + 16)
    let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
    let H := 2 ^ (mPad - 1)
    let rg := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
      (List.replicate W true) (List.replicate s true) [] (List.replicate (2 ^ mPad - 1) true)
      [] [] [] y [] [] [] []
    let enc := BoundedAcceptance.encode e (bmPairWord (diagWord e c a) y) s
    ∃ t ≤ 2 * 10 ^ 7 * (2 ^ mPad + 100) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rg M R) t
        (exits 0, stLeftTape rg M'
          ([some true] ++ List.replicate (2 * H - 1) (some true) ++ [some false] ++
            enc.flatMap (fun b => [some true, some b]) ++ [some false, some false] ++
            List.replicate (2 * H - 1) (some true) ++ [some false] ++ R)) := by
  intro a na W s wExp k1 k2 mPad H rg enc
  obtain ⟨hmPad_le, hm2, hs_le, hW_le, hna_pow, _, _⟩ := dl_b1_mPad_le e c
  have h2H : 2 * H = 2 ^ mPad := by
    have hm1 : mPad = (mPad - 1) + 1 := by omega
    conv_rhs => rw [hm1, Nat.pow_succ, Nat.mul_comm]
  let u := bmPairWord (diagWord e c a) y
  let uLen := 2 * na + y.length + 2
  have hu_len : u.length = uLen := by
    simp only [u, bmPairWord, List.length_append, encodeDelimX_length, diagWord_length, uLen, na]; omega
  let R1 := some false :: R
  let R2 := List.replicate (2 ^ mPad - 1) (some true) ++ R1
  let R3 := some false :: R2
  let R4 := some false :: R3
  let R5 := [some true, some false] ++ R4
  let R6 := List.replicate (2 * s) (some true) ++ R5
  let R7 := y.flatMap (fun b => [some true, some b]) ++ R6
  let R8 := [some true, some false] ++ R7
  let R9 := [some true, some false] ++ R8
  let R10 := (List.replicate a false).flatMap (fun d => [some true, some true, some true, some d]) ++ R9
  let R11 := [some true, some false] ++ R10
  let R12 := [some true, some true] ++ R11
  let R13 := (List.replicate c true).flatMap (fun d => [some true, some true, some true, some d]) ++ R12
  let R14 := [some true, some false] ++ R13
  let R15 := [some true, some true] ++ R14
  let R16 := (List.replicate e true).flatMap (fun d => [some true, some true, some true, some d]) ++ R15
  let R17 := [some true, some false] ++ R16
  let R18 := List.replicate (2 * uLen) (some true) ++ R17
  let R19 := [some true, some false] ++ R18
  let R20 := List.replicate (2 * e) (some true) ++ R19
  let R21 := [some true, some false] ++ R20
  let R22 := some false :: R21
  let R23 := List.replicate (2 ^ mPad - 1) (some true) ++ R22
  let R24 := some true :: R23
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1; have hr3 := dlSeq_right hr2
  have hr4 := dlSeq_right hr3; have hr5 := dlSeq_right hr4; have hr6 := dlSeq_right hr5
  have hr7 := dlSeq_right hr6; have hr8 := dlSeq_right hr7; have hr9 := dlSeq_right hr8
  have hr10 := dlSeq_right hr9; have hr11 := dlSeq_right hr10; have hr12 := dlSeq_right hr11
  have hr13 := dlSeq_right hr12; have hr14 := dlSeq_right hr13; have hr15 := dlSeq_right hr14
  have hr16 := dlSeq_right hr15; have hr17 := dlSeq_right hr16; have hr18 := dlSeq_right hr17
  have hr19 := dlSeq_right hr18; have hr20 := dlSeq_right hr19; have hr21 := dlSeq_right hr20
  have hr22 := dlSeq_right hr21; have hr23 := dlSeq_right hr22
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := lstack_pushRight_exec (k := 16) false (dlSeq_left hinst) rg rfl M hM R
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := diagCopyPushConst_exec (by decide : r7 ≠ r8) (by decide : r7 ≠ r15)
    (by decide : r8 ≠ r15) true (dlSeq_left hr1) rg rfl rfl rfl M₁ hM₁ R1
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := lstack_pushRight_exec (k := 16) false (dlSeq_left hr2) rg rfl M₂ hM₂ R2
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := lstack_pushRight_exec (k := 16) false (dlSeq_left hr3) rg rfl M₃ hM₃ R3
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := diagPushMarkedPair_exec false (dlSeq_left hr4) rg rfl M₄ hM₄ R4
  obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := diagCopyPush2True_exec (by decide : r5 ≠ r9) (by decide : r5 ≠ r15)
    (by decide : r9 ≠ r15) (by decide : r9 ≠ r8) (dlSeq_left hr5) rg rfl rfl rfl rfl M₅ hM₅ R5
  obtain ⟨t₇, ht₇, M₇, hM₇, s₇⟩ := diagCopyPushWordTrue_exec (by decide : r11 ≠ r10) (by decide : r11 ≠ r15)
    (by decide : r10 ≠ r15) (by decide : r10 ≠ r9) (dlSeq_left hr6) rg rfl rfl rfl rfl M₆ hM₆ R6
  obtain ⟨t₈, ht₈, M₈, hM₈, s₈⟩ := diagPushMarkedPair_exec false (dlSeq_left hr7) rg rfl M₇ hM₇ R7
  obtain ⟨t₉, ht₉, M₉, hM₉, s₉⟩ := diagPushMarkedPair_exec false (dlSeq_left hr8) rg rfl M₈ hM₈ R8
  obtain ⟨t₁₀, ht₁₀, M₁₀, hM₁₀, s₁₀⟩ := diagCopyPushDelimTrue_exec (by decide : r0 ≠ r8)
    (by decide : r0 ≠ r15) (by decide : r8 ≠ r15) false (dlSeq_left hr9) rg rfl rfl rfl M₉ hM₉ R9
  obtain ⟨t₁₁, ht₁₁, M₁₁, hM₁₁, s₁₁⟩ := diagPushMarkedPair_exec false (dlSeq_left hr10) rg rfl M₁₀ hM₁₀ R10
  obtain ⟨t₁₂, ht₁₂, M₁₂, hM₁₂, s₁₂⟩ := diagPushMarkedPair_exec true (dlSeq_left hr11) rg rfl M₁₁ hM₁₁ R11
  obtain ⟨t₁₃, ht₁₃, M₁₃, hM₁₃, s₁₃⟩ := diagCopyPushDelimTrue_exec (by decide : r1 ≠ r8)
    (by decide : r1 ≠ r15) (by decide : r8 ≠ r15) true (dlSeq_left hr12) rg rfl rfl rfl M₁₂ hM₁₂ R12
  obtain ⟨t₁₄, ht₁₄, M₁₄, hM₁₄, s₁₄⟩ := diagPushMarkedPair_exec false (dlSeq_left hr13) rg rfl M₁₃ hM₁₃ R13
  obtain ⟨t₁₅, ht₁₅, M₁₅, hM₁₅, s₁₅⟩ := diagPushMarkedPair_exec true (dlSeq_left hr14) rg rfl M₁₄ hM₁₄ R14
  obtain ⟨t₁₆, ht₁₆, M₁₆, hM₁₆, s₁₆⟩ := diagCopyPushDelimTrue_exec (by decide : r2 ≠ r8)
    (by decide : r2 ≠ r15) (by decide : r8 ≠ r15) true (dlSeq_left hr15) rg rfl rfl rfl M₁₅ hM₁₅ R15
  obtain ⟨t₁₇, ht₁₇, M₁₇, hM₁₇, s₁₇⟩ := diagPushMarkedPair_exec false (dlSeq_left hr16) rg rfl M₁₆ hM₁₆ R16
  obtain ⟨t₁₈, ht₁₈, M₁₈, hM₁₈, s₁₈⟩ := diagB1PushULen_exec (dlSeq_left hr17) a c e W s (2 ^ mPad - 1) y
    M₁₇ hM₁₇ R17
  obtain ⟨t₁₉, ht₁₉, M₁₉, hM₁₉, s₁₉⟩ := diagPushMarkedPair_exec false (dlSeq_left hr18) rg rfl M₁₈ hM₁₈ R18
  obtain ⟨t₂₀, ht₂₀, M₂₀, hM₂₀, s₂₀⟩ := diagCopyPush2True_exec (by decide : r2 ≠ r9) (by decide : r2 ≠ r15)
    (by decide : r9 ≠ r15) (by decide : r9 ≠ r8) (dlSeq_left hr19) rg rfl rfl rfl rfl M₁₉ hM₁₉ R19
  obtain ⟨t₂₁, ht₂₁, M₂₁, hM₂₁, s₂₁⟩ := diagPushMarkedPair_exec false (dlSeq_left hr20) rg rfl M₂₀ hM₂₀ R20
  obtain ⟨t₂₂, ht₂₂, M₂₂, hM₂₂, s₂₂⟩ := lstack_pushRight_exec (k := 16) false (dlSeq_left hr21) rg rfl M₂₁ hM₂₁ R21
  obtain ⟨t₂₃, ht₂₃, M₂₃, hM₂₃, s₂₃⟩ := diagCopyPushConst_exec (by decide : r7 ≠ r8) (by decide : r7 ≠ r15)
    (by decide : r8 ≠ r15) true (dlSeq_left hr22) rg rfl rfl rfl M₂₂ hM₂₂ R22
  obtain ⟨t₂₄, ht₂₄, M₂₄, hM₂₄, s₂₄⟩ := lstack_pushRight_exec (k := 16) true hr23 rg rfl M₂₃ hM₂₃ R23
  -- Simplify lengths in step ends before chaining `execComp`
  have g_7 : ∀ h, rg[r7.val]'h = List.replicate (2 ^ mPad - 1) true := fun _ => rfl
  have g_5 : ∀ h, rg[r5.val]'h = List.replicate s true := fun _ => rfl
  have g_11 : ∀ h, rg[r11.val]'h = y := fun _ => rfl
  have g_0 : ∀ h, rg[r0.val]'h = List.replicate a true := fun _ => rfl
  have g_1 : ∀ h, rg[r1.val]'h = List.replicate c true := fun _ => rfl
  have g_2 : ∀ h, rg[r2.val]'h = List.replicate e true := fun _ => rfl
  rw [g_7, List.length_replicate] at s₂ s₂₃ ht₂ ht₂₃
  rw [g_5, List.length_replicate] at s₆ ht₆
  rw [g_11] at s₇ ht₇
  rw [g_0, List.length_replicate] at s₁₀ ht₁₀
  rw [g_1, List.length_replicate] at s₁₃ ht₁₃
  rw [g_2, List.length_replicate] at s₁₆ s₂₀ ht₁₆ ht₂₀
  -- Arithmetic bounds in terms of X := 100 + 2 ^ mPad
  have hs_le' : s ≤ na := hs_le
  have hW_le' : W ≤ 2 ^ mPad := hW_le
  have hna_pow' : na ≤ 2 ^ mPad := hna_pow
  let X := 100 + 2 ^ mPad
  have hX_sym : 2 ^ mPad + 100 = X := Nat.add_comm _ 100
  have hX : 100 ≤ X := by dsimp only [X]; omega
  have hX12 : X ≤ X ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hna_X : na ≤ X := by dsimp only [X]; clear * - hna_pow'; omega
  have hW_X : W ≤ X := by dsimp only [X]; clear * - hW_le'; omega
  have hy_X : y.length ≤ X := le_trans hy hW_X
  have he_X : e ≤ X := le_trans (by dsimp only [na]; omega) hna_X
  have hc_X : c ≤ X := le_trans (by dsimp only [na]; omega) hna_X
  have ha_X : a ≤ X := le_trans (by dsimp only [na]; omega) hna_X
  have hs_X : s ≤ X := le_trans hs_le' hna_X
  have hu_X : uLen ≤ 4 * X := by dsimp only [uLen]; clear * - hna_X hy_X hX; omega
  have hrt : regsTotalLen rg ≤ 5 * X := by
    have hna_eq : a + c + e ≤ na := by dsimp only [na]; omega
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    dsimp only [X]; clear * - hna_eq hna_X hW_X hs_X hy_X hna_pow' hW_le' hs_le' hy; omega
  have hsq_le : ∀ z m, z ≤ m * X → z ^ 2 ≤ m ^ 2 * X ^ 2 := fun z m hz => by
    have := Nat.pow_le_pow_left hz 2; rwa [Nat.mul_pow] at this
  have hb_sm : ∀ t, t ≤ 14 * regsTotalLen rg + 600 → t ≤ 10 ^ 3 * X := fun t ht => by
    clear * - ht hrt hX; omega
  have hb1 : t₁ ≤ 10 ^ 3 * X := hb_sm _ (by clear * - ht₁; omega)
  have hb2 : t₂ ≤ 5 * 10 ^ 4 * X ^ 2 := by
    have h1 := hsq_le (regsTotalLen rg + (2 ^ mPad - 1) + 10) 7 (by dsimp only [X] at hrt ⊢; clear * - hrt hX; omega)
    clear * - ht₂ h1; nlinarith
  have hb3 : t₃ ≤ 10 ^ 3 * X := hb_sm _ (by clear * - ht₃; omega)
  have hb4 : t₄ ≤ 10 ^ 3 * X := hb_sm _ (by clear * - ht₄; omega)
  have hb5 : t₅ ≤ 10 ^ 3 * X := hb_sm _ ht₅
  have hb6 : t₆ ≤ 2 * 10 ^ 5 * X ^ 2 := by
    have h1 := hsq_le (regsTotalLen rg + 2 * s + 10) 8 (by clear * - hrt hs_X hX; omega)
    clear * - ht₆ h1; nlinarith
  have hb7 : t₇ ≤ 10 ^ 5 * X ^ 2 := by
    have h1 := hsq_le (regsTotalLen rg + y.length + 10) 7 (by clear * - hrt hy_X hX; omega)
    clear * - ht₇ h1; nlinarith
  have hb8 : t₈ ≤ 10 ^ 3 * X := hb_sm _ ht₈
  have hb9 : t₉ ≤ 10 ^ 3 * X := hb_sm _ ht₉
  have hb10 : t₁₀ ≤ 10 ^ 5 * X ^ 2 := by
    have h1 := hsq_le (regsTotalLen rg + a + 10) 7 (by clear * - hrt ha_X hX; omega)
    clear * - ht₁₀ h1; nlinarith
  have hb11 : t₁₁ ≤ 10 ^ 3 * X := hb_sm _ ht₁₁
  have hb12 : t₁₂ ≤ 10 ^ 3 * X := hb_sm _ ht₁₂
  have hb13 : t₁₃ ≤ 10 ^ 5 * X ^ 2 := by
    have h1 := hsq_le (regsTotalLen rg + c + 10) 7 (by clear * - hrt hc_X hX; omega)
    clear * - ht₁₃ h1; nlinarith
  have hb14 : t₁₄ ≤ 10 ^ 3 * X := hb_sm _ ht₁₄
  have hb15 : t₁₅ ≤ 10 ^ 3 * X := hb_sm _ ht₁₅
  have hb16 : t₁₆ ≤ 10 ^ 5 * X ^ 2 := by
    have h1 := hsq_le (regsTotalLen rg + e + 10) 7 (by clear * - hrt he_X hX; omega)
    clear * - ht₁₆ h1; nlinarith
  have hb17 : t₁₇ ≤ 10 ^ 3 * X := hb_sm _ ht₁₇
  have hb18 : t₁₈ ≤ 10 ^ 7 * X ^ 2 := by
    have h1 := hsq_le (regsTotalLen rg + uLen + 10) 10 (by clear * - hrt hu_X hX; omega)
    have hle : t₁₈ ≤ 10 ^ 5 * (regsTotalLen rg + uLen + 10) ^ 2 := ht₁₈
    clear * - hle h1; nlinarith
  have hb19 : t₁₉ ≤ 10 ^ 3 * X := hb_sm _ ht₁₉
  have hb20 : t₂₀ ≤ 2 * 10 ^ 5 * X ^ 2 := by
    have h1 := hsq_le (regsTotalLen rg + 2 * e + 10) 8 (by clear * - hrt he_X hX; omega)
    clear * - ht₂₀ h1; nlinarith
  have hb21 : t₂₁ ≤ 10 ^ 3 * X := hb_sm _ ht₂₁
  have hb22 : t₂₂ ≤ 10 ^ 3 * X := hb_sm _ (by clear * - ht₂₂; omega)
  have hb23 : t₂₃ ≤ 5 * 10 ^ 4 * X ^ 2 := by
    have h1 := hsq_le (regsTotalLen rg + (2 ^ mPad - 1) + 10) 7 (by dsimp only [X] at hrt ⊢; clear * - hrt hX; omega)
    clear * - ht₂₃ h1; nlinarith
  have hb24 : t₂₄ ≤ 10 ^ 3 * X := hb_sm _ (by clear * - ht₂₄; omega)
  have hR_eq : R24 = [some true] ++ List.replicate (2 * H - 1) (some true) ++ [some false] ++
      enc.flatMap (fun b => [some true, some b]) ++ [some false, some false] ++
      List.replicate (2 * H - 1) (some true) ++ [some false] ++ R := by
    have hmark_un : ∀ m, (unary m).flatMap (fun b => [some true, some b]) =
        List.replicate (2 * m) (some true) ++ [some true, some false] := fun m => by
      simp only [unary, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        dl_flatMap_truePair_replicate]
    have hdx := dl_truePair_encodeDelimX (diagWord e c a)
    dsimp only [R24, R23, R22, R21, R20, R19, R18, R17, R16, R15, R14, R13, R12, R11, R10,
      R9, R8, R7, R6, R5, R4, R3, R2, R1, enc, BoundedAcceptance.encode, u, bmPairWord]
    rw [h2H, List.flatMap_cons, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      List.flatMap_append, hmark_un e, hmark_un (encodeDelimX (diagWord e c a) ++ y).length,
      show (encodeDelimX (diagWord e c a) ++ y).length = uLen from hu_len, hmark_un s, hdx]
    simp only [diagWord, diagPref, List.flatMap_append, List.flatMap_cons,
      List.cons_append, List.nil_append, List.append_assoc]
  change Executes (step p) _ t₂₄ (exits 0, stLeftTape rg M₂₄ R24) at s₂₄
  rw [exits1_app] at s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈ s₁₉ s₂₀ s₂₁ s₂₂ s₂₃
  have hcomb := execComp (execComp (execComp (execComp (execComp (execComp (execComp (execComp
    (execComp (execComp (execComp (execComp (execComp (execComp (execComp (execComp (execComp
    (execComp (execComp (execComp (execComp (execComp (execComp s₁ s₂) s₃) s₄) s₅) s₆) s₇) s₈) s₉)
    s₁₀) s₁₁) s₁₂) s₁₃) s₁₄) s₁₅) s₁₆) s₁₇) s₁₈) s₁₉) s₂₀) s₂₁) s₂₂) s₂₃) s₂₄
  rw [hR_eq] at hcomb
  have htot : t₁ + t₂ + t₃ + t₄ + t₅ + t₆ + t₇ + t₈ + t₉ + t₁₀ + t₁₁ + t₁₂ + t₁₃ + t₁₄ + t₁₅ +
      t₁₆ + t₁₇ + t₁₈ + t₁₉ + t₂₀ + t₂₁ + t₂₂ + t₂₃ + t₂₄ ≤ 2 * 10 ^ 7 * (2 ^ mPad + 100) ^ 2 := by
    rw [hX_sym]
    clear * - hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13
      hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 hX12
    omega
  exact ⟨_, htot, M₂₄, hM₂₄, hcomb⟩

private def diagB1StepAndCheck : LStackBlock 16 3 :=
  .seq (sbShortlexNext r11 r15) (.seq3 (sbCopyCmpClr r4 r11 r12 r13 r15) (.jump 1) (.jump 2) (.jump 2))

private theorem diagB1StepAndCheck_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (hinst : Installed (compileLStackBlock diagB1StepAndCheck) p base exits)
    (e c M : Nat) (y : Word) (hy : y.length ≤ diagWBound (e + c + diagA e c + 2) c)
    (hM : 2 ≤ M) (R : List Symbol) :
    let a := diagA e c
    let na := e + c + a + 2
    let W := diagWBound na c
    let s := diagShift na c
    let wExp := na / 3 + binLen c + 3
    let k1 := max (binLen (6 * (na + 12))) (wExp + 1)
    let k2 := binLen (e + s + 16)
    let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
    let rg := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
      (List.replicate W true) (List.replicate s true) [] (List.replicate (2 ^ mPad - 1) true)
      [] [] [] y [] [] [] []
    let y' := shortlexStep y
    let rg' := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
      (List.replicate W true) (List.replicate s true) [] (List.replicate (2 ^ mPad - 1) true)
      [] [] [] y' [] [] [] []
    ∃ t ≤ 10 ^ 5 * (2 ^ mPad + 100) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rg M R) t
        (exits (if W < y'.length then 1 else 2), stLeftTape rg' M' R) := by
  intro a na W s wExp k1 k2 mPad rg y' rg'
  obtain ⟨_, _, hs_le, hW_le, hna_pow, _, _⟩ := dl_b1_mPad_le e c
  have hs_le' : s ≤ na := hs_le
  have hW_le' : W ≤ 2 ^ mPad := hW_le
  have hna_pow' : na ≤ 2 ^ mPad := hna_pow
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbShortlexNext_exec (by decide : r11 ≠ r15) (dlSeq_left hinst) rg rfl rfl M hM R
  have hc1 : ∀ h, rg.set r11.val (shortlexStep (rg[r11.val]'h)) = rg' := fun _ => rfl
  rw [hc1] at s₁
  obtain ⟨hCmp, hJ1, hJ2a, hJ2b⟩ := lstack_seq3_parts (by decide : 0 < 3) (dlSeq_right hinst)
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbCopyCmpClr_exec (by decide : r4 ≠ r12) (by decide : r4 ≠ r15)
    (by decide : r12 ≠ r15) (by decide : r11 ≠ r12) (by decide : r11 ≠ r13) (by decide : r11 ≠ r15)
    (by decide : r13 ≠ r15) (by decide : r12 ≠ r13) hCmp rg' rfl rfl rfl rfl M₁ hM₁ R
  have g4 : ∀ h, rg'[r4.val]'h = List.replicate W true := fun _ => rfl
  have g11 : ∀ h, rg'[r11.val]'h = y' := fun _ => rfl
  rw [g4, g11, List.length_replicate] at s₂ ht₂
  let X := 100 + 2 ^ mPad
  have hX_sym : 2 ^ mPad + 100 = X := Nat.add_comm _ 100
  have hX : 100 ≤ X := by dsimp only [X]; omega
  have hna_X : na ≤ X := by dsimp only [X]; clear * - hna_pow'; omega
  have hW_X : W ≤ X := by dsimp only [X]; clear * - hW_le'; omega
  have hy' : y.length ≤ W := hy
  have hy_X : y.length ≤ X := le_trans hy' hW_X
  have hy'_X : y'.length ≤ X := by
    have := shortlexStep_length_le y; dsimp only [X, y'] at hW_le' hy' ⊢; clear * - this hW_le' hy'; omega
  have hna_eq : a + c + e ≤ na := by dsimp only [na]; omega
  have hrt : regsTotalLen rg ≤ 5 * X := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    dsimp only [X]; clear * - hna_eq hna_X hW_X hs_le' hy_X hX; omega
  have hrt' : regsTotalLen rg' ≤ 5 * X := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    dsimp only [X]; clear * - hna_eq hna_X hW_X hs_le' hy'_X hX; omega
  have hb1 : t₁ ≤ 10 ^ 4 * X ^ 2 := by
    have g : ∀ h, rg[r11.val]'h = y := fun _ => rfl
    rw [g] at ht₁
    clear * - ht₁ hrt hy_X hX; rw [Nat.pow_two]; nlinarith
  have hb2 : t₂ ≤ 5 * 10 ^ 4 * X ^ 2 := by
    have hmin : min W y'.length ≤ X := le_trans (Nat.min_le_left _ _) hW_X
    clear * - ht₂ hrt' hW_X hy'_X hmin hX; rw [Nat.pow_two]; nlinarith
  rw [exits1_app] at s₁
  have h12 := execComp s₁ s₂
  have hX12 : X ≤ X ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  by_cases hlt : W < y'.length
  · simp only [hlt, ↓reduceIte] at h12 ⊢
    dsimp only [exits3] at h12
    have hj := lstack_jump_exec (k := 16) (m := 3) 1 hJ1 (stLeftTape rg' M₂ R)
    exact ⟨t₁ + t₂ + 1, by rw [hX_sym]; clear * - hb1 hb2 hX12 hX; omega, M₂, hM₂, execComp h12 hj⟩
  · simp only [hlt, ↓reduceIte] at h12 ⊢
    by_cases heq : W = y'.length
    · simp only [heq, ↓reduceIte] at h12
      dsimp only [exits3] at h12
      have hj := lstack_jump_exec (k := 16) (m := 3) 2 hJ2a (stLeftTape rg' M₂ R)
      exact ⟨t₁ + t₂ + 1, by rw [hX_sym]; clear * - hb1 hb2 hX12 hX; omega, M₂, hM₂, execComp h12 hj⟩
    · simp only [heq, ↓reduceIte] at h12
      dsimp only [exits3] at h12
      have hj := lstack_jump_exec (k := 16) (m := 3) 2 hJ2b (stLeftTape rg' M₂ R)
      exact ⟨t₁ + t₂ + 1, by rw [hX_sym]; clear * - hb1 hb2 hX12 hX; omega, M₂, hM₂, execComp h12 hj⟩

private theorem dl_framedCallBlock_pos (q : Program) : 0 < (framedCallBlock q).len :=
  Nat.zero_lt_succ _

private def diagB1IterBody : Block 3 :=
  (compileLStackBlock diagB1IterPrep).seq
    (prepFramedCallRight.seq
      ((framedCallBlock ExternalInitializerCandidate.baselineProgram).seq2
        (clearSomeTrueRight.seq (compileLStackBlock diagB1StepAndCheck))
        (jumpExit 0)))

private theorem diagB1IterBody_pos : 0 < diagB1IterBody.len := by
  dsimp only [diagB1IterBody]; rw [Block.seq_len]
  exact Nat.lt_of_lt_of_le (compileLStackBlock_pos _) (Nat.le_add_right _ _)

private theorem diagB1IterBody_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (hinst : Installed diagB1IterBody p base exits)
    (e c M : Nat) (y : Word) (hy : y.length ≤ diagWBound (e + c + diagA e c + 2) c)
    (hM : 2 ≤ M) (R : List Symbol) :
    let a := diagA e c
    let na := e + c + a + 2
    let W := diagWBound na c
    let s := diagShift na c
    let wExp := na / 3 + binLen c + 3
    let k1 := max (binLen (6 * (na + 12))) (wExp + 1)
    let k2 := binLen (e + s + 16)
    let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
    let rg := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
      (List.replicate W true) (List.replicate s true) [] (List.replicate (2 ^ mPad - 1) true)
      [] [] [] y [] [] [] []
    let y' := shortlexStep y
    let rg' := mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
      (List.replicate W true) (List.replicate s true) [] (List.replicate (2 ^ mPad - 1) true)
      [] [] [] y' [] [] [] []
    ∃ t ≤ 3 * 10 ^ 7 * (2 ^ mPad + 100) ^ 2,
      if BinaryMachine.evalCode e (bmPairWord (diagWord e c a) y) (2 ^ s) = some true then
        ∃ td', Executes (step p) (base, stLeftTape rg M R) t (exits 0, td')
      else
        ∃ M' ≥ 2, ∃ R', Executes (step p) (base, stLeftTape rg M R) t
          (exits (if W < y'.length then 1 else 2), stLeftTape rg' M' R') := by
  intro a na W s wExp k1 k2 mPad rg y' rg'
  obtain ⟨_, hm2, hs_le, hW_le, hna_pow, _, _⟩ := dl_b1_mPad_le e c
  have hs_le' : s ≤ na := hs_le
  have hW_le' : W ≤ 2 ^ mPad := hW_le
  have hna_pow' : na ≤ 2 ^ mPad := hna_pow
  let H := 2 ^ (mPad - 1)
  let enc := BoundedAcceptance.encode e (bmPairWord (diagWord e c a) y) s
  have h1 := hinst.seq_left (Or.inl (by decide))
  have hr1 := hinst.seq_right
  have h2 := hr1.seq_left (Or.inl (by decide))
  have hr2 := hr1.seq_right
  obtain ⟨hFC, hNo, hYes⟩ := hr2.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := diagB1IterPrep_exec h1 e c M y hy hM R
  have hH_pos : 1 ≤ H := Nat.one_le_two_pow
  have henc_ne : enc ≠ [] := by simp [enc, BoundedAcceptance.encode]
  obtain ⟨t₂, ht₂, s₂⟩ := prepFramedCallRight_exec h2 H hH_pos enc henc_ne (stLeftTape rg M₁ R).1 R
  have hhen : e ≤ na := by dsimp only [na, a, diagA]; omega
  have htight : 256 * (enc.length + 1) ^ 2 +
      (2 ^ s + 1) * (256 * (2 * e + 4) ^ 4 + 35 * e + 9 * s + 96) + 2 ≤ H := by
    have hk1a : binLen (6 * (na + 10)) ≤ k1 := le_trans (dl_binLen_le_mono (by omega)) (le_max_left _ _)
    have hlen_u : (bmPairWord (diagWord e c a) y).length ≤ 2 * na + y.length + 2 := by
      simp only [bmPairWord, List.length_append, encodeDelimX_length, diagWord_length, na]; omega
    exact le_of_lt (tight_clock_lt_two_pow hlen_u hy hhen hs_le' hk1a (le_max_right _ _) (le_refl _) (le_refl _))
  have hev := baselineProgram_tight_clock e (bmPairWord (diagWord e c a) y) s
  obtain ⟨t_in, ht_in, c_fin, hex_in, ho_in⟩ := (BinaryMachine.evaluate_spec _ _ _ _).mp hev
  have hstep_none : step ExternalInitializerCandidate.baselineProgram c_fin = none :=
    haltOutput_halts _ _ ho_in
  have hbp_pos : 0 < ExternalInitializerCandidate.baselineProgram.length :=
    ExternalInitializerTableFacts.baseline_program_length ▸ Nat.zero_lt_succ _
  obtain ⟨t₃, ht₃, s₃⟩ := framedCallBlock_exec hFC hbp_pos enc H t_in c_fin none (stLeftTape rg M₁ R).1 R
    (le_trans ht_in htight) hex_in hstep_none
  have henc_le : enc.length ≤ 10 * (2 ^ mPad + 100) := by
    have hl : enc.length = e + 2 * (2 * na + y.length + 2) + s + 4 := by
      simp only [enc, BoundedAcceptance.encode, List.length_cons, List.length_append, unary_length,
        bmPairWord, encodeDelimX_length, diagWord_length, na]; omega
    have hy' : y.length ≤ W := hy
    clear * - hl hhen hs_le' hW_le' hna_pow' hy'; omega
  have hH_le : H ≤ 2 ^ mPad := Nat.pow_le_pow_right (by decide) (by omega)
  let X := 100 + 2 ^ mPad
  have hX_sym : 2 ^ mPad + 100 = X := Nat.add_comm _ 100
  have hX : 100 ≤ X := by dsimp only [X]; omega
  have hX12 : X ≤ X ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hb2 : t₂ ≤ 500 * X := by rw [hX_sym] at henc_le; dsimp only [X] at *; clear * - ht₂ hH_le henc_le hX; omega
  have hb3 : t₃ ≤ 500 * X := by rw [hX_sym] at henc_le; dsimp only [X] at *; clear * - ht₃ hH_le henc_le hX; omega
  have hPrep_pos : 0 < prepFramedCallRight.len := by decide
  have hFC_pos : 0 < (framedCallBlock ExternalInitializerCandidate.baselineProgram).len :=
    dl_framedCallBlock_pos _
  have hClr_pos : 0 < clearSomeTrueRight.len := by decide
  have hJ0_pos : 0 < (jumpExit (k := 3) 0).len := by decide
  rw [exits1_app, entry_of_pos (by rw [Block.seq_len]; omega)] at s₁
  rw [entry_of_pos hPrep_pos, exits1_app,
    entry_of_pos (by
      rw [Block.seq2_len]
      exact Nat.lt_of_lt_of_le hFC_pos (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))] at s₂
  rw [entry_of_pos hFC_pos] at s₃
  have h123 := execComp (execComp s₁ s₂) s₃
  rw [ho_in] at h123
  by_cases hacc : BinaryMachine.evalCode e (bmPairWord (diagWord e c a) y) (2 ^ s) = some true
  · simp only [hacc, ↓reduceIte, decide_true] at h123 ⊢
    dsimp only [exits2] at h123
    rw [entry_of_pos hJ0_pos] at h123
    have sj := jumpExit_exec (0 : Fin 3) hYes
      ((stLeftTape rg M₁ R).1, none,
        [some true] ++ List.replicate (2 * (2 * H + max enc.length 1 + 1)) none ++ R)
    rw [entry_of_pos hJ0_pos] at sj
    refine ⟨t₁ + t₂ + t₃ + 1, ?_, _, execComp h123 sj⟩
    rw [hX_sym] at ht₁ ⊢; clear * - ht₁ hb2 hb3 hX12 hX; omega
  · simp only [hacc, ↓reduceIte, decide_false] at h123 ⊢
    dsimp only [exits2] at h123
    rw [entry_of_pos (by rw [Block.seq_len]; omega)] at h123
    have hClr := hNo.seq_left (Or.inl (by decide))
    have hStep := hNo.seq_right
    let R' := List.replicate (2 * (2 * H + max enc.length 1 + 1)) none ++ R
    have s₄ := clearSomeTrueRight_exec hClr (stLeftTape rg M₁ R).1 R'
    obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := diagB1StepAndCheck_exec hStep e c M₁ y hy hM₁ (none :: R')
    rw [entry_of_pos hClr_pos, exits1_app, entry_of_pos (compileLStackBlock_pos _)] at s₄
    have h12345 := execComp (execComp h123 s₄) s₅
    refine ⟨t₁ + t₂ + t₃ + 3 + t₅, ?_, M₅, hM₅, none :: R', h12345⟩
    rw [hX_sym] at ht₁ ht₅ ⊢; clear * - ht₁ hb2 hb3 ht₅ hX12 hX; omega

private def diagBranch1Block : Block 2 :=
  (compileLStackBlock diagBranch1Setup).seq (loop2 diagB1IterBody)

private theorem diagBranch1Block_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed diagBranch1Block p base exits)
    (e c M : Nat) (hM : 2 ≤ M) (y₀ : Word) :
    let k := diagB e c
    let n := e + c + k + 2
    let a := diagA e c
    let na := e + c + a + 2
    let W := diagWBound na c
    let s := diagShift na c
    let rgClean := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
      [] [] [] [] [] [] [] [] [] [] [] [] []
    let ans := !(wordsUpTo W).any (fun w =>
      BinaryMachine.evalCode e (bmPairWord (diagWord e c a) w) (2 ^ s) == some true)
    ∃ t ≤ 10 ^ 8 * 2 ^ n, ∃ td',
      Executes (step p) (base, stLeftTape rgClean M (y₀.map some)) t
        (exits (if ans then 1 else 0), td') := by
  intro k n a na W s rgClean ans
  obtain ⟨hmPad_le, hm2, _, _, _, hgap, hB_le⟩ := dl_b1_mPad_le e c
  let wExp := na / 3 + binLen c + 3
  let k1 := max (binLen (6 * (na + 12))) (wExp + 1)
  let k2 := binLen (e + s + 16)
  let mPad := max (2 * k1 + 12) (s + 4 * k2 + 15) + 2
  have hmPad_le' : mPad ≤ na := hmPad_le
  have hSetup := hinst.seq_left (Or.inl (by decide))
  have hLoop := hinst.seq_right
  have hBody := installed_loop2 diagB1IterBody_pos hLoop
  obtain ⟨t₀, ht₀, M₀, hM₀, s₀⟩ := diagBranch1Setup_exec hSetup e c M hM (y₀.map some)
  let Ntot := 2 ^ (W + 1) - 1
  have hNtot_pos : 1 ≤ Ntot := by
    have : 2 ≤ 2 ^ (W + 1) := by rw [Nat.pow_succ]; have := @Nat.one_le_two_pow W; omega
    dsimp only [Ntot]; omega
  let stepB := 3 * 10 ^ 7 * (2 ^ mPad + 100) ^ 2
  let rgOf := fun (y : Word) =>
    mkRegs16 (List.replicate a true) (List.replicate c true) (List.replicate e true) []
      (List.replicate W true) (List.replicate s true) [] (List.replicate (2 ^ mPad - 1) true)
      [] [] [] y [] [] [] []
  let inv : Nat → TapeData → Prop := fun rem td =>
    ∃ (y : Word) (Mc : Nat) (Rc : List Symbol), 2 ≤ Mc ∧ td = stLeftTape (rgOf y) Mc Rc ∧
      wordRank y + rem + 1 = Ntot ∧
      (∀ w : Word, wordRank w < wordRank y →
        BinaryMachine.evalCode e (bmPairWord (diagWord e c a) w) (2 ^ s) ≠ some true)
  let post0 : TapeData → Prop := fun _ =>
    ∃ w : Word, w.length ≤ W ∧
      BinaryMachine.evalCode e (bmPairWord (diagWord e c a) w) (2 ^ s) = some true
  let post1 : TapeData → Prop := fun _ =>
    ∀ w : Word, w.length ≤ W →
      BinaryMachine.evalCode e (bmPairWord (diagWord e c a) w) (2 ^ s) ≠ some true
  let bnd : Nat → Nat := fun rem => (rem + 1) * stepB
  have hstep : ∀ r td, inv (r + 1) td →
      (∃ st ≤ bnd (r + 1) - bnd r, ∃ td',
        Executes (step p) (base + (compileLStackBlock diagBranch1Setup).len, td) st
          (base + (compileLStackBlock diagBranch1Setup).len, td') ∧ inv r td' ∧ bnd r ≤ bnd (r + 1)) ∨
      (∃ st ≤ bnd (r + 1), ∃ td',
        Executes (step p) (base + (compileLStackBlock diagBranch1Setup).len, td) st (exits 0, td') ∧ post0 td') ∨
      (∃ st ≤ bnd (r + 1), ∃ td',
        Executes (step p) (base + (compileLStackBlock diagBranch1Setup).len, td) st (exits 1, td') ∧ post1 td') := by
    rintro r _ ⟨y, Mc, Rc, hMc, rfl, hrank, hprev⟩
    have hy : y.length ≤ W := (length_le_iff_wordRank_lt y W).mpr (by dsimp only [Ntot] at hrank; omega)
    obtain ⟨t, ht, hbr⟩ := diagB1IterBody_exec hBody e c Mc y hy hMc Rc
    by_cases hacc : BinaryMachine.evalCode e (bmPairWord (diagWord e c (diagA e c)) y)
        (2 ^ diagShift (e + c + diagA e c + 2) c) = some true
    · simp only [hacc, ↓reduceIte] at hbr
      obtain ⟨td', hex⟩ := hbr; dsimp only [exits3] at hex
      exact Or.inr (Or.inl ⟨t, le_trans ht (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), td', hex, ⟨y, hy, hacc⟩⟩)
    · simp only [hacc, ↓reduceIte] at hbr
      obtain ⟨M', hM', R', hex⟩ := hbr
      have hrank' : wordRank (shortlexStep y) + r + 1 = Ntot := by rw [wordRank_shortlexStep]; omega
      have hy'_le : (shortlexStep y).length ≤ W :=
        (length_le_iff_wordRank_lt _ W).mpr (by dsimp only [Ntot] at hrank'; omega)
      have hnotlt : ¬ diagWBound (e + c + diagA e c + 2) c < (shortlexStep y).length := by
        dsimp only [W, na, a] at hy'_le; omega
      simp only [hnotlt, ↓reduceIte] at hex; dsimp only [exits3] at hex
      refine Or.inl ⟨t, ?_, stLeftTape (rgOf (shortlexStep y)) M' R', hex,
        ⟨shortlexStep y, M', R', hM', rfl, hrank', fun w hw => ?_⟩, ?_⟩
      · dsimp only [bnd, stepB]; rw [Nat.succ_mul, Nat.add_sub_cancel_left]; exact ht
      · rw [wordRank_shortlexStep] at hw
        by_cases hlt : wordRank w < wordRank y
        · exact hprev w hlt
        · have heq : w = y := wordRank_injective (by omega); rwa [heq]
      · dsimp only [bnd]; exact Nat.mul_le_mul_right _ (by omega)
  have hstop : ∀ td, inv 0 td →
      (∃ st ≤ bnd 0, ∃ td',
        Executes (step p) (base + (compileLStackBlock diagBranch1Setup).len, td) st (exits 0, td') ∧ post0 td') ∨
      (∃ st ≤ bnd 0, ∃ td',
        Executes (step p) (base + (compileLStackBlock diagBranch1Setup).len, td) st (exits 1, td') ∧ post1 td') := by
    rintro _ ⟨y, Mc, Rc, hMc, rfl, hrank, hprev⟩
    have hy : y.length ≤ W := (length_le_iff_wordRank_lt y W).mpr (by dsimp only [Ntot] at hrank; omega)
    obtain ⟨t, ht, hbr⟩ := diagB1IterBody_exec hBody e c Mc y hy hMc Rc
    by_cases hacc : BinaryMachine.evalCode e (bmPairWord (diagWord e c (diagA e c)) y)
        (2 ^ diagShift (e + c + diagA e c + 2) c) = some true
    · simp only [hacc, ↓reduceIte] at hbr
      obtain ⟨td', hex⟩ := hbr; dsimp only [exits3] at hex
      exact Or.inl ⟨t, by simpa only [bnd, Nat.zero_add, Nat.one_mul] using ht, td', hex, ⟨y, hy, hacc⟩⟩
    · simp only [hacc, ↓reduceIte] at hbr
      obtain ⟨M', hM', R', hex⟩ := hbr
      have hgt : diagWBound (e + c + diagA e c + 2) c < (shortlexStep y).length := by
        by_contra hle
        have hlt := (length_le_iff_wordRank_lt (shortlexStep y) W).mp (Nat.le_of_not_lt hle)
        rw [wordRank_shortlexStep] at hlt; dsimp only [Ntot] at hrank; omega
      simp only [hgt, ↓reduceIte] at hex; dsimp only [exits3] at hex
      refine Or.inr ⟨t, by simpa only [bnd, Nat.zero_add, Nat.one_mul] using ht, _, hex, fun w hw => ?_⟩
      have hlt := (length_le_iff_wordRank_lt w W).mp hw
      by_cases hlt' : wordRank w < wordRank y
      · exact hprev w hlt'
      · have heq : w = y := wordRank_injective (by dsimp only [Ntot] at hrank; omega)
        rwa [heq]
  have hloop_pos : 0 < (loop2 diagB1IterBody).len := by
    dsimp only [loop2]; rw [Block.len]; exact diagB1IterBody_pos
  have hinit : inv (Ntot - 1) (stLeftTape (rgOf []) M₀ (y₀.map some)) :=
    ⟨[], M₀, y₀.map some, hM₀, rfl, by simp [wordRank, lsbNat]; omega,
      fun _ hw => by simp [wordRank, lsbNat] at hw⟩
  have hloop_res := loop2_early_exec diagB1IterBody hloop_pos hLoop inv post0 post1 bnd hstep hstop
    (Ntot - 1) _ hinit
  -- Arithmetic bound: setup + Ntot * stepB ≤ 10^8 * 2^n
  have hn514 : 514 ≤ n := by
    have : 2 ^ 10 ≤ diagB e c := Nat.pow_le_pow_right (by decide) (by dsimp only [diagM]; omega)
    dsimp only [n, k]; clear * - this; omega
  have hsetup_le : 10 ^ 8 * (n + 200) ^ 3 ≤ 2 ^ n := by
    have h24 : 24 * binLen (n + 1) ≤ n := (dl_twentyFour_binLen hn514).1
    have hn_lt : n + 2 ≤ 2 ^ binLen (n + 1) := lt_two_pow_binLen (n + 1)
    have h2 : n + 200 ≤ 2 * 2 ^ binLen (n + 1) := by clear * - hn514 hn_lt; omega
    have hcb := Nat.pow_le_pow_left h2 3
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm _ 3] at hcb
    have h8 : 10 ^ 8 * 8 ≤ 2 ^ 30 := by decide
    have hm := Nat.mul_le_mul_left (10 ^ 8) hcb
    have hp : 10 ^ 8 * (8 * 2 ^ (3 * binLen (n + 1))) ≤ 2 ^ 30 * 2 ^ (3 * binLen (n + 1)) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h8
    rw [← Nat.pow_add] at hp
    exact le_trans hm (le_trans hp (Nat.pow_le_pow_right (by decide) (by clear * - hn514 h24; omega)))
  have hloop_le : bnd (Ntot - 1) ≤ 2 ^ n := by
    have hN_eq : Ntot - 1 + 1 = Ntot := Nat.sub_add_cancel hNtot_pos
    have hN_pow : Ntot ≤ 2 ^ (W + 1) := Nat.sub_le _ _
    have hm14 : 14 ≤ mPad := by dsimp only [mPad]; omega
    have h100 : 100 ≤ 2 ^ mPad := le_trans (by decide : 100 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by decide) hm14)
    have h2p : 2 ^ mPad + 100 ≤ 2 * 2 ^ mPad := by clear * - h100; omega
    have hsq := Nat.pow_le_pow_left h2p 2
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm _ 2] at hsq
    have hstep_le : stepB ≤ 2 ^ (2 * mPad + 27) := by
      have h12 : 3 * 10 ^ 7 * 4 ≤ 2 ^ 27 := by decide
      have hm := Nat.mul_le_mul_left (3 * 10 ^ 7) hsq
      have hp : 3 * 10 ^ 7 * (4 * 2 ^ (2 * mPad)) ≤ 2 ^ 27 * 2 ^ (2 * mPad) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h12
      rw [← Nat.pow_add, Nat.add_comm 27 _] at hp
      exact le_trans hm hp
    have hprod : bnd (Ntot - 1) ≤ 2 ^ (W + 1 + (2 * mPad + 27)) := by
      dsimp only [bnd]; rw [hN_eq, Nat.pow_add]; exact Nat.mul_le_mul hN_pow hstep_le
    have hna : 514 ≤ na := by dsimp only [na, a, diagA]; omega
    have h24_na : 24 * binLen (na + 1) ≤ na := (dl_twentyFour_binLen hna).1
    have hbc : binLen c ≤ binLen (na + 1) := dl_binLen_le_mono (by dsimp only [na, a, diagA]; omega)
    have hW_pow : W ≤ 2 ^ (e + c + 200) := by
      refine Nat.pow_le_pow_right (by decide) ?_
      dsimp only [na, a, diagA] at h24_na hbc ⊢; clear * - h24_na hbc; omega
    have hlin_pow : ∀ d : Nat, 4 * d + 1060 ≤ 2 ^ (d + 11) := fun d => by
      induction d with
      | zero => decide
      | succ r ih => rw [Nat.succ_add, Nat.pow_succ]; omega
    have hm_pow : 2 * mPad + 28 ≤ 2 ^ (e + c + 200) := by
      have hna_val : na = 2 * (e + c) + 514 := by dsimp only [na, a, diagA]; omega
      have h1 : 2 * mPad + 28 ≤ 4 * (e + c) + 1060 := by clear * - hmPad_le' hna_val; omega
      exact le_trans h1 (le_trans (hlin_pow (e + c)) (Nat.pow_le_pow_right (by decide) (by omega)))
    have hexp : W + 1 + (2 * mPad + 27) ≤ n := by
      have h201 : W + 1 + (2 * mPad + 27) ≤ 2 ^ (e + c + 201) := by
        rw [Nat.pow_succ]; clear * - hW_pow hm_pow; omega
      have hB_ge : 2 ^ (e + c + 201) ≤ k :=
        Nat.pow_le_pow_right (by decide) (by dsimp only [diagM]; omega)
      dsimp only [n]; clear * - h201 hB_ge; omega
    exact le_trans hprod (Nat.pow_le_pow_right (by decide) hexp)
  have ht₀' : t₀ ≤ 10 ^ 8 * (n + 200) ^ 3 := ht₀
  rw [exits1_app] at s₀
  rcases hloop_res with ⟨t₁, ht₁, td', hex₁, hp0⟩ | ⟨t₁, ht₁, td', hex₁, hp1⟩
  · have hans : ans = false := by
      obtain ⟨w, hw, hev⟩ := hp0
      dsimp only [ans]; rw [Bool.not_eq_false', List.any_eq_true]
      exact ⟨w, (mem_wordsUpTo_iff W w).mpr hw, beq_iff_eq.mpr hev⟩
    rw [hans]; refine ⟨t₀ + t₁, by clear * - ht₀' hsetup_le ht₁ hloop_le; omega, td', execComp s₀ hex₁⟩
  · have hans : ans = true := by
      dsimp only [ans]; rw [Bool.not_eq_true', List.any_eq_false]
      intro w hw hbeq; exact hp1 w ((mem_wordsUpTo_iff W w).mp hw) (beq_iff_eq.mp hbeq)
    rw [hans]; refine ⟨t₀ + t₁, by clear * - ht₀' hsetup_le ht₁ hloop_le; omega, td', execComp s₀ hex₁⟩

private def diagBranch0Closed : Block 0 :=
  diagBranch0Block.seq2 (Block.haltBool false) (Block.haltBool true)

private def diagBranch1Closed : Block 0 :=
  diagBranch1Block.seq2 (Block.haltBool false) (Block.haltBool true)

private def diagClassifyClosed : Block 0 :=
  seq4Closed (compileLStackBlock diagClassifyBlock)
    (Block.haltBool false) diagBranch0Closed diagBranch1Closed (Block.haltBool false)
private def diagUnpackAndRun : Block 0 := (compileLStackBlock diagUnpackECKBlock).seq diagClassifyClosed
private def diagAfterParse : Block 0 := (setupDiagRegs 16).seq2 (Block.haltBool false) diagUnpackAndRun
private def diagFullBody : Block 0 := parseDiagInput.seq2 (Block.haltBool false) diagAfterParse
private def diagFullBlock : Block 0 := (Block.atom 1).seq diagFullBody

/-- Concrete physical `BinaryMachine` program deciding `diagLang` nondeterministically in `O(2^n)`
transitions via delayed diagonalization over universal simulation (`baselineProgram`). -/
def diagProg : Program := diagFullBlock.toProgram

private theorem dl_cube_600_le_two_pow (n : Nat) : (n + 600) ^ 3 ≤ 10 ^ 9 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ r ih =>
      have hexp : (r + 1 + 600) ^ 3 = (r + 600) ^ 3 + 3 * (r + 600) ^ 2 + 3 * (r + 600) + 1 := by ring
      have hsq : (r + 600) ^ 2 = (r + 600) * (r + 600) := Nat.pow_two _
      have hcb : (r + 600) ^ 3 = (r + 600) ^ 2 * (r + 600) := Nat.pow_succ _ 2
      have hstep : (r + 1 + 600) ^ 3 ≤ 2 * (r + 600) ^ 3 := by nlinarith
      rw [Nat.pow_succ 2 r]; clear * - hstep ih; omega

private theorem dl_parseDiagWord_true (w : Word) :
    parseDiagWord (true :: w) = (parseDiagWord w).map (fun (e, c, k) => (e + 1, c, k)) := by
  unfold parseDiagWord
  split
  · rename_i h; conv at h => lhs; whnf
    split at h
    · cases h
    · rename_i hw; rw [hw]; rfl
  · rename_i e' rest1 h; conv at h => lhs; whnf
    split at h
    · rename_i p hw; rcases p with ⟨e0, r0⟩; rw [hw]; cases h; dsimp only
      split
      · rfl
      · rw [Option.map_map]; rfl
    · cases h

private theorem dl_parseDiagWord_false_true (w : Word) :
    parseDiagWord (false :: true :: w) =
      (parseDiagWord (false :: w)).map (fun (e, c, k) => (e, c + 1, k)) := by
  unfold parseDiagWord; conv_lhs => whnf
  conv_rhs => enter [2]; whnf
  split
  · rename_i h; conv at h => lhs; whnf
    split at h
    · cases h
    · rename_i hw; rw [hw]; rfl
  · rename_i c' rest2 h; conv at h => lhs; whnf
    split at h
    · rename_i p hw; rw [hw]; cases h; rw [Option.map_map]; rfl
    · cases h

private theorem dl_parseDiagWord_false_false_false (w : Word) :
    parseDiagWord (false :: false :: false :: w) =
      (parseDiagWord (false :: false :: w)).map (fun (e, c, k) => (e, c, k + 1)) := by
  unfold parseDiagWord; conv_lhs => whnf
  conv_rhs => enter [2]; whnf
  conv_lhs => enter [2]; whnf
  split
  · rename_i x h; split at h
    · cases h; rfl
    · cases h
  · rename_i h; split at h
    · cases h
    · rfl

private theorem dl_left_initial_bmPairWord (x y : Word) :
    left (initial (bmPairWord x y)).2 = ([], none, (encodeDelimX x ++ y).map some) := by
  cases x <;> rfl

private theorem dl_parseDiagWord_ff_eq {w : Word} {e c k : Nat}
    (h : parseDiagWord (false :: false :: w) = some (e, c, k)) :
    e = 0 ∧ c = 0 ∧ w = List.replicate k false := by
  induction w generalizing k with
  | nil =>
      change some (0, 0, 0) = some (e, c, k) at h
      cases h; exact ⟨rfl, rfl, rfl⟩
  | cons b ws ih =>
      cases b
      · rw [dl_parseDiagWord_false_false_false, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨e', c', k'⟩, h1, h2⟩
        cases h2
        obtain ⟨rfl, rfl, rfl⟩ := ih h1
        exact ⟨rfl, rfl, rfl⟩
      · change none = some (e, c, k) at h; cases h

private theorem dl_parseDiagWord_f_eq {w : Word} {e c k : Nat}
    (h : parseDiagWord (false :: w) = some (e, c, k)) :
    e = 0 ∧ w = List.replicate c true ++ [false] ++ List.replicate k false := by
  induction w generalizing c with
  | nil => change none = some (e, c, k) at h; cases h
  | cons b ws ih =>
      cases b
      · obtain ⟨rfl, rfl, rfl⟩ := dl_parseDiagWord_ff_eq h
        exact ⟨rfl, rfl⟩
      · rw [dl_parseDiagWord_false_true, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨e', c', k'⟩, h1, h2⟩
        cases h2
        obtain ⟨rfl, hw⟩ := ih h1
        exact ⟨rfl, by rw [hw]; rfl⟩

private theorem dl_parseDiagWord_eq_some {x : Word} {e c k : Nat}
    (h : parseDiagWord x = some (e, c, k)) : x = diagWord e c k := by
  induction x generalizing e with
  | nil => change none = some (e, c, k) at h; cases h
  | cons b ws ih =>
      cases b
      · obtain ⟨rfl, hw⟩ := dl_parseDiagWord_f_eq h
        rw [hw]; simp [diagWord, diagPref]
      · rw [dl_parseDiagWord_true, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨e', c', k'⟩, h1, h2⟩
        cases h2
        rw [ih h1]; simp [diagWord, diagPref, List.replicate_succ]

/-- **Concrete Physical `InBM_NTIME (2^n)` Membership of `diagLang`:**
`diagProg` halts on every `(x, y)` within `10^17 * (2^|x| + |x| + 1)` transitions and accepts
`(x, y)` for some witness `y` if and only if `diagLang x = true`. -/
theorem diagLang_in_bm_ntime_2pow : InBM_NTIME (fun n => 2 ^ n) diagLang := by
  refine ⟨diagProg, 10 ^ 17, fun x => ?_⟩
  dsimp only
  let B := 10 ^ 17 * (2 ^ x.length + x.length + 1)
  have hfull : Installed diagFullBlock diagProg 0 (fun i => i.elim0) :=
    Installed.toProgram diagFullBlock
  have hParse_pos : 0 < parseDiagInput.len := by decide
  have hH0_pos : 0 < (Block.haltBool false).len := by rw [Block.haltBool_len]; decide
  have hH1_pos : 0 < (Block.haltBool true).len := by rw [Block.haltBool_len]; decide
  have hB0_pos : 0 < diagBranch0Closed.len := by
    dsimp only [diagBranch0Closed]; rw [Block.seq2_len]; omega
  have hB1_pos : 0 < diagBranch1Closed.len := by
    dsimp only [diagBranch1Closed]; rw [Block.seq2_len]; omega
  have hCl_pos : 0 < diagClassifyClosed.len := by
    dsimp only [diagClassifyClosed, seq4Closed]; omega
  have hUnp_pos : 0 < diagUnpackAndRun.len := by
    dsimp only [diagUnpackAndRun]; rw [Block.seq_len]
    exact Nat.lt_of_lt_of_le (compileLStackBlock_pos _) (Nat.le_add_right _ _)
  have hAft_pos : 0 < diagAfterParse.len := by
    dsimp only [diagAfterParse]; rw [Block.seq2_len]; omega
  have hBody_pos : 0 < diagFullBody.len := by
    dsimp only [diagFullBody]; rw [Block.seq2_len]; omega
  have hAtom := hfull.seq_left (Or.inr hBody_pos)
  have hBody := hfull.seq_right
  obtain ⟨hParse, hPRej, hAfter⟩ := hBody.seq2_parts (Or.inr hH0_pos) (Or.inr hAft_pos)
  obtain ⟨hSetup, hK0Rej, hUnpRun⟩ := hAfter.seq2_parts (Or.inr hH0_pos) (Or.inr hUnp_pos)
  have hUnp := hUnpRun.seq_left (Or.inr hCl_pos)
  have hClsClosed := hUnpRun.seq_right
  obtain ⟨hCls, hC0, hC1, hC2, hC3⟩ := seq4Closed_parts hClsClosed hH0_pos hB0_pos hB1_pos hH0_pos
  obtain ⟨hB0, hB0_f, hB0_t⟩ := hC1.seq2_parts (Or.inr hH0_pos) (Or.inr hH1_pos)
  obtain ⟨hB1, hB1_f, hB1_t⟩ := hC2.seq2_parts (Or.inr hH0_pos) (Or.inr hH1_pos)
  have hInitStep : ∀ (z y : Word),
      Executes (step diagProg) (initial (bmPairWord z y)) 1
        (0 + (Block.atom 1).len, ([], none, (encodeDelimX z ++ y).map some)) := fun z y => by
    have ha : action 1 (initial (bmPairWord z y)).2 =
        some ([], none, (encodeDelimX z ++ y).map some) := by
      simp only [action, ↓reduceIte, dl_left_initial_bmPairWord]
    have h1 := Block.atom_exec hAtom ha
    rwa [exits1_app, entry_of_pos hBody_pos] at h1
  have h2pow : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  cases hp : parseDiagWord x with
  | none =>
      have hEval : ∀ y : Word, BinaryMachine.evaluate diagProg (bmPairWord x y) B = some false := fun y => by
        have s₀ := hInitStep x y
        obtain ⟨t₁, ht₁, td₁, s₁⟩ := (parseDiagInput_exec hParse x y).2 hp
        have s₂ := Block.haltBool_exec false hPRej td₁
        dsimp only [exits2] at s₁
        rw [entry_of_pos hParse_pos, entry_of_pos hH0_pos] at s₁
        exact evaluate_of_executes_halt (by dsimp only [B]; clear * - ht₁ h2pow; omega)
          (execComp (execComp s₀ s₁) s₂.1) s₂.2
      refine ⟨fun y => ⟨false, hEval y⟩, ?_⟩
      change diagLang x = true ↔ ∃ y, BinaryMachine.evaluate diagProg (bmPairWord x y) B = some true
      simp only [diagLang, hp, hEval, Option.some.injEq, Bool.false_eq_true, exists_false]
  | some eck =>
      rcases eck with ⟨e, c, k⟩
      have hx_eq : x = diagWord e c k := dl_parseDiagWord_eq_some hp
      subst hx_eq
      have hxlen : (diagWord e c k).length = e + c + k + 2 := by rw [diagWord_length]; omega
      by_cases hk0 : k = 0
      · subst hk0
        have hEval : ∀ y : Word, BinaryMachine.evaluate diagProg (bmPairWord (diagWord e c 0) y) B =
            some false := fun y => by
          have s₀ := hInitStep (diagWord e c 0) y
          have s₁ := (parseDiagInput_exec hParse (diagWord e c 0) y).1 e c 0 rfl
          have s₂ := (setupDiagRegs_exec 16 (by decide) hSetup e c 0 (y.map some)).1 rfl
          have s₃ := Block.haltBool_exec false hK0Rej
            (diagRawEC c ++ [none] ++ diagRawEC e ++ [none], none, some false :: none :: y.map some)
          dsimp only [exits2] at s₁ s₂
          rw [entry_of_pos hParse_pos, entry_of_pos hAft_pos] at s₁
          rw [entry_of_pos hH0_pos] at s₂
          exact evaluate_of_executes_halt (by dsimp only [B]; rw [hxlen] at h2pow ⊢; clear * - h2pow; omega)
            (execComp (execComp (execComp s₀ s₁) s₂) s₃.1) s₃.2
        refine ⟨fun y => ⟨false, hEval y⟩, ?_⟩
        have hltA : 0 < diagA e c := by dsimp only [diagA]; omega
        change diagLang (diagWord e c 0) = true ↔
          ∃ y, BinaryMachine.evaluate diagProg (bmPairWord (diagWord e c 0) y) B = some true
        simp only [diagLang, parseDiagWord_diagWord, hltA, ↓reduceIte, hEval,
          Option.some.injEq, Bool.false_eq_true, exists_false]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hcube := dl_cube_600_le_two_pow (e + c + k + 2)
        have hpre_bd : 10 ^ 7 * (e + c + k + 600) ^ 3 + 400 * (e + c + k + 10) ^ 2 +
            8 * (e + c + k) + 130 ≤ 2 * 10 ^ 16 * 2 ^ (e + c + k + 2) + 10 ^ 16 := by
          have h1 : e + c + k + 600 ≤ e + c + k + 2 + 600 := by omega
          have hcb := Nat.pow_le_pow_left h1 3
          have hsq1 : (e + c + k + 10) ^ 2 ≤ (e + c + k + 2 + 600) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have hsq2 : (e + c + k + 2 + 600) ^ 2 ≤ (e + c + k + 2 + 600) ^ 3 := by
            rw [Nat.pow_succ _ 2]; exact Nat.le_mul_of_pos_right _ (by omega)
          have hlin : e + c + k ≤ (e + c + k + 2 + 600) ^ 3 :=
            le_trans (by omega : e + c + k ≤ e + c + k + 2 + 600)
              (le_trans (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)) hsq2)
          clear * - hcube hcb hsq1 hsq2 hlin; omega
        have hprefix : ∀ y : Word,
            ∃ t ≤ 400 * (e + c + k + 10) ^ 2 + 8 * (e + c + k) + 130, ∃ M₃ ≥ 2,
              Executes (step diagProg) (initial (bmPairWord (diagWord e c k) y)) t
                (0 + (Block.atom 1).len + parseDiagInput.len + (Block.haltBool false).len +
                  (setupDiagRegs 16).len + (Block.haltBool false).len +
                  (compileLStackBlock diagUnpackECKBlock).len,
                  stLeftTape (mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
                    [] [] [] [] [] [] [] [] [] [] [] [] []) M₃ (y.map some)) := fun y => by
          have s₀ := hInitStep (diagWord e c k) y
          have s₁ := (parseDiagInput_exec hParse (diagWord e c k) y).1 e c k rfl
          obtain ⟨t₂, ht₂, s₂⟩ := (setupDiagRegs_exec 16 (by decide) hSetup e c k (y.map some)).2 hk1
          obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := diagUnpackECKBlock_exec hUnp e c k hk1 2 (le_refl 2) (y.map some)
          dsimp only [exits2] at s₁ s₂
          rw [entry_of_pos hParse_pos, entry_of_pos hAft_pos] at s₁
          rw [entry_of_pos hUnp_pos] at s₂
          rw [exits1_app, entry_of_pos hCl_pos] at s₃
          exact ⟨_, by clear * - ht₂ ht₃; omega, M₃, hM₃, execComp (execComp (execComp s₀ s₁) s₂) s₃⟩
        by_cases hltA : k < diagA e c
        · have hEval : ∀ y : Word, BinaryMachine.evaluate diagProg (bmPairWord (diagWord e c k) y) B =
              some false := fun y => by
            obtain ⟨t₁, ht₁, M₃, hM₃, s₁⟩ := hprefix y
            obtain ⟨t₂, ht₂, M₂, _, rg₂, s₂⟩ := (diagClassifyBlock_exec hCls e c k M₃ hM₃ (y.map some)).1 hltA
            dsimp only [exits4] at s₂
            have s₃ := Block.haltBool_exec false hC0 (stLeftTape rg₂ M₂ (y.map some))
            exact evaluate_of_executes_halt (by dsimp only [B]; rw [hxlen]; clear * - ht₁ ht₂ hpre_bd; omega)
              (execComp (execComp s₁ s₂) s₃.1) s₃.2
          refine ⟨fun y => ⟨false, hEval y⟩, ?_⟩
          change diagLang (diagWord e c k) = true ↔
            ∃ y, BinaryMachine.evaluate diagProg (bmPairWord (diagWord e c k) y) B = some true
          simp only [diagLang, parseDiagWord_diagWord, hltA, ↓reduceIte, hEval,
            Option.some.injEq, Bool.false_eq_true, exists_false]
        · have hka : diagA e c ≤ k := Nat.le_of_not_lt hltA
          by_cases hltB : k < diagB e c
          · let W := diagWBound (e + c + k + 2 + 1) c
            let s := diagShift (e + c + k + 2 + 1) c
            have hEval : ∀ y : Word, BinaryMachine.evaluate diagProg (bmPairWord (diagWord e c k) y) B =
                some (decide (y.length ≤ W ∧
                  BinaryMachine.evalCode e (bmPairWord (diagWord e c (k + 1)) y) (2 ^ s) = some true)) := fun y => by
              obtain ⟨t₁, ht₁, M₃, hM₃, s₁⟩ := hprefix y
              obtain ⟨t₂, ht₂, M₄, hM₄, s₂⟩ := (diagClassifyBlock_exec hCls e c k M₃ hM₃ (y.map some)).2.1 hka hltB
              dsimp only [exits4] at s₂
              obtain ⟨t₃, ht₃, td', s₃⟩ := diagBranch0Block_exec hB0 e c k M₄ hka hM₄ y
              dsimp only [W, s] at s₃ ⊢
              cases hans : decide (y.length ≤ diagWBound (e + c + k + 2 + 1) c ∧
                  BinaryMachine.evalCode e (bmPairWord (diagWord e c (k + 1)) y)
                    (2 ^ diagShift (e + c + k + 2 + 1) c) = some true)
              · simp only [hans, Bool.false_eq_true, ↓reduceIte, exits2] at s₃
                rw [entry_of_pos hH0_pos] at s₃
                have s₄ := Block.haltBool_exec false hB0_f td'
                exact evaluate_of_executes_halt
                  (by dsimp only [B]; rw [hxlen]; clear * - ht₁ ht₂ ht₃ hpre_bd; omega)
                  (execComp (execComp (execComp s₁ s₂) s₃) s₄.1) s₄.2
              · simp only [hans, ↓reduceIte, exits2] at s₃
                rw [entry_of_pos hH1_pos] at s₃
                have s₄ := Block.haltBool_exec true hB0_t td'
                exact evaluate_of_executes_halt
                  (by dsimp only [B]; rw [hxlen]; clear * - ht₁ ht₂ ht₃ hpre_bd; omega)
                  (execComp (execComp (execComp s₁ s₂) s₃) s₄.1) s₄.2
            refine ⟨fun y => ⟨_, hEval y⟩, ?_⟩
            change diagLang (diagWord e c k) = true ↔
              ∃ y, BinaryMachine.evaluate diagProg (bmPairWord (diagWord e c k) y) B = some true
            simp only [diagLang, parseDiagWord_diagWord, hltA, hltB, ↓reduceIte, hEval,
              Option.some.injEq, decide_eq_true_eq, List.any_eq_true, hxlen]
            exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, (mem_wordsUpTo_iff _ _).mp h1, beq_iff_eq.mp h2⟩,
              fun ⟨y, h1, h2⟩ => ⟨y, (mem_wordsUpTo_iff _ _).mpr h1, beq_iff_eq.mpr h2⟩⟩
          · by_cases heqB : k = diagB e c
            · let a := diagA e c
              let na := e + c + a + 2
              let W := diagWBound na c
              let s := diagShift na c
              let ans1 := !(wordsUpTo W).any (fun w =>
                BinaryMachine.evalCode e (bmPairWord (diagWord e c a) w) (2 ^ s) == some true)
              have hEval : ∀ y : Word,
                  BinaryMachine.evaluate diagProg (bmPairWord (diagWord e c k) y) B =
                    some ans1 := fun y => by
                obtain ⟨t₁, ht₁, M₃, hM₃, s₁⟩ := hprefix y
                obtain ⟨t₂, ht₂, M₄, hM₄, s₂⟩ := (diagClassifyBlock_exec hCls e c k M₃ hM₃ (y.map some)).2.2.1 heqB
                dsimp only [exits4] at s₂
                obtain ⟨t₃, ht₃, td', s₃⟩ := diagBranch1Block_exec hB1 e c M₄ hM₄ y
                rw [← heqB] at s₃ ht₃
                change Executes (step diagProg) _ t₃ (exits2 _ _ (if ans1 then 1 else 0), td') at s₃
                cases hans : ans1
                · simp only [hans, Bool.false_eq_true, ↓reduceIte, exits2] at s₃
                  rw [entry_of_pos hH0_pos] at s₃
                  have s₄ := Block.haltBool_exec false hB1_f td'
                  exact evaluate_of_executes_halt
                    (by dsimp only [B]; rw [hxlen]; clear * - ht₁ ht₂ ht₃ hpre_bd; omega)
                    (execComp (execComp (execComp s₁ s₂) s₃) s₄.1) s₄.2
                · simp only [hans, ↓reduceIte, exits2] at s₃
                  rw [entry_of_pos hH1_pos] at s₃
                  have s₄ := Block.haltBool_exec true hB1_t td'
                  exact evaluate_of_executes_halt
                    (by dsimp only [B]; rw [hxlen]; clear * - ht₁ ht₂ ht₃ hpre_bd; omega)
                    (execComp (execComp (execComp s₁ s₂) s₃) s₄.1) s₄.2
              refine ⟨fun y => ⟨ans1, hEval y⟩, ?_⟩
              have hna_len : (diagWord e c (diagA e c)).length = na := by
                rw [diagWord_length]; dsimp only [na, a]; omega
              have hdl : diagLang (diagWord e c k) = ans1 := by
                simp only [diagLang, parseDiagWord_diagWord, hltA, hltB, ↓reduceIte, hna_len]
                rw [ite_eq_left_iff.mpr (fun h => absurd heqB h)]
              change diagLang (diagWord e c k) = true ↔
                ∃ y, BinaryMachine.evaluate diagProg (bmPairWord (diagWord e c k) y) B = some true
              simp only [hdl, hEval, Option.some.injEq, exists_const]
            · have hgtB : diagB e c < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hltB) (Ne.symm heqB)
              have hEval : ∀ y : Word, BinaryMachine.evaluate diagProg (bmPairWord (diagWord e c k) y) B =
                  some false := fun y => by
                obtain ⟨t₁, ht₁, M₃, hM₃, s₁⟩ := hprefix y
                obtain ⟨t₂, ht₂, M₂, _, rg₂, s₂⟩ := (diagClassifyBlock_exec hCls e c k M₃ hM₃ (y.map some)).2.2.2 hgtB
                dsimp only [exits4] at s₂
                have s₃ := Block.haltBool_exec false hC3 (stLeftTape rg₂ M₂ (y.map some))
                exact evaluate_of_executes_halt (by dsimp only [B]; rw [hxlen]; clear * - ht₁ ht₂ hpre_bd; omega)
                  (execComp (execComp s₁ s₂) s₃.1) s₃.2
              refine ⟨fun y => ⟨false, hEval y⟩, ?_⟩
              change diagLang (diagWord e c k) = true ↔
                ∃ y, BinaryMachine.evaluate diagProg (bmPairWord (diagWord e c k) y) B = some true
              simp only [diagLang, parseDiagWord_diagWord, hltA, hltB, heqB, ↓reduceIte, hEval,
                Option.some.injEq, Bool.false_eq_true, exists_false]

/-- **Concrete Physical `BinaryMachine` Witness-Separated Nondeterministic Time Hierarchy:**
`diagLang ∈ InBM_NTIME (2^n)` (`⊆ InBM_NE ⊆ InBM_NEXP`), yet
`diagLang ∉ InBM_NTIME_Witness W T` for every witness length `W(n) ≤ 2^(n/3)` and transition budget
`T(n) * (n + 2)^15 ≤ 2^n`. -/
theorem bm_ntime_witness_hierarchy {W T : Nat → Nat} (hW : ∃ n₀, ∀ n ≥ n₀, W n ≤ 2 ^ (n / 3))
    (hT : ∃ n₀, ∀ n ≥ n₀, T n * (n + 2) ^ 15 ≤ 2 ^ n) :
    ∃ L : Word → Bool, InBM_NTIME (fun n => 2 ^ n) L ∧ ¬ InBM_NTIME_Witness W T L :=
  ⟨diagLang, diagLang_in_bm_ntime_2pow, diagLang_not_in_bm_ntime_witness hW hT⟩

/-- **Concrete Physical `BinaryMachine` Nondeterministic Time Hierarchy:**
for every time bound `t(n)` eventually `≤ 2^(n/3)`, there exists a language in `InBM_NTIME (2^n)`
outside `InBM_NTIME t`. -/
theorem bm_ntime_hierarchy {t : Nat → Nat} (ht : ∃ n₀, ∀ n ≥ n₀, t n ≤ 2 ^ (n / 3)) :
    ∃ L : Word → Bool, InBM_NTIME (fun n => 2 ^ n) L ∧ ¬ InBM_NTIME t L :=
  ⟨diagLang, diagLang_in_bm_ntime_2pow, diagLang_not_in_bm_ntime ht⟩

end PNP.WilliamsBinaryInstantiation
