/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.WilliamsBinaryInstantiationCore

/-!
# Left-Stack Macro Combinators and Stage-1 Tape Adapters for `BinaryMachine`

This module provides reusable, strictly polynomial-clocked `Block` and `LStackBlock`
combinators over `PNP.WilliamsBinaryInstantiationCore` used to construct the explicit
`BinaryMachine` diagonalizing verifier in `PNP.WilliamsBinaryInstantiationDiag`:

1. **Logarithmic Bit-Length Arithmetic (`binLen`):**
   - `binLen`, `lt_two_pow_binLen`, `two_pow_binLen_le`, and `lt_two_pow_iff_binLen_le`
     relating natural numbers cleanly to binary bit-lengths.
2. **Stage 1-to-Stack Adapter & Framed-Call Tape Gadgets:**
   - `ecWord`, `kWord`, `seq2`, `checkKPosBlock`, `setupDiagRegs`, `wipeLeftAndEnterHead`,
     `clearSomeTrueRight`, and `prepFramedCallRight` preparing framed call inputs without
     reading exterior tape suffix `R`.
3. **Canonical Shortlex Enumeration (`shortlexStep`, `wordRank`):**
   - Bijection `Word ≃ Nat` via `wordRank` and step-by-step register increment.
4. **Left-Stack Macros (`sb*`):**
   - Verified linear/polynomial subroutines: `sbDrainWhile`, `sbClear`, `sbRevMove`,
     `sbRevCopy2`, `sbCopy`, `sbRevPushRight`, `sbMulTo`, `sbPushUnary`, `sbPush512`,
     `sbUnaryPow2`, `sbCmpLen`, `sbCopyCmpClr`, `sbDivConst`, `sbBinLen`,
     `sbBoundedReadInput`, `sbShortlexNext`, `sbRevPushMarkedPairsRight`, and `sbSubClamp`.
-/

namespace PNP.WilliamsBinaryInstantiation

open PNP.BinaryMachine
open PNP.BinaryBlock
open PNP.BinarySubroutineComposition
open PNP.ClockedSearch
open PNP.OracleCircuit

/-- Bit-length of `c` in non-empty little-endian binary (`binLen 0 = 1`, `binLen (c+1) = log₂(c+1) + 1`). -/
def binLen (c : Nat) : Nat := if c = 0 then 1 else Nat.log2 c + 1

/-- Strict upper bound `c < 2 ^ binLen c` for all `c : Nat`. -/
theorem lt_two_pow_binLen (c : Nat) : c < 2 ^ binLen c := by
  by_cases hc : c = 0
  · subst hc; decide
  · rw [binLen, ite_eq_right_iff.mpr (fun h => absurd h hc)]
    exact Nat.lt_log2_self

/-- Tight upper bound `2 ^ binLen c ≤ 2 * (c + 1)` for all `c : Nat`. -/
theorem two_pow_binLen_le (c : Nat) : 2 ^ binLen c ≤ 2 * (c + 1) := by
  by_cases hc : c = 0
  · subst hc; decide
  · rw [binLen, ite_eq_right_iff.mpr (fun h => absurd h hc), Nat.pow_succ, Nat.mul_comm _ 2]
    have hlog : 2 ^ Nat.log2 c ≤ c := Nat.log2_self_le hc
    omega


/-! ### Stage 1-to-Stack Adapter & Concrete Tape Helpers -/

/-- Canonical pair-unary register encoding matching `diagRawEC m`: `m` copies of `[true, false]`. -/
def ecWord (m : Nat) : Word :=
  (List.replicate m [true, false]).flatten

/-- Canonical initial `rK` register encoding matching `diagRawK k` for `1 ≤ k`:
`[false, false]` prepended to `ecWord (k - 1)`. -/
def kWord (k : Nat) : Word :=
  false :: false :: ecWord (k - 1)

/-- Exact length of `ecWord m` (`2 * m`). -/
@[simp]
theorem ecWord_length (m : Nat) : (ecWord m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [ecWord, List.replicate_succ, List.flatten_cons, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢
      omega

/-- Exact correspondence between `diagRawEC m` and `ecWord m ++ [true]`. -/
theorem diagRawEC_eq (m : Nat) : diagRawEC m = (ecWord m ++ [true]).map some := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have heq : (ecWord (m + 1) ++ [true]).map some =
          [some true, some false] ++ (ecWord m ++ [true]).map some := by
        simp [ecWord, List.replicate_succ, List.flatten_cons]
      rw [heq, ← ih]
      simp only [diagRawEC, List.replicate_succ, List.flatten_cons, List.cons_append,
        List.nil_append]

/-- Exact correspondence between `diagRawK k` (`1 ≤ k`) and `kWord k ++ [true]`. -/
theorem diagRawK_eq {k : Nat} (hk : 1 ≤ k) : diagRawK k = (kWord k ++ [true]).map some := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [kWord, Nat.add_sub_cancel, diagRawK, List.replicate_succ, List.flatten_cons,
    List.cons_append, List.nil_append, List.map_cons]
  have ih := diagRawEC_eq m
  change some false :: some false :: diagRawEC m =
    some false :: some false :: (ecWord m ++ [true]).map some
  rw [ih]

/-- Two-way branching sequential combinator on `Block 2`, chaining exit `0` into `C₀` and exit `1`
into `C₁` (using `C₁` via a dummy unreachable slot `2` in `seq3`). -/
def seq2 {m : Nat} (hm : 0 < m) (B : Block 2) (C₀ C₁ : Block m) : Block m :=
  seq3 (B.retarget (fun i => if i.val = 0 then 0 else 1)) C₀ C₁ (jumpExit ⟨0, hm⟩)

/-- `seq2 hm B C₀ C₁` always has strictly positive block length. -/
theorem seq2_pos {m : Nat} (hm : 0 < m) (B : Block 2) (C₀ C₁ : Block m) :
    0 < (seq2 hm B C₀ C₁).len := by
  dsimp only [seq2]; rw [seq3_len, jumpExit_len]; omega

/-- Installation decomposition for `seq2`: extracts `Installed B`, `Installed C₀`, and
`Installed C₁` with exact exit wiring. -/
theorem Installed.seq2_parts {m : Nat} (hm : 0 < m) {B : Block 2} {C₀ C₁ : Block m}
    {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hpos₀ : 0 < C₀.len) (hpos₁ : 0 < C₁.len)
    (hinst : Installed (seq2 hm B C₀ C₁) p base exits) :
    Installed B p base (exits2 (base + B.len) (base + B.len + C₀.len)) ∧
    Installed C₀ p (base + B.len) exits ∧
    Installed C₁ p (base + B.len + C₀.len) exits := by
  dsimp only [seq2] at hinst; obtain ⟨hB, h0, h1, _⟩ := Installed.seq3_parts hm hinst
  have hB' := hB.retarget; rw [Block.retarget_len] at hB' h0 h1
  have hex : (fun i : Fin 2 =>
      exits3 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)
        (entry (jumpExit ⟨0, hm⟩) (base + B.len + C₀.len + C₁.len) exits)
        (if i.val = 0 then (0 : Fin 3) else 1)) = exits2 (base + B.len) (base + B.len + C₀.len) := by
    funext i; fin_cases i <;> simp [exits2, exits3, entry_of_pos hpos₀, entry_of_pos hpos₁]
  exact ⟨hex ▸ hB', h0, h1⟩

private theorem atom_seq_exec {m : Nat} (a : Nat) {B : Block m} {p : Program} {base : Nat}
    {exits : Fin m → Nat} (hb : Installed ((Block.atom a).seq B) p base exits)
    (hB : 0 < B.len) (t₁ : TapeData) {t₂ : TapeData} (ha : action a t₁ = some t₂) :
    Executes (step p) (base, t₁) 1 (base + (Block.atom a).len, t₂) := by
  have s := Block.atom_exec (hb.seq_left (Or.inr hB)) ha
  rwa [exits1_app, entry_of_pos hB] at s

/-- Checks whether `k = 0` (`exit 0`) or `1 ≤ k` (`exit 1`) on `parseDiagInput`'s output tape,
restoring the exact tape when `1 ≤ k`. -/
def checkKPosBlock : Block 2 :=
  (Block.atom 1).seq
    ((Block.atom 1).seq
      (seq3 (Block.branch3 (0, 3) (1, 2) (2, 2))
        (jumpExit 0) ((Block.atom 2).seq (jumpExit 1)) ((Block.atom 2).seq (jumpExit 1))))

private theorem checkKPosBlock_pos : 0 < checkKPosBlock.len := by
  dsimp only [checkKPosBlock]; simp [Block.seq_len]

/-- Execution semantics of `checkKPosBlock` on `(diagRawK k ++ [none] ++ rest, none, R)`:
exits to `0` when `k = 0`, and restores the exact tape at exit `1` in `5` steps when `1 ≤ k`. -/
theorem checkKPosBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed checkKPosBlock p base exits) (k : Nat) (rest R : List Symbol) :
    (k = 0 → Executes (step p) (base, (diagRawK k ++ [none] ++ rest, none, R))
      4 (exits 0, (rest, none, some false :: none :: R))) ∧
    (1 ≤ k → Executes (step p) (base, (diagRawK k ++ [none] ++ rest, none, R))
      5 (exits 1, (diagRawK k ++ [none] ++ rest, none, R))) := by
  dsimp only [checkKPosBlock] at hinst
  obtain ⟨hbr, h0, h1, _⟩ := Installed.seq3_parts (by decide : 0 < 2) hinst.seq_right.seq_right
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · subst hk; rw [show diagRawK 0 ++ [none] ++ rest = some false :: none :: rest from rfl]
    have s1 := atom_seq_exec 1 hinst (by simp [Block.seq_len]) (some false :: none :: rest, none, R) rfl
    have s2 := atom_seq_exec 1 hinst.seq_right (by simp [seq3_len]) (none :: rest, some false, none :: R) rfl
    have s3 := Block.branch3_exec hbr (by rfl : action _ (rest, none, some false :: none :: R) =
      some (rest, none, some false :: none :: R))
    have s4 := jumpExit_exec 0 h0 (rest, none, some false :: none :: R)
    simp only [exits3_zero, entry_of_pos (by decide : 0 < (jumpExit (k := 2) 0).len)] at s3
    rw [entry_of_pos (by decide : 0 < (jumpExit (k := 2) 0).len)] at s4
    exact execComp s1 (execComp s2 (execComp s3 s4))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show diagRawK (m + 1) ++ [none] ++ rest = some false :: some false :: (diagRawEC m ++ [none] ++ rest) by
      simp only [diagRawK, diagRawEC, List.replicate_succ, List.flatten_cons, List.cons_append,
        List.nil_append, List.append_assoc]]
    have s1 := atom_seq_exec 1 hinst (by simp [Block.seq_len])
      (some false :: some false :: (diagRawEC m ++ [none] ++ rest), none, R) rfl
    have s2 := atom_seq_exec 1 hinst.seq_right (by simp [seq3_len])
      (some false :: (diagRawEC m ++ [none] ++ rest), some false, none :: R) rfl
    have s3 := Block.branch3_exec hbr (by rfl : action _ (diagRawEC m ++ [none] ++ rest, some false,
      some false :: none :: R) = some (some false :: (diagRawEC m ++ [none] ++ rest), some false, none :: R))
    have s4 := atom_seq_exec 2 h1 (by decide : 0 < (jumpExit (k := 2) 1).len)
      (some false :: (diagRawEC m ++ [none] ++ rest), some false, none :: R) rfl
    have s5 := jumpExit_exec 1 h1.seq_right (some false :: some false :: (diagRawEC m ++ [none] ++ rest), none, R)
    simp only [exits3_one, entry_of_pos (by decide : 0 < ((Block.atom 2).seq (jumpExit (k := 2) 1)).len)] at s3
    rw [entry_of_pos (by decide : 0 < (jumpExit (k := 2) 1).len)] at s5
    exact execComp s1 (execComp s2 (execComp s3 (execComp s4 s5)))

private def setupDiagInit (K : Nat) : Block 1 :=
  hopLeft1.seq (hopLeft1.seq (hopLeft1.seq ((stInitLeftRegs (K - 3)).seq (hopRight1.seq (hopRight1.seq hopRight1)))))

private theorem setupDiagInit_pos (K : Nat) : 0 < (setupDiagInit K).len := by
  dsimp only [setupDiagInit]; simp [Block.seq_len, hopLeft1_len]

/-- Stage 1-to-stack adapter (`Block 2`): converts `parseDiagInput`'s exit-`1` left tape into
`stLeftTape (kWord k :: ecWord c :: ecWord e :: replicate (K - 3) []) 2 R` when `1 ≤ k`
(exit `1`), and rejects `k = 0` to exit `0`. -/
def setupDiagRegs (K : Nat) : Block 2 :=
  seq2 (by decide : 0 < 2) checkKPosBlock (jumpExit 0) ((setupDiagInit K).seq (jumpExit 1))

private theorem setupDiagRegs_pos (K : Nat) : 0 < (setupDiagRegs K).len := seq2_pos (by decide) _ _ _

/-- Execution semantics for `setupDiagRegs K` (`4 ≤ K`), preserving arbitrary right tape `R`. -/
theorem setupDiagRegs_exec (K : Nat) (hK : 4 ≤ K) {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed (setupDiagRegs K) p base exits) (e c k : Nat) (R : List Symbol) :
    (k = 0 → Executes (step p)
      (base, (diagRawK k ++ [none] ++ diagRawEC c ++ [none] ++ diagRawEC e ++ [none], none, R))
      5 (exits 0, (diagRawEC c ++ [none] ++ diagRawEC e ++ [none], none, some false :: none :: R))) ∧
    (1 ≤ k → ∃ t ≤ 4 * (e + c + k) + 5 * K + 30, Executes (step p)
      (base, (diagRawK k ++ [none] ++ diagRawEC c ++ [none] ++ diagRawEC e ++ [none], none, R))
      t (exits 1, stLeftTape (kWord k :: ecWord c :: ecWord e :: List.replicate (K - 3) []) 2 R)) := by
  dsimp only [setupDiagRegs] at hinst
  have hpos0 : 0 < (jumpExit (k := 2) 0).len := by decide
  have hpos1 : 0 < ((setupDiagInit K).seq (jumpExit (k := 2) 1)).len := by simp [Block.seq_len, setupDiagInit_pos]
  obtain ⟨hchk, h0, h1⟩ := Installed.seq2_parts (by decide : 0 < 2) hpos0 hpos1 hinst
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have s0 := (checkKPosBlock_exec hchk k (diagRawEC c ++ [none] ++ diagRawEC e ++ [none]) R).1 hk
    have s1 := jumpExit_exec 0 h0 (diagRawEC c ++ [none] ++ diagRawEC e ++ [none], none, some false :: none :: R)
    rw [exits2_zero] at s0; rw [entry_of_pos hpos0] at s1
    simpa only [List.append_assoc] using execComp s0 s1
  · have s0 := (checkKPosBlock_exec hchk k (diagRawEC c ++ [none] ++ diagRawEC e ++ [none]) R).2 hk
    rw [exits2_one] at s0
    have hinit_inst := h1.seq_left (Or.inr (by decide : 0 < (jumpExit (k := 2) 1).len))
    have hj_inst := h1.seq_right; dsimp only [setupDiagInit] at hinit_inst
    let ysK := (kWord k ++ [true]).reverse; let ysC := (ecWord c ++ [true]).reverse
    let ysE := (ecWord e ++ [true]).reverse
    have hysK_rev : ysK.reverse.map some = diagRawK k := by simp [ysK, diagRawK_eq hk]
    have hysC_rev : ysC.reverse.map some = diagRawEC c := by simp [ysC, diagRawEC_eq]
    have hysE_rev : ysE.reverse.map some = diagRawEC e := by simp [ysE, diagRawEC_eq]
    have hpos_j1 : 0 < (jumpExit (k := 2) 1).len := by decide
    have hpos_hr1 : 0 < hopRight1.len := by rw [hopRight1_len]; decide
    have hpos_hl1 : 0 < hopLeft1.len := by rw [hopLeft1_len]; decide
    have sl1 := hopLeft1_exec (ys := ysK) (hinit_inst.seq_left (Or.inl Nat.zero_lt_one))
      (by simp [ysK]) (diagRawEC c ++ [none] ++ diagRawEC e ++ [none]) R
    have sl2 := hopLeft1_exec (ys := ysC)
      (hinit_inst.seq_right.seq_left (Or.inr (by simp [Block.seq_len, stInitLeftRegs_pos])))
      (by simp [ysC]) (diagRawEC e ++ [none]) (ysK.map some ++ none :: R)
    have sl3 := hopLeft1_exec (ys := ysE) (hinit_inst.seq_right.seq_right.seq_left
      (Or.inr (by simp [Block.seq_len, stInitLeftRegs_pos])))
      (by simp [ysE]) [] (ysC.map some ++ none :: (ysK.map some ++ none :: R))
    rw [entry_of_pos hpos_hl1, exits1_app, hysK_rev] at sl1
    rw [entry_of_pos hpos_hl1, exits1_app, hysC_rev] at sl2
    rw [entry_of_pos hpos_hl1, exits1_app, hysE_rev] at sl3
    obtain ⟨t_init, ht_init, sinit⟩ := stInitLeftRegs_exec (K - 3)
      (hinit_inst.seq_right.seq_right.seq_right.seq_left (Or.inr (by simp [Block.seq_len, hopRight1_len])))
      (ysE.map some ++ none :: (ysC.map some ++ none :: (ysK.map some ++ none :: R)))
    rw [entry_of_pos (stInitLeftRegs_pos _)] at sinit
    let L_base := stEncodeLeft (stWords (List.replicate (K - 3) [])) ++ List.replicate 2 none
    have sr1 := hopRight1_exec (hinit_inst.seq_right.seq_right.seq_right.seq_right.seq_left
      (Or.inr (by simp [Block.seq_len, hopRight1_len])))
      ysE L_base (ysC.map some ++ none :: (ysK.map some ++ none :: R))
    have sr2 := hopRight1_exec (hinit_inst.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
      (Or.inr (by simp [hopRight1_len]))) ysC (diagRawEC e ++ none :: L_base) (ysK.map some ++ none :: R)
    have sr3 := hopRight1_exec hinit_inst.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
      ysK (diagRawEC c ++ none :: (diagRawEC e ++ none :: L_base)) R
    rw [entry_of_pos hpos_hr1, exits1_app, hysE_rev] at sr1
    rw [entry_of_pos hpos_hr1, exits1_app, hysC_rev] at sr2
    rw [entry_of_pos hpos_hr1, hysK_rev] at sr3
    have hL_final : diagRawK k ++ none :: (diagRawEC c ++ none :: (diagRawEC e ++ none :: L_base)) =
        stEncodeLeft (stWords (kWord k :: ecWord c :: ecWord e :: List.replicate (K - 3) [])) ++
          List.replicate 2 none := by
      obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ K - 3)
      have h1 : diagRawEC e ++ none :: stEncodeLeft (stWords (List.replicate (K - 3) [])) =
          stEncodeLeft (stWords (ecWord e :: List.replicate (K - 3) [])) := by
        rw [diagRawEC_eq, show K - 3 = m' + 1 by omega, List.replicate_succ]; rfl
      have h2 : diagRawEC c ++ none :: stEncodeLeft (stWords (ecWord e :: List.replicate (K - 3) [])) =
          stEncodeLeft (stWords (ecWord c :: ecWord e :: List.replicate (K - 3) [])) := by rw [diagRawEC_eq]; rfl
      have h3 : diagRawK k ++ none :: stEncodeLeft (stWords (ecWord c :: ecWord e :: List.replicate (K - 3) [])) =
          stEncodeLeft (stWords (kWord k :: ecWord c :: ecWord e :: List.replicate (K - 3) [])) := by
        rw [diagRawK_eq hk]; rfl
      dsimp only [L_base]; rw [← h1] at h2; rw [← h2] at h3; rw [← h3]
      simp only [List.append_assoc, List.cons_append]
    rw [entry_of_pos (by simp [Block.seq_len, hpos_hl1, stInitLeftRegs_pos, hpos_hr1]), Nat.add_assoc] at sl1 sl2
    rw [entry_of_pos (by simp [Block.seq_len, stInitLeftRegs_pos, hpos_hr1]), Nat.add_assoc] at sl3
    rw [entry_of_pos (by simp [Block.seq_len, hpos_hr1]), Nat.add_assoc] at sinit sr1
    rw [entry_of_pos hpos_hr1, Nat.add_assoc] at sr2
    rw [entry_of_pos hpos_j1, exits1_app] at sr3
    change Executes (step p) _ _ (base + checkKPosBlock.len + (jumpExit (k := 2) 0).len +
      (setupDiagInit K).len, _) at sr3
    have hj := jumpExit_exec 1 hj_inst
      (stLeftTape (kWord k :: ecWord c :: ecWord e :: List.replicate (K - 3) []) 2 R)
    rw [entry_of_pos hpos_j1] at hj
    simp only [Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append]
      at s0 sl1 sl2 sl3 sinit sr1 sr2 sr3 hj
    rw [hL_final] at sr3
    have hysK_len : ysK.length = 2 * k + 1 := by simp [ysK, kWord]; omega
    have hysC_len : ysC.length = 2 * c + 1 := by simp [ysC]
    have hysE_len : ysE.length = 2 * e + 1 := by simp [ysE]
    refine ⟨5 + (ysK.length + 2 + (ysC.length + 2 + (ysE.length + 2 +
      (t_init + (ysE.length + 2 + (ysC.length + 2 + (ysK.length + 2 + 1))))))), by omega, ?_⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append, stLeftTape, Nat.add_assoc] using
      execComp s0 (execComp sl1 (execComp sl2 (execComp sl3
        (execComp sinit (execComp sr1 (execComp sr2 (execComp sr3 hj)))))))

private theorem replicate_append_cons {α : Type _} (n : Nat) (x : α) (l : List α) :
    List.replicate n x ++ x :: l = x :: (List.replicate n x ++ l) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change x :: (List.replicate m x ++ x :: l) = x :: (x :: (List.replicate m x ++ l))
      rw [ih]

private def wipeLeftStepLoop : Nat → Block 1
  | 0 => Block.nop
  | d + 1 => ((Block.atom 1).seq (Block.atom 3)).seq (wipeLeftStepLoop d)

/-- Fixed-width left erasure helper (`Block 1`): wipes `d` left cells to `none` and moves `1` cell
right onto the head of `u` so `toConfig_blanks_initial` applies directly to `Branch 1`. -/
def wipeLeftAndEnterHead (d : Nat) : Block 1 :=
  (wipeLeftStepLoop d).seq ((repBlock1 d (Block.atom 2)).seq (Block.atom 2))

private theorem wipeLeftStepLoop_exec {p : Program} :
    ∀ (d : Nat) (l₁ l₂ r : List Symbol) (base : Nat) (exits : Fin 1 → Nat), l₁.length = d →
      Installed (wipeLeftStepLoop d) p base exits →
      Executes (step p) (entry (wipeLeftStepLoop d) base exits, (l₁ ++ l₂, none, r))
        (2 * d) (exits 0, (l₂, none, List.replicate d none ++ r)) := by
  intro d; induction d with
  | zero => intro l₁ _ _ _ _ hlen _; rw [List.length_eq_zero_iff.mp hlen]; exact Executes.refl _
  | succ d ih =>
      intro l₁ l₂ r base exits hlen hinst
      cases l₁ with
      | nil => simp at hlen
      | cons a tl =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          dsimp only [wipeLeftStepLoop] at hinst ⊢
          rw [entry_of_pos (by simp [Block.seq_len] :
            0 < (((Block.atom 1).seq (Block.atom 3)).seq (wipeLeftStepLoop d)).len)]
          have h12 := hinst.seq_left (Or.inl Nat.zero_lt_one)
          have s1 := Block.atom_exec (h12.seq_left (Or.inl Nat.zero_lt_one))
            (rfl : action 1 (a :: (tl ++ l₂), none, r) = some (tl ++ l₂, a, none :: r))
          have s2 := Block.atom_exec h12.seq_right
            (rfl : action 3 (tl ++ l₂, a, none :: r) = some (tl ++ l₂, none, none :: r))
          rw [exits1_app, entry_of_pos (by decide : 0 < (Block.atom 3).len)] at s1; rw [exits1_app] at s2
          have s3 := ih tl l₂ (none :: r) _ _ hlen hinst.seq_right
          rw [show List.replicate d (none : Symbol) ++ none :: r = List.replicate (d + 1) none ++ r by
            simp only [replicate_append_cons, List.replicate_succ, List.cons_append]] at s3
          exact (show 1 + (1 + 2 * d) = 2 * (d + 1) by omega) ▸ execComp s1 (execComp s2 s3)

private theorem repAtom2_exec {p : Program} :
    ∀ (d : Nat) (l r : List Symbol) (base : Nat) (exits : Fin 1 → Nat),
      Installed (repBlock1 d (Block.atom 2)) p base exits →
      Executes (step p) (entry (repBlock1 d (Block.atom 2)) base exits, (l, none, List.replicate d none ++ r))
        d (exits 0, (List.replicate d none ++ l, none, r)) := by
  intro d; induction d with
  | zero => intro _ _ _ _ _; exact Executes.refl _
  | succ d ih =>
      intro l r base exits hinst; dsimp only [repBlock1] at hinst ⊢
      rw [entry_seq, entry_of_pos (by decide : 0 < (Block.atom 2).len)]
      have s1 := Block.atom_exec (hinst.seq_left (Or.inl Nat.zero_lt_one))
        (rfl : action 2 (l, none, none :: (List.replicate d none ++ r)) =
          some (none :: l, none, List.replicate d none ++ r))
      rw [exits1_app] at s1; rw [← List.cons_append, ← List.replicate_succ] at s1
      have hc := execComp s1 (ih (none :: l) r _ _ hinst.seq_right)
      have hrep : List.replicate d (none : Symbol) ++ none :: l = List.replicate (d + 1) none ++ l := by
        simp only [replicate_append_cons, List.replicate_succ, List.cons_append]
      rwa [show 1 + d = d + 1 by omega, hrep] at hc

/-- Execution theorem for `wipeLeftAndEnterHead d`: consumes `l₁` of length `d` and enters `u`
with `List.replicate (d + M + 1) none` on the left tape in exact `3 * d + 1` steps. -/
theorem wipeLeftAndEnterHead_exec (d : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (wipeLeftAndEnterHead d) p base exits) (l₁ : List Symbol)
    (hlen : l₁.length = d) (M : Nat) (u : Word) :
    Executes (step p) (entry (wipeLeftAndEnterHead d) base exits, (l₁ ++ List.replicate M none, none, u.map some))
      (3 * d + 1) (exits 0, (List.replicate (d + M + 1) none, (u.map some).head?.getD none, (u.map some).tail)) := by
  dsimp only [wipeLeftAndEnterHead] at hinst ⊢; rw [entry_seq]
  have s1 := wipeLeftStepLoop_exec d l₁ (List.replicate M none) (u.map some) base
    (exits1 (entry ((repBlock1 d (Block.atom 2)).seq (Block.atom 2)) (base + (wipeLeftStepLoop d).len) exits))
    hlen (hinst.seq_left (Or.inl Nat.zero_lt_one))
  rw [entry_seq, exits1_app] at s1
  have s2 := repAtom2_exec d (List.replicate M none) (u.map some) _ _
    (hinst.seq_right.seq_left (Or.inl Nat.zero_lt_one))
  rw [exits1_app, entry_of_pos (by decide : 0 < (Block.atom 2).len)] at s2
  have s3 := Block.atom_exec hinst.seq_right.seq_right
    (rfl : action 2 (List.replicate d none ++ List.replicate M none, none, u.map some) =
      some (none :: (List.replicate d none ++ List.replicate M none), (u.map some).head?.getD none, (u.map some).tail))
  rw [entry_seq]
  have hc := execComp s1 (execComp s2 s3); dsimp only [right] at hc
  rwa [show 2 * d + (d + 1) = 3 * d + 1 by omega, ← List.replicate_add, ← List.replicate_succ] at hc

/-- Erases `[some true]` right of the tape head (`R ↦ none :: R`) in `3` steps without reading `R`. -/
def clearSomeTrueRight : Block 1 :=
  (Block.atom 2).seq ((Block.atom 3).seq (Block.atom 1))

/-- Exact `3`-step execution theorem for `clearSomeTrueRight`. -/
theorem clearSomeTrueRight_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed clearSomeTrueRight p base exits) (L R : List Symbol) :
    Executes (step p) (entry clearSomeTrueRight base exits, (L, none, some true :: R))
      3 (exits 0, (L, none, none :: R)) := by
  rw [entry_of_pos (by decide : 0 < clearSomeTrueRight.len)]; dsimp only [clearSomeTrueRight] at hinst
  have s1 := atom_seq_exec 2 hinst (by decide : 0 < ((Block.atom 3).seq (Block.atom 1)).len)
    (L, none, some true :: R) rfl
  have s2 := atom_seq_exec 3 hinst.seq_right (by decide : 0 < (Block.atom 1).len) (none :: L, some true, R) rfl
  have s3 := Block.atom_exec hinst.seq_right.seq_right (rfl : action 1 (none :: L, none, R) = some (L, none, none :: R))
  exact execComp s1 (execComp s2 s3)

private def pfcLoopNoneLeft : Block 1 :=
  Block.loop (Block.branch3 (1, 1) (0, 4) (0, 5))

private def pfcEraseLeftGap : Block 1 :=
  Block.loop
    (seq3 (Block.branch3 (0, 3) (1, 4) (2, 5))
      (jumpExit 0)
      ((Block.atom 3).seq ((Block.atom 2).seq (jumpExit 0)))
      ((Block.atom 3).seq ((Block.atom 2).seq (jumpExit 1))))

private def pfcPairBody : Block 2 :=
  seq3 (Block.branch3 (0, 3) (1, 4) (2, 2))
    (jumpExit 0)
    ((Block.atom 3).seq ((Block.atom 2).seq ((Block.atom 3).seq ((Block.atom 2).seq (jumpExit 0)))))
    (seq3 (Block.branch3 (0, 3) (1, 1) (2, 4))
      (jumpExit 0)
      ((Block.atom 4).seq ((Block.atom 2).seq ((Block.atom 2).seq (jumpExit 1))))
      ((Block.atom 1).seq ((Block.atom 2).seq ((Block.atom 2).seq (jumpExit 1)))))

private def pfcEraseRightGap : Block 1 :=
  Block.loop
    (seq3 (Block.branch3 (0, 3) (1, 4) (2, 5))
      (jumpExit 0)
      ((Block.atom 3).seq (jumpExit 0))
      ((Block.atom 3).seq ((Block.atom 2).seq (jumpExit 1))))

/-- Prepares `FramedCallCandidate.prepared H u none L R` on the right tape in `O(H + |u|)` steps
without ever stepping into `R`: consumes `u.flatMap (fun b => [true, b])` framed between
`[true] ++ (2*H - 1) trues ++ [false]` and `[false, false] ++ (2*H - 1) trues ++ [false]`. -/
def prepFramedCallRight : Block 1 :=
  (Block.atom 2).seq
    ((Block.atom 2).seq
      (pfcEraseLeftGap.seq
        ((Block.loop pfcPairBody).seq
          (pfcEraseRightGap.seq
            ((Block.atom 1).seq
              (pfcLoopNoneLeft.seq
                (skipLeftNonBlank.seq
                  (pfcLoopNoneLeft.seq (Block.atom 1)))))))))

private theorem pfcLoopNoneLeft_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed pfcLoopNoneLeft p base exits) : ∀ (m : Nat) (b : Bool) (l r : List Symbol),
      Executes (step p) (entry pfcLoopNoneLeft base exits, (List.replicate m none ++ some b :: l, none, r))
        (m + 2) (exits 0, (l, some b, List.replicate (m + 1) none ++ r)) := by
  have hB : Installed (Block.branch3 (k := 2) (1, 1) (0, 4) (0, 5)) p base (exits2 (exits 0) base) := by
    simpa only [entry_of_pos (by decide : 0 < (Block.branch3 (k := 2) (1, 1) (0, 4) (0, 5)).len)]
      using hinst.loop (by decide)
  rw [entry_of_pos (by decide : 0 < pfcLoopNoneLeft.len)]
  intro m; induction m with
  | zero =>
      intro b l r; simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
      have s0 := Block.branch3_exec hB (t := (some b :: l, none, r)) (t' := (l, some b, none :: r)) (by rfl)
      have s1 : Executes (step p) (base, (l, some b, none :: r)) 1 (exits 0, (l, some b, none :: r)) := by
        cases b
        · simpa only [exits2_zero] using Block.branch3_exec hB (t := (l, some false, none :: r))
            (t' := (l, some false, none :: r)) rfl
        · simpa only [exits2_zero] using Block.branch3_exec hB (t := (l, some true, none :: r))
            (t' := (l, some true, none :: r)) rfl
      simpa only [exits2_one, List.replicate_one, List.singleton_append] using execComp s0 s1
  | succ m ih =>
      intro b l r
      have s0 := Block.branch3_exec hB (t := (none :: (List.replicate m none ++ some b :: l), none, r))
        (t' := (List.replicate m none ++ some b :: l, none, none :: r)) rfl
      rw [exits2_one] at s0
      have s1 := ih b l (none :: r); rw [replicate_append_cons] at s1
      exact (show 1 + (m + 2) = m + 1 + 2 by omega) ▸ execComp s0 s1

private theorem pfcGapSuccStep_exec {p : Program} {b2 e0 bloop : Nat}
    (h2 : Installed ((Block.atom 3).seq ((Block.atom 2).seq (jumpExit (k := 2) 1))) p b2 (exits2 e0 bloop))
    (l tl : List Symbol) : Executes (step p) (b2, (l, some true, tl)) 3
      (bloop, (none :: l, tl.head?.getD none, tl.tail)) := by
  have s1 := atom_seq_exec 3 h2 (by simp [Block.seq_len]) (l, some true, tl) rfl
  have s2 := atom_seq_exec 2 h2.seq_right (by decide : 0 < (jumpExit (k := 2) 1).len) (l, none, tl) rfl
  have s3 := jumpExit_exec 1 h2.seq_right.seq_right (none :: l, tl.head?.getD none, tl.tail)
  rw [entry_of_pos (by decide : 0 < (jumpExit (k := 2) 1).len), exits2_one] at s3
  exact execComp s1 (execComp s2 s3)

private theorem pfcEraseLeftGap_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed pfcEraseLeftGap p base exits) : ∀ (k : Nat) (l r : List Symbol),
      Executes (step p) (entry pfcEraseLeftGap base exits,
        (l, (List.replicate k (some true) ++ some false :: r).head?.getD none,
          (List.replicate k (some true) ++ some false :: r).tail))
        (4 * (k + 1)) (exits 0, (List.replicate (k + 1) none ++ l, r.head?.getD none, r.tail)) := by
  obtain ⟨hbr, _, h1, h2⟩ := Installed.seq3_parts (by decide : 0 < 2) (hinst.loop (by simp [seq3_len]))
  rw [entry_of_pos (by decide : 0 < pfcEraseLeftGap.len)]
  intro k; induction k with
  | zero =>
      intro l r; simp only [List.replicate_zero, List.nil_append, List.head?_cons, Option.getD_some,
        List.tail_cons, Nat.zero_add, Nat.mul_one, List.replicate_one, List.singleton_append]
      have s0 := Block.branch3_exec hbr (by rfl : action _ (l, some false, r) = some (l, some false, r))
      have s1 := atom_seq_exec 3 h1 (by simp [Block.seq_len]) (l, some false, r) rfl
      have s2 := atom_seq_exec 2 h1.seq_right (by decide : 0 < (jumpExit (k := 2) 0).len) (l, none, r) rfl
      have s3 := jumpExit_exec 0 h1.seq_right.seq_right (none :: l, r.head?.getD none, r.tail)
      simp only [exits3_one, entry_of_pos (by simp [Block.seq_len] :
        0 < ((Block.atom 3).seq ((Block.atom 2).seq (jumpExit (k := 2) 0))).len)] at s0
      rw [entry_of_pos (by decide : 0 < (jumpExit (k := 2) 0).len), exits2_zero] at s3
      exact execComp s0 (execComp s1 (execComp s2 s3))
  | succ k ih =>
      intro l r; let tl := List.replicate k (some true) ++ some false :: r
      simp only [List.replicate_succ, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons]
      have s0 := Block.branch3_exec hbr (by rfl : action _ (l, some true, tl) = some (l, some true, tl))
      simp only [exits3_two, entry_of_pos (by simp [Block.seq_len] :
        0 < ((Block.atom 3).seq ((Block.atom 2).seq (jumpExit (k := 2) 1))).len)] at s0
      have hc := execComp s0 (execComp (pfcGapSuccStep_exec h2 l tl) (ih (none :: l) r))
      rw [replicate_append_cons, List.replicate_succ, List.cons_append] at hc
      exact (show 1 + (3 + 4 * (k + 1)) = 4 * (k + 1 + 1) by omega) ▸ hc

private theorem pfcPairLoop_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (Block.loop pfcPairBody) p base exits) : ∀ (u : Word) (l r : List Symbol),
      Executes (step p) (entry (Block.loop pfcPairBody) base exits,
        (l, (u.flatMap (fun b => [some true, some b]) ++ [some false, some false] ++ r).head?.getD none,
          (u.flatMap (fun b => [some true, some b]) ++ [some false, some false] ++ r).tail))
        (6 * u.length + 6) (exits 0, (none :: none :: (u.flatMap (fun b => [some b, some false])).reverse ++ l,
          r.head?.getD none, r.tail)) := by
  have hpos_b : 0 < pfcPairBody.len := by dsimp [pfcPairBody]; simp [seq3_len]
  have hB := hinst.loop hpos_b; dsimp only [pfcPairBody] at hB
  obtain ⟨hbr1, _, hsep, hbit⟩ := Installed.seq3_parts (by decide : 0 < 2) hB
  rw [entry_of_pos (by rw [Block.loop_len]; exact hpos_b)]
  intro u; induction u with
  | nil =>
      intro l r; simp only [List.flatMap_nil, List.nil_append, List.cons_append, List.head?_cons,
        Option.getD_some, List.tail_cons, List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil]
      have s0 := Block.branch3_exec hbr1
        (by rfl : action _ (l, some false, some false :: r) = some (l, some false, some false :: r))
      have s1 := atom_seq_exec 3 hsep (by simp [Block.seq_len]) (l, some false, some false :: r) rfl
      have s2 := atom_seq_exec 2 hsep.seq_right (by simp [Block.seq_len]) (l, none, some false :: r) rfl
      have s3 := atom_seq_exec 3 hsep.seq_right.seq_right (by simp [Block.seq_len]) (none :: l, some false, r) rfl
      have s4 := atom_seq_exec 2 hsep.seq_right.seq_right.seq_right
        (by decide : 0 < (jumpExit (k := 2) 0).len) (none :: l, none, r) rfl
      have s5 := jumpExit_exec 0 hsep.seq_right.seq_right.seq_right.seq_right
        (none :: none :: l, r.head?.getD none, r.tail)
      simp only [exits3_one, entry_of_pos (by simp [Block.seq_len] : 0 < ((Block.atom 3).seq ((Block.atom 2).seq
        ((Block.atom 3).seq ((Block.atom 2).seq (jumpExit (k := 2) 0))))).len)] at s0
      rw [entry_of_pos (by decide : 0 < (jumpExit (k := 2) 0).len), exits2_zero] at s5
      exact execComp s0 (execComp s1 (execComp s2 (execComp s3 (execComp s4 s5))))
  | cons b bs ih =>
      intro l r; let tailR := bs.flatMap (fun b => [some true, some b]) ++ [some false, some false] ++ r
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.head?_cons, Option.getD_some, List.tail_cons, List.length_cons]
      have s0 := Block.branch3_exec hbr1
        (by rfl : action _ (l, some true, some b :: tailR) = some (some true :: l, some b, tailR))
      obtain ⟨hbr2, _, hbF, hbT⟩ := Installed.seq3_parts (by decide : 0 < 2) hbit
      rw [exits3_two, entry_of_pos (by simp [seq3_len])] at s0
      have s_step : Executes (step p) (base + (Block.branch3 (k := 3) (0, 3) (1, 4) (2, 2)).len +
          (jumpExit (k := 2) 0).len + ((Block.atom 3).seq ((Block.atom 2).seq ((Block.atom 3).seq
            ((Block.atom 2).seq (jumpExit (k := 2) 0))))).len, (some true :: l, some b, tailR))
          5 (base, (some false :: some b :: l, tailR.head?.getD none, tailR.tail)) := by
        have step3 : ∀ {b' : Nat} {l2 : List Symbol} {h2 : Symbol},
            Installed ((Block.atom 2).seq ((Block.atom 2).seq (jumpExit (k := 2) 1))) p b' (exits2 (exits 0) base) →
            action 2 (l2, h2, some false :: tailR) = some (h2 :: l2, some false, tailR) →
            Executes (step p) (b', (l2, h2, some false :: tailR)) 3
              (base, (some false :: h2 :: l2, tailR.head?.getD none, tailR.tail)) := fun {b' l2 h2} hT2 ha => by
          have x1 := atom_seq_exec 2 hT2 (by simp [Block.seq_len]) (l2, h2, some false :: tailR) ha
          have x2 := atom_seq_exec 2 hT2.seq_right (by decide : 0 < (jumpExit (k := 2) 1).len)
            (h2 :: l2, some false, tailR) rfl
          have x3 := jumpExit_exec 1 hT2.seq_right.seq_right
            (some false :: h2 :: l2, tailR.head?.getD none, tailR.tail)
          rw [entry_of_pos (by decide : 0 < (jumpExit (k := 2) 1).len), exits2_one] at x3
          exact execComp x1 (execComp x2 x3)
        cases b with
        | false =>
            have s1 := Block.branch3_exec hbr2
              (by rfl : action _ (some true :: l, some false, tailR) = some (l, some true, some false :: tailR))
            have s2 := atom_seq_exec 4 hbF (by simp [Block.seq_len]) (l, some true, some false :: tailR) rfl
            simp only [exits3_one, entry_of_pos (by simp [Block.seq_len] :
              0 < ((Block.atom 4).seq ((Block.atom 2).seq ((Block.atom 2).seq (jumpExit (k := 2) 1)))).len)] at s1
            exact execComp s1 (execComp s2 (step3 hbF.seq_right rfl))
        | true =>
            have s1 := Block.branch3_exec hbr2
              (by rfl : action _ (some true :: l, some true, tailR) = some (some true :: l, some false, tailR))
            have s2 := atom_seq_exec 1 hbT (by simp [Block.seq_len]) (some true :: l, some false, tailR) rfl
            simp only [exits3_two, entry_of_pos (by simp [Block.seq_len] :
              0 < ((Block.atom 1).seq ((Block.atom 2).seq ((Block.atom 2).seq (jumpExit (k := 2) 1)))).len)] at s1
            exact execComp s1 (execComp s2 (step3 hbT.seq_right rfl))
      have hc := execComp s0 (execComp s_step (ih (some false :: some b :: l) r))
      have hrev : (bs.flatMap (fun b => [some b, some false])).reverse ++ some false :: some b :: l =
          (some b :: some false :: bs.flatMap (fun b => [some b, some false])).reverse ++ l := by
        simp [List.append_assoc]
      dsimp only [tailR] at hc; simp only [List.append_assoc, List.cons_append] at hc
      rwa [show 1 + (5 + (6 * bs.length + 6)) = 6 * (bs.length + 1) + 6 by omega, hrev] at hc

private theorem pfcEraseRightGap_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed pfcEraseRightGap p base exits) : ∀ (k : Nat) (l r : List Symbol),
      Executes (step p) (entry pfcEraseRightGap base exits,
        (l, (List.replicate k (some true) ++ some false :: r).head?.getD none,
          (List.replicate k (some true) ++ some false :: r).tail))
        (4 * k + 3) (exits 0, (List.replicate k none ++ l, none, r)) := by
  obtain ⟨hbr, _, h1, h2⟩ := Installed.seq3_parts (by decide : 0 < 2) (hinst.loop (by simp [seq3_len]))
  rw [entry_of_pos (by decide : 0 < pfcEraseRightGap.len)]
  intro k; induction k with
  | zero =>
      intro l r; simp only [List.replicate_zero, List.nil_append, List.head?_cons, Option.getD_some,
        List.tail_cons, Nat.mul_zero, Nat.zero_add]
      have s0 := Block.branch3_exec hbr (by rfl : action _ (l, some false, r) = some (l, some false, r))
      have s1 := atom_seq_exec 3 h1 (by decide : 0 < (jumpExit (k := 2) 0).len) (l, some false, r) rfl
      have s2 := jumpExit_exec 0 h1.seq_right (l, none, r)
      simp only [exits3_one, entry_of_pos (by simp [Block.seq_len] :
        0 < ((Block.atom 3).seq (jumpExit (k := 2) 0)).len)] at s0
      rw [entry_of_pos (by decide : 0 < (jumpExit (k := 2) 0).len), exits2_zero] at s2
      exact execComp s0 (execComp s1 s2)
  | succ k ih =>
      intro l r; let tl := List.replicate k (some true) ++ some false :: r
      simp only [List.replicate_succ, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons]
      have s0 := Block.branch3_exec hbr (by rfl : action _ (l, some true, tl) = some (l, some true, tl))
      simp only [exits3_two, entry_of_pos (by simp [Block.seq_len] :
        0 < ((Block.atom 3).seq ((Block.atom 2).seq (jumpExit (k := 2) 1))).len)] at s0
      have hc := execComp s0 (execComp (pfcGapSuccStep_exec h2 l tl) (ih (none :: l) r))
      rwa [show 1 + (3 + (4 * k + 3)) = 4 * (k + 1) + 3 by omega, replicate_append_cons] at hc

private theorem prepFramedCallRight_pos : 0 < prepFramedCallRight.len := by
  dsimp only [prepFramedCallRight]; simp [Block.seq_len]

/-- Execution theorem for `prepFramedCallRight`: converts the pushed right-tape layout into exact
`FramedCallCandidate.prepared H u none L R` in at most `20 * H + 10 * u.length + 25` steps
without ever inspecting `R`. -/
theorem prepFramedCallRight_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed prepFramedCallRight p base exits)
    (H : Nat) (hH : 1 ≤ H) (u : Word) (hu : u ≠ []) (L R : List Symbol) :
    ∃ t ≤ 20 * H + 10 * u.length + 25, Executes (step p) (entry prepFramedCallRight base exits,
      (L, none, [some true] ++ List.replicate (2 * H - 1) (some true) ++ [some false] ++
        u.flatMap (fun b => [some true, some b]) ++
        [some false, some false] ++ List.replicate (2 * H - 1) (some true) ++ [some false] ++ R))
      t (exits 0, (FramedCallCandidate.prepared H u none L R).2) := by
  rw [entry_of_pos prepFramedCallRight_pos]; dsimp only [prepFramedCallRight] at hinst
  let restGap := u.flatMap (fun b => [some true, some b]) ++
    [some false, some false] ++ List.replicate (2 * H - 1) (some true) ++ [some false] ++ R
  let afterU := List.replicate (2 * H - 1) (some true) ++ [some false] ++ R
  let g1 := List.replicate (2 * H - 1) (some true) ++ [some false] ++ restGap
  have s_a1 := atom_seq_exec 2 hinst (by simp [Block.seq_len]) (L, none, [some true] ++ g1)
    (rfl : action 2 (L, none, [some true] ++ g1) = some (none :: L, some true, g1))
  have s_a2 := atom_seq_exec 2 hinst.seq_right (by simp [Block.seq_len]) (none :: L, some true, g1)
    (rfl : action 2 (none :: L, some true, g1) = some (some true :: none :: L, g1.head?.getD none, g1.tail))
  have s_p12 := pfcEraseLeftGap_exec (hinst.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one))
    (2 * H - 1) (some true :: none :: L) restGap
  rw [entry_of_pos (by decide : 0 < pfcEraseLeftGap.len), exits1_app, entry_of_pos (by simp [Block.seq_len])] at s_p12
  have s_p3 := pfcPairLoop_exec (hinst.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one))
    u (List.replicate (2 * H) none ++ some true :: none :: L) afterU
  rw [entry_of_pos (by dsimp [pfcPairBody]; simp [seq3_len]), exits1_app,
    entry_of_pos (by simp [Block.seq_len])] at s_p3
  have s_p4 := pfcEraseRightGap_exec (hinst.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one))
    (2 * H - 1) (none :: none :: (u.flatMap (fun b => [some b, some false])).reverse ++
      (List.replicate (2 * H) none ++ some true :: none :: L)) R
  rw [entry_of_pos (by decide : 0 < pfcEraseRightGap.len), exits1_app, entry_of_pos (by simp [Block.seq_len])] at s_p4
  have hl_rep : List.replicate (2 * H - 1) (none : Symbol) ++ (none :: none ::
      (u.flatMap (fun b => [some b, some false])).reverse ++ (List.replicate (2 * H) none ++ some true :: none :: L)) =
      none :: (List.replicate (2 * H) none ++ ((u.flatMap (fun b => [some b, some false])).reverse ++
        (List.replicate (2 * H) none ++ some true :: none :: L))) := by
    simp only [List.cons_append]; rw [replicate_append_cons, replicate_append_cons]
    conv_lhs => rw [← List.cons_append, ← List.replicate_succ, show 2 * H - 1 + 1 = 2 * H by omega]
  rw [hl_rep] at s_p4
  have s_aL := atom_seq_exec 1 hinst.seq_right.seq_right.seq_right.seq_right.seq_right
    (by simp [Block.seq_len]) _ (rfl : action 1 (none :: (List.replicate (2 * H) none ++
        ((u.flatMap (fun b => [some b, some false])).reverse ++
          (List.replicate (2 * H) none ++ some true :: none :: L))), none, R) =
      some (List.replicate (2 * H) none ++ ((u.flatMap (fun b => [some b, some false])).reverse ++
        (List.replicate (2 * H) none ++ some true :: none :: L)), none, none :: R))
  let u_rest := u.dropLast; let u_last := u.getLast hu
  have hu_snoc : u = u_rest ++ [u_last] := (List.dropLast_append_getLast hu).symm
  have hmk_u : FramedCallCandidate.markedInput u = u.flatMap (fun b => [some b, some false]) := by
    cases hu' : u with | nil => exact absurd hu' hu | cons _ _ => rfl
  let ys_mk : Word := (u_rest.flatMap (fun b => [b, false]) ++ [u_last]).reverse
  have hmk_rev : (u.flatMap (fun b => [some b, some false])).reverse = some false :: ys_mk.map some := by
    conv_lhs => rw [hu_snoc]
    simp [ys_mk, List.flatMap_append, List.reverse_append, List.map_reverse, List.map_flatMap]
  have hmk_eq : FramedCallCandidate.markedInput u = (ys_mk.map some).reverse ++ [some false] := by
    rw [hmk_u]; simpa using congrArg List.reverse hmk_rev
  rw [hmk_rev] at s_aL s_p4 s_p3
  have s_n1 := pfcLoopNoneLeft_exec
    (hinst.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one))
    (2 * H) false (ys_mk.map some ++ (List.replicate (2 * H) none ++ some true :: none :: L)) (none :: R)
  rw [entry_of_pos (by decide : 0 < pfcLoopNoneLeft.len), exits1_app, entry_seq,
    entry_of_pos (by decide : 0 < skipLeftNonBlank.len)] at s_n1
  rw [show List.replicate (2 * H + 1) (none : Symbol) ++ none :: R = List.replicate (2 * (H + 1)) none ++ R by
    conv_rhs => rw [show 2 * (H + 1) = (2 * H + 1) + 1 by omega, List.replicate_succ', List.append_assoc]
    rfl] at s_n1
  have hmk_split : ys_mk.map some ++ (List.replicate (2 * H) none ++ some true :: none :: L) =
      ys_mk.map some ++ none :: (List.replicate (2 * H - 1) none ++ some true :: none :: L) := by
    conv_lhs => rw [← show (2 * H - 1) + 1 = 2 * H by omega, List.replicate_succ, List.cons_append]
  simp only [List.cons_append] at s_aL s_p4 s_p3; rw [hmk_split] at s_n1 s_aL s_p4 s_p3
  have s_sk := skipLeftNonBlank_exec
    (hinst.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one))
    ys_mk (some false) (List.replicate (2 * H - 1) none ++ some true :: none :: L)
    (List.replicate (2 * (H + 1)) none ++ R) ⟨false, rfl⟩
  rw [entry_of_pos (by decide : 0 < skipLeftNonBlank.len), exits1_app, entry_of_pos (by simp [Block.seq_len])] at s_sk
  rw [show (ys_mk.map some).reverse ++ some false :: (List.replicate (2 * (H + 1)) none ++ R) =
    FramedCallCandidate.markedInput u ++ List.replicate (2 * (H + 1)) none ++ R by
      rw [hmk_eq]; simp only [List.append_assoc, List.cons_append, List.nil_append]] at s_sk
  have s_n2 := pfcLoopNoneLeft_exec
    (hinst.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
      (Or.inl Nat.zero_lt_one))
    (2 * H - 1) true (none :: L) (FramedCallCandidate.markedInput u ++ List.replicate (2 * (H + 1)) none ++ R)
  rw [entry_of_pos (by decide : 0 < pfcLoopNoneLeft.len), exits1_app,
    entry_of_pos (by decide : 0 < (Block.atom 1).len), show 2 * H - 1 + 1 = 2 * H by omega] at s_n2
  have s_aF := Block.atom_exec
    hinst.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
    (rfl : action 1 (none :: L, some true, List.replicate (2 * H) none ++ FramedCallCandidate.markedInput u ++
        List.replicate (2 * (H + 1)) none ++ R) = some (L, none, [some true] ++ List.replicate (2 * H) none ++
        FramedCallCandidate.markedInput u ++ List.replicate (2 * (H + 1)) none ++ R))
  dsimp only [left, g1, afterU, restGap] at s_a1 s_a2 s_p12 s_p3 s_aL s_aF
  rw [show 2 * H - 1 + 1 = 2 * H by omega] at s_p12
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    List.tail_cons] at s_a1 s_a2 s_p12 s_p3 s_p4 s_aL s_n1 s_sk s_n2 s_aF
  have hys_len : ys_mk.length + 1 = 2 * u.length := by
    have hflat_len : ∀ xs : Word, (xs.flatMap (fun b => [some b, some false])).length = 2 * xs.length := fun xs => by
      induction xs with | nil => rfl | cons _ bs ih => simp [List.flatMap_cons] at ih ⊢; omega
    have hm : (FramedCallCandidate.markedInput u).length = 2 * u.length := by rw [hmk_u]; exact hflat_len u
    have := congrArg List.length hmk_eq
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_singleton] at this; omega
  refine ⟨1 + (1 + (4 * (2 * H) + (6 * u.length + 6 + (4 * (2 * H - 1) + 3 +
    (1 + (2 * H + 2 + (ys_mk.length + 2 + (2 * H - 1 + 2 + 1)))))))), by omega, ?_⟩
  simpa only [FramedCallCandidate.prepared, List.append_assoc, List.cons_append, List.nil_append,
    List.head?_cons, Option.getD_some] using execComp s_a1 (execComp s_a2 (execComp s_p12 (execComp s_p3
      (execComp s_p4 (execComp s_aL (execComp s_n1 (execComp s_sk (execComp s_n2 s_aF))))))))

/-- Successor in canonical shortlex order over `{false, true}*`: enumerates all `Word`s
in non-decreasing length order (`[]`, `[false]`, `[true]`, `[false, false]`, ...). -/
def shortlexStep : Word → Word
  | [] => [false]
  | false :: bs => true :: bs
  | true :: bs => false :: shortlexStep bs

/-- Little-endian binary natural value of a `Word`. -/
def lsbNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * lsbNat bs

/-- Canonical bijection `Word ≃ Nat`: `wordRank w = (2 ^ |w| - 1) + lsbNat w`. -/
def wordRank (w : Word) : Nat :=
  (2 ^ w.length - 1) + lsbNat w

private theorem lsbNat_lt_two_pow (w : Word) : lsbNat w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b bs ih => simp only [lsbNat, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega

private theorem lsbNat_inj_of_len_eq : ∀ {w₁ w₂ : Word}, w₁.length = w₂.length →
    lsbNat w₁ = lsbNat w₂ → w₁ = w₂
  | [], [], _, _ => rfl
  | b₁ :: _, b₂ :: _, hlen, hval => by
      simp only [List.length_cons, Nat.succ.injEq, lsbNat] at hlen hval
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all <;> omega
      subst hb; exact congrArg (b₁ :: ·) (lsbNat_inj_of_len_eq hlen (by omega))

/-- `wordRank` is injective on `Word`. -/
theorem wordRank_injective {w₁ w₂ : Word} (h : wordRank w₁ = wordRank w₂) : w₁ = w₂ := by
  have h1 := lsbNat_lt_two_pow w₁; have h2 := lsbNat_lt_two_pow w₂; dsimp only [wordRank] at h
  have hlen : w₁.length = w₂.length := by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt; rw [Nat.pow_succ] at this; omega
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt; rw [Nat.pow_succ] at this; omega
  exact lsbNat_inj_of_len_eq hlen (by rw [hlen] at h; omega)

private theorem shortlexStep_length_and_lsb (w : Word) :
    (w = List.replicate w.length true ∧ shortlexStep w = List.replicate (w.length + 1) false ∧
      lsbNat w + 1 = 2 ^ w.length) ∨
    (w ≠ List.replicate w.length true ∧ (shortlexStep w).length = w.length ∧
      lsbNat (shortlexStep w) = lsbNat w + 1) := by
  induction w with
  | nil => left; exact ⟨rfl, rfl, rfl⟩
  | cons b bs ih =>
      cases b with
      | false =>
          right; refine ⟨fun h => by have := congrArg List.head? h; simp [List.replicate_succ] at this,
            rfl, by simp [shortlexStep, lsbNat]; omega⟩
      | true =>
          rcases ih with ⟨hbs, hstep, hlsb⟩ | ⟨hbs, hlen, hlsb⟩
          · left; refine ⟨by rw [List.length_cons, List.replicate_succ]; exact congrArg (true :: ·) hbs,
              by simp only [shortlexStep, List.length_cons, List.replicate_succ]; exact congrArg (false :: ·) hstep,
              by simp only [lsbNat, List.length_cons, Nat.pow_succ]; have : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
                 simp; omega⟩
          · right; refine ⟨fun h => hbs (by simpa [List.length_cons, List.replicate_succ] using congrArg List.tail h),
              by simp [shortlexStep, hlen], by simp only [shortlexStep, lsbNat, hlsb]; simp; omega⟩

/-- Advancing by one `shortlexStep` increases `wordRank` by exactly `1`. -/
theorem wordRank_shortlexStep (w : Word) : wordRank (shortlexStep w) = wordRank w + 1 := by
  rcases shortlexStep_length_and_lsb w with ⟨_, hstep, hlsb⟩ | ⟨_, hlen, hlsb⟩
  · have hl_zero : ∀ m, lsbNat (List.replicate m false) = 0 := fun m => by
      induction m with | zero => rfl | succ k ihk => simp [List.replicate_succ, lsbNat, ihk]
    dsimp only [wordRank]; rw [hstep, List.length_replicate, hl_zero, Nat.add_zero, Nat.pow_succ]
    have : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow; omega
  · dsimp only [wordRank]; rw [hlen, hlsb]; omega

/-- Shortlex step strictly preserves or increments length by `1`. -/
theorem shortlexStep_length_le (w : Word) : (shortlexStep w).length ≤ w.length + 1 := by
  rcases shortlexStep_length_and_lsb w with ⟨_, hstep, _⟩ | ⟨_, hlen, _⟩
  · rw [hstep, List.length_replicate]
  · rw [hlen]; omega

/-- Rank characterization of `w.length ≤ W`: `w.length ≤ W ↔ wordRank w < 2 ^ (W + 1) - 1`. -/
theorem length_le_iff_wordRank_lt (w : Word) (W : Nat) : w.length ≤ W ↔ wordRank w < 2 ^ (W + 1) - 1 := by
  have hlsb := lsbNat_lt_two_pow w; have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow; dsimp only [wordRank]
  refine ⟨fun hw => by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw; rw [Nat.pow_succ]; omega,
    fun hr => by
      by_contra hlt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : W + 1 ≤ w.length)
      have : 1 ≤ 2 ^ (W + 1) := Nat.one_le_two_pow; omega⟩

/-- Exact rank identity `wordRank (shortlexStep^[N] []) = N` for all `N`. -/
theorem wordRank_iterate_shortlexStep (N : Nat) : wordRank (shortlexStep^[N] []) = N := by
  induction N with | zero => rfl | succ N ih => rw [Function.iterate_succ_apply', wordRank_shortlexStep, ih]

/-- Every word `w` with `wordRank w = N` equals `shortlexStep^[N] []`. -/
theorem shortlex_complete_of_wordRank (N : Nat) (w : Word) (hw : wordRank w = N) :
    shortlexStep^[N] [] = w := wordRank_injective ((wordRank_iterate_shortlexStep N).trans hw.symm)

/-! ### Left-Stack Macro Combinators (`sb*`) & Polynomial Step Bounds -/

private theorem regsTotalLen_set_eq {regs : List Word} {i : Nat} (hi : i < regs.length)
    (w : Word) :
    regsTotalLen (regs.set i w) + regs[i].length = regsTotalLen regs + w.length := by
  induction regs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
      cases i with
      | zero => simp [List.set, regsTotalLen]; omega
      | succ i =>
          have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
          have h := ih hi'
          simp only [List.set_cons_succ, List.getElem_cons_succ, regsTotalLen] at h ⊢
          omega

private theorem regsTotalLen_set_le_of_le {regs : List Word} {i : Nat} (hi : i < regs.length)
    (w : Word) {d : Nat} (hw : w.length ≤ regs[i].length + d) :
    regsTotalLen (regs.set i w) ≤ regsTotalLen regs + d := by
  have h := regsTotalLen_set_eq hi w
  omega

private theorem regsTotalLen_set_tail_le {regs : List Word} {i : Nat} (hi : i < regs.length) :
    regsTotalLen (regs.set i regs[i].tail) ≤ regsTotalLen regs := by
  apply regsTotalLen_set_le_of_le hi regs[i].tail (d := 0)
  simp only [List.length_tail]
  omega

private theorem regs_elem_le_total (regs : List Word) {i : Nat} (hi : i < regs.length) :
    regs[i].length ≤ regsTotalLen regs := by
  induction regs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
      cases i with
      | zero => simp [regsTotalLen]
      | succ i =>
          have := ih (Nat.lt_of_succ_lt_succ hi)
          simp only [List.getElem_cons_succ, regsTotalLen] at this ⊢
          omega

private theorem set_set_comm {α : Type _} (xs : List α) {i j : Nat} (hne : i ≠ j) (a b : α) :
    (xs.set i a).set j b = (xs.set j b).set i a := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
      cases i <;> cases j
      · exact absurd rfl hne
      · rfl
      · rfl
      · simp only [List.set_cons_succ]
        exact congrArg (x :: ·) (ih (fun h => hne (congrArg Nat.succ h)))

private theorem rlt {k : Nat} {rs : List Word} (h : rs.length = k) (r : Fin k) :
    r.val < rs.length := h ▸ r.isLt

private theorem set_self_noop (xs : List Word) {i : Nat} (hi : i < xs.length) :
    xs.set i xs[i] = xs := List.set_getElem_self hi

private theorem getElem?_set_of_ne (xs : List Word) {i j : Nat} (hne : i ≠ j) (w : Word) :
    GetElem?.getElem? (xs.set i w) j = GetElem?.getElem? xs j := List.getElem?_set_ne hne

private theorem getElem?_set_of_eq (xs : List Word) {i : Nat} (hi : i < xs.length) (w : Word) :
    GetElem?.getElem? (xs.set i w) i = some w := by simp [List.getElem?_set_self hi]

private theorem getElem_set_of_eq (xs : List Word) {i : Nat} (w : Word)
    (hi : i < (xs.set i w).length) : GetElem.getElem (xs.set i w) i hi = w := List.getElem_set_self hi

private theorem getElem_set_of_ne (xs : List Word) {i j : Nat} (hne : i ≠ j) (w : Word)
    (hj : j < (xs.set i w).length) :
    GetElem.getElem (xs.set i w) j hj = xs[j]'(by simp at hj; exact hj) := List.getElem_set_ne hne hj

private theorem regsTotalLen_set2_eq {regs : List Word} {i j : Nat} (hne : i ≠ j)
    (hi : i < regs.length) (hj : j < regs.length) (wi wj : Word) :
    regsTotalLen ((regs.set i wi).set j wj) + regs[i].length + regs[j].length =
      regsTotalLen regs + wi.length + wj.length := by
  have h1 := regsTotalLen_set_eq hi wi
  have h2 := regsTotalLen_set_eq (by simp [hj] : j < (regs.set i wi).length) wj
  rw [getElem_set_of_ne regs hne wi (by simp [hj])] at h2; omega

private theorem regsTotalLen_set3_eq {regs : List Word} {i j l : Nat}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : i < regs.length) (hj : j < regs.length) (hl : l < regs.length)
    (wi wj wl : Word) :
    regsTotalLen (((regs.set i wi).set j wj).set l wl) +
        regs[i].length + regs[j].length + regs[l].length =
      regsTotalLen regs + wi.length + wj.length + wl.length := by
  have h12 := regsTotalLen_set2_eq hij hi hj wi wj
  have h3 := regsTotalLen_set_eq (by simp [hl] : l < ((regs.set i wi).set j wj).length) wl
  rw [getElem_set_of_ne _ hjl, getElem_set_of_ne _ hil] at h3; omega

/-- Two-way branching combinator for `LStackBlock k 2`, chaining exit `0` into `C₀` and
exit `1` into `C₁`. -/
def sbSeq2 {k m : Nat} (hm : 0 < m) (B : LStackBlock k 2)
    (C₀ C₁ : LStackBlock k m) : LStackBlock k m :=
  .seq3 (.retarget B (fun i => if i.val = 0 then (0 : Fin 3) else 1)) C₀ C₁ (.jump ⟨0, hm⟩)

private theorem lstack_seq2_parts {k m : Nat} (hm : 0 < m)
    {B : LStackBlock k 2} {C₀ C₁ : LStackBlock k m} {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (sbSeq2 hm B C₀ C₁)) p base exits) :
    Installed (compileLStackBlock B) p base
      (exits2 (base + (compileLStackBlock B).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len)) ∧
    Installed (compileLStackBlock C₀) p (base + (compileLStackBlock B).len) exits ∧
    Installed (compileLStackBlock C₁) p
      (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len) exits := by
  dsimp only [sbSeq2] at hinst; obtain ⟨hBr, h0, h1, _⟩ := lstack_seq3_parts hm hinst
  have hB := lstack_retarget_exec B (fun i => if i.val = 0 then (0 : Fin 3) else 1) hBr
  have hlen : (compileLStackBlock (.retarget B (fun i : Fin 2 => if i.val = 0 then (0 : Fin 3) else 1))).len =
      (compileLStackBlock B).len := by simp [compileLStackBlock, Block.retarget_len]
  rw [hlen] at hB h0 h1
  have hfn : (fun i : Fin 2 =>
      exits3 (base + (compileLStackBlock B).len) (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len + (compileLStackBlock C₁).len)
        (if i.val = 0 then (0 : Fin 3) else 1)) =
      exits2 (base + (compileLStackBlock B).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len) := by
    funext i; fin_cases i <;> rfl
  exact ⟨hfn ▸ hB, h0, h1⟩

private theorem lstack_seq_left {k m : Nat} {A : LStackBlock k 1} {B : LStackBlock k m}
    {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (.seq A B)) p base exits) :
    Installed (compileLStackBlock A) p base (exits1 (base + (compileLStackBlock A).len)) := by
  have h := hinst.seq_left (Or.inr (compileLStackBlock_pos B))
  rwa [entry_of_pos (compileLStackBlock_pos B)] at h

/-- Sequential `m`-fold repetition of a 1-exit `LStackBlock k 1`. -/
def repLStack {k : Nat} : Nat → LStackBlock k 1 → LStackBlock k 1
  | 0, _ => .jump 0
  | m + 1, B => .seq B (repLStack m B)

private theorem repLStack_exec {k : Nat} (B : LStackBlock k 1)
    (Inv : Nat → TapeData → Prop) (stepB : Nat)
    (hstep : ∀ i td p' base' exits',
      Installed (compileLStackBlock B) p' base' exits' → Inv (i + 1) td →
      ∃ t ≤ stepB, ∃ td', Executes (step p') (base', td) t (exits' 0, td') ∧ Inv i td') :
    ∀ (m : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat} (td : TapeData),
      Installed (compileLStackBlock (repLStack m B)) p base exits → Inv m td →
      ∃ tot ≤ m * stepB + 1, ∃ td',
        Executes (step p) (base, td) tot (exits 0, td') ∧ Inv 0 td' := by
  intro m
  induction m with
  | zero =>
      intro p base exits td hinst hinv
      refine ⟨1, by omega, td, lstack_jump_exec (0 : Fin 1) hinst td, hinv⟩
  | succ m ih =>
      intro p base exits td hinst hinv
      dsimp only [repLStack] at hinst
      have hB := hinst.seq_left (Or.inr (compileLStackBlock_pos (repLStack m B)))
      rw [entry_of_pos (compileLStackBlock_pos (repLStack m B))] at hB
      obtain ⟨t₁, ht₁, td₁, he₁, hinv₁⟩ := hstep m td p base _ hB hinv
      obtain ⟨t₂, ht₂, td₂, he₂, hinv₂⟩ := ih td₁ hinst.seq_right hinv₁
      refine ⟨t₁ + t₂, by rw [Nat.succ_mul]; omega, td₂, execComp he₁ he₂, hinv₂⟩

/-- Generic drain loop on register `r`: repeatedly pops `r` and runs `onFalse` (`false`) or
`onTrue` (`true`) until `r` is empty (`[]`), then exits `0`. (`0 ↦ break`, `1 ↦ iterate`). -/
def sbDrainWhile {k : Nat} (r : Fin k) (onFalse onTrue : LStackBlock k 1) : LStackBlock k 1 :=
  .loop (.seq3 (.pop r) (.jump 0) (.seq onFalse (.jump 1)) (.seq onTrue (.jump 1)))

private theorem sbDrainWhile_exec {k : Nat} (r : Fin k) (onFalse onTrue : LStackBlock k 1)
    (P : Word → List Word → List Symbol → Prop) (T bodyCost : Nat)
    (hinv_wf : ∀ w regs R, P w regs R → regs.length = k ∧ regs[r.val]? = some w ∧ regsTotalLen regs ≤ T)
    (hstepB : ∀ (b : Bool) ws regs M R p' base' exits', regs.length = k → 2 ≤ M → P (b :: ws) regs R →
      Installed (compileLStackBlock (if b then onTrue else onFalse)) p' base' exits' →
      ∃ t ≤ bodyCost, ∃ regs' M' R', Executes (step p') (base', stLeftTape (regs.set r.val ws) M R) t
        (exits' 0, stLeftTape regs' M' R') ∧ 2 ≤ M' ∧ P ws regs' R') :
    ∀ {p : Program} {base : Nat} {exits : Fin 1 → Nat} (w : Word) (regs : List Word)
      (M : Nat) (R : List Symbol), Installed (compileLStackBlock (sbDrainWhile r onFalse onTrue)) p base exits →
      2 ≤ M → P w regs R → ∃ t ≤ w.length * (4 * T + 16 * k + bodyCost + 26) + (4 * T + 16 * k + 26),
        ∃ regs' M' R', Executes (step p) (base, stLeftTape regs M R) t (exits 0, stLeftTape regs' M' R') ∧
          2 ≤ M' ∧ P [] regs' R' := by
  intro p base exits w regs M R hinst hM hP
  let stepB := 4 * T + 16 * k + bodyCost + 26; let bound : Nat → Nat := fun n => n * stepB + (4 * T + 16 * k + 26)
  let inv : Nat → TapeData → Prop := fun n td =>
    ∃ w' regs' M' R', td = stLeftTape regs' M' R' ∧ 2 ≤ M' ∧ w'.length = n ∧ P w' regs' R'
  let post : TapeData → Prop := fun td => ∃ regs' M' R', td = stLeftTape regs' M' R' ∧ 2 ≤ M' ∧ P [] regs' R'
  obtain ⟨tot, htot, td_end, he, regs', M', R', htd, hM', hP'⟩ :=
    lstack_loop_exec _ hinst inv post bound
      (fun n td hB ⟨w', regs', M', R', htd1, hM1, hwlen, hP1⟩ => by
        subst htd1; cases w' with
        | nil => simp at hwlen
        | cons b ws =>
            simp only [List.length_cons, Nat.succ.injEq] at hwlen
            obtain ⟨hlen', hr_opt, hT'⟩ := hinv_wf (b :: ws) regs' R' hP1
            have hr_eq : regs'[r.val]'(hlen'.symm ▸ r.isLt) = b :: ws := by
              rw [List.getElem?_eq_getElem (hlen'.symm ▸ r.isLt)] at hr_opt; exact Option.some.inj hr_opt
            obtain ⟨hp, _, hF, hT⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
            obtain ⟨t₀, ht₀, M₁, hM₁, s₀⟩ := lstack_pop_exec r hp regs' hlen' M' hM1 R'; rw [hr_eq] at s₀
            have hsub_eq : bound (n + 1) - bound n = stepB := by
              dsimp only [bound]; rw [Nat.add_mul, Nat.one_mul]; omega
            cases b <;> dsimp only at s₀
            · rw [exits3_one] at s₀
              have hF_b := hF.seq_left (Or.inr (compileLStackBlock_pos (.jump 1)))
              rw [entry_of_pos (compileLStackBlock_pos (.jump 1))] at hF_b
              obtain ⟨t₁, ht₁, regs₂, M₂, R₂, s₁, hM₂, hP₂⟩ := hstepB false ws regs' M₁ R' p _ _ hlen' hM₁ hP1 hF_b
              have s₂ := lstack_jump_exec (1 : Fin 2) hF.seq_right (stLeftTape regs₂ M₂ R₂); rw [exits2_one] at s₂
              refine ⟨t₀ + (t₁ + 1), by rw [hsub_eq]; dsimp only [stepB]; omega, stLeftTape regs₂ M₂ R₂,
                execComp s₀ (execComp s₁ s₂), ⟨ws, regs₂, M₂, R₂, rfl, hM₂, hwlen, hP₂⟩,
                by dsimp only [bound]; rw [Nat.add_mul, Nat.one_mul]; omega⟩
            · rw [exits3_two] at s₀
              have hT_b := hT.seq_left (Or.inr (compileLStackBlock_pos (.jump 1)))
              rw [entry_of_pos (compileLStackBlock_pos (.jump 1))] at hT_b
              obtain ⟨t₁, ht₁, regs₂, M₂, R₂, s₁, hM₂, hP₂⟩ := hstepB true ws regs' M₁ R' p _ _ hlen' hM₁ hP1 hT_b
              have s₂ := lstack_jump_exec (1 : Fin 2) hT.seq_right (stLeftTape regs₂ M₂ R₂); rw [exits2_one] at s₂
              refine ⟨t₀ + (t₁ + 1), by rw [hsub_eq]; dsimp only [stepB]; omega,
                stLeftTape regs₂ M₂ R₂, execComp s₀ (execComp s₁ s₂), ⟨ws, regs₂, M₂, R₂, rfl, hM₂, hwlen, hP₂⟩,
                by dsimp only [bound]; rw [Nat.add_mul, Nat.one_mul]; omega⟩)
      (fun td hB ⟨w', regs', M', R', htd1, hM1, hwlen, hP1⟩ => by
        subst htd1; obtain rfl : w' = [] := List.length_eq_zero_iff.mp hwlen
        obtain ⟨hlen', hr_opt, hT'⟩ := hinv_wf [] regs' R' hP1
        have hr_eq : regs'[r.val]'(hlen'.symm ▸ r.isLt) = [] := by
          rw [List.getElem?_eq_getElem (hlen'.symm ▸ r.isLt)] at hr_opt; exact Option.some.inj hr_opt
        obtain ⟨hp, hj, _, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
        obtain ⟨t₀, ht₀, M₁, hM₁, s₀⟩ := lstack_pop_exec r hp regs' hlen' M' hM1 R'
        rw [hr_eq] at s₀; dsimp only at s₀; rw [exits3_zero, List.tail_nil] at s₀
        rw [show regs'.set r.val [] = regs' by have := set_self_noop regs' (rlt hlen' r); rwa [hr_eq] at this] at s₀
        have s₁ := lstack_jump_exec (0 : Fin 2) hj (stLeftTape regs' M₁ R'); rw [exits2_zero] at s₁
        exact ⟨t₀ + 1, by dsimp only [bound]; omega, stLeftTape regs' M₁ R',
          execComp s₀ s₁, regs', M₁, R', rfl, hM₁, hP1⟩)
      w.length (stLeftTape regs M R) ⟨w, regs, M, R, rfl, hM, rfl, hP⟩
  subst htd; exact ⟨tot, htot, regs', M', R', he, hM', hP'⟩

/-- Clears register `r` to `[]` while preserving all other registers and `R`. -/
def sbClear {k : Nat} (r : Fin k) : LStackBlock k 1 :=
  sbDrainWhile r (.jump 0) (.jump 0)

/-- Execution theorem for `sbClear r`. -/
theorem sbClear_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbClear r)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(rlt hlen r)
    ∃ t ≤ w.length * (4 * regsTotalLen regs + 16 * k + 27) + (4 * regsTotalLen regs + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t (exits 0, stLeftTape (regs.set r.val []) M' R) := by
  dsimp only; let w0 := regs[r.val]'(rlt hlen r)
  let P : Word → List Word → List Symbol → Prop := fun rem rs R' =>
    rem.length ≤ w0.length ∧ rs = regs.set r.val rem ∧ R' = R
  obtain ⟨t, ht, _, M', _, he, hM', _, rfl, hR_end⟩ := sbDrainWhile_exec r (.jump 0) (.jump 0) P (regsTotalLen regs) 1
    (by rintro w rs R' ⟨hrem, rfl, _⟩; exact ⟨by simp [hlen], getElem?_set_of_eq regs (rlt hlen r) w,
      regsTotalLen_set_le_of_le (rlt hlen r) w (d := 0) hrem⟩)
    (by rintro b ws rs M₁ R₁ p' base' exits' _ hM₁ ⟨hrem, hrs, hR₁⟩ hJ; subst hrs R₁
        refine ⟨1, le_rfl, (regs.set r.val (b :: ws)).set r.val ws, M₁, R,
          lstack_jump_exec (0 : Fin 1) (by cases b <;> exact hJ) _, hM₁,
          by simp at hrem; omega, by simp [List.set_set], rfl⟩)
    w0 regs M R hinst hM ⟨le_rfl, (set_self_noop regs (rlt hlen r)).symm, rfl⟩
  rw [hR_end] at he; exact ⟨t, ht, M', hM', he⟩

/-- Pops `r₁` bit-by-bit and pushes onto `r₂`, prepending `regs[r₁].reverse` to `regs[r₂]` and
clearing `r₁`. -/
def sbRevMove {k : Nat} (r₁ r₂ : Fin k) : LStackBlock k 1 :=
  sbDrainWhile r₁ (.push r₂ false) (.push r₂ true)

/-- Execution theorem for `sbRevMove r₁ r₂` (`r₁ ≠ r₂`). -/
theorem sbRevMove_exec {k : Nat} {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbRevMove r₁ r₂)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r₁.val]'(rlt hlen r₁)
    ∃ t ≤ w.length * (9 * regsTotalLen regs + 26 * k + 41) + (4 * regsTotalLen regs + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape ((regs.set r₁.val []).set r₂.val
          (w.reverse ++ regs[r₂.val]'(rlt hlen r₂))) M' R) := by
  dsimp only; let w0 := regs[r₁.val]'(rlt hlen r₁); let d0 := regs[r₂.val]'(rlt hlen r₂)
  have hneVal : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
  let P : Word → List Word → List Symbol → Prop := fun rem rs R' =>
    (∃ acc, acc.reverse ++ rem = w0 ∧ rs = (regs.set r₁.val rem).set r₂.val (acc ++ d0)) ∧ R' = R
  have hwf : ∀ w rs R', P w rs R' → rs.length = k ∧ rs[r₁.val]? = some w ∧ regsTotalLen rs ≤ regsTotalLen regs := by
    rintro w rs R' ⟨⟨acc, hacc, rfl⟩, _⟩
    have hs := regsTotalLen_set2_eq hneVal (rlt hlen r₁) (rlt hlen r₂) w (acc ++ d0)
    have hl : acc.length + w.length = w0.length := by simpa using congrArg List.length hacc
    refine ⟨by simp [hlen], ?_, by dsimp only [w0, d0] at hs hl ⊢; simp only [List.length_append] at hs; omega⟩
    rw [getElem?_set_of_ne _ hneVal.symm, getElem?_set_of_eq _ (rlt hlen r₁)]
  obtain ⟨t, ht, _, M', _, he, hM', ⟨acc, hacc, rfl⟩, hR_end⟩ :=
    sbDrainWhile_exec r₁ _ _ P (regsTotalLen regs) (5 * regsTotalLen regs + 10 * k + 15) hwf
      (by
        rintro b ws rs M₁ R₁ p' base' exits' _ hM₁ ⟨⟨acc, hacc, hrs⟩, hR₁⟩ hPsh
        have hPsh' : Installed (compileLStackBlock (.push r₂ b : LStackBlock k 1)) p' base' exits' := by
          cases b <;> exact hPsh
        subst hrs R₁
        have hacc' : (b :: acc).reverse ++ ws = w0 := by simpa [List.reverse_cons, List.append_assoc] using hacc
        have hT_end := (hwf ws _ R ⟨⟨b :: acc, hacc', rfl⟩, rfl⟩).2.2
        have hT1 : regsTotalLen ((regs.set r₁.val ws).set r₂.val (acc ++ d0)) ≤ regsTotalLen regs := by
          have hs3 := regsTotalLen_set_eq
            (by simp [hlen] : r₂.val < ((regs.set r₁.val ws).set r₂.val (acc ++ d0)).length) (b :: acc ++ d0)
          rw [getElem_set_of_eq _ _ (by simp [hlen]), List.set_set] at hs3
          simp only [List.length_append, List.length_cons] at hs3; omega
        obtain ⟨t, ht, M₂, hM₂, s⟩ :=
          lstack_push_exec r₂ b hPsh' ((regs.set r₁.val ws).set r₂.val (acc ++ d0)) (by simp [hlen]) M₁ hM₁ R
        rw [getElem_set_of_eq _ _ (by simp [hlen]), List.set_set] at s
        rw [set_set_comm _ hneVal.symm, List.set_set]
        exact ⟨t, by omega, _, M₂, R, s, hM₂, ⟨b :: acc, hacc', rfl⟩, rfl⟩)
      w0 regs M R hinst hM
      ⟨⟨[], rfl, by rw [set_self_noop _ (rlt hlen r₁), List.nil_append, set_self_noop _ (rlt hlen r₂)]⟩, rfl⟩
  rw [show acc = w0.reverse by simpa using congrArg List.reverse hacc, hR_end] at he
  rw [show w0.length * (4 * regsTotalLen regs + 16 * k + (5 * regsTotalLen regs + 10 * k + 15) + 26) =
    (regs[r₁.val]'(rlt hlen r₁)).length * (9 * regsTotalLen regs + 26 * k + 41) by
      dsimp only [w0]; congr 1; omega] at ht
  exact ⟨t, by omega, M', hM', he⟩

/-- Pops `r₁` bit-by-bit and pushes onto both `r₂` and `r₃`. -/
def sbRevCopy2 {k : Nat} (r₁ r₂ r₃ : Fin k) : LStackBlock k 1 :=
  sbDrainWhile r₁ (.seq (.push r₂ false) (.push r₃ false)) (.seq (.push r₂ true) (.push r₃ true))

/-- Execution theorem for `sbRevCopy2 r₁ r₂ r₃` (pairwise distinct registers). -/
theorem sbRevCopy2_exec {k : Nat} {r₁ r₂ r₃ : Fin k} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbRevCopy2 r₁ r₂ r₃)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r₁.val]'(rlt hlen r₁); let T := 2 * regsTotalLen regs
    ∃ t ≤ w.length * (14 * T + 36 * k + 56) + (4 * T + 16 * k + 26), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (((regs.set r₁.val []).set r₂.val (w.reverse ++ regs[r₂.val]'(rlt hlen r₂))).set
          r₃.val (w.reverse ++ regs[r₃.val]'(rlt hlen r₃))) M' R) := by
  dsimp only; let w0 := regs[r₁.val]'(rlt hlen r₁); let d2 := regs[r₂.val]'(rlt hlen r₂)
  let d3 := regs[r₃.val]'(rlt hlen r₃); let T := 2 * regsTotalLen regs
  have hne12 : r₁.val ≠ r₂.val := fun h => h12 (Fin.ext h)
  have hne13 : r₁.val ≠ r₃.val := fun h => h13 (Fin.ext h)
  have hne23 : r₂.val ≠ r₃.val := fun h => h23 (Fin.ext h)
  let P : Word → List Word → List Symbol → Prop := fun rem rs R' =>
    (∃ acc, acc.reverse ++ rem = w0 ∧ rs = ((regs.set r₁.val rem).set r₂.val (acc ++ d2)).set r₃.val (acc ++ d3)) ∧
      R' = R
  have hwf : ∀ w rs R', P w rs R' → rs.length = k ∧ rs[r₁.val]? = some w ∧ regsTotalLen rs ≤ T := by
    rintro w rs R' ⟨⟨acc, hacc, rfl⟩, _⟩
    have hs := regsTotalLen_set3_eq hne12 hne13 hne23 (rlt hlen r₁) (rlt hlen r₂) (rlt hlen r₃)
      w (acc ++ d2) (acc ++ d3)
    have hl : acc.length + w.length = w0.length := by simpa using congrArg List.length hacc
    have hw0_le := regs_elem_le_total regs (rlt hlen r₁)
    refine ⟨by simp [hlen], ?_,
      by dsimp only [w0, d2, d3, T] at hl hw0_le hs ⊢; simp only [List.length_append] at hs; omega⟩
    rw [getElem?_set_of_ne _ hne13.symm, getElem?_set_of_ne _ hne12.symm, getElem?_set_of_eq _ (rlt hlen r₁)]
  obtain ⟨t, ht, _, M', _, he, hM', ⟨acc, hacc, rfl⟩, hR_end⟩ :=
    sbDrainWhile_exec r₁ _ _ P T (10 * T + 20 * k + 30) hwf
      (by
        rintro b ws rs M₁ R₁ p' base' exits' hlen' hM₁ ⟨⟨acc, hacc, hrs⟩, hR₁⟩ hSeq
        have hSeq' : Installed (compileLStackBlock (.seq (.push r₂ b) (.push r₃ b) : LStackBlock k 1))
            p' base' exits' := by cases b <;> exact hSeq
        subst hrs R₁
        have hcomm : (((regs.set r₁.val (b :: ws)).set r₂.val (acc ++ d2)).set r₃.val (acc ++ d3)).set r₁.val ws =
            ((regs.set r₁.val ws).set r₂.val (acc ++ d2)).set r₃.val (acc ++ d3) := by
          rw [set_set_comm _ hne13.symm, set_set_comm _ hne12.symm, List.set_set]
        have hacc' : (b :: acc).reverse ++ ws = w0 := by simpa [List.reverse_cons, List.append_assoc] using hacc
        have hT_end := (hwf ws _ R ⟨⟨b :: acc, hacc', rfl⟩, rfl⟩).2.2
        have hT1 : regsTotalLen (((regs.set r₁.val ws).set r₂.val (acc ++ d2)).set r₃.val (acc ++ d3)) ≤ T := by
          have h1 := (hwf (b :: ws) _ R ⟨⟨acc, hacc, rfl⟩, rfl⟩).2.2; rw [← hcomm]
          have := regsTotalLen_set_le_of_le (rlt hlen' r₁) ws (d := 0) (by
            rw [getElem_set_of_ne _ hne13.symm, getElem_set_of_ne _ hne12.symm,
              getElem_set_of_eq _ _ (by simp [hlen])]; simp)
          omega
        have hB2 := lstack_seq_left hSeq'
        obtain ⟨t₁, ht₁, M₂, hM₂, s₁⟩ := lstack_push_exec r₂ b hB2
          (((regs.set r₁.val ws).set r₂.val (acc ++ d2)).set r₃.val (acc ++ d3)) (by simp [hlen]) M₁ hM₁ R
        rw [getElem_set_of_ne _ hne23.symm, getElem_set_of_eq _ _ (by simp [hlen]),
          set_set_comm ((regs.set r₁.val ws).set r₂.val (acc ++ d2)) hne23.symm, List.set_set] at s₁
        have hT2 : regsTotalLen (((regs.set r₁.val ws).set r₂.val (b :: (acc ++ d2))).set r₃.val (acc ++ d3)) ≤ T := by
          have hs3 := regsTotalLen_set_eq (by simp [hlen] : r₃.val < (((regs.set r₁.val ws).set r₂.val
            (b :: (acc ++ d2))).set r₃.val (acc ++ d3)).length) (b :: (acc ++ d3))
          rw [getElem_set_of_eq _ _ (by simp [hlen]), List.set_set] at hs3
          simp only [List.cons_append] at hT_end; simp only [List.length_cons] at hs3; omega
        obtain ⟨t₂, ht₂, M₃, hM₃, s₂⟩ := lstack_push_exec r₃ b hSeq'.seq_right
          (((regs.set r₁.val ws).set r₂.val (b :: (acc ++ d2))).set r₃.val (acc ++ d3)) (by simp [hlen]) M₂ hM₂ R
        rw [getElem_set_of_eq _ _ (by simp [hlen]), List.set_set] at s₂; rw [hcomm]
        exact ⟨t₁ + t₂, by omega, _, M₃, R, execComp s₁ s₂, hM₃, ⟨b :: acc, hacc', rfl⟩, rfl⟩)
      w0 regs M R hinst hM ⟨⟨[], rfl, by
        simp only [List.nil_append]
        rw [set_self_noop _ (rlt hlen r₁), set_self_noop _ (rlt hlen r₂), set_self_noop _ (rlt hlen r₃)]⟩, rfl⟩
  rw [show acc = w0.reverse by simpa using congrArg List.reverse hacc, hR_end] at he
  rw [show w0.length * (4 * T + 16 * k + (10 * T + 20 * k + 30) + 26) =
    (regs[r₁.val]'(rlt hlen r₁)).length * (14 * T + 36 * k + 56) by dsimp only [w0]; congr 1; omega] at ht
  exact ⟨t, by omega, M', hM', he⟩

/-- Non-destructive copy (`r ↦ r`, `dst ↦ regs[r] ++ regs[dst]`, using empty `scr`). -/
def sbCopy {k : Nat} (r dst scr : Fin k) : LStackBlock k 1 :=
  .seq (sbRevMove r scr) (sbRevCopy2 scr r dst)

/-- Execution theorem for `sbCopy r dst scr` when `regs[scr] = []`. -/
theorem sbCopy_exec {k : Nat} {r dst scr : Fin k} (hrd : r ≠ dst) (hrs : r ≠ scr) (hds : dst ≠ scr)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbCopy r dst scr)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (hscr : regs[scr.val]'(rlt hlen scr) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(rlt hlen r); let T := 2 * regsTotalLen regs
    ∃ t ≤ w.length * (37 * T + 98 * k + 153) + (8 * T + 32 * k + 52), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set dst.val (w ++ regs[dst.val]'(rlt hlen dst))) M' R) := by
  dsimp only; let w0 := regs[r.val]'(rlt hlen r); let d0 := regs[dst.val]'(rlt hlen dst)
  have hneRS : r.val ≠ scr.val := fun h => hrs (Fin.ext h)
  have hneRD : r.val ≠ dst.val := fun h => hrd (Fin.ext h)
  have hneDS : dst.val ≠ scr.val := fun h => hds (Fin.ext h)
  let regs₁ := (regs.set r.val []).set scr.val (w0.reverse ++ [])
  have hlen₁ : regs₁.length = k := by simp [regs₁, hlen]
  have hT₁ : regsTotalLen regs₁ ≤ regsTotalLen regs := by
    have hs := regsTotalLen_set2_eq hneRS (rlt hlen r) (rlt hlen scr) [] (w0.reverse ++ [])
    rw [hscr] at hs; dsimp only [w0] at hs; simp only [List.length_append, List.length_nil, List.length_reverse] at hs
    dsimp only [regs₁, w0]; omega
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbRevMove_exec hrs (lstack_seq_left hinst) regs hlen M hM R
  rw [hscr] at s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbRevCopy2_exec hrs.symm hds.symm hrd hinst.seq_right regs₁ hlen₁ M₁ hM₁ R
  have hgS : regs₁[scr.val]'(rlt hlen₁ scr) = w0.reverse := by
    dsimp only [regs₁]; rw [getElem_set_of_eq _ _ (by simp [hlen]), List.append_nil]
  have hgR : regs₁[r.val]'(rlt hlen₁ r) = [] := by
    dsimp only [regs₁]; rw [getElem_set_of_ne _ hneRS.symm, getElem_set_of_eq _ _ (by simp [hlen])]
  have hgD : regs₁[dst.val]'(rlt hlen₁ dst) = d0 := by
    dsimp only [regs₁]; rw [getElem_set_of_ne _ hneDS.symm, getElem_set_of_ne _ hneRD]
  rw [hgS, hgR, hgD, List.reverse_reverse, List.append_nil] at s₂
  rw [show ((regs₁.set scr.val []).set r.val w0).set dst.val (w0 ++ d0) = regs.set dst.val (w0 ++ d0) by
    dsimp only [regs₁]; rw [List.set_set, set_set_comm _ hneRS.symm, List.set_set,
      set_self_noop _ (rlt hlen r), ← hscr, set_self_noop _ (rlt hlen scr)]] at s₂
  rw [hgS, List.length_reverse] at ht₂; dsimp only [w0] at ht₂
  have hle_t2 : t₂ ≤ (regs[r.val]'(rlt hlen r)).length * (14 * (2 * regsTotalLen regs) + 36 * k + 56) +
      (4 * (2 * regsTotalLen regs) + 16 * k + 26) :=
    Nat.le_trans ht₂ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega))
  have hmul : (regs[r.val]'(rlt hlen r)).length * (9 * regsTotalLen regs + 26 * k + 41) +
      (regs[r.val]'(rlt hlen r)).length * (14 * (2 * regsTotalLen regs) + 36 * k + 56) ≤
      (regs[r.val]'(rlt hlen r)).length * (37 * (2 * regsTotalLen regs) + 98 * k + 153) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨t₁ + t₂, by omega, M₂, hM₂, execComp s₁ s₂⟩

/-- Pops `r` bit-by-bit and pushes onto the right tape (`R ↦ regs[r].reverse.map some ++ R`). -/
def sbRevPushRight {k : Nat} (r : Fin k) : LStackBlock k 1 :=
  sbDrainWhile r (.pushRight false) (.pushRight true)

/-- Execution theorem for `sbRevPushRight r`. -/
theorem sbRevPushRight_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbRevPushRight r)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(rlt hlen r)
    ∃ t ≤ w.length * (11 * regsTotalLen regs + 32 * k + 41) + (4 * regsTotalLen regs + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val []) M' (w.reverse.map some ++ R)) := by
  dsimp only; let w0 := regs[r.val]'(rlt hlen r)
  let P : Word → List Word → List Symbol → Prop := fun rem rs R' =>
    ∃ acc : Word, acc.reverse ++ rem = w0 ∧ rs = regs.set r.val rem ∧ R' = acc.map some ++ R
  obtain ⟨t, ht, _, M', _, he, hM', acc, hacc, rfl, hR_end⟩ :=
    sbDrainWhile_exec r (.pushRight false) (.pushRight true) P (regsTotalLen regs)
      (7 * regsTotalLen regs + 16 * k + 15)
      (by rintro w rs R' ⟨acc, hacc, rfl, _⟩; exact ⟨by simp [hlen], getElem?_set_of_eq regs (rlt hlen r) w,
        regsTotalLen_set_le_of_le (rlt hlen r) w (d := 0)
          (by have := congrArg List.length hacc; dsimp only [w0] at this; simp at this; omega)⟩)
      (by
        rintro b ws rs M₁ R₁ p' base' exits' _ hM₁ ⟨acc, hacc, hrs, hR₁⟩ hPR; subst hrs R₁
        have hT1 := regsTotalLen_set_le_of_le (rlt hlen r) ws (d := 0)
          (by have := congrArg List.length hacc; dsimp only [w0] at this; simp at this; omega)
        obtain ⟨t, ht, M₂, hM₂, s⟩ := lstack_pushRight_exec b (by cases b <;> exact hPR)
          (regs.set r.val ws) (by simp [hlen]) M₁ hM₁ (acc.map some ++ R)
        rw [List.set_set]; exact ⟨t, by omega, _, M₂, (b :: acc).map some ++ R,
          by simpa [List.map_cons, List.cons_append] using s, hM₂, b :: acc,
          by simpa [List.reverse_cons, List.append_assoc] using hacc, rfl, rfl⟩)
      w0 regs M R hinst hM ⟨[], rfl, (set_self_noop regs (rlt hlen r)).symm, rfl⟩
  rw [show acc = w0.reverse by simpa using congrArg List.reverse hacc] at hR_end; rw [hR_end] at he
  rw [show w0.length * (4 * regsTotalLen regs + 16 * k + (7 * regsTotalLen regs + 16 * k + 15) + 26) =
    (regs[r.val]'(rlt hlen r)).length * (11 * regsTotalLen regs + 32 * k + 41) by
      dsimp only [w0]; congr 1; omega] at ht
  exact ⟨t, by omega, M', hM', he⟩

/-- Pops `r` and pushes `m` `true` bits onto `dst` per bit popped (`dst += m * |regs[r]|`). -/
def sbMulTo {k : Nat} (m : Nat) (r dst : Fin k) : LStackBlock k 1 :=
  let pushM := repLStack m (.push dst true); sbDrainWhile r pushM pushM

/-- Execution theorem for `sbMulTo m r dst` (`r ≠ dst`). -/
theorem sbMulTo_exec {k : Nat} (m : Nat) {r dst : Fin k} (hne : r ≠ dst) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (sbMulTo m r dst)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(rlt hlen r); let T := regsTotalLen regs + m * w.length
    ∃ t ≤ w.length * (4 * T + 16 * k + m * (5 * T + 10 * k + 15) + 27) + (4 * T + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t (exits 0, stLeftTape ((regs.set r.val []).set
        dst.val (List.replicate (m * w.length) true ++ regs[dst.val]'(rlt hlen dst))) M' R) := by
  dsimp only; let w0 := regs[r.val]'(rlt hlen r); let d0 := regs[dst.val]'(rlt hlen dst)
  let T := regsTotalLen regs + m * w0.length; have hneVal : r.val ≠ dst.val := fun h => hne (Fin.ext h)
  let pushM := repLStack m (.push dst true)
  let P : Word → List Word → List Symbol → Prop := fun rem rs R' =>
    (∃ cnt, cnt + rem.length = w0.length ∧
      rs = (regs.set r.val rem).set dst.val (List.replicate (m * cnt) true ++ d0)) ∧ R' = R
  obtain ⟨t, ht, _, M', _, he, hM', ⟨cnt, hcnt, rfl⟩, hR_end⟩ :=
    sbDrainWhile_exec r pushM pushM P T (m * (5 * T + 10 * k + 15) + 1)
      (by rintro w rs R' ⟨⟨cnt, hcnt, rfl⟩, _⟩
          have hs := regsTotalLen_set2_eq hneVal (rlt hlen r) (rlt hlen dst) w (List.replicate (m * cnt) true ++ d0)
          have hmc := Nat.mul_le_mul_left m (by omega : cnt ≤ w0.length)
          dsimp only [w0, d0, T] at hcnt hmc hs ⊢; simp only [List.length_append, List.length_replicate] at hs
          refine ⟨by simp [hlen], ?_, by omega⟩
          rw [getElem?_set_of_ne _ hneVal.symm, getElem?_set_of_eq _ (rlt hlen r)])
      (by
        rintro b ws rs M₁ R₁ p' base' exits' _ hM₁ ⟨⟨cnt, hcnt, hrs⟩, hR₁⟩ hPM
        have hPM' : Installed (compileLStackBlock pushM) p' base' exits' := by cases b <;> exact hPM
        subst hrs R₁
        rw [show ((regs.set r.val (b :: ws)).set dst.val (List.replicate (m * cnt) true ++ d0)).set r.val ws =
          (regs.set r.val ws).set dst.val (List.replicate (m * cnt) true ++ d0) by
            rw [set_set_comm _ hneVal.symm, List.set_set]]
        let repInv : Nat → TapeData → Prop := fun remPush td =>
          ∃ j Mj, td = stLeftTape ((regs.set r.val ws).set dst.val (List.replicate j true ++ d0)) Mj R ∧
            2 ≤ Mj ∧ j + remPush = m * cnt + m
        obtain ⟨t, ht, td', he, j_end, M', htd', hM', hj⟩ := repLStack_exec (.push dst true) repInv
          (5 * T + 10 * k + 15)
          (fun i td p'' base'' exits'' hPsh hinv => by
            rcases hinv with ⟨j, Mj, rfl, hMj, hj_eq⟩
            have hTj : regsTotalLen ((regs.set r.val ws).set dst.val (List.replicate j true ++ d0)) ≤ T := by
              have hs := regsTotalLen_set2_eq hneVal (rlt hlen r) (rlt hlen dst) ws (List.replicate j true ++ d0)
              have hmc : m * cnt + m ≤ m * w0.length := by
                rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m (by simp only [List.length_cons] at hcnt; omega)
              dsimp only [w0, d0, T] at hcnt hmc hs ⊢; simp only [List.length_append, List.length_replicate] at hs
              have hws_le : ws.length ≤ (regs[r.val]'(rlt hlen r)).length := by
                simp only [List.length_cons] at hcnt; omega
              have hj_le : j ≤ m * (regs[r.val]'(rlt hlen r)).length := by omega
              omega
            obtain ⟨ti, hti, Mi', hMi', si⟩ := lstack_push_exec dst true hPsh
              ((regs.set r.val ws).set dst.val (List.replicate j true ++ d0)) (by simp [hlen]) Mj hMj R
            rw [getElem_set_of_eq _ _ (by simp [hlen]), List.set_set, ← List.cons_append, ← List.replicate_succ] at si
            exact ⟨ti, by omega, _, si, j + 1, Mi', rfl, hMi', by omega⟩)
          m (stLeftTape ((regs.set r.val ws).set dst.val (List.replicate (m * cnt) true ++ d0)) M₁ R)
          hPM' ⟨m * cnt, M₁, rfl, hM₁, rfl⟩
        rw [htd', show j_end = m * (cnt + 1) by rw [Nat.mul_succ]; omega] at he
        exact ⟨t, ht, _, M', R, he, hM', ⟨cnt + 1, by simp at hcnt; omega, rfl⟩, rfl⟩)
      w0 regs M R hinst hM ⟨⟨0, by simp [w0], by
        rw [set_self_noop _ (rlt hlen r), Nat.mul_zero, List.replicate_zero, List.nil_append,
          set_self_noop _ (rlt hlen dst)]⟩, rfl⟩
  simp only [List.length_nil, Nat.add_zero] at hcnt; rw [hR_end, hcnt] at he
  rw [show w0.length * (4 * T + 16 * k + (m * (5 * T + 10 * k + 15) + 1) + 26) =
    (regs[r.val]'(rlt hlen r)).length * (4 * T + 16 * k + m * (5 * T + 10 * k + 15) + 27) by
      dsimp only [w0]; congr 1] at ht
  dsimp only [T] at ht ⊢; exact ⟨t, by omega, M', hM', he⟩

/-- Pushes `m` unary `true` bits onto register `r`. -/
def sbPushUnary {k : Nat} (r : Fin k) (m : Nat) : LStackBlock k 1 :=
  repLStack m (.push r true)

/-- Execution theorem for `sbPushUnary r m`. -/
theorem sbPushUnary_exec {k : Nat} (r : Fin k) (m : Nat) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (sbPushUnary r m)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let T := regsTotalLen regs + m
    ∃ t ≤ m * (5 * T + 10 * k + 15) + 1, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val (List.replicate m true ++ regs[r.val]'(rlt hlen r)))
          M' R) := by
  dsimp only
  let w0 := regs[r.val]'(rlt hlen r)
  let T := regsTotalLen regs + m
  let Inv : Nat → TapeData → Prop := fun rem td =>
    ∃ j Mj, td = stLeftTape (regs.set r.val (List.replicate j true ++ w0)) Mj R ∧
      2 ≤ Mj ∧ j + rem = m
  obtain ⟨t, ht, td', he, j_end, M', htd', hM', hj⟩ := repLStack_exec (.push r true) Inv
    (5 * T + 10 * k + 15)
    (fun i td p' base' exits' hPsh hinv => by
      rcases hinv with ⟨j, Mj, rfl, hMj, hj_eq⟩
      have hTj : regsTotalLen (regs.set r.val (List.replicate j true ++ w0)) ≤ T := by
        dsimp only [w0, T]
        apply regsTotalLen_set_le_of_le (rlt hlen r)
        simp only [List.length_append, List.length_replicate]; omega
      obtain ⟨ti, hti, Mi', hMi', si⟩ := lstack_push_exec r true hPsh
        (regs.set r.val (List.replicate j true ++ w0)) (by simp [hlen]) Mj hMj R
      rw [getElem_set_of_eq _ _ (by simp [hlen]), List.set_set, ← List.cons_append,
        ← List.replicate_succ] at si
      exact ⟨ti, by omega, stLeftTape (regs.set r.val (List.replicate (j + 1) true ++ w0)) Mi' R,
        si, j + 1, Mi', rfl, hMi', by omega⟩)
    m (stLeftTape regs M R) hinst ⟨0, M, by
      rw [List.replicate_zero, List.nil_append]; dsimp only [w0]; rw [set_self_noop regs (rlt hlen r)],
      hM, by omega⟩
  rw [htd', show j_end = m by omega] at he
  exact ⟨t, ht, M', hM', he⟩

/-- Compact `512`-bit constant unary generator (`2^9` via 9 doublings), avoiding a 512-fold
unrolled instruction chain. -/
def sbPush512 {k : Nat} (r tmp : Fin k) : LStackBlock k 1 :=
  .seq (.push r true) (repLStack 9 (.seq (sbRevMove r tmp) (sbMulTo 2 tmp r)))

private theorem set_set_set_comm (xs : List Word) {i j : Nat} (hne : i ≠ j) (a b c : Word) :
    ((xs.set i a).set j b).set i c = (xs.set i c).set j b := by
  rw [set_set_comm _ hne.symm, List.set_set]

private theorem set2_get0 {xs : List Word} {i j : Nat} (hne : i ≠ j) (a b : Word)
    (hi : i < ((xs.set i a).set j b).length) :
    GetElem.getElem ((xs.set i a).set j b) i hi = a := by
  rw [getElem_set_of_ne _ hne.symm, getElem_set_of_eq _ _ (by simp at hi ⊢; exact hi)]

private theorem set2_get1 {xs : List Word} {i j : Nat} (a b : Word)
    (hj : j < ((xs.set i a).set j b).length) :
    GetElem.getElem ((xs.set i a).set j b) j hj = b := getElem_set_of_eq _ _ hj

private theorem regs_set_noop_of_eq {xs : List Word} {i : Nat} (hi : i < xs.length) {v : Word}
    (hv : xs[i] = v) : xs.set i v = xs := by rw [← hv, set_self_noop xs hi]

private theorem lstack_seq3_pop_nil {k m : Nat} (hm : 0 < m) (r : Fin k)
    (C₀ C₁ C₂ : LStackBlock k m) {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (.seq3 (.pop r) C₀ C₁ C₂)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (hr : regs[r.val]'(rlt hlen r) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 4 * regsTotalLen regs + 16 * k + 25, ∃ b₀ M', 2 ≤ M' ∧
      Installed (compileLStackBlock C₀) p b₀ exits ∧
      Executes (step p) (base, stLeftTape regs M R) t (b₀, stLeftTape regs M' R) := by
  obtain ⟨hp, h0, _, _⟩ := lstack_seq3_parts hm hinst
  obtain ⟨t, ht, M', hM', s⟩ := lstack_pop_exec r hp regs hlen M hM R
  rw [hr] at s; dsimp only [List.tail] at s
  rw [regs_set_noop_of_eq (rlt hlen r) hr] at s
  exact ⟨t, ht, _, M', hM', h0, s⟩

private theorem lstack_seq3_pop_cons_same {k m : Nat} (hm : 0 < m) (r : Fin k)
    (C₀ C₁ : LStackBlock k m) {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (.seq3 (.pop r) C₀ C₁ C₁)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (b : Bool) (ws : Word)
    (hr : regs[r.val]'(rlt hlen r) = b :: ws) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 4 * regsTotalLen regs + 16 * k + 25, ∃ b₁ M', 2 ≤ M' ∧
      Installed (compileLStackBlock C₁) p b₁ exits ∧
      Executes (step p) (base, stLeftTape regs M R) t (b₁, stLeftTape (regs.set r.val ws) M' R) := by
  obtain ⟨hp, _, hF, hT⟩ := lstack_seq3_parts hm hinst
  obtain ⟨t, ht, M', hM', s⟩ := lstack_pop_exec r hp regs hlen M hM R
  rw [hr] at s
  cases b
  · rw [exits3_one] at s; exact ⟨t, ht, _, M', hM', hF, s⟩
  · rw [exits3_two] at s; exact ⟨t, ht, _, M', hM', hT, s⟩

private theorem lstack_seq3_popInput_cons_same {k m : Nat} (hm : 0 < m) (r : Fin k)
    (C₀ C₁ : LStackBlock k m) {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (.seq3 (.popInput r) C₀ C₁ C₁)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (b : Bool) (ws : Word) (M : Nat) (hM : 2 ≤ M) :
    ∃ t ≤ 7 * regsTotalLen regs + 16 * k + 30, ∃ b₁ M', 2 ≤ M' ∧
      Installed (compileLStackBlock C₁) p b₁ exits ∧
      Executes (step p) (base, stLeftTape regs M ((b :: ws).map some)) t
        (b₁, stLeftTape (regs.set r.val (b :: regs[r.val]'(rlt hlen r))) M' (ws.map some)) := by
  obtain ⟨hp, _, hF, hT⟩ := lstack_seq3_parts hm hinst
  obtain ⟨t, ht, M', hM', s⟩ := (lstack_popInput_exec r hp regs hlen M hM (b :: ws)).2 b ws rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, exits3_one] at s; exact ⟨t, ht, _, M', hM', hF, s⟩
  · simp only [↓reduceIte, exits3_two] at s; exact ⟨t, ht, _, M', hM', hT, s⟩

private theorem doubleUnaryStep_exec {k : Nat} {r tmp : Fin k} (hne : r ≠ tmp)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (.seq (sbRevMove r tmp) (sbMulTo 2 tmp r))) p base exits)
    (regs : List Word) (hlen : regs.length = k) (v : Nat)
    (hr : regs[r.val]'(rlt hlen r) = List.replicate v true)
    (htmp : regs[tmp.val]'(rlt hlen tmp) = []) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let T := regsTotalLen regs + v
    ∃ t ≤ v * (83 * T + 222 * k + 347) + (12 * T + 48 * k + 78), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val (List.replicate (2 * v) true)) M' R) := by
  dsimp only
  have hneVal : r.val ≠ tmp.val := fun h => hne (Fin.ext h)
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbRevMove_exec hne (lstack_seq_left hinst) regs hlen M hM R
  rw [htmp, hr, List.reverse_replicate, List.append_nil] at s₁
  let regs₁ := (regs.set r.val []).set tmp.val (List.replicate v true)
  have hlen₁ : regs₁.length = k := by simp [regs₁, hlen]
  have hT₁ : regsTotalLen regs₁ = regsTotalLen regs := by
    have h1 := regsTotalLen_set_eq (rlt hlen r) []
    have h2 := regsTotalLen_set_eq (by simp [hlen] : tmp.val < (regs.set r.val []).length)
      (List.replicate v true)
    rw [getElem_set_of_ne _ hneVal, htmp] at h2
    rw [hr] at h1; simp only [List.length_nil, List.length_replicate] at h1 h2
    dsimp only [regs₁]; omega
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbMulTo_exec 2 hne.symm hinst.seq_right regs₁ hlen₁ M₁ hM₁ R
  have hgT : regs₁[tmp.val]'(rlt hlen₁ tmp) = List.replicate v true := set2_get1 _ _ (rlt hlen₁ tmp)
  have hgR : regs₁[r.val]'(rlt hlen₁ r) = [] := set2_get0 hneVal _ _ (rlt hlen₁ r)
  rw [hgT, hgR, List.length_replicate, List.append_nil] at s₂
  rw [show (regs₁.set tmp.val []).set r.val (List.replicate (2 * v) true) =
      regs.set r.val (List.replicate (2 * v) true) by
    dsimp only [regs₁]; rw [List.set_set, set_set_comm _ hneVal.symm, List.set_set,
      regs_set_noop_of_eq (by simp [hlen]) (by rw [getElem_set_of_ne _ hneVal, htmp])]] at s₂
  rw [hgT, List.length_replicate, hT₁] at ht₂; rw [hr, List.length_replicate] at ht₁
  have hmul : v * (9 * regsTotalLen regs + 26 * k + 41) +
      v * (4 * (regsTotalLen regs + 2 * v) + 16 * k + 2 * (5 * (regsTotalLen regs + 2 * v) +
        10 * k + 15) + 27) ≤ v * (83 * (regsTotalLen regs + v) + 222 * k + 347) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left v (by omega)
  exact ⟨t₁ + t₂, by omega, M₂, hM₂, execComp s₁ s₂⟩

/-- Execution theorem for `sbPush512 r tmp` when `regs[r] = regs[tmp] = []`. -/
theorem sbPush512_exec {k : Nat} {r tmp : Fin k} (hne : r ≠ tmp)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbPush512 r tmp)) p base exits)
    (regs : List Word) (hlen : regs.length = k)
    (hr : regs[r.val]'(rlt hlen r) = []) (htmp : regs[tmp.val]'(rlt hlen tmp) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let T := regsTotalLen regs + 512
    ∃ t ≤ 430000 * T + 1160000 * k + 1850000, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val (List.replicate 512 true)) M' R) := by
  dsimp only; let T := regsTotalLen regs + 512
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := lstack_push_exec r true (lstack_seq_left hinst) regs hlen M hM R
  rw [hr] at s₁
  let Inv : Nat → TapeData → Prop := fun rem td =>
    ∃ Mj, td = stLeftTape (regs.set r.val (List.replicate (2 ^ (9 - rem)) true)) Mj R ∧ 2 ≤ Mj ∧ rem ≤ 9
  obtain ⟨t₂, ht₂, td', he, M₂, htd', hM₂⟩ := repLStack_exec (.seq (sbRevMove r tmp) (sbMulTo 2 tmp r))
    Inv (512 * (83 * T + 222 * k + 347) + (12 * T + 48 * k + 78))
    (fun i td p' base' exits' hDb ⟨Mj, _, hMj, hrem⟩ => by
      subst td; have hv_le : 2 ^ (9 - (i + 1)) ≤ 256 :=
        le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (by decide : 2 ^ 8 ≤ 256)
      have hs := regsTotalLen_set_eq (rlt hlen r) (List.replicate (2 ^ (9 - (i + 1))) true)
      rw [hr] at hs; simp only [List.length_nil, List.length_replicate] at hs
      obtain ⟨ti, hti, Mi', hMi', si⟩ := doubleUnaryStep_exec hne hDb
        (regs.set r.val (List.replicate (2 ^ (9 - (i + 1))) true)) (by simp [hlen]) (2 ^ (9 - (i + 1)))
        (getElem_set_of_eq _ _ (by simp [hlen]))
        (by rw [getElem_set_of_ne _ (fun h => hne (Fin.ext h)), htmp]) Mj hMj R
      rw [List.set_set, show 2 * 2 ^ (9 - (i + 1)) = 2 ^ (9 - i) by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega] at si
      have hmul := Nat.mul_le_mul hv_le (by omega : 83 * (regsTotalLen (regs.set r.val
          (List.replicate (2 ^ (9 - (i + 1))) true)) + 2 ^ (9 - (i + 1))) + 222 * k + 347 ≤ 83 * T + 222 * k + 347)
      have h12 : 12 * (regsTotalLen (regs.set r.val (List.replicate (2 ^ (9 - (i + 1))) true)) +
          2 ^ (9 - (i + 1))) + 48 * k + 78 ≤ 12 * T + 48 * k + 78 := by omega
      exact ⟨ti, by linarith, _, si, Mi', rfl, hMi', by omega⟩)
    9 (stLeftTape (regs.set r.val [true]) M₁ R) hinst.seq_right ⟨M₁, rfl, hM₁, le_rfl⟩
  rw [htd', show (2 ^ (9 - 0) : Nat) = 512 by decide] at he
  exact ⟨t₁ + t₂, by dsimp only [T] at *; omega, M₂, hM₂.1, execComp s₁ he⟩

/-- Exponential unary squaring (`rOut := true^(2 ^ |rE|)`), consuming `rE` (`rE, rOut, rTmp` distinct). -/
def sbUnaryPow2 {k : Nat} (rE rOut rTmp : Fin k) : LStackBlock k 1 :=
  let dbl := .seq (sbRevMove rOut rTmp) (sbMulTo 2 rTmp rOut)
  .seq (.push rOut true) (sbDrainWhile rE dbl dbl)

/-- Execution theorem for `sbUnaryPow2 rE rOut rTmp`. -/
theorem sbUnaryPow2_exec {k : Nat} {rE rOut rTmp : Fin k} (hEO : rE ≠ rOut) (hET : rE ≠ rTmp)
    (hOT : rOut ≠ rTmp) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbUnaryPow2 rE rOut rTmp)) p base exits)
    (regs : List Word) (hlen : regs.length = k)
    (ho : regs[rOut.val]'(rlt hlen rOut) = []) (ht : regs[rTmp.val]'(rlt hlen rTmp) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let e := (regs[rE.val]'(rlt hlen rE)).length
    let T := regsTotalLen regs + 2 ^ e
    ∃ t ≤ (e + 1) * (2 ^ e * (83 * T + 222 * k + 347) + (16 * T + 64 * k + 105)) + 9 * T + 26 * k + 41,
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape ((regs.set rE.val []).set rOut.val (List.replicate (2 ^ e) true)) M' R) := by
  dsimp only; let e0 := (regs[rE.val]'(rlt hlen rE)).length; let T := regsTotalLen regs + 2 ^ e0
  have hneEO : rE.val ≠ rOut.val := fun h => hEO (Fin.ext h)
  have hneET : rE.val ≠ rTmp.val := fun h => hET (Fin.ext h)
  have hneOT : rOut.val ≠ rTmp.val := fun h => hOT (Fin.ext h)
  let dbl : LStackBlock k 1 := .seq (sbRevMove rOut rTmp) (sbMulTo 2 rTmp rOut)
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := lstack_push_exec rOut true (lstack_seq_left hinst) regs hlen M hM R
  rw [ho] at s₁
  let P : Word → List Word → List Symbol → Prop := fun rem rs R' =>
    (∃ done, done + rem.length = e0 ∧
      rs = (regs.set rE.val rem).set rOut.val (List.replicate (2 ^ done) true)) ∧ R' = R
  have hwf : ∀ w rs R', P w rs R' → rs.length = k ∧ rs[rE.val]? = some w ∧ regsTotalLen rs ≤ T := by
    rintro w rs R' ⟨⟨done, hdone, rfl⟩, _⟩
    have hs := regsTotalLen_set2_eq hneEO (rlt hlen rE) (rlt hlen rOut) w (List.replicate (2 ^ done) true)
    have hpow : 2 ^ done ≤ 2 ^ e0 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [ho] at hs; simp only [List.length_nil, List.length_replicate] at hs
    refine ⟨by simp [hlen], ?_, by dsimp only [e0, T] at *; omega⟩
    rw [getElem?_set_of_ne _ hneEO.symm, getElem?_set_of_eq _ (rlt hlen rE)]
  let bCost := 2 ^ e0 * (83 * T + 222 * k + 347) + (12 * T + 48 * k + 78)
  obtain ⟨t₂, ht₂, _, M₂, _, he, hM₂, ⟨done, hdone, rfl⟩, hR_end⟩ :=
    sbDrainWhile_exec rE dbl dbl P T bCost hwf
      (fun b ws rs M_j R_j p' base' exits' _ hMj ⟨⟨done, hdone, hrs⟩, hR⟩ hDbl => by
        subst hrs R_j; rw [set_set_comm _ hneEO.symm, List.set_set]
        have hs := regsTotalLen_set2_eq hneEO (rlt hlen rE) (rlt hlen rOut) ws (List.replicate (2 ^ done) true)
        have h2_le : 2 ^ done + 2 ^ done ≤ 2 ^ e0 := by
          rw [← Nat.two_mul, ← Nat.pow_succ']
          exact Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons] at hdone; omega)
        rw [ho] at hs; simp only [List.length_nil, List.length_replicate, List.length_cons] at hs hdone
        obtain ⟨ti, hti, Mi', hMi', si⟩ := doubleUnaryStep_exec hOT (by cases b <;> exact hDbl)
          ((regs.set rE.val ws).set rOut.val (List.replicate (2 ^ done) true)) (by simp [hlen]) (2 ^ done)
          (set2_get1 ws _ (by simp [hlen])) (by rw [getElem_set_of_ne _ hneOT, getElem_set_of_ne _ hneET, ht]) M_j hMj R
        rw [List.set_set, ← Nat.pow_succ'] at si
        have hmul := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ done ≤ 2 ^ e0)
          (by dsimp only [e0, T] at *; omega : 83 * (regsTotalLen ((regs.set rE.val ws).set rOut.val
            (List.replicate (2 ^ done) true)) + 2 ^ done) + 222 * k + 347 ≤ 83 * T + 222 * k + 347)
        exact ⟨ti, by dsimp only [bCost, e0, T] at *; linarith, _, Mi', R, si, hMi', ⟨done + 1, by omega, rfl⟩, rfl⟩)
      (regs[rE.val]'(rlt hlen rE)) (regs.set rOut.val [true]) M₁ R hinst.seq_right hM₁
      ⟨⟨0, by simp [e0], by rw [set_self_noop _ (rlt hlen rE)]; rfl⟩, rfl⟩
  simp only [List.length_nil, Nat.add_zero] at hdone; rw [hR_end, hdone] at he
  have hmul_out := Nat.le_trans (Nat.mul_le_mul_left e0 (by dsimp only [bCost]; omega :
      4 * T + 16 * k + bCost + 26 ≤ 2 ^ e0 * (83 * T + 222 * k + 347) + (16 * T + 64 * k + 105)))
    (Nat.mul_le_mul_right (2 ^ e0 * (83 * T + 222 * k + 347) + (16 * T + 64 * k + 105)) (Nat.le_succ e0) :
      e0 * (2 ^ e0 * (83 * T + 222 * k + 347) + (16 * T + 64 * k + 105)) ≤
      (e0 + 1) * (2 ^ e0 * (83 * T + 222 * k + 347) + (16 * T + 64 * k + 105)))
  have ht₂' := Nat.le_trans ht₂ (Nat.add_le_add_right hmul_out _)
  have : regsTotalLen regs ≤ T := Nat.le_add_right _ _
  dsimp only [e0, T] at ht₁ ht₂' this; exact ⟨t₁ + t₂, by omega, M₂, hM₂, execComp s₁ he⟩

/-- Compares lengths of distinct registers `r₁`, `r₂` (`0`: `<`, `1`: `=`, `2`: `>`), draining
`min |regs[r₁]| |regs[r₂]|` prefix bits. -/
def sbCmpLen {k : Nat} (r₁ r₂ : Fin k) : LStackBlock k 3 :=
  let popR2 (b : Bool) : LStackBlock k 2 :=
    .seq3 (.pop r₂) (.seq (.push r₁ b) (.jump 0)) (.jump 1) (.jump 1)
  .seq (.loop (.seq3 (.pop r₁) (.jump 0) (popR2 false) (popR2 true)))
    (.seq3 (.pop r₁) (.seq3 (.pop r₂) (.jump 1) (.jump 0) (.jump 0)) (.jump 2) (.jump 2))

/-- Execution theorem for `sbCmpLen r₁ r₂` (`r₁ ≠ r₂`). -/
theorem sbCmpLen_exec {k : Nat} {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂)
    {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (hinst : Installed (compileLStackBlock (sbCmpLen r₁ r₂)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let l₁ := (regs[r₁.val]'(rlt hlen r₁)).length; let l₂ := (regs[r₂.val]'(rlt hlen r₂)).length
    let T := regsTotalLen regs
    ∃ t ≤ (min l₁ l₂ + 2) * (15 * T + 44 * k + 70), ∃ regs', regs'.length = k ∧
      regsTotalLen regs' ≤ T ∧ (∀ i : Fin k, i ≠ r₁ → i ≠ r₂ → regs'[i.val]? = regs[i.val]?) ∧
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits (if l₁ < l₂ then 0 else if l₁ = l₂ then 1 else 2), stLeftTape regs' M' R) := by
  dsimp only; let l₀₁ := (regs[r₁.val]'(rlt hlen r₁)).length; let l₀₂ := (regs[r₂.val]'(rlt hlen r₂)).length
  let T := regsTotalLen regs; have hneVal : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
  let popR2 (b : Bool) : LStackBlock k 2 := .seq3 (.pop r₂) (.seq (.push r₁ b) (.jump 0)) (.jump 1) (.jump 1)
  let sCost := 15 * T + 44 * k + 70
  have hB1 := lstack_seq_left hinst
  let inv : Nat → TapeData → Prop := fun n td =>
    ∃ w₁ w₂ Mj, td = stLeftTape ((regs.set r₁.val w₁).set r₂.val w₂) Mj R ∧ 2 ≤ Mj ∧
      min w₁.length w₂.length = n ∧ w₁.length + l₀₂ = w₂.length + l₀₁ ∧
      regsTotalLen ((regs.set r₁.val w₁).set r₂.val w₂) ≤ T
  have hnoop : (regs.set r₁.val (regs[r₁.val]'(rlt hlen r₁))).set r₂.val (regs[r₂.val]'(rlt hlen r₂)) = regs := by
    rw [set_self_noop _ (rlt hlen r₁), set_self_noop _ (rlt hlen r₂)]
  have hT_dec1 : ∀ (b₁ : Bool) (ws₁ w₂ : Word),
      regsTotalLen ((regs.set r₁.val (b₁ :: ws₁)).set r₂.val w₂) ≤ T →
      regsTotalLen ((regs.set r₁.val ws₁).set r₂.val w₂) ≤ T := fun b₁ ws₁ w₂ h => by
    have hs := regsTotalLen_set_eq (by simp [hlen] : r₁.val < ((regs.set r₁.val (b₁ :: ws₁)).set r₂.val w₂).length) ws₁
    rw [set2_get0 (xs := regs) hneVal _ _ (by simp [hlen]), set_set_set_comm _ hneVal] at hs
    simp only [List.length_cons] at hs; omega
  have hT_dec2 : ∀ (w₁ : Word) (b₂ : Bool) (ws₂ : Word),
      regsTotalLen ((regs.set r₁.val w₁).set r₂.val (b₂ :: ws₂)) ≤ T →
      regsTotalLen ((regs.set r₁.val w₁).set r₂.val ws₂) ≤ T := fun w₁ b₂ ws₂ h => by
    have hs := regsTotalLen_set_eq (by simp [hlen] : r₂.val < ((regs.set r₁.val w₁).set r₂.val (b₂ :: ws₂)).length) ws₂
    rw [set2_get1 _ _ (by simp [hlen]), List.set_set] at hs; simp only [List.length_cons] at hs; omega
  have popR2_cons : ∀ (b₁ : Bool) (ws₁ : Word) (b₂ : Bool) (ws₂ : Word) {bp e0} (Ma : ℕ),
      Installed (compileLStackBlock (popR2 b₁)) p bp (exits2 e0 base) →
      regsTotalLen ((regs.set r₁.val ws₁).set r₂.val (b₂ :: ws₂)) ≤ T → 2 ≤ Ma →
      ∃ t₂ ≤ 5 * T + 16 * k + 26, ∃ Mb ≥ 2, Executes (step p)
        (bp, stLeftTape ((regs.set r₁.val ws₁).set r₂.val (b₂ :: ws₂)) Ma R) t₂
        (base, stLeftTape ((regs.set r₁.val ws₁).set r₂.val ws₂) Mb R) := fun b₁ ws₁ b₂ ws₂ bp e0 Ma hPR _ hMa => by
    obtain ⟨tb, htb, _, Mb, hMb, hJ, sb⟩ := lstack_seq3_pop_cons_same (by decide : 0 < 2) r₂ _ (.jump 1)
      hPR ((regs.set r₁.val ws₁).set r₂.val (b₂ :: ws₂)) (by simp [hlen]) b₂ ws₂
      (set2_get1 _ _ (by simp [hlen])) Ma hMa R
    rw [List.set_set] at sb
    have hj := lstack_jump_exec (1 : Fin 2) hJ (stLeftTape ((regs.set r₁.val ws₁).set r₂.val ws₂) Mb R)
    rw [exits2_one] at hj; exact ⟨tb + 1, by omega, Mb, hMb, execComp sb hj⟩
  have popR2_nil : ∀ (b₁ : Bool) (ws₁ : Word) {bp e0} (Ma : ℕ),
      Installed (compileLStackBlock (popR2 b₁)) p bp (exits2 e0 base) →
      regsTotalLen ((regs.set r₁.val ws₁).set r₂.val []) ≤ T → 2 ≤ Ma →
      ∃ t₂ ≤ 9 * T + 26 * k + 41, ∃ Mc ≥ 2, Executes (step p)
        (bp, stLeftTape ((regs.set r₁.val ws₁).set r₂.val []) Ma R) t₂
        (e0, stLeftTape ((regs.set r₁.val (b₁ :: ws₁)).set r₂.val []) Mc R) := fun b₁ ws₁ bp e0 Ma hPR _ hMa => by
    obtain ⟨tb, htb, _, Mb, hMb, h20, sb⟩ := lstack_seq3_pop_nil (by decide : 0 < 2) r₂ _ (.jump 1) (.jump 1)
      hPR ((regs.set r₁.val ws₁).set r₂.val []) (by simp [hlen]) (set2_get1 _ _ (by simp [hlen])) Ma hMa R
    obtain ⟨tc, htc, Mc, hMc, sc⟩ := lstack_push_exec r₁ b₁ (lstack_seq_left h20)
      ((regs.set r₁.val ws₁).set r₂.val []) (by simp [hlen]) Mb hMb R
    rw [set2_get0 (xs := regs) hneVal ws₁ [] (by simp [hlen]), set_set_set_comm _ hneVal] at sc
    have sj := lstack_jump_exec (0 : Fin 2) h20.seq_right
      (stLeftTape ((regs.set r₁.val (b₁ :: ws₁)).set r₂.val []) Mc R)
    rw [exits2_zero] at sj; exact ⟨tb + (tc + 1), by omega, Mc, hMc, execComp sb (execComp sc sj)⟩
  obtain ⟨t₁, ht₁, td₁, he₁, w₁, w₂, M₁, rfl, hM₁, hmin, hdiff, hT₁⟩ :=
    lstack_loop_exec _ hB1 inv (inv 0) (fun n => n * sCost + sCost)
      (fun n td hL ⟨w₁, w₂, Mj, htd, hMj, hmn, hdf, hTj⟩ => by
        subst td; rcases w₁ with _ | ⟨b₁, ws₁⟩ <;> [simp at hmn; rcases w₂ with _ | ⟨b₂, ws₂⟩]
        · simp at hmn
        · have hln : min ws₁.length ws₂.length = n := by simp only [List.length_cons] at hmn; omega
          obtain ⟨hp1, _, hF, hT⟩ := lstack_seq3_parts (by decide : 0 < 2) hL
          obtain ⟨ta, hta, Ma, hMa, sa⟩ := lstack_pop_exec r₁ hp1
            ((regs.set r₁.val (b₁ :: ws₁)).set r₂.val (b₂ :: ws₂)) (by simp [hlen]) Mj hMj R
          rw [set2_get0 (xs := regs) hneVal _ _ (by simp [hlen]), set_set_set_comm _ hneVal] at sa
          have hT_sub := hT_dec1 b₁ ws₁ (b₂ :: ws₂) hTj
          have hT_end := hT_dec2 ws₁ b₂ ws₂ hT_sub
          cases b₁ <;>
            [(rw [exits3_one] at sa; obtain ⟨tb, htb, Mb, hMb, sbj⟩ := popR2_cons false ws₁ b₂ ws₂ Ma hF hT_sub hMa);
             (rw [exits3_two] at sa; obtain ⟨tb, htb, Mb, hMb, sbj⟩ := popR2_cons true ws₁ b₂ ws₂ Ma hT hT_sub hMa)] <;>
          exact ⟨ta + tb, by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]; dsimp only [sCost]; omega,
            _, execComp sa sbj, ⟨ws₁, ws₂, Mb, rfl, hMb, hln, by simp at hdf; omega, hT_end⟩,
            Nat.add_le_add_right (Nat.mul_le_mul_right sCost (Nat.le_succ n)) sCost⟩)
      (fun td hL ⟨w₁, w₂, Mj, htd, hMj, hmn, hdf, hTj⟩ => by
        subst td; obtain ⟨hp1, h0, hF, hT⟩ := lstack_seq3_parts (by decide : 0 < 2) hL
        obtain ⟨ta, hta, Ma, hMa, sa⟩ :=
          lstack_pop_exec r₁ hp1 ((regs.set r₁.val w₁).set r₂.val w₂) (by simp [hlen]) Mj hMj R
        rcases w₁ with _ | ⟨b₁, ws₁⟩
        · rw [set2_get0 (xs := regs) hneVal [] w₂ (by simp [hlen])] at sa; dsimp only [List.tail] at sa
          rw [exits3_zero, regs_set_noop_of_eq (by simp [hlen])
            (set2_get0 (xs := regs) hneVal [] w₂ (by simp [hlen]))] at sa
          have sj := lstack_jump_exec (0 : Fin 2) h0 (stLeftTape ((regs.set r₁.val []).set r₂.val w₂) Ma R)
          rw [exits2_zero] at sj
          exact ⟨ta + 1, by rw [Nat.zero_mul, Nat.zero_add]; dsimp only [sCost]; omega,
            _, execComp sa sj, [], w₂, Ma, rfl, hMa, hmn, hdf, hTj⟩
        · have hw₂ : w₂ = [] := by cases w₂ with | nil => rfl | cons _ _ => simp at hmn
          subst hw₂; rw [set2_get0 (xs := regs) hneVal _ _ (by simp [hlen]), set_set_set_comm _ hneVal] at sa
          have hT_sub := hT_dec1 b₁ ws₁ [] hTj
          cases b₁ <;> [
            (rw [exits3_one] at sa; obtain ⟨tbc, htbc, Mc, hMc, sbc⟩ := popR2_nil false ws₁ Ma hF hT_sub hMa;
             exact ⟨ta + tbc, by rw [Nat.zero_mul, Nat.zero_add]; dsimp only [sCost]; omega,
               _, execComp sa sbc, false :: ws₁, [], Mc, rfl, hMc, hmn, hdf, hTj⟩);
            (rw [exits3_two] at sa; obtain ⟨tbc, htbc, Mc, hMc, sbc⟩ := popR2_nil true ws₁ Ma hT hT_sub hMa;
             exact ⟨ta + tbc, by rw [Nat.zero_mul, Nat.zero_add]; dsimp only [sCost]; omega,
               _, execComp sa sbc, true :: ws₁, [], Mc, rfl, hMc, hmn, hdf, hTj⟩)])
      (min l₀₁ l₀₂) (stLeftTape regs M R)
      ⟨regs[r₁.val]'(rlt hlen r₁), regs[r₂.val]'(rlt hlen r₂), M,
        by rw [hnoop], hM, rfl, Nat.add_comm _ _, by rw [hnoop]⟩
  rw [exits1_app] at he₁
  have ht₁_sum : t₁ + sCost ≤ (min l₀₁ l₀₂ + 2) * sCost := by rw [Nat.add_mul]; omega
  have hkeep : ∀ w1' w2' (i : Fin k), i ≠ r₁ → i ≠ r₂ →
      GetElem?.getElem? ((regs.set r₁.val w1').set r₂.val w2') i.val = regs[i.val]? := fun w1' w2' i h1 h2 => by
    rw [getElem?_set_of_ne _ (fun h => h2 (Fin.ext h.symm)), getElem?_set_of_ne _ (fun h => h1 (Fin.ext h.symm))]
  rcases w₁ with _ | ⟨b₁, ws₁⟩
  · obtain ⟨ta, hta, _, Ma, hMa, h0, sa⟩ := lstack_seq3_pop_nil (by decide : 0 < 3) r₁ _ _ _
      hinst.seq_right ((regs.set r₁.val []).set r₂.val w₂) (by simp [hlen])
      (set2_get0 (xs := regs) hneVal [] w₂ (by simp [hlen])) M₁ hM₁ R
    rcases w₂ with _ | ⟨b₂, ws₂⟩
    · have heq : l₀₁ = l₀₂ := by simp only [List.length_nil] at hdiff; omega
      dsimp only [l₀₁, l₀₂] at heq ht₁_sum ⊢; simp only [heq, Nat.lt_irrefl, ↓reduceIte]; rw [heq] at ht₁_sum
      obtain ⟨tb, htb, _, Mb, hMb, k0, sb⟩ := lstack_seq3_pop_nil (by decide : 0 < 3) r₂ _ _ _
        h0 ((regs.set r₁.val []).set r₂.val []) (by simp [hlen]) (set2_get1 _ _ (by simp [hlen])) Ma hMa R
      exact ⟨t₁ + (ta + (tb + 1)), by dsimp only [sCost, T] at *; omega, (regs.set r₁.val []).set r₂.val [],
        by simp [hlen], hT₁, hkeep [] [], Mb, hMb, execComp he₁ (execComp sa (execComp sb (lstack_jump_exec 1 k0 _)))⟩
    · have hlt : l₀₁ < l₀₂ := by simp only [List.length_nil, List.length_cons] at hdiff; omega
      dsimp only [l₀₁, l₀₂] at hlt ⊢; simp only [hlt, ↓reduceIte]
      obtain ⟨tb, htb, _, Mb, hMb, k1, sb⟩ := lstack_seq3_pop_cons_same (by decide : 0 < 3) r₂
        (.jump 1) (.jump 0) h0 ((regs.set r₁.val []).set r₂.val (b₂ :: ws₂)) (by simp [hlen]) b₂ ws₂
        (set2_get1 _ _ (by simp [hlen])) Ma hMa R
      rw [List.set_set] at sb
      exact ⟨t₁ + (ta + (tb + 1)), by dsimp only [l₀₁, l₀₂, sCost, T] at *; omega, (regs.set r₁.val []).set r₂.val ws₂,
        by simp [hlen], hT_dec2 [] b₂ ws₂ hT₁, hkeep [] ws₂, Mb, hMb,
        execComp he₁ (execComp sa (execComp sb (lstack_jump_exec 0 k1 _)))⟩
  · have hw₂ : w₂ = [] := by cases w₂ with | nil => rfl | cons _ _ => simp at hmin
    subst hw₂; have hgt : l₀₂ < l₀₁ := by simp only [List.length_nil, List.length_cons] at hdiff; omega
    dsimp only [l₀₁, l₀₂] at hgt ⊢
    simp only [show ¬ regs[r₁.val].length < regs[r₂.val].length by omega, ↓reduceIte,
      show regs[r₁.val].length ≠ regs[r₂.val].length by omega]
    obtain ⟨ta, hta, _, Ma, hMa, h1, sa⟩ := lstack_seq3_pop_cons_same (by decide : 0 < 3) r₁ _ (.jump 2)
      hinst.seq_right ((regs.set r₁.val (b₁ :: ws₁)).set r₂.val []) (by simp [hlen]) b₁ ws₁
      (set2_get0 (xs := regs) hneVal _ _ (by simp [hlen])) M₁ hM₁ R
    rw [set_set_set_comm _ hneVal] at sa
    exact ⟨t₁ + (ta + 1), by dsimp only [l₀₁, l₀₂, sCost, T] at *; omega, (regs.set r₁.val ws₁).set r₂.val [],
      by simp [hlen], hT_dec1 b₁ ws₁ [] hT₁, hkeep ws₁ [], Ma, hMa,
      execComp he₁ (execComp sa (lstack_jump_exec 2 h1 _))⟩

/-- Non-destructively compares lengths of `rA` and `rB` (`0`: `<`, `1`: `=`, `2`: `>`), using empty
scratch registers `rS1`, `rS2`, `rTmp` and restoring all registers identically. -/
def sbCopyCmpClr {k : Nat} (rA rB rS1 rS2 rTmp : Fin k) : LStackBlock k 3 :=
  let clr (e : Fin 3) : LStackBlock k 3 := .seq (sbClear rS1) (.seq (sbClear rS2) (.jump e))
  .seq (sbCopy rA rS1 rTmp) (.seq (sbCopy rB rS2 rTmp)
    (.seq3 (sbCmpLen rS1 rS2) (clr 0) (clr 1) (clr 2)))

private theorem list_eq_of_clear2 {xs ys : List Word} {i j : Nat}
    (hlen : ys.length = xs.length) (hi : ys[i]? = some []) (hj : ys[j]? = some [])
    (hrest : ∀ m, m ≠ i → m ≠ j → xs[m]? = ys[m]?) : (xs.set i []).set j [] = ys := by
  apply List.ext_getElem?; intro m
  by_cases hmj : m = j
  · subst hmj
    rw [getElem?_set_of_eq _ (by have := (List.getElem?_eq_some_iff.mp hj).1; simp; omega), hj]
  · rw [getElem?_set_of_ne _ (fun h => hmj h.symm)]
    by_cases hmi : m = i
    · subst hmi
      rw [getElem?_set_of_eq _ (by have := (List.getElem?_eq_some_iff.mp hi).1; omega), hi]
    · rw [getElem?_set_of_ne _ (fun h => hmi h.symm), hrest m hmi hmj]

/-- Execution theorem for `sbCopyCmpClr rA rB rS1 rS2 rTmp` (preserving all registers). -/
theorem sbCopyCmpClr_exec {k : Nat} {rA rB rS1 rS2 rTmp : Fin k}
    (hAS1 : rA ≠ rS1) (hAT : rA ≠ rTmp) (hS1T : rS1 ≠ rTmp)
    (hBS1 : rB ≠ rS1) (hBS2 : rB ≠ rS2) (hBT : rB ≠ rTmp) (hS2T : rS2 ≠ rTmp)
    (h12 : rS1 ≠ rS2) {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (hinst : Installed (compileLStackBlock (sbCopyCmpClr rA rB rS1 rS2 rTmp)) p base exits)
    (regs : List Word) (hlen : regs.length = k)
    (hs1 : regs[rS1.val]'(rlt hlen rS1) = []) (hs2 : regs[rS2.val]'(rlt hlen rS2) = [])
    (htmp : regs[rTmp.val]'(rlt hlen rTmp) = []) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let la := (regs[rA.val]'(rlt hlen rA)).length
    let lb := (regs[rB.val]'(rlt hlen rB)).length
    let T := regsTotalLen regs + la + lb
    ∃ t ≤ (T + 2) * (175 * T + 280 * k + 430), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits (if la < lb then 0 else if la = lb then 1 else 2), stLeftTape regs M' R) := by
  dsimp only; let la := (regs[rA.val]'(rlt hlen rA)).length
  let lb := (regs[rB.val]'(rlt hlen rB)).length; let T := regsTotalLen regs + la + lb
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopy_exec hAS1 hAT hS1T (lstack_seq_left hinst) regs hlen htmp M hM R
  rw [hs1, List.append_nil] at s₁
  let regs₁ := regs.set rS1.val (regs[rA.val]'(rlt hlen rA)); have hlen₁ : regs₁.length = k := by simp [regs₁, hlen]
  have hT₁ : regsTotalLen regs₁ = regsTotalLen regs + la := by
    have hs := regsTotalLen_set_eq (rlt hlen rS1) (regs[rA.val]'(rlt hlen rA))
    rw [hs1] at hs; simp [regs₁, la] at hs ⊢; omega
  have htmp₁ : regs₁[rTmp.val]'(rlt hlen₁ rTmp) = [] := by rw [getElem_set_of_ne _ (fun h => hS1T (Fin.ext h)), htmp]
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ :=
    sbCopy_exec hBS2 hBT hS2T (lstack_seq_left hinst.seq_right) regs₁ hlen₁ htmp₁ M₁ hM₁ R
  have hgB₁ : regs₁[rB.val]'(rlt hlen₁ rB) = regs[rB.val]'(rlt hlen rB) :=
    getElem_set_of_ne regs (fun h => hBS1.symm (Fin.ext h)) _ (rlt hlen₁ rB)
  have hgS2₁ : regs₁[rS2.val]'(rlt hlen₁ rS2) = [] := by rw [getElem_set_of_ne _ (fun h => h12 (Fin.ext h)), hs2]
  rw [hgB₁, hgS2₁, List.append_nil] at s₂
  let regs₂ := regs₁.set rS2.val (regs[rB.val]'(rlt hlen rB)); have hlen₂ : regs₂.length = k := by simp [regs₂, hlen₁]
  have hT₂ : regsTotalLen regs₂ = T := by
    have hs := regsTotalLen_set_eq (rlt hlen₁ rS2) (regs[rB.val]'(rlt hlen rB))
    rw [hgS2₁] at hs; simp [regs₂, lb, hT₁, T] at hs ⊢; omega
  obtain ⟨hCmp, hc0, hc1, hc2⟩ := lstack_seq3_parts (by decide : 0 < 3) hinst.seq_right.seq_right
  obtain ⟨t₃, ht₃, regs₃, hlen₃, hT₃, hkeep, M₃, hM₃, s₃⟩ := sbCmpLen_exec h12 hCmp regs₂ hlen₂ M₂ hM₂ R
  rw [show regs₂[rS1.val]'(rlt hlen₂ rS1) = regs[rA.val]'(rlt hlen rA) by
    rw [getElem_set_of_ne _ (fun h => h12.symm (Fin.ext h)), getElem_set_of_eq _ _ (by simp [hlen])],
    getElem_set_of_eq _ _ (by simp [hlen₁])] at s₃ ht₃
  have hexp74 : (T + 2) * (74 * T + 98 * k + 153) =
      T * (74 * T + 98 * k + 153) + 2 * (74 * T + 98 * k + 153) := by ring
  have h1t : t₁ ≤ (T + 2) * (74 * T + 98 * k + 153) := by
    have h1m := Nat.mul_le_mul (by omega : la ≤ T)
      (by omega : 37 * (2 * regsTotalLen regs) + 98 * k + 153 ≤ 74 * T + 98 * k + 153)
    have : 8 * (2 * regsTotalLen regs) + 32 * k + 52 ≤ 2 * (74 * T + 98 * k + 153) := by dsimp only [T]; omega
    rw [hexp74]; exact le_trans ht₁ (Nat.add_le_add h1m this)
  have h2t : t₂ ≤ (T + 2) * (74 * T + 98 * k + 153) := by
    have h2m := Nat.mul_le_mul (by omega : lb ≤ T)
      (by rw [hT₁]; dsimp only [T]; omega : 37 * (2 * regsTotalLen regs₁) + 98 * k + 153 ≤ 74 * T + 98 * k + 153)
    have : 8 * (2 * regsTotalLen regs₁) + 32 * k + 52 ≤ 2 * (74 * T + 98 * k + 153) := by
      rw [hT₁]; dsimp only [T]; omega
    rw [hgB₁] at ht₂; rw [hexp74]; exact le_trans ht₂ (Nat.add_le_add h2m this)
  have h3t : t₃ ≤ (T + 2) * (15 * T + 44 * k + 70) := le_trans ht₃ (Nat.mul_le_mul
    (by have := min_le_left la lb; omega : min la lb + 2 ≤ T + 2)
    (by rw [hT₂] : 15 * regsTotalLen regs₂ + 44 * k + 70 ≤ 15 * T + 44 * k + 70))
  have clr_exec : ∀ (e : Fin 3) {bc},
      Installed (compileLStackBlock (.seq (sbClear rS1) (.seq (sbClear rS2) (.jump e)))) p bc exits →
      ∃ t₄, t₁ + (t₂ + (t₃ + t₄)) ≤ (T + 2) * (175 * T + 280 * k + 430) ∧ ∃ M' ≥ 2,
        Executes (step p) (bc, stLeftTape regs₃ M₃ R) t₄ (exits e, stLeftTape regs M' R) := fun e bc hC => by
    obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbClear_exec rS1 (lstack_seq_left hC) regs₃ hlen₃ M₃ hM₃ R
    obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ :=
      sbClear_exec rS2 (lstack_seq_left hC.seq_right) (regs₃.set rS1.val []) (by simp [hlen₃]) M₄ hM₄ R
    rw [list_eq_of_clear2 (ys := regs) (by simp [hlen₃, hlen])
      (by rw [List.getElem?_eq_getElem (rlt hlen rS1), hs1])
      (by rw [List.getElem?_eq_getElem (rlt hlen rS2), hs2]) fun m hm1 hm2 => by
        by_cases hmk : m < k
        · rw [hkeep ⟨m, hmk⟩ (fun h => hm1 (congrArg Fin.val h)) (fun h => hm2 (congrArg Fin.val h)),
            getElem?_set_of_ne _ (fun h => hm2 h.symm), getElem?_set_of_ne _ (fun h => hm1 h.symm)]
        · simp [hlen₃, hlen, hmk]] at s₅
    have hlen₃' : (regs₃.set rS1.val []).length = k := by simp [hlen₃]
    have hT₄ := regsTotalLen_set_le_of_le (rlt hlen₃ rS1) [] (d := 0) (by simp)
    have hle_s1 := regs_elem_le_total regs₃ (rlt hlen₃ rS1)
    have hle_s2 := regs_elem_le_total (regs₃.set rS1.val []) (rlt hlen₃' rS2)
    have h4m := Nat.mul_le_mul (by omega : (regs₃[rS1.val]'(rlt hlen₃ rS1)).length ≤ T)
      (by omega : 4 * regsTotalLen regs₃ + 16 * k + 27 ≤ 4 * T + 16 * k + 27)
    have h5m := Nat.mul_le_mul
      (by omega : (GetElem.getElem (regs₃.set rS1.val []) rS2.val (rlt hlen₃' rS2)).length ≤ T)
      (by omega : 4 * regsTotalLen (regs₃.set rS1.val []) + 16 * k + 27 ≤ 4 * T + 16 * k + 27)
    have hexp4 : (T + 2) * (4 * T + 16 * k + 27) = T * (4 * T + 16 * k + 27) + 2 * (4 * T + 16 * k + 27) := by ring
    have ha : (T + 2) * (74 * T + 98 * k + 153) + (T + 2) * (74 * T + 98 * k + 153) +
        (T + 2) * (15 * T + 44 * k + 70) + (T + 2) * (4 * T + 16 * k + 27) +
        (T + 2) * (4 * T + 16 * k + 27) ≤ (T + 2) * (175 * T + 280 * k + 430) := by
      simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have h4lin : t₄ + (t₅ + 1) ≤ (regs₃[rS1.val]'(rlt hlen₃ rS1)).length * (4 * regsTotalLen regs₃ + 16 * k + 27) +
        (GetElem.getElem (regs₃.set rS1.val []) rS2.val (rlt hlen₃' rS2)).length *
          (4 * regsTotalLen (regs₃.set rS1.val []) + 16 * k + 27) + 2 * (4 * T + 16 * k + 27) := by omega
    exact ⟨t₄ + (t₅ + 1), by linarith only [h1t, h2t, h3t, h4lin, h4m, h5m, hexp4, ha], M₅, hM₅,
      execComp s₄ (execComp s₅ (lstack_jump_exec e hC.seq_right.seq_right (stLeftTape regs M₅ R)))⟩
  dsimp only [la, lb] at s₃ ⊢
  by_cases hlt : regs[rA.val].length < regs[rB.val].length
  · have hc : (if regs[rA.val].length < regs[rB.val].length then (0 : Fin 3)
        else if regs[rA.val].length = regs[rB.val].length then 1 else 2) = 0 := by simp [hlt]
    obtain ⟨t₄, ht₄, M₅, hM₅, s₄⟩ := clr_exec 0 hc0; rw [hc] at s₃ ⊢; rw [exits3_zero] at s₃
    exact ⟨t₁ + (t₂ + (t₃ + t₄)), ht₄, M₅, hM₅, execComp s₁ (execComp s₂ (execComp s₃ s₄))⟩
  · by_cases heq : regs[rA.val].length = regs[rB.val].length
    · have hc : (if regs[rA.val].length < regs[rB.val].length then (0 : Fin 3)
          else if regs[rA.val].length = regs[rB.val].length then 1 else 2) = 1 := by simp [heq]
      obtain ⟨t₄, ht₄, M₅, hM₅, s₄⟩ := clr_exec 1 hc1; rw [hc] at s₃ ⊢; rw [exits3_one] at s₃
      exact ⟨t₁ + (t₂ + (t₃ + t₄)), ht₄, M₅, hM₅, execComp s₁ (execComp s₂ (execComp s₃ s₄))⟩
    · have hc : (if regs[rA.val].length < regs[rB.val].length then (0 : Fin 3)
          else if regs[rA.val].length = regs[rB.val].length then 1 else 2) = 2 := by simp [hlt, heq]
      obtain ⟨t₄, ht₄, M₅, hM₅, s₄⟩ := clr_exec 2 hc2; rw [hc] at s₃ ⊢; rw [exits3_two] at s₃
      exact ⟨t₁ + (t₂ + (t₃ + t₄)), ht₄, M₅, hM₅, execComp s₁ (execComp s₂ (execComp s₃ s₄))⟩

private theorem sbCopyCmpClr_exec_le {k : Nat} {rA rB rS1 rS2 rTmp : Fin k}
    (hAS1 : rA ≠ rS1) (hAT : rA ≠ rTmp) (hS1T : rS1 ≠ rTmp)
    (hBS1 : rB ≠ rS1) (hBS2 : rB ≠ rS2) (hBT : rB ≠ rTmp) (hS2T : rS2 ≠ rTmp)
    (h12 : rS1 ≠ rS2) {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (hinst : Installed (compileLStackBlock (sbCopyCmpClr rA rB rS1 rS2 rTmp)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (T la lb : Nat)
    (hleT : regsTotalLen regs + la + lb ≤ T)
    (ha : (regs[rA.val]'(rlt hlen rA)).length = la) (hb : (regs[rB.val]'(rlt hlen rB)).length = lb)
    (hs1 : regs[rS1.val]'(rlt hlen rS1) = []) (hs2 : regs[rS2.val]'(rlt hlen rS2) = [])
    (htmp : regs[rTmp.val]'(rlt hlen rTmp) = []) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ (T + 2) * (175 * T + 280 * k + 430), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits (if la < lb then 0 else if la = lb then 1 else 2), stLeftTape regs M' R) := by
  obtain ⟨t, ht, M', hM', s⟩ := sbCopyCmpClr_exec hAS1 hAT hS1T hBS1 hBS2 hBT hS2T h12 hinst
    regs hlen hs1 hs2 htmp M hM R
  rw [ha, hb] at s ht
  exact ⟨t, le_trans ht (Nat.mul_le_mul (by omega) (by omega)), M', hM', s⟩

private def remDoubles (k₀ p : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => if p < k₀ then remDoubles k₀ (2 * p) m + 1 else 0

private theorem remDoubles_le (k₀ p m : Nat) : remDoubles k₀ p m ≤ m := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => dsimp only [remDoubles]; split_ifs <;> have := ih (2 * p) <;> omega

private theorem remDoubles_le_sub (k₀ p m : Nat) (hp : 1 ≤ p) :
    remDoubles k₀ p m ≤ k₀ - p := by
  induction m generalizing p with
  | zero => simp [remDoubles]
  | succ m ih =>
      dsimp only [remDoubles]; split_ifs with h
      · have := ih (2 * p) (by omega); omega
      · omega

private theorem sbDoubleAndJump1_exec {k : Nat} {rP rTmp : Fin k} (hPT : rP ≠ rTmp)
    {p : Program} {bp e0 bloop : Nat}
    (hinst : Installed (compileLStackBlock
      (.seq (.seq (sbRevMove rP rTmp) (sbMulTo 2 rTmp rP)) (.jump 1))) p bp (exits2 e0 bloop))
    (regs : List Word) (hlen : regs.length = k) (pPow T : Nat) (hRp : regsTotalLen regs + pPow ≤ T)
    (hrP : regs[rP.val]'(rlt hlen rP) = List.replicate pPow true)
    (hrT : regs[rTmp.val]'(rlt hlen rTmp) = []) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ tc ≤ T * (83 * T + 222 * k + 347) + 12 * T + 48 * k + 78, ∃ Mc ≥ 2,
      Executes (step p) (bp, stLeftTape regs M R) (tc + 1)
        (bloop, stLeftTape (regs.set rP.val (List.replicate (2 * pPow) true)) Mc R) := by
  obtain ⟨tc, htc, Mc, hMc, sc⟩ := doubleUnaryStep_exec hPT (lstack_seq_left hinst) regs hlen pPow hrP hrT M hM R
  rw [exits1_app] at sc
  have sj := lstack_jump_exec (1 : Fin 2) hinst.seq_right
    (stLeftTape (regs.set rP.val (List.replicate (2 * pPow) true)) Mc R)
  rw [exits2_one] at sj
  have hmul := Nat.mul_le_mul (by omega : pPow ≤ T)
    (by omega : 83 * (regsTotalLen regs + pPow) + 222 * k + 347 ≤ 83 * T + 222 * k + 347)
  have h12 : 12 * (regsTotalLen regs + pPow) ≤ 12 * T := Nat.mul_le_mul_left 12 hRp
  exact ⟨tc, by linarith only [htc, hmul, h12], Mc, hMc, execComp sc sj⟩

private theorem sbPushJump_exec {k : Nat} (r : Fin k) (b : Bool) (j : Fin 2) {p : Program} {bp e0 e1 : Nat}
    (hinst : Installed (compileLStackBlock (.seq (.push r b) (.jump j))) p bp (exits2 e0 e1))
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ tc ≤ 5 * regsTotalLen regs + 10 * k + 15, ∃ Mc ≥ 2, Executes (step p) (bp, stLeftTape regs M R) (tc + 1)
      (exits2 e0 e1 j, stLeftTape (regs.set r.val (b :: regs[r.val]'(rlt hlen r))) Mc R) := by
  obtain ⟨tc, htc, Mc, hMc, sc⟩ := lstack_push_exec r b (lstack_seq_left hinst) regs hlen M hM R
  exact ⟨tc, htc, Mc, hMc, execComp sc (lstack_jump_exec j hinst.seq_right _)⟩

private theorem dbl_cmp_step_le {T k ta tb tc : Nat}
    (ha : ta ≤ 5 * T + 16 * k + 26) (hb : tb ≤ (T + 2) * (175 * T + 280 * k + 430))
    (hc : tc ≤ T * (83 * T + 222 * k + 347) + 12 * T + 48 * k + 78) :
    ta + (tb + (tc + 1)) ≤ 600 * T * T + 800 * T * k + 1500 * T + 700 * k + 1200 := by
  have hexp1 : (T + 2) * (175 * T + 280 * k + 430) =
      175 * (T * T) + 280 * (T * k) + 780 * T + 560 * k + 860 := by ring
  have hexp2 : T * (83 * T + 222 * k + 347) = 83 * (T * T) + 222 * (T * k) + 347 * T := by ring
  rw [show 600 * T * T = 600 * (T * T) from Nat.mul_assoc _ _ _,
    show 800 * T * k = 800 * (T * k) from Nat.mul_assoc _ _ _]
  linarith only [ha, hb, hc, hexp1, hexp2, Nat.zero_le (T * T), Nat.zero_le (T * k), Nat.zero_le T, Nat.zero_le k]

private theorem dbl_post_le {T k t0 t2 t3 : Nat} (h0 : t0 ≤ 5 * T + 10 * k + 15)
    (h2 : t2 ≤ T * (4 * T + 16 * k + 27) + 4 * T + 16 * k + 26)
    (h3 : t3 ≤ (T + 2) * (175 * T + 280 * k + 430)) :
    t0 + t2 + t3 ≤ 600 * T * T + 800 * T * k + 1500 * T + 700 * k + 1200 := by
  have hexp1 : (T + 2) * (175 * T + 280 * k + 430) =
      175 * (T * T) + 280 * (T * k) + 780 * T + 560 * k + 860 := by ring
  have hexp2 : T * (4 * T + 16 * k + 27) = 4 * (T * T) + 16 * (T * k) + 27 * T := by ring
  rw [show 600 * T * T = 600 * (T * T) from Nat.mul_assoc _ _ _,
    show 800 * T * k = 800 * (T * k) from Nat.mul_assoc _ _ _]
  linarith only [h0, h2, h3, hexp1, hexp2, Nat.zero_le (T * T), Nat.zero_le (T * k), Nat.zero_le T, Nat.zero_le k]

/-- Characterizes `k < 2 ^ m` cleanly in terms of `binLen k ≤ m` for `1 ≤ k`, `1 ≤ m`. -/
theorem lt_two_pow_iff_binLen_le {k m : Nat} (hk : 1 ≤ k) (_hm : 1 ≤ m) :
    k < 2 ^ m ↔ binLen k ≤ m := by
  have hne : k ≠ 0 := by omega
  have hlog_eq : binLen k = Nat.log2 k + 1 := by simp only [binLen, hne, ↓reduceIte]
  rw [hlog_eq]; constructor
  · intro hlt; have hself : 2 ^ Nat.log2 k ≤ k := Nat.log2_self_le hne
    have : 2 ^ Nat.log2 k < 2 ^ m := lt_of_le_of_lt hself hlt
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
  · intro hle; exact lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hle)

private def sbPopN {k : Nat} : Nat → Fin k → LStackBlock k 2
  | 0, _ => .jump 1
  | m + 1, r => sbSeq2 (by decide : 0 < 2) (.seq3 (.pop r) (.jump 0) (.jump 1) (.jump 1))
      (.jump 0) (sbPopN m r)

private theorem sbPopN_exec {k : Nat} (m : Nat) (r : Fin k) {p : Program} {base : Nat}
    {exits : Fin 2 → Nat} (hinst : Installed (compileLStackBlock (sbPopN m r)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(rlt hlen r); let T := regsTotalLen regs
    ∃ t ≤ (m + 1) * (5 * T + 16 * k + 27), ∃ M' ≥ 2,
      (w.length < m → Executes (step p) (base, stLeftTape regs M R) t (exits 0, stLeftTape (regs.set r.val []) M' R)) ∧
      (m ≤ w.length → Executes (step p) (base, stLeftTape regs M R) t
        (exits 1, stLeftTape (regs.set r.val (w.drop m)) M' R)) := by
  induction m generalizing base regs M with
  | zero =>
      refine ⟨1, by simp, M, hM, fun h => by omega, fun _ => ?_⟩
      simpa [regs_set_noop_of_eq (rlt hlen r) rfl] using lstack_jump_exec (1 : Fin 2) hinst (stLeftTape regs M R)
  | succ m ih =>
      obtain ⟨hP1, h0, h1⟩ := lstack_seq2_parts (by decide : 0 < 2) hinst
      cases hw : regs[r.val]'(rlt hlen r) with
      | nil =>
          obtain ⟨ta, hta, _, Ma, hMa, j0, sa⟩ := lstack_seq3_pop_nil (by decide : 0 < 2) r _ _ _
            hP1 regs hlen hw M hM R
          have hmul : 5 * regsTotalLen regs + 16 * k + 27 ≤
              (m + 1 + 1) * (5 * regsTotalLen regs + 16 * k + 27) := Nat.le_mul_of_pos_left _ (by omega)
          refine ⟨ta + 2, by omega, Ma, hMa, fun _ => ?_, fun hm => by simp at hm⟩
          simpa [regs_set_noop_of_eq (rlt hlen r) hw] using execComp sa (execComp
            (lstack_jump_exec (0 : Fin 2) j0 (stLeftTape regs Ma R))
            (lstack_jump_exec (0 : Fin 2) h0 (stLeftTape regs Ma R)))
      | cons b ws =>
          obtain ⟨ta, hta, _, Ma, hMa, hj1, sa⟩ := lstack_seq3_pop_cons_same (by decide : 0 < 2) r
            (.jump 0) (.jump 1) hP1 regs hlen b ws hw M hM R
          have sj := lstack_jump_exec (1 : Fin 2) hj1 (stLeftTape (regs.set r.val ws) Ma R)
          have hTs := regsTotalLen_set_le_of_le (rlt hlen r) ws (d := 0) (by rw [hw]; simp)
          obtain ⟨tb, htb, Mb, hMb, hlt, hge⟩ := ih h1 (regs.set r.val ws) (by simp [hlen]) Ma hMa
          rw [getElem_set_of_eq _ _ (by simp [hlen]), List.set_set] at hlt hge
          have hmul := Nat.mul_le_mul_left (m + 1) (by omega :
            5 * regsTotalLen (regs.set r.val ws) + 16 * k + 27 ≤ 5 * regsTotalLen regs + 16 * k + 27)
          refine ⟨ta + (1 + tb), by simp only [Nat.add_mul, Nat.one_mul] at *; omega, Mb, hMb,
            fun h => execComp sa (execComp sj (hlt (by simp at h; omega))),
            fun h => by simpa [hw] using execComp sa (execComp sj (hge (by simp at h; omega)))⟩

/-- Drains register `r` and adds `|regs[r]| / m` unary `true` bits onto `dst` (`0 < m`, `r ≠ dst`). -/
def sbDivConst {k : Nat} (m : Nat) (r dst : Fin k) : LStackBlock k 1 :=
  .loop (sbSeq2 (by decide : 0 < 2) (sbPopN m r) (.jump 0) (.seq (.push dst true) (.jump 1)))

/-- Execution theorem for `sbDivConst m r dst` (`0 < m`, `r ≠ dst`). -/
theorem sbDivConst_exec {k : Nat} (m : Nat) (hm : 0 < m) {r dst : Fin k} (hne : r ≠ dst)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbDivConst m r dst)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(rlt hlen r); let T := regsTotalLen regs
    ∃ t ≤ (w.length / m + 1) * ((m + 2) * (5 * T + 16 * k + 27)), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape ((regs.set r.val []).set dst.val
          (List.replicate (w.length / m) true ++ regs[dst.val]'(rlt hlen dst))) M' R) := by
  dsimp only; let w0 := regs[r.val]'(rlt hlen r); let d0 := regs[dst.val]'(rlt hlen dst)
  let T := regsTotalLen regs; have hneVal : r.val ≠ dst.val := fun h => hne (Fin.ext h)
  let sCost := (m + 2) * (5 * T + 16 * k + 27)
  have hT_ok : ∀ cur acc, acc + cur.length ≤ w0.length →
      regsTotalLen ((regs.set r.val cur).set dst.val (List.replicate acc true ++ d0)) ≤ T := fun cur acc hle => by
    have hs1 := regsTotalLen_set_eq (rlt hlen r) cur
    have hs2 := regsTotalLen_set_eq (by simp [hlen] : dst.val < (regs.set r.val cur).length)
      (List.replicate acc true ++ d0)
    rw [getElem_set_of_ne _ hneVal] at hs2
    simp only [List.length_append, List.length_replicate] at hs2; dsimp only [w0, d0, T] at *; omega
  let inv : Nat → TapeData → Prop := fun n td => ∃ cur acc Mj,
    td = stLeftTape ((regs.set r.val cur).set dst.val (List.replicate acc true ++ d0)) Mj R ∧
      2 ≤ Mj ∧ cur.length / m = n ∧ acc + cur.length / m = w0.length / m ∧ acc + cur.length ≤ w0.length
  let post : TapeData → Prop := fun td => ∃ Mj, 2 ≤ Mj ∧
    td = stLeftTape ((regs.set r.val []).set dst.val (List.replicate (w0.length / m) true ++ d0)) Mj R
  obtain ⟨t, ht, _, he, M', hM', rfl⟩ := lstack_loop_exec _ hinst inv post (fun n => n * sCost + sCost)
    (fun n td hL ⟨cur, acc, Mj, htd, hMj, hdiv, hacc, hle⟩ => by
      subst td
      have hm_le : m ≤ cur.length := by by_contra hlt; rw [Nat.div_eq_of_lt (by omega)] at hdiv; omega
      have hTj := hT_ok cur acc hle; obtain ⟨hP, _, hPJ⟩ := lstack_seq2_parts (by decide : 0 < 2) hL
      obtain ⟨ta, hta, Ma, hMa, _, hge⟩ := sbPopN_exec m r hP
        ((regs.set r.val cur).set dst.val (List.replicate acc true ++ d0)) (by simp [hlen]) Mj hMj R
      have sa := hge (by rw [set2_get0 hneVal _ _ (by simp [hlen])]; exact hm_le)
      rw [set2_get0 hneVal _ _ (by simp [hlen]), set_set_set_comm _ hneVal] at sa
      have hT_sub := hT_ok (cur.drop m) acc (by simp; omega)
      obtain ⟨tb, htb, Mb, hMb, sb⟩ := lstack_push_exec dst true (lstack_seq_left hPJ)
        ((regs.set r.val (cur.drop m)).set dst.val (List.replicate acc true ++ d0)) (by simp [hlen]) Ma hMa R
      rw [set2_get1 _ _ (by simp [hlen]), List.set_set, ← List.cons_append, ← List.replicate_succ] at sb
      have sj := lstack_jump_exec (1 : Fin 2) hPJ.seq_right
        (stLeftTape ((regs.set r.val (cur.drop m)).set dst.val (List.replicate (acc + 1) true ++ d0)) Mb R)
      rw [exits2_one] at sj
      have hdiv' : (cur.drop m).length / m = n := by
        rw [List.length_drop, show (cur.length - m) = cur.length - m * 1 by omega,
          Nat.sub_mul_div cur.length m 1]
        omega
      have ht1' : ta + (tb + 1) ≤ sCost := by
        dsimp only [sCost]
        have hta_le : ta ≤ (m + 1) * (5 * T + 16 * k + 27) := le_trans hta (Nat.mul_le_mul_left _ (by omega))
        rw [show m + 2 = (m + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
      refine ⟨ta + (tb + 1), by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]; exact ht1', _,
        execComp sa (execComp sb sj), ⟨cur.drop m, acc + 1, Mb, rfl, hMb, hdiv', by omega, by simp; omega⟩,
        by rw [Nat.add_mul, Nat.one_mul]; omega⟩)
    (fun td hL ⟨cur, acc, Mj, htd, hMj, hdiv, hacc, hle⟩ => by
      subst td
      have hlt : cur.length < m := by by_contra hge; have := Nat.div_pos (by omega : m ≤ cur.length) hm; omega
      have hTj := hT_ok cur acc hle; obtain ⟨hP, h0, _⟩ := lstack_seq2_parts (by decide : 0 < 2) hL
      obtain ⟨ta, hta, Ma, hMa, hlt_exec, _⟩ := sbPopN_exec m r hP
        ((regs.set r.val cur).set dst.val (List.replicate acc true ++ d0)) (by simp [hlen]) Mj hMj R
      have sa := hlt_exec (by rw [set2_get0 hneVal _ _ (by simp [hlen])]; exact hlt)
      rw [set_set_set_comm _ hneVal] at sa
      have sj := lstack_jump_exec (0 : Fin 2) h0
        (stLeftTape ((regs.set r.val []).set dst.val (List.replicate acc true ++ d0)) Ma R)
      rw [exits2_zero] at sj
      have hmul : (m + 1) * (5 * regsTotalLen ((regs.set r.val cur).set dst.val
          (List.replicate acc true ++ d0)) + 16 * k + 27) ≤ (m + 1) * (5 * T + 16 * k + 27) :=
        Nat.mul_le_mul_left _ (by omega)
      have hstep : ta + 1 ≤ sCost := by
        dsimp only [sCost]; rw [show m + 2 = (m + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
      exact ⟨ta + 1, by rw [Nat.zero_mul, Nat.zero_add]; exact hstep, _, execComp sa sj, Ma, hMa,
        by rw [show acc = w0.length / m by omega]⟩)
    (w0.length / m) (stLeftTape regs M R)
    ⟨w0, 0, M, by rw [List.replicate_zero, List.nil_append, regs_set_noop_of_eq (by simp [hlen])
      (by rw [getElem_set_of_ne _ hneVal]), regs_set_noop_of_eq (rlt hlen r) rfl],
      hM, rfl, Nat.zero_add _, Nat.le_of_eq (Nat.zero_add _)⟩
  exact ⟨t, by dsimp only [w0, sCost] at ht; rw [Nat.add_mul, Nat.one_mul]; exact ht, M', hM', he⟩

private theorem pow2_binLen_match (c t : Nat) (ht1 : t = 0 ∨ 2 ^ (t - 1) < c) (hge : c ≤ 2 ^ t) :
    (if 2 ^ t = c then t + 1 else if c = 0 then 1 else t) = binLen c := by
  by_cases hc : c = 0
  · subst hc; have ht0 : t = 0 := by rcases ht1 with rfl | h; rfl; simp at h
    subst ht0; decide
  · by_cases heq : 2 ^ t = c
    · rw [← heq]; simp only [↓reduceIte, binLen, Nat.ne_of_gt (Nat.two_pow_pos t), Nat.log2_two_pow]
    · simp only [heq, ↓reduceIte, hc, binLen]
      rcases ht1 with rfl | hlt
      · simp at hge; omega
      · have hle_log : t - 1 < Nat.log2 c + 1 := by
          have hlt2 : c < 2 ^ binLen c := lt_two_pow_binLen c
          simp only [binLen, hc, ↓reduceIte] at hlt2
          by_contra hcon
          have h2 : 2 ^ (Nat.log2 c + 1) ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hlog_le : Nat.log2 c < t := by
          by_contra hcon
          have h2 : 2 ^ t ≤ 2 ^ Nat.log2 c := Nat.pow_le_pow_right (by decide) (by omega)
          have := Nat.log2_self_le hc; omega
        omega

/-- Computes unary `binLen |regs[rC]|` into empty `rOut` preserving `rC` (`6` distinct regs). -/
def sbBinLen {k : Nat} (rC rOut rP rS1 rS2 rTmp : Fin k) : LStackBlock k 1 :=
  let dbl : LStackBlock k 1 := .seq (sbRevMove rP rTmp) (sbMulTo 2 rTmp rP)
  let body : LStackBlock k 2 :=
    .seq3 (sbCopyCmpClr rP rC rS1 rS2 rTmp)
      (.seq (.push rOut true) (.seq dbl (.jump 1)))
      (.seq (.push rOut true) (.jump 0))
      (.jump 0)
  .seq (.push rP true) (.seq (.loop body)
    (.seq (sbClear rP) (.seq3 (.pop rOut) (.push rOut true) (.push rOut true) (.push rOut true))))

/-- Execution theorem for `sbBinLen`: writes unary `binLen |regs[rC]|` into `rOut` while
preserving `rC` and all other registers. -/
theorem sbBinLen_exec {k : Nat} {rC rOut rP rS1 rS2 rTmp : Fin k}
    (hCO : rC ≠ rOut) (hCP : rC ≠ rP) (hCS1 : rC ≠ rS1) (hCS2 : rC ≠ rS2) (hCT : rC ≠ rTmp)
    (hOP : rOut ≠ rP) (hOS1 : rOut ≠ rS1) (hOS2 : rOut ≠ rS2) (hOT : rOut ≠ rTmp)
    (hPS1 : rP ≠ rS1) (hPS2 : rP ≠ rS2) (hPT : rP ≠ rTmp)
    (h12 : rS1 ≠ rS2) (h1T : rS1 ≠ rTmp) (h2T : rS2 ≠ rTmp)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbBinLen rC rOut rP rS1 rS2 rTmp)) p base exits)
    (regs : List Word) (hlen : regs.length = k)
    (ho : regs[rOut.val]'(rlt hlen rOut) = []) (hp : regs[rP.val]'(rlt hlen rP) = [])
    (hr1 : regs[rS1.val]'(rlt hlen rS1) = []) (hr2 : regs[rS2.val]'(rlt hlen rS2) = [])
    (hrT : regs[rTmp.val]'(rlt hlen rTmp) = []) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let c := (regs[rC.val]'(rlt hlen rC)).length; let T := regsTotalLen regs + 6 * c + 5
    ∃ t ≤ (c + 2) * (600 * T * T + 800 * T * k + 1500 * T + 700 * k + 1200), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set rOut.val (List.replicate (binLen c) true)) M' R) := by
  dsimp only; let c0 := (regs[rC.val]'(rlt hlen rC)).length; let T := regsTotalLen regs + 6 * c0 + 5
  obtain ⟨t₀, ht₀, M₀, hM₀, s₀⟩ := lstack_push_exec rP true (lstack_seq_left hinst) regs hlen M hM R
  rw [hp] at s₀
  let setOP (ov pv : Nat) := (regs.set rOut.val (List.replicate ov true)).set rP.val (List.replicate pv true)
  have hneOP : rOut.val ≠ rP.val := fun h => hOP (Fin.ext h)
  have hT_op : ∀ ov pv, ov ≤ c0 + 1 → pv ≤ 2 * c0 + 1 → regsTotalLen (setOP ov pv) + pv + c0 ≤ T := fun ov pv _ _ => by
    have hs := regsTotalLen_set2_eq hneOP (rlt hlen rOut) (rlt hlen rP)
      (List.replicate ov true) (List.replicate pv true)
    rw [ho, hp] at hs; simp only [List.length_nil, List.length_replicate] at hs; dsimp only [setOP, T] at *; omega
  have hgC : ∀ ov pv, GetElem.getElem (setOP ov pv) rC.val (by simp [setOP, hlen]) = regs[rC.val]'(rlt hlen rC) :=
    fun _ _ => by
      rw [getElem_set_of_ne _ (fun h => hCP.symm (Fin.ext h)), getElem_set_of_ne _ (fun h => hCO.symm (Fin.ext h))]
  have hgS1 : ∀ ov pv, GetElem.getElem (setOP ov pv) rS1.val (by simp [setOP, hlen]) = [] := fun _ _ => by
    rw [getElem_set_of_ne _ (fun h => hPS1 (Fin.ext h)), getElem_set_of_ne _ (fun h => hOS1 (Fin.ext h)), hr1]
  have hgS2 : ∀ ov pv, GetElem.getElem (setOP ov pv) rS2.val (by simp [setOP, hlen]) = [] := fun _ _ => by
    rw [getElem_set_of_ne _ (fun h => hPS2 (Fin.ext h)), getElem_set_of_ne _ (fun h => hOS2 (Fin.ext h)), hr2]
  have hgT : ∀ ov pv, GetElem.getElem (setOP ov pv) rTmp.val (by simp [setOP, hlen]) = [] := fun _ _ => by
    rw [getElem_set_of_ne _ (fun h => hPT (Fin.ext h)), getElem_set_of_ne _ (fun h => hOT (Fin.ext h)), hrT]
  have hgP : ∀ ov pv, GetElem.getElem (setOP ov pv) rP.val (by simp [setOP, hlen]) = List.replicate pv true :=
    fun _ _ => set2_get1 _ _ (by simp [hlen])
  have hgO : ∀ ov pv, GetElem.getElem (setOP ov pv) rOut.val (by simp [setOP, hlen]) = List.replicate ov true :=
    fun _ _ => set2_get0 (xs := regs) hneOP _ _ (by simp [hlen])
  let sCost := 600 * T * T + 800 * T * k + 1500 * T + 700 * k + 1200
  let inv : Nat → TapeData → Prop := fun n td => ∃ tPow Mj, td = stLeftTape (setOP tPow (2 ^ tPow)) Mj R ∧
    2 ≤ Mj ∧ (tPow = 0 ∨ 2 ^ (tPow - 1) < c0) ∧ tPow ≤ c0 ∧ 2 ^ tPow ≤ 2 * c0 + 1 ∧
    remDoubles c0 (2 ^ tPow) (c0 + 1 - tPow) = n
  let post : TapeData → Prop := fun td => ∃ ov pv Mj, td = stLeftTape (setOP ov pv) Mj R ∧ 2 ≤ Mj ∧
    ov = (if c0 = 0 then 0 else binLen c0) ∧ pv ≤ 2 * c0 + 1
  obtain ⟨t₁, ht₁, _, he₁, ov, pv, M₁, rfl, hM₁, hov, hpv⟩ :=
    lstack_loop_exec _ (lstack_seq_left hinst.seq_right) inv post (fun n => n * sCost + sCost)
      (fun n td hLp ⟨tPow, Mj, _, hMj, _, _, hp2, hrd⟩ => by
        subst td; have hlt_c : 2 ^ tPow < c0 := by
          rcases hrem : c0 + 1 - tPow with _ | m'; omega
          rw [hrem] at hrd; dsimp only [remDoubles] at hrd; split_ifs at hrd with h; exact h
        have hTop := hT_op tPow (2 ^ tPow) (by omega) hp2
        obtain ⟨hC, hLt, _, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hLp
        obtain ⟨ta, hta, Ma, hMa, sa⟩ := sbCopyCmpClr_exec_le hPS1 hPT h1T hCS1 hCS2 hCT h2T h12 hC
          (setOP tPow (2 ^ tPow)) (by simp [setOP, hlen]) T (2 ^ tPow) c0 (by dsimp only [c0] at *; omega)
          (by rw [hgP, List.length_replicate]) (by rw [hgC]) (hgS1 _ _) (hgS2 _ _) (hgT _ _) Mj hMj R
        simp only [hlt_c, ↓reduceIte] at sa
        obtain ⟨tb, htb, Mb, hMb, sb⟩ :=
          lstack_push_exec rOut true (lstack_seq_left hLt) (setOP tPow (2 ^ tPow)) (by simp [setOP, hlen]) Ma hMa R
        rw [hgO, show true :: List.replicate tPow true = List.replicate (tPow + 1) true by rfl,
          show (setOP tPow (2 ^ tPow)).set rOut.val (List.replicate (tPow + 1) true) = setOP (tPow + 1) (2 ^ tPow) by
            dsimp only [setOP]; rw [set_set_set_comm _ hneOP]] at sb
        have _ := hT_op (tPow + 1) (2 ^ tPow) (by omega) hp2
        obtain ⟨tc, htc, Mc, hMc, scj⟩ := sbDoubleAndJump1_exec hPT hLt.seq_right (setOP (tPow + 1) (2 ^ tPow))
          (by simp [setOP, hlen]) (2 ^ tPow) T (by dsimp only [c0] at *; omega) (hgP _ _) (hgT _ _) Mb hMb R
        rw [show (setOP (tPow + 1) (2 ^ tPow)).set rP.val (List.replicate (2 * 2 ^ tPow) true) =
            setOP (tPow + 1) (2 ^ (tPow + 1)) by
          dsimp only [setOP]; rw [List.set_set, Nat.mul_comm, ← Nat.pow_succ]] at scj
        have hrd' : remDoubles c0 (2 ^ (tPow + 1)) (c0 + 1 - (tPow + 1)) = n := by
          rcases hrem : c0 + 1 - tPow with _ | m'; omega
          rw [hrem] at hrd; dsimp only [remDoubles] at hrd; simp only [hlt_c, ↓reduceIte] at hrd
          rw [show c0 + 1 - (tPow + 1) = m' by omega,
            show 2 ^ (tPow + 1) = 2 * 2 ^ tPow by rw [Nat.pow_succ, Nat.mul_comm]]; exact Nat.succ.inj hrd
        have htb' : tb ≤ 5 * T + 16 * k + 26 := by
          have h1 : 5 * regsTotalLen (setOP tPow (2 ^ tPow)) ≤ 5 * T :=
            Nat.mul_le_mul_left 5 (by have := Nat.zero_le (2 ^ tPow); dsimp only [c0] at *; omega)
          linarith only [htb, h1, Nat.zero_le k]
        have hsum_step := dbl_cmp_step_le htb' hta htc
        refine ⟨ta + (tb + (tc + 1)),
          by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left, Nat.add_left_comm]; exact hsum_step,
          _, execComp sa (execComp sb scj), ⟨tPow + 1, Mc, rfl, hMc, Or.inr (by simpa using hlt_c),
            by have := Nat.lt_two_pow_self (n := tPow); omega, by rw [Nat.pow_succ]; omega, hrd'⟩,
          Nat.add_le_add_right (Nat.mul_le_mul_right sCost (Nat.le_succ n)) sCost⟩)
      (fun td hLp ⟨tPow, Mj, _, hMj, htm1, _, hp2, hrd⟩ => by
        subst td; have hge_c : c0 ≤ 2 ^ tPow := by
          rcases hrem : c0 + 1 - tPow with _ | m'; omega
          rw [hrem] at hrd; dsimp only [remDoubles] at hrd; split_ifs at hrd with h; exact Nat.le_of_not_lt h
        have hTop := hT_op tPow (2 ^ tPow) (by omega) hp2
        obtain ⟨hC, _, hEq, hGt⟩ := lstack_seq3_parts (by decide : 0 < 2) hLp
        obtain ⟨ta, hta, Ma, hMa, sa⟩ := sbCopyCmpClr_exec_le hPS1 hPT h1T hCS1 hCS2 hCT h2T h12 hC
          (setOP tPow (2 ^ tPow)) (by simp [setOP, hlen]) T (2 ^ tPow) c0 (by dsimp only [c0] at *; omega)
          (by rw [hgP, List.length_replicate]) (by rw [hgC]) (hgS1 _ _) (hgS2 _ _) (hgT _ _) Mj hMj R
        simp only [show ¬ 2 ^ tPow < c0 by omega, ↓reduceIte] at sa
        have hmtch := pow2_binLen_match c0 tPow htm1 hge_c; have _ : 1 ≤ 2 ^ tPow := Nat.one_le_two_pow
        by_cases heq : 2 ^ tPow = c0
        · simp only [show (2 ^ tPow = c0) ↔ True from iff_true_intro heq, ↓reduceIte, exits3_one] at sa hmtch
          obtain ⟨tb, htb, Mb, hMb, sbj⟩ := sbPushJump_exec rOut true 0 hEq (setOP tPow (2 ^ tPow))
            (by simp [setOP, hlen]) Ma hMa R
          rw [exits2_zero, hgO, show true :: List.replicate tPow true = List.replicate (tPow + 1) true by rfl,
            show (setOP tPow (2 ^ tPow)).set rOut.val (List.replicate (tPow + 1) true) =
              setOP (tPow + 1) (2 ^ tPow) by dsimp only [setOP]; rw [set_set_set_comm _ hneOP]] at sbj
          have htb' : tb ≤ 5 * T + 16 * k + 26 := by
            have h1 : 5 * regsTotalLen (setOP tPow (2 ^ tPow)) ≤ 5 * T :=
              Nat.mul_le_mul_left 5 (by dsimp only [c0] at *; omega)
            linarith only [htb, h1, Nat.zero_le k]
          have := dbl_cmp_step_le (tc := 0) htb' hta (Nat.zero_le _)
          exact ⟨ta + (tb + 1), by rw [Nat.zero_mul, Nat.zero_add]; omega, _, execComp sa sbj,
            tPow + 1, 2 ^ tPow, Mb, rfl, hMb, by simp only [show ¬ c0 = 0 by omega, ↓reduceIte]; exact hmtch, hp2⟩
        · simp only [show (2 ^ tPow = c0) ↔ False from iff_false_intro heq, ↓reduceIte, exits3_two] at sa hmtch
          have sj := lstack_jump_exec (0 : Fin 2) hGt (stLeftTape (setOP tPow (2 ^ tPow)) Ma R); rw [exits2_zero] at sj
          have := dbl_cmp_step_le (ta := 0) (tc := 0) (Nat.zero_le _) hta (Nat.zero_le _)
          exact ⟨ta + 1, by rw [Nat.zero_mul, Nat.zero_add]; omega, _, execComp sa sj,
            tPow, 2 ^ tPow, Ma, rfl, hMa,
            by by_cases hc0 : c0 = 0
               · rw [hc0] at htm1; simp only [hc0, ↓reduceIte]; rcases htm1 with rfl | h; rfl; simp at h
               · simp only [hc0, ↓reduceIte] at hmtch ⊢; exact hmtch, hp2⟩)
      (remDoubles c0 1 (c0 + 1)) (stLeftTape (setOP 0 1) M₀ R)
      ⟨0, M₀, by simp only [Nat.pow_zero], hM₀, Or.inl rfl, Nat.zero_le _, by omega, rfl⟩
  rw [show setOP 0 1 = regs.set rP.val [true] by
    dsimp only [setOP]; rw [List.replicate_zero, List.replicate_one, regs_set_noop_of_eq (rlt hlen rOut) ho]] at he₁
  rw [exits1_app] at s₀ he₁
  have hbin_le : ∀ v ≠ 0, binLen v ≤ v := fun v hv => by
    have := Nat.lt_two_pow_self (n := Nat.log2 v); have := Nat.log2_self_le hv
    simp only [binLen, hv, ↓reduceIte]; omega
  have hov_le : ov ≤ c0 + 1 := by
    subst ov; split_ifs with hc0 <;> [exact Nat.zero_le _; exact Nat.le_trans (hbin_le c0 hc0) (Nat.le_succ _)]
  have _ := hT_op ov pv hov_le hpv
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbClear_exec rP (lstack_seq_left hinst.seq_right.seq_right)
    (setOP ov pv) (by simp [setOP, hlen]) M₁ hM₁ R
  rw [set2_get1 _ _ (by simp [hlen]), List.length_replicate] at ht₂
  rw [show (setOP ov pv).set rP.val [] = regs.set rOut.val (List.replicate ov true) by
    dsimp only [setOP]; rw [List.set_set,
      regs_set_noop_of_eq (by simp [hlen]) (by rw [getElem_set_of_ne _ hneOP, hp])]] at s₂
  rw [exits1_app] at s₂
  have hPop := hinst.seq_right.seq_right.seq_right
  have hle_rem := Nat.le_trans (remDoubles_le_sub c0 1 (c0 + 1) (by decide)) (Nat.sub_le c0 1)
  have hT_init : regsTotalLen regs ≤ T := by dsimp only [T]; omega
  have ht2' : t₂ ≤ T * (4 * T + 16 * k + 27) + 4 * T + 16 * k + 26 := by
    have := Nat.mul_le_mul (by dsimp only [T]; omega : pv ≤ T)
      (by omega : 4 * regsTotalLen (setOP ov pv) + 16 * k + 27 ≤ 4 * T + 16 * k + 27); omega
  have finishPop : ∀ t₃ t₄, t₃ ≤ 4 * T + 16 * k + 25 → t₄ ≤ 5 * T + 10 * k + 15 →
      t₀ + (t₁ + (t₂ + (t₃ + t₄))) ≤ (c0 + 2) * sCost := fun t₃ t₄ ht₃ ht₄ => by
    have hrest := dbl_post_le (t0 := t₀) (t3 := t₃ + t₄) (by dsimp only [T]; omega) ht2' (by
      rw [Nat.add_mul]; have := Nat.zero_le (T * (175 * T + 280 * k + 430)); omega)
    change t₀ + t₂ + (t₃ + t₄) ≤ sCost at hrest
    have h1 := Nat.mul_le_mul_right sCost hle_rem; rw [show (c0 + 2) * sCost = c0 * sCost + sCost + sCost by ring]
    omega
  rcases h_ov : ov with _ | m
  · have hc0 : c0 = 0 := by
      rw [h_ov] at hov; split_ifs at hov with h; exact h
      have : 1 ≤ binLen c0 := by simp [binLen, h]
      omega
    simp only [h_ov, List.replicate_zero] at he₁ s₂
    obtain ⟨t₃, _, _, M₃, hM₃, hPsh, s₃⟩ := lstack_seq3_pop_nil (by decide : 0 < 1) rOut _ _ _ hPop
      (regs.set rOut.val []) (by simp [hlen]) (getElem_set_of_eq regs [] (by simp [hlen])) M₂ hM₂ R
    obtain ⟨t₄, _, M₄, hM₄, s₄⟩ := lstack_push_exec rOut true hPsh (regs.set rOut.val []) (by simp [hlen]) M₃ hM₃ R
    rw [getElem_set_of_eq regs [] (by simp [hlen]), List.set_set,
      show [true] = List.replicate (binLen (regs[rC.val]'(rlt hlen rC)).length) true by
        dsimp only [c0] at hc0; rw [hc0]; rfl] at s₄
    have hT_nil : regsTotalLen (regs.set rOut.val []) ≤ T := by
      rw [regs_set_noop_of_eq (rlt hlen rOut) ho]; exact hT_init
    exact ⟨t₀ + (t₁ + (t₂ + (t₃ + t₄))), finishPop t₃ t₄ (by omega) (by omega), M₄, hM₄,
      execComp s₀ (execComp he₁ (execComp s₂ (execComp s₃ s₄)))⟩
  · have hc0 : c0 ≠ 0 := by intro h; rw [h] at hov; simp at hov; omega
    have hm_eq : m + 1 = binLen c0 := by rw [← h_ov, hov]; simp [hc0]
    have hT_repl : ∀ ov' ≤ binLen c0,
        regsTotalLen (regs.set rOut.val (List.replicate ov' true)) ≤ T := fun ov' hov' => by
      have hs := regsTotalLen_set_eq (rlt hlen rOut) (List.replicate ov' true); rw [ho] at hs
      have := hbin_le c0 hc0; simp only [List.length_nil, List.length_replicate] at hs; dsimp only [T]; omega
    have hrOut_eq : GetElem.getElem (regs.set rOut.val (List.replicate ov true)) rOut.val (by simp [hlen]) =
        true :: List.replicate m true := by rw [getElem_set_of_eq regs _ (by simp [hlen]), h_ov, ← List.replicate_succ]
    obtain ⟨t₃, _, _, M₃, hM₃, hPsh, s₃⟩ := lstack_seq3_pop_cons_same (by decide : 0 < 1) rOut (.push rOut true)
      (.push rOut true) hPop (regs.set rOut.val (List.replicate ov true)) (by simp [hlen]) true
      (List.replicate m true) hrOut_eq M₂ hM₂ R
    rw [List.set_set] at s₃; have _ := hT_repl m (by omega)
    obtain ⟨t₄, _, M₄, hM₄, s₄⟩ := lstack_push_exec rOut true hPsh
      (regs.set rOut.val (List.replicate m true)) (by simp [hlen]) M₃ hM₃ R
    rw [getElem_set_of_eq regs _ (by simp [hlen]), List.set_set, ← List.replicate_succ, hm_eq] at s₄
    have _ := hT_repl ov (by omega)
    exact ⟨t₀ + (t₁ + (t₂ + (t₃ + t₄))), finishPop t₃ t₄ (by omega) (by omega), M₄, hM₄,
      execComp s₀ (execComp he₁ (execComp s₂ (execComp s₃ s₄)))⟩

/-- Reads at most `W` (`|regs[rW]|`) bits from right tape `R = y.map some` onto `rY` (`y.reverse`),
exiting `0` with `R = []` if `y.length ≤ W` and exiting `1` if `W < y.length`. -/
def sbBoundedReadInput {k : Nat} (rW rY rTmp : Fin k) : LStackBlock k 2 :=
  let popR := LStackBlock.seq3 (.popInput rY) (.jump 0) (.jump 1) (.jump 1)
  .seq (.loop (.seq3 (.pop rW) (.jump 0) popR popR))
    (.seq3 (.popInput rTmp) (.jump 0) (.jump 1) (.jump 1))

/-- Execution theorem for `sbBoundedReadInput rW rY rTmp` (`rW, rY, rTmp` pairwise distinct). -/
theorem sbBoundedReadInput_exec {k : Nat} {rW rY rTmp : Fin k} (hWY : rW ≠ rY) (hWT : rW ≠ rTmp) (hYT : rY ≠ rTmp)
    {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed (compileLStackBlock (sbBoundedReadInput rW rY rTmp)) p base exits)
    (regs : List Word) (hlen : regs.length = k)
    (hy0 : regs[rY.val]'(rlt hlen rY) = []) (ht0 : regs[rTmp.val]'(rlt hlen rTmp) = [])
    (M : Nat) (hM : 2 ≤ M) (y : Word) :
    let W := (regs[rW.val]'(rlt hlen rW)).length; let T := regsTotalLen regs + 1
    ∃ t ≤ (W + 2) * (15 * T + 36 * k + 60), ∃ regs', regs'.length = k ∧ regsTotalLen regs' ≤ T ∧
      (∀ i : Fin k, i ≠ rW → i ≠ rY → i ≠ rTmp → regs'[i.val]? = regs[i.val]?) ∧ ∃ M' ≥ 2,
      (y.length ≤ W → regs'[rY.val]? = some y.reverse ∧ regs'[rTmp.val]? = some [] ∧
        Executes (step p) (base, stLeftTape regs M (y.map some)) t (exits 0, stLeftTape regs' M' [])) ∧
      (W < y.length → ∃ R',
        Executes (step p) (base, stLeftTape regs M (y.map some)) t (exits 1, stLeftTape regs' M' R')) := by
  dsimp only; let w0 := regs[rW.val]'(rlt hlen rW); let W := w0.length
  let T := regsTotalLen regs + 1; have hneWY := fun h => hWY (Fin.ext h)
  let sCost := 15 * T + 36 * k + 60
  let inv : Nat → TapeData → Prop := fun n td => ∃ pos Mj,
    td = stLeftTape ((regs.set rW.val (w0.drop pos)).set rY.val (y.take pos).reverse) Mj ((y.drop pos).map some) ∧
      2 ≤ Mj ∧ pos ≤ min W y.length ∧ min W y.length - pos = n
  let post : TapeData → Prop := fun td => ∃ remW Mj, remW.length + min W y.length ≤ W ∧
    td = stLeftTape ((regs.set rW.val remW).set rY.val (y.take (min W y.length)).reverse)
      Mj ((y.drop (min W y.length)).map some) ∧ 2 ≤ Mj
  have hT_ok : ∀ (remW : Word) pos, remW.length + pos ≤ W → pos ≤ min W y.length →
      regsTotalLen ((regs.set rW.val remW).set rY.val (y.take pos).reverse) ≤ regsTotalLen regs :=
      fun remW pos hrw hp => by
    have hs := regsTotalLen_set2_eq hneWY (rlt hlen rW) (rlt hlen rY) remW (y.take pos).reverse
    rw [hy0] at hs; simp only [List.length_nil, List.length_reverse, List.length_take] at hs
    dsimp only [w0, W] at *; omega
  obtain ⟨t₁, ht₁, _, he₁, remW, M₁, hrem_le, rfl, hM₁⟩ := lstack_loop_exec _ (lstack_seq_left hinst) inv post
      (fun n => n * sCost + sCost)
    (fun n td hL ⟨pos, Mj, _, hMj, hpos, hn⟩ => by
      subst td; have hlt_min : pos < min W y.length := by omega
      have _ := hT_ok (w0.drop pos) pos (by simp [List.length_drop, W]; omega) hpos
      rcases hdropW : w0.drop pos with _ | ⟨bw, wsW⟩
      · have := congrArg List.length hdropW; simp [List.length_drop] at this; omega
      · rcases hdropY : y.drop pos with _ | ⟨by_, wsY⟩
        · have := congrArg List.length hdropY; simp [List.length_drop] at this; omega
        · obtain ⟨ta, _, _, Ma, hMa, hPopR, sa⟩ := lstack_seq3_pop_cons_same (by decide : 0 < 2) rW (.jump 0) _ hL
            ((regs.set rW.val (w0.drop pos)).set rY.val (y.take pos).reverse) (by simp [hlen]) bw wsW
            (by rw [set2_get0 hneWY _ _ (by simp [hlen]), hdropW]) Mj hMj ((y.drop pos).map some)
          rw [set_set_set_comm _ hneWY, show wsW = w0.drop (pos + 1) by
            simpa [List.tail_drop] using (congrArg List.tail hdropW).symm, hdropY, hdropW] at sa
          have _ := hT_ok (w0.drop (pos + 1)) pos (by simp [List.length_drop, W]; omega) hpos
          obtain ⟨tb, _, _, Mb, hMb, hJ, sb⟩ := lstack_seq3_popInput_cons_same (by decide : 0 < 2)
            rY (.jump 0) (.jump 1) hPopR
            ((regs.set rW.val (w0.drop (pos + 1))).set rY.val (y.take pos).reverse) (by simp [hlen]) by_ wsY Ma hMa
          have hy_pos : y[pos]? = some by_ := by
            have := congrArg (·[0]?) hdropY
            simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this; exact this
          rw [set2_get1 _ _ (by simp [hlen]), List.set_set,
            show by_ :: (y.take pos).reverse = (y.take (pos + 1)).reverse by
              rw [List.take_add_one, hy_pos, Option.toList_some, List.reverse_append]; rfl] at sb
          have sj := lstack_jump_exec (1 : Fin 2) hJ
            (stLeftTape ((regs.set rW.val (w0.drop (pos + 1))).set rY.val (y.take (pos + 1)).reverse) Mb (wsY.map some))
          rw [exits2_one] at sj
          have hwy : wsY = y.drop (pos + 1) := by simpa [List.tail_drop] using (congrArg List.tail hdropY).symm
          have hstep : ta + (tb + 1) ≤ sCost := by dsimp only [sCost, T] at *; omega
          refine ⟨ta + (tb + 1), by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]; exact hstep,
            _, execComp sa (execComp sb sj), ⟨pos + 1, Mb, by rw [hwy], hMb, by omega, by omega⟩,
            Nat.add_le_add_right (Nat.mul_le_mul_right sCost (Nat.le_succ n)) sCost⟩)
    (fun td hL ⟨pos, Mj, _, hMj, _, _⟩ => by
      subst td; obtain rfl : pos = min W y.length := by omega
      have _ := hT_ok (w0.drop (min W y.length)) (min W y.length) (by simp [List.length_drop, W]) le_rfl
      obtain ⟨hpW, h0, hF, hT⟩ := lstack_seq3_parts (by decide : 0 < 2) hL
      obtain ⟨ta, _, Ma, hMa, sa⟩ := lstack_pop_exec rW hpW
        ((regs.set rW.val (w0.drop (min W y.length))).set rY.val (y.take (min W y.length)).reverse)
        (by simp [hlen]) Mj hMj ((y.drop (min W y.length)).map some)
      rw [set2_get0 hneWY _ _ (by simp [hlen])] at sa
      cases hdropW : w0.drop (min W y.length) with
      | nil =>
          rw [hdropW] at sa; dsimp only [List.tail] at sa; rw [exits3_zero, set_set_set_comm _ hneWY] at sa
          have sj := lstack_jump_exec (0 : Fin 2) h0 (stLeftTape
            ((regs.set rW.val []).set rY.val (y.take (min W y.length)).reverse) Ma ((y.drop (min W y.length)).map some))
          rw [exits2_zero] at sj
          exact ⟨ta + 1, by rw [Nat.zero_mul, Nat.zero_add]; dsimp only [sCost, T] at *; omega,
            _, execComp sa sj, [], Ma, by simp, rfl, hMa⟩
      | cons bw wsW =>
          have hlt_W : min W y.length < W := by
            have := congrArg List.length hdropW; simp [List.length_drop] at this; omega
          have hdropY : y.drop (min W y.length) = [] := by
            rw [show min W y.length = y.length by omega, List.drop_length]
          rw [hdropW, hdropY, List.map_nil] at sa; dsimp only [List.tail] at sa; rw [set_set_set_comm _ hneWY] at sa
          rw [hdropY, List.map_nil]; have hlenW := congrArg List.length hdropW; simp [List.length_drop] at hlenW
          have _ := hT_ok wsW (min W y.length) (by omega) le_rfl
          have stepY : ∀ {bp e0}, Installed (compileLStackBlock (.seq3 (.popInput rY) (.jump 0) (.jump 1) (.jump 1)))
                p bp (exits2 e0 base) → ∃ t₂ ≤ 3 * T + 8 * k + 11, ∃ Mb ≥ 2, Executes (step p)
                  (bp, stLeftTape ((regs.set rW.val wsW).set rY.val (y.take (min W y.length)).reverse) Ma []) t₂
                  (e0, stLeftTape ((regs.set rW.val wsW).set rY.val (y.take (min W y.length)).reverse) Mb []) :=
              fun hPR' => by
            obtain ⟨hpY, hY0, _, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hPR'
            obtain ⟨tb, _, Mb, hMb, sb⟩ := (lstack_popInput_exec rY hpY
              ((regs.set rW.val wsW).set rY.val (y.take (min W y.length)).reverse) (by simp [hlen]) Ma hMa []).1 rfl
            have sj := lstack_jump_exec (0 : Fin 2) hY0
              (stLeftTape ((regs.set rW.val wsW).set rY.val (y.take (min W y.length)).reverse) Mb [])
            rw [exits2_zero] at sj; exact ⟨tb + 1, by dsimp only [T]; omega, Mb, hMb, execComp sb sj⟩
          cases bw <;>
            [(rw [exits3_one] at sa; obtain ⟨tb, _, Mb, hMb, sbj⟩ := stepY hF);
             (rw [exits3_two] at sa; obtain ⟨tb, _, Mb, hMb, sbj⟩ := stepY hT)] <;>
          exact ⟨ta + tb, by rw [Nat.zero_mul, Nat.zero_add]; dsimp only [sCost, T] at *; omega,
            _, execComp sa sbj, wsW, Mb, by omega, by rw [hdropY]; rfl, hMb⟩)
    (min W y.length) (stLeftTape regs M (y.map some))
    ⟨0, M, by simp only [List.drop_zero, List.take_zero, List.reverse_nil]; rw [regs_set_noop_of_eq (by simp [hlen])
      (by rw [getElem_set_of_ne _ hneWY, hy0]), regs_set_noop_of_eq (rlt hlen rW) rfl], hM, Nat.zero_le _, rfl⟩
  rw [exits1_app] at he₁; obtain ⟨hpT, k0, k1, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hinst.seq_right
  have hkeep : ∀ w' y' (i : Fin k), i ≠ rW → i ≠ rY → i ≠ rTmp →
      GetElem?.getElem? ((regs.set rW.val w').set rY.val y') i.val = regs[i.val]? := fun _ _ i h1 h2 _ => by
    rw [getElem?_set_of_ne _ (fun h => h2 (Fin.ext h.symm)), getElem?_set_of_ne _ (fun h => h1 (Fin.ext h.symm))]
  have hT_p := hT_ok remW (min W y.length) hrem_le le_rfl
  have hmul : min W y.length * sCost ≤ W * sCost := Nat.mul_le_mul_right sCost (min_le_left _ _)
  have hstep : ∀ {t₂}, t₂ + 1 ≤ sCost → t₁ + (t₂ + 1) ≤ (W + 2) * sCost := fun ht2 => by
    rw [show (W + 2) * sCost = W * sCost + sCost + sCost by ring]; omega
  by_cases hle : y.length ≤ W
  · have hmin : min W y.length = y.length := min_eq_right hle
    rw [hmin] at he₁ hT_p; rw [List.drop_length, List.map_nil] at he₁; rw [List.take_length] at he₁ hT_p
    obtain ⟨t₂, _, M₂, hM₂, s₂⟩ := (lstack_popInput_exec rTmp hpT ((regs.set rW.val remW).set rY.val y.reverse)
      (by simp [hlen]) M₁ hM₁ []).1 rfl
    exact ⟨t₁ + (t₂ + 1), hstep (by dsimp only [sCost, T]; omega), (regs.set rW.val remW).set rY.val y.reverse,
      by simp [hlen], by omega, hkeep _ _, M₂, hM₂,
      fun _ => ⟨getElem?_set_of_eq (regs.set rW.val remW) (by simp [hlen]) y.reverse,
        by rw [getElem?_set_of_ne _ (fun h => hYT (Fin.ext h)), getElem?_set_of_ne _ (fun h => hWT (Fin.ext h)),
          List.getElem?_eq_getElem (rlt hlen rTmp), ht0],
        execComp he₁ (execComp s₂ (lstack_jump_exec (0 : Fin 2) k0 _))⟩, fun h => by dsimp only [w0, W] at *; omega⟩
  · have hgt : W < y.length := Nat.lt_of_not_le hle; rw [min_eq_left (le_of_lt hgt)] at he₁ hT_p
    rcases hdropY : y.drop W with _ | ⟨by_, wsY⟩
    · have := congrArg List.length hdropY; simp [List.length_drop] at this; omega
    · obtain ⟨t₂, _, _, M₂, hM₂, hJ1, s₂⟩ := lstack_seq3_popInput_cons_same (by decide : 0 < 2) rTmp (.jump 0)
        (.jump 1) hinst.seq_right ((regs.set rW.val remW).set rY.val (y.take W).reverse) (by simp [hlen]) by_ wsY M₁ hM₁
      rw [hdropY] at he₁
      have hg_rt : GetElem.getElem ((regs.set rW.val remW).set rY.val (y.take W).reverse) rTmp.val (by simp [hlen]) =
          [] := by
        rw [getElem_set_of_ne _ (fun h => hYT (Fin.ext h)), getElem_set_of_ne _ (fun h => hWT (Fin.ext h)), ht0]
      rw [hg_rt] at s₂
      have hT_end : regsTotalLen (((regs.set rW.val remW).set rY.val (y.take W).reverse).set rTmp.val [by_]) ≤ T := by
        have hs := regsTotalLen_set_eq (regs := (regs.set rW.val remW).set rY.val (y.take W).reverse)
          (i := rTmp.val) (by simp [hlen]) [by_]
        rw [hg_rt] at hs; simp only [List.length_nil, List.length_singleton] at hs; dsimp only [T] at *; omega
      exact ⟨t₁ + (t₂ + 1), hstep (by dsimp only [sCost, T]; omega),
        ((regs.set rW.val remW).set rY.val (y.take W).reverse).set rTmp.val [by_], by simp [hlen], hT_end,
        fun i h1 h2 h3 => by rw [getElem?_set_of_ne _ (fun h => h3 (Fin.ext h.symm)), hkeep _ _ i h1 h2 h3],
        M₂, hM₂, fun h => by dsimp only [w0, W] at *; omega,
        fun _ => ⟨wsY.map some, execComp he₁ (execComp s₂ (lstack_jump_exec (1 : Fin 2) hJ1 _))⟩⟩

private theorem shortlexStep_replicate_true (m : Nat) (xs : Word) :
    shortlexStep (List.replicate m true ++ xs) = List.replicate m false ++ shortlexStep xs := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append, shortlexStep, ih]

private def shortlexLead : Word → Nat
  | true :: xs => shortlexLead xs + 1
  | _ => 0

/-- Advances `r` to `shortlexStep regs[r]` in place (`r ≠ rTmp`, `regs[rTmp] = []`). -/
def sbShortlexNext {k : Nat} (r rTmp : Fin k) : LStackBlock k 1 :=
  .seq (.loop (.seq3 (.pop r) (.seq (.push r false) (.jump 0))
    (.seq (.push r true) (.jump 0)) (.seq (.push rTmp false) (.jump 1))))
    (sbRevMove rTmp r)

/-- Execution theorem for `sbShortlexNext r rTmp`. -/
theorem sbShortlexNext_exec {k : Nat} {r rTmp : Fin k} (hne : r ≠ rTmp)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbShortlexNext r rTmp)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (htmp : regs[rTmp.val]'(rlt hlen rTmp) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(rlt hlen r); let T := regsTotalLen regs + 1
    ∃ t ≤ (w.length + 2) * (18 * T + 52 * k + 82), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t (exits 0, stLeftTape (regs.set r.val (shortlexStep w)) M' R) := by
  dsimp only; let w0 := regs[r.val]'(rlt hlen r); let T := regsTotalLen regs + 1
  have hneVal : r.val ≠ rTmp.val := fun h => hne (Fin.ext h)
  let sCost := 9 * T + 26 * k + 41
  let inv : Nat → TapeData → Prop := fun n td => ∃ rem acc Mj,
    td = stLeftTape ((regs.set r.val rem).set rTmp.val (List.replicate acc false)) Mj R ∧
      2 ≤ Mj ∧ List.replicate acc true ++ rem = w0 ∧ shortlexLead rem = n
  let post : TapeData → Prop := fun td => ∃ rem acc Mj,
    td = stLeftTape ((regs.set r.val rem).set rTmp.val (List.replicate acc false)) Mj R ∧
      2 ≤ Mj ∧ List.replicate acc false ++ rem = shortlexStep w0
  have hT_ok : ∀ (rem : Word) acc, acc + rem.length ≤ w0.length + 1 →
      regsTotalLen ((regs.set r.val rem).set rTmp.val (List.replicate acc false)) ≤ T := fun rem acc hle => by
    have hs1 := regsTotalLen_set_eq (rlt hlen r) rem
    have hs2 := regsTotalLen_set_eq (by simp [hlen] : rTmp.val < (regs.set r.val rem).length) (List.replicate acc false)
    rw [getElem_set_of_ne _ hneVal, htmp] at hs2
    simp only [List.length_nil, List.length_replicate] at hs2; dsimp only [w0, T] at *; omega
  obtain ⟨t₁, ht₁, _, he₁, rem, acc, M₁, rfl, hM₁, hsh⟩ :=
    lstack_loop_exec _ (lstack_seq_left hinst) inv post (fun n => n * sCost + sCost)
      (fun n td hL ⟨rem, acc, Mj, _, hMj, hw, hlead⟩ => by
        subst td; rcases rem with _ | ⟨_ | _, ws⟩ <;> try (simp [shortlexLead] at hlead; done)
        have hlen_w : acc + (true :: ws).length = w0.length := by
          simpa [List.length_append, List.length_replicate] using congrArg List.length hw
        have _ := hT_ok (true :: ws) acc (by omega); obtain ⟨hp, _, _, hT⟩ := lstack_seq3_parts (by decide : 0 < 2) hL
        obtain ⟨ta, _, Ma, hMa, sa⟩ := lstack_pop_exec r hp
          ((regs.set r.val (true :: ws)).set rTmp.val (List.replicate acc false)) (by simp [hlen]) Mj hMj R
        rw [set2_get0 hneVal _ _ (by simp [hlen]), exits3_two, set_set_set_comm _ hneVal] at sa
        have _ := hT_ok ws acc (by simp only [List.length_cons] at hlen_w; omega)
        obtain ⟨tb, _, Mb, hMb, sbj⟩ := sbPushJump_exec rTmp false 1 hT
          ((regs.set r.val ws).set rTmp.val (List.replicate acc false)) (by simp [hlen]) Ma hMa R
        rw [exits2_one, set2_get1 _ _ (by simp [hlen]), List.set_set, ← List.replicate_succ] at sbj
        have hstep : ta + (tb + 1) ≤ sCost := by dsimp only [sCost, T] at *; omega
        refine ⟨ta + (tb + 1), by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]; exact hstep,
          _, execComp sa sbj, ⟨ws, acc + 1, Mb, rfl, hMb,
            by rw [List.replicate_succ', List.append_assoc]; simpa using hw,
            by simp [shortlexLead] at hlead; omega⟩,
          Nat.add_le_add_right (Nat.mul_le_mul_right sCost (Nat.le_succ n)) sCost⟩)
      (fun td hL ⟨rem, acc, Mj, _, hMj, hw, hlead⟩ => by
        subst td; have hlen_w : acc + rem.length = w0.length := by
          simpa [List.length_append, List.length_replicate] using congrArg List.length hw
        have _ := hT_ok rem acc (by omega); obtain ⟨hp, h0, hF, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hL
        obtain ⟨ta, _, Ma, hMa, sa⟩ := lstack_pop_exec r hp
          ((regs.set r.val rem).set rTmp.val (List.replicate acc false)) (by simp [hlen]) Mj hMj R
        rw [set2_get0 hneVal _ _ (by simp [hlen])] at sa
        rcases rem with _ | ⟨_ | _, ws⟩
        · rw [exits3_zero] at sa; dsimp only [List.tail] at sa; rw [set_set_set_comm _ hneVal] at sa
          obtain ⟨tb, _, Mb, hMb, sbj⟩ := sbPushJump_exec r false 0 h0
            ((regs.set r.val []).set rTmp.val (List.replicate acc false)) (by simp [hlen]) Ma hMa R
          rw [exits2_zero, set2_get0 hneVal _ _ (by simp [hlen]), set_set_set_comm _ hneVal] at sbj
          exact ⟨ta + (tb + 1), by rw [Nat.zero_mul, Nat.zero_add]; dsimp only [sCost] at *; omega,
            _, execComp sa sbj, [false], acc, Mb, rfl, hMb, by rw [← hw, shortlexStep_replicate_true]; rfl⟩
        · rw [exits3_one, set_set_set_comm _ hneVal] at sa
          have _ := hT_ok ws acc (by simp only [List.length_cons] at hlen_w; omega)
          obtain ⟨tb, _, Mb, hMb, sbj⟩ := sbPushJump_exec r true 0 hF
            ((regs.set r.val ws).set rTmp.val (List.replicate acc false)) (by simp [hlen]) Ma hMa R
          rw [exits2_zero, set2_get0 hneVal _ _ (by simp [hlen]), set_set_set_comm _ hneVal] at sbj
          exact ⟨ta + (tb + 1), by rw [Nat.zero_mul, Nat.zero_add]; dsimp only [sCost] at *; omega,
            _, execComp sa sbj, true :: ws, acc, Mb, rfl, hMb, by rw [← hw, shortlexStep_replicate_true]; rfl⟩
        · simp [shortlexLead] at hlead)
      (shortlexLead w0) (stLeftTape regs M R) ⟨w0, 0, M, by
        rw [List.replicate_zero, regs_set_noop_of_eq (by simp [hlen])
          (by rw [getElem_set_of_ne _ hneVal, htmp]), regs_set_noop_of_eq (rlt hlen r) rfl], hM, rfl, rfl⟩
  have hTm : regsTotalLen ((regs.set r.val rem).set rTmp.val (List.replicate acc false)) ≤ T := by
    have := congrArg List.length hsh; simp [List.length_replicate] at this
    exact hT_ok rem acc (by have := shortlexStep_length_le w0; omega)
  rw [exits1_app] at he₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbRevMove_exec hne.symm hinst.seq_right
    ((regs.set r.val rem).set rTmp.val (List.replicate acc false)) (by simp [hlen]) M₁ hM₁ R
  rw [set2_get1 _ _ (by simp [hlen]), List.length_replicate] at ht₂
  rw [set2_get1 _ _ (by simp [hlen]), set2_get0 (xs := regs) hneVal _ _ (by simp [hlen]),
    List.reverse_replicate, hsh, List.set_set, set_set_set_comm _ hneVal,
    regs_set_noop_of_eq (xs := regs.set r.val (shortlexStep w0)) (by simp [hlen])
      (by rw [getElem_set_of_ne _ hneVal, htmp])] at s₂
  have hacc_le : acc ≤ w0.length + 1 := by
    have := congrArg List.length hsh; have := shortlexStep_length_le w0; simp at *; omega
  have hlead_le : shortlexLead w0 ≤ w0.length := by
    clear hinst he₁ s₂ ht₁ ht₂
    induction w0 with | nil => simp [shortlexLead] | cons b _ ih => cases b <;> simp [shortlexLead]; omega
  have ht1' : t₁ ≤ (w0.length + 1) * sCost := by
    have := Nat.mul_le_mul_right sCost hlead_le; rw [Nat.add_mul, Nat.one_mul]; omega
  have ht2' : t₂ ≤ (w0.length + 2) * sCost := by
    have hmul2 := Nat.mul_le_mul hacc_le (by dsimp only [sCost]; omega :
      9 * regsTotalLen ((regs.set r.val rem).set rTmp.val (List.replicate acc false)) + 26 * k + 41 ≤ sCost)
    dsimp only [sCost] at *; nlinarith
  have h12 := Nat.mul_le_mul_right sCost (Nat.le_succ (w0.length + 1))
  have h2s : (w0.length + 2) * sCost + (w0.length + 2) * sCost = (w0.length + 2) * (18 * T + 52 * k + 82) := by
    dsimp only [sCost]; rw [← Nat.mul_add]; congr 1; omega
  have hsum : t₁ + t₂ ≤ (w0.length + 2) * (18 * T + 52 * k + 82) := by
    calc t₁ + t₂ ≤ (w0.length + 1) * sCost + (w0.length + 2) * sCost := Nat.add_le_add ht1' ht2'
      _ ≤ (w0.length + 2) * sCost + (w0.length + 2) * sCost := Nat.add_le_add_right h12 _
      _ = _ := h2s
  exact ⟨t₁ + t₂, hsum, M₂, hM₂, execComp he₁ s₂⟩

/-- Pops `r` bit-by-bit and prepends `[true, b]` onto `R`
(`R ↦ (regs[r].reverse.flatMap fun b => [some true, some b]) ++ R`). -/
def sbRevPushMarkedPairsRight {k : Nat} (r : Fin k) : LStackBlock k 1 :=
  sbDrainWhile r (.seq (.pushRight false) (.pushRight true)) (.seq (.pushRight true) (.pushRight true))

/-- Execution theorem for `sbRevPushMarkedPairsRight r`. -/
theorem sbRevPushMarkedPairsRight_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (sbRevPushMarkedPairsRight r)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(rlt hlen r)
    ∃ t ≤ w.length * (18 * regsTotalLen regs + 48 * k + 56) + (4 * regsTotalLen regs + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val []) M' ((w.reverse.flatMap fun b => [some true, some b]) ++ R)) := by
  dsimp only; let w0 := regs[r.val]'(rlt hlen r)
  let P : Word → List Word → List Symbol → Prop := fun rem rs R' =>
    ∃ acc : Word, acc.reverse ++ rem = w0 ∧ rs = regs.set r.val rem ∧
      R' = (acc.flatMap fun b => [some true, some b]) ++ R
  obtain ⟨t, ht, _, M', _, he, hM', acc, hacc, rfl, hR_end⟩ :=
    sbDrainWhile_exec r (.seq (.pushRight false) (.pushRight true))
      (.seq (.pushRight true) (.pushRight true)) P (regsTotalLen regs) (14 * regsTotalLen regs + 32 * k + 30)
      (by rintro w rs R' ⟨acc, hacc, rfl, _⟩; exact ⟨by simp [hlen], getElem?_set_of_eq regs (rlt hlen r) w,
        regsTotalLen_set_le_of_le (rlt hlen r) w (d := 0)
          (by have := congrArg List.length hacc; dsimp only [w0] at this; simp at this; omega)⟩)
      (fun b ws rs M₁ R₁ p' base' exits' _ hM₁ ⟨acc, hacc, hrs, hR₁⟩ hB => by
        have hB' : Installed (compileLStackBlock (.seq (.pushRight b) (.pushRight true) : LStackBlock k 1))
            p' base' exits' := by cases b <;> exact hB
        subst hrs; subst R₁
        have hT1 := regsTotalLen_set_le_of_le (rlt hlen r) ws (d := 0)
          (by have := congrArg List.length hacc; dsimp only [w0] at this; simp at this; omega)
        have h1 := hB'.seq_left (Or.inr (compileLStackBlock_pos (.pushRight true)))
        rw [entry_of_pos (compileLStackBlock_pos (.pushRight true))] at h1
        obtain ⟨t₁, ht₁, M₂, hM₂, s₁⟩ := lstack_pushRight_exec b h1 (regs.set r.val ws) (by simp [hlen])
          M₁ hM₁ ((acc.flatMap fun x => [some true, some x]) ++ R)
        obtain ⟨t₂, ht₂, M₃, hM₃, s₂⟩ := lstack_pushRight_exec true hB'.seq_right (regs.set r.val ws)
          (by simp [hlen]) M₂ hM₂ _
        rw [List.set_set]; exact ⟨t₁ + t₂, by omega, regs.set r.val ws, M₃, _, execComp s₁ s₂, hM₃, b :: acc,
          by simpa [List.reverse_cons, List.append_assoc] using hacc, rfl, rfl⟩)
      w0 regs M R hinst hM ⟨[], rfl, (set_self_noop regs (rlt hlen r)).symm, rfl⟩
  rw [hR_end, show acc = w0.reverse by simpa using congrArg List.reverse hacc] at he
  rw [show w0.length * (4 * regsTotalLen regs + 16 * k + (14 * regsTotalLen regs + 32 * k + 30) + 26) =
    (regs[r.val]'(rlt hlen r)).length * (18 * regsTotalLen regs + 48 * k + 56) by
      dsimp only [w0]; congr 1; omega] at ht
  exact ⟨t, by omega, M', hM', he⟩


/-- Clamped unary subtraction (`regs[rA] := regs[rA].drop |regs[rB]|`, draining `rB := []`, `rA ≠ rB`). -/
def sbSubClamp {k : Nat} (rA rB : Fin k) : LStackBlock k 1 :=
  let stepA : LStackBlock k 1 := .seq3 (.pop rA) (.jump 0) (.jump 0) (.jump 0)
  sbDrainWhile rB stepA stepA

/-- Execution theorem for `sbSubClamp rA rB` (`rA ≠ rB`). -/
theorem sbSubClamp_exec {k : Nat} {rA rB : Fin k} (hne : rA ≠ rB)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbSubClamp rA rB)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let wA := regs[rA.val]'(rlt hlen rA); let wB := regs[rB.val]'(rlt hlen rB)
    let T := regsTotalLen regs
    ∃ t ≤ wB.length * (8 * T + 32 * k + 52) + (4 * T + 16 * k + 26), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape ((regs.set rA.val (wA.drop wB.length)).set rB.val []) M' R) := by
  dsimp only; let wA0 := regs[rA.val]'(rlt hlen rA); let wB0 := regs[rB.val]'(rlt hlen rB)
  let T := regsTotalLen regs; have hneVal : rA.val ≠ rB.val := fun h => hne (Fin.ext h)
  let stepA : LStackBlock k 1 := .seq3 (.pop rA) (.jump 0) (.jump 0) (.jump 0)
  let P : Word → List Word → List Symbol → Prop := fun rem rs R' =>
    (∃ cnt, cnt + rem.length = wB0.length ∧
      rs = (regs.set rA.val (wA0.drop cnt)).set rB.val rem) ∧ R' = R
  have hwf : ∀ w rs R', P w rs R' → rs.length = k ∧ rs[rB.val]? = some w ∧ regsTotalLen rs ≤ T := by
    rintro w rs R' ⟨⟨cnt, hcnt, rfl⟩, _⟩
    have hs := regsTotalLen_set2_eq hneVal (rlt hlen rA) (rlt hlen rB) (wA0.drop cnt) w
    rw [List.length_drop] at hs
    refine ⟨by simp [hlen], getElem?_set_of_eq (regs.set rA.val (wA0.drop cnt)) (by simp [hlen]) w, ?_⟩
    dsimp only [wA0, wB0, T] at *; omega
  obtain ⟨t, ht, _, M', _, he, hM', ⟨cnt, hcnt, rfl⟩, hR_end⟩ :=
    sbDrainWhile_exec rB stepA stepA P T (4 * T + 16 * k + 26) hwf
      (fun b ws rs M₁ R₁ p' base' exits' _ hM₁ ⟨⟨cnt, hcnt, hrs⟩, hR₁⟩ hStep => by
        have hStep' : Installed (compileLStackBlock stepA) p' base' exits' := by cases b <;> exact hStep
        subst hrs R₁
        have hcomm : ((regs.set rA.val (wA0.drop cnt)).set rB.val (b :: ws)).set rB.val ws =
            (regs.set rA.val (wA0.drop cnt)).set rB.val ws := by simp [List.set_set]
        rw [hcomm]
        have hT1 := (hwf (b :: ws) _ R ⟨⟨cnt, hcnt, rfl⟩, rfl⟩).2.2
        have hT2 := regsTotalLen_set_le_of_le
          (by simp [hlen] : rB.val < ((regs.set rA.val (wA0.drop cnt)).set rB.val (b :: ws)).length)
          ws (d := 0) (by rw [getElem_set_of_eq _ _ (by simp [hlen])]; simp)
        rw [List.set_set] at hT2
        obtain ⟨hpA, j0, j1, j2⟩ := lstack_seq3_parts (by decide : 0 < 1) hStep'
        obtain ⟨ta, hta, Ma, hMa, sa⟩ := lstack_pop_exec rA hpA
          ((regs.set rA.val (wA0.drop cnt)).set rB.val ws) (by simp [hlen]) M₁ hM₁ R
        rw [set2_get0 hneVal _ _ (by simp [hlen]), set_set_set_comm _ hneVal] at sa
        rcases hdrop : wA0.drop cnt with _ | ⟨ba, wsa⟩
        · rw [hdrop] at sa; dsimp only [List.tail] at sa; rw [exits3_zero] at sa
          have hdn : wA0.drop (cnt + 1) = [] := by rw [← List.tail_drop, hdrop]; rfl
          exact ⟨ta + 1, by omega, _, Ma, R, execComp sa (lstack_jump_exec (0 : Fin 1) j0 _), hMa,
            ⟨cnt + 1, by simp only [List.length_cons] at hcnt; omega, by rw [hdn]⟩, rfl⟩
        · have htl : wsa = wA0.drop (cnt + 1) := by simpa [List.tail_drop] using (congrArg List.tail hdrop).symm
          subst htl; rw [hdrop, List.tail_cons] at sa
          cases ba <;> [
            (rw [exits3_one] at sa; exact ⟨ta + 1, by omega, _, Ma, R, execComp sa (lstack_jump_exec (0 : Fin 1) j1 _),
              hMa, ⟨cnt + 1, by simp only [List.length_cons] at hcnt; omega, rfl⟩, rfl⟩);
            (rw [exits3_two] at sa; exact ⟨ta + 1, by omega, _, Ma, R, execComp sa (lstack_jump_exec (0 : Fin 1) j2 _),
              hMa, ⟨cnt + 1, by simp only [List.length_cons] at hcnt; omega, rfl⟩, rfl⟩)])
      wB0 regs M R hinst hM ⟨⟨0, by simp [wB0], by
        rw [List.drop_zero, set_self_noop _ (rlt hlen rA), set_self_noop _ (rlt hlen rB)]⟩, rfl⟩
  simp only [List.length_nil, Nat.add_zero] at hcnt; rw [hR_end, hcnt] at he
  rw [show wB0.length * (4 * T + 16 * k + (4 * T + 16 * k + 26) + 26) =
      wB0.length * (8 * T + 32 * k + 52) by dsimp only [wB0]; congr 1; omega] at ht
  exact ⟨t, by omega, M', hM', he⟩

/-- Drops at most one leading bit from register `r` (`regs[r] ↦ regs[r].tail`). -/
def sbPopTail {k : Nat} (r : Fin k) : LStackBlock k 1 :=
  .seq3 (.pop r) (.jump 0) (.jump 0) (.jump 0)

/-- Execution theorem for `sbPopTail r`. -/
theorem sbPopTail_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbPopTail r)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 4 * regsTotalLen regs + 16 * k + 26, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val (regs[r.val]'(rlt hlen r)).tail) M' R) := by
  obtain ⟨hp, j0, j1, j2⟩ := lstack_seq3_parts (by decide : 0 < 1) hinst
  obtain ⟨ta, hta, Ma, hMa, sa⟩ := lstack_pop_exec r hp regs hlen M hM R
  have _ := regsTotalLen_set_tail_le (rlt hlen r)
  rcases hw : regs[r.val]'(rlt hlen r) with _ | ⟨b, ws⟩
  · rw [hw] at sa; simp only [List.tail_nil, exits3_zero] at sa ⊢
    exact ⟨ta + 1, by omega, Ma, hMa, execComp sa (lstack_jump_exec (0 : Fin 1) j0 _)⟩
  · rw [hw] at sa; simp only [List.tail_cons] at sa ⊢
    cases b <;> [
      (rw [exits3_one] at sa; exact ⟨ta + 1, by omega, Ma, hMa, execComp sa (lstack_jump_exec (0 : Fin 1) j1 _)⟩);
      (rw [exits3_two] at sa; exact ⟨ta + 1, by omega, Ma, hMa, execComp sa (lstack_jump_exec (0 : Fin 1) j2 _)⟩)]

/-- Drains register `r` and prepends `|regs[r]|` marked pairs `[true, b]` onto the right tape `R`. -/
def sbPushConstPairs {k : Nat} (r : Fin k) (b : Bool) : LStackBlock k 1 :=
  sbDrainWhile r (.seq (.pushRight b) (.pushRight true)) (.seq (.pushRight b) (.pushRight true))

/-- Execution theorem for `sbPushConstPairs r b`. -/
theorem sbPushConstPairs_exec {k : Nat} (r : Fin k) (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (sbPushConstPairs r b)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(rlt hlen r)
    ∃ t ≤ w.length * (18 * regsTotalLen regs + 48 * k + 56) + (4 * regsTotalLen regs + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val []) M'
          (((List.replicate w.length b).flatMap fun c => [some true, some c]) ++ R)) := by
  dsimp only; let w0 := regs[r.val]'(rlt hlen r)
  let P : Word → List Word → List Symbol → Prop := fun rem rs R' =>
    (∃ acc : Nat, acc + rem.length = w0.length ∧ rs = regs.set r.val rem ∧
      R' = ((List.replicate acc b).flatMap fun c => [some true, some c]) ++ R)
  obtain ⟨t, ht, _, M', _, he, hM', acc, hacc, rfl, hR_end⟩ :=
    sbDrainWhile_exec r _ _ P (regsTotalLen regs) (14 * regsTotalLen regs + 32 * k + 30)
      (by rintro w rs R' ⟨acc, hacc, rfl, _⟩; exact ⟨by simp [hlen], getElem?_set_of_eq regs (rlt hlen r) w,
        regsTotalLen_set_le_of_le (rlt hlen r) w (d := 0) (by dsimp only [w0] at hacc; omega)⟩)
      (fun bx ws rs M₁ R₁ p' base' exits' _ hM₁ ⟨acc, hacc, hrs, hR₁⟩ hB => by
        have hB' : Installed (compileLStackBlock (.seq (.pushRight b) (.pushRight true) : LStackBlock k 1))
            p' base' exits' := by cases bx <;> exact hB
        subst hrs R₁
        have hT1 := regsTotalLen_set_le_of_le (rlt hlen r) ws (d := 0)
          (by simp only [List.length_cons] at hacc; dsimp only [w0] at hacc; omega)
        obtain ⟨t₁, ht₁, M₂, hM₂, s₁⟩ := lstack_pushRight_exec b (lstack_seq_left hB') (regs.set r.val ws)
          (by simp [hlen]) M₁ hM₁ (((List.replicate acc b).flatMap fun c => [some true, some c]) ++ R)
        obtain ⟨t₂, ht₂, M₃, hM₃, s₂⟩ := lstack_pushRight_exec true hB'.seq_right (regs.set r.val ws)
          (by simp [hlen]) M₂ hM₂ _
        rw [List.set_set]; exact ⟨t₁ + t₂, by omega, regs.set r.val ws, M₃, _, execComp s₁ s₂, hM₃,
          acc + 1, by simp only [List.length_cons] at hacc; omega, rfl, by
            simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append]⟩)
      w0 regs M R hinst hM ⟨0, by simp [w0], (set_self_noop regs (rlt hlen r)).symm, rfl⟩
  simp only [List.length_nil, Nat.add_zero] at hacc; rw [hR_end, hacc] at he
  rw [show w0.length * (4 * regsTotalLen regs + 16 * k + (14 * regsTotalLen regs + 32 * k + 30) + 26) =
    (regs[r.val]'(rlt hlen r)).length * (18 * regsTotalLen regs + 48 * k + 56) by
      dsimp only [w0]; congr 1; omega] at ht
  exact ⟨t, by omega, M', hM', he⟩

/-- Sets unary `rB := replicate (max |rA| |rB|) true` and clears `rA := []`, preserving other registers. -/
def sbMaxUnary {k : Nat} (rA rB rS1 rS2 rTmp : Fin k) : LStackBlock k 1 :=
  .seq3 (sbCopyCmpClr rA rB rS1 rS2 rTmp) (sbClear rA) (sbClear rA) (.seq (sbClear rB) (sbRevMove rA rB))

/-- Execution theorem for `sbMaxUnary rA rB rS1 rS2 rTmp` on unary inputs. -/
theorem sbMaxUnary_exec {k : Nat} {rA rB rS1 rS2 rTmp : Fin k}
    (hAB : rA ≠ rB) (hAS1 : rA ≠ rS1) (hAT : rA ≠ rTmp)
    (hBS1 : rB ≠ rS1) (hBS2 : rB ≠ rS2) (hBT : rB ≠ rTmp)
    (h12 : rS1 ≠ rS2) (h1T : rS1 ≠ rTmp) (h2T : rS2 ≠ rTmp)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbMaxUnary rA rB rS1 rS2 rTmp)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (a b : Nat)
    (ha : regs[rA.val]'(rlt hlen rA) = List.replicate a true)
    (hb : regs[rB.val]'(rlt hlen rB) = List.replicate b true)
    (hs1 : regs[rS1.val]'(rlt hlen rS1) = []) (hs2 : regs[rS2.val]'(rlt hlen rS2) = [])
    (htmp : regs[rTmp.val]'(rlt hlen rTmp) = []) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let T := regsTotalLen regs + a + b
    ∃ t ≤ (T + 2) * (190 * T + 330 * k + 500), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape ((regs.set rA.val []).set rB.val (List.replicate (max a b) true)) M' R) := by
  dsimp only; let T := regsTotalLen regs + a + b
  have hneAB : rA.val ≠ rB.val := fun h => hAB (Fin.ext h)
  obtain ⟨hCmp, hc0, hc1, hc2⟩ := lstack_seq3_parts (by decide : 0 < 1) hinst
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopyCmpClr_exec hAS1 hAT h1T hBS1 hBS2 hBT h2T h12 hCmp regs hlen
    hs1 hs2 htmp M hM R
  rw [ha, hb, List.length_replicate, List.length_replicate] at s₁ ht₁
  have clrA : ∀ {bc} (e : Fin 3), (if a < b then (0 : Fin 3) else if a = b then 1 else 2) = e →
      max a b = b → Installed (compileLStackBlock (sbClear rA)) p bc exits →
      ∃ t₂, t₁ + t₂ ≤ (T + 2) * (190 * T + 330 * k + 500) ∧ ∃ M' ≥ 2,
        Executes (step p) (bc, stLeftTape regs M₁ R) t₂
          (exits 0, stLeftTape ((regs.set rA.val []).set rB.val (List.replicate (max a b) true)) M' R) :=
      fun e _ hmax hCl => by
    obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbClear_exec rA hCl regs hlen M₁ hM₁ R
    rw [ha, List.length_replicate] at ht₂
    rw [hmax, regs_set_noop_of_eq (by simp [hlen]) (by rw [getElem_set_of_ne _ hneAB, hb])]
    have hmul1 : t₁ ≤ (T + 2) * (175 * T + 280 * k + 430) := le_trans ht₁ (Nat.mul_le_mul (by omega) (by omega))
    have hmul2 : t₂ ≤ (T + 2) * (4 * T + 16 * k + 27) := by
      have ha_le : a ≤ T := by dsimp only [T]; omega
      have := Nat.mul_le_mul ha_le (by omega : 4 * regsTotalLen regs + 16 * k + 27 ≤ 4 * T + 16 * k + 27)
      rw [Nat.add_mul]; have := Nat.zero_le (T * (4 * T + 16 * k + 27)); omega
    have hs := Nat.mul_le_mul_left (T + 2) (by omega : (175 * T + 280 * k + 430) + (4 * T + 16 * k + 27) ≤
      190 * T + 330 * k + 500)
    rw [Nat.mul_add] at hs; exact ⟨t₂, by omega, M₂, hM₂, s₂⟩
  by_cases hlt : a < b
  · have hc : (if a < b then (0 : Fin 3) else if a = b then 1 else 2) = 0 := by simp [hlt]
    rw [hc, exits3_zero] at s₁
    obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := clrA 0 hc (Nat.max_eq_right (le_of_lt hlt)) hc0
    exact ⟨t₁ + t₂, ht₂, M₂, hM₂, execComp s₁ s₂⟩
  · by_cases heq : a = b
    · have hc : (if a < b then (0 : Fin 3) else if a = b then 1 else 2) = 1 := by simp [heq]
      rw [hc, exits3_one] at s₁
      obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := clrA 1 hc (by omega) hc1
      exact ⟨t₁ + t₂, ht₂, M₂, hM₂, execComp s₁ s₂⟩
    · have hc : (if a < b then (0 : Fin 3) else if a = b then 1 else 2) = 2 := by simp [hlt, heq]
      rw [hc, exits3_two] at s₁
      obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbClear_exec rB (lstack_seq_left hc2) regs hlen M₁ hM₁ R
      rw [hb, List.length_replicate] at ht₂
      have hT₂ := regsTotalLen_set_le_of_le (rlt hlen rB) [] (d := 0) (by simp)
      obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbRevMove_exec hAB hc2.seq_right (regs.set rB.val []) (by simp [hlen]) M₂ hM₂ R
      rw [getElem_set_of_ne _ hneAB.symm, ha, List.length_replicate] at ht₃
      rw [getElem_set_of_ne _ hneAB.symm, ha, List.reverse_replicate, getElem_set_of_eq _ _ (by simp [hlen]),
        List.append_nil, set_set_comm _ hneAB.symm, List.set_set] at s₃
      rw [show max a b = a by omega]
      have hmul1 : t₁ ≤ (T + 2) * (175 * T + 280 * k + 430) := le_trans ht₁ (Nat.mul_le_mul (by omega) (by omega))
      have hmul2 : t₂ ≤ (T + 2) * (4 * T + 16 * k + 27) := by
        have := Nat.mul_le_mul (by dsimp only [T]; omega : b ≤ T)
          (by omega : 4 * regsTotalLen regs + 16 * k + 27 ≤ 4 * T + 16 * k + 27)
        rw [Nat.add_mul]; have := Nat.zero_le (T * (4 * T + 16 * k + 27)); omega
      have hmul3 : t₃ ≤ (T + 2) * (9 * T + 26 * k + 41) := by
        have := Nat.mul_le_mul (by dsimp only [T]; omega : a ≤ T)
          (by omega : 9 * regsTotalLen (regs.set rB.val []) + 26 * k + 41 ≤ 9 * T + 26 * k + 41)
        rw [Nat.add_mul]; have := Nat.zero_le (T * (9 * T + 26 * k + 41)); omega
      have hs := Nat.mul_le_mul_left (T + 2) (by omega :
        (175 * T + 280 * k + 430) + (4 * T + 16 * k + 27) + (9 * T + 26 * k + 41) ≤ 190 * T + 330 * k + 500)
      rw [Nat.mul_add, Nat.mul_add] at hs
      dsimp only [T] at hmul1 hmul2 hmul3 hs
      exact ⟨t₁ + (t₂ + t₃), by omega, M₃, hM₃, execComp s₁ (execComp s₂ s₃)⟩

end PNP.WilliamsBinaryInstantiation
