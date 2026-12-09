/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.ClockedClassRefutationAndKernelCore
import PNP.MW18EasyWitnessForNPAndNQPCore
import PNP.SublinearWitnessRefuterCore
import PNP.WilliamsBinaryInstantiationHierarchy

/-!
# Unconditional Clocked `NTIME` Hierarchy Core

This module establishes unconditional inhabitation of the Type-0 clocked nondeterministic time
hierarchy (`ClockedNTimeHierarchyGap`) over concrete `PNP.BinaryMachine.evalCode`:

1. **`InClockedNTIME` ↔ `InBM_NTIME` Bridge & Exponential Hierarchy (`Section 1`):**
   - Proves `inClockedNTIME_implies_inBM_NTIME`, `inBM_NTIME_implies_inClockedNTIME`, and
     `clocked_ntime_hierarchy_gap_exp_inhabited` lifting `PNP.WilliamsBinaryInstantiation.diagLang`
     to `ClockedNTimeHierarchyGap tSmall (fun n => 2 ^ (2 * n + 1))` and
     `ClockedNTimeHierarchyGap tSmall (expBound 2)` for every `tSmall` eventually `≤ 2 ^ (n / 3)`.
2. **Unary-Padded Žák Diagonalizer `padDiagLang k` (`Section 2`):**
   - Constructs `padDiagLang k` over concrete `PNP.BinaryMachine.evalCode` and proves
     `padDiagLang_inClockedNTIME_quasipoly` and `padDiagLang_not_inClockedNTIME_quasipoly` for
     every `k ≥ 1`.
   - Proves unconditional **`clocked_ntime_hierarchy_gap_inhabited`**:
     `Nonempty (ClockedNTimeHierarchyGap (quasipolyBound k) (quasipolyBound (k + 1)))` for all
     `k ≥ 1`, together with polynomial-to-quasipolynomial and constant-to-quasipolynomial
     inhabitants.
-/

set_option autoImplicit false

namespace PNP.ClockedNTimeHierarchyCore

open PNP.BinaryMachine
open PNP.BinaryBlock
open PNP.BinarySubroutineComposition
open PNP.ClockedSearch
open PNP.OracleCircuit
open PNP.WilliamsBinaryInstantiation
open PNP.MW18EasyWitnessForNPAndNQPCore
open PNP.SublinearWitnessRefuterCore
open PNP.ClockedClassRefutationAndKernelCore

/-- Binary word alias shared across the repaired hierarchy and lower-bound modules. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: `InClockedNTIME` ↔ `InBM_NTIME` Bridge and Exponential Hierarchy -/

section UnconditionalClockedHierarchy

/-- Converts any `InClockedNTIME T L` certificate directly into `WilliamsBinaryInstantiation.InBM_NTIME T L`. -/
theorem inClockedNTIME_implies_inBM_NTIME {T : Nat → Nat} {L : Word → Bool}
    (h : InClockedNTIME T L) :
    PNP.WilliamsBinaryInstantiation.InBM_NTIME T L := by
  obtain ⟨V, hdec⟩ := h
  refine ⟨decodeProgram V.code, V.pad + 1, fun x => ?_⟩
  have hle : T x.length + V.pad ≤ (V.pad + 1) * (T x.length + x.length + 1) := by
    have h1 : 1 * (T x.length + x.length + 1) ≤ (V.pad + 1) * (T x.length + x.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_pos V.pad)
    have h2 : (V.pad + 1) * (T x.length + x.length + 1) =
        V.pad * (T x.length + x.length + 1) + (T x.length + x.length + 1) := by ring
    have h3 : V.pad ≤ V.pad * (T x.length + x.length + 1) :=
      Nat.le_mul_of_pos_right V.pad (Nat.succ_pos _)
    omega
  constructor
  · intro y
    rcases Option.isSome_iff_exists.mp (V.halts x y) with ⟨b, hb⟩
    rw [BinaryMachine.evalCode] at hb
    exact ⟨b, evaluate_mono hle hb⟩
  · rw [hdec x, ClockedNDVerifier.accepts_iff_unbounded]
    constructor
    · rintro ⟨y, hy⟩
      rw [BinaryMachine.evalCode] at hy
      exact ⟨y, evaluate_mono hle hy⟩
    · rintro ⟨y, hy⟩
      rcases Option.isSome_iff_exists.mp (V.halts x y) with ⟨b, hb⟩
      rw [BinaryMachine.evalCode] at hb
      have hsame := evaluate_mono hle hb
      rw [hy] at hsame
      cases hsame
      exact ⟨y, by rwa [BinaryMachine.evalCode]⟩

/-- Lifts a concrete `WilliamsBinaryInstantiation.InBM_NTIME T L` certificate to `InClockedNTIME T' L`
whenever `T'` eventually dominates every linear scaling `c * (T n + n + 1)`. -/
theorem inBM_NTIME_implies_inClockedNTIME {T T' : Nat → Nat} {L : Word → Bool}
    (h : PNP.WilliamsBinaryInstantiation.InBM_NTIME T L)
    (hdom : ∀ c : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, c * (T n + n + 1) ≤ T' n) :
    InClockedNTIME T' L := by
  obtain ⟨p, c, hp⟩ := h
  obtain ⟨n₀, hn₀⟩ := hdom c
  let tBound : Nat → Nat := fun n => c * (T n + n + 1)
  have hInScaled : InClockedNTIME tBound L := by
    refine ⟨{ code := Encodable.encode p
              pad := 0
              halts := fun x y => by
                obtain ⟨b, hb⟩ := (hp x).1 y
                rw [BinaryMachine.evalCode_encode]
                simp [tBound, hb] }, fun x => ?_⟩
    rw [(hp x).2, ClockedNDVerifier.accepts_iff_unbounded]
    simp [tBound, BinaryMachine.evalCode_encode]
  exact inClockedNTIME_mono_eventually ⟨n₀, hn₀⟩ hInScaled

/-- **Unconditional Exponential-Scale Clocked `NTIME` Hierarchy Inhabitation
(`clocked_ntime_hierarchy_gap_exp_inhabited`):**
For every time bound `tSmall` eventually `≤ 2 ^ (n / 3)` (including every polynomial `polyBound c k`
and every quasi-polynomial `quasipolyBound k`), both
`ClockedNTimeHierarchyGap tSmall (fun n => 2 ^ (2 * n + 1))` and
`ClockedNTimeHierarchyGap tSmall (expBound 2)` are unconditionally inhabited by `diagLang`. -/
theorem clocked_ntime_hierarchy_gap_exp_inhabited {tSmall : Nat → Nat}
    (ht : ∃ n₀ : Nat, ∀ n ≥ n₀, tSmall n ≤ 2 ^ (n / 3)) :
    Nonempty (ClockedNTimeHierarchyGap tSmall (fun n => 2 ^ (2 * n + 1))) ∧
    Nonempty (ClockedNTimeHierarchyGap tSmall (expBound 2)) := by
  have hnot : ¬ InClockedNTIME tSmall diagLang := fun hL =>
    diagLang_not_in_bm_ntime ht (inClockedNTIME_implies_inBM_NTIME hL)
  have hdom2n : ∀ c : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, c * (2 ^ n + n + 1) ≤ 2 ^ (2 * n + 1) := by
    intro c
    refine ⟨c + 4, fun n hn => ?_⟩
    have hlin : n + 1 ≤ 2 ^ n := by
      have := Nat.lt_two_pow_self (n := n); omega
    have hc_le : c < 2 ^ n := lt_of_lt_of_le (by omega : c < n) (le_of_lt Nat.lt_two_pow_self)
    calc c * (2 ^ n + n + 1)
        ≤ c * (2 * 2 ^ n) := Nat.mul_le_mul_left c (by omega)
      _ ≤ 2 ^ n * (2 * 2 ^ n) := Nat.mul_le_mul_right _ (le_of_lt hc_le)
      _ = 2 ^ (2 * n + 1) := by
          rw [Nat.mul_left_comm, ← Nat.pow_add, show n + n = 2 * n by omega,
            Nat.pow_succ, Nat.mul_comm]
  have h2n : InClockedNTIME (fun n => 2 ^ (2 * n + 1)) diagLang :=
    inBM_NTIME_implies_inClockedNTIME diagLang_in_bm_ntime_2pow hdom2n
  have hexp2 : InClockedNTIME (expBound 2) diagLang :=
    inClockedNTIME_mono_eventually ⟨2, fun n hn => by
      unfold expBound
      apply Nat.pow_le_pow_right (by decide)
      have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
      omega⟩ h2n
  exact ⟨⟨⟨diagLang, h2n, hnot⟩⟩, ⟨⟨diagLang, hexp2, hnot⟩⟩⟩

/-! ### Shared Concrete `BinaryMachine` Combinators for Padded Žák Diagonalization -/

/-- Any `BinaryMachine.Program` that halts on at least one input has strictly positive length. -/
private theorem evaluate_some_program_pos {sub : Program} {u : Word} {B : Nat} {b : Bool}
    (h : BinaryMachine.evaluate sub u B = some b) : 0 < sub.length := by
  obtain ⟨_, _, c, _, ho⟩ := (BinaryMachine.evaluate_spec sub u B b).mp h
  unfold haltOutput at ho
  obtain ⟨_, hl, _⟩ := Option.bind_eq_some_iff.mp ho
  exact lt_of_le_of_lt (Nat.zero_le c.1) (lookup_label_lt hl)

private theorem replicate_append_cons {α : Type} (d : Nat) (a : α) (r : List α) :
    List.replicate d a ++ a :: r = List.replicate (d + 1) a ++ r := by
  induction d with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append]; exact congrArg (a :: ·) ih

private theorem flatten_replicate_pair_cons {α : Type} (d : Nat) (a b : α) (r : List α) :
    (List.replicate d [a, b]).flatten ++ a :: b :: r =
      (List.replicate (d + 1) [a, b]).flatten ++ r := by
  induction d with
  | zero => rfl
  | succ m ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
      exact congrArg (a :: b :: ·) ih

private theorem regsTotalLen_set_add (l : List Word) (i : Nat) (hi : i < l.length) (u : Word) :
    regsTotalLen (l.set i u) + (l[i]'hi).length = regsTotalLen l + u.length := by
  induction l generalizing i with
  | nil => cases hi
  | cons hd tl ih =>
      cases i with
      | zero => simp [List.set, regsTotalLen]; omega
      | succ i =>
          have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
          simp only [List.set, regsTotalLen, List.getElem_cons_succ]
          have := ih i hi'
          omega

private theorem regsTotalLen_set_le (l : List Word) (i : Nat) (u : Word) :
    regsTotalLen (l.set i u) ≤ regsTotalLen l + u.length := by
  induction l generalizing i with
  | nil => simp [List.set, regsTotalLen]
  | cons hd tl ih =>
      cases i with
      | zero => simp [List.set, regsTotalLen]; omega
      | succ i =>
          simp only [List.set, regsTotalLen]
          have := ih i; omega

/-- Relocatable tail-call `Block 0` embedding an arbitrary `BinaryMachine.Program` verbatim. -/
private def tailCallBlock (sub : Program) : Block 0 :=
  ⟨sub.length, fun base _ => relocate base sub, fun _ _ => relocate_length _ _⟩

/-- Exact execution theorem for `tailCallBlock sub`: entering at `(List.replicate d none, ...)`
encoding `u` runs `sub` on `initial u` in at most `B` transitions and produces the exact same
`haltOutput = some b`. -/
private theorem tailCallBlock_exec {sub p : Program} {base d B : Nat} {exits : Fin 0 → Nat}
    {u : Word} {b : Bool}
    (hinst : Installed (tailCallBlock sub) p base exits)
    (hev : BinaryMachine.evaluate sub u B = some b) :
    ∃ t ≤ B, ∃ fin : Config,
      Executes (step p)
        (base, (List.replicate d none, (u.map some).head?.getD none, (u.map some).tail))
        t fin ∧
      haltOutput p fin = some b := by
  obtain ⟨t, ht, c, hex_sub, ho_sub⟩ := (BinaryMachine.evaluate_spec sub u B b).mp hev
  have hsub_rows : ∀ j < sub.length,
      p[base + j]? = (sub[j]?).map (List.map (relocateInstruction base)) := by
    intro j hj
    have hpj := hinst.2.2 j hj
    rw [hpj]
    let relSub := relocate base sub
    change relSub[j]? = _
    simp [relSub, relocate]
  have hsub_len : base + sub.length ≤ p.length := hinst.2.1
  have hstep_cond : ∀ {x y : Config}, step sub x = some y → x.1 < sub.length ∧ y.1 < sub.length := by
    intro x y hs
    unfold step at hs
    obtain ⟨ins, hl, hact⟩ := Option.bind_eq_some_iff.mp hs
    split_ifs at hact with hi_lt
    obtain ⟨td', _, htd'⟩ := Option.map_eq_some_iff.mp hact
    cases htd'
    exact ⟨lookup_label_lt hl, hi_lt⟩
  have hex_rel : Executes (step p) (shiftConfig base (initial u)) t (shiftConfig base c) :=
    executes_relocate_prefix hsub_rows hsub_len hstep_cond hex_sub
  have hcongr : toConfig (shiftConfig base (initial u)) =
      toConfig (base, (List.replicate d none, (u.map some).head?.getD none, (u.map some).tail)) :=
    (toConfig_blanks_initial base d u).symm
  obtain ⟨fin, hex_fin, hfin_congr⟩ := BinaryTapeCongruence.executes p hex_rel hcongr
  have hho_shift : haltOutput p (shiftConfig base c) = some b := by
    unfold haltOutput at ho_sub ⊢
    obtain ⟨ins, hl, hins⟩ := Option.bind_eq_some_iff.mp ho_sub
    have hc_lt : c.1 < sub.length := lookup_label_lt hl
    have hlook_p : BinaryMachine.lookup p (base + c.1) c.2.2.1 =
        some (relocateInstruction base ins) := by
      unfold BinaryMachine.lookup at hl ⊢
      obtain ⟨row, hrow, hcell⟩ := Option.bind_eq_some_iff.mp hl
      rw [hsub_rows c.1 hc_lt, hrow, Option.map_some, Option.bind_some,
        List.getElem?_map, hcell, Option.map_some]
    simp only [shiftConfig, hlook_p, Option.bind_some, relocateInstruction]
    exact hins
  refine ⟨t, ht, fin, hex_fin, ?_⟩
  rw [← BinaryTapeCongruence.observation p hfin_congr, hho_shift]

/-- Pushes `12` empty sentinel-marked `LStackBlock 12` registers plus `2` guard blanks onto an
initially empty left tape `([], none, R)` in `62` steps without touching `R`. -/
private def initEmptyRegs12 : Block 1 :=
  (repBlock1 25 (Block.atom 1)).seq
    ((repBlock1 2 (Block.atom 2)).seq
      ((repBlock1 11 ((Block.atom 5).seq ((Block.atom 2).seq (Block.atom 2)))).seq
        ((Block.atom 5).seq (Block.atom 2))))

private theorem repAtom1_nil_exec {p : Program} :
    ∀ (d : Nat) (r : List Symbol) (base : Nat) (exits : Fin 1 → Nat),
      Installed (repBlock1 d (Block.atom 1)) p base exits →
      Executes (step p) (entry (repBlock1 d (Block.atom 1)) base exits, ([], none, r))
        d (exits 0, ([], none, List.replicate d none ++ r)) := by
  intro d
  induction d with
  | zero => intro _ _ _ _; exact Executes.refl _
  | succ d ih =>
      intro r base exits hinst
      dsimp only [repBlock1] at hinst ⊢
      rw [entry_seq, entry_of_pos (by decide : 0 < (Block.atom 1).len)]
      have s1 := Block.atom_exec (hinst.seq_left (Or.inl Nat.zero_lt_one))
        (rfl : action 1 ([], none, r) = some ([], none, none :: r))
      rw [exits1_app] at s1
      have s2 := ih (none :: r) _ _ hinst.seq_right
      have hcomb := execComp s1 s2
      rw [show 1 + d = d + 1 by omega, replicate_append_cons d none r] at hcomb
      exact hcomb

private theorem repAtom2_none_exec {p : Program} :
    ∀ (d : Nat) (l r : List Symbol) (base : Nat) (exits : Fin 1 → Nat),
      Installed (repBlock1 d (Block.atom 2)) p base exits →
      Executes (step p) (entry (repBlock1 d (Block.atom 2)) base exits, (l, none, List.replicate d none ++ r))
        d (exits 0, (List.replicate d none ++ l, none, r)) := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _; exact Executes.refl _
  | succ d ih =>
      intro l r base exits hinst
      dsimp only [repBlock1] at hinst ⊢
      rw [entry_seq, entry_of_pos (by decide : 0 < (Block.atom 2).len)]
      have s1 := Block.atom_exec (hinst.seq_left (Or.inl Nat.zero_lt_one))
        (rfl : action 2 (l, none, none :: (List.replicate d none ++ r)) =
          some (none :: l, none, List.replicate d none ++ r))
      rw [exits1_app] at s1
      have s2 := ih (none :: l) r _ _ hinst.seq_right
      have hcomb := execComp s1 s2
      rw [show 1 + d = d + 1 by omega, replicate_append_cons d none l] at hcomb
      exact hcomb

private theorem repEmptyRegCell_exec {p : Program} :
    ∀ (d : Nat) (l r : List Symbol) (base : Nat) (exits : Fin 1 → Nat),
      Installed (repBlock1 d ((Block.atom 5).seq ((Block.atom 2).seq (Block.atom 2)))) p base exits →
      Executes (step p)
        (entry (repBlock1 d ((Block.atom 5).seq ((Block.atom 2).seq (Block.atom 2)))) base exits,
          (l, none, List.replicate (2 * d) none ++ r))
        (3 * d)
        (exits 0, ((List.replicate d [none, some true]).flatten ++ l, none, r)) := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _; exact Executes.refl _
  | succ d ih =>
      intro l r base exits hinst
      dsimp only [repBlock1] at hinst ⊢
      have hcell_pos : 0 < ((Block.atom 5).seq ((Block.atom 2).seq (Block.atom 2))).len := by
        simp [Block.seq_len]
      rw [entry_seq, entry_of_pos hcell_pos]
      have hstep := hinst.seq_left (Or.inl Nat.zero_lt_one)
      have h22_pos : 0 < ((Block.atom 2).seq (Block.atom 2)).len := by simp [Block.seq_len]
      have s1 := Block.atom_exec (hstep.seq_left (Or.inr h22_pos))
        (rfl : action 5 (l, none, none :: none :: (List.replicate (2 * d) none ++ r)) =
          some (l, some true, none :: none :: (List.replicate (2 * d) none ++ r)))
      rw [exits1_app, entry_of_pos h22_pos] at s1
      have s2 := Block.atom_exec (hstep.seq_right.seq_left (Or.inr (by decide : 0 < (Block.atom 2).len)))
        (rfl : action 2 (l, some true, none :: none :: (List.replicate (2 * d) none ++ r)) =
          some (some true :: l, none, none :: (List.replicate (2 * d) none ++ r)))
      rw [exits1_app, entry_of_pos (by decide : 0 < (Block.atom 2).len)] at s2
      have s3 := Block.atom_exec hstep.seq_right.seq_right
        (rfl : action 2 (some true :: l, none, none :: (List.replicate (2 * d) none ++ r)) =
          some (none :: some true :: l, none, List.replicate (2 * d) none ++ r))
      rw [exits1_app] at s3
      have s4 := ih (none :: some true :: l) r _ _ hinst.seq_right
      have hrep2 : List.replicate (2 * (d + 1)) (none : Symbol) ++ r =
          none :: none :: (List.replicate (2 * d) none ++ r) := by
        rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
        rfl
      rw [hrep2]
      have hcomb := execComp s1 (execComp s2 (execComp s3 s4))
      rw [show 1 + (1 + (1 + 3 * d)) = 3 * (d + 1) by omega,
        flatten_replicate_pair_cons d none (some true) l] at hcomb
      exact hcomb

private theorem initEmptyRegs12_pos : 0 < initEmptyRegs12.len := by
  dsimp only [initEmptyRegs12]; simp [Block.seq_len, repBlock1]

/-- Exact `62`-step execution theorem for `initEmptyRegs12`, establishing `stLeftTape` with `12`
empty registers and `M = 2` guard blanks while leaving `R` untouched. -/
private theorem initEmptyRegs12_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed initEmptyRegs12 p base exits) (R : List Symbol) :
    Executes (step p) (base, ([], none, R)) 62
      (exits 0, stLeftTape (List.replicate 12 []) 2 R) := by
  dsimp only [initEmptyRegs12] at hinst
  have h1 := repAtom1_nil_exec 25 R base _ (hinst.seq_left (Or.inl Nat.zero_lt_one))
  rw [entry_of_pos (by decide : 0 < (repBlock1 25 (Block.atom 1)).len), exits1_app] at h1
  have h2 := repAtom2_none_exec 2 [] (List.replicate 23 none ++ R) _ _
    (hinst.seq_right.seq_left (Or.inl Nat.zero_lt_one))
  rw [exits1_app] at h2
  have h3 := repEmptyRegCell_exec 11 (List.replicate 2 none) (none :: R) _ _
    (hinst.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one))
  rw [exits1_app, entry_of_pos (by decide : 0 < ((Block.atom 5).seq (Block.atom 2)).len)] at h3
  have htail := hinst.seq_right.seq_right.seq_right
  have s4 := Block.atom_exec (htail.seq_left (Or.inr (by decide : 0 < (Block.atom 2).len)))
    (rfl : action 5 ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none,
      none, none :: R) =
      some ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none,
        some true, none :: R))
  rw [exits1_app, entry_of_pos (by decide : 0 < (Block.atom 2).len)] at s4
  have s5 := Block.atom_exec htail.seq_right
    (rfl : action 2 ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none,
      some true, none :: R) =
      some (some true :: ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none),
        none, R))
  rw [show List.replicate 25 (none : Symbol) ++ R =
      List.replicate 2 none ++ (List.replicate 23 none ++ R) by
    rw [← List.append_assoc, ← List.replicate_add]] at h1
  rw [show List.replicate 23 (none : Symbol) ++ R =
      List.replicate (2 * 11) none ++ (none :: R) by
    have : List.replicate 23 (none : Symbol) = List.replicate 22 none ++ [none] := by decide
    rw [this, List.append_assoc]; rfl] at h2
  have hcomb := execComp h1 (execComp h2 (execComp h3 (execComp s4 s5)))
  have hst : (some true :: ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none),
      none, R) = stLeftTape (List.replicate 12 []) 2 R := by
    have hL : some true :: ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none) =
        stEncodeLeft (stWords (List.replicate 12 [])) ++ List.replicate 2 none := by
      decide
    simp only [stLeftTape, hL]
  exact hst ▸ hcomb

/-- Convenience register names for `LStackBlock 12`. -/
private abbrev q0 : Fin 12 := ⟨0, by decide⟩
private abbrev q1 : Fin 12 := ⟨1, by decide⟩
private abbrev q2 : Fin 12 := ⟨2, by decide⟩
private abbrev q3 : Fin 12 := ⟨3, by decide⟩
private abbrev q4 : Fin 12 := ⟨4, by decide⟩
private abbrev q5 : Fin 12 := ⟨5, by decide⟩
private abbrev q6 : Fin 12 := ⟨6, by decide⟩
private abbrev q7 : Fin 12 := ⟨7, by decide⟩
private abbrev q8 : Fin 12 := ⟨8, by decide⟩
private abbrev q9 : Fin 12 := ⟨9, by decide⟩
private abbrev q10 : Fin 12 := ⟨10, by decide⟩
private abbrev q11 : Fin 12 := ⟨11, by decide⟩

/-- Helper constructors for 12-register `List Word` snapshots. -/
private abbrev mkRegs12 (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : Word) : List Word :=
  [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]

private theorem mkRegs12_totalLen (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : Word) :
    regsTotalLen (mkRegs12 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11) =
      w0.length + w1.length + w2.length + w3.length + w4.length + w5.length +
        w6.length + w7.length + w8.length + w9.length + w10.length + w11.length := by
  simp only [regsTotalLen]
  omega

private theorem r12_lt {rs : List Word} (h : rs.length = 12) {i : Nat} (hi : i < 12 := by decide) :
    i < rs.length := h.symm ▸ hi

/-- Pops a single bit from `r` discarding the result (no-op if empty). -/
private def sbPopDrop {k : Nat} (r : Fin k) : LStackBlock k 1 :=
  .retarget (.pop r) (fun _ => 0)

private theorem sbPopDrop_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (sbPopDrop r)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 4 * regsTotalLen regs + 16 * k + 25, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val (regs[r.val]'(hlen.symm ▸ r.isLt)).tail) M' R) := by
  obtain ⟨t, ht, M', hM', s⟩ := lstack_pop_exec r (lstack_retarget_exec _ _ hinst) regs hlen M hM R
  exact ⟨t, ht, M', hM', s⟩

/-- Reads `encodeDelimX x` from the right tape `R = (encodeDelimX x ++ y).map some` into `rX`
(leaving `rX = x.reverse ++ old_rX` and `R = y.map some`) without ever inspecting `y`. -/
private def readDelimXBlock {k : Nat} (rX rTmp : Fin k) : LStackBlock k 1 :=
  .loop
    (.seq3 (.popInput rTmp)
      (.jump 0)
      (.seq (sbPopDrop rTmp)
        (.seq (.retarget (.popInput rTmp) (fun _ => 0))
          (.seq (sbPopDrop rTmp) (.jump 0))))
      (.seq (sbPopDrop rTmp)
        (.seq (.retarget (.popInput rX) (fun _ => 0)) (.jump 1))))

private theorem readDelimXBlock_exec {k : Nat} {rX rTmp : Fin k} (hne : rX ≠ rTmp)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (readDelimXBlock rX rTmp)) p base exits)
    (regs : List Word) (hlen : regs.length = k)
    (htmp : regs[rTmp.val]'(hlen.symm ▸ rTmp.isLt) = [])
    (M : Nat) (hM : 2 ≤ M) (x y : Word) :
    let T := regsTotalLen regs + x.length + 1
    ∃ t ≤ (x.length + 1) * (25 * T + 70 * k + 120), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M ((bmPairWord x y).map some)) t
        (exits 0, stLeftTape (regs.set rX.val (x.reverse ++ regs[rX.val]'(hlen.symm ▸ rX.isLt)))
          M' (y.map some)) := by
  dsimp only
  let T := regsTotalLen regs + x.length + 1
  let w0 := regs[rX.val]'(hlen.symm ▸ rX.isLt)
  let stepCost := 25 * T + 70 * k + 120
  let inv : Nat → TapeData → Prop := fun rem td =>
    ∃ (pref suf : Word) (M' : Nat),
      pref ++ suf = x ∧ suf.length = rem ∧ 2 ≤ M' ∧
      td = stLeftTape (regs.set rX.val (pref.reverse ++ w0)) M' ((bmPairWord suf y).map some)
  let post : TapeData → Prop := fun td =>
    ∃ M' ≥ 2, td = stLeftTape (regs.set rX.val (x.reverse ++ w0)) M' (y.map some)
  have hneVal : rX.val ≠ rTmp.val := fun h => hne (Fin.ext h)
  have hregs_len : ∀ w : Word, (regs.set rX.val w).length = k := fun w => by simp [hlen]
  have hregs_tot : ∀ (pref suf : Word), pref ++ suf = x →
      regsTotalLen (regs.set rX.val (pref.reverse ++ w0)) + 1 ≤ T := by
    intro pref suf hps
    have hplen : pref.length ≤ x.length := by
      have := congrArg List.length hps; simp at this; omega
    have hset : regsTotalLen (regs.set rX.val (pref.reverse ++ w0)) ≤ regsTotalLen regs + pref.length := by
      have hlen_lt : rX.val < regs.length := hlen.symm ▸ rX.isLt
      have hsum : ∀ (l : List Word) (i : Nat) (hi : i < l.length) (u : Word),
          regsTotalLen (l.set i (u ++ l[i]'hi)) = regsTotalLen l + u.length := by
        intro l
        induction l with
        | nil => intro _ hi; cases hi
        | cons hd tl ih =>
            intro i hi u
            cases i with
            | zero => simp [List.set, regsTotalLen]; omega
            | succ i =>
                have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
                simp only [List.set, regsTotalLen, List.getElem_cons_succ, ih i hi' u]
                omega
      have heq := hsum regs rX.val hlen_lt pref.reverse
      rw [List.length_reverse] at heq
      dsimp only [w0]; omega
    dsimp only [T]; omega
  have htmp_eq : ∀ w : Word,
      GetElem.getElem (regs.set rX.val w) rTmp.val ((hregs_len w).symm ▸ rTmp.isLt) = [] := by
    intro w
    let rsW := regs.set rX.val w
    change rsW[rTmp.val]'((hregs_len w).symm ▸ rTmp.isLt) = []
    dsimp only [rsW]
    rw [List.getElem_set_ne hneVal]
    exact htmp
  obtain ⟨tot, htot, tdEnd, hexEnd, M', hM', htdEnd⟩ :=
    lstack_loop_exec _ hinst inv post (fun n => (n + 1) * stepCost)
      (fun n td hB hinv => by
        rcases hinv with ⟨pref, suf, M1, hps, hsufl, hM1, rfl⟩
        cases suf with
        | nil => simp at hsufl
        | cons b suf' =>
            simp only [List.length_cons, Nat.succ.injEq] at hsufl
            obtain ⟨hPopIn, _, _, hBr2⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
            let rs := regs.set rX.val (pref.reverse ++ w0)
            have hT_rs : regsTotalLen rs + 1 ≤ T := hregs_tot pref (b :: suf') hps
            have hPop1 := (lstack_popInput_exec rTmp hPopIn rs (hregs_len _) M1 hM1
              (bmPairWord (b :: suf') y)).2 true (b :: bmPairWord suf' y) rfl
            obtain ⟨t1, ht1, M2, hM2, s1⟩ := hPop1
            simp only [↓reduceIte, exits3_two] at s1
            have htmp1 : rs[rTmp.val]'((hregs_len _).symm ▸ rTmp.isLt) = [] := htmp_eq _
            rw [htmp1] at s1
            let rs1 := rs.set rTmp.val [true]
            have hlen1 : rs1.length = k := by simp [rs1, rs, hlen]
            have hT_rs1 : regsTotalLen rs1 ≤ T := by
              have : regsTotalLen rs1 ≤ regsTotalLen rs + 1 := by
                have hadd : ∀ (l : List Word) (i : Nat) (u : Word),
                    regsTotalLen (l.set i u) ≤ regsTotalLen l + u.length := by
                  intro l; induction l with
                  | nil => intro _ _; simp [regsTotalLen]
                  | cons hd tl ih =>
                      intro i u; cases i with
                      | zero => simp [List.set, regsTotalLen]; omega
                      | succ i => simp [List.set, regsTotalLen]; have := ih i u; omega
                exact hadd rs rTmp.val [true]
              omega
            have hDrop := hBr2.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hDrop
            obtain ⟨t2, ht2, M3, hM3, s2⟩ := sbPopDrop_exec rTmp hDrop rs1 hlen1 M2 hM2
              ((b :: bmPairWord suf' y).map some)
            have hrs1_back : rs1.set rTmp.val (rs1[rTmp.val]'(hlen1.symm ▸ rTmp.isLt)).tail = rs := by
              have hge : rs1[rTmp.val]'(hlen1.symm ▸ rTmp.isLt) = [true] :=
                List.getElem_set_self (by simp [rs, hlen])
              rw [hge]; simp only [List.tail_cons, rs1, List.set_set]
              have hset_self : rs.set rTmp.val [] = rs := by
                apply List.ext_getElem (by simp)
                intro j hj1 hj2
                by_cases hje : rTmp.val = j
                · subst hje; rw [List.getElem_set_self]; exact htmp1.symm
                · rw [List.getElem_set_ne hje]
              exact hset_self
            rw [hrs1_back] at s2
            have hPop2_inst := hBr2.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hPop2_inst
            obtain ⟨t3, ht3, M4, hM4, s3⟩ := (lstack_popInput_exec rX
              (lstack_retarget_exec _ _ hPop2_inst) rs (hregs_len _) M3 hM3
              (b :: bmPairWord suf' y)).2 b (bmPairWord suf' y) rfl
            have hJmp := lstack_jump_exec (k := k) (m := 2) 1 hBr2.seq_right.seq_right
              (stLeftTape (rs.set rX.val (b :: rs[rX.val]'((hregs_len _).symm ▸ rX.isLt))) M4
                ((bmPairWord suf' y).map some))
            simp only [exits2_one] at hJmp
            have hcomb := execComp s1 (execComp s2 (execComp s3 hJmp))
            have hrs_next : rs.set rX.val (b :: rs[rX.val]'((hregs_len _).symm ▸ rX.isLt)) =
                regs.set rX.val ((pref ++ [b]).reverse ++ w0) := by
              have hge : rs[rX.val]'((hregs_len _).symm ▸ rX.isLt) = pref.reverse ++ w0 :=
                List.getElem_set_self (by simp [hlen])
              rw [hge]; simp [rs, List.set_set, List.reverse_append]
            rw [hrs_next] at hcomb
            have hbd_diff : (n + 1 + 1) * stepCost - (n + 1) * stepCost = stepCost := by
              rw [Nat.succ_mul, Nat.add_sub_cancel_left]
            refine ⟨t1 + (t2 + (t3 + 1)), ?_, _, hcomb,
              ⟨pref ++ [b], suf', M4, by simpa [List.append_assoc] using hps, hsufl, hM4, rfl⟩,
              Nat.mul_le_mul_right stepCost (Nat.le_succ _)⟩
            rw [hbd_diff]; dsimp only [stepCost]; omega)
      (fun td hB hinv => by
        rcases hinv with ⟨pref, suf, M1, hps, hsufl, hM1, rfl⟩
        have hsuf_nil : suf = [] := List.length_eq_zero_iff.mp hsufl
        subst hsuf_nil
        have hpx : pref = x := by simpa using hps
        subst pref
        obtain ⟨hPopIn, _, hBr1, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
        let rs := regs.set rX.val (x.reverse ++ w0)
        have hT_rs : regsTotalLen rs + 1 ≤ T := hregs_tot x [] (List.append_nil x)
        have htmp1 : rs[rTmp.val]'((hregs_len _).symm ▸ rTmp.isLt) = [] := htmp_eq _
        obtain ⟨t1, ht1, M2, hM2, s1⟩ := (lstack_popInput_exec rTmp hPopIn rs (hregs_len _) M1 hM1
          (bmPairWord [] y)).2 false (false :: y) rfl
        simp only [Bool.false_eq_true, ↓reduceIte, exits3_one] at s1
        rw [htmp1] at s1
        let rs1 := rs.set rTmp.val [false]
        have hlen1 : rs1.length = k := by simp [rs1, rs, hlen]
        have hT_rs1 : regsTotalLen rs1 ≤ T := by
          have hadd := regsTotalLen_set_le rs rTmp.val [false]
          have h1 : ([false] : Word).length = 1 := rfl
          rw [h1] at hadd
          change regsTotalLen (rs.set rTmp.val [false]) ≤ T
          omega
        have hDrop1 := hBr1.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hDrop1
        obtain ⟨t2, ht2, M3, hM3, s2⟩ := sbPopDrop_exec rTmp hDrop1 rs1 hlen1 M2 hM2 ((false :: y).map some)
        have hrs1_back : rs1.set rTmp.val (rs1[rTmp.val]'(hlen1.symm ▸ rTmp.isLt)).tail = rs := by
          have hge : rs1[rTmp.val]'(hlen1.symm ▸ rTmp.isLt) = [false] :=
            List.getElem_set_self (by simp [rs, hlen])
          rw [hge]; simp only [List.tail_cons, rs1, List.set_set]
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          by_cases hje : rTmp.val = j
          · subst hje; rw [List.getElem_set_self]; exact htmp1.symm
          · rw [List.getElem_set_ne hje]
        rw [hrs1_back] at s2
        have hPop2 := hBr1.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hPop2
        obtain ⟨t3, ht3, M4, hM4, s3⟩ := (lstack_popInput_exec rTmp
          (lstack_retarget_exec _ _ hPop2) rs (hregs_len _) M3 hM3 (false :: y)).2 false y rfl
        rw [htmp1] at s3
        have hDrop2 := hBr1.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hDrop2
        obtain ⟨t4, ht4, M5, hM5, s4⟩ := sbPopDrop_exec rTmp hDrop2 rs1 hlen1 M4 hM4 (y.map some)
        rw [hrs1_back] at s4
        have hJmp := lstack_jump_exec (k := k) (m := 2) 0 hBr1.seq_right.seq_right.seq_right
          (stLeftTape rs M5 (y.map some))
        simp only [exits2_zero] at hJmp
        refine ⟨t1 + (t2 + (t3 + (t4 + 1))), ?_, _,
          execComp s1 (execComp s2 (execComp s3 (execComp s4 hJmp))), M5, hM5, rfl⟩
        simp only [Nat.zero_add, Nat.one_mul]; dsimp only [stepCost]; omega)
      x.length (stLeftTape regs M ((bmPairWord x y).map some))
      ⟨[], x, M, rfl, rfl, hM, by
        have hset : regs.set rX.val ([] ++ w0) = regs := by
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          by_cases hje : rX.val = j
          · subst hje; rw [List.getElem_set_self]; rfl
          · rw [List.getElem_set_ne hje]
        rw [List.reverse_nil, hset]⟩
  rw [htdEnd] at hexEnd
  exact ⟨tot, htot, M', hM', hexEnd⟩

attribute [irreducible] readDelimXBlock

/-- Pushes `encodeDelimX (regs[rZ].reverse)` onto the right tape `R` while draining `rZ := []`. -/
private def pushDelimXBlock {k : Nat} (rZ : Fin k) : LStackBlock k 1 :=
  .seq (.pushRight false) (.seq (.pushRight false) (sbRevPushMarkedPairsRight rZ))

private theorem flatMap_marked_append_ff (z : Word) :
    (z.flatMap fun b => [some true, some b]) ++ [some false, some false] =
      (encodeDelimX z).map some := by
  induction z with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, encodeDelimX, List.map_cons]
      exact congrArg (some true :: some b :: ·) ih

private theorem pushDelimXBlock_exec {k : Nat} (rZ : Fin k) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (pushDelimXBlock rZ)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let z := (regs[rZ.val]'(hlen.symm ▸ rZ.isLt)).reverse
    ∃ t ≤ (z.length + 1) * (18 * regsTotalLen regs + 48 * k + 60), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set rZ.val []) M' ((encodeDelimX z).map some ++ R)) := by
  dsimp only
  have h1 := hinst.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h1
  obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pushRight_exec false h1 regs hlen M hM R
  have h2 := hinst.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h2
  obtain ⟨t2, ht2, M2, hM2, s2⟩ := lstack_pushRight_exec false h2 regs hlen M1 hM1 (some false :: R)
  obtain ⟨t3, ht3, M3, hM3, s3⟩ :=
    sbRevPushMarkedPairsRight_exec rZ hinst.seq_right.seq_right regs hlen M2 hM2 (some false :: some false :: R)
  have hR : ((regs[rZ.val]'(hlen.symm ▸ rZ.isLt)).reverse.flatMap fun b => [some true, some b]) ++
      (some false :: some false :: R) =
      (encodeDelimX (regs[rZ.val]'(hlen.symm ▸ rZ.isLt)).reverse).map some ++ R := by
    rw [← flatMap_marked_append_ff, List.append_assoc]; rfl
  rw [hR] at s3
  refine ⟨t1 + (t2 + t3), ?_, M3, hM3, execComp s1 (execComp s2 s3)⟩
  simp only [List.length_reverse]
  have hmul : (regs[rZ.val]'(hlen.symm ▸ rZ.isLt)).length * (18 * regsTotalLen regs + 48 * k + 56) ≤
      (regs[rZ.val]'(hlen.symm ▸ rZ.isLt)).length * (18 * regsTotalLen regs + 48 * k + 60) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.succ_mul]
  omega

attribute [irreducible] pushDelimXBlock

/-- Two-exit unary prefix splitter: moves leading `true`s from `rSrc` to `rP`; on encountering
`false`, drops that `false` and jumps to exit `1` (leaving `z` in `rSrc`); if `rSrc` empties
before seeing `false`, jumps to exit `0`. -/
private def splitUnaryBlock {k : Nat} (rSrc rP rFlag : Fin k) : LStackBlock k 2 :=
  .seq
    (.loop
      (.seq3 (.pop rSrc)
        (.jump 0)
        (.seq (.push rFlag true) (.jump 0))
        (.seq (.push rP true) (.jump 1))))
    (.seq3 (.pop rFlag) (.jump 0) (.jump 0) (.jump 1))

private theorem splitUnaryBlock_exec {k : Nat} {rSrc rP rFlag : Fin k}
    (hSP : rSrc ≠ rP) (hSF : rSrc ≠ rFlag) (hPF : rP ≠ rFlag)
    {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed (compileLStackBlock (splitUnaryBlock rSrc rP rFlag)) p base exits)
    (regs : List Word) (hlen : regs.length = k)
    (hp0 : regs[rP.val]'(hlen.symm ▸ rP.isLt) = [])
    (hf0 : regs[rFlag.val]'(hlen.symm ▸ rFlag.isLt) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let x := regs[rSrc.val]'(hlen.symm ▸ rSrc.isLt)
    let T := regsTotalLen regs + 2
    ∃ t ≤ (x.length + 2) * (10 * T + 32 * k + 50), ∃ M' ≥ 2,
      match parseUnary x with
      | none =>
          Executes (step p) (base, stLeftTape regs M R) t
            (exits 0, stLeftTape ((regs.set rSrc.val []).set rP.val (List.replicate x.length true)) M' R)
      | some (pv, z) =>
          Executes (step p) (base, stLeftTape regs M R) t
            (exits 1, stLeftTape ((regs.set rSrc.val z).set rP.val (List.replicate pv true)) M' R) := by
  dsimp only
  let x := regs[rSrc.val]'(hlen.symm ▸ rSrc.isLt)
  let T := regsTotalLen regs + 2
  have hSPv : rSrc.val ≠ rP.val := fun h => hSP (Fin.ext h)
  have hSFv : rSrc.val ≠ rFlag.val := fun h => hSF (Fin.ext h)
  have hPFv : rP.val ≠ rFlag.val := fun h => hPF (Fin.ext h)
  -- Helper: count leading `true`s in `x`.
  let splitSpec : Word → Nat × Option Word := fun w =>
    match parseUnary w with
    | none => (w.length, none)
    | some (pv, z) => (pv, some z)
  have hloop_inst := hinst.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at hloop_inst
  let stepCost := 10 * T + 32 * k + 50
  let mkState (src : Word) (cnt : Nat) (fl : Word) : List Word :=
    ((regs.set rSrc.val src).set rP.val (List.replicate cnt true)).set rFlag.val fl
  have hmk_len : ∀ s c f, (mkState s c f).length = k := fun s c f => by simp [mkState, hlen]
  have hmk_tot : ∀ s c f, s.length + c ≤ x.length → f.length ≤ 1 →
      regsTotalLen (mkState s c f) ≤ T := by
    intro s c f hsc hf
    have h1 := regsTotalLen_set_add regs rSrc.val (hlen.symm ▸ rSrc.isLt) s
    have h2 := regsTotalLen_set_add (regs.set rSrc.val s) rP.val (by simp [hlen]) (List.replicate c true)
    rw [List.getElem_set_ne hSPv, hp0] at h2
    have h3 := regsTotalLen_set_add ((regs.set rSrc.val s).set rP.val (List.replicate c true)) rFlag.val
      (by simp [hlen]) f
    rw [List.getElem_set_ne hPFv, List.getElem_set_ne hSFv, hf0] at h3
    simp only [List.length_nil, List.length_replicate, Nat.add_zero] at h2 h3
    change regsTotalLen (((regs.set rSrc.val s).set rP.val (List.replicate c true)).set rFlag.val f) ≤
      regsTotalLen regs + 2
    have hx_def : x.length = (regs[rSrc.val]'(hlen.symm ▸ rSrc.isLt)).length := rfl
    omega
  -- Count `leadOnes w`: number of leading `true`s before first `false` or end.
  let leadOnes : Word → Nat := fun w => (splitSpec w).1
  have hlead_spec : ∀ w : Word,
      match parseUnary w with
      | none => w = List.replicate w.length true
      | some (pv, z) => w = List.replicate pv true ++ false :: z := by
    intro w
    cases hp : parseUnary w with
    | none =>
        induction w with
        | nil => rfl
        | cons b bs ih =>
            cases b with
            | false => simp [parseUnary] at hp
            | true =>
                have hpb : parseUnary bs = none := by
                  simp only [parseUnary] at hp
                  cases h1 : parseUnary bs with
                  | none => rfl
                  | some p => rw [h1] at hp; simp at hp
                rw [List.length_cons, List.replicate_succ]
                exact congrArg (true :: ·) (ih hpb)
    | some pz =>
        rcases pz with ⟨pv, z⟩
        have hsound := parseUnary_sound w pv z hp
        simpa [unary, List.append_assoc] using hsound
  let inv : Nat → TapeData → Prop := fun rem td =>
    ∃ (cnt : Nat) (src : Word) (M1 : Nat),
      cnt + rem = leadOnes x ∧
      (match parseUnary x with
       | none => src = List.replicate rem true
       | some (_, z) => src = List.replicate rem true ++ false :: z) ∧
      2 ≤ M1 ∧
      td = stLeftTape (mkState src cnt []) M1 R
  let post : TapeData → Prop := fun td =>
    ∃ M1 ≥ 2,
      match parseUnary x with
      | none => td = stLeftTape (mkState [] x.length []) M1 R
      | some (pv, z) => td = stLeftTape (mkState z pv [true]) M1 R
  obtain ⟨tL, htL, tdMid, hexMid, M1, hM1, hMid⟩ :=
    lstack_loop_exec _ hloop_inst inv post (fun n => (n + 1) * stepCost)
      (fun n td hB hinv => by
        rcases hinv with ⟨cnt, src, M0, hcr, hsrc, hM0, rfl⟩
        have hsrc_cons : ∃ src', src = true :: src' ∧
            (match parseUnary x with
             | none => src' = List.replicate n true
             | some (_, z) => src' = List.replicate n true ++ false :: z) := by
          cases hp : parseUnary x with
          | none =>
              rw [hp] at hsrc
              exact ⟨List.replicate n true, by simpa [List.replicate_succ] using hsrc, rfl⟩
          | some pz =>
              rw [hp] at hsrc
              exact ⟨List.replicate n true ++ false :: pz.2,
                by simpa [List.replicate_succ] using hsrc, rfl⟩
        rcases hsrc_cons with ⟨src', rfl, hsrc'⟩
        obtain ⟨hPop, _, _, hBr2⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
        have hlen_c : (true :: src').length + cnt ≤ x.length := by
          cases hp : parseUnary x with
          | none =>
              have hx := hlead_spec x; rw [hp] at hx hsrc'
              have hl : leadOnes x = x.length := by dsimp only [leadOnes, splitSpec]; rw [hp]
              rw [hsrc']; simp; omega
          | some pz =>
              have hx := hlead_spec x; rw [hp] at hx hsrc'
              have hl : leadOnes x = pz.1 := by dsimp only [leadOnes, splitSpec]; rw [hp]
              have hxlen := congrArg List.length hx
              simp only [List.length_append, List.length_replicate, List.length_cons] at hxlen
              rw [hsrc']; simp; omega
        have hT0 : regsTotalLen (mkState (true :: src') cnt []) ≤ T := hmk_tot _ _ _ hlen_c (by simp)
        let st0 := mkState (true :: src') cnt []
        obtain ⟨t1, ht1, M2, hM2, s1⟩ := lstack_pop_exec rSrc hPop st0
          (hmk_len _ _ _) M0 hM0 R
        have hgSrc : st0[rSrc.val]'((hmk_len _ _ _).symm ▸ rSrc.isLt) = true :: src' := by
          dsimp only [st0, mkState]
          rw [List.getElem_set_ne hSFv.symm, List.getElem_set_ne hSPv.symm, List.getElem_set_self]
        rw [hgSrc] at s1
        simp only [List.tail_cons, exits3_two] at s1
        have hrs1 : st0.set rSrc.val src' = mkState src' cnt [] := by
          dsimp only [st0, mkState]
          rw [List.set_comm _ _ hSFv.symm, List.set_comm _ _ hSPv.symm, List.set_set]
        rw [hrs1] at s1
        have hPush := hBr2.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hPush
        let st1 := mkState src' cnt []
        obtain ⟨t2, ht2, M3, hM3, s2⟩ := lstack_push_exec rP true hPush st1
          (hmk_len _ _ _) M2 hM2 R
        have hgP : st1[rP.val]'((hmk_len _ _ _).symm ▸ rP.isLt) = List.replicate cnt true := by
          dsimp only [st1, mkState]
          rw [List.getElem_set_ne hPFv.symm, List.getElem_set_self]
        rw [hgP] at s2
        have hrs2 : st1.set rP.val (true :: List.replicate cnt true) = mkState src' (cnt + 1) [] := by
          dsimp only [st1, mkState]
          rw [List.set_comm _ _ hPFv.symm, List.set_set, ← List.replicate_succ]
        rw [hrs2] at s2
        have hJmp := lstack_jump_exec (k := k) (m := 2) 1 hBr2.seq_right
          (stLeftTape (mkState src' (cnt + 1) []) M3 R)
        simp only [exits2_one] at hJmp
        have hT1 : regsTotalLen st1 ≤ T :=
          hmk_tot _ _ _ (by simp at hlen_c; omega) (by simp)
        have hdiff : (n + 1 + 1) * stepCost - (n + 1) * stepCost = stepCost := by
          rw [Nat.succ_mul, Nat.add_sub_cancel_left]
        refine ⟨t1 + (t2 + 1), ?_, _, execComp s1 (execComp s2 hJmp),
          ⟨cnt + 1, src', M3, by omega, hsrc', hM3, rfl⟩,
          Nat.mul_le_mul_right stepCost (Nat.le_succ _)⟩
        rw [hdiff]; dsimp only [stepCost, st0, st1] at *; omega)
      (fun td hB hinv => by
        rcases hinv with ⟨cnt, src, M0, hcr, hsrc, hM0, rfl⟩
        obtain ⟨hPop, hBr0, hBr1, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
        cases hp : parseUnary x with
        | none =>
            rw [hp] at hsrc
            have hsrc_nil : src = [] := by simpa using hsrc
            subst hsrc_nil
            have hcnt : cnt = x.length := by
              have : leadOnes x = x.length := by dsimp only [leadOnes, splitSpec]; rw [hp]
              omega
            subst cnt
            let st0 := mkState [] x.length []
            have hT0 : regsTotalLen st0 ≤ T := hmk_tot _ _ _ (by simp) (by simp)
            obtain ⟨t1, ht1, M2, hM2, s1⟩ := lstack_pop_exec rSrc hPop st0
              (hmk_len _ _ _) M0 hM0 R
            have hgSrc : st0[rSrc.val]'((hmk_len _ _ _).symm ▸ rSrc.isLt) = [] := by
              dsimp only [st0, mkState]
              rw [List.getElem_set_ne hSFv.symm, List.getElem_set_ne hSPv.symm, List.getElem_set_self]
            rw [hgSrc] at s1
            simp only [List.tail_nil, exits3_zero] at s1
            have hrs1 : st0.set rSrc.val [] = st0 := by
              dsimp only [st0, mkState]
              rw [List.set_comm _ _ hSFv.symm, List.set_comm _ _ hSPv.symm, List.set_set]
            rw [hrs1] at s1
            have hJmp := lstack_jump_exec (k := k) (m := 2) 0 hBr0 (stLeftTape st0 M2 R)
            simp only [exits2_zero] at hJmp
            refine ⟨t1 + 1, ?_, _, execComp s1 hJmp, M2, hM2, by simp only [hp]; rfl⟩
            simp only [Nat.zero_add, Nat.one_mul]; dsimp only [stepCost]; omega
        | some pz =>
            rcases pz with ⟨pv, z⟩
            rw [hp] at hsrc
            have hsrc_eq : src = false :: z := by simpa using hsrc
            subst hsrc_eq
            have hcnt : cnt = pv := by
              have : leadOnes x = pv := by dsimp only [leadOnes, splitSpec]; rw [hp]
              omega
            subst cnt
            have hxlen : pv + z.length + 1 = x.length := by
              have hx := hlead_spec x; rw [hp] at hx
              have := congrArg List.length hx; simp at this; omega
            let st0 := mkState (false :: z) pv []
            have hT0 : regsTotalLen st0 ≤ T := hmk_tot _ _ _ (by simp; omega) (by simp)
            obtain ⟨t1, ht1, M2, hM2, s1⟩ := lstack_pop_exec rSrc hPop st0
              (hmk_len _ _ _) M0 hM0 R
            have hgSrc : st0[rSrc.val]'((hmk_len _ _ _).symm ▸ rSrc.isLt) = false :: z := by
              dsimp only [st0, mkState]
              rw [List.getElem_set_ne hSFv.symm, List.getElem_set_ne hSPv.symm, List.getElem_set_self]
            rw [hgSrc] at s1
            simp only [List.tail_cons, exits3_one] at s1
            have hrs1 : st0.set rSrc.val z = mkState z pv [] := by
              dsimp only [st0, mkState]
              rw [List.set_comm _ _ hSFv.symm, List.set_comm _ _ hSPv.symm, List.set_set]
            rw [hrs1] at s1
            have hPush := hBr1.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hPush
            let st1 := mkState z pv []
            obtain ⟨t2, ht2, M3, hM3, s2⟩ := lstack_push_exec rFlag true hPush st1
              (hmk_len _ _ _) M2 hM2 R
            have hgF : st1[rFlag.val]'((hmk_len _ _ _).symm ▸ rFlag.isLt) = [] := by
              dsimp only [st1, mkState]; rw [List.getElem_set_self]
            rw [hgF] at s2
            have hrs2 : st1.set rFlag.val [true] = mkState z pv [true] := by
              dsimp only [st1, mkState]; rw [List.set_set]
            rw [hrs2] at s2
            have hJmp := lstack_jump_exec (k := k) (m := 2) 0 hBr1.seq_right
              (stLeftTape (mkState z pv [true]) M3 R)
            simp only [exits2_zero] at hJmp
            have hT1 : regsTotalLen st1 ≤ T := hmk_tot _ _ _ (by omega) (by simp)
            refine ⟨t1 + (t2 + 1), ?_, _, execComp s1 (execComp s2 hJmp), M3, hM3, by simp only [hp]⟩
            simp only [Nat.zero_add, Nat.one_mul]; dsimp only [stepCost]; omega)
      (leadOnes x) (stLeftTape regs M R)
      ⟨0, x, M, Nat.zero_add _, by
        cases hp : parseUnary x with
        | none =>
            have hx := hlead_spec x; rw [hp] at hx
            have hl : leadOnes x = x.length := by dsimp only [leadOnes, splitSpec]; rw [hp]
            rw [hl]; exact hx
        | some pz =>
            have hx := hlead_spec x; rw [hp] at hx
            have hl : leadOnes x = pz.1 := by dsimp only [leadOnes, splitSpec]; rw [hp]
            rw [hl]; exact hx, hM, by
        have heq : mkState x 0 [] = regs := by
          dsimp only [mkState, List.replicate_zero]
          apply List.ext_getElem (by simp [hlen])
          intro j hj1 hj2
          by_cases h1 : rFlag.val = j
          · subst h1; rw [List.getElem_set_self]; exact hf0.symm
          · rw [List.getElem_set_ne h1]
            by_cases h2 : rP.val = j
            · subst h2; rw [List.getElem_set_self]; exact hp0.symm
            · rw [List.getElem_set_ne h2]
              by_cases h3 : rSrc.val = j
              · subst h3; rw [List.getElem_set_self]
              · rw [List.getElem_set_ne h3]
        rw [heq]⟩
  have hlead_le : leadOnes x ≤ x.length := by
    cases hp : parseUnary x with
    | none => dsimp only [leadOnes, splitSpec]; rw [hp]
    | some pz =>
        have hx := hlead_spec x; rw [hp] at hx
        have hl : leadOnes x = pz.1 := by dsimp only [leadOnes, splitSpec]; rw [hp]
        have := congrArg List.length hx; simp at this; omega
  obtain ⟨hPopF, hF0, _, hF2⟩ := lstack_seq3_parts (by decide : 0 < 2) hinst.seq_right
  have hclean_flag : ∀ s c, mkState s c [] = (regs.set rSrc.val s).set rP.val (List.replicate c true) := by
    intro s c
    dsimp only [mkState]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    by_cases h1 : rFlag.val = j
    · subst h1
      rw [List.getElem_set_self, List.getElem_set_ne hPFv, List.getElem_set_ne hSFv]
      exact hf0.symm
    · rw [List.getElem_set_ne h1]
  cases hp : parseUnary x with
  | none =>
      rw [hp] at hMid; rw [hMid] at hexMid
      let stF := mkState [] x.length []
      have hT1 : regsTotalLen stF ≤ T := hmk_tot _ _ _ (by simp) (by simp)
      obtain ⟨tF, htF, M2, hM2, sF⟩ := lstack_pop_exec rFlag hPopF stF
        (hmk_len _ _ _) M1 hM1 R
      have hgF : stF[rFlag.val]'((hmk_len _ _ _).symm ▸ rFlag.isLt) = [] := by
        dsimp only [stF, mkState]; rw [List.getElem_set_self]
      rw [hgF] at sF
      simp only [List.tail_nil, exits3_zero] at sF
      have hrsF : stF.set rFlag.val [] =
          (regs.set rSrc.val []).set rP.val (List.replicate x.length true) := by
        rw [← hclean_flag]; dsimp only [stF, mkState]; rw [List.set_set]
      rw [hrsF] at sF
      have hJmp := lstack_jump_exec (k := k) (m := 2) 0 hF0
        (stLeftTape ((regs.set rSrc.val []).set rP.val (List.replicate x.length true)) M2 R)
      refine ⟨tL + (tF + 1), ?_, M2, hM2, execComp hexMid (execComp sF hJmp)⟩
      have hleL : (leadOnes x + 1) * stepCost ≤ (x.length + 1) * stepCost :=
        Nat.mul_le_mul_right stepCost (Nat.succ_le_succ hlead_le)
      rw [Nat.succ_mul (x.length + 1) stepCost]; dsimp only [stepCost] at *; omega
  | some pz =>
      rcases pz with ⟨pv, z⟩
      rw [hp] at hMid; rw [hMid] at hexMid
      have hxlen : pv + z.length + 1 = x.length := by
        have hx := hlead_spec x; rw [hp] at hx
        have := congrArg List.length hx; simp at this; omega
      let stF := mkState z pv [true]
      have hT1 : regsTotalLen stF ≤ T := hmk_tot _ _ _ (by omega) (by simp)
      obtain ⟨tF, htF, M2, hM2, sF⟩ := lstack_pop_exec rFlag hPopF stF
        (hmk_len _ _ _) M1 hM1 R
      have hgF : stF[rFlag.val]'((hmk_len _ _ _).symm ▸ rFlag.isLt) = [true] := by
        dsimp only [stF, mkState]; rw [List.getElem_set_self]
      rw [hgF] at sF
      simp only [List.tail_cons, exits3_two] at sF
      have hrsF : stF.set rFlag.val [] =
          (regs.set rSrc.val z).set rP.val (List.replicate pv true) := by
        rw [← hclean_flag]; dsimp only [stF, mkState]; rw [List.set_set]
      rw [hrsF] at sF
      have hJmp := lstack_jump_exec (k := k) (m := 2) 1 hF2
        (stLeftTape ((regs.set rSrc.val z).set rP.val (List.replicate pv true)) M2 R)
      refine ⟨tL + (tF + 1), ?_, M2, hM2, execComp hexMid (execComp sF hJmp)⟩
      have hleL : (leadOnes x + 1) * stepCost ≤ (x.length + 1) * stepCost :=
        Nat.mul_le_mul_right stepCost (Nat.succ_le_succ hlead_le)
      rw [Nat.succ_mul (x.length + 1) stepCost]; dsimp only [stepCost] at *; omega

attribute [irreducible] splitUnaryBlock

/-- Capped unary multiplication: given unary lengths `a = |rA|`, `b = |rB|`, `cap = |rCap|` and
empty `rOut`, computes `rOut := List.replicate (min cap (a * b)) true` while preserving `rA`, `rB`,
`rCap`, and all other registers (scratch registers `rACopy, rS1, rS2, rTmp` start and end empty). -/
private def cappedMulBlock {k : Nat} (rA rB rCap rOut rACopy rS1 rS2 rTmp : Fin k) :
    LStackBlock k 1 :=
  .seq (sbCopy rA rACopy rTmp)
    (.loop
      (.seq3 (.pop rACopy)
        (.jump 0)
        (.seq (sbCopy rB rOut rTmp)
          (.seq3 (sbCopyCmpClr rOut rCap rS1 rS2 rTmp)
            (.jump 1)
            (.seq (sbClear rACopy) (.jump 0))
            (.seq (sbClear rOut) (.seq (sbCopy rCap rOut rTmp) (.seq (sbClear rACopy) (.jump 0))))))
        (.seq (sbCopy rB rOut rTmp)
          (.seq3 (sbCopyCmpClr rOut rCap rS1 rS2 rTmp)
            (.jump 1)
            (.seq (sbClear rACopy) (.jump 0))
            (.seq (sbClear rOut) (.seq (sbCopy rCap rOut rTmp) (.seq (sbClear rACopy) (.jump 0))))))))

private theorem cappedMulBlock_exec {k : Nat}
    {rA rB rCap rOut rACopy rS1 rS2 rTmp : Fin k}
    (_hAB : rA ≠ rB) (_hACap : rA ≠ rCap) (_hAOut : rA ≠ rOut) (hAAC : rA ≠ rACopy)
    (_hAS1 : rA ≠ rS1) (_hAS2 : rA ≠ rS2) (hAT : rA ≠ rTmp)
    (_hBCap : rB ≠ rCap) (hBOut : rB ≠ rOut) (hBAC : rB ≠ rACopy)
    (_hBS1 : rB ≠ rS1) (_hBS2 : rB ≠ rS2) (hBT : rB ≠ rTmp)
    (hCapOut : rCap ≠ rOut) (hCapAC : rCap ≠ rACopy)
    (hCapS1 : rCap ≠ rS1) (hCapS2 : rCap ≠ rS2) (hCapT : rCap ≠ rTmp)
    (hOutAC : rOut ≠ rACopy) (hOutS1 : rOut ≠ rS1) (hOutS2 : rOut ≠ rS2) (hOutT : rOut ≠ rTmp)
    (hACS1 : rACopy ≠ rS1) (hACS2 : rACopy ≠ rS2) (hACT : rACopy ≠ rTmp)
    (hS12 : rS1 ≠ rS2) (hS1T : rS1 ≠ rTmp) (hS2T : rS2 ≠ rTmp)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (cappedMulBlock rA rB rCap rOut rACopy rS1 rS2 rTmp))
      p base exits)
    (regs : List Word) (hlen : regs.length = k)
    (hb_all : regs[rB.val]'(hlen.symm ▸ rB.isLt) =
      List.replicate (regs[rB.val]'(hlen.symm ▸ rB.isLt)).length true)
    (hcap_all : regs[rCap.val]'(hlen.symm ▸ rCap.isLt) =
      List.replicate (regs[rCap.val]'(hlen.symm ▸ rCap.isLt)).length true)
    (hcap_pos : 1 ≤ (regs[rCap.val]'(hlen.symm ▸ rCap.isLt)).length)
    (hout0 : regs[rOut.val]'(hlen.symm ▸ rOut.isLt) = [])
    (hac0 : regs[rACopy.val]'(hlen.symm ▸ rACopy.isLt) = [])
    (hs10 : regs[rS1.val]'(hlen.symm ▸ rS1.isLt) = [])
    (hs20 : regs[rS2.val]'(hlen.symm ▸ rS2.isLt) = [])
    (htmp0 : regs[rTmp.val]'(hlen.symm ▸ rTmp.isLt) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let a := (regs[rA.val]'(hlen.symm ▸ rA.isLt)).length
    let b := (regs[rB.val]'(hlen.symm ▸ rB.isLt)).length
    let cap := (regs[rCap.val]'(hlen.symm ▸ rCap.isLt)).length
    let T := regsTotalLen regs + a + 3 * cap + 2 * b + 10
    ∃ t ≤ (a + 2) * (1000 * T * T + 2000 * T * k + 3000 * T + 2000 * k + 3000), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set rOut.val (List.replicate (min cap (a * b)) true)) M' R) := by
  dsimp only
  set wA := regs[rA.val]'(hlen.symm ▸ rA.isLt)
  set a := wA.length
  set b := (regs[rB.val]'(hlen.symm ▸ rB.isLt)).length
  set cap := (regs[rCap.val]'(hlen.symm ▸ rCap.isLt)).length
  set T := regsTotalLen regs + a + 3 * cap + 2 * b + 10
  have h1 := hinst.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h1
  obtain ⟨t0, ht0, M0, hM0, s0⟩ := sbCopy_exec hAAC hAT hACT h1 regs hlen htmp0 M hM R
  rw [hac0, List.append_nil] at s0
  let stepCost := 1000 * T * T + 2000 * T * k + 3000 * T + 2000 * k + 3000
  have hOutACv : rOut.val ≠ rACopy.val := fun h => hOutAC (Fin.ext h)
  have mkSt_tot : ∀ (rem : Word) (ov : Nat), rem.length ≤ a → ov ≤ cap + b →
      regsTotalLen ((regs.set rACopy.val rem).set rOut.val (List.replicate ov true)) ≤
        regsTotalLen regs + a + cap + b := by
    intro rem ov hrem hov
    have h1s := regsTotalLen_set_add regs rACopy.val (hlen.symm ▸ rACopy.isLt) rem
    rw [hac0, List.length_nil, Nat.add_zero] at h1s
    have h2s := regsTotalLen_set_add (regs.set rACopy.val rem) rOut.val (by simp [hlen])
      (List.replicate ov true)
    rw [List.getElem_set_ne hOutACv.symm, hout0, List.length_nil, Nat.add_zero,
      List.length_replicate] at h2s
    omega
  let inv : Nat → TapeData → Prop := fun remLen td =>
    ∃ (rem : Word) (done : Nat) (M1 : Nat),
      rem.length = remLen ∧ done + remLen = a ∧ done * b ≤ cap ∧ 2 ≤ M1 ∧
      (done * b < cap ∨ remLen = 0) ∧
      td = stLeftTape ((regs.set rACopy.val rem).set rOut.val (List.replicate (done * b) true)) M1 R
  let post : TapeData → Prop := fun td =>
    ∃ M1 ≥ 2, td = stLeftTape (regs.set rOut.val (List.replicate (min cap (a * b)) true)) M1 R
  have hget_ne : ∀ (rem : Word) (ov : Nat) (r : Fin k), r ≠ rOut → r ≠ rACopy →
      GetElem.getElem ((regs.set rACopy.val rem).set rOut.val (List.replicate ov true)) r.val
        (by simp [hlen]) = regs[r.val]'(hlen.symm ▸ r.isLt) := by
    intro rem ov r hr1 hr2
    let rsW := (regs.set rACopy.val rem).set rOut.val (List.replicate ov true)
    change rsW[r.val]'(by simp [rsW, hlen]) = _
    dsimp only [rsW]
    rw [List.getElem_set_ne (fun h => hr1 (Fin.ext h.symm)),
      List.getElem_set_ne (fun h => hr2 (Fin.ext h.symm))]
  have hclean_ac : ∀ (ov : Nat),
      ((regs.set rACopy.val []).set rOut.val (List.replicate ov true)) =
        regs.set rOut.val (List.replicate ov true) := by
    intro ov
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    by_cases h1j : rOut.val = j
    · subst h1j; simp
    · rw [List.getElem_set_ne h1j, List.getElem_set_ne h1j]
      by_cases h2j : rACopy.val = j
      · subst h2j; rw [List.getElem_set_self]; exact hac0.symm
      · rw [List.getElem_set_ne h2j]
  let bodyBranch : LStackBlock k 2 :=
    .seq (sbCopy rB rOut rTmp)
      (.seq3 (sbCopyCmpClr rOut rCap rS1 rS2 rTmp)
        (.jump 1)
        (.seq (sbClear rACopy) (.jump 0))
        (.seq (sbClear rOut) (.seq (sbCopy rCap rOut rTmp) (.seq (sbClear rACopy) (.jump 0)))))
  let loopBase := base + (compileLStackBlock (sbCopy rA rACopy rTmp)).len
  have hrun_step : ∀ (base' : Nat) (n done M1 : Nat) (rem' : Word),
      rem'.length = n → done + (n + 1) = a → done * b < cap → 2 ≤ M1 →
      Installed (compileLStackBlock bodyBranch) p base' (exits2 (exits 0) loopBase) →
      ∃ stepT ≤ 800 * T * T + 1800 * T * k + 2600 * T + 1800 * k + 2600,
        (∃ td', Executes (step p) (base', stLeftTape
            ((regs.set rACopy.val rem').set rOut.val (List.replicate (done * b) true)) M1 R)
          stepT (loopBase, td') ∧ inv n td') ∨
        (∃ td', Executes (step p) (base', stLeftTape
            ((regs.set rACopy.val rem').set rOut.val (List.replicate (done * b) true)) M1 R)
          stepT (exits 0, td') ∧ post td') := by
    intro base' n done M1 rem' hrem' hdn hdb_lt hM1 hBr
    let rs0 := (regs.set rACopy.val rem').set rOut.val (List.replicate (done * b) true)
    have hlen0 : rs0.length = k := by simp [rs0, hlen]
    have hT0 : regsTotalLen rs0 ≤ regsTotalLen regs + a + cap + b :=
      mkSt_tot rem' (done * b) (by omega) (by omega)
    have hCopyB := hBr.seq_left (Or.inr (compileLStackBlock_pos _))
    rw [entry_of_pos (compileLStackBlock_pos _)] at hCopyB
    obtain ⟨tc, htc, M2, hM2, sc⟩ := sbCopy_exec hBOut hBT hOutT hCopyB rs0 hlen0
      (by rw [hget_ne _ _ rTmp hOutT.symm hACT.symm]; exact htmp0) M1 hM1 R
    have hgB0 : rs0[rB.val]'(hlen0.symm ▸ rB.isLt) = List.replicate b true := by
      rw [hget_ne _ _ rB hBOut hBAC]; exact hb_all
    have hgOut0 : rs0[rOut.val]'(hlen0.symm ▸ rOut.isLt) = List.replicate (done * b) true := by
      dsimp only [rs0]; rw [List.getElem_set_self]
    rw [hgB0, hgOut0, ← List.replicate_add] at sc
    have hadd_mul : b + done * b = (done + 1) * b := by ring
    rw [hadd_mul] at sc
    let rs1 := (regs.set rACopy.val rem').set rOut.val (List.replicate ((done + 1) * b) true)
    have hrs1_eq : rs0.set rOut.val (List.replicate ((done + 1) * b) true) = rs1 := by
      dsimp only [rs0, rs1]; rw [List.set_set]
    rw [hrs1_eq] at sc
    have hlen1 : rs1.length = k := by simp [rs1, hlen]
    have hT1 : regsTotalLen rs1 ≤ regsTotalLen regs + a + cap + b :=
      mkSt_tot rem' ((done + 1) * b) (by omega) (by
        have : (done + 1) * b = done * b + b := by ring
        omega)
    obtain ⟨hCmp, hLt, hEq, hGt⟩ := lstack_seq3_parts (by decide : 0 < 2) hBr.seq_right
    obtain ⟨tm, htm, M3, hM3, sm⟩ := sbCopyCmpClr_exec hOutS1 hOutT hS1T hCapS1 hCapS2 hCapT hS2T hS12
      hCmp rs1 hlen1
      (by rw [hget_ne _ _ rS1 hOutS1.symm hACS1.symm]; exact hs10)
      (by rw [hget_ne _ _ rS2 hOutS2.symm hACS2.symm]; exact hs20)
      (by rw [hget_ne _ _ rTmp hOutT.symm hACT.symm]; exact htmp0) M2 hM2 R
    have hlen_out1 : (rs1[rOut.val]'(hlen1.symm ▸ rOut.isLt)).length = (done + 1) * b := by
      dsimp only [rs1]; rw [List.getElem_set_self, List.length_replicate]
    have hlen_cap1 : (rs1[rCap.val]'(hlen1.symm ▸ rCap.isLt)).length = cap := by
      rw [hget_ne _ _ rCap hCapOut hCapAC]
    rw [hlen_out1, hlen_cap1] at sm htm
    have hTdef : T = regsTotalLen regs + a + 3 * cap + 2 * b + 10 := rfl
    have hT1_cmp : regsTotalLen rs1 + (done + 1) * b + cap + 2 ≤ T := by
      have hmul1 : (done + 1) * b = done * b + b := by ring
      have hsum_le : (done + 1) * b ≤ cap + b := by omega
      clear * - hT1 hsum_le hTdef; omega
    have hT0_le : regsTotalLen rs0 ≤ T := by clear * - hT0 hTdef; omega
    have hT1_le : regsTotalLen rs1 ≤ T := by clear * - hT1_cmp; omega
    have hcopy_arith : ∀ (l r tVal kVal : Nat), l ≤ tVal → r ≤ tVal →
        l * (37 * (2 * r) + 98 * kVal + 153) + (8 * (2 * r) + 32 * kVal + 52) ≤
        100 * tVal * tVal + 200 * tVal * kVal + 300 * tVal + 200 * kVal + 300 := by
      intro l r tVal kVal hl hr
      have h1 : l * (37 * (2 * r) + 98 * kVal + 153) ≤ tVal * (74 * tVal + 98 * kVal + 153) :=
        Nat.mul_le_mul hl (by omega)
      have h2 : tVal * (74 * tVal + 98 * kVal + 153) =
          74 * tVal * tVal + 98 * tVal * kVal + 153 * tVal := by ring
      have h3 : 74 * tVal * tVal ≤ 100 * tVal * tVal := Nat.mul_le_mul_right tVal (by omega)
      have h4 : 98 * tVal * kVal ≤ 200 * tVal * kVal := Nat.mul_le_mul_right kVal (by omega)
      omega
    have hclr_arith : ∀ (l r tVal kVal : Nat), l ≤ tVal → r ≤ tVal →
        l * (4 * r + 16 * kVal + 27) + (4 * r + 16 * kVal + 26) ≤
        10 * tVal * tVal + 20 * tVal * kVal + 40 * tVal + 20 * kVal + 30 := by
      intro l r tVal kVal hl hr
      have h1 : l * (4 * r + 16 * kVal + 27) ≤ tVal * (4 * tVal + 16 * kVal + 27) :=
        Nat.mul_le_mul hl (by omega)
      have h2 : tVal * (4 * tVal + 16 * kVal + 27) =
          4 * tVal * tVal + 16 * tVal * kVal + 27 * tVal := by ring
      have h3 : 4 * tVal * tVal ≤ 10 * tVal * tVal := Nat.mul_le_mul_right tVal (by omega)
      have h4 : 16 * tVal * kVal ≤ 20 * tVal * kVal := Nat.mul_le_mul_right kVal (by omega)
      omega
    have hcmp_arith : ∀ (mVal tVal kVal : Nat), mVal + 2 ≤ tVal →
        (mVal + 2) * (175 * mVal + 280 * kVal + 430) ≤
        200 * tVal * tVal + 300 * tVal * kVal + 500 * tVal := by
      intro mVal tVal kVal hm
      have h1 : (mVal + 2) * (175 * mVal + 280 * kVal + 430) ≤
          tVal * (175 * tVal + 280 * kVal + 430) :=
        Nat.mul_le_mul hm (by omega)
      have h2 : tVal * (175 * tVal + 280 * kVal + 430) =
          175 * tVal * tVal + 280 * tVal * kVal + 430 * tVal := by ring
      have h3 : 175 * tVal * tVal ≤ 200 * tVal * tVal := Nat.mul_le_mul_right tVal (by omega)
      have h4 : 280 * tVal * kVal ≤ 300 * tVal * kVal := Nat.mul_le_mul_right kVal (by omega)
      omega
    have htc_bd : tc ≤ 100 * T * T + 200 * T * k + 300 * T + 200 * k + 300 := by
      have hlB : (rs0[rB.val]'(hlen0.symm ▸ rB.isLt)).length ≤ T := by
        rw [hgB0, List.length_replicate]; clear * - hTdef; omega
      exact le_trans htc (hcopy_arith _ _ T k hlB hT0_le)
    have htm_bd : tm ≤ 200 * T * T + 300 * T * k + 500 * T :=
      le_trans htm (hcmp_arith _ T k hT1_cmp)
    by_cases hlt : (done + 1) * b < cap
    · simp only [hlt, ↓reduceIte, exits3_zero] at sm
      have hJmp := lstack_jump_exec (k := k) (m := 2) 1 hLt (stLeftTape rs1 M3 R)
      simp only [exits2_one] at hJmp
      have hstep_sum : ∀ (c1 c2 tVal kVal : Nat),
          c1 ≤ 100 * tVal * tVal + 200 * tVal * kVal + 300 * tVal + 200 * kVal + 300 →
          c2 ≤ 200 * tVal * tVal + 300 * tVal * kVal + 500 * tVal →
          c1 + (c2 + 1) ≤ 800 * tVal * tVal + 1800 * tVal * kVal + 2600 * tVal + 1800 * kVal + 2600 := by
        intro c1 c2 tVal kVal h1 h2
        have hTT : 100 * tVal * tVal + 200 * tVal * tVal ≤ 800 * tVal * tVal := by
          rw [show 100 * tVal * tVal + 200 * tVal * tVal = 300 * tVal * tVal by ring]
          exact Nat.mul_le_mul_right tVal (by omega)
        have hTk : 200 * tVal * kVal + 300 * tVal * kVal ≤ 1800 * tVal * kVal := by
          rw [show 200 * tVal * kVal + 300 * tVal * kVal = 500 * tVal * kVal by ring]
          exact Nat.mul_le_mul_right kVal (by omega)
        omega
      refine ⟨tc + (tm + 1), hstep_sum tc tm T k htc_bd htm_bd,
        Or.inl ⟨stLeftTape rs1 M3 R,
          execComp sc (execComp sm hJmp), rem', done + 1, M3, hrem', by omega, le_of_lt hlt, hM3,
          Or.inl hlt, rfl⟩⟩
    · by_cases heq : (done + 1) * b = cap
      · simp only [heq, lt_irrefl, ↓reduceIte, exits3_one] at sm
        have hClr := hEq.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hClr
        obtain ⟨tcl, htcl, M4, hM4, scl⟩ := sbClear_exec rACopy hClr rs1 hlen1 M3 hM3 R
        rw [exits1_app] at scl
        have hrs_end : rs1.set rACopy.val [] =
            regs.set rOut.val (List.replicate (min cap (a * b)) true) := by
          have hge_ab : cap ≤ a * b := by
            have : (done + 1) * b ≤ a * b := Nat.mul_le_mul_right b (by omega)
            omega
          rw [Nat.min_eq_left hge_ab, ← heq, ← hclean_ac]
          dsimp only [rs1]; rw [List.set_comm _ _ hOutACv, List.set_set]
        rw [hrs_end] at scl
        have hJmp := lstack_jump_exec (k := k) (m := 2) 0 hEq.seq_right
          (stLeftTape (regs.set rOut.val (List.replicate (min cap (a * b)) true)) M4 R)
        simp only [exits2_zero] at hJmp
        have hrem_le_T : (rs1[rACopy.val]'(hlen1.symm ▸ rACopy.isLt)).length ≤ T := by
          dsimp only [rs1]; rw [List.getElem_set_ne hOutACv, List.getElem_set_self]
          clear * - hrem' hdn hTdef; omega
        have htcl_bd : tcl ≤ 10 * T * T + 20 * T * k + 40 * T + 20 * k + 30 :=
          le_trans htcl (hclr_arith _ _ T k hrem_le_T hT1_le)
        have hstep_sum : ∀ (c1 c2 c3 tVal kVal : Nat),
            c1 ≤ 100 * tVal * tVal + 200 * tVal * kVal + 300 * tVal + 200 * kVal + 300 →
            c2 ≤ 200 * tVal * tVal + 300 * tVal * kVal + 500 * tVal →
            c3 ≤ 10 * tVal * tVal + 20 * tVal * kVal + 40 * tVal + 20 * kVal + 30 →
            c1 + (c2 + (c3 + 1)) ≤
              800 * tVal * tVal + 1800 * tVal * kVal + 2600 * tVal + 1800 * kVal + 2600 := by
          intro c1 c2 c3 tVal kVal h1 h2 h3
          have hTT : 100 * tVal * tVal + 200 * tVal * tVal + 10 * tVal * tVal ≤ 800 * tVal * tVal := by
            rw [show 100 * tVal * tVal + 200 * tVal * tVal + 10 * tVal * tVal = 310 * tVal * tVal by ring]
            exact Nat.mul_le_mul_right tVal (by omega)
          have hTk : 200 * tVal * kVal + 300 * tVal * kVal + 20 * tVal * kVal ≤ 1800 * tVal * kVal := by
            rw [show 200 * tVal * kVal + 300 * tVal * kVal + 20 * tVal * kVal = 520 * tVal * kVal by ring]
            exact Nat.mul_le_mul_right kVal (by omega)
          omega
        refine ⟨tc + (tm + (tcl + 1)), hstep_sum tc tm tcl T k htc_bd htm_bd htcl_bd,
          Or.inr ⟨_, execComp sc (execComp sm (execComp scl hJmp)), M4, hM4, rfl⟩⟩
      · have hgt : cap < (done + 1) * b := by omega
        simp only [hlt, heq, ↓reduceIte, exits3_two] at sm
        have hClrO := hGt.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hClrO
        obtain ⟨t1, ht1, M4, hM4, s1⟩ := sbClear_exec rOut hClrO rs1 hlen1 M3 hM3 R
        rw [exits1_app] at s1
        let rs2 := regs.set rACopy.val rem'
        have hrs2_eq : rs1.set rOut.val [] = rs2 := by
          dsimp only [rs1, rs2]; rw [List.set_set]
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          by_cases h1j : rOut.val = j
          · subst h1j; rw [List.getElem_set_self, List.getElem_set_ne hOutACv.symm]; exact hout0.symm
          · rw [List.getElem_set_ne h1j]
        rw [hrs2_eq] at s1
        have hlen2 : rs2.length = k := by simp [rs2, hlen]
        have hT2 : regsTotalLen rs2 ≤ T := by
          have hle := mkSt_tot rem' 0 (by omega) (by omega)
          have hset0 : rs2 = (regs.set rACopy.val rem').set rOut.val (List.replicate 0 true) := by
            rw [← hrs2_eq]; dsimp only [rs1]; rw [List.set_set]; rfl
          rw [hset0]
          exact le_trans hle (by dsimp only [T]; omega)
        have hCpC := hGt.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hCpC
        have hACTv : rACopy.val ≠ rTmp.val := fun h => hACT (Fin.ext h)
        have hCapACv : rCap.val ≠ rACopy.val := fun h => hCapAC (Fin.ext h)
        obtain ⟨t2, ht2, M5, hM5, s2⟩ := sbCopy_exec hCapOut hCapT hOutT hCpC rs2 hlen2
          (by dsimp only [rs2]; rw [List.getElem_set_ne hACTv]; exact htmp0) M4 hM4 R
        rw [exits1_app] at s2
        have hgCap2 : rs2[rCap.val]'(hlen2.symm ▸ rCap.isLt) = List.replicate cap true := by
          dsimp only [rs2]; rw [List.getElem_set_ne hCapACv.symm]; exact hcap_all
        have hgOut2 : rs2[rOut.val]'(hlen2.symm ▸ rOut.isLt) = [] := by
          dsimp only [rs2]; rw [List.getElem_set_ne hOutACv.symm]; exact hout0
        rw [hgCap2, hgOut2, List.append_nil] at s2
        let rs3 := (regs.set rACopy.val rem').set rOut.val (List.replicate cap true)
        have hlen3 : rs3.length = k := by simp [rs3, hlen]
        have hT3 : regsTotalLen rs3 ≤ T :=
          le_trans (mkSt_tot rem' cap (by omega) (by omega)) (by dsimp only [T]; omega)
        have hClrAC := hGt.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hClrAC
        obtain ⟨t3, ht3, M6, hM6, s3⟩ := sbClear_exec rACopy hClrAC rs3 hlen3 M5 hM5 R
        rw [exits1_app] at s3
        have hrs_end : rs3.set rACopy.val [] =
            regs.set rOut.val (List.replicate (min cap (a * b)) true) := by
          have hge_ab : cap ≤ a * b := by
            have : (done + 1) * b ≤ a * b := Nat.mul_le_mul_right b (by omega)
            omega
          rw [Nat.min_eq_left hge_ab, ← hclean_ac]
          dsimp only [rs3]; rw [List.set_comm _ _ hOutACv, List.set_set]
        rw [hrs_end] at s3
        have hJmp := lstack_jump_exec (k := k) (m := 2) 0 hGt.seq_right.seq_right.seq_right
          (stLeftTape (regs.set rOut.val (List.replicate (min cap (a * b)) true)) M6 R)
        simp only [exits2_zero] at hJmp
        have ht1_bd : t1 ≤ 10 * T * T + 20 * T * k + 40 * T + 20 * k + 30 := by
          have hl1 : (rs1[rOut.val]'(hlen1.symm ▸ rOut.isLt)).length ≤ T := by
            rw [hlen_out1]
            have hmul1 : (done + 1) * b = done * b + b := by ring
            clear * - hmul1 hdb_lt hTdef; omega
          exact le_trans ht1 (hclr_arith _ _ T k hl1 hT1_le)
        have ht2_bd : t2 ≤ 100 * T * T + 200 * T * k + 300 * T + 200 * k + 300 := by
          have hcap_le : (rs2[rCap.val]'(hlen2.symm ▸ rCap.isLt)).length ≤ T := by
            rw [hgCap2, List.length_replicate]; clear * - hTdef; omega
          exact le_trans ht2 (hcopy_arith _ _ T k hcap_le hT2)
        have ht3_bd : t3 ≤ 10 * T * T + 20 * T * k + 40 * T + 20 * k + 30 := by
          have hrem_le : (rs3[rACopy.val]'(hlen3.symm ▸ rACopy.isLt)).length ≤ T := by
            dsimp only [rs3]; rw [List.getElem_set_ne hOutACv, List.getElem_set_self]
            clear * - hrem' hdn hTdef; omega
          exact le_trans ht3 (hclr_arith _ _ T k hrem_le hT3)
        have hstep_sum : ∀ (c1 c2 c3 c4 c5 tVal kVal : Nat),
            c1 ≤ 100 * tVal * tVal + 200 * tVal * kVal + 300 * tVal + 200 * kVal + 300 →
            c2 ≤ 200 * tVal * tVal + 300 * tVal * kVal + 500 * tVal →
            c3 ≤ 10 * tVal * tVal + 20 * tVal * kVal + 40 * tVal + 20 * kVal + 30 →
            c4 ≤ 100 * tVal * tVal + 200 * tVal * kVal + 300 * tVal + 200 * kVal + 300 →
            c5 ≤ 10 * tVal * tVal + 20 * tVal * kVal + 40 * tVal + 20 * kVal + 30 →
            c1 + (c2 + (c3 + (c4 + (c5 + 1)))) ≤
              800 * tVal * tVal + 1800 * tVal * kVal + 2600 * tVal + 1800 * kVal + 2600 := by
          intro c1 c2 c3 c4 c5 tVal kVal h1 h2 h3 h4 h5
          have hTT : 100 * tVal * tVal + 200 * tVal * tVal + 10 * tVal * tVal +
              100 * tVal * tVal + 10 * tVal * tVal ≤ 800 * tVal * tVal := by
            rw [show 100 * tVal * tVal + 200 * tVal * tVal + 10 * tVal * tVal +
                100 * tVal * tVal + 10 * tVal * tVal = 420 * tVal * tVal by ring]
            exact Nat.mul_le_mul_right tVal (by omega)
          have hTk : 200 * tVal * kVal + 300 * tVal * kVal + 20 * tVal * kVal +
              200 * tVal * kVal + 20 * tVal * kVal ≤ 1800 * tVal * kVal := by
            rw [show 200 * tVal * kVal + 300 * tVal * kVal + 20 * tVal * kVal +
                200 * tVal * kVal + 20 * tVal * kVal = 740 * tVal * kVal by ring]
            exact Nat.mul_le_mul_right kVal (by omega)
          omega
        refine ⟨tc + (tm + (t1 + (t2 + (t3 + 1)))),
          hstep_sum tc tm t1 t2 t3 T k htc_bd htm_bd ht1_bd ht2_bd ht3_bd,
          Or.inr ⟨_, execComp sc (execComp sm (execComp s1 (execComp s2 (execComp s3 hJmp)))),
            M6, hM6, rfl⟩⟩
  -- Drive the loop by induction on `remLen`, allowing early exit!
  have hloop_run : ∀ (remLen : Nat) (td : TapeData), inv remLen td →
      ∃ tot ≤ (remLen + 1) * stepCost, ∃ td',
        Executes (step p) (loopBase, td) tot
          (exits 0, td') ∧ post td' := by
    have hLoopInst := hinst.seq_right
    have hB : Installed (compileLStackBlock
        (.seq3 (.pop rACopy) (.jump 0) bodyBranch bodyBranch))
        p loopBase (exits2 (exits 0) loopBase) :=
      hLoopInst.loop (compileLStackBlock_pos _)
    have hTdef : T = regsTotalLen regs + a + 3 * cap + 2 * b + 10 := rfl
    intro remLen
    induction remLen with
    | zero =>
        intro td hinv
        rcases hinv with ⟨rem, done, M1, hreml, hda, hdb, hM1, _, rfl⟩
        have hrem_nil : rem = [] := List.length_eq_zero_iff.mp hreml
        subst hrem_nil
        have hda_eq : done = a := by omega
        subst hda_eq
        obtain ⟨hPop, hBr0, _, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
        let rs := (regs.set rACopy.val []).set rOut.val (List.replicate (a * b) true)
        have hlen_rs : rs.length = k := by simp [rs, hlen]
        have hT_rs : regsTotalLen rs ≤ T :=
          le_trans (mkSt_tot [] (a * b) (by omega) (by omega)) (by dsimp only [T]; omega)
        obtain ⟨t1, ht1, M2, hM2, s1⟩ := lstack_pop_exec rACopy hPop rs hlen_rs M1 hM1 R
        have hgAC : rs[rACopy.val]'(hlen_rs.symm ▸ rACopy.isLt) = [] := by
          dsimp only [rs]; rw [List.getElem_set_ne hOutACv, List.getElem_set_self]
        rw [hgAC] at s1
        simp only [List.tail_nil, exits3_zero] at s1
        have hrs_eq : rs.set rACopy.val [] =
            regs.set rOut.val (List.replicate (min cap (a * b)) true) := by
          rw [Nat.min_eq_right hdb, ← hclean_ac]
          dsimp only [rs]; rw [List.set_comm _ _ hOutACv, List.set_set]
        rw [hrs_eq] at s1
        have hJmp := lstack_jump_exec (k := k) (m := 2) 0 hBr0
          (stLeftTape (regs.set rOut.val (List.replicate (min cap (a * b)) true)) M2 R)
        simp only [exits2_zero] at hJmp
        refine ⟨t1 + 1, ?_, _, execComp s1 hJmp, M2, hM2, rfl⟩
        simp only [Nat.zero_add, Nat.one_mul]
        have h0_comb : ∀ (t1v tVal kVal : Nat), t1v ≤ 4 * tVal + 16 * kVal + 25 →
            t1v + 1 ≤ 1000 * tVal * tVal + 2000 * tVal * kVal + 3000 * tVal + 2000 * kVal + 3000 := by
          intro t1v tVal kVal h1v; omega
        exact h0_comb t1 T k (le_trans ht1 (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hT_rs) _) _))
    | succ n ih =>
        intro td hinv
        rcases hinv with ⟨rem, done, M1, hreml, hda, hdb, hM1, hstrict, rfl⟩
        have hdb_lt : done * b < cap := by
          rcases hstrict with hlt | h0
          · exact hlt
          · omega
        cases rem with
        | nil => simp at hreml
        | cons bit rem' =>
            simp only [List.length_cons, Nat.succ.injEq] at hreml
            obtain ⟨hPop, _, hBr1, hBr2⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
            let rs := (regs.set rACopy.val (bit :: rem')).set rOut.val (List.replicate (done * b) true)
            have hlen_rs : rs.length = k := by simp [rs, hlen]
            have hT_rs : regsTotalLen rs ≤ T :=
              le_trans (mkSt_tot (bit :: rem') (done * b) (by simp; omega) (by omega))
                (by dsimp only [T]; omega)
            obtain ⟨t1, ht1, M2, hM2, s1⟩ := lstack_pop_exec rACopy hPop rs hlen_rs M1 hM1 R
            have hgAC : rs[rACopy.val]'(hlen_rs.symm ▸ rACopy.isLt) = bit :: rem' := by
              dsimp only [rs]; rw [List.getElem_set_ne hOutACv, List.getElem_set_self]
            rw [hgAC] at s1
            have hrs_pop : rs.set rACopy.val rem' =
                (regs.set rACopy.val rem').set rOut.val (List.replicate (done * b) true) := by
              dsimp only [rs]; rw [List.set_comm _ _ hOutACv, List.set_set]
            have ht1_T : t1 ≤ 4 * T + 16 * k + 25 :=
              le_trans ht1 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hT_rs) _) _)
            have hstep_comb_gen : ∀ (t1v t2v tVal kVal : Nat),
                t1v ≤ 4 * tVal + 16 * kVal + 25 →
                t2v ≤ 800 * tVal * tVal + 1800 * tVal * kVal + 2600 * tVal + 1800 * kVal + 2600 →
                t1v + t2v ≤ 1000 * tVal * tVal + 2000 * tVal * kVal + 3000 * tVal + 2000 * kVal + 3000 := by
              intro t1v t2v tVal kVal h1v h2v
              have hTT : 800 * tVal * tVal ≤ 1000 * tVal * tVal := Nat.mul_le_mul_right tVal (by omega)
              have hTk : 1800 * tVal * kVal ≤ 2000 * tVal * kVal := Nat.mul_le_mul_right kVal (by omega)
              omega
            cases bit
            · simp only [List.tail_cons, exits3_one] at s1
              rw [hrs_pop] at s1
              obtain ⟨t2, ht2, hres⟩ := hrun_step _ n done M2 rem' hreml hda hdb_lt hM2 hBr1
              have h12 : t1 + t2 ≤ stepCost := hstep_comb_gen t1 t2 T k ht1_T ht2
              rcases hres with ⟨tdMid, s2, hinvMid⟩ | ⟨tdEnd, s2, hpostEnd⟩
              · obtain ⟨t3, ht3, tdEnd, s3, hpost⟩ := ih tdMid hinvMid
                refine ⟨t1 + (t2 + t3), ?_, tdEnd, execComp s1 (execComp s2 s3), hpost⟩
                rw [← Nat.add_assoc, Nat.succ_mul (n + 1) stepCost, Nat.add_comm ((n + 1) * stepCost)]
                exact Nat.add_le_add h12 ht3
              · refine ⟨t1 + t2, ?_, tdEnd, execComp s1 s2, hpostEnd⟩
                rw [Nat.succ_mul (n + 1) stepCost]
                exact le_trans h12 (Nat.le_add_left _ _)
            · simp only [List.tail_cons, exits3_two] at s1
              rw [hrs_pop] at s1
              obtain ⟨t2, ht2, hres⟩ := hrun_step _ n done M2 rem' hreml hda hdb_lt hM2 hBr2
              have h12 : t1 + t2 ≤ stepCost := hstep_comb_gen t1 t2 T k ht1_T ht2
              rcases hres with ⟨tdMid, s2, hinvMid⟩ | ⟨tdEnd, s2, hpostEnd⟩
              · obtain ⟨t3, ht3, tdEnd, s3, hpost⟩ := ih tdMid hinvMid
                refine ⟨t1 + (t2 + t3), ?_, tdEnd, execComp s1 (execComp s2 s3), hpost⟩
                rw [← Nat.add_assoc, Nat.succ_mul (n + 1) stepCost, Nat.add_comm ((n + 1) * stepCost)]
                exact Nat.add_le_add h12 ht3
              · refine ⟨t1 + t2, ?_, tdEnd, execComp s1 s2, hpostEnd⟩
                rw [Nat.succ_mul (n + 1) stepCost]
                exact le_trans h12 (Nat.le_add_left _ _)
  obtain ⟨tL, htL, tdEnd, hexL, M2, hM2, hEnd⟩ := hloop_run a
    (stLeftTape (regs.set rACopy.val wA) M0 R)
    ⟨wA, 0, M0, rfl, Nat.zero_add a, by simp, hM0, Or.inl (by simp; omega), by
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      by_cases h1j : rOut.val = j
      · subst h1j; simp [List.getElem_set_ne hOutACv.symm, hout0]
      · rw [List.getElem_set_ne h1j]⟩
  rw [hEnd] at hexL
  have ht0_bd : t0 ≤ stepCost := by
    have ha_le : a ≤ T := by dsimp only [T]; omega
    have hr_le : regsTotalLen regs ≤ T := by dsimp only [T]; omega
    dsimp only [stepCost]; nlinarith
  refine ⟨t0 + tL, ?_, M2, hM2, execComp s0 hexL⟩
  rw [Nat.succ_mul (a + 1) stepCost, Nat.add_comm ((a + 1) * stepCost)]
  exact Nat.add_le_add ht0_bd htL

attribute [irreducible] cappedMulBlock

/-- Arithmetic identity for iterated capped multiplication: `min cap (min cap u * b) = min cap (u * b)`. -/
private theorem min_mul_min_left (cap u b : Nat) : min cap (min cap u * b) = min cap (u * b) := by
  by_cases hu : u ≤ cap
  · rw [Nat.min_eq_right hu]
  · rw [Nat.min_eq_left (Nat.le_of_not_le hu)]
    cases b with
    | zero => simp
    | succ b =>
        have h1 : cap ≤ cap * (b + 1) := Nat.le_mul_of_pos_right cap (Nat.succ_pos b)
        have h2 : cap ≤ u * (b + 1) := le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_of_not_le hu))
        rw [Nat.min_eq_left h1, Nat.min_eq_left h2]

/-- Iterated capped exponentiation `rOut := List.replicate (min |rCap| (|rBase| ^ d)) true` over
`LStackBlock 12`, using fixed register slots (`rBase = q2`, `rCap = q3`, `rOut = q4`, scratch
`q5..q9`) and keeping all other registers untouched. -/
private def cappedPow12 : Nat → LStackBlock 12 1
  | 0 => .push q4 true
  | d + 1 =>
      .seq (cappedPow12 d)
        (.seq (sbRevMove q4 q5)
          (.seq (cappedMulBlock q5 q2 q3 q4 q6 q7 q8 q9) (sbClear q5)))

private theorem cappedPow12_exec (d : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (cappedPow12 d)) p base exits)
    (regs : List Word) (hlen : regs.length = 12)
    (h2_all : regs[2]'(by omega) = List.replicate (regs[2]'(by omega)).length true)
    (h3_all : regs[3]'(by omega) = List.replicate (regs[3]'(by omega)).length true)
    (hcap_pos : 1 ≤ (regs[3]'(by omega)).length)
    (h4 : regs[4]'(by omega) = []) (h5 : regs[5]'(by omega) = [])
    (h6 : regs[6]'(by omega) = []) (h7 : regs[7]'(by omega) = [])
    (h8 : regs[8]'(by omega) = []) (h9 : regs[9]'(by omega) = [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let b := (regs[2]'(by omega)).length
    let cap := (regs[3]'(by omega)).length
    let T := regsTotalLen regs + 5 * cap + 2 * b + 20
    ∃ t ≤ (d + 1) * (cap + 4) * (1200 * T * T + 30000 * T + 30000), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set 4 (List.replicate (min cap (b ^ d)) true)) M' R) := by
  induction d generalizing base exits with
  | zero =>
      dsimp only
      set b := (regs[2]'(by omega)).length
      set cap := (regs[3]'(by omega)).length
      set T := regsTotalLen regs + 5 * cap + 2 * b + 20
      obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_push_exec q4 true hinst regs hlen M hM R
      rw [h4] at s1
      have hmin : min cap (b ^ 0) = 1 := by
        rw [Nat.pow_zero, Nat.min_eq_right hcap_pos]
      rw [hmin]
      refine ⟨t1, ?_, M1, hM1, s1⟩
      have h1 : 1 * (1200 * T * T + 30000 * T + 30000) ≤
          (0 + 1) * (cap + 4) * (1200 * T * T + 30000 * T + 30000) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : 5 * regsTotalLen regs + 10 * 12 + 15 ≤ 30000 * T + 30000 := by
        have hTge : regsTotalLen regs ≤ T := by dsimp only [T]; omega
        omega
      clear * - ht1 h1 h2; omega
  | succ d ih =>
      dsimp only
      set b := (regs[2]'(by omega)).length
      set cap := (regs[3]'(by omega)).length
      set T := regsTotalLen regs + 5 * cap + 2 * b + 20
      have hRec := hinst.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hRec
      obtain ⟨t1, ht1, M1, hM1, s1⟩ := ih hRec
      let u := min cap (b ^ d)
      let rs1 := regs.set 4 (List.replicate u true)
      have hlen1 : rs1.length = 12 := by simp [rs1, hlen]
      have hu_le : u ≤ cap := Nat.min_le_left _ _
      have hT1 : regsTotalLen rs1 ≤ regsTotalLen regs + cap := by
        have := regsTotalLen_set_add regs 4 (by omega) (List.replicate u true)
        rw [h4, List.length_nil, List.length_replicate, Nat.add_zero] at this
        dsimp only [rs1]; omega
      have hMov := hinst.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hMov
      obtain ⟨t2, ht2, M2, hM2, s2⟩ := sbRevMove_exec (by decide : q4 ≠ q5) hMov rs1 hlen1 M1 hM1 R
      have hg4 : rs1[4]'(by omega) = List.replicate u true := by simp [rs1]
      have hg5 : rs1[5]'(by omega) = [] := by simp [rs1, h5]
      rw [hg4, hg5, List.reverse_replicate, List.append_nil] at s2
      let rs2 := regs.set 5 (List.replicate u true)
      have hrs2_eq : (rs1.set 4 []).set 5 (List.replicate u true) = rs2 := by
        dsimp only [rs1, rs2]
        rw [List.set_set]
        have h4_self : regs.set 4 [] = regs := by
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          by_cases h4j : 4 = j
          · subst h4j; rw [List.getElem_set_self]; exact h4.symm
          · rw [List.getElem_set_ne h4j]
        rw [h4_self]
      rw [hrs2_eq] at s2
      have hlen2 : rs2.length = 12 := by simp [rs2, hlen]
      have hT2 : regsTotalLen rs2 ≤ regsTotalLen regs + cap := by
        have := regsTotalLen_set_add regs 5 (by omega) (List.replicate u true)
        rw [h5, List.length_nil, List.length_replicate, Nat.add_zero] at this
        dsimp only [rs2]; omega
      have hMul := hinst.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hMul
      have h2_rs2 : rs2[2]'(by omega) = List.replicate (rs2[2]'(by omega)).length true := by
        dsimp only [rs2]; rw [List.getElem_set_ne (by decide)]; exact h2_all
      have h3_rs2 : rs2[3]'(by omega) = List.replicate (rs2[3]'(by omega)).length true := by
        dsimp only [rs2]; rw [List.getElem_set_ne (by decide)]; exact h3_all
      have h3_pos2 : 1 ≤ (rs2[3]'(by omega)).length := by
        dsimp only [rs2]; rw [List.getElem_set_ne (by decide)]; exact hcap_pos
      obtain ⟨t3, ht3, M3, hM3, s3⟩ := cappedMulBlock_exec (rA := q5) (rB := q2) (rCap := q3)
        (rOut := q4) (rACopy := q6) (rS1 := q7) (rS2 := q8) (rTmp := q9)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hMul rs2 hlen2 h2_rs2 h3_rs2 h3_pos2
        (by simp [rs2, h4]) (by simp [rs2, h6]) (by simp [rs2, h7])
        (by simp [rs2, h8]) (by simp [rs2, h9]) M2 hM2 R
      have hg5_2 : (rs2[5]'(by omega)).length = u := by simp [rs2]
      have hg2_2 : (rs2[2]'(by omega)).length = b := by simp [rs2, b]
      have hg3_2 : (rs2[3]'(by omega)).length = cap := by simp [rs2, cap]
      rw [hg5_2, hg2_2, hg3_2] at s3 ht3
      have hpow_min : min cap (u * b) = min cap (b ^ (d + 1)) := by
        rw [Nat.pow_succ]; exact min_mul_min_left cap (b ^ d) b
      rw [hpow_min] at s3
      let rs3 := rs2.set 4 (List.replicate (min cap (b ^ (d + 1))) true)
      have hlen3 : rs3.length = 12 := by simp [rs3, rs2, hlen]
      have hT3 : regsTotalLen rs3 ≤ regsTotalLen regs + 2 * cap := by
        have := regsTotalLen_set_add rs2 4 (by omega) (List.replicate (min cap (b ^ (d + 1))) true)
        have hg4_2 : rs2[4]'(by omega) = [] := by simp [rs2, h4]
        rw [hg4_2, List.length_nil, List.length_replicate, Nat.add_zero] at this
        have hmin_le : min cap (b ^ (d + 1)) ≤ cap := Nat.min_le_left _ _
        dsimp only [rs3]; omega
      obtain ⟨t4, ht4, M4, hM4, s4⟩ := sbClear_exec q5 hinst.seq_right.seq_right.seq_right
        rs3 hlen3 M3 hM3 R
      have hrs4 : rs3.set 5 [] = regs.set 4 (List.replicate (min cap (b ^ (d + 1))) true) := by
        dsimp only [rs3, rs2]
        rw [List.set_comm _ _ (by decide : 4 ≠ 5), List.set_set]
        have h5_self : regs.set 5 [] = regs := by
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          by_cases h5j : 5 = j
          · subst h5j; rw [List.getElem_set_self]; exact h5.symm
          · rw [List.getElem_set_ne h5j]
        rw [h5_self]
      rw [hrs4] at s4
      have hTmul_le : regsTotalLen rs2 + u + 3 * cap + 2 * b + 10 ≤ T := by dsimp only [T]; omega
      have ht2_bd : t2 ≤ (cap + 4) * (10 * T + 600) := by
        rw [hg4, List.length_replicate] at ht2
        have h1 : regsTotalLen rs1 ≤ T := by dsimp only [T]; omega
        have h2 : u * (9 * regsTotalLen rs1 + 26 * 12 + 41) ≤ cap * (9 * T + 353) :=
          Nat.mul_le_mul hu_le (by omega)
        have h3 : cap * (9 * T + 353) ≤ cap * (10 * T + 600) := Nat.mul_le_mul_left cap (by omega)
        have h4' : 4 * regsTotalLen rs1 + 16 * 12 + 26 ≤ 4 * (10 * T + 600) := by omega
        have h5' : (cap + 4) * (10 * T + 600) = cap * (10 * T + 600) + 4 * (10 * T + 600) := by ring
        omega
      have ht3_bd : t3 ≤ (cap + 4) * (1000 * T * T + 27000 * T + 27000) := by
        have hstep3 : ∀ (mVal tVal : Nat), mVal ≤ tVal →
            1000 * mVal * mVal + 2000 * mVal * 12 + 3000 * mVal + 2000 * 12 + 3000 ≤
            1000 * tVal * tVal + 27000 * tVal + 27000 := by
          intro mVal tVal hmt
          have hsq : 1000 * mVal * mVal ≤ 1000 * tVal * tVal :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hmt) hmt
          omega
        exact le_trans ht3 (Nat.mul_le_mul (by omega) (hstep3 _ _ hTmul_le))
      have ht4_bd : t4 ≤ (cap + 4) * (10 * T + 600) := by
        have hg5_3 : (rs3[5]'(by omega)).length = u := by simp [rs3, rs2]
        rw [hg5_3] at ht4
        have h1 : regsTotalLen rs3 ≤ T := by dsimp only [T]; omega
        have hstep4 : ∀ (uVal capVal rVal tVal : Nat), uVal ≤ capVal → rVal ≤ tVal →
            uVal * (4 * rVal + 16 * 12 + 27) + (4 * rVal + 16 * 12 + 26) ≤
            (capVal + 4) * (10 * tVal + 600) := by
          intro uVal capVal rVal tVal huc hrt
          have h2 : uVal * (4 * rVal + 16 * 12 + 27) ≤ capVal * (10 * tVal + 600) :=
            Nat.mul_le_mul huc (by omega)
          have h3 : (capVal + 4) * (10 * tVal + 600) = capVal * (10 * tVal + 600) + 4 * (10 * tVal + 600) := by
            ring
          omega
        exact le_trans ht4 (hstep4 u cap (regsTotalLen rs3) T hu_le h1)
      have hcomb_step : t2 + t3 + t4 ≤ (cap + 4) * (1200 * T * T + 30000 * T + 30000) := by
        have hcombA : ∀ (cVal tVal : Nat),
            (cVal + 4) * (10 * tVal + 600) + (cVal + 4) * (1000 * tVal * tVal + 27000 * tVal + 27000) +
              (cVal + 4) * (10 * tVal + 600) ≤
            (cVal + 4) * (1200 * tVal * tVal + 30000 * tVal + 30000) := by
          intro cVal tVal
          have hadd : (cVal + 4) * (10 * tVal + 600) +
              (cVal + 4) * (1000 * tVal * tVal + 27000 * tVal + 27000) +
              (cVal + 4) * (10 * tVal + 600) =
              (cVal + 4) * (1000 * tVal * tVal + 27020 * tVal + 28200) := by ring
          rw [hadd]
          apply Nat.mul_le_mul_left
          have hTT : 1000 * tVal * tVal ≤ 1200 * tVal * tVal := Nat.mul_le_mul_right tVal (by omega)
          omega
        exact le_trans (Nat.add_le_add (Nat.add_le_add ht2_bd ht3_bd) ht4_bd) (hcombA cap T)
      refine ⟨t1 + (t2 + (t3 + t4)), ?_, M4, hM4, execComp s1 (execComp s2 (execComp s3 s4))⟩
      have hsplit : (d + 1 + 1) * (cap + 4) * (1200 * T * T + 30000 * T + 30000) =
          (d + 1) * (cap + 4) * (1200 * T * T + 30000 * T + 30000) +
            (cap + 4) * (1200 * T * T + 30000 * T + 30000) := by ring
      rw [hsplit]
      exact Nat.add_le_add ht1 (by omega)

attribute [irreducible] cappedPow12

private theorem regs_elem_le_total (regs : List Word) {i : Nat} (hi : i < regs.length) :
    (regs[i]'hi).length ≤ regsTotalLen regs := by
  induction regs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
      cases i with
      | zero => simp [regsTotalLen]
      | succ i =>
          have := ih (Nat.lt_of_succ_lt_succ hi)
          simp only [List.getElem_cons_succ, regsTotalLen] at this ⊢
          omega

private theorem sbClear12_bound {regs : List Word} {i : Nat} {hi : i < regs.length}
    {t N : Nat} (hN : 10 ≤ N) (hT : regsTotalLen regs ≤ 6 * N)
    (ht : t ≤ (regs[i]'hi).length * (4 * regsTotalLen regs + 16 * 12 + 27) +
      (4 * regsTotalLen regs + 16 * 12 + 26)) :
    t ≤ 300 * N ^ 2 := by
  have hL : (regs[i]'hi).length ≤ 6 * N := le_trans (regs_elem_le_total regs hi) hT
  have h1 : (regs[i]'hi).length * (4 * regsTotalLen regs + 16 * 12 + 27) ≤ 6 * N * (24 * N + 219) :=
    Nat.mul_le_mul hL (by omega)
  have h2 : 4 * regsTotalLen regs + 16 * 12 + 26 ≤ 24 * N + 218 := by omega
  have h3 : t ≤ 6 * N * (24 * N + 219) + (24 * N + 218) := le_trans ht (Nat.add_le_add h1 h2)
  have hN2 : N ^ 2 = N * N := Nat.pow_two N
  clear * - h3 hN hN2; nlinarith

/-! ### Unary-Padded Žák Diagonalizer `padDiagLang k` (`Quasipolynomial NTIME Hierarchy`) -/

/-- **Unary-Padded Žák Diagonalizer (`padDiagLang k`):**
Accepts `x = 1^p ++ [false] ++ z` iff `2 * z.length ≤ (binLen p - 1) ^ (k + 1)` and `diagLang z = true`.
For every `k ≥ 1`, separates `InClockedNTIME (quasipolyBound (k + 1))` from
`InClockedNTIME (quasipolyBound k)` unconditionally over `BinaryMachine.evalCode`. -/
def padDiagLang (k : Nat) (x : Word) : Bool :=
  match parseUnary x with
  | none => false
  | some (p, z) =>
      if 2 * z.length ≤ (binLen p - 1) ^ (k + 1) then
        diagLang z
      else
        false

/-- Upper-bound verification block for `padDiagLang k` (`k ≥ 1`), checking
`2 * |z| ≤ (binLen p - 1)^(k + 1)` in polynomial time without inspecting witness tape `y`, then
restoring `encodeDelimX z` in front of `y` and tail-calling `pDiag`. -/
private def padDiagUpperCheckBlock (k : Nat) : LStackBlock 12 2 :=
  .seq (readDelimXBlock q0 q1)
    (.seq (sbRevMove q0 q1)
      (.seq3 (.retarget (splitUnaryBlock q1 q0 q10) (fun i => if i.val = 0 then 0 else 1))
        (.jump 0)
        (.seq (sbBinLen q0 q2 q5 q6 q7 q8)
          (.seq (sbPopDrop q2)
            (.seq (sbCopy q1 q10 q9)
              (.seq (sbMulTo 2 q10 q3)
                (.seq (.push q3 true)
                  (.seq (cappedPow12 (k + 1))
                    (.seq (sbPopDrop q3)
                      (.seq3 (sbCopyCmpClr q3 q4 q7 q8 q9)
                        (.seq (sbClear q0)
                          (.seq (sbClear q2)
                            (.seq (sbClear q3)
                              (.seq (sbClear q4)
                                (.seq (sbRevMove q1 q0)
                                  (.seq (pushDelimXBlock q0) (.jump 1)))))))
                        (.seq (sbClear q0)
                          (.seq (sbClear q2)
                            (.seq (sbClear q3)
                              (.seq (sbClear q4)
                                (.seq (sbRevMove q1 q0)
                                  (.seq (pushDelimXBlock q0) (.jump 1)))))))
                        (.jump 0)))))))))
        (.jump 0)))

private def padDiagUpperBlock (k : Nat) (pDiag : Program) : Block 0 :=
  (Block.atom 1).seq
    (initEmptyRegs12.seq
      ((compileLStackBlock (padDiagUpperCheckBlock k)).seq2
        (Block.haltBool false)
        ((wipeLeftAndEnterHead 23).seq (tailCallBlock pDiag))))

/-- Exact helper: `binLen p - 1 ≤ log2Shift (p + 1 + r)` for all `p, r : Nat`. -/
private theorem binLen_sub_one_le_log2Shift (p r : Nat) :
    binLen p - 1 ≤ log2Shift (p + 1 + r) := by
  by_cases hp : p = 0
  · simp [hp, binLen]
  · simp only [binLen, hp, ↓reduceIte, Nat.add_sub_cancel, log2Shift]
    exact nat_log2_mono (by omega)

private theorem padDiagUpperBlock_prefix_exec (k : Nat) {pDiag prog : Program}
    (hpDiag_pos : 0 < pDiag.length)
    (hfull : Installed (padDiagUpperBlock k pDiag) prog 0 (fun i => i.elim0)) :
    ∃ (baseRej baseGo : Nat),
      0 < (Block.haltBool false).len ∧
      0 < ((wipeLeftAndEnterHead 23).seq (tailCallBlock pDiag)).len ∧
      Installed (Block.haltBool false) prog baseRej (fun i => i.elim0) ∧
      Installed (wipeLeftAndEnterHead 23) prog baseGo
        (exits1 (entry (tailCallBlock pDiag) (baseGo + (wipeLeftAndEnterHead 23).len) (fun i => i.elim0))) ∧
      Installed (tailCallBlock pDiag) prog (baseGo + (wipeLeftAndEnterHead 23).len) (fun i => i.elim0) ∧
      ∀ (x y : Word),
        ∃ t ≤ (k + 4) * (10000000 * (x.length + 10) ^ 3 + 10000000),
          match parseUnary x with
          | none =>
              ∃ td, Executes (step prog) (initial (bmPairWord x y)) t
                (entry (Block.haltBool false) baseRej (fun i => i.elim0), td)
          | some (pv, z) =>
              if 2 * z.length ≤ (binLen pv - 1) ^ (k + 1) then
                ∃ M' ≥ 2, Executes (step prog) (initial (bmPairWord x y)) t
                  (entry ((wipeLeftAndEnterHead 23).seq (tailCallBlock pDiag)) baseGo (fun i => i.elim0),
                    stLeftTape (List.replicate 12 []) M' ((bmPairWord z y).map some))
              else
                ∃ td, Executes (step prog) (initial (bmPairWord x y)) t
                  (entry (Block.haltBool false) baseRej (fun i => i.elim0), td) := by
  have hH0_pos : 0 < (Block.haltBool false).len := by rw [Block.haltBool_len]; decide
  have hWipe_pos : 0 < ((wipeLeftAndEnterHead 23).seq (tailCallBlock pDiag)).len := by
    rw [Block.seq_len]
    have : 0 < (wipeLeftAndEnterHead 23).len := by decide
    omega
  have hBody2_pos : 0 < ((compileLStackBlock (padDiagUpperCheckBlock k)).seq2
      (Block.haltBool false) ((wipeLeftAndEnterHead 23).seq (tailCallBlock pDiag))).len := by
    rw [Block.seq2_len]
    have h1 := compileLStackBlock_pos (padDiagUpperCheckBlock k)
    omega
  have hInitBody_pos : 0 < (initEmptyRegs12.seq
      ((compileLStackBlock (padDiagUpperCheckBlock k)).seq2
        (Block.haltBool false) ((wipeLeftAndEnterHead 23).seq (tailCallBlock pDiag)))).len := by
    rw [Block.seq_len]; exact lt_of_lt_of_le initEmptyRegs12_pos (Nat.le_add_right _ _)
  have hAtom1 := hfull.seq_left (Or.inr hInitBody_pos)
  have hInit := hfull.seq_right.seq_left (Or.inr hBody2_pos)
  obtain ⟨hChk, hRej, hGo⟩ := hfull.seq_right.seq_right.seq2_parts (Or.inr hH0_pos) (Or.inr hWipe_pos)
  have hWipe := hGo.seq_left (Or.inr hpDiag_pos)
  have hTail := hGo.seq_right
  generalize hbRej : 0 + (Block.atom 1).len + initEmptyRegs12.len +
    (compileLStackBlock (padDiagUpperCheckBlock k)).len = baseRej at hChk hRej hGo hWipe hTail
  generalize hbGo : baseRej + (Block.haltBool false).len = baseGo at hChk hGo hWipe hTail
  clear hbRej hbGo
  let P_pref (n : Nat) : Nat := (k + 4) * (10000000 * (n + 10) ^ 3 + 10000000)
  refine ⟨baseRej, baseGo, hH0_pos, hWipe_pos, hRej, hWipe, hTail, ?_⟩
  have hprefix_exec : ∀ (x y : Word),
      ∃ t ≤ P_pref x.length,
        match parseUnary x with
        | none =>
            ∃ td, Executes (step prog) (initial (bmPairWord x y)) t
              (entry (Block.haltBool false) baseRej (fun i => i.elim0), td)
        | some (pv, z) =>
            if 2 * z.length ≤ (binLen pv - 1) ^ (k + 1) then
              ∃ M' ≥ 2, Executes (step prog) (initial (bmPairWord x y)) t
                (entry ((wipeLeftAndEnterHead 23).seq (tailCallBlock pDiag)) baseGo (fun i => i.elim0),
                  stLeftTape (List.replicate 12 []) M' ((bmPairWord z y).map some))
            else
              ∃ td, Executes (step prog) (initial (bmPairWord x y)) t
                (entry (Block.haltBool false) baseRej (fun i => i.elim0), td) := by
    intro x y
    have hstep0 : Executes (step prog) (initial (bmPairWord x y)) 1
        (0 + (Block.atom 1).len, ([], none, (bmPairWord x y).map some)) := by
      have ha : action 1 (initial (bmPairWord x y)).2 = some ([], none, (bmPairWord x y).map some) := by
        cases hw : bmPairWord x y with
        | nil => cases x <;> simp [bmPairWord, encodeDelimX] at hw
        | cons b bs => rfl
      have s := Block.atom_exec hAtom1 ha
      rwa [exits1_app, entry_of_pos hInitBody_pos] at s
    have hstep1 := initEmptyRegs12_exec hInit ((bmPairWord x y).map some)
    rw [exits1_app, entry_of_pos hBody2_pos] at hstep1
    -- Execute `padDiagUpperCheckBlock k` step-by-step.
    let rs0 := List.replicate 12 ([] : Word)
    have hlen0 : rs0.length = 12 := rfl
    have hT0 : regsTotalLen rs0 = 0 := rfl
    have hRd := hChk.seq_left (Or.inr (compileLStackBlock_pos _))
    rw [entry_of_pos (compileLStackBlock_pos _)] at hRd
    obtain ⟨tR, htR, M1, hM1, sR⟩ := readDelimXBlock_exec (by decide : q0 ≠ q1)
      hRd rs0 hlen0 rfl 2 (le_refl 2) x y
    let rs1 := mkRegs12 x.reverse [] [] [] [] [] [] [] [] [] [] []
    have hrs1 : rs0.set 0 (x.reverse ++ rs0[0]'(r12_lt rfl)) = rs1 := by simp [rs0, rs1]
    rw [hrs1] at sR
    have hRev := hChk.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
    rw [entry_of_pos (compileLStackBlock_pos _)] at hRev
    obtain ⟨tV, htV, M2, hM2, sV⟩ := sbRevMove_exec (by decide : q0 ≠ q1) hRev rs1 rfl M1 hM1 (y.map some)
    let rs2 := mkRegs12 [] x [] [] [] [] [] [] [] [] [] []
    have hrs2 : (rs1.set 0 []).set 1 ((rs1[0]'(r12_lt rfl)).reverse ++ (rs1[1]'(r12_lt rfl))) = rs2 := by
      simp [rs1, rs2]
    rw [hrs2] at sV
    obtain ⟨hSplRet, hSpl0, hSpl1, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hChk.seq_right.seq_right
    obtain ⟨tS, htS, M3, hM3, sS⟩ := splitUnaryBlock_exec (by decide : q1 ≠ q0)
      (by decide : q1 ≠ q10) (by decide : q0 ≠ q10)
      (lstack_retarget_exec _ _ hSplRet) rs2 rfl rfl rfl M2 hM2 (y.map some)
    have hq1_rs2 : ∀ h, rs2[q1.val]'h = x := fun _ => rfl
    rw [hq1_rs2] at sS
    clear hH0_pos hWipe_pos hBody2_pos hInitBody_pos hAtom1 hInit hChk hfull hRej hGo hWipe hTail hpDiag_pos
    cases hp : parseUnary x with
    | none =>
        rw [hp] at sS
        dsimp only at sS
        have hJ := lstack_jump_exec (k := 12) (m := 2) 0 hSpl0
          (stLeftTape ((rs2.set 1 []).set 0 (List.replicate x.length true)) M3 (y.map some))
        simp only [exits2_zero] at hJ
        have hcomb := execComp hstep0 (execComp hstep1 (execComp sR (execComp sV (execComp sS hJ))))
        have htR_bd : tR ≤ (x.length + 1) * (25 * (x.length + 1) + 960) := by
          simpa [hT0] using htR
        have htV_bd : tV ≤ x.length * (9 * x.length + 353) + (4 * x.length + 218) := by
          have : regsTotalLen rs1 = x.length := by rw [mkRegs12_totalLen]; simp
          simpa [rs1, this] using htV
        have htS_bd : tS ≤ (x.length + 2) * (10 * (x.length + 2) + 434) := by
          have : regsTotalLen rs2 = x.length := by rw [mkRegs12_totalLen]; simp
          simpa [rs2, this] using htS
        refine ⟨1 + (62 + (tR + (tV + (tS + 1)))), ?_, _, hcomb⟩
        dsimp only [P_pref]
        have hsq : (x.length + 10) ^ 2 ≤ (x.length + 10) ^ 3 := by
          rw [Nat.pow_succ _ 2]; exact Nat.le_mul_of_pos_right _ (by omega)
        have htwo : (x.length + 10) ^ 2 = (x.length + 10) * (x.length + 10) := Nat.pow_two _
        clear * - htR_bd htV_bd htS_bd hsq htwo; nlinarith
    | some pz =>
        rcases pz with ⟨pv, z⟩
        rw [hp] at sS
        dsimp only at sS
        simp only [show (1 : Fin 2).val ≠ 0 by decide, ↓reduceIte, exits3_one] at sS
        have hxlen : pv + z.length + 1 = x.length := by
          have hs := parseUnary_sound x pv z hp
          have := congrArg List.length hs
          simp [unary_length] at this; omega
        let rs3 := mkRegs12 (List.replicate pv true) z [] [] [] [] [] [] [] [] [] []
        have hrs3 : (rs2.set 1 z).set 0 (List.replicate pv true) = rs3 := rfl
        rw [hrs3] at sS
        have hT3 : regsTotalLen rs3 = pv + z.length := by
          rw [mkRegs12_totalLen]; simp
        have hBL := hSpl1.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hBL
        obtain ⟨tBL, htBL, M4, hM4, sBL⟩ := sbBinLen_exec (rC := q0) (rOut := q2)
          (rP := q5) (rS1 := q6) (rS2 := q7) (rTmp := q8)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hBL rs3 rfl rfl rfl rfl rfl rfl M3 hM3 (y.map some)
        let rs4 := mkRegs12 (List.replicate pv true) z (List.replicate (binLen pv) true) [] [] [] [] [] [] [] [] []
        have hrs4 : rs3.set 2 (List.replicate (binLen pv) true) = rs4 := rfl
        have h0_rs3 : ∀ h, (rs3[q0.val]'h).length = pv := fun _ => List.length_replicate
        rw [h0_rs3] at sBL htBL
        rw [hrs4] at sBL
        have hbl_le : binLen pv ≤ pv + 1 := by
          by_cases hp0 : pv = 0
          · simp [hp0, binLen]
          · simp only [binLen, hp0, ↓reduceIte]
            have := Nat.log2_self_le hp0; have := Nat.lt_two_pow_self (n := Nat.log2 pv); omega
        have hT4 : regsTotalLen rs4 ≤ 2 * x.length + 1 := by
          rw [mkRegs12_totalLen]; simp; omega
        have hPop2 := hSpl1.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hPop2
        obtain ⟨tP2, htP2, M5, hM5, sP2⟩ := sbPopDrop_exec q2 hPop2 rs4 rfl M4 hM4 (y.map some)
        let e1 := binLen pv - 1
        let rs5 := mkRegs12 (List.replicate pv true) z (List.replicate e1 true) [] [] [] [] [] [] [] [] []
        have hrs5 : ∀ h, rs4.set 2 (rs4[q2.val]'h).tail = rs5 := fun _ => by
          have htail : (List.replicate (binLen pv) true).tail = List.replicate e1 true := by
            have hpos : 0 < binLen pv := by
              by_cases h0 : pv = 0 <;> simp [binLen, h0]
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
            dsimp only [e1]; rw [hm]; rfl
          change rs4.set 2 (List.replicate (binLen pv) true).tail = rs5
          rw [htail]; rfl
        rw [hrs5] at sP2
        have hCpZ := hSpl1.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hCpZ
        obtain ⟨tCZ, htCZ, M6, hM6, sCZ⟩ := sbCopy_exec (by decide : q1 ≠ q10)
          (by decide : q1 ≠ q9) (by decide : q10 ≠ q9) hCpZ rs5 rfl rfl M5 hM5 (y.map some)
        let rs6 := mkRegs12 (List.replicate pv true) z (List.replicate e1 true) [] [] [] [] [] [] [] z []
        have hrs6 : ∀ h1 h2, rs5.set 10 (rs5[q1.val]'h1 ++ rs5[q10.val]'h2) = rs6 := fun _ _ => by
          change rs5.set 10 (z ++ []) = rs6
          simp [rs5, rs6]
        rw [hrs6] at sCZ
        have hMul2 := hSpl1.seq_right.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hMul2
        obtain ⟨tM2, htM2, M7, hM7, sM2⟩ := sbMulTo_exec 2 (by decide : q10 ≠ q3) hMul2 rs6 rfl M6 hM6 (y.map some)
        let rs7 := mkRegs12 (List.replicate pv true) z (List.replicate e1 true)
          (List.replicate (2 * z.length) true) [] [] [] [] [] [] [] []
        have hrs7 : ∀ h1 h2, (rs6.set 10 []).set 3
            (List.replicate (2 * (rs6[q10.val]'h1).length) true ++ rs6[q3.val]'h2) = rs7 := fun _ _ => by
          change (rs6.set 10 []).set 3 (List.replicate (2 * z.length) true ++ []) = rs7
          simp [rs6, rs7]
        rw [hrs7] at sM2
        have hP3 := hSpl1.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hP3
        obtain ⟨tP3, htP3, M7a, hM7a, sP3⟩ := lstack_push_exec q3 true hP3 rs7 rfl M7 hM7 (y.map some)
        let rs7a := mkRegs12 (List.replicate pv true) z (List.replicate e1 true)
          (List.replicate (2 * z.length + 1) true) [] [] [] [] [] [] [] []
        have hrs7a : ∀ h, rs7.set 3 (true :: rs7[q3.val]'h) = rs7a := fun _ => by
          change rs7.set 3 (true :: List.replicate (2 * z.length) true) = rs7a
          simp [rs7, rs7a, List.replicate_succ]
        rw [hrs7a] at sP3
        have hPow := hSpl1.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
          (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hPow
        obtain ⟨tPw, htPw, M8, hM8, sPw⟩ := cappedPow12_exec (k + 1) hPow rs7a rfl
          (by simp [rs7a]) (by simp [rs7a]) (by simp [rs7a]) rfl rfl rfl rfl rfl rfl M7a hM7a (y.map some)
        have h2l : ∀ h, (rs7a[q2.val]'h).length = e1 := fun _ => List.length_replicate
        have h3l : ∀ h, (rs7a[q3.val]'h).length = 2 * z.length + 1 := fun _ => List.length_replicate
        rw [h2l, h3l] at sPw htPw
        let capVal := min (2 * z.length + 1) (e1 ^ (k + 1))
        let rs8a := mkRegs12 (List.replicate pv true) z (List.replicate e1 true)
          (List.replicate (2 * z.length + 1) true) (List.replicate capVal true) [] [] [] [] [] [] []
        have hrs8a : rs7a.set 4 (List.replicate capVal true) = rs8a := rfl
        rw [hrs8a] at sPw
        have hD3 := hSpl1.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
          (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hD3
        obtain ⟨tD3, htD3, M8a, hM8a, sD3⟩ := sbPopDrop_exec q3 hD3 rs8a rfl M8 hM8 (y.map some)
        let rs8 := mkRegs12 (List.replicate pv true) z (List.replicate e1 true)
          (List.replicate (2 * z.length) true) (List.replicate capVal true) [] [] [] [] [] [] []
        have hrs8 : ∀ h, rs8a.set 3 (rs8a[q3.val]'h).tail = rs8 := fun _ => by
          change rs8a.set 3 (List.replicate (2 * z.length + 1) true).tail = rs8
          simp [rs8a, rs8, List.replicate_succ]
        rw [hrs8] at sD3
        obtain ⟨hCmp, hLt, hEq, hGt⟩ := lstack_seq3_parts (by decide : 0 < 2)
          hSpl1.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
        obtain ⟨tCm, htCm, M9, hM9, sCm⟩ := sbCopyCmpClr_exec (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          hCmp rs8 rfl rfl rfl rfl M8a hM8a (y.map some)
        have hg3_8 : ∀ h, (rs8[q3.val]'h).length = 2 * z.length := fun _ => List.length_replicate
        have hg4_8 : ∀ h, (rs8[q4.val]'h).length = capVal := fun _ => List.length_replicate
        rw [hg3_8, hg4_8] at sCm htCm
        -- Bound the total prefix time up through `sCm`.
        let N := x.length + 10
        have hN_sq : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ _ 2]; exact Nat.le_mul_of_pos_right _ (by omega)
        have hT5 : regsTotalLen rs5 ≤ 2 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [e1, N]; omega
        have hT6 : regsTotalLen rs6 ≤ 3 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [e1, N]; omega
        have hT7 : regsTotalLen rs7 ≤ 4 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [e1, N]; omega
        have hT7a : regsTotalLen rs7a ≤ 4 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [e1, N]; omega
        have hT8a : regsTotalLen rs8a ≤ 6 * N := by
          rw [mkRegs12_totalLen]; simp; have : capVal ≤ 2 * z.length + 1 := Nat.min_le_left _ _
          dsimp only [e1, N]; omega
        have hT8 : regsTotalLen rs8 ≤ 6 * N := by
          rw [mkRegs12_totalLen]; simp; have : capVal ≤ 2 * z.length + 1 := Nat.min_le_left _ _
          dsimp only [e1, N]; omega
        have hTPow : regsTotalLen rs7a + 5 * (2 * z.length + 1) + 2 * e1 + 20 ≤ 18 * N := by
          dsimp only [e1, N]; omega
        have hpre_sum : 1 + 62 + tR + tV + tS + tBL + tP2 + tCZ + tM2 + tP3 + tPw + tD3 + tCm ≤
            (k + 3) * (10000000 * N ^ 3) := by
          have hN2 : N ^ 2 = N * N := Nat.pow_two N
          have hN3 : N ^ 3 = N * N * N := by ring
          have hN10 : 10 ≤ N := by dsimp only [N]; omega
          have htR_b : tR ≤ 2000 * N ^ 2 := by
            have hT0' : regsTotalLen rs0 = 0 := hT0
            have hxN : x.length + 1 ≤ N := by dsimp only [N]; omega
            clear * - htR hT0' hxN hN2 hN10; rw [hT0'] at htR; nlinarith
          have htV_b : tV ≤ 1000 * N ^ 2 := by
            have hT1' : regsTotalLen rs1 = x.length := by rw [mkRegs12_totalLen]; simp
            have hl1 : ∀ h, (rs1[q0.val]'h).length = x.length := fun _ => List.length_reverse
            have hxN : x.length ≤ N := by dsimp only [N]; omega
            rw [hT1', hl1] at htV
            clear * - htV hxN hN2 hN10; nlinarith
          have htS_b : tS ≤ 1000 * N ^ 2 := by
            have hT2' : regsTotalLen rs2 = x.length := by rw [mkRegs12_totalLen]; simp
            have hl2 : ∀ h, (rs2[q1.val]'h).length = x.length := fun _ => rfl
            have hxN : x.length + 2 ≤ N := by dsimp only [N]; omega
            rw [hT2', hl2] at htS
            clear * - htS hxN hN2 hN10; nlinarith
          have htBL_b : tBL ≤ 50000 * N ^ 3 := by
            have hT_bl : regsTotalLen rs3 + 6 * pv + 5 ≤ 8 * N := by dsimp only [N]; omega
            have h1 : (pv + 2) * (600 * (regsTotalLen rs3 + 6 * pv + 5) * (regsTotalLen rs3 + 6 * pv + 5) +
                800 * (regsTotalLen rs3 + 6 * pv + 5) * 12 + 1500 * (regsTotalLen rs3 + 6 * pv + 5) +
                700 * 12 + 1200) ≤ N * (600 * (8 * N) * (8 * N) + 12000 * (8 * N) + 10000) := by
              apply Nat.mul_le_mul (by dsimp only [N]; omega)
              have hsq' : 600 * (regsTotalLen rs3 + 6 * pv + 5) * (regsTotalLen rs3 + 6 * pv + 5) ≤
                  600 * (8 * N) * (8 * N) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 600 hT_bl) hT_bl
              have hlin1 : 800 * (regsTotalLen rs3 + 6 * pv + 5) * 12 ≤ 10000 * (8 * N) := by
                calc 800 * (regsTotalLen rs3 + 6 * pv + 5) * 12
                    = 9600 * (regsTotalLen rs3 + 6 * pv + 5) := by ring
                  _ ≤ 10000 * (regsTotalLen rs3 + 6 * pv + 5) := Nat.mul_le_mul_right _ (by norm_num)
                  _ ≤ 10000 * (8 * N) := Nat.mul_le_mul_left _ hT_bl
              have hlin2 : 1500 * (regsTotalLen rs3 + 6 * pv + 5) ≤ 2000 * (8 * N) :=
                le_trans (Nat.mul_le_mul_right _ (by norm_num)) (Nat.mul_le_mul_left _ hT_bl)
              have hlin12 : 600 * (regsTotalLen rs3 + 6 * pv + 5) * (regsTotalLen rs3 + 6 * pv + 5) +
                  800 * (regsTotalLen rs3 + 6 * pv + 5) * 12 + 1500 * (regsTotalLen rs3 + 6 * pv + 5) ≤
                  600 * (8 * N) * (8 * N) + 12000 * (8 * N) := by
                have := Nat.add_le_add (Nat.add_le_add hsq' hlin1) hlin2
                rwa [Nat.add_assoc (600 * (8 * N) * (8 * N)), ← Nat.add_mul 10000 2000 (8 * N)] at this
              have hconst : 700 * 12 + 1200 ≤ 10000 := by norm_num
              have htot_bl := Nat.add_le_add hlin12 hconst
              rwa [← Nat.add_assoc] at htot_bl
            clear * - htBL h1 hN3 hN10; nlinarith
          have htP2_b : tP2 ≤ 1000 * N := by clear * - htP2 hT4 hN10; dsimp only [N] at *; omega
          have hzN : z.length ≤ N := by dsimp only [N]; omega
          have htCZ_b : tCZ ≤ 2000 * N ^ 2 := by
            have hl : ∀ h, (rs5[q1.val]'h).length = z.length := fun _ => rfl
            rw [hl] at htCZ
            clear * - htCZ hT5 hzN hN2 hN10; nlinarith
          have htM2_b : tM2 ≤ 2000 * N ^ 2 := by
            have hl : ∀ h, (rs6[q10.val]'h).length = z.length := fun _ => rfl
            rw [hl] at htM2
            clear * - htM2 hT6 hzN hN2 hN10; nlinarith
          have htP3_b : tP3 ≤ 1000 * N := by clear * - htP3 hT7 hN10; omega
          have htD3_b : tD3 ≤ 1000 * N := by clear * - htD3 hT8a hN10; omega
          have htPw_b : tPw ≤ (k + 2) * (9000000 * N ^ 3) := by
            have h1200 : 1200 * (regsTotalLen rs7a + 5 * (2 * z.length + 1) + 2 * e1 + 20) *
                (regsTotalLen rs7a + 5 * (2 * z.length + 1) + 2 * e1 + 20) ≤
                1200 * (18 * N) * (18 * N) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 1200 hTPow) hTPow
            have h1 : (k + 1 + 1) * (2 * z.length + 1 + 4) *
                (1200 * (regsTotalLen rs7a + 5 * (2 * z.length + 1) + 2 * e1 + 20) *
                  (regsTotalLen rs7a + 5 * (2 * z.length + 1) + 2 * e1 + 20) +
                30000 * (regsTotalLen rs7a + 5 * (2 * z.length + 1) + 2 * e1 + 20) + 30000) ≤
                (k + 2) * (2 * N) * (1200 * (18 * N) * (18 * N) + 30000 * (18 * N) + 30000) := by
              apply Nat.mul_le_mul (Nat.mul_le_mul_left (k + 2) (by dsimp only [N]; omega))
              exact Nat.add_le_add (Nat.add_le_add h1200 (Nat.mul_le_mul_left 30000 hTPow)) le_rfl
            have hinner : 2 * N * (1200 * (18 * N) * (18 * N) + 30000 * (18 * N) + 30000) ≤
                9000000 * N ^ 3 := by clear * - hN3 hN10; nlinarith
            calc tPw ≤ (k + 2) * (2 * N) * (1200 * (18 * N) * (18 * N) + 30000 * (18 * N) + 30000) :=
                  le_trans htPw h1
              _ = (k + 2) * (2 * N * (1200 * (18 * N) * (18 * N) + 30000 * (18 * N) + 30000)) := by ring
              _ ≤ (k + 2) * (9000000 * N ^ 3) := Nat.mul_le_mul_left _ hinner
          have htCm_b : tCm ≤ 100000 * N ^ 2 := by
            have h1c : regsTotalLen rs8 + 2 * z.length + capVal + 2 ≤ 11 * N := by
              have : capVal ≤ 2 * z.length + 1 := Nat.min_le_left _ _; dsimp only [N]; omega
            have hmulC := Nat.mul_le_mul h1c (by clear * - h1c; omega :
              175 * (regsTotalLen rs8 + 2 * z.length + capVal) + 280 * 12 + 430 ≤
                175 * (11 * N) + 3790)
            clear * - htCm hmulC hN2 hN10; nlinarith
          have hN3_ge : N ≤ N ^ 3 := le_trans (by clear * - hN2 hN10; nlinarith) hN_sq
          have h1_N3 : 1 ≤ N ^ 3 := le_trans (by clear * - hN10; omega : 1 ≤ N) hN3_ge
          have hmul3 : (k + 3) * (10000000 * N ^ 3) = (k + 2) * (10000000 * N ^ 3) + 10000000 * N ^ 3 := by ring
          have hk2_le : (k + 2) * (9000000 * N ^ 3) ≤ (k + 2) * (10000000 * N ^ 3) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
          clear * - htR_b htV_b htS_b htBL_b htP2_b htCZ_b htM2_b htP3_b htD3_b htPw_b htCm_b
            hN_sq hN3_ge h1_N3 hmul3 hk2_le
          linarith
        by_cases hcond : 2 * z.length ≤ e1 ^ (k + 1)
        · have hcond' : 2 * z.length ≤ (binLen pv - 1) ^ (k + 1) := hcond
          have hcap_ge : 2 * z.length ≤ capVal := Nat.le_min.mpr ⟨by omega, hcond⟩
          have hgo_cleanup : ∀ (baseG : Nat)
              (hG : Installed (compileLStackBlock
                (.seq (sbClear q0) (.seq (sbClear q2) (.seq (sbClear q3) (.seq (sbClear q4)
                  (.seq (sbRevMove q1 q0) (.seq (pushDelimXBlock q0) (.jump 1))))))))
                prog baseG
                (exits2
                  (entry (Block.haltBool false) baseRej (fun i => i.elim0))
                  (entry ((wipeLeftAndEnterHead 23).seq (tailCallBlock pDiag)) baseGo (fun i => i.elim0)))),
              ∃ tG ≤ 10000000 * N ^ 3, ∃ M15 ≥ 2,
                Executes (step prog) (baseG, stLeftTape rs8 M9 (y.map some)) tG
                  (entry ((wipeLeftAndEnterHead 23).seq (tailCallBlock pDiag)) baseGo (fun i => i.elim0),
                    stLeftTape (List.replicate 12 []) M15 ((bmPairWord z y).map some)) := by
            intro baseG hG
            have hC0 := hG.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hC0
            obtain ⟨tc0, htc0, M10, hM10, sc0⟩ := sbClear_exec q0 hC0 rs8 rfl M9 hM9 (y.map some)
            have hC2 := hG.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hC2
            obtain ⟨tc2, htc2, M11, hM11, sc2⟩ := sbClear_exec q2 hC2 (rs8.set 0 []) rfl M10 hM10 (y.map some)
            have hC3 := hG.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hC3
            obtain ⟨tc3, htc3, M12, hM12, sc3⟩ := sbClear_exec q3 hC3
              ((rs8.set 0 []).set 2 []) rfl M11 hM11 (y.map some)
            have hC4 := hG.seq_right.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hC4
            obtain ⟨tc4, htc4, M13, hM13, sc4⟩ := sbClear_exec q4 hC4
              (((rs8.set 0 []).set 2 []).set 3 []) rfl M12 hM12 (y.map some)
            let rsZ := mkRegs12 [] z [] [] [] [] [] [] [] [] [] []
            have hrsZ : ((((rs8.set 0 []).set 2 []).set 3 []).set 4 []) = rsZ := rfl
            rw [hrsZ] at sc4
            have hRvZ := hG.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hRvZ
            obtain ⟨trZ, htrZ, M14, hM14, srZ⟩ :=
              sbRevMove_exec (by decide : q1 ≠ q0) hRvZ rsZ rfl M13 hM13 (y.map some)
            let rsZr := mkRegs12 z.reverse [] [] [] [] [] [] [] [] [] [] []
            have hrsZr : ∀ h1 h2, (rsZ.set 1 []).set 0 ((rsZ[q1.val]'h1).reverse ++ rsZ[q0.val]'h2) = rsZr :=
              fun _ _ => by change (rsZ.set 1 []).set 0 (z.reverse ++ []) = rsZr; simp [rsZ, rsZr]
            rw [hrsZr] at srZ
            have hPushZ := hG.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
              (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hPushZ
            obtain ⟨tpZ, htpZ, M15, hM15, spZ⟩ := pushDelimXBlock_exec q0 hPushZ rsZr rfl M14 hM14 (y.map some)
            have hrevZ : ∀ h, (rsZr[q0.val]'h).reverse = z := fun _ => List.reverse_reverse z
            rw [hrevZ, ← List.map_append] at spZ
            have hrsEmpty : rsZr.set 0 [] = List.replicate 12 [] := rfl
            rw [hrsEmpty] at spZ
            have hJmp1 := lstack_jump_exec (k := 12) (m := 2) 1
              hG.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
              (stLeftTape (List.replicate 12 []) M15 ((bmPairWord z y).map some))
            simp only [exits2_one] at hJmp1
            refine ⟨tc0 + (tc2 + (tc3 + (tc4 + (trZ + (tpZ + 1))))), ?_, M15, hM15,
              execComp sc0 (execComp sc2 (execComp sc3 (execComp sc4 (execComp srZ (execComp spZ hJmp1)))))⟩
            have hN2 : N ^ 2 = N * N := Nat.pow_two N
            have hN10 : 10 ≤ N := by dsimp only [N]; omega
            have hcap_ub : capVal ≤ 2 * z.length + 1 := Nat.min_le_left _ _
            let rs8_0 := rs8.set 0 []
            let rs8_2 := rs8_0.set 2 []
            let rs8_3 := rs8_2.set 3 []
            have hT_c2 : regsTotalLen rs8_0 ≤ 6 * N := by
              rw [show rs8_0 = mkRegs12 [] z (List.replicate e1 true)
                (List.replicate (2 * z.length) true) (List.replicate capVal true) [] [] [] [] [] [] [] from rfl,
                mkRegs12_totalLen]; simp; dsimp only [e1, N]; omega
            have hT_c3 : regsTotalLen rs8_2 ≤ 6 * N := by
              rw [show rs8_2 = mkRegs12 [] z []
                (List.replicate (2 * z.length) true) (List.replicate capVal true) [] [] [] [] [] [] [] from rfl,
                mkRegs12_totalLen]; simp; dsimp only [N]; omega
            have hT_c4 : regsTotalLen rs8_3 ≤ 6 * N := by
              rw [show rs8_3 = mkRegs12 [] z [] []
                (List.replicate capVal true) [] [] [] [] [] [] [] from rfl,
                mkRegs12_totalLen]; simp; dsimp only [N]; omega
            have hT_z : regsTotalLen rsZ ≤ N := by rw [mkRegs12_totalLen]; simp; dsimp only [N]; omega
            have hT_zr : regsTotalLen rsZr ≤ N := by rw [mkRegs12_totalLen]; simp; dsimp only [N]; omega
            have hbc0 : tc0 ≤ 300 * N ^ 2 := sbClear12_bound hN10 hT8 htc0
            have hbc2 : tc2 ≤ 300 * N ^ 2 := sbClear12_bound hN10 hT_c2 htc2
            have hbc3 : tc3 ≤ 300 * N ^ 2 := sbClear12_bound hN10 hT_c3 htc3
            have hbc4 : tc4 ≤ 300 * N ^ 2 := sbClear12_bound hN10 hT_c4 htc4
            have hbrZ : trZ ≤ 1000 * N ^ 2 := by
              have hl : ∀ h, (rsZ[q1.val]'h).length = z.length := fun _ => rfl
              have hzN' : z.length ≤ N := by dsimp only [N]; omega
              rw [hl] at htrZ
              clear * - htrZ hT_z hzN' hN2 hN10; nlinarith
            have hbpZ : tpZ ≤ 1000 * N ^ 2 := by
              have hl : ∀ h, (rsZr[q0.val]'h).reverse.length = z.length := fun _ => by
                change z.reverse.reverse.length = z.length; simp
              have hzN1 : z.length + 1 ≤ N := by dsimp only [N]; omega
              rw [hl] at htpZ
              clear * - htpZ hT_zr hzN1 hN2 hN10; nlinarith
            have h1_N3 : 1 ≤ N ^ 3 := le_trans (by clear * - hN2 hN10; nlinarith : 1 ≤ N ^ 2) hN_sq
            clear * - hbc0 hbc2 hbc3 hbc4 hbrZ hbpZ hN_sq h1_N3
            linarith
          simp only [hcond', ↓reduceIte]
          by_cases hltC : 2 * z.length < capVal
          · simp only [hltC, ↓reduceIte, exits3_zero] at sCm
            obtain ⟨tG, htG, M15, hM15, sG⟩ := hgo_cleanup _ hLt
            have hcomb := execComp hstep0 (execComp hstep1 (execComp sR (execComp sV
              (execComp sS (execComp sBL (execComp sP2 (execComp sCZ (execComp sM2
                (execComp sP3 (execComp sPw (execComp sD3 (execComp sCm sG))))))))))))
            refine ⟨1 + (62 + (tR + (tV + (tS + (tBL + (tP2 + (tCZ + (tM2 +
              (tP3 + (tPw + (tD3 + (tCm + tG)))))))))))), ?_, M15, hM15, hcomb⟩
            change 1 + (62 + (tR + (tV + (tS + (tBL + (tP2 + (tCZ + (tM2 +
              (tP3 + (tPw + (tD3 + (tCm + tG)))))))))))) ≤ (k + 4) * (10000000 * N ^ 3 + 10000000)
            have hsplit : (k + 4) * (10000000 * N ^ 3 + 10000000) =
                (k + 3) * (10000000 * N ^ 3) + 10000000 * N ^ 3 + (k + 4) * 10000000 := by ring
            clear * - hpre_sum htG hsplit; linarith
          · have heqC : 2 * z.length = capVal := by omega
            simp only [heqC, lt_irrefl, ↓reduceIte, exits3_one] at sCm
            obtain ⟨tG, htG, M15, hM15, sG⟩ := hgo_cleanup _ hEq
            have hcomb := execComp hstep0 (execComp hstep1 (execComp sR (execComp sV
              (execComp sS (execComp sBL (execComp sP2 (execComp sCZ (execComp sM2
                (execComp sP3 (execComp sPw (execComp sD3 (execComp sCm sG))))))))))))
            refine ⟨1 + (62 + (tR + (tV + (tS + (tBL + (tP2 + (tCZ + (tM2 +
              (tP3 + (tPw + (tD3 + (tCm + tG)))))))))))), ?_, M15, hM15, hcomb⟩
            change 1 + (62 + (tR + (tV + (tS + (tBL + (tP2 + (tCZ + (tM2 +
              (tP3 + (tPw + (tD3 + (tCm + tG)))))))))))) ≤ (k + 4) * (10000000 * N ^ 3 + 10000000)
            have hsplit : (k + 4) * (10000000 * N ^ 3 + 10000000) =
                (k + 3) * (10000000 * N ^ 3) + 10000000 * N ^ 3 + (k + 4) * 10000000 := by ring
            clear * - hpre_sum htG hsplit; linarith
        · have hcond' : ¬ 2 * z.length ≤ (binLen pv - 1) ^ (k + 1) := hcond
          have hcap_lt : capVal < 2 * z.length := by
            have h1 : e1 ^ (k + 1) < 2 * z.length := by omega
            have h2 : capVal = e1 ^ (k + 1) := Nat.min_eq_right (by omega)
            omega
          have hnotlt : ¬ 2 * z.length < capVal := by omega
          have hnoteq : ¬ 2 * z.length = capVal := by omega
          simp only [hnotlt, hnoteq, ↓reduceIte, exits3_two] at sCm
          have hJmp0 := lstack_jump_exec (k := 12) (m := 2) 0 hGt (stLeftTape rs8 M9 (y.map some))
          simp only [exits2_zero] at hJmp0
          have hcomb := execComp hstep0 (execComp hstep1 (execComp sR (execComp sV
            (execComp sS (execComp sBL (execComp sP2 (execComp sCZ (execComp sM2
              (execComp sP3 (execComp sPw (execComp sD3 (execComp sCm hJmp0))))))))))))
          simp only [hcond', ↓reduceIte]
          refine ⟨1 + (62 + (tR + (tV + (tS + (tBL + (tP2 + (tCZ + (tM2 +
            (tP3 + (tPw + (tD3 + (tCm + 1)))))))))))), ?_, _, hcomb⟩
          change 1 + (62 + (tR + (tV + (tS + (tBL + (tP2 + (tCZ + (tM2 +
            (tP3 + (tPw + (tD3 + (tCm + 1)))))))))))) ≤ (k + 4) * (10000000 * N ^ 3 + 10000000)
          have hlhs : 1 + (62 + (tR + (tV + (tS + (tBL + (tP2 + (tCZ + (tM2 +
              (tP3 + (tPw + (tD3 + (tCm + 1)))))))))))) =
              (1 + 62 + tR + tV + tS + tBL + tP2 + tCZ + tM2 + tP3 + tPw + tD3 + tCm) + 1 := by ring
          have hrhs : (k + 4) * (10000000 * N ^ 3 + 10000000) =
              (k + 3) * (10000000 * N ^ 3) + (10000000 * N ^ 3 + (k + 4) * 10000000) := by ring
          rw [hlhs, hrhs]
          refine Nat.add_le_add hpre_sum (le_trans ?_ (Nat.le_add_left _ _))
          exact le_trans (by norm_num : 1 ≤ 4 * 10000000)
            (Nat.mul_le_mul_right 10000000 (Nat.le_add_left 4 k))
  exact hprefix_exec

attribute [irreducible] padDiagUpperCheckBlock

/-- Upper bound: for every `k ≥ 1`, `padDiagLang k ∈ InClockedNTIME (quasipolyBound (k + 1))`. -/
theorem padDiagLang_inClockedNTIME_quasipoly {k : Nat} (hk : 1 ≤ k) :
    InClockedNTIME (quasipolyBound (k + 1)) (padDiagLang k) := by
  obtain ⟨pDiag, cDiag, hpDiag⟩ := diagLang_in_bm_ntime_2pow
  have hpDiag_pos : 0 < pDiag.length := by
    obtain ⟨b0, hb0⟩ := (hpDiag []).1 []
    exact evaluate_some_program_pos hb0
  obtain ⟨prog, hfull⟩ : ∃ prog : Program,
      Installed (padDiagUpperBlock k pDiag) prog 0 (fun i => i.elim0) :=
    ⟨(padDiagUpperBlock k pDiag).toProgram, Installed.toProgram _⟩
  obtain ⟨baseRej, baseGo, hH0_pos, hWipe_pos, hRej, hWipe, hTail, hprefix_exec⟩ :=
    padDiagUpperBlock_prefix_exec k hpDiag_pos hfull
  clear hfull
  let P_pref (n : Nat) : Nat := (k + 4) * (10000000 * (n + 10) ^ 3 + 10000000)
  -- Absorb small lengths (`n < n₁` and small `z.length < r₀`) into `V.pad`!
  let r₀ := binLen cDiag + 6
  let C_diag_small := cDiag * (2 ^ r₀ + r₀ + 1)
  obtain ⟨n₁, hn₁⟩ := polyBound_le_quasipolyBound_eventually (20 * (k + 4) * 10000000 + 200) 3
  let padVal' := P_pref (max n₁ 20) + C_diag_small + 1000
  have hpad_c : C_diag_small + 1000 ≤ padVal' := by
    dsimp only [padVal']; rw [Nat.add_assoc]; exact Nat.le_add_left _ _
  have hpref_half : ∀ n : Nat, P_pref n + 100 ≤ quasipolyBound (k + 1) n / 2 + padVal' := by
    intro n
    by_cases hge : max n₁ 20 ≤ n
    · have h1 := hn₁ n (le_trans (le_max_left _ _) hge)
      have hqp2 : quasipolyBound 2 n ≤ quasipolyBound (k + 1) n :=
        quasipolyBound_mono_exp (by clear * - hk; omega) n
      have hpoly_ge : 2 * (P_pref n + 100) ≤ polyBound (20 * (k + 4) * 10000000 + 200) 3 n := by
        dsimp only [P_pref, polyBound]
        have hcube : (n + 10) ^ 3 ≤ 8 * (n + 1) ^ 3 := by
          have h10 : n + 10 ≤ 2 * (n + 1) := by
            have hn20 : 20 ≤ n := le_trans (le_max_right _ _) hge
            clear * - hn20; omega
          calc (n + 10) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left h10 3
            _ = 8 * (n + 1) ^ 3 := by ring
        have h1pow : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos n)
        have hp1_le : 10000000 * (n + 10) ^ 3 + 10000000 ≤ 90000000 * (n + 1) ^ 3 := by
          clear * - hcube h1pow; omega
        have hmul_k : 2 * ((k + 4) * (10000000 * (n + 10) ^ 3 + 10000000)) ≤
            (20 * (k + 4) * 10000000 + 200) * (n + 1) ^ 3 := by
          calc 2 * ((k + 4) * (10000000 * (n + 10) ^ 3 + 10000000))
              ≤ 2 * ((k + 4) * (90000000 * (n + 1) ^ 3)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (k + 4) hp1_le)
            _ = 18 * ((k + 4) * 10000000 * (n + 1) ^ 3) := by ring
            _ ≤ 20 * ((k + 4) * 10000000 * (n + 1) ^ 3) := Nat.mul_le_mul_right _ (by decide)
            _ = 20 * (k + 4) * 10000000 * (n + 1) ^ 3 := by ring
            _ ≤ (20 * (k + 4) * 10000000 + 200) * (n + 1) ^ 3 :=
                Nat.mul_le_mul_right _ (Nat.le_add_right _ 200)
        rw [Nat.mul_add 2 _ 100]
        exact Nat.add_le_add hmul_k (Nat.le_add_left 200 _)
      have htot2 : (P_pref n + 100) * 2 ≤ quasipolyBound (k + 1) n := by
        rw [Nat.mul_comm]
        exact le_trans hpoly_ge (le_trans h1 hqp2)
      have hdiv_le : P_pref n + 100 ≤ quasipolyBound (k + 1) n / 2 :=
        Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr htot2
      exact le_trans hdiv_le (Nat.le_add_right _ padVal')
    · have hmono : P_pref n ≤ P_pref (max n₁ 20) := by
        dsimp only [P_pref]
        exact Nat.mul_le_mul_left _ (by
          have hp3 := Nat.pow_le_pow_left (by clear * - hge; omega : n + 10 ≤ max n₁ 20 + 10) 3
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp3) _)
      have hle_pad : P_pref (max n₁ 20) + 100 ≤ padVal' :=
        Nat.add_le_add (Nat.le_add_right _ C_diag_small) (by decide : 100 ≤ 1000)
      exact le_trans (Nat.add_le_add_right hmono 100) (le_trans hle_pad (Nat.le_add_left _ _))
  have hdiag_half : ∀ (pv r : Nat), 2 * r ≤ (binLen pv - 1) ^ (k + 1) →
      cDiag * (2 ^ r + r + 1) ≤ quasipolyBound (k + 1) (pv + r + 1) / 2 + C_diag_small := by
    intro pv r hcond
    by_cases hr : r₀ ≤ r
    · have hc_lt : cDiag < 2 ^ binLen cDiag := lt_two_pow_binLen cDiag
      have hlin : r + 1 ≤ 2 ^ r := by have := Nat.lt_two_pow_self (n := r); clear * - this; omega
      have h2r_le : cDiag * (2 ^ r + r + 1) ≤ 2 ^ (2 * r - 1) := by
        calc cDiag * (2 ^ r + r + 1)
            ≤ cDiag * (2 * 2 ^ r) := Nat.mul_le_mul_left cDiag (by clear * - hlin; omega)
          _ ≤ 2 ^ binLen cDiag * (2 * 2 ^ r) := Nat.mul_le_mul_right _ (le_of_lt hc_lt)
          _ = 2 ^ binLen cDiag * (2 ^ 1 * 2 ^ r) := rfl
          _ = 2 ^ (binLen cDiag + 1 + r) := by
              rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; clear * -; omega
          _ ≤ 2 ^ (2 * r - 1) := Nat.pow_le_pow_right (by decide) (by dsimp only [r₀] at hr; clear * - hr; omega)
      have hlog : binLen pv - 1 ≤ log2Shift (pv + r + 1) := by
        simpa [Nat.add_assoc, Nat.add_comm r 1] using binLen_sub_one_le_log2Shift pv r
      have hexp : 2 * r ≤ (log2Shift (pv + r + 1)) ^ (k + 1) :=
        le_trans hcond (Nat.pow_le_pow_left hlog (k + 1))
      have h2r_pos : 1 ≤ 2 * r := by dsimp only [r₀] at hr; clear * - hr; omega
      have hdiv2 : 2 ^ (2 * r - 1) ≤ quasipolyBound (k + 1) (pv + r + 1) / 2 := by
        refine (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_
        calc 2 ^ (2 * r - 1) * 2
            = 2 ^ (2 * r - 1) * 2 ^ 1 := rfl
          _ = 2 ^ (2 * r - 1 + 1) := (Nat.pow_add 2 _ 1).symm
          _ = 2 ^ (2 * r) := by congr 1; clear * - h2r_pos; omega
          _ ≤ quasipolyBound (k + 1) (pv + r + 1) := Nat.pow_le_pow_right (by decide) hexp
      exact le_trans (le_trans h2r_le hdiv2) (Nat.le_add_right _ _)
    · have hle : cDiag * (2 ^ r + r + 1) ≤ C_diag_small := by
        dsimp only [C_diag_small]
        have h1 : 2 ^ r ≤ 2 ^ r₀ := Nat.pow_le_pow_right (by decide) (by clear * - hr; omega)
        exact Nat.mul_le_mul_left cDiag (by clear * - hr h1; omega)
      exact le_trans hle (Nat.le_add_left _ _)
  -- Abstract `padVal'` and `P_pref` to opaque `Nat` / `Nat → Nat` bindings before `heval_exact`!
  have hW23_pos : 0 < (wipeLeftAndEnterHead 23).len := by decide
  have hTail_pos : 0 < (tailCallBlock pDiag).len := hpDiag_pos
  have hst_len23 : (stEncodeLeft (stWords (List.replicate 12 []))).length = 23 := by decide
  have htP_le_half : ∀ n : Nat,
      (k + 4) * (10000000 * (n + 10) ^ 3 + 10000000) + 100 ≤ quasipolyBound (k + 1) n / 2 + padVal' := hpref_half
  generalize hpad_gen : padVal' = padV at hpad_c htP_le_half
  clear hpad_gen padVal' P_pref hpref_half hn₁ n₁
  -- Package into `ClockedNDVerifier (quasipolyBound (k + 1))`!
  have heval_exact : ∀ (x y : Word),
      match parseUnary x with
      | none =>
          BinaryMachine.evaluate prog (bmPairWord x y) (quasipolyBound (k + 1) x.length + 2 * padV) =
            some false
      | some (pv, z) =>
          if 2 * z.length ≤ (binLen pv - 1) ^ (k + 1) then
            ∃ b : Bool,
              BinaryMachine.evaluate pDiag (bmPairWord z y) (cDiag * (2 ^ z.length + z.length + 1)) =
                some b ∧
              BinaryMachine.evaluate prog (bmPairWord x y) (quasipolyBound (k + 1) x.length + 2 * padV) =
                some b
          else
            BinaryMachine.evaluate prog (bmPairWord x y) (quasipolyBound (k + 1) x.length + 2 * padV) =
              some false := by
    intro x y
    obtain ⟨tP, htP, hres⟩ := hprefix_exec x y
    have hph := htP_le_half x.length
    have hdiv_le_self : quasipolyBound (k + 1) x.length / 2 ≤ quasipolyBound (k + 1) x.length := Nat.div_le_self _ 2
    have hbd_rej : tP + 10 ≤ quasipolyBound (k + 1) x.length + 2 * padV := by
      clear * - htP hph hdiv_le_self; linarith
    cases hp : parseUnary x with
    | none =>
        rw [hp] at hres
        obtain ⟨td, sP⟩ := hres
        rw [entry_of_pos hH0_pos] at sP
        have sH := Block.haltBool_exec false hRej td
        refine evaluate_of_executes_halt ?_ (execComp sP sH.1) sH.2
        exact le_trans (Nat.add_le_add_left (by decide) tP) hbd_rej
    | some pz =>
        rcases pz with ⟨pv, z⟩
        rw [hp] at hres
        have hxlen : pv + z.length + 1 = x.length := by
          have hs := parseUnary_sound x pv z hp
          have := congrArg List.length hs; simp [unary_length] at this; clear * - this; omega
        by_cases hcond : 2 * z.length ≤ (binLen pv - 1) ^ (k + 1)
        · simp only [hcond, ↓reduceIte] at hres ⊢
          obtain ⟨M', hM', sP⟩ := hres
          rw [entry_of_pos hWipe_pos] at sP
          have sW := wipeLeftAndEnterHead_exec 23 hWipe (stEncodeLeft (stWords (List.replicate 12 [])))
            hst_len23 M' (bmPairWord z y)
          rw [entry_of_pos hW23_pos, exits1_app, entry_of_pos hTail_pos] at sW
          obtain ⟨b, hb⟩ := (hpDiag z).1 y
          obtain ⟨tD, htD, fin, sD, hhoD⟩ := tailCallBlock_exec hTail hb
          have hdh := hdiag_half pv z.length hcond
          rw [hxlen] at hdh
          have hdiv_sum : quasipolyBound (k + 1) x.length / 2 + quasipolyBound (k + 1) x.length / 2 ≤
              quasipolyBound (k + 1) x.length := by
            have := Nat.div_mul_le_self (quasipolyBound (k + 1) x.length) 2
            clear * - this; omega
          have hbd_tot : tP + (3 * 23 + 1 + tD) ≤ quasipolyBound (k + 1) x.length + 2 * padV := by
            have htD' : tD ≤ cDiag * (2 ^ z.length + z.length + 1) := htD
            clear * - htP hph htD' hdh hpad_c hdiv_sum; linarith
          exact ⟨b, hb, evaluate_of_executes_halt hbd_tot (execComp sP (execComp sW sD)) hhoD⟩
        · simp only [hcond, ↓reduceIte] at hres ⊢
          obtain ⟨td, sP⟩ := hres
          rw [entry_of_pos hH0_pos] at sP
          have sH := Block.haltBool_exec false hRej td
          refine evaluate_of_executes_halt ?_ (execComp sP sH.1) sH.2
          exact le_trans (Nat.add_le_add_left (by decide) tP) hbd_rej
  clear htP_le_half hdiag_half hprefix_exec hpad_c C_diag_small r₀
    hH0_pos hWipe_pos hpDiag_pos hW23_pos hTail_pos hst_len23 hRej hWipe hTail baseRej baseGo
  refine ⟨{ code := Encodable.encode prog
            pad := 2 * padV
            halts := fun x y => by
              rw [BinaryMachine.evalCode_encode]
              have hev := heval_exact x y
              cases hp : parseUnary x with
              | none => rw [hp] at hev; rw [hev]; rfl
              | some pz =>
                  rw [hp] at hev
                  by_cases hcond : 2 * pz.2.length ≤ (binLen pz.1 - 1) ^ (k + 1)
                  · simp only [hcond, ↓reduceIte] at hev; rcases hev with ⟨b, _, hb⟩; rw [hb]; rfl
                  · simp only [hcond, ↓reduceIte] at hev; rw [hev]; rfl }, fun x => ?_⟩
  rw [ClockedNDVerifier.accepts_iff_unbounded]
  simp only [BinaryMachine.evalCode_encode, padDiagLang]
  cases hp : parseUnary x with
  | none =>
      constructor
      · intro h; cases h
      · rintro ⟨y, hy⟩
        have hev := heval_exact x y; rw [hp] at hev; rw [hev] at hy; cases hy
  | some pz =>
      rcases pz with ⟨pv, z⟩
      by_cases hcond : 2 * z.length ≤ (binLen pv - 1) ^ (k + 1)
      · simp only [hcond, ↓reduceIte, (hpDiag z).2]
        constructor
        · rintro ⟨y, hy⟩
          have hev := heval_exact x y; simp only [hp, hcond, ↓reduceIte] at hev
          rcases hev with ⟨b, hb1, hb2⟩
          rw [hy] at hb1; cases hb1; exact ⟨y, hb2⟩
        · rintro ⟨y, hy⟩
          have hev := heval_exact x y; simp only [hp, hcond, ↓reduceIte] at hev
          rcases hev with ⟨b, hb1, hb2⟩
          rw [hy] at hb2; cases hb2; exact ⟨y, hb1⟩
      · simp only [hcond, ↓reduceIte]
        constructor
        · intro h; cases h
        · rintro ⟨y, hy⟩
          have hev := heval_exact x y; simp only [hp, hcond, ↓reduceIte] at hev; rw [hev] at hy; cases hy

/-- Finds the largest natural number `E` with `E ^ k ≤ |rCap|` (`k ≥ 1`), writing `1^E` into `q1`
while preserving `q0` (input `z.reverse`), `q10` (`rCap = 1^(|z| / 10)`), and `q3` (`1^(|z|/10 + 1)`). -/
private def findMaxEBlock (k : Nat) : LStackBlock 12 1 :=
  .loop
    (.seq (sbCopy q1 q2 q9)
      (.seq (.push q2 true)
        (.seq (cappedPow12 k)
          (.seq3 (sbCopyCmpClr q4 q10 q7 q8 q9)
            (.seq (sbClear q2) (.seq (sbClear q4) (.seq (.push q1 true) (.jump 1))))
            (.seq (sbClear q2) (.seq (sbClear q4) (.seq (.push q1 true) (.jump 1))))
            (.seq (sbClear q2) (.seq (sbClear q4) (.jump 0)))))))

private theorem findMaxEBlock_exec {k : Nat} (hk : 1 ≤ k) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (findMaxEBlock k)) p base exits)
    (z : Word) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let cap := z.length / 10
    let regs0 := mkRegs12 z.reverse [] [] (List.replicate (cap + 1) true) [] [] [] [] [] []
      (List.replicate cap true) []
    ∃ E : Nat, E ^ k ≤ cap ∧ cap < (E + 1) ^ k ∧
      ∃ t ≤ (k + 2) * (z.length + 10) ^ 5 * 100000, ∃ M' ≥ 2,
        Executes (step p) (base, stLeftTape regs0 M R) t
          (exits 0, stLeftTape (regs0.set 1 (List.replicate E true)) M' R) := by
  dsimp only
  let cap := z.length / 10
  let regs0 := mkRegs12 z.reverse [] [] (List.replicate (cap + 1) true) [] [] [] [] [] []
    (List.replicate cap true) []
  -- Unique `E` with `E ^ k ≤ cap < (E + 1) ^ k`.
  have hEx : ∃ E : Nat, E ^ k ≤ cap ∧ cap < (E + 1) ^ k := by
    have hpow_ge : ∀ m : Nat, m ≤ m ^ k := fun m => by
      cases m with
      | zero => exact Nat.zero_le _
      | succ m =>
          calc m + 1 = (m + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (m + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos m) hk
    have hfind : ∀ n : Nat, (∃ m ≤ n, cap < (m + 1) ^ k) → ∃ E ≤ n, E ^ k ≤ cap ∧ cap < (E + 1) ^ k := by
      intro n
      induction n with
      | zero =>
          rintro ⟨m, hm, hlt⟩
          have hm0 : m = 0 := by omega
          subst hm0
          exact ⟨0, le_rfl, by rw [Nat.zero_pow (by omega)]; exact Nat.zero_le _, hlt⟩
      | succ n ih =>
          intro hex
          by_cases hle : cap < (n + 1) ^ k
          · exact let ⟨E, hEn, h1, h2⟩ := ih ⟨n, le_rfl, hle⟩; ⟨E, by omega, h1, h2⟩
          · rcases hex with ⟨m, hmn, hmlt⟩
            have hm_eq : m = n + 1 := by
              by_contra hne
              have : m ≤ n := by omega
              have hmp : (m + 1) ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
              omega
            subst hm_eq
            exact ⟨n + 1, le_rfl, Nat.le_of_not_lt hle, hmlt⟩
    obtain ⟨E, _, h1, h2⟩ := hfind cap ⟨cap, le_rfl, lt_of_lt_of_le (Nat.lt_succ_self cap) (hpow_ge (cap + 1))⟩
    exact ⟨E, h1, h2⟩
  obtain ⟨E, hE_le, hE_gt⟩ := hEx
  have hE_le_cap : E ≤ cap := by
    cases E with
    | zero => exact Nat.zero_le _
    | succ E' =>
        have : E' + 1 ≤ (E' + 1) ^ k := by
          calc E' + 1 = (E' + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (E' + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos _) hk
        omega
  let N := z.length + 10
  let stepCost := (k + 2) * N ^ 4 * 100000
  let inv : Nat → TapeData → Prop := fun rem td =>
    ∃ (eCur M1 : Nat), eCur + rem = E ∧ 2 ≤ M1 ∧
      td = stLeftTape (regs0.set 1 (List.replicate eCur true)) M1 R
  let post : TapeData → Prop := fun td =>
    ∃ M1 ≥ 2, td = stLeftTape (regs0.set 1 (List.replicate E true)) M1 R
  have hrun_iter : ∀ (eCur M1 : Nat) (he_le : eCur ≤ E) (hM1 : 2 ≤ M1)
      (hB : Installed (compileLStackBlock
        (.seq (sbCopy q1 q2 q9)
          (.seq (.push q2 true)
            (.seq (cappedPow12 k)
              (.seq3 (sbCopyCmpClr q4 q10 q7 q8 q9)
                (.seq (sbClear q2) (.seq (sbClear q4) (.seq (.push q1 true) (.jump 1))))
                (.seq (sbClear q2) (.seq (sbClear q4) (.seq (.push q1 true) (.jump 1))))
                (.seq (sbClear q2) (.seq (sbClear q4) (.jump 0))))))))
        p base (exits2 (exits 0) base)),
      ∃ t ≤ stepCost, ∃ M2 ≥ 2,
        if eCur < E then
          Executes (step p) (base, stLeftTape (regs0.set 1 (List.replicate eCur true)) M1 R) t
            (base, stLeftTape (regs0.set 1 (List.replicate (eCur + 1) true)) M2 R)
        else
          Executes (step p) (base, stLeftTape (regs0.set 1 (List.replicate eCur true)) M1 R) t
            (exits 0, stLeftTape (regs0.set 1 (List.replicate E true)) M2 R) := by
    intro eCur M1 he_le hM1 hB
    let rs0 := regs0.set 1 (List.replicate eCur true)
    have hCp := hB.seq_left (Or.inr (compileLStackBlock_pos _))
    rw [entry_of_pos (compileLStackBlock_pos _)] at hCp
    obtain ⟨t1, ht1, M2, hM2, s1⟩ := sbCopy_exec (by decide : q1 ≠ q2) (by decide : q1 ≠ q9)
      (by decide : q2 ≠ q9) hCp rs0 rfl rfl M1 hM1 R
    let rs1 := mkRegs12 z.reverse (List.replicate eCur true) (List.replicate eCur true)
      (List.replicate (cap + 1) true) [] [] [] [] [] [] (List.replicate cap true) []
    have hrs1 : ∀ h1 h2, rs0.set 2 (rs0[q1.val]'h1 ++ rs0[q2.val]'h2) = rs1 := fun _ _ => by
      change rs0.set 2 (List.replicate eCur true ++ []) = rs1
      simp [rs0, regs0, rs1]
    rw [hrs1] at s1
    have hPu := hB.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
    rw [entry_of_pos (compileLStackBlock_pos _)] at hPu
    obtain ⟨t2, ht2, M3, hM3, s2⟩ := lstack_push_exec q2 true hPu rs1 rfl M2 hM2 R
    let rs2 := mkRegs12 z.reverse (List.replicate eCur true) (List.replicate (eCur + 1) true)
      (List.replicate (cap + 1) true) [] [] [] [] [] [] (List.replicate cap true) []
    have hrs2 : ∀ h, rs1.set 2 (true :: rs1[q2.val]'h) = rs2 := fun _ => by
      change rs1.set 2 (true :: List.replicate eCur true) = rs2
      simp [rs1, rs2, List.replicate_succ]
    rw [hrs2] at s2
    have hPw := hB.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
    rw [entry_of_pos (compileLStackBlock_pos _)] at hPw
    obtain ⟨t3, ht3, M4, hM4, s3⟩ := cappedPow12_exec k hPw rs2 rfl
      (by simp [rs2]) (by simp [rs2]) (by simp [rs2]) rfl rfl rfl rfl rfl rfl M3 hM3 R
    have h2l : ∀ h, (rs2[q2.val]'h).length = eCur + 1 := fun _ => List.length_replicate
    have h3l : ∀ h, (rs2[q3.val]'h).length = cap + 1 := fun _ => List.length_replicate
    rw [h2l, h3l] at s3 ht3
    let pw := min (cap + 1) ((eCur + 1) ^ k)
    let rs3 := mkRegs12 z.reverse (List.replicate eCur true) (List.replicate (eCur + 1) true)
      (List.replicate (cap + 1) true) (List.replicate pw true) [] [] [] [] [] (List.replicate cap true) []
    have hrs3 : rs2.set 4 (List.replicate pw true) = rs3 := rfl
    rw [hrs3] at s3
    obtain ⟨hCmp, hLt, hEq, hGt⟩ := lstack_seq3_parts (by decide : 0 < 2)
      hB.seq_right.seq_right.seq_right
    obtain ⟨t4, ht4, M5, hM5, s4⟩ := sbCopyCmpClr_exec (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hCmp rs3 rfl rfl rfl rfl M4 hM4 R
    have hg4 : ∀ h, (rs3[q4.val]'h).length = pw := fun _ => List.length_replicate
    have hg10 : ∀ h, (rs3[q10.val]'h).length = cap := fun _ => List.length_replicate
    rw [hg4, hg10] at s4 ht4
    have hT0 : regsTotalLen rs0 ≤ 2 * N := by
      rw [show rs0 = mkRegs12 z.reverse (List.replicate eCur true) []
        (List.replicate (cap + 1) true) [] [] [] [] [] [] (List.replicate cap true) [] from rfl,
        mkRegs12_totalLen]; simp; dsimp only [cap, N]; omega
    have hT1 : regsTotalLen rs1 ≤ 2 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [cap, N]; omega
    have hT2 : regsTotalLen rs2 ≤ 2 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [cap, N]; omega
    have hT3 : regsTotalLen rs3 ≤ 3 * N := by
      rw [mkRegs12_totalLen]; simp; have : pw ≤ cap + 1 := Nat.min_le_left _ _; dsimp only [cap, N]; omega
    have hN10 : 10 ≤ N := by dsimp only [N]; omega
    have hN2 : N ^ 2 = N * N := Nat.pow_two N
    have hN3 : N ^ 3 = N * N * N := by ring
    have hN4 : N ^ 4 = N * N * N * N := by ring
    have ht14_bd : t1 + t2 + t3 + t4 ≤ (k + 2) * N ^ 4 * 90000 := by
      have ht1_b : t1 ≤ 1000 * N ^ 2 := by
        have hl1 : (rs0[1]'(by simp [rs0, regs0])).length ≤ N := by simp [rs0, regs0, cap, N]; omega
        clear * - ht1 hT0 hl1 hN2 hN10; nlinarith
      have ht2_b : t2 ≤ 1000 * N := by clear * - ht2 hT1 hN10; omega
      have ht3_b : t3 ≤ (k + 1) * N * (1200 * (6 * N) * (6 * N) + 30000 * (6 * N) + 30000) := by
        have hTpw : regsTotalLen rs2 + 5 * (cap + 1) + 2 * (eCur + 1) + 20 ≤ 6 * N := by
          dsimp only [cap, N]; omega
        have hstep3 : ∀ (aVal bVal : Nat), aVal ≤ bVal →
            1200 * aVal * aVal + 30000 * aVal + 30000 ≤ 1200 * bVal * bVal + 30000 * bVal + 30000 := by
          intro aVal bVal hab
          have hsq : 1200 * aVal * aVal ≤ 1200 * bVal * bVal :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1200 hab) hab
          omega
        exact le_trans ht3 (Nat.mul_le_mul (Nat.mul_le_mul_left (k + 1) (by dsimp only [cap, N]; omega))
          (hstep3 _ _ hTpw))
      have ht4_b : t4 ≤ 50000 * N ^ 2 := by
        have h1c : regsTotalLen rs3 + pw + cap + 2 ≤ 5 * N := by
          have : pw ≤ cap + 1 := Nat.min_le_left _ _; dsimp only [cap, N]; omega
        have hmul4 := Nat.mul_le_mul h1c (by clear * - h1c; omega :
          175 * (regsTotalLen rs3 + pw + cap) + 280 * 12 + 430 ≤ 175 * (5 * N) + 3790)
        clear * - ht4 hmul4 hN2 hN10; nlinarith
      have h3_clean : (k + 1) * N * (1200 * (6 * N) * (6 * N) + 30000 * (6 * N) + 30000) ≤
          (k + 1) * (65000 * N ^ 3) := by
        have hinner : N * (1200 * (6 * N) * (6 * N) + 30000 * (6 * N) + 30000) ≤ 65000 * N ^ 3 := by
          clear * - hN3 hN10; nlinarith
        calc (k + 1) * N * (1200 * (6 * N) * (6 * N) + 30000 * (6 * N) + 30000)
            = (k + 1) * (N * (1200 * (6 * N) * (6 * N) + 30000 * (6 * N) + 30000)) := by ring
          _ ≤ (k + 1) * (65000 * N ^ 3) := Nat.mul_le_mul_left _ hinner
      have hk1_le : (k + 1) * (65000 * N ^ 3) ≤ (k + 2) * (65000 * N ^ 3) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hN3_le_N4 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have hN2_le_N4 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have hN_le_N4 : N ≤ N ^ 4 := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ N) (by decide : 1 ≤ 4)
      have h90 : (k + 2) * N ^ 4 * 90000 = (k + 2) * (65000 * N ^ 4) + (k + 2) * (25000 * N ^ 4) := by ring
      have h65 : (k + 2) * (65000 * N ^ 3) ≤ (k + 2) * (65000 * N ^ 4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN3_le_N4)
      have h25 : 1000 * N ^ 2 + 1000 * N + 50000 * N ^ 2 ≤ (k + 2) * (25000 * N ^ 4) := by
        have h1 : 52000 * N ^ 4 ≤ 3 * (25000 * N ^ 4) := by omega
        have h2 : 3 * (25000 * N ^ 4) ≤ (k + 2) * (25000 * N ^ 4) :=
          Nat.mul_le_mul_right _ (by omega : 3 ≤ k + 2)
        clear * - hN2_le_N4 hN_le_N4 h1 h2; omega
      clear * - ht1_b ht2_b ht3_b ht4_b h3_clean hk1_le h90 h65 h25; omega
    have hcont_exec : ∀ (baseC : Nat)
        (hC : Installed (compileLStackBlock
          (.seq (sbClear q2) (.seq (sbClear q4) (.seq (.push q1 true) (.jump 1)))))
          p baseC (exits2 (exits 0) base)),
        ∃ tC ≤ 1000 * N ^ 2, ∃ M6 ≥ 2,
          Executes (step p) (baseC, stLeftTape rs3 M5 R) tC
            (base, stLeftTape (regs0.set 1 (List.replicate (eCur + 1) true)) M6 R) := by
      intro baseC hC
      have hc2 := hC.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hc2
      obtain ⟨ta, hta, Ma, hMa, sa⟩ := sbClear_exec q2 hc2 rs3 rfl M5 hM5 R
      have hc4 := hC.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hc4
      obtain ⟨tb, htb, Mb, hMb, sb⟩ := sbClear_exec q4 hc4 (rs3.set 2 []) rfl Ma hMa R
      have hrs_back : (rs3.set 2 []).set 4 [] = rs0 := rfl
      rw [hrs_back] at sb
      have hpu := hC.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hpu
      obtain ⟨tc, htc, Mc, hMc, sc⟩ := lstack_push_exec q1 true hpu rs0 rfl Mb hMb R
      have hrs_inc : rs0.set 1 (true :: rs0[1]'(by simp [rs0, regs0])) =
          regs0.set 1 (List.replicate (eCur + 1) true) := by
        simp [rs0, regs0, List.replicate_succ]
      rw [hrs_inc] at sc
      have hJ := lstack_jump_exec (k := 12) (m := 2) 1 hC.seq_right.seq_right.seq_right
        (stLeftTape (regs0.set 1 (List.replicate (eCur + 1) true)) Mc R)
      simp only [exits2_one] at hJ
      refine ⟨ta + (tb + (tc + 1)), ?_, Mc, hMc, execComp sa (execComp sb (execComp sc hJ))⟩
      have hT3_2 : regsTotalLen (rs3.set 2 []) ≤ 3 * N := by
        rw [show rs3.set 2 [] = mkRegs12 z.reverse (List.replicate eCur true) []
          (List.replicate (cap + 1) true) (List.replicate pw true) [] [] [] [] []
          (List.replicate cap true) [] from rfl, mkRegs12_totalLen]
        simp; have : pw ≤ cap + 1 := Nat.min_le_left _ _; dsimp only [cap, N]; omega
      have hba : ta ≤ 300 * N ^ 2 := sbClear12_bound hN10 (le_trans hT3 (by clear * -; omega)) hta
      have hbb : tb ≤ 300 * N ^ 2 := sbClear12_bound hN10 (le_trans hT3_2 (by clear * -; omega)) htb
      have hbc : tc + 1 ≤ 300 * N ^ 2 := by
        have h1 : tc + 1 ≤ 100 * N := by clear * - htc hT0 hN10; omega
        have h2 : 100 * N ≤ 300 * N ^ 2 := by clear * - hN2 hN10; nlinarith
        exact le_trans h1 h2
      clear * - hba hbb hbc; linarith
    by_cases hltE : eCur < E
    · have hpow_le : (eCur + 1) ^ k ≤ cap := le_trans (Nat.pow_le_pow_left hltE k) hE_le
      have hpw_eq : pw = (eCur + 1) ^ k := Nat.min_eq_right (by omega)
      simp only [hltE, ↓reduceIte]
      by_cases hltC : pw < cap
      · simp only [hltC, ↓reduceIte, exits3_zero] at s4
        obtain ⟨tC, htC, M6, hM6, sC⟩ := hcont_exec _ hLt
        refine ⟨t1 + (t2 + (t3 + (t4 + tC))), ?_, M6, hM6,
          execComp s1 (execComp s2 (execComp s3 (execComp s4 sC)))⟩
        have hN2_4 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have hkN4 : 1000 * N ^ 2 ≤ (k + 2) * N ^ 4 * 10000 := by
          have : 1000 * N ^ 4 ≤ (k + 2) * N ^ 4 * 10000 := by
            have h1 := Nat.mul_le_mul_right (N ^ 4) (show 1 ≤ k + 2 by omega)
            clear * - h1; omega
          clear * - hN2_4 this; omega
        dsimp only [stepCost]; clear * - ht14_bd htC hkN4; omega
      · have heqC : pw = cap := by omega
        simp only [heqC, lt_irrefl, ↓reduceIte, exits3_one] at s4
        obtain ⟨tC, htC, M6, hM6, sC⟩ := hcont_exec _ hEq
        refine ⟨t1 + (t2 + (t3 + (t4 + tC))), ?_, M6, hM6,
          execComp s1 (execComp s2 (execComp s3 (execComp s4 sC)))⟩
        have hN2_4 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have hkN4 : 1000 * N ^ 2 ≤ (k + 2) * N ^ 4 * 10000 := by
          have : 1000 * N ^ 4 ≤ (k + 2) * N ^ 4 * 10000 := by
            have h1 := Nat.mul_le_mul_right (N ^ 4) (show 1 ≤ k + 2 by omega)
            clear * - h1; omega
          clear * - hN2_4 this; omega
        dsimp only [stepCost]; clear * - ht14_bd htC hkN4; omega
    · have heqE : eCur = E := by omega
      subst heqE
      simp only [hltE, ↓reduceIte]
      have hpw_eq : pw = cap + 1 := Nat.min_eq_left hE_gt
      have hnotlt : ¬ pw < cap := by omega
      have hnoteq : ¬ pw = cap := by omega
      simp only [hnotlt, hnoteq, ↓reduceIte, exits3_two] at s4
      have hc2 := hGt.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hc2
      obtain ⟨ta, hta, Ma, hMa, sa⟩ := sbClear_exec q2 hc2 rs3 rfl M5 hM5 R
      have hc4 := hGt.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hc4
      obtain ⟨tb, htb, Mb, hMb, sb⟩ := sbClear_exec q4 hc4 (rs3.set 2 []) rfl Ma hMa R
      have hrs_back : (rs3.set 2 []).set 4 [] = regs0.set 1 (List.replicate eCur true) := rfl
      rw [hrs_back] at sb
      have hJ := lstack_jump_exec (k := 12) (m := 2) 0 hGt.seq_right.seq_right
        (stLeftTape (regs0.set 1 (List.replicate eCur true)) Mb R)
      simp only [exits2_zero] at hJ
      have hT3_2 : regsTotalLen (rs3.set 2 []) ≤ 3 * N := by
        rw [show rs3.set 2 [] = mkRegs12 z.reverse (List.replicate eCur true) []
          (List.replicate (cap + 1) true) (List.replicate pw true) [] [] [] [] []
          (List.replicate cap true) [] from rfl, mkRegs12_totalLen]
        simp; have : pw ≤ cap + 1 := Nat.min_le_left _ _; dsimp only [cap, N]; omega
      have htab : ta + tb + 1 ≤ 1000 * N ^ 2 := by
        have hba : ta ≤ 300 * N ^ 2 := sbClear12_bound hN10 (le_trans hT3 (by clear * -; omega)) hta
        have hbb : tb ≤ 300 * N ^ 2 := sbClear12_bound hN10 (le_trans hT3_2 (by clear * -; omega)) htb
        have h1 : 1 ≤ N ^ 2 := by clear * - hN2 hN10; nlinarith
        clear * - hba hbb h1; linarith
      have hN2_4 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have hkN4 : 1000 * N ^ 2 ≤ (k + 2) * N ^ 4 * 10000 := by
        have h1 := Nat.mul_le_mul_right (N ^ 4) (show 1 ≤ k + 2 by omega)
        clear * - hN2_4 h1; omega
      refine ⟨t1 + (t2 + (t3 + (t4 + (ta + (tb + 1))))), ?_, Mb, hMb,
        execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp sa (execComp sb hJ)))))⟩
      dsimp only [stepCost]; clear * - ht14_bd htab hkN4; omega
  obtain ⟨tot, htot, tdEnd, hexEnd, M', hM', hEnd⟩ :=
    lstack_loop_exec _ hinst inv post (fun n => (n + 1) * stepCost)
      (fun n td hB hinv => by
        rcases hinv with ⟨eCur, M1, her, hM1, rfl⟩
        obtain ⟨tS, htS, M2, hM2, sS⟩ := hrun_iter eCur M1 (by omega) hM1 hB
        simp only [show eCur < E by omega, ↓reduceIte] at sS
        have hdiff : (n + 1 + 1) * stepCost - (n + 1) * stepCost = stepCost := by
          rw [Nat.succ_mul, Nat.add_sub_cancel_left]
        exact ⟨tS, by omega, _, sS, ⟨eCur + 1, M2, by omega, hM2, rfl⟩,
          Nat.mul_le_mul_right stepCost (Nat.le_succ _)⟩)
      (fun td hB hinv => by
        rcases hinv with ⟨eCur, M1, her, hM1, rfl⟩
        obtain rfl : eCur = E := by omega
        obtain ⟨tS, htS, M2, hM2, sS⟩ := hrun_iter eCur M1 le_rfl hM1 hB
        simp only [lt_irrefl eCur, ↓reduceIte] at sS
        exact ⟨tS, by simpa using htS, _, sS, M2, hM2, rfl⟩)
      E (stLeftTape regs0 M R) ⟨0, M, Nat.zero_add E, hM, by
        have : regs0.set 1 [] = regs0 := rfl; rw [List.replicate_zero, this]⟩
  rw [hEnd] at hexEnd
  refine ⟨E, hE_le, hE_gt, tot, ?_, M', hM', hexEnd⟩
  have h1 : (E + 1) * stepCost ≤ N * stepCost :=
    Nat.mul_le_mul_right _ (by dsimp only [cap, N] at *; omega)
  have h2 : N * stepCost = (k + 2) * N ^ 5 * 100000 := by dsimp only [stepCost]; ring
  exact le_trans htot (le_trans h1 (le_of_eq h2))

attribute [irreducible] findMaxEBlock

/-- Prepends `1 ^ (2 ^ E) ++ [false]` onto `encodeDelimX z ++ y` and tail-calls `qProg` to refute
any putative `InClockedNTIME (quasipolyBound k)` verifier for `padDiagLang k`. -/
private def padDiagLowerPrepBlock (k : Nat) : LStackBlock 12 1 :=
  .seq (readDelimXBlock q0 q1)
    (.seq (sbCopy q0 q5 q9)
      (.seq (sbDivConst 10 q5 q10)
        (.seq (sbCopy q10 q3 q9)
          (.seq (.push q3 true)
            (.seq (findMaxEBlock k)
              (.seq (sbClear q3)
                (.seq (sbClear q10)
                  (.seq (sbUnaryPow2 q1 q2 q9)
                    (.seq (pushDelimXBlock q0)
                      (.seq (.pushRight false)
                        (.seq (.pushRight true)
                          (sbRevPushMarkedPairsRight q2))))))))))))

private def padDiagLowerBlock (k : Nat) (qProg : Program) : Block 0 :=
  (Block.atom 1).seq
    (initEmptyRegs12.seq
      ((compileLStackBlock (padDiagLowerPrepBlock k)).seq
        ((wipeLeftAndEnterHead 23).seq (tailCallBlock qProg))))

/-- Local window contradiction over public `WilliamsBinaryInstantiation.diagLang` requiring agreement
only for words `diagWord e c₀ k` in `[diagA e c₀, diagB e c₀]`. -/
private theorem diagWindow_contradiction (e c₀ : Nat)
    (hstep : ∀ k, diagA e c₀ ≤ k → k ≤ diagB e c₀ →
      let x := diagWord e c₀ k
      diagLang x = true ↔ ∃ y,
        y.length ≤ diagWBound x.length c₀ ∧
          BinaryMachine.evalCode e (bmPairWord x y) (2 ^ diagShift x.length c₀) = some true) :
    False := by
  have hchain : ∀ d, diagA e c₀ + d ≤ diagB e c₀ →
      diagLang (diagWord e c₀ (diagA e c₀ + d)) = diagLang (diagWord e c₀ (diagA e c₀)) := by
    intro d hd
    induction d with
    | zero => rfl
    | succ d ih =>
        have hlt_b : diagA e c₀ + d < diagB e c₀ := by omega
        have heq_bool : diagLang (diagWord e c₀ (diagA e c₀ + d)) =
            diagLang (diagWord e c₀ (diagA e c₀ + d + 1)) := by
          apply Bool.eq_iff_iff.mpr
          have hlen_s : (diagWord e c₀ (diagA e c₀ + d)).length + 1 =
              (diagWord e c₀ (diagA e c₀ + d + 1)).length := by simp only [diagWord_length]; omega
          have hs := hstep (diagA e c₀ + d + 1) (by omega) (by omega)
          dsimp only at hs; rw [hs]
          conv_lhs => dsimp only [diagLang]; rw [parseDiagWord_diagWord]
          dsimp only
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h => absurd hlt_b h),
            hlen_s, List.any_eq_true]
          exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mp h1, beq_iff_eq.mp h2⟩,
            fun ⟨y, h1, h2⟩ => ⟨y, (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr h1, beq_iff_eq.mpr h2⟩⟩
        rw [← Nat.add_assoc, ← heq_bool, ih (by omega)]
  have hAB_le : diagA e c₀ ≤ diagB e c₀ :=
    le_of_lt (lt_trans (by dsimp only [diagA, diagM]; omega) (Nat.lt_two_pow_self (n := diagM e c₀)))
  have hB_eq : diagLang (diagWord e c₀ (diagB e c₀)) = diagLang (diagWord e c₀ (diagA e c₀)) := by
    have heq := hchain (diagB e c₀ - diagA e c₀) (by omega)
    rwa [Nat.add_sub_of_le hAB_le] at heq
  have hB_flip : diagLang (diagWord e c₀ (diagB e c₀)) = !diagLang (diagWord e c₀ (diagA e c₀)) := by
    conv_lhs => dsimp only [diagLang]; rw [parseDiagWord_diagWord]
    dsimp only
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    congr 1
    apply Bool.eq_iff_iff.mpr
    have hsa := hstep (diagA e c₀) (le_refl _) hAB_le
    dsimp only at hsa
    rw [hsa, List.any_eq_true]
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mp h1, beq_iff_eq.mp h2⟩,
      fun ⟨y, h1, h2⟩ => ⟨y, (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr h1, beq_iff_eq.mpr h2⟩⟩
  rw [hB_eq] at hB_flip
  cases h : diagLang (diagWord e c₀ (diagA e c₀)) <;> simp [h] at hB_flip

/-- Exact Bernoulli inequality `(m + 1) ^ r * (m - r) ≤ m ^ (r + 1)` for `r ≤ m`. -/
private theorem bernoulli_pow_succ_le (m r : Nat) (hr : r ≤ m) :
    (m + 1) ^ r * (m - r) ≤ m ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hmul : (m + 1) * (m - (r + 1)) ≤ m * (m - r) := by
        have hsub : m - r = (m - (r + 1)) + 1 := by omega
        have hle : m - (r + 1) ≤ m := Nat.sub_le m (r + 1)
        rw [hsub]; nlinarith
      calc (m + 1) ^ (r + 1) * (m - (r + 1))
          = (m + 1) ^ r * ((m + 1) * (m - (r + 1))) := by ring
        _ ≤ (m + 1) ^ r * (m * (m - r)) := Nat.mul_le_mul_left _ hmul
        _ = m * ((m + 1) ^ r * (m - r)) := by ring
        _ ≤ m * m ^ (r + 1) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = m ^ (r + 2) := by ring

private theorem padDiagLowerBlock_sim_run {k : Nat} (hk : 1 ≤ k)
    (V : ClockedNDVerifier (quasipolyBound k)) {simProg : Program}
    (hfull : Installed (padDiagLowerBlock k (decodeProgram V.code)) simProg 0 (fun i => i.elim0)) :
    ∀ (z y : Word),
      ∃ E : Nat, E ^ k ≤ z.length / 10 ∧ z.length / 10 < (E + 1) ^ k ∧
        let xPad := List.replicate (2 ^ E) true ++ false :: z
        let tPrep := (k + 4) * (z.length + 10) ^ 5 * 100000 + 10000 * (z.length + 10) * 2 ^ (2 * E) + 10000
        ∃ b : Bool,
          BinaryMachine.evalCode V.code (bmPairWord xPad y) (quasipolyBound k xPad.length + V.pad) =
            some b ∧
          BinaryMachine.evaluate simProg (bmPairWord z y)
            (tPrep + quasipolyBound k xPad.length + V.pad) = some b := by
  let qProg := decodeProgram V.code
  have hqProg_pos : 0 < qProg.length := by
    rcases Option.isSome_iff_exists.mp (V.halts [] []) with ⟨b0, hb0⟩
    exact evaluate_some_program_pos hb0
  have hWipe_pos : 0 < ((wipeLeftAndEnterHead 23).seq (tailCallBlock qProg)).len := by
    rw [Block.seq_len]
    have h1 : 0 < (wipeLeftAndEnterHead 23).len := by decide
    omega
  have hPrep_pos : 0 < ((compileLStackBlock (padDiagLowerPrepBlock k)).seq
      ((wipeLeftAndEnterHead 23).seq (tailCallBlock qProg))).len := by
    rw [Block.seq_len]; exact lt_of_lt_of_le (compileLStackBlock_pos _) (Nat.le_add_right _ _)
  have hInit_pos : 0 < (initEmptyRegs12.seq ((compileLStackBlock (padDiagLowerPrepBlock k)).seq
      ((wipeLeftAndEnterHead 23).seq (tailCallBlock qProg)))).len := by
    rw [Block.seq_len]; exact lt_of_lt_of_le initEmptyRegs12_pos (Nat.le_add_right _ _)
  have hAtom1 := hfull.seq_left (Or.inr hInit_pos)
  have hInit := hfull.seq_right.seq_left (Or.inr hPrep_pos)
  have hPrep := hfull.seq_right.seq_right.seq_left (Or.inr hWipe_pos)
  have hWipe := hfull.seq_right.seq_right.seq_right.seq_left (Or.inr hqProg_pos)
  have hTail := hfull.seq_right.seq_right.seq_right.seq_right
  generalize hbWipe : 0 + (Block.atom 1).len + initEmptyRegs12.len +
    (compileLStackBlock (padDiagLowerPrepBlock k)).len = baseWipe at hPrep hWipe hTail
  clear hbWipe
  have hsim_run : ∀ (z y : Word),
      ∃ E : Nat, E ^ k ≤ z.length / 10 ∧ z.length / 10 < (E + 1) ^ k ∧
        let xPad := List.replicate (2 ^ E) true ++ false :: z
        let tPrep := (k + 4) * (z.length + 10) ^ 5 * 100000 + 10000 * (z.length + 10) * 2 ^ (2 * E) + 10000
        ∃ b : Bool,
          BinaryMachine.evalCode V.code (bmPairWord xPad y) (quasipolyBound k xPad.length + V.pad) =
            some b ∧
          BinaryMachine.evaluate simProg (bmPairWord z y)
            (tPrep + quasipolyBound k xPad.length + V.pad) = some b := by
    intro z y
    have s0 : Executes (step simProg) (initial (bmPairWord z y)) 1
        (0 + (Block.atom 1).len, ([], none, (bmPairWord z y).map some)) := by
      have ha : action 1 (initial (bmPairWord z y)).2 = some ([], none, (bmPairWord z y).map some) := by
        cases hw : bmPairWord z y with
        | nil => cases z <;> simp [bmPairWord, encodeDelimX] at hw
        | cons b bs => rfl
      have s := Block.atom_exec hAtom1 ha
      rwa [exits1_app, entry_of_pos hInit_pos] at s
    have s1 := initEmptyRegs12_exec hInit ((bmPairWord z y).map some)
    rw [exits1_app, entry_of_pos hPrep_pos] at s1
    let rs0 := List.replicate 12 ([] : Word)
    have hRd := hPrep.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr1 := hPrep.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hRd
    obtain ⟨tR, htR, M1, hM1, sR⟩ := readDelimXBlock_exec (by decide : q0 ≠ q1)
      hRd rs0 rfl rfl 2 (le_refl 2) z y
    let rs1 := mkRegs12 z.reverse [] [] [] [] [] [] [] [] [] [] []
    have hrs1 : ∀ h, rs0.set 0 (z.reverse ++ rs0[q0.val]'h) = rs1 := fun _ => by
      change rs0.set 0 (z.reverse ++ []) = rs1; simp [rs0, rs1]
    rw [hrs1] at sR
    have hCp0 := hr1.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr2 := hr1.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hCp0
    obtain ⟨tC0, htC0, M2, hM2, sC0⟩ := sbCopy_exec (by decide : q0 ≠ q5) (by decide : q0 ≠ q9)
      (by decide : q5 ≠ q9) hCp0 rs1 rfl rfl M1 hM1 (y.map some)
    let rs2 := mkRegs12 z.reverse [] [] [] [] z.reverse [] [] [] [] [] []
    have hrs2 : ∀ h1 h2, rs1.set 5 (rs1[q0.val]'h1 ++ rs1[q5.val]'h2) = rs2 := fun _ _ => by
      change rs1.set 5 (z.reverse ++ []) = rs2; simp [rs1, rs2]
    rw [hrs2] at sC0
    have hDiv := hr2.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr3 := hr2.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hDiv
    obtain ⟨tDv, htDv, M3, hM3, sDv⟩ := sbDivConst_exec 10 (by decide) (by decide : q5 ≠ q10)
      hDiv rs2 rfl M2 hM2 (y.map some)
    let cap := z.length / 10
    let rs3 := mkRegs12 z.reverse [] [] [] [] [] [] [] [] [] (List.replicate cap true) []
    have hrs3 : ∀ h1 h2,
        (rs2.set 5 []).set 10 (List.replicate ((rs2[q5.val]'h1).length / 10) true ++ rs2[q10.val]'h2) = rs3 :=
      fun _ _ => by
        change (rs2.set 5 []).set 10 (List.replicate (z.reverse.length / 10) true ++ []) = rs3
        simp [rs2, rs3, cap]
    rw [hrs3] at sDv
    have hCp3 := hr3.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr4 := hr3.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hCp3
    obtain ⟨tC3, htC3, M4, hM4, sC3⟩ := sbCopy_exec (by decide : q10 ≠ q3) (by decide : q10 ≠ q9)
      (by decide : q3 ≠ q9) hCp3 rs3 rfl rfl M3 hM3 (y.map some)
    let rs4 := mkRegs12 z.reverse [] [] (List.replicate cap true) [] [] [] [] [] []
      (List.replicate cap true) []
    have hrs4 : ∀ h1 h2, rs3.set 3 (rs3[q10.val]'h1 ++ rs3[q3.val]'h2) = rs4 := fun _ _ => by
      change rs3.set 3 (List.replicate cap true ++ []) = rs4; simp [rs3, rs4]
    rw [hrs4] at sC3
    have hP3 := hr4.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr5 := hr4.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hP3
    obtain ⟨tP3, htP3, M5, hM5, sP3⟩ := lstack_push_exec q3 true hP3 rs4 rfl M4 hM4 (y.map some)
    let rs5 := mkRegs12 z.reverse [] [] (List.replicate (cap + 1) true) [] [] [] [] [] []
      (List.replicate cap true) []
    have hrs5 : ∀ h, rs4.set 3 (true :: rs4[q3.val]'h) = rs5 := fun _ => by
      change rs4.set 3 (true :: List.replicate cap true) = rs5
      simp [rs4, rs5, List.replicate_succ]
    rw [hrs5] at sP3
    have hFE := hr5.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr6 := hr5.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hFE
    obtain ⟨E, hE_le, hE_gt, tFE, htFE, M6, hM6, sFE⟩ := findMaxEBlock_exec hk hFE z M5 hM5 (y.map some)
    let rs6 := mkRegs12 z.reverse (List.replicate E true) [] (List.replicate (cap + 1) true)
      [] [] [] [] [] [] (List.replicate cap true) []
    have hrs6 : rs5.set 1 (List.replicate E true) = rs6 := rfl
    rw [hrs6] at sFE
    have hCl3 := hr6.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr7 := hr6.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hCl3
    obtain ⟨tc3, htc3, M7, hM7, sc3⟩ := sbClear_exec q3 hCl3 rs6 rfl M6 hM6 (y.map some)
    let rs7 := mkRegs12 z.reverse (List.replicate E true) [] [] [] [] [] [] [] []
      (List.replicate cap true) []
    have hrs7 : rs6.set 3 [] = rs7 := rfl
    rw [hrs7] at sc3
    have hCl10 := hr7.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr8 := hr7.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hCl10
    obtain ⟨tc10, htc10, M8, hM8, sc10⟩ := sbClear_exec q10 hCl10 rs7 rfl M7 hM7 (y.map some)
    let rs8 := mkRegs12 z.reverse (List.replicate E true) [] [] [] [] [] [] [] [] [] []
    have hrs8 : rs7.set 10 [] = rs8 := rfl
    rw [hrs8] at sc10
    have hPw2 := hr8.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr9 := hr8.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hPw2
    obtain ⟨tPw2, htPw2, M9, hM9, sPw2⟩ := sbUnaryPow2_exec (by decide : q1 ≠ q2)
      (by decide : q1 ≠ q9) (by decide : q2 ≠ q9) hPw2 rs8 rfl rfl rfl M8 hM8 (y.map some)
    have hEl : ∀ h, (rs8[q1.val]'h).length = E := fun _ => List.length_replicate
    rw [hEl] at sPw2 htPw2
    let rs9 := mkRegs12 z.reverse [] (List.replicate (2 ^ E) true) [] [] [] [] [] [] [] [] []
    have hrs9 : (rs8.set 1 []).set 2 (List.replicate (2 ^ E) true) = rs9 := rfl
    rw [hrs9] at sPw2
    have hPZ := hr9.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr10 := hr9.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hPZ
    obtain ⟨tPZ, htPZ, M10, hM10, sPZ⟩ := pushDelimXBlock_exec q0 hPZ rs9 rfl M9 hM9 (y.map some)
    have hrevZ : ∀ h, (rs9[q0.val]'h).reverse = z := fun _ => List.reverse_reverse z
    rw [hrevZ, ← List.map_append] at sPZ
    let rs10 := mkRegs12 [] [] (List.replicate (2 ^ E) true) [] [] [] [] [] [] [] [] []
    have hrs10 : rs9.set 0 [] = rs10 := rfl
    rw [hrs10] at sPZ
    have hPF := hr10.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr11 := hr10.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hPF
    obtain ⟨tPF, htPF, M11, hM11, sPF⟩ := lstack_pushRight_exec false hPF rs10 rfl M10 hM10
      ((bmPairWord z y).map some)
    have hPT := hr11.seq_left (Or.inr (compileLStackBlock_pos _))
    have hr12 := hr11.seq_right
    rw [entry_of_pos (compileLStackBlock_pos _)] at hPT
    obtain ⟨tPT, htPT, M12, hM12, sPT⟩ := lstack_pushRight_exec true hPT rs10 rfl M11 hM11
      (some false :: (bmPairWord z y).map some)
    obtain ⟨tPM, htPM, M13, hM13, sPM⟩ := sbRevPushMarkedPairsRight_exec q2 hr12
      rs10 rfl M12 hM12 (some true :: some false :: (bmPairWord z y).map some)
    let xPad := List.replicate (2 ^ E) true ++ false :: z
    have hR_pad : ∀ h, ((rs10[q2.val]'h).reverse.flatMap fun b => [some true, some b]) ++
        (some true :: some false :: (bmPairWord z y).map some) = (bmPairWord xPad y).map some := fun _ => by
      have hflat : ∀ m : Nat,
          ((List.replicate m true).flatMap fun b => [some true, some b]) ++
            (some true :: some false :: (bmPairWord z y).map some) =
            (bmPairWord (List.replicate m true ++ false :: z) y).map some := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
            simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append,
              bmPairWord, encodeDelimX, List.map_cons] at ihm ⊢
            exact congrArg (some true :: some true :: ·) ihm
      simpa [rs10, xPad] using hflat (2 ^ E)
    rw [hR_pad] at sPM
    have hrsEmpty : rs10.set 2 [] = List.replicate 12 [] := rfl
    rw [hrsEmpty] at sPM
    rw [exits1_app, entry_of_pos hWipe_pos] at sPM
    have hst_len : (stEncodeLeft (stWords (List.replicate 12 []))).length = 23 := by decide
    have sW := wipeLeftAndEnterHead_exec 23 hWipe (stEncodeLeft (stWords (List.replicate 12 [])))
      hst_len M13 (bmPairWord xPad y)
    have hTailQ_pos : 0 < (tailCallBlock qProg).len := hqProg_pos
    rw [entry_of_pos (B := wipeLeftAndEnterHead 23) (by decide), exits1_app,
      entry_of_pos (B := tailCallBlock qProg) hTailQ_pos] at sW
    rcases Option.isSome_iff_exists.mp (V.halts xPad y) with ⟨b, hb⟩
    have hqb : BinaryMachine.evaluate qProg (bmPairWord xPad y) (quasipolyBound k xPad.length + V.pad) =
        some b := hb
    obtain ⟨tQ, htQ, fin, sQ, hhoQ⟩ := tailCallBlock_exec hTail hqb
    have hcomb := execComp s0 (execComp s1 (execComp sR (execComp sC0 (execComp sDv (execComp sC3
      (execComp sP3 (execComp sFE (execComp sc3 (execComp sc10 (execComp sPw2 (execComp sPZ
        (execComp sPF (execComp sPT (execComp sPM (execComp sW sQ)))))))))))))))
    clear hWipe_pos hPrep_pos hInit_pos hAtom1 hInit hPrep hWipe hTail hfull hqProg_pos
      hRd hCp0 hDiv hCp3 hP3 hFE hCl3 hCl10 hPw2 hPZ hPF hPT
    -- Bound prep steps cleanly!
    let N := z.length + 10
    have hE_le_cap : E ≤ cap := by
      cases E with
      | zero => exact Nat.zero_le _
      | succ E' =>
          have : E' + 1 ≤ (E' + 1) ^ k := by
            calc E' + 1 = (E' + 1) ^ 1 := (Nat.pow_one _).symm
              _ ≤ (E' + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos _) hk
          omega
    have hN10 : 10 ≤ N := by dsimp only [N]; omega
    have hN2 : N ^ 2 = N * N := Nat.pow_two N
    have hN5 : N ^ 2 ≤ N ^ 5 := by
      have h5 : N ^ 5 = N ^ 2 * N ^ 3 := by ring
      have h1 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N (by omega)
      clear * - h5 h1; nlinarith
    have h2E_sq : 2 ^ E * 2 ^ E = 2 ^ (2 * E) := by
      rw [← Nat.pow_add, show E + E = 2 * E by omega]
    have h2E_ge1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have h2E_le_22E : 2 ^ E ≤ 2 ^ (2 * E) := Nat.pow_le_pow_right (by decide) (by omega)
    have hT_small : regsTotalLen rs1 ≤ N ∧ regsTotalLen rs2 ≤ 2 * N ∧ regsTotalLen rs3 ≤ 2 * N ∧
        regsTotalLen rs4 ≤ 2 * N ∧ regsTotalLen rs6 ≤ 3 * N ∧ regsTotalLen rs7 ≤ 2 * N ∧
        regsTotalLen rs8 ≤ 2 * N := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [mkRegs12_totalLen]; simp; dsimp only [cap, N]; omega)
    have hT_big : regsTotalLen rs9 ≤ N + 2 ^ E ∧ regsTotalLen rs10 = 2 ^ E := by
      constructor
      · rw [mkRegs12_totalLen]; simp; dsimp only [N]; omega
      · rw [mkRegs12_totalLen]; simp
    have htot_prep : 1 + 62 + tR + tC0 + tDv + tC3 + tP3 + tFE + tc3 + tc10 +
        tPw2 + tPZ + tPF + tPT + tPM + (3 * 23 + 1) ≤
        (k + 4) * N ^ 5 * 100000 + 10000 * N * 2 ^ (2 * E) + 10000 := by
      have hTpw : regsTotalLen rs8 + 2 ^ E ≤ 2 * N + 2 ^ E := by omega
      have hE_leN : E + 1 ≤ N := by dsimp only [cap, N]; omega
      have hPw2_b : tPw2 ≤ 100 * N * 2 ^ (2 * E) + 500 * N ^ 2 * 2 ^ E + 1000 * N ^ 2 := by
        have h83 : 83 * (regsTotalLen rs8 + 2 ^ E) + 222 * 12 + 347 ≤ 83 * (2 * N + 2 ^ E) + 3100 := by
          rw [Nat.add_assoc]
          exact Nat.add_le_add (Nat.mul_le_mul_left 83 hTpw) (by norm_num)
        have h16 : 16 * (regsTotalLen rs8 + 2 ^ E) + 64 * 12 + 105 ≤ 16 * (2 * N + 2 ^ E) + 900 := by
          rw [Nat.add_assoc]
          exact Nat.add_le_add (Nat.mul_le_mul_left 16 hTpw) (by norm_num)
        have h1 : 2 ^ E * (83 * (regsTotalLen rs8 + 2 ^ E) + 222 * 12 + 347) +
            (16 * (regsTotalLen rs8 + 2 ^ E) + 64 * 12 + 105) ≤
            2 ^ E * (83 * (2 * N + 2 ^ E) + 3100) + (16 * (2 * N + 2 ^ E) + 900) :=
          Nat.add_le_add (Nat.mul_le_mul_left (2 ^ E) h83) h16
        have h2 : (E + 1) * (2 ^ E * (83 * (regsTotalLen rs8 + 2 ^ E) + 222 * 12 + 347) +
            (16 * (regsTotalLen rs8 + 2 ^ E) + 64 * 12 + 105)) ≤
            N * (2 ^ E * (83 * (2 * N + 2 ^ E) + 3100) + (16 * (2 * N + 2 ^ E) + 900)) :=
          Nat.mul_le_mul hE_leN h1
        have h3 : 9 * (regsTotalLen rs8 + 2 ^ E) + (26 * 12 + 41) ≤ 18 * N + 9 * 2 ^ E + 400 := by
          rw [show 18 * N + 9 * 2 ^ E = 9 * (2 * N + 2 ^ E) by ring]
          exact Nat.add_le_add (Nat.mul_le_mul_left 9 hTpw) (by norm_num)
        have htPw2' : tPw2 ≤ (E + 1) * (2 ^ E * (83 * (regsTotalLen rs8 + 2 ^ E) + 222 * 12 + 347) +
            (16 * (regsTotalLen rs8 + 2 ^ E) + 64 * 12 + 105)) +
            (9 * (regsTotalLen rs8 + 2 ^ E) + (26 * 12 + 41)) := by
          simpa only [Nat.add_assoc] using htPw2
        have hsum : tPw2 ≤ N * (2 ^ E * (83 * (2 * N + 2 ^ E) + 3100) + (16 * (2 * N + 2 ^ E) + 900)) +
            (18 * N + 9 * 2 ^ E + 400) := le_trans htPw2' (Nat.add_le_add h2 h3)
        have hexp : N * (2 ^ E * (83 * (2 * N + 2 ^ E) + 3100) + (16 * (2 * N + 2 ^ E) + 900)) +
            (18 * N + 9 * 2 ^ E + 400) =
            83 * N * (2 ^ E * 2 ^ E) + 166 * (N ^ 2 * 2 ^ E) + 3116 * (N * 2 ^ E) +
              32 * N ^ 2 + 918 * N + 9 * 2 ^ E + 400 := by ring
        rw [hexp, h2E_sq, Nat.mul_assoc 83 N (2 ^ (2 * E))] at hsum
        rw [Nat.mul_assoc 100 N (2 ^ (2 * E)), Nat.mul_assoc 500 (N ^ 2) (2 ^ E)]
        have hN_le_N2 : N ≤ N ^ 2 := by clear * - hN2 hN10; nlinarith
        have h1_le_N2 : 1 ≤ N ^ 2 := le_trans (by clear * - hN10; omega : 1 ≤ N) hN_le_N2
        have h10N_N2 : 10 * N ≤ N ^ 2 := by rw [hN2, Nat.mul_comm 10 N]; exact Nat.mul_le_mul_left N hN10
        have hN2E : 10 * (N * 2 ^ E) ≤ N ^ 2 * 2 ^ E := by
          calc 10 * (N * 2 ^ E) = (10 * N) * 2 ^ E := by ring
            _ ≤ N ^ 2 * 2 ^ E := Nat.mul_le_mul_right _ h10N_N2
        have h2E_N2E : 2 ^ E ≤ N * 2 ^ E := by
          simpa using Nat.mul_le_mul_right (2 ^ E) (show 1 ≤ N by clear * - hN10; omega)
        have h0a := Nat.zero_le (N * 2 ^ (2 * E))
        have h0b := Nat.zero_le (N ^ 2 * 2 ^ E)
        have h0c := Nat.zero_le (N ^ 2)
        have h0d := Nat.zero_le (N * 2 ^ E)
        clear * - hsum hN_le_N2 h1_le_N2 h10N_N2 hN2E h2E_N2E h0a h0b h0c h0d; linarith
      have hPZ_b : tPZ ≤ 100 * N * 2 ^ E + 100 * N ^ 2 := by
        have hl9 : ∀ h, (rs9[q0.val]'h).reverse.length = z.length := fun _ => by
          change z.reverse.reverse.length = z.length; simp
        rw [hl9] at htPZ
        have hzN1 : z.length + 1 ≤ N := by dsimp only [N]; omega
        have h2 : 18 * regsTotalLen rs9 + 48 * 12 + 60 ≤ 18 * (N + 2 ^ E) + 700 := by
          rw [Nat.add_assoc]
          exact Nat.add_le_add (Nat.mul_le_mul_left 18 hT_big.1) (by norm_num)
        have hmulZ : tPZ ≤ 18 * (N * 2 ^ E) + 18 * N ^ 2 + 700 * N := by
          calc tPZ ≤ N * (18 * (N + 2 ^ E) + 700) := le_trans htPZ (Nat.mul_le_mul hzN1 h2)
            _ = 18 * (N * 2 ^ E) + 18 * N ^ 2 + 700 * N := by ring
        have h10N_N2 : 10 * N ≤ N ^ 2 := by rw [hN2, Nat.mul_comm 10 N]; exact Nat.mul_le_mul_left N hN10
        have h0a := Nat.zero_le (N * 2 ^ E)
        have h0b := Nat.zero_le (N ^ 2)
        rw [Nat.mul_assoc 100 N (2 ^ E)]
        clear * - hmulZ h10N_N2 h0a h0b; linarith
      have hPF_b : tPF ≤ 10 * 2 ^ E + 300 := by rw [hT_big.2] at htPF; clear * - htPF; omega
      have hPT_b : tPT ≤ 10 * 2 ^ E + 300 := by rw [hT_big.2] at htPT; clear * - htPT; omega
      have hPM_b : tPM ≤ 1000 * 2 ^ (2 * E) + 1000 * 2 ^ E + 1000 := by
        rw [hT_big.2] at htPM
        have hlen2 : ∀ h, (rs10[q2.val]'h).length = 2 ^ E := fun _ => List.length_replicate
        rw [hlen2] at htPM
        clear * - htPM h2E_sq h2E_ge1; nlinarith
      have hN2_2E : N ^ 2 * 2 ^ E ≤ N ^ 5 + N * 2 ^ (2 * E) := by
        by_cases hcmp : 2 ^ E ≤ N
        · have h1 : N ^ 2 * 2 ^ E ≤ N ^ 2 * N := Nat.mul_le_mul_left _ hcmp
          have h2 : N ^ 2 * N ≤ N ^ 5 := by
            rw [show N ^ 5 = (N ^ 2 * N) * N ^ 2 by ring]
            exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 N (by clear * - hN10; omega))
          clear * - h1 h2; omega
        · have hlt : N ≤ 2 ^ E := by clear * - hcmp; omega
          have h1 : N * (N * 2 ^ E) ≤ N * (2 ^ E * 2 ^ E) := Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ hlt)
          rw [h2E_sq] at h1
          have h2 : N ^ 2 * 2 ^ E = N * (N * 2 ^ E) := by ring
          clear * - h1 h2; omega
      have hN_2E : N * 2 ^ E ≤ N * 2 ^ (2 * E) := Nat.mul_le_mul_left N h2E_le_22E
      have hsum4 : (k + 4) * N ^ 5 * 100000 = (k + 2) * N ^ 5 * 100000 + 2 * N ^ 5 * 100000 := by ring
      have h10 : 1000 * 2 ^ (2 * E) ≤ 1000 * N * 2 ^ (2 * E) := by
        have := Nat.mul_le_mul_right (2 ^ (2 * E)) (show 1000 ≤ 1000 * N by clear * - hN10; omega)
        clear * - this; omega
      have h500 : 500 * (N ^ 2 * 2 ^ E) ≤ 500 * N ^ 5 + 500 * N * 2 ^ (2 * E) := by
        clear * - hN2_2E; linarith
      have hsmall_tight : 1 + 62 + tR + tC0 + tDv + tC3 + tP3 + tc3 + tc10 + (3 * 23 + 1) ≤
          N ^ 5 * 100000 := by
        have hT0' : regsTotalLen rs0 = 0 := rfl
        have hzN : z.length + 1 ≤ N := by dsimp only [N]; omega
        have hcapN : cap + 1 ≤ N := by dsimp only [cap, N]; omega
        have htR_b : tR ≤ 2000 * N ^ 2 := by
          clear * - htR hT0' hzN hN2 hN10; rw [hT0'] at htR; nlinarith
        have htC0_b : tC0 ≤ 2000 * N ^ 2 := by
          have hl : ∀ h, (rs1[q0.val]'h).length = z.length := fun _ => List.length_reverse
          rw [hl] at htC0
          have hT := hT_small.1
          clear * - htC0 hT hzN hN2 hN10; nlinarith
        have htDv_b : tDv ≤ 2000 * N ^ 2 := by
          have hl : ∀ h, (rs2[q5.val]'h).length = z.length := fun _ => List.length_reverse
          rw [hl] at htDv
          have hT := hT_small.2.1
          have hdivN : z.length / 10 + 1 ≤ N := hcapN
          clear * - htDv hT hdivN hN2 hN10; nlinarith
        have htC3_b : tC3 ≤ 2000 * N ^ 2 := by
          have hl : ∀ h, (rs3[q10.val]'h).length = cap := fun _ => List.length_replicate
          rw [hl] at htC3
          have hT := hT_small.2.2.1
          clear * - htC3 hT hcapN hN2 hN10; nlinarith
        have htP3_b : tP3 ≤ 1000 * N := by
          have hT := hT_small.2.2.2.1
          clear * - htP3 hT hN10; omega
        have htc3_b : tc3 ≤ 1000 * N ^ 2 := by
          have hl : ∀ h, (rs6[q3.val]'h).length = cap + 1 := fun _ => List.length_replicate
          rw [hl] at htc3
          have hT := hT_small.2.2.2.2.1
          clear * - htc3 hT hcapN hN2 hN10; nlinarith
        have htc10_b : tc10 ≤ 1000 * N ^ 2 := by
          have hl : ∀ h, (rs7[q10.val]'h).length = cap := fun _ => List.length_replicate
          rw [hl] at htc10
          have hT := hT_small.2.2.2.2.2.1
          clear * - htc10 hT hcapN hN2 hN10; nlinarith
        have hN_le_N2 : N ≤ N ^ 2 := by clear * - hN2 hN10; nlinarith
        have h1_le_N2 : 1 ≤ N ^ 2 := le_trans (by clear * - hN10; omega : 1 ≤ N) hN_le_N2
        clear * - htR_b htC0_b htDv_b htC3_b htP3_b htc3_b htc10_b hN_le_N2 h1_le_N2 hN5
        linarith
      have h2E_N : 2 ^ E ≤ N * 2 ^ (2 * E) := by
        have := Nat.mul_le_mul_right (2 ^ (2 * E)) (show 1 ≤ N by clear * - hN10; omega)
        clear * - this h2E_le_22E; linarith
      have h500_assoc : 500 * N ^ 2 * 2 ^ E = 500 * (N ^ 2 * 2 ^ E) := by ring
      change tFE ≤ (k + 2) * N ^ 5 * 100000 at htFE
      have h1_N5 : 1 ≤ N ^ 5 := le_trans (by clear * - hN2 hN10; nlinarith : 1 ≤ N ^ 2) hN5
      have hN2_N5 : 1000 * N ^ 2 ≤ 1000 * N ^ 5 := Nat.mul_le_mul_left 1000 hN5
      clear * - hsmall_tight htFE hPw2_b hPZ_b hPF_b hPT_b hPM_b hN2_N5 h1_N5 hN_2E
        hsum4 h10 h500 h500_assoc h2E_N
      linarith
    refine ⟨E, hE_le, hE_gt, b, hb, evaluate_of_executes_halt ?_ hcomb hhoQ⟩
    change 1 + (62 + (tR + (tC0 + (tDv + (tC3 + (tP3 + (tFE + (tc3 + (tc10 +
      (tPw2 + (tPZ + (tPF + (tPT + (tPM + (3 * 23 + 1 + tQ))))))))))))))) ≤
      (k + 4) * N ^ 5 * 100000 + 10000 * N * 2 ^ (2 * E) + 10000 + quasipolyBound k xPad.length + V.pad
    clear * - htot_prep htQ; linarith
  exact hsim_run

attribute [irreducible] padDiagLowerPrepBlock

/-- Lower bound: for every `k ≥ 1`, `padDiagLang k ∉ InClockedNTIME (quasipolyBound k)`. -/
theorem padDiagLang_not_inClockedNTIME_quasipoly {k : Nat} (hk : 1 ≤ k) :
    ¬ InClockedNTIME (quasipolyBound k) (padDiagLang k) := by
  intro ⟨V, hVdec⟩
  obtain ⟨simProg, hfull⟩ : ∃ simProg : Program,
      Installed (padDiagLowerBlock k (decodeProgram V.code)) simProg 0 (fun i => i.elim0) :=
    ⟨(padDiagLowerBlock k (decodeProgram V.code)).toProgram, Installed.toProgram _⟩
  have hsim_run := padDiagLowerBlock_sim_run hk V hfull
  clear hfull
  -- Choose threshold `r_min` large enough that for all `z.length ≥ r_min`:
  -- 1. `(E + 1)^(k + 1) ≤ 2 ^ E` (so `z.length + 3 ≤ 2 ^ E`, hence `log2Shift xPad.length ≤ E + 1`);
  -- 2. `2 * z.length ≤ E ^ (k + 1)` (so `padDiagLang k xPad = diagLang z`);
  -- 3. `tPrep + quasipolyBound k xPad.length + V.pad ≤ diagWBound z.length cSim` and `≤ 2 ^ diagShift z.length cSim`.
  obtain ⟨E₁, hE₁⟩ := pow_add_one_le_two_pow_eventually (k + 2)
  obtain ⟨EminV, hEm_4k, hEm_E1, hEm_60⟩ : ∃ EminV : Nat, 4 * k + 60 ≤ EminV ∧ E₁ ≤ EminV ∧ 60 ≤ EminV :=
    ⟨max (max (4 * k + 60) E₁) 60, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
  let r_min := 10 * (EminV + 2) ^ k + 1000
  obtain ⟨r_p5, hr_p5⟩ := pow_add_one_le_two_pow_eventually 7
  obtain ⟨cSimV, hcSim_pad, hcSim_rmin, hcSim_rp5, hcSim_2000⟩ : ∃ cSimV : Nat,
      (k + 4) * 1000000 + V.pad + 100000 ≤ cSimV ∧ r_min ≤ cSimV ∧ 5 * r_p5 + 200 ≤ cSimV ∧ 2000 ≤ cSimV :=
    ⟨max ((k + 4) * 1000000 + V.pad + 100000) (max r_min (max (5 * r_p5 + 200) 2000)), le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  let eSim := Encodable.encode simProg
  refine diagWindow_contradiction eSim cSimV (fun idx hka _ => ?_)
  let z := diagWord eSim cSimV idx
  have hz_len : eSim + cSimV + 514 ≤ z.length := by
    dsimp only [z]; simp only [diagWord_length, diagA] at hka ⊢; clear * - hka; omega
  have hr_ge_min : r_min ≤ z.length := by clear * - hz_len hcSim_rmin; omega
  obtain ⟨E, hE_le, hE_gt, _, _, _⟩ := hsim_run z []
  have hE_ge_min : EminV ≤ E := by
    by_contra hlt
    have hle : E + 1 ≤ EminV := by clear * - hlt; omega
    have hpow : (E + 1) ^ k ≤ EminV ^ k := Nat.pow_le_pow_left hle k
    have hlt2 : EminV ^ k ≤ (EminV + 2) ^ k := Nat.pow_le_pow_left (by clear * -; omega) k
    dsimp only [r_min] at hr_ge_min
    clear * - hE_gt hpow hlt2 hr_ge_min; omega
  clear r_min hr_ge_min hcSim_rmin
  have hE_ratio1 : (E + 1) ^ k ≤ 2 * E ^ k := by
    have hb := bernoulli_pow_succ_le E k (by clear * - hEm_4k hE_ge_min; omega)
    have h2 : E ≤ 2 * (E - k) := by clear * - hEm_4k hE_ge_min; omega
    have h1 : (E + 1) ^ k * E ≤ (E + 1) ^ k * (2 * (E - k)) := Nat.mul_le_mul_left _ h2
    have h3 : (E + 1) ^ k * (2 * (E - k)) ≤ 2 * E ^ (k + 1) := by
      calc (E + 1) ^ k * (2 * (E - k)) = 2 * ((E + 1) ^ k * (E - k)) := by ring
        _ ≤ 2 * E ^ (k + 1) := Nat.mul_le_mul_left 2 hb
    have h4 : 2 * E ^ (k + 1) = (2 * E ^ k) * E := by ring
    have h5 : (E + 1) ^ k * E ≤ (2 * E ^ k) * E := le_trans (le_trans h1 h3) (le_of_eq h4)
    exact Nat.le_of_mul_le_mul_right h5 (by clear * - hEm_60 hE_ge_min; omega)
  have hbl_pow2 : binLen (2 ^ E) - 1 = E := by
    have hne : 2 ^ E ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos E)
    simp only [binLen, hne, ↓reduceIte, Nat.add_sub_cancel, Nat.log2_two_pow]
  have hcond_z : 2 * z.length ≤ (binLen (2 ^ E) - 1) ^ (k + 1) := by
    rw [hbl_pow2, Nat.pow_succ E k, Nat.mul_comm (E ^ k) E]
    have hr_ub : z.length ≤ 10 * (E + 1) ^ k + 9 := by clear * - hE_gt; omega
    have h60 : 60 * E ^ k ≤ E * E ^ k := Nat.mul_le_mul_right _ (by clear * - hEm_60 hE_ge_min; omega)
    have hEk_pos : 1 ≤ E ^ k := Nat.one_le_pow k E (by clear * - hEm_60 hE_ge_min; omega)
    clear * - hr_ub hE_ratio1 h60 hEk_pos; omega
  let xPad := List.replicate (2 ^ E) true ++ false :: z
  have hxPad_len : xPad.length = 2 ^ E + 1 + z.length := by simp [xPad]; clear * -; omega
  have hpow_E1 : (E + 1) ^ (k + 1) ≤ 2 ^ E := by
    have hbig := hE₁ (E + 1) (by clear * - hEm_E1 hE_ge_min; omega)
    have h2 : 2 * (E + 1) ^ (k + 1) ≤ (E + 1) ^ (k + 2) := by
      rw [Nat.pow_succ (E + 1) (k + 1), Nat.mul_comm ((E + 1) ^ (k + 1)) (E + 1)]
      exact Nat.mul_le_mul_right _ (by clear * - hEm_60 hE_ge_min; omega)
    rw [Nat.pow_succ 2 E, Nat.mul_comm (2 ^ E) 2] at hbig
    clear * - hbig h2; omega
  have hz_le_2E : z.length + 3 ≤ 2 ^ E := by
    have hr_ub : z.length ≤ 10 * (E + 1) ^ k + 9 := by clear * - hE_gt; omega
    have hpow_eq : (E + 1) ^ (k + 1) = (E + 1) * (E + 1) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow_eq] at hpow_E1
    have h60 : 60 * (E + 1) ^ k ≤ (E + 1) * (E + 1) ^ k :=
      Nat.mul_le_mul_right _ (by clear * - hEm_60 hE_ge_min; omega)
    have hEk_pos : 1 ≤ (E + 1) ^ k := Nat.one_le_pow k (E + 1) (Nat.succ_pos E)
    clear * - hr_ub hpow_E1 h60 hEk_pos; omega
  have hlog_xPad : log2Shift xPad.length ≤ E + 1 := by
    unfold log2Shift
    have h2 : xPad.length + 2 ≤ 2 ^ (E + 1) := by rw [Nat.pow_succ, Nat.mul_two]; clear * - hxPad_len hz_le_2E; omega
    have h1 := nat_log2_mono h2; rwa [Nat.log2_two_pow] at h1
  have hqp_le : quasipolyBound k xPad.length ≤ 2 ^ (z.length / 5) := by
    unfold quasipolyBound; apply Nat.pow_le_pow_right (by decide)
    calc (log2Shift xPad.length) ^ k ≤ (E + 1) ^ k := Nat.pow_le_pow_left hlog_xPad k
      _ ≤ 2 * E ^ k := hE_ratio1
      _ ≤ z.length / 5 := by clear * - hE_le; omega
  have hE_le_cap : E ≤ z.length / 10 := by
    cases E with
    | zero => exact Nat.zero_le _
    | succ E' =>
        have h1 : E' + 1 ≤ (E' + 1) ^ k := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos E') hk
        clear * - h1 hE_le; omega
  -- Bound the total step budget `B_tot` below BOTH `diagWBound z.length cSimV` and `2 ^ diagShift z.length cSimV`!
  let tPrep := (k + 4) * (z.length + 10) ^ 5 * 100000 + 10000 * (z.length + 10) * 2 ^ (2 * E) + 10000
  let B_tot := tPrep + quasipolyBound k xPad.length + V.pad
  have hB_le_W : B_tot + 1 ≤ diagWBound z.length cSimV := by
    have hz_5 : z.length / 5 ≥ r_p5 := by clear * - hz_len hcSim_rp5; omega
    have h6pow : (z.length / 5 + 1) ^ 6 ≤ 2 ^ (z.length / 5) := by
      have hbig := hr_p5 (z.length / 5 + 1) (by clear * - hz_5; omega)
      have h2 : 2 * (z.length / 5 + 1) ^ 6 ≤ (z.length / 5 + 1) ^ 7 := by
        rw [Nat.pow_succ (z.length / 5 + 1) 6, Nat.mul_comm ((z.length / 5 + 1) ^ 6) (z.length / 5 + 1)]
        exact Nat.mul_le_mul_right _ (by clear * - hz_len hcSim_2000; omega)
      rw [Nat.pow_succ 2 (z.length / 5), Nat.mul_comm (2 ^ (z.length / 5)) 2] at hbig
      clear * - hbig h2; omega
    have h5le : z.length + 10 ≤ 6 * (z.length / 5 + 1) := by clear * - hz_len hcSim_2000; omega
    have hN5_le : (z.length + 10) ^ 5 ≤ 6 ^ 5 * 2 ^ (z.length / 5) := by
      have h1 : (z.length + 10) ^ 5 ≤ (6 * (z.length / 5 + 1)) ^ 5 := Nat.pow_le_pow_left h5le 5
      have h2 : (z.length / 5 + 1) ^ 5 ≤ (z.length / 5 + 1) ^ 6 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      rw [Nat.mul_pow] at h1
      exact le_trans h1 (Nat.mul_le_mul_left _ (le_trans h2 h6pow))
    have hN1_le : z.length + 10 ≤ 2 ^ (z.length / 10) := by
      have h3 : 200 ≤ z.length / 10 := by clear * - hz_len hcSim_2000; omega
      have hlin : ∀ m : Nat, 200 ≤ m → 12 * m ≤ 2 ^ m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base =>
            calc 12 * 200 ≤ 2 ^ 12 := by norm_num
              _ ≤ 2 ^ 200 := Nat.pow_le_pow_right (by decide) (by norm_num)
        | succ m hm' ihm => rw [Nat.pow_succ, Nat.mul_two]; clear * - hm' ihm; omega
      have h4 := hlin (z.length / 10) h3
      clear * - h3 h4; omega
    have h22E_le : 2 ^ (2 * E) ≤ 2 ^ (z.length / 5) :=
      Nat.pow_le_pow_right (by decide) (by clear * - hE_le_cap; omega)
    have hcSim_lt : cSimV < 2 ^ binLen cSimV := lt_two_pow_binLen cSimV
    have hterm1 : (k + 4) * (z.length + 10) ^ 5 * 100000 ≤ cSimV * 2 ^ (z.length / 5 + 13) := by
      have hk4 : (k + 4) * 100000 ≤ cSimV :=
        le_trans (Nat.mul_le_mul_left (k + 4) (by norm_num : 100000 ≤ 1000000))
          (le_trans (Nat.le_add_right _ V.pad) (le_trans (Nat.le_add_right _ 100000) hcSim_pad))
      calc (k + 4) * (z.length + 10) ^ 5 * 100000
          = ((k + 4) * 100000) * (z.length + 10) ^ 5 := by ring
        _ ≤ cSimV * (6 ^ 5 * 2 ^ (z.length / 5)) := Nat.mul_le_mul hk4 hN5_le
        _ ≤ cSimV * (2 ^ 13 * 2 ^ (z.length / 5)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
        _ = cSimV * 2 ^ (z.length / 5 + 13) := by rw [← Nat.pow_add, Nat.add_comm 13]
    have hterm2 : 10000 * (z.length + 10) * 2 ^ (2 * E) ≤ cSimV * 2 ^ (z.length / 5 + z.length / 10) := by
      have h104 : 10000 ≤ cSimV := le_trans (by norm_num : 10000 ≤ 100000)
        (le_trans (Nat.le_add_left 100000 _) hcSim_pad)
      calc 10000 * (z.length + 10) * 2 ^ (2 * E)
          ≤ cSimV * 2 ^ (z.length / 10) * 2 ^ (z.length / 5) :=
            Nat.mul_le_mul (Nat.mul_le_mul h104 hN1_le) h22E_le
        _ = cSimV * 2 ^ (z.length / 5 + z.length / 10) := by
            rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (z.length / 10)]
    have hexp_le : z.length / 5 + z.length / 10 ≤ z.length / 3 := by clear * -; omega
    have hexp13_le : z.length / 5 + 13 ≤ z.length / 3 := by clear * - hz_len hcSim_2000; omega
    have h2_3 : 1 ≤ 2 ^ (z.length / 3) := Nat.one_le_two_pow
    have hB_le : B_tot + 1 ≤ 4 * cSimV * 2 ^ (z.length / 3) := by
      have h1 : cSimV * 2 ^ (z.length / 5 + 13) ≤ cSimV * 2 ^ (z.length / 3) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp13_le)
      have h2 : cSimV * 2 ^ (z.length / 5 + z.length / 10) ≤ cSimV * 2 ^ (z.length / 3) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp_le)
      have h3 : quasipolyBound k xPad.length ≤ cSimV * 2 ^ (z.length / 3) := by
        have hq1 : quasipolyBound k xPad.length ≤ 2 ^ (z.length / 3) :=
          le_trans hqp_le (Nat.pow_le_pow_right (by decide) (by clear * -; omega))
        have hc1 : 1 ≤ cSimV := le_trans (by decide : 1 ≤ 2000) hcSim_2000
        calc quasipolyBound k xPad.length ≤ 1 * 2 ^ (z.length / 3) := by simpa using hq1
          _ ≤ cSimV * 2 ^ (z.length / 3) := Nat.mul_le_mul_right _ hc1
      have h4 : 10000 + V.pad + 1 ≤ cSimV * 2 ^ (z.length / 3) := by
        have hcv : 10000 + V.pad + 1 ≤ cSimV := by
          have : V.pad + 100000 ≤ (k + 4) * 1000000 + V.pad + 100000 := by
            rw [Nat.add_assoc]; exact Nat.le_add_left _ _
          have h10 : 10000 + V.pad + 1 ≤ V.pad + 100000 := by clear * -; omega
          exact le_trans h10 (le_trans this hcSim_pad)
        exact le_trans hcv (Nat.le_mul_of_pos_right cSimV h2_3)
      change (k + 4) * (z.length + 10) ^ 5 * 100000 + 10000 * (z.length + 10) * 2 ^ (2 * E) + 10000 +
          quasipolyBound k xPad.length + V.pad + 1 ≤ 4 * cSimV * 2 ^ (z.length / 3)
      clear * - hterm1 hterm2 h1 h2 h3 h4; linarith
    unfold diagWBound
    calc B_tot + 1 ≤ 4 * cSimV * 2 ^ (z.length / 3) := hB_le
      _ ≤ 4 * 2 ^ binLen cSimV * 2 ^ (z.length / 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (le_of_lt hcSim_lt))
      _ = 2 ^ (z.length / 3 + binLen cSimV + 2) := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add, ← Nat.pow_add]
          congr 1; clear * -; omega
      _ ≤ 2 ^ (z.length / 3 + binLen cSimV + 3) := Nat.pow_le_pow_right (by decide) (by clear * -; omega)
  have hW_le_T : diagWBound z.length cSimV ≤ 2 ^ diagShift z.length cSimV := by
    unfold diagWBound diagShift
    apply Nat.pow_le_pow_right (by decide)
    -- Prove `24 * binLen (z.length + 1) ≤ z.length` for `z.length ≥ 2000`.
    have h24 : 24 * binLen (z.length + 1) ≤ z.length := by
      have hge2000 : 2000 ≤ z.length := by clear * - hz_len hcSim_2000; omega
      have hnz : z.length + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [binLen, hnz, ↓reduceIte]
      have hlog : ∀ m : Nat, 2000 ≤ m → 24 * (Nat.log2 (m + 1) + 1) ≤ m := fun m hm => by
        by_contra hgt
        have hge : m / 24 ≤ Nat.log2 (m + 1) := by clear * - hgt; omega
        have hpow : 2 ^ (m / 24) ≤ m + 1 :=
          le_trans (Nat.pow_le_pow_right (by decide) hge) (Nat.log2_self_le (Nat.succ_ne_zero _))
        have h24_exp : ∀ q : Nat, 83 ≤ q → 24 * (q + 1) + 1 < 2 ^ q := fun q hq => by
          induction q, hq using Nat.le_induction with
          | base =>
              calc 24 * (83 + 1) + 1 < 2 ^ 12 := by norm_num
                _ ≤ 2 ^ 83 := Nat.pow_le_pow_right (by decide) (by norm_num)
          | succ r _ ihr => rw [Nat.pow_succ, Nat.mul_two]; clear * - ihr; omega
        have h83 := h24_exp (m / 24) (by clear * - hm; omega)
        clear * - hm hpow h83; omega
      exact hlog z.length hge2000
    clear * - h24; omega
  have hB_le_T : B_tot ≤ 2 ^ diagShift z.length cSimV :=
    le_trans (le_trans (Nat.le_succ B_tot) hB_le_W) hW_le_T
  -- Match `diagLang z = true` against the `diagWindow_contradiction` witness equivalence on `eSim`.
  have hpad_eq : padDiagLang k xPad = diagLang z := by
    unfold padDiagLang
    have hp : parseUnary xPad = some (2 ^ E, z) := by
      have h1 : xPad = unary (2 ^ E) ++ z := by simp [xPad, unary, List.append_assoc]
      rw [h1, parseUnary_append]
    rw [hp]; simp only [hcond_z, ↓reduceIte]
  have hunique_E : ∀ y : Word, ∃ b : Bool,
      BinaryMachine.evalCode V.code (bmPairWord xPad y) (quasipolyBound k xPad.length + V.pad) = some b ∧
      BinaryMachine.evaluate simProg (bmPairWord z y) B_tot = some b := by
    intro y
    obtain ⟨E', hE'1, hE'2, b, hb1, hb2⟩ := hsim_run z y
    have hEeq : E' = E := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (E' + 1) ^ k ≤ E ^ k := Nat.pow_le_pow_left hlt k
        clear * - h1 hE_le hE'2; omega
      · have h1 : (E + 1) ^ k ≤ E' ^ k := Nat.pow_le_pow_left hgt k
        clear * - h1 hE'1 hE_gt; omega
    subst hEeq
    exact ⟨b, hb1, hb2⟩
  generalize hB_gen : B_tot = Bv at hB_le_W hB_le_T hunique_E
  clear hB_gen B_tot tPrep hsim_run hW_le_T hE_le_cap hqp_le hlog_xPad hz_le_2E hpow_E1 hxPad_len
    hcond_z hbl_pow2 hE_ratio1 hE_ge_min hEm_4k hEm_E1 hEm_60 hcSim_pad hcSim_rp5 hcSim_2000
    hz_len hE_le hE_gt
  dsimp only
  rw [← hpad_eq, hVdec xPad, ClockedNDVerifier.accepts_iff_unbounded]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨b, hbV, hbS⟩ := hunique_E y; rw [hy] at hbV; cases hbV
    let y' := y.take (Bv + 1)
    have htake : (bmPairWord z y).take (Bv + 1) = (bmPairWord z y').take (Bv + 1) := by
      simp only [bmPairWord, List.take_append, y', List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]
    have hbS' : BinaryMachine.evaluate simProg (bmPairWord z y') Bv = some true := by
      rwa [← BinaryCrossingLowerBound.evaluate_eq_of_take_eq simProg htake]
    refine ⟨y', le_trans (List.length_take_le _ _) hB_le_W, ?_⟩
    dsimp only [eSim]; rw [BinaryMachine.evalCode_encode]; exact evaluate_mono hB_le_T hbS'
  · rintro ⟨y, _, hy⟩
    dsimp only [eSim] at hy; rw [BinaryMachine.evalCode_encode] at hy
    obtain ⟨b, hbV, hbS⟩ := hunique_E y
    have hsame := evaluate_mono hB_le_T hbS; rw [hy] at hsame; cases hsame; exact ⟨y, hbV⟩

/-- **Unconditional Quasipolynomial `ClockedNTimeHierarchyGap` Inhabitation
(`clocked_ntime_hierarchy_gap_inhabited`):**
For every `k ≥ 1`, `ClockedNTimeHierarchyGap (quasipolyBound k) (quasipolyBound (k + 1))` is
unconditionally inhabited by `padDiagLang k` over concrete physical `BinaryMachine.evalCode`. -/
theorem clocked_ntime_hierarchy_gap_inhabited {k : Nat} (hk : 1 ≤ k) :
    Nonempty (ClockedNTimeHierarchyGap (quasipolyBound k) (quasipolyBound (k + 1))) :=
  ⟨⟨padDiagLang k, padDiagLang_inClockedNTIME_quasipoly hk,
    padDiagLang_not_inClockedNTIME_quasipoly hk⟩⟩

/-- **Unconditional Polynomial-to-Quasipolynomial `ClockedNTimeHierarchyGap` Inhabitation:**
For every polynomial `polyBound c d`, `ClockedNTimeHierarchyGap (polyBound c d) (quasipolyBound 3)`
is unconditionally inhabited by `padDiagLang 2`. -/
theorem clocked_ntime_hierarchy_gap_poly_to_quasipoly (c d : Nat) :
    Nonempty (ClockedNTimeHierarchyGap (polyBound c d) (quasipolyBound 3)) :=
  ⟨⟨padDiagLang 2, padDiagLang_inClockedNTIME_quasipoly (by decide), fun hPoly =>
    padDiagLang_not_inClockedNTIME_quasipoly (k := 2) (by decide)
      (inClockedNTIME_mono_eventually (polyBound_le_quasipolyBound_eventually c d) hPoly)⟩⟩

/-- **Unconditional Constant-to-Quasipolynomial `ClockedNTimeHierarchyGap` Inhabitation:**
`ClockedNTimeHierarchyGap (quasipolyBound 0) (quasipolyBound 2)` is unconditionally inhabited
by `padDiagLang 1`. -/
theorem clocked_ntime_hierarchy_gap_const_to_quasipoly :
    Nonempty (ClockedNTimeHierarchyGap (quasipolyBound 0) (quasipolyBound 2)) :=
  ⟨⟨padDiagLang 1, padDiagLang_inClockedNTIME_quasipoly le_rfl, fun h0 =>
    padDiagLang_not_inClockedNTIME_quasipoly (k := 1) le_rfl
      (inClockedNTIME_mono_eventually ⟨0, fun n _ => quasipolyBound_mono_exp (Nat.zero_le 1) n⟩ h0)⟩⟩

end UnconditionalClockedHierarchy

end PNP.ClockedNTimeHierarchyCore

