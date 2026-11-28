/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OracleCircuit
import PNP.ClockedSearch
import PNP.BinaryBlock
import PNP.BinaryCounter
import PNP.BinaryExternalDecider
import PNP.BinaryFramedCall
import PNP.MovingPacketSimulator

/-!
# Core `BinaryMachine` Codecs, `BinaryBlock` Combinators, and Left-Stack Compiler

This core infrastructure module provides the shared word encodings, `BinaryBlock` relocatable
machine combinators, and left-stack machine compiler used by `PNP.WilliamsBinaryInstantiation`:

- **Self-delimiting codecs (`encodeDelimX`, `bmPairWord`, `diagWord`, `parseDiagWord`):**
  Prefix-free 2-bit-per-symbol pairing on binary words and canonical `(e, c, k)` diagonal words.
- **Relocatable `BinaryBlock` & framed call primitives (`branch3Program`, `framedCallBlock`,
  `parseDiagInput`, `wipeRightNonBlank`, `loop2`, `baselineProgram_tight_clock`):** Exact
  transition-counted tape primitives allowing subroutines to run cleanly over `Word` suffixes
  without corrupting left-hand state.
- **Left-stack register compiler (`stEncodeLeft`, `stWords`, `stLeftTape`):** Compiles multi-stack
  programs onto a single physical one-tape `BinaryMachine` with verified transition bounds.
-/

namespace PNP.WilliamsBinaryInstantiation

open PNP.BinaryMachine
open PNP.BinaryBlock
open PNP.BinarySubroutineComposition
open PNP.OracleCircuit
open PNP.ClockedSearch

/-- Alias for binary input and witness words (`List Bool`). -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Concrete `BinaryMachine` Classes & Audit of Abstract `WilliamsComplexitySystem` -/

/-- Prefix-free 2-bit-per-symbol encoding of `x` terminated by `[false, false]`:
each bit `b` of `x` becomes `[true, b]`, so a 1-tape `BinaryMachine` finds the exact end of `x`
in `2 * x.length + 2` transitions without scanning a unary length header. -/
def encodeDelimX : Word → Word
  | [] => [false, false]
  | b :: bs => true :: b :: encodeDelimX bs

/-- Exact bit length of the self-delimiting prefix encoding `encodeDelimX x`. -/
@[simp]
theorem encodeDelimX_length (x : Word) : (encodeDelimX x).length = 2 * x.length + 2 := by
  induction x with
  | nil => rfl
  | cons _ bs ih =>
      simp only [encodeDelimX, List.length_cons, ih]
      omega

/-- Self-delimiting pairing `(x, y) ↦ encodeDelimX x ++ y` on binary words. -/
def bmPairWord (x y : Word) : Word :=
  encodeDelimX x ++ y

/-- Inverse parser for `bmPairWord`, returning `none` unless `xs` begins with a valid
`encodeDelimX x` prefix terminated by `[false, false]`. -/
def bmUnpairWord : Word → Option (Word × Word)
  | false :: false :: rest => some ([], rest)
  | true :: b :: rest => (bmUnpairWord rest).map fun p => (b :: p.1, p.2)
  | _ => none

/-- Exact length of paired encoding `bmPairWord x y`. -/
@[simp]
theorem bmPairWord_length (x y : Word) :
    (bmPairWord x y).length = 2 * x.length + y.length + 2 := by
  simp only [bmPairWord, List.length_append, encodeDelimX_length]
  omega

/-- Round-trip correctness: `bmUnpairWord` recovers `(x, y)` from `bmPairWord x y`. -/
@[simp]
theorem bmUnpairWord_bmPairWord (x y : Word) :
    bmUnpairWord (bmPairWord x y) = some (x, y) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
      simpa only [bmPairWord, encodeDelimX, List.cons_append, bmUnpairWord, Option.map_some] using
        congrArg (Option.map fun p : Word × Word => (b :: p.1, p.2)) ih

/-- Soundness of `bmUnpairWord`: any successful parse uniquely determines `xs = bmPairWord x y`. -/
theorem bmUnpairWord_sound : ∀ {xs x y : Word}, bmUnpairWord xs = some (x, y) → xs = bmPairWord x y
  | false :: false :: rest, x, y, h => by
      simp only [bmUnpairWord, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | true :: b :: rest, x, y, h => by
      simp only [bmUnpairWord, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨x', y'⟩, hrest, rfl, rfl⟩
      rw [bmUnpairWord_sound hrest]
      rfl
  | [], _, _, h | [false], _, _, h | [true], _, _, h | false :: true :: _, _, _, h => by
      simp [bmUnpairWord] at h

/-- Injectivity of self-delimiting binary word pairing `bmPairWord`. -/
theorem bmPairWord_injective {x₁ y₁ x₂ y₂ : Word}
    (h : bmPairWord x₁ y₁ = bmPairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hu := congrArg bmUnpairWord h
  simpa only [bmUnpairWord_bmPairWord, Option.some.injEq, Prod.mk.injEq] using hu

/-- Helper lemma: repeating an arbitrary `Block 1` step `k` times executes sequentially. -/
def repBlock1 : Nat → Block 1 → Block 1
  | 0, _ => Block.nop
  | k + 1, B => B.seq (repBlock1 k B)

/-- Invariant-driven execution lemma for `k` sequential repetitions of a `Block 1` gadget. -/
theorem repBlock1_exec {B : Block 1} {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (k : Nat) (h : Installed (repBlock1 k B) p base exits)
    (inv : Nat → TapeData → Prop) (stepCost : Nat)
    (hstep : ∀ (i : Nat) (b : Nat) (ex : Fin 1 → Nat) (t : TapeData),
      Installed B p b ex → inv (i + 1) t →
      ∃ t', Executes (step p) (entry B b ex, t) stepCost (ex 0, t') ∧ inv i t')
    (t₀ : TapeData) (ht₀ : inv k t₀) :
    ∃ t_end, Executes (step p) (entry (repBlock1 k B) base exits, t₀) (k * stepCost) (exits 0, t_end) ∧
      inv 0 t_end := by
  induction k generalizing base t₀ with
  | zero =>
      exact ⟨t₀, by simp only [repBlock1, entry_nop, Nat.zero_mul]; exact Executes.refl _, ht₀⟩
  | succ k ih =>
      have hleft := h.seq_left (Or.inl Nat.zero_lt_one)
      have hright := h.seq_right
      obtain ⟨t₁, he₁, hinv₁⟩ := hstep k base _ t₀ hleft ht₀
      obtain ⟨t_end, he₂, hinv₂⟩ := ih hright t₁ hinv₁
      refine ⟨t_end, ?_, hinv₂⟩
      rw [repBlock1, entry_seq, Nat.succ_mul, Nat.add_comm (k * stepCost) stepCost]
      exact execComp he₁ he₂

/-- Prefix `1^e 0 1^c 0` encoding machine index `e` and constant `c` inside diagonal inputs. -/
def diagPref (e c : Nat) : Word :=
  List.replicate e true ++ [false] ++ List.replicate c true ++ [false]

/-- Canonical diagonal test word `1^e 0 1^c 0 0^k`. -/
def diagWord (e c k : Nat) : Word :=
  diagPref e c ++ List.replicate k false

/-- Exact bit length of the canonical diagonal test word `diagWord e c k`. -/
@[simp]
theorem diagWord_length (e c k : Nat) : (diagWord e c k).length = e + c + 2 + k := by
  simp only [diagWord, diagPref, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

/-- Incrementing `k` appends a single `false` symbol at the right end of `diagWord e c k`. -/
theorem diagWord_succ (e c k : Nat) : diagWord e c (k + 1) = diagWord e c k ++ [false] := by
  simp only [diagWord, List.replicate_succ', List.append_assoc]

private def parseDiagTruePrefix : Word → Option (Nat × Word)
  | false :: rest => some (0, rest)
  | true :: rest => (parseDiagTruePrefix rest).map (fun p => (p.1 + 1, p.2))
  | [] => none

private def parseDiagAllFalse : Word → Option Nat
  | [] => some 0
  | false :: rest => (parseDiagAllFalse rest).map (· + 1)
  | true :: _ => none

/-- Parses a word `x` as `(e, c, k)` iff `x = diagWord e c k`. -/
def parseDiagWord (x : Word) : Option (Nat × Nat × Nat) :=
  match parseDiagTruePrefix x with
  | none => none
  | some (e, rest1) =>
      match parseDiagTruePrefix rest1 with
      | none => none
      | some (c, rest2) =>
          (parseDiagAllFalse rest2).map (fun k => (e, c, k))
private theorem parseDiagTruePrefix_rep (e : Nat) (rest : Word) :
    parseDiagTruePrefix (List.replicate e true ++ false :: rest) = some (e, rest) := by
  induction e with
  | zero => rfl
  | succ e ih =>
      simp only [List.replicate_succ, List.cons_append, parseDiagTruePrefix, ih, Option.map_some]
private theorem parseDiagAllFalse_rep (k : Nat) :
    parseDiagAllFalse (List.replicate k false) = some k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, parseDiagAllFalse, ih, Option.map_some]

/-- Round-trip correctness of `parseDiagWord` on canonical diagonal words `diagWord e c k`. -/
@[simp]
theorem parseDiagWord_diagWord (e c k : Nat) :
    parseDiagWord (diagWord e c k) = some (e, c, k) := by
  dsimp only [parseDiagWord]
  have h1 : parseDiagTruePrefix (diagWord e c k) =
      some (e, List.replicate c true ++ false :: List.replicate k false) := by
    have heq : diagWord e c k =
        List.replicate e true ++ false :: (List.replicate c true ++ false :: List.replicate k false) := by
      simp only [diagWord, diagPref, List.append_assoc, List.cons_append, List.nil_append]
    rw [heq]
    exact parseDiagTruePrefix_rep e (List.replicate c true ++ false :: List.replicate k false)
  rw [h1]
  dsimp only
  rw [parseDiagTruePrefix_rep c (List.replicate k false)]
  dsimp only
  rw [parseDiagAllFalse_rep k]
  rfl

/-! ### Reusable `BinaryBlock` Tape & Counter Primitives -/

private theorem blockLoop_exec {p : Program} (B : Block 2) (hpos : 0 < B.len)
    {base : Nat} {exits : Fin 1 → Nat} (_hinst : Installed (Block.loop B) p base exits)
    (inv : Nat → TapeData → Prop) (post : TapeData → Prop)
    (bound : Nat → Nat)
    (hstep : ∀ k t, inv (k + 1) t →
      ∃ stepT ≤ bound (k + 1) - bound k, ∃ t',
        Executes (step p) (base, t) stepT (base, t') ∧ inv k t' ∧ bound k ≤ bound (k + 1))
    (hstop : ∀ t, inv 0 t →
      ∃ stopT ≤ bound 0, ∃ t',
        Executes (step p) (base, t) stopT (exits 0, t') ∧ post t') :
    ∀ k t₀, inv k t₀ →
      ∃ total ≤ bound k, ∃ t_end,
        Executes (step p) (entry (Block.loop B) base exits, t₀) total (exits 0, t_end) ∧
        post t_end := by
  intro k
  induction k with
  | zero =>
      intro t₀ ht₀
      obtain ⟨stopT, hle, t_end, he, hp⟩ := hstop t₀ ht₀
      refine ⟨stopT, hle, t_end, ?_, hp⟩
      simpa only [entry, Block.loop_len, Nat.pos_iff_ne_zero.mp hpos, ↓reduceIte] using he
  | succ k ih =>
      intro t₀ ht₀
      obtain ⟨stepT, hstep_le, t₁, he₁, hinv₁, hmono⟩ := hstep k t₀ ht₀
      obtain ⟨remT, hrem_le, t_end, he₂, hp⟩ := ih t₁ hinv₁
      have hloop_pos : 0 < (Block.loop B).len := by simp only [Block.loop_len]; exact hpos
      rw [entry_of_pos hloop_pos] at he₂ ⊢
      exact ⟨stepT + remT, by omega, t_end, execComp he₁ he₂, hp⟩

/-- Skip right across a `Word` (`some _` symbols) until hitting `none`. -/
def skipRightNonBlank : Block 1 :=
  Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2))

/-- `skipRightNonBlank` has length `1`. -/
theorem skipRightNonBlank_len : skipRightNonBlank.len = 1 := rfl
/-- Step bound and exact final tape for `skipRightNonBlank`. -/
theorem skipRightNonBlank_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed skipRightNonBlank p base exits) (xs : Word) (l r : List Symbol) :
    Executes (step p)
      (entry skipRightNonBlank base exits,
        (l, ((xs.map some) ++ none :: r).head?.getD none, ((xs.map some) ++ none :: r).tail))
      (xs.length + 1)
      (exits 0, ((xs.map some).reverse ++ l, none, r)) := by
  have hB : Installed (Block.branch3 (k := 2) (0, 3) (1, 2) (1, 2)) p base (exits2 (exits 0) base) := by
    have hl := hinst.loop (by decide : 0 < (Block.branch3 (k := 2) (0, 3) (1, 2) (1, 2)).len)
    simpa only [entry_of_pos (by decide : 0 < (Block.branch3 (k := 2) (0, 3) (1, 2) (1, 2)).len)] using hl
  rw [entry_of_pos (by decide : 0 < skipRightNonBlank.len)]
  induction xs generalizing l with
  | nil =>
      have s := Block.branch3_exec hB (t := (l, none, r)) (t' := (l, none, r)) rfl
      simpa only [List.map_nil, List.nil_append, List.head?_cons, Option.getD_some,
        List.tail_cons, List.length_nil, Nat.zero_add, List.reverse_nil, exits2_zero] using s
  | cons b bs ih =>
      have s : Executes (step p)
          (base, (l, some b, (bs.map some) ++ none :: r))
          1
          (base, (some b :: l, ((bs.map some) ++ none :: r).head?.getD none, ((bs.map some) ++ none :: r).tail)) := by
        cases b
        · simpa only [exits2_one] using Block.branch3_exec hB
            (t := (l, some false, (bs.map some) ++ none :: r))
            (t' := (some false :: l, ((bs.map some) ++ none :: r).head?.getD none,
              ((bs.map some) ++ none :: r).tail)) rfl
        · simpa only [exits2_one] using Block.branch3_exec hB
            (t := (l, some true, (bs.map some) ++ none :: r))
            (t' := (some true :: l, ((bs.map some) ++ none :: r).head?.getD none,
              ((bs.map some) ++ none :: r).tail)) rfl
      have hr := ih (some b :: l)
      have hcomb := execComp s hr
      rw [Nat.add_comm 1 (bs.length + 1)] at hcomb
      simpa only [List.map_cons, List.cons_append, List.head?_cons, Option.getD_some,
        List.tail_cons, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.nil_append] using hcomb

/-- Skip left across a `Word` (`some _` symbols) until hitting `none`. -/
def skipLeftNonBlank : Block 1 :=
  Block.loop (Block.branch3 (0, 3) (1, 1) (1, 1))

/-- `skipLeftNonBlank` has length `1`. -/
theorem skipLeftNonBlank_len : skipLeftNonBlank.len = 1 := rfl
/-- Step bound and exact final tape for `skipLeftNonBlank`. -/
theorem skipLeftNonBlank_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed skipLeftNonBlank p base exits) (ys : Word) (a : Symbol) (l r : List Symbol)
    (ha : ∃ b, a = some b) :
    Executes (step p)
      (entry skipLeftNonBlank base exits, ((ys.map some) ++ none :: l, a, r))
      (ys.length + 2)
      (exits 0, (l, none, (ys.map some).reverse ++ a :: r)) := by
  have hB : Installed (Block.branch3 (k := 2) (0, 3) (1, 1) (1, 1)) p base (exits2 (exits 0) base) := by
    have hl := hinst.loop (by decide : 0 < (Block.branch3 (k := 2) (0, 3) (1, 1) (1, 1)).len)
    simpa only [entry_of_pos (by decide : 0 < (Block.branch3 (k := 2) (0, 3) (1, 1) (1, 1)).len)] using hl
  rw [entry_of_pos (by decide : 0 < skipLeftNonBlank.len)]
  rcases ha with ⟨b, rfl⟩
  induction ys generalizing b r with
  | nil =>
      have s : Executes (step p) (base, (none :: l, some b, r)) 1 (base, (l, none, some b :: r)) := by
        cases b
        · simpa only [exits2_one] using Block.branch3_exec hB (t := (none :: l, some false, r))
            (t' := (l, none, some false :: r)) rfl
        · simpa only [exits2_one] using Block.branch3_exec hB (t := (none :: l, some true, r))
            (t' := (l, none, some true :: r)) rfl
      have s2 := Block.branch3_exec hB (t := (l, none, some b :: r))
        (t' := (l, none, some b :: r)) rfl
      simpa only [exits2_zero, List.length_nil, Nat.zero_add, List.map_nil,
        List.reverse_nil, List.nil_append] using (execComp s s2)
  | cons c cs ih =>
      have s : Executes (step p)
          (base, (some c :: cs.map some ++ none :: l, some b, r))
          1
          (base, (cs.map some ++ none :: l, some c, some b :: r)) := by
        cases b
        · simpa only [exits2_one] using Block.branch3_exec hB
            (t := (some c :: cs.map some ++ none :: l, some false, r))
            (t' := (cs.map some ++ none :: l, some c, some false :: r)) rfl
        · simpa only [exits2_one] using Block.branch3_exec hB
            (t := (some c :: cs.map some ++ none :: l, some true, r))
            (t' := (cs.map some ++ none :: l, some c, some true :: r)) rfl
      have hr := ih (some b :: r) c
      have hcomb := execComp s hr
      rw [show 1 + (cs.length + 2) = cs.length + 1 + 2 by omega] at hcomb
      simpa only [List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.length_cons, List.nil_append] using hcomb

/-- Empty 2-exit `Block 2` routing straight through exit `0` without emitting rows. -/
def nop2 : Block 2 := ⟨0, fun _ _ => [], fun _ _ => rfl⟩

/-- The empty 2-exit block `nop2` emits zero transition rows. -/
@[simp] theorem nop2_len : nop2.len = 0 := rfl
/-- Entry state index of the zero-length block `nop2` is exit `0`. -/
@[simp] theorem entry_nop2 (base : Nat) (exits : Fin 2 → Nat) :
    entry nop2 base exits = exits 0 := rfl

/-- Three-exit router mapping exit indices `0`, `1`, `2` to explicit state labels. -/
def exits3 (e0 e1 e2 : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => e0
  | ⟨1, _⟩ => e1
  | ⟨_ + 2, _⟩ => e2

/-- Evaluates `exits3` at branch index `0`. -/
@[simp] theorem exits3_zero (e0 e1 e2 : Nat) : exits3 e0 e1 e2 0 = e0 := rfl
/-- Evaluates `exits3` at branch index `1`. -/
@[simp] theorem exits3_one (e0 e1 e2 : Nat) : exits3 e0 e1 e2 1 = e1 := rfl
/-- Evaluates `exits3` at branch index `2`. -/
@[simp] theorem exits3_two (e0 e1 e2 : Nat) : exits3 e0 e1 e2 2 = e2 := rfl

/-- Links a `Block 3` with two immediate boolean halts (`1 ↦ false`, `2 ↦ true`) and a
continuation program `tail` at exit `0`. -/
def branch3Program (B : Block 3) (tail : Program) : Program :=
  linked
    (B.rows 0 (exits3 (B.len + 4) B.len (B.len + 2)) ++
      (Block.haltBool false).rows B.len Fin.elim0 ++
      (Block.haltBool true).rows (B.len + 2) Fin.elim0)
    tail
    [constRow 0 6]

/-- Installation proof for the 3-way `branch3Program` prefix and appended `tail` machine. -/
theorem branch3Program_installed (B : Block 3) (tail : Program) :
    let p := branch3Program B tail
    Installed B p 0 (exits3 (B.len + 4) B.len (B.len + 2)) ∧
    Installed (Block.haltBool false) p B.len Fin.elim0 ∧
    Installed (Block.haltBool true) p (B.len + 2) Fin.elim0 := by
  intro p
  set bRows := B.rows 0 (exits3 (B.len + 4) B.len (B.len + 2))
  set hF := (Block.haltBool false).rows B.len Fin.elim0
  set hT := (Block.haltBool true).rows (B.len + 2) Fin.elim0
  set pre := bRows ++ hF ++ hT
  have hbRows : bRows.length = B.len := B.rows_length _ _
  have hhF : hF.length = 2 := rfl
  have hhT : hT.length = 2 := rfl
  have hpre : pre.length = B.len + 4 := by simp only [pre, List.length_append, hbRows, hhF, hhT]
  have hp_eq : p = linked pre tail [constRow 0 6] := rfl
  have hp : p.length = B.len + 4 + tail.length + 1 := by
    rw [hp_eq, linked_length, hpre, List.length_singleton]
  have hle_p : B.len + 4 ≤ p.length := hp.symm ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun i => i.elim0, ?_, ?_⟩, ⟨fun i => i.elim0, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · dsimp [exits3]; omega
    · dsimp [exits3]; omega
    · dsimp [exits3]; omega
  · rw [Nat.zero_add]; omega
  · intro j hj
    rw [Nat.zero_add, hp_eq, linked, List.getElem?_append_left (by rw [hpre]; omega)]
    dsimp only [pre]
    rw [List.append_assoc, List.getElem?_append_left (by rw [hbRows]; exact hj)]
  · simp only [Block.haltBool_len]; omega
  · intro j hj
    simp only [Block.haltBool_len] at hj
    rw [hp_eq, linked, List.getElem?_append_left (by rw [hpre]; omega)]
    dsimp only [pre]
    rw [List.append_assoc, List.getElem?_append_right (by rw [hbRows]; omega),
      hbRows, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hhF]; exact hj)]
  · simp only [Block.haltBool_len]; exact hle_p
  · intro j hj
    simp only [Block.haltBool_len] at hj
    rw [hp_eq, linked, List.getElem?_append_left (by rw [hpre]; omega)]
    dsimp only [pre]
    rw [List.getElem?_append_right (by rw [List.length_append, hbRows, hhF]; omega),
      List.length_append, hbRows, hhF, Nat.add_sub_cancel_left]

/-- `branch3Program` halts with `false` whenever `B` routes to exit `1`. -/
theorem branch3Program_exit1_eval {B : Block 3} {tail : Program}
    {x : Word} {t fuel : Nat} {td : TapeData} (ht : t + 1 ≤ fuel)
    (he : Executes (step (branch3Program B tail)) (initial x) t (B.len, td)) :
    evaluate (branch3Program B tail) x fuel = some false :=
  (Block.haltBool_exec false (branch3Program_installed B tail).2.1 td).elim fun h1 ho =>
    evaluate_of_executes_halt ht (execComp he h1) ho

/-- `branch3Program` halts with `true` whenever `B` routes to exit `2`. -/
theorem branch3Program_exit2_eval {B : Block 3} {tail : Program}
    {x : Word} {t fuel : Nat} {td : TapeData} (ht : t + 1 ≤ fuel)
    (he : Executes (step (branch3Program B tail)) (initial x) t (B.len + 2, td)) :
    evaluate (branch3Program B tail) x fuel = some true :=
  (Block.haltBool_exec true (branch3Program_installed B tail).2.2 td).elim fun h1 ho =>
    evaluate_of_executes_halt ht (execComp he h1) ho

/-- When `B` routes to exit `0` with blank left tape and output word `u`, `branch3Program B tail`
evaluates to `BinaryMachine.evaluate tail u s'`. -/
theorem branch3Program_exit0_eval {B : Block 3} {tail : Program} {ans : Bool}
    {x u : Word} {t₀ t₁ fuel : Nat} {c₀ : Config} (ht : t₀ + t₁ ≤ fuel)
    (he₀ : Executes (step (branch3Program B tail)) (initial x) t₀ c₀)
    (hcfg : toConfig c₀ = toConfig (shiftConfig (B.len + 4) (initial u)))
    (hev : evaluate tail u t₁ = some ans) : evaluate (branch3Program B tail) x fuel = some ans := by
  obtain ⟨t₂, ht₂, fin, hex, hhalt⟩ := (evaluate_spec tail u t₁ ans).mp hev
  let pre := B.rows 0 (exits3 (B.len + 4) B.len (B.len + 2)) ++
    (Block.haltBool false).rows B.len Fin.elim0 ++
    (Block.haltBool true).rows (B.len + 2) Fin.elim0
  have hpre : pre.length = B.len + 4 := by simp only [pre, List.length_append, B.rows_length]; rfl
  have hp_eq : branch3Program B tail = linked pre tail [constRow 0 6] := rfl
  obtain ⟨d, hd, hcd⟩ := BinaryTapeCongruence.executes _
    (hp_eq.symm ▸ hpre ▸ executes_linked pre [constRow 0 6] hex) hcfg.symm
  have hobs : haltOutput (branch3Program B tail) (shiftConfig (B.len + 4) fin) = some ans := by
    unfold haltOutput at hhalt ⊢
    obtain ⟨ins, hl, hi⟩ := Option.bind_eq_some_iff.mp hhalt
    have hll := lookup_linked pre tail [constRow 0 6] fin.1 fin.2.2.1 (lookup_label_lt hl)
    rw [hp_eq, shiftConfig, ← hpre, hll, hl, Option.map_some, Option.bind_some]
    exact hi
  exact evaluate_of_executes_halt (Nat.le_trans (Nat.add_le_add_left ht₂ t₀) ht) (execComp he₀ hd)
    ((BinaryTapeCongruence.observation _ hcd).symm.trans hobs)

/-- Relocation lemma for executing a subprogram `sub` embedded at offset `base` inside `p`. -/
theorem executes_relocate_prefix {p sub : Program} {base m bound : Nat}
    (hsub : ∀ j < m, p[base + j]? = (sub[j]?).map (List.map (relocateInstruction base)))
    (hp_len : base + bound ≤ p.length)
    (hstep_cond : ∀ {a b : Config}, step sub a = some b → a.1 < m ∧ b.1 < bound) :
    ∀ {c d : Config} {t : Nat}, Executes (step sub) c t d →
      Executes (step p) (shiftConfig base c) t (shiftConfig base d)
  | _, _, _, .refl _ => Executes.refl _
  | a, _, _, .next hs hrest => by
      have ⟨ha, hb⟩ := hstep_cond hs
      have hs' := hs
      unfold step at hs'
      obtain ⟨ins, hl, ha_step⟩ := Option.bind_eq_some_iff.mp hs'
      split_ifs at ha_step with hi_lt
      obtain ⟨td', hact, htd'⟩ := Option.map_eq_some_iff.mp ha_step
      cases htd'
      have hlook : BinaryMachine.lookup p (base + a.1) a.2.2.1 =
          some (relocateInstruction base ins) := by
        unfold BinaryMachine.lookup at hl ⊢
        obtain ⟨row, hrow, hcell⟩ := Option.bind_eq_some_iff.mp hl
        rw [hsub a.1 ha, hrow, Option.map_some, Option.bind_some,
          List.getElem?_map, hcell, Option.map_some]
      have hstep_p : step p (shiftConfig base a) = some (shiftConfig base (ins.1, td')) := by
        have hins_lt : base + ins.1 < p.length := by omega
        simp only [step, shiftConfig, hlook, Option.bind_some, relocateInstruction, hins_lt,
          ↓reduceIte, hact, Option.map_some]
      exact Executes.next hstep_p (executes_relocate_prefix hsub hp_len hstep_cond hrest)

/-- Tight clock theorem for `ExternalInitializerCandidate.baselineProgram` derived directly
from `BinaryExternalInitialization.intended_initialization` and `BinaryExternalBaseline.ready_prepared`. -/
theorem baselineProgram_tight_clock (e : Nat) (x : Word) (s : Nat) :
    BinaryMachine.evaluate ExternalInitializerCandidate.baselineProgram (BoundedAcceptance.encode e x s)
      (256 * ((BoundedAcceptance.encode e x s).length + 1) ^ 2 +
        (2 ^ s + 1) * (256 * (2 * e + 4) ^ 4 + 35 * e + 9 * s + 96) + 2) =
      some (decide (BinaryMachine.evalCode e x (2 ^ s) = some true)) := by
  let u := BoundedAcceptance.encode e x s
  have hp : BoundedAcceptance.parse u = some (e, x, s) := BoundedAcceptance.parse_encode e x s
  have hi := BinaryExternalInitialization.intended_initialization u
  simp only [hp] at hi
  obtain ⟨c, hc, hce⟩ := hi.1
  rw [BinaryExternalBaselineAssembly.ready_address] at hce
  have he := BinaryExternalBaselineAssembly.initial_execution hc
  obtain ⟨t, d, ht, hd, ho⟩ := BinaryExternalBaseline.ready_prepared e x s
  obtain ⟨d', hd', hdd'⟩ :=
    BinaryTapeCongruence.executes ExternalInitializerCandidate.baselineProgram hd hce.symm
  have htotal := BinaryCounter.executes_trans he hd'
  have hout : haltOutput ExternalInitializerCandidate.baselineProgram d' =
      some (decide (BinaryMachine.evalCode e x (2 ^ s) = some true)) := by
    rw [← BinaryTapeCongruence.observation ExternalInitializerCandidate.baselineProgram hdd', ho]
  have hbud := ExternalInitializerBounds.prepared_budget e s
  have hvalid : ExternalInitializerCandidate.validCost e x.length s ≤
      256 * ((BoundedAcceptance.encode e x s).length + 1) ^ 2 := hi.2
  exact (BinaryMachine.evaluate_spec ExternalInitializerCandidate.baselineProgram u _ _).mpr
    ⟨ExternalInitializerCandidate.validCost e x.length s + t, by omega, d', htotal, hout⟩

/-- Relocatable `Block 2` wrapper around `FramedCallCandidate.compile prog`, preserving arbitrary
exterior tape frames `L` and `R` inside `FramedCallCandidate.prepared` and exiting to `0` on `false`
or `1` on `true` with `head = none`. -/
def framedCallBlock (prog : Program) : Block 2 :=
  let n := (FramedCallCandidate.compile prog [] []).length
  ⟨n + 2,
   fun base exits =>
     relocate base (FramedCallCandidate.compile prog (constRow n 3) (constRow (n + 1) 3)) ++
       [constRow (exits 0) 3, constRow (exits 1) 3],
   fun base exits => by
     have hlen : (FramedCallCandidate.compile prog (constRow n 3) (constRow (n + 1) 3)).length = n := by
       simp only [n, FramedCallCandidate.compile, FramedCallCandidate.cleanupRows, List.length_append,
         List.length_map, List.length_flatMap, List.length_cons, List.length_nil]
     simp only [List.length_append, relocate_length, hlen, List.length_cons, List.length_nil]⟩

/-- Simulation theorem for `framedCallBlock prog`, preserving arbitrary left-hand tape contents `L`. -/
theorem framedCallBlock_exec {prog p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed (framedCallBlock prog) p base exits) (hpos : 0 < prog.length)
    (u : Word) (H t : Nat) (c : Config) (old : Symbol) (L R : List Symbol)
    (ht : t ≤ H) (he : Executes (step prog) (initial u) t c) (hs : step prog c = none) :
    ∃ k ≤ 20 * (H + u.length + 2) + 2,
      let ans := decide (haltOutput prog c = some true)
      Executes (step p)
        (entry (framedCallBlock prog) base exits, (FramedCallCandidate.prepared H u old L R).2)
        k
        (exits (if ans then 1 else 0),
          (L, none, [some true] ++ List.replicate (2 * (2 * H + max u.length 1 + 1)) none ++ R)) := by
  let n := (FramedCallCandidate.compile prog [] []).length
  let fr := constRow n 3
  let tr := constRow (n + 1) 3
  let cprog := FramedCallCandidate.compile prog fr tr
  have hcprog_len : cprog.length = n := by
    simp only [cprog, n, FramedCallCandidate.compile, FramedCallCandidate.cleanupRows,
      List.length_append, List.length_map, List.length_flatMap, List.length_cons, List.length_nil]
  obtain ⟨k, hk, hfc⟩ := BinaryFramedCall.intended_return prog fr tr u H t c old L R hpos ht he hs
  have hfc_rows : (framedCallBlock prog).rows base exits =
      relocate base cprog ++ [constRow (exits 0) 3, constRow (exits 1) 3] := rfl
  have hfc_len : (framedCallBlock prog).len = n + 2 := rfl
  have hbase_len : base + (n + 2) ≤ p.length := hfc_len ▸ hinst.2.1
  have h1 : Executes (step p) (shiftConfig base (FramedCallCandidate.prepared H u old L R)) k
      (shiftConfig base (FramedCallCandidate.finished prog H u (decide (haltOutput prog c = some true)) L R)) := by
    refine executes_relocate_prefix (m := n) (bound := n) ?_ ?_ ?_ hfc
    · intro j hj
      have hpj := hinst.2.2 j (by rw [hfc_len]; omega)
      rw [hpj, hfc_rows, List.getElem?_append_left (by rw [relocate_length, hcprog_len]; exact hj)]
      simp only [relocate, List.getElem?_map, cprog]
    · omega
    · intro a b hs'
      unfold step at hs'
      obtain ⟨ins, hl, ha_step⟩ := Option.bind_eq_some_iff.mp hs'
      split_ifs at ha_step with hi_lt
      obtain ⟨_, _, htd'⟩ := Option.map_eq_some_iff.mp ha_step
      have ha_lt : a.1 < n := hcprog_len ▸ lookup_label_lt hl
      have hb1 : b.1 = ins.1 := by cases htd'; rfl
      exact ⟨ha_lt, hcprog_len ▸ (hb1 ▸ hi_lt)⟩
  let ans := decide (haltOutput prog c = some true)
  have h1' : Executes (step p) (shiftConfig base (FramedCallCandidate.prepared H u old L R)) k
      (shiftConfig base (FramedCallCandidate.finished prog H u ans L R)) := h1
  have hexit_lt : FramedCallCandidate.exit prog ans < n := by
    rw [← hcprog_len]
    exact FramedCallTableFacts.exit_lt prog fr tr ans
  have hrow_exit : BinaryMachine.lookup cprog (FramedCallCandidate.exit prog ans) (some ans) =
      some (if ans then n + 1 else n, 3) := by
    have hl := FramedCallTableFacts.lookup_exit prog fr tr ans (some ans)
    change BinaryMachine.lookup cprog (FramedCallCandidate.exit prog ans) (some ans) = _ at hl
    rw [hl]
    cases ans
    · simp only [Bool.false_eq_true, ↓reduceIte, fr, constRow_get]
    · simp only [↓reduceIte, tr, constRow_get]
  have hrow_p_exit : BinaryMachine.lookup p (base + FramedCallCandidate.exit prog ans) (some ans) =
      some (base + (if ans then n + 1 else n), 3) := by
    have hpj := hinst.2.2 (FramedCallCandidate.exit prog ans) (by rw [hfc_len]; omega)
    unfold BinaryMachine.lookup
    rw [hpj, hfc_rows, List.getElem?_append_left (by rw [relocate_length, hcprog_len]; exact hexit_lt)]
    unfold BinaryMachine.lookup at hrow_exit
    obtain ⟨row, hrow, hcell⟩ := Option.bind_eq_some_iff.mp hrow_exit
    simp only [relocate, List.getElem?_map, hrow, Option.map_some, Option.bind_some, hcell,
      relocateInstruction]
  have hstep_mid : step p (shiftConfig base (FramedCallCandidate.finished prog H u ans L R)) =
      some (base + (if ans then n + 1 else n),
        (L, none, [some true] ++ List.replicate (2 * (2 * H + max u.length 1 + 1)) none ++ R)) := by
    cases h_ans : ans
    · have hlt_p : base + n < p.length := by omega
      simp only [h_ans, Bool.false_eq_true, ↓reduceIte] at hrow_p_exit ⊢
      simp only [step, shiftConfig, FramedCallCandidate.finished, hrow_p_exit, Option.bind_some,
        hlt_p, ↓reduceIte, action, write]
      rfl
    · have hlt_p : base + (n + 1) < p.length := by omega
      simp only [h_ans, ↓reduceIte] at hrow_p_exit ⊢
      simp only [step, shiftConfig, FramedCallCandidate.finished, hrow_p_exit, Option.bind_some,
        hlt_p, ↓reduceIte, action, write]
      rfl
  have hrow_end : BinaryMachine.lookup p (base + (if ans then n + 1 else n)) none =
      some (exits (if ans then 1 else 0), 3) := by
    have hidx : (if ans then n + 1 else n) < (framedCallBlock prog).len := by
      rw [hfc_len]; cases ans <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hpj := hinst.2.2 (if ans then n + 1 else n) hidx
    unfold BinaryMachine.lookup
    rw [hpj, hfc_rows]
    cases ans
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [relocate_length, hcprog_len]),
        relocate_length, hcprog_len, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, constRow_get]
    · simp only [↓reduceIte]
      rw [List.getElem?_append_right (by rw [relocate_length, hcprog_len]; exact Nat.le_succ _),
        relocate_length, hcprog_len, Nat.add_sub_cancel_left, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.bind_some, constRow_get]
  have hstep_end : step p (base + (if ans then n + 1 else n),
        (L, none, [some true] ++ List.replicate (2 * (2 * H + max u.length 1 + 1)) none ++ R)) =
      some (exits (if ans then 1 else 0),
        (L, none, [some true] ++ List.replicate (2 * (2 * H + max u.length 1 + 1)) none ++ R)) := by
    simp only [step, hrow_end, Option.bind_some, hinst.1, ↓reduceIte, action, write]
    rfl
  have hpos_fc : 0 < (framedCallBlock prog).len := by dsimp [framedCallBlock]; omega
  rw [entry_of_pos hpos_fc]
  refine ⟨k + 2, by omega, ?_⟩
  simpa only [ans, shiftConfig, FramedCallCandidate.prepared, Nat.add_zero] using
    execComp h1' (Executes.next hstep_mid (Executes.next hstep_end (Executes.refl _)))

/-- Identity transition row preserving `none`, `some false`, and `some true` while jumping to `q`. -/
private def preserveRow (q : Nat) : List Instruction := [(q, 3), (q, 4), (q, 5)]

@[simp] private theorem preserveRow_get (q : Nat) (a : Symbol) :
    (let r := preserveRow q; r[Encodable.encode a]?) =
      some (q, match a with | none => 3 | some false => 4 | some true => 5) := by
  cases a with | none => rfl | some b => cases b <;> rfl

/-- Embeds a raw `Program` `sub` as a `Block k` whose exits `0 .. k-1` correspond to target
states `sub.length + 0 .. sub.length + (k - 1)` inside `sub`, preserving the head symbol on exit. -/
private def programBlock (k : Nat) (sub : Program) : Block k :=
  ⟨sub.length + k,
   fun base exits =>
     relocate base sub ++ (List.range k).map (fun i =>
       if h : i < k then preserveRow (exits ⟨i, h⟩) else preserveRow 0),
   fun _ _ => by simp only [List.length_append, relocate_length, List.length_map, List.length_range]⟩

private theorem programBlock_len (k : Nat) (sub : Program) :
    (programBlock k sub).len = sub.length + k := rfl

private theorem programBlock_step {k : Nat} {sub p : Program} {base : Nat} {exits : Fin k → Nat}
    (hinst : Installed (programBlock k sub) p base exits)
    {q next op : Nat} {t t' : TapeData} (hq : q < sub.length) (hnext : next < sub.length + k)
    (hl : BinaryMachine.lookup sub q t.2.1 = some (next, op)) (hact : action op t = some t') :
    Executes (step p) (base + q, t) 1 (base + next, t') := by
  have hpj := hinst.2.2 q (by rw [programBlock_len]; omega)
  have hlook : BinaryMachine.lookup p (base + q) t.2.1 = some (base + next, op) := by
    unfold BinaryMachine.lookup at hl ⊢
    obtain ⟨row, hrow, hcell⟩ := Option.bind_eq_some_iff.mp hl
    rw [hpj]
    dsimp only [programBlock]
    rw [List.getElem?_append_left (by rw [relocate_length]; exact hq)]
    simp only [relocate, List.getElem?_map, hrow, Option.map_some, Option.bind_some, hcell,
      relocateInstruction]
  have hlt : base + next < p.length := by
    have := hinst.2.1; rw [programBlock_len] at this; omega
  refine Executes.next ?_ (Executes.refl _)
  simp only [step, hlook, Option.bind_some, hlt, ↓reduceIte, hact, Option.map_some]

private theorem programBlock_exit {k : Nat} {sub p : Program} {base : Nat} {exits : Fin k → Nat}
    (hinst : Installed (programBlock k sub) p base exits) (i : Fin k) (t : TapeData) :
    Executes (step p) (base + (sub.length + i.1), t) 1 (exits i, t) := by
  have hpj := hinst.2.2 (sub.length + i.1) (by rw [programBlock_len]; omega)
  have hlook : BinaryMachine.lookup p (base + (sub.length + i.1)) t.2.1 =
      some (exits i, match t.2.1 with | none => 3 | some false => 4 | some true => 5) := by
    unfold BinaryMachine.lookup
    rw [hpj]
    dsimp only [programBlock]
    rw [List.getElem?_append_right (by rw [relocate_length]; exact Nat.le_add_right _ _),
      relocate_length, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range i.2]
    simp only [Option.map_some, i.2, ↓reduceDIte, Option.bind_some]
    exact preserveRow_get (exits i) t.2.1
  have hlt : exits i < p.length := hinst.1 i
  have hact : action (match t.2.1 with | none => 3 | some false => 4 | some true => 5) t = some t := by
    rcases t with ⟨l, none | false | true, r⟩ <;> rfl
  refine Executes.next ?_ (Executes.refl _)
  simp only [step, hlook, Option.bind_some, hlt, ↓reduceIte, hact, Option.map_some]

/-- Hop left across one non-empty `Word` (`ys ≠ []`) stored in reverse on `l`, stopping on its
left `none` delimiter and moving `ys` to the right tape. -/
def hopLeft1 : Block 1 := (Block.atom 1).seq skipLeftNonBlank
/-- `hopLeft1` has length `2`. -/
theorem hopLeft1_len : hopLeft1.len = 2 := rfl
/-- Step bound and exact final tape for `hopLeft1`. -/
theorem hopLeft1_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed hopLeft1 p base exits) {ys : Word} (hne : ys ≠ []) (l r : List Symbol) :
    Executes (step p)
      (entry hopLeft1 base exits, (ys.reverse.map some ++ none :: l, none, r))
      (ys.length + 2)
      (exits 0, (l, none, ys.map some ++ none :: r)) := by
  dsimp only [hopLeft1] at hinst ⊢
  rw [entry_of_pos (by decide : 0 < ((Block.atom 1).seq skipLeftNonBlank).len)]
  obtain ⟨ys', b, hys⟩ : ∃ ys' b, ys = ys' ++ [b] :=
    ⟨ys.dropLast, ys.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  subst hys
  have ha := hinst.seq_left (Or.inl Nat.zero_lt_one)
  have hsk := hinst.seq_right
  have s0 : Executes (step p)
      (base, ((ys' ++ [b]).reverse.map some ++ none :: l, none, r)) 1
      (base + 1, (ys'.reverse.map some ++ none :: l, some b, none :: r)) := by
    have s := Block.atom_exec ha
      (t := (some b :: (ys'.reverse.map some ++ none :: l), none, r))
      (t' := (ys'.reverse.map some ++ none :: l, some b, none :: r)) rfl
    have hrev : (ys' ++ [b]).reverse.map some ++ none :: l =
        some b :: (ys'.reverse.map some ++ none :: l) := by
      simp only [List.reverse_append, List.reverse_singleton, List.map_cons, List.cons_append,
        List.nil_append]
    rw [exits1_app, Block.atom_len, entry_of_pos (by decide : 0 < skipLeftNonBlank.len)] at s
    rwa [hrev]
  have s1 := skipLeftNonBlank_exec hsk ys'.reverse (some b) l (none :: r) ⟨b, rfl⟩
  rw [entry_of_pos (by decide : 0 < skipLeftNonBlank.len)] at s1
  have hcomb := execComp s0 s1
  have htm : 1 + (ys'.reverse.length + 2) = (ys' ++ [b]).length + 2 := by
    simp only [List.length_reverse, List.length_append, List.length_singleton]; omega
  have hrep : (ys'.reverse.map some).reverse ++ some b :: none :: r =
      (ys' ++ [b]).map some ++ none :: r := by
    rw [← List.map_reverse, List.reverse_reverse, List.map_append]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.append_assoc, List.nil_append]
  rw [htm, hrep] at hcomb
  simpa only [Block.atom_len] using hcomb

/-- Hop right across a `Word` `ys` on `r`, stopping on its right `none` delimiter. -/
def hopRight1 : Block 1 := (Block.atom 2).seq skipRightNonBlank
/-- `hopRight1` has length `2`. -/
theorem hopRight1_len : hopRight1.len = 2 := rfl
/-- Step bound and exact final tape for `hopRight1`. -/
theorem hopRight1_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed hopRight1 p base exits) (ys : Word) (l r : List Symbol) :
    Executes (step p)
      (entry hopRight1 base exits, (l, none, ys.map some ++ none :: r))
      (ys.length + 2)
      (exits 0, (ys.reverse.map some ++ none :: l, none, r)) := by
  dsimp only [hopRight1] at hinst ⊢
  rw [entry_of_pos (by decide : 0 < ((Block.atom 2).seq skipRightNonBlank).len)]
  have ha := hinst.seq_left (Or.inl Nat.zero_lt_one)
  have hsk := hinst.seq_right
  have s0 := Block.atom_exec ha (t := (l, none, ys.map some ++ none :: r))
    (t' := (none :: l, (ys.map some ++ none :: r).head?.getD none,
      (ys.map some ++ none :: r).tail)) rfl
  simp only [exits1_app, Block.atom_len, entry_of_pos (by decide : 0 < skipRightNonBlank.len)] at s0
  have s1 := skipRightNonBlank_exec hsk ys (none :: l) r
  rw [entry_of_pos (by decide : 0 < skipRightNonBlank.len)] at s1
  have hcomb := execComp s0 s1
  simpa only [Block.atom_len, List.map_reverse, Nat.add_comm 1 (ys.length + 1),
    show ys.length + 1 + 1 = ys.length + 2 by omega] using hcomb

/-
Stage 1 parser helper encodings (`diagRawEC`, `diagRawK`): `parseDiagInput` leaves
`(diagRawK k ++ [none] ++ diagRawEC c ++ [none] ++ diagRawEC e ++ [none], none, w.map some)`.
-/
/-- Canonical unary-pair encoding produced on the left tape by `parseDiagInput` for `e` and `c`. -/
def diagRawEC (m : Nat) : List Symbol :=
  [some true] ++ (List.replicate m [some false, some true]).flatten
/-- Canonical unary-pair encoding produced on the left tape by `parseDiagInput` for `k`. -/
def diagRawK (k : Nat) : List Symbol :=
  [some false] ++ (List.replicate k [some false, some true]).flatten
/-- `diagRawEC m` is always non-empty. -/
theorem diagRawEC_ne_nil (m : Nat) : diagRawEC m ≠ [] := by simp [diagRawEC]
/-- `diagRawK k` is always non-empty. -/
theorem diagRawK_ne_nil (k : Nat) : diagRawK k ≠ [] := by simp [diagRawK]

/-- Raw hand-assembled `BinaryMachine.Program` implementing `parseDiagInput`. -/
def parseDiagInputProg : Program :=
  -- 0: step right onto 1st symbol of encodeDelimX x
  [[(1, 2), (1, 2), (1, 2)],
   -- 1: Phase A (1^e): expect true
   [(10, 3), (10, 3), (2, 2)],
   -- 2: Phase A 2nd bit: true -> write false, goto 0; false -> write none, goto 3
   [(10, 3), (3, 3), (0, 4)],
   -- 3: step right into Phase B (1^c)
   [(4, 2), (4, 2), (4, 2)],
   -- 4: Phase B 1st bit: expect true
   [(10, 3), (10, 3), (5, 2)],
   -- 5: Phase B 2nd bit: true -> write false, goto 3; false -> write none, goto 6
   [(10, 3), (6, 3), (3, 4)],
   -- 6: step right into Phase C (0^k ++ [false, false])
   [(7, 2), (7, 2), (7, 2)],
   -- 7: Phase C 1st bit: true -> goto 8; false -> goto 9
   [(10, 3), (9, 2), (8, 2)],
   -- 8: Phase C after true: expect false, step right to 7
   [(10, 3), (7, 2), (10, 3)],
   -- 9: Phase C after false: expect false -> write none, exit 1 (state 11)
   [(10, 3), (11, 3), (10, 3)]]

/-- Stage 1 `Block 2` decider/parser extracting `diagWord e c k` onto the left tape. -/
def parseDiagInput : Block 2 := programBlock 2 parseDiagInputProg

private theorem parseDiagInput_phaseAB (q0 q1 q2 qnext : Nat) {p : Program} {base : Nat}
    {exits : Fin 2 → Nat} (hinst : Installed parseDiagInput p base exits)
    (hq0 : q0 < 10) (hq1 : q1 < 10) (hq2 : q2 < 10) (hqnext : qnext < 12)
    (hrow0 : ∀ a, BinaryMachine.lookup parseDiagInputProg q0 a = some (q1, 2))
    (hrow1 : BinaryMachine.lookup parseDiagInputProg q1 none = some (10, 3) ∧
             BinaryMachine.lookup parseDiagInputProg q1 (some false) = some (10, 3) ∧
             BinaryMachine.lookup parseDiagInputProg q1 (some true) = some (q2, 2))
    (hrow2 : BinaryMachine.lookup parseDiagInputProg q2 none = some (10, 3) ∧
             BinaryMachine.lookup parseDiagInputProg q2 (some false) = some (qnext, 3) ∧
             BinaryMachine.lookup parseDiagInputProg q2 (some true) = some (q0, 4)) :
    (∀ (m : Nat) (rest w : Word) (a : Symbol) (l : List Symbol),
      Executes (step p)
        (base + q0, (l, a, (encodeDelimX (List.replicate m true ++ false :: rest) ++ w).map some))
        (3 * m + 3)
        (base + qnext, (diagRawEC m ++ a :: l, none, (encodeDelimX rest ++ w).map some))) ∧
    (∀ (xs w : Word) (a : Symbol) (l : List Symbol),
      parseDiagTruePrefix xs = none →
      ∃ t ≤ 3 * xs.length + 3, ∃ td,
        Executes (step p) (base + q0, (l, a, (encodeDelimX xs ++ w).map some)) t
          (exits 0, td)) := by
  constructor
  · intro m
    induction m with
    | zero =>
        intro rest w a l
        simp only [List.replicate_zero, List.nil_append, encodeDelimX, List.cons_append,
          List.map_cons, Nat.mul_zero, Nat.zero_add, diagRawEC, List.replicate_zero,
          List.flatten_nil, List.append_nil]
        have s0 := programBlock_step hinst hq0 (by omega : q1 < 12) (hrow0 a)
          (rfl : action 2 (l, a, some true :: some false :: (encodeDelimX rest ++ w).map some) =
            some (a :: l, some true, some false :: (encodeDelimX rest ++ w).map some))
        have s1 := programBlock_step hinst hq1 (by omega : q2 < 12) hrow1.2.2
          (rfl : action 2 (a :: l, some true, some false :: (encodeDelimX rest ++ w).map some) =
            some (some true :: a :: l, some false, (encodeDelimX rest ++ w).map some))
        have s2 := programBlock_step hinst hq2 hqnext hrow2.2.1
          (rfl : action 3 (some true :: a :: l, some false, (encodeDelimX rest ++ w).map some) =
            some (some true :: a :: l, none, (encodeDelimX rest ++ w).map some))
        exact execComp s0 (execComp s1 s2)
    | succ m ih =>
        intro rest w a l
        simp only [List.replicate_succ, List.cons_append, encodeDelimX, List.map_cons]
        have s0 := programBlock_step hinst hq0 (by omega : q1 < 12) (hrow0 a)
          (rfl : action 2 (l, a, some true :: some true ::
              (encodeDelimX (List.replicate m true ++ false :: rest) ++ w).map some) =
            some (a :: l, some true, some true ::
              (encodeDelimX (List.replicate m true ++ false :: rest) ++ w).map some))
        have s1 := programBlock_step hinst hq1 (by omega : q2 < 12) hrow1.2.2
          (rfl : action 2 (a :: l, some true, some true ::
              (encodeDelimX (List.replicate m true ++ false :: rest) ++ w).map some) =
            some (some true :: a :: l, some true,
              (encodeDelimX (List.replicate m true ++ false :: rest) ++ w).map some))
        have s2 := programBlock_step hinst hq2 (by omega : q0 < 12) hrow2.2.2
          (rfl : action 4 (some true :: a :: l, some true,
              (encodeDelimX (List.replicate m true ++ false :: rest) ++ w).map some) =
            some (some true :: a :: l, some false,
              (encodeDelimX (List.replicate m true ++ false :: rest) ++ w).map some))
        have hr := ih rest w (some false) (some true :: a :: l)
        have hcomb := execComp s0 (execComp s1 (execComp s2 hr))
        have htm : 1 + (1 + (1 + (3 * m + 3))) = 3 * (m + 1) + 3 := by clear * -; omega
        have hec : diagRawEC m ++ some false :: some true :: a :: l =
            diagRawEC (m + 1) ++ a :: l := by
          simp only [diagRawEC, List.replicate_succ', List.flatten_append, List.flatten_singleton,
            List.cons_append, List.append_assoc, List.nil_append]
        rw [htm, hec] at hcomb
        exact hcomb
  · intro xs
    induction xs with
    | nil =>
        intro w a l _
        simp only [encodeDelimX, List.length_nil, Nat.mul_zero, Nat.zero_add]
        have s0 := programBlock_step hinst hq0 (by omega : q1 < 12) (hrow0 a)
          (rfl : action 2 (l, a, some false :: some false :: w.map some) =
            some (a :: l, some false, some false :: w.map some))
        have s1 := programBlock_step hinst hq1 (by omega : 10 < 12) hrow1.2.1
          (rfl : action 3 (a :: l, some false, some false :: w.map some) =
            some (a :: l, none, some false :: w.map some))
        have s2 := programBlock_exit hinst (0 : Fin 2) (a :: l, none, some false :: w.map some)
        refine ⟨3, by omega, _, execComp s0 (execComp s1 s2)⟩
    | cons b bs ih =>
        intro w a l hfail
        cases b with
        | false =>
            simp only [parseDiagTruePrefix] at hfail
            cases hfail
        | true =>
            have hfail' : parseDiagTruePrefix bs = none := by
              simpa only [parseDiagTruePrefix, Option.map_eq_none_iff] using hfail
            simp only [encodeDelimX, List.cons_append, List.map_cons]
            have s0 := programBlock_step hinst hq0 (by omega : q1 < 12) (hrow0 a)
              (rfl : action 2 (l, a, some true :: some true :: (encodeDelimX bs ++ w).map some) =
                some (a :: l, some true, some true :: (encodeDelimX bs ++ w).map some))
            have s1 := programBlock_step hinst hq1 (by omega : q2 < 12) hrow1.2.2
              (rfl : action 2 (a :: l, some true, some true :: (encodeDelimX bs ++ w).map some) =
                some (some true :: a :: l, some true, (encodeDelimX bs ++ w).map some))
            have s2 := programBlock_step hinst hq2 (by omega : q0 < 12) hrow2.2.2
              (rfl : action 4 (some true :: a :: l, some true, (encodeDelimX bs ++ w).map some) =
                some (some true :: a :: l, some false, (encodeDelimX bs ++ w).map some))
            obtain ⟨t, ht, td, hrun⟩ := ih w (some false) (some true :: a :: l) hfail'
            refine ⟨t + 3, by simp only [List.length_cons]; omega, td, ?_⟩
            rw [show t + 3 = 1 + (1 + (1 + t)) by omega]
            exact execComp s0 (execComp s1 (execComp s2 hrun))

private theorem parseDiagInput_phaseC {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed parseDiagInput p base exits) :
    (∀ (k : Nat) (w : Word) (l : List Symbol),
      Executes (step p)
        (base + 7, (l, ((encodeDelimX (List.replicate k false) ++ w).map some).head?.getD none,
          ((encodeDelimX (List.replicate k false) ++ w).map some).tail))
        (2 * k + 3)
        (exits 1, (diagRawK k ++ l, none, w.map some))) ∧
    (∀ (xs w : Word) (l : List Symbol),
      parseDiagAllFalse xs = none →
      ∃ t ≤ 2 * xs.length + 3, ∃ td,
        Executes (step p)
          (base + 7, (l, ((encodeDelimX xs ++ w).map some).head?.getD none,
            ((encodeDelimX xs ++ w).map some).tail)) t (exits 0, td)) := by
  have hq7 : (7 : Nat) < 10 := by decide
  have hq8 : (8 : Nat) < 10 := by decide
  have hq9 : (9 : Nat) < 10 := by decide
  constructor
  · intro k
    induction k with
    | zero =>
        intro w l
        simp only [List.replicate_zero, encodeDelimX, List.cons_append, List.nil_append,
          List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons, Nat.mul_zero,
          Nat.zero_add, diagRawK, List.flatten_nil, List.append_nil]
        have s7 := programBlock_step hinst hq7 (by decide : 9 < 12)
          (rfl : BinaryMachine.lookup parseDiagInputProg 7 (some false) = some (9, 2))
          (rfl : action 2 (l, some false, some false :: w.map some) =
            some (some false :: l, some false, w.map some))
        have s9 := programBlock_step hinst hq9 (by decide : 11 < 12)
          (rfl : BinaryMachine.lookup parseDiagInputProg 9 (some false) = some (11, 3))
          (rfl : action 3 (some false :: l, some false, w.map some) =
            some (some false :: l, none, w.map some))
        have s11 := programBlock_exit hinst (1 : Fin 2) (some false :: l, none, w.map some)
        exact execComp s7 (execComp s9 s11)
    | succ k ih =>
        intro w l
        simp only [List.replicate_succ, encodeDelimX, List.cons_append, List.map_cons,
          List.head?_cons, Option.getD_some, List.tail_cons]
        have s7 := programBlock_step hinst hq7 (by decide : 8 < 12)
          (rfl : BinaryMachine.lookup parseDiagInputProg 7 (some true) = some (8, 2))
          (rfl : action 2 (l, some true, some false ::
              (encodeDelimX (List.replicate k false) ++ w).map some) =
            some (some true :: l, some false,
              (encodeDelimX (List.replicate k false) ++ w).map some))
        have s8 := programBlock_step hinst hq8 (by decide : 7 < 12)
          (rfl : BinaryMachine.lookup parseDiagInputProg 8 (some false) = some (7, 2))
          (rfl : action 2 (some true :: l, some false,
              (encodeDelimX (List.replicate k false) ++ w).map some) =
            some (some false :: some true :: l,
              ((encodeDelimX (List.replicate k false) ++ w).map some).head?.getD none,
              ((encodeDelimX (List.replicate k false) ++ w).map some).tail))
        have hr := ih w (some false :: some true :: l)
        have hcomb := execComp s7 (execComp s8 hr)
        have hec : diagRawK k ++ some false :: some true :: l = diagRawK (k + 1) ++ l := by
          simp only [diagRawK, List.replicate_succ', List.flatten_append, List.flatten_singleton,
            List.cons_append, List.append_assoc, List.nil_append]
        have htm : 1 + (1 + (2 * k + 3)) = 2 * (k + 1) + 3 := by omega
        simpa only [hec, htm] using hcomb
  · intro xs
    induction xs with
    | nil =>
        intro w l hfail
        simp [parseDiagAllFalse] at hfail
    | cons b bs ih =>
        intro w l hfail
        cases b with
        | true =>
            simp only [encodeDelimX, List.cons_append, List.map_cons, List.head?_cons,
              Option.getD_some, List.tail_cons, List.length_cons]
            have s7 := programBlock_step hinst hq7 (by decide : 8 < 12)
              (rfl : BinaryMachine.lookup parseDiagInputProg 7 (some true) = some (8, 2))
              (rfl : action 2 (l, some true, some true :: (encodeDelimX bs ++ w).map some) =
                some (some true :: l, some true, (encodeDelimX bs ++ w).map some))
            have s8 := programBlock_step hinst hq8 (by decide : 10 < 12)
              (rfl : BinaryMachine.lookup parseDiagInputProg 8 (some true) = some (10, 3))
              (rfl : action 3 (some true :: l, some true, (encodeDelimX bs ++ w).map some) =
                some (some true :: l, none, (encodeDelimX bs ++ w).map some))
            have s10 := programBlock_exit hinst (0 : Fin 2)
              (some true :: l, none, (encodeDelimX bs ++ w).map some)
            refine ⟨3, by omega, _, execComp s7 (execComp s8 s10)⟩
        | false =>
            have hfail' : parseDiagAllFalse bs = none := by
              simpa only [parseDiagAllFalse, Option.map_eq_none_iff] using hfail
            simp only [encodeDelimX, List.cons_append, List.map_cons, List.head?_cons,
              Option.getD_some, List.tail_cons, List.length_cons]
            have s7 := programBlock_step hinst hq7 (by decide : 8 < 12)
              (rfl : BinaryMachine.lookup parseDiagInputProg 7 (some true) = some (8, 2))
              (rfl : action 2 (l, some true, some false :: (encodeDelimX bs ++ w).map some) =
                some (some true :: l, some false, (encodeDelimX bs ++ w).map some))
            have s8 := programBlock_step hinst hq8 (by decide : 7 < 12)
              (rfl : BinaryMachine.lookup parseDiagInputProg 8 (some false) = some (7, 2))
              (rfl : action 2 (some true :: l, some false, (encodeDelimX bs ++ w).map some) =
                some (some false :: some true :: l,
                  ((encodeDelimX bs ++ w).map some).head?.getD none,
                  ((encodeDelimX bs ++ w).map some).tail))
            obtain ⟨t, ht, td, hrun⟩ := ih w (some false :: some true :: l) hfail'
            refine ⟨t + 2, by omega, td, ?_⟩
            rw [show t + 2 = 1 + (1 + t) by omega]
            exact execComp s7 (execComp s8 hrun)
private theorem parseDiagTruePrefix_sound :
    ∀ {xs : Word} {m : Nat} {rest : Word},
      parseDiagTruePrefix xs = some (m, rest) → xs = List.replicate m true ++ false :: rest
  | [], _, _, h => by simp [parseDiagTruePrefix] at h
  | false :: rest', m, rest, h => by
      simp only [parseDiagTruePrefix, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | true :: rest', m, rest, h => by
      simp only [parseDiagTruePrefix, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨m', r'⟩, hsub, rfl, rfl⟩
      rw [parseDiagTruePrefix_sound hsub]
      rfl

/-- Exact execution theorem for `parseDiagInput`, extracting `(e, c, k)` onto the left tape or
rejecting malformed prefixes. -/
theorem parseDiagInput_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed parseDiagInput p base exits) (x w : Word) :
    (∀ e c k, x = diagWord e c k →
      Executes (step p) (entry parseDiagInput base exits, ([], none, (encodeDelimX x ++ w).map some))
        (3 * e + 3 * c + 2 * k + 10)
        (exits 1, (diagRawK k ++ [none] ++ diagRawEC c ++ [none] ++ diagRawEC e ++ [none],
          none, w.map some))) ∧
    (parseDiagWord x = none →
      ∃ t ≤ 3 * x.length + 10, ∃ td,
        Executes (step p) (entry parseDiagInput base exits, ([], none, (encodeDelimX x ++ w).map some))
          t (exits 0, td)) := by
  rw [entry_of_pos (by decide : 0 < parseDiagInput.len)]
  have hA := parseDiagInput_phaseAB 0 1 2 3 hinst (by decide) (by decide) (by decide) (by decide)
    (fun a => by cases a with | none => rfl | some b => cases b <;> rfl)
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  have hB := parseDiagInput_phaseAB 3 4 5 6 hinst (by decide) (by decide) (by decide) (by decide)
    (fun a => by cases a with | none => rfl | some b => cases b <;> rfl)
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  have hC := parseDiagInput_phaseC hinst
  constructor
  · intro e c k hx
    subst hx
    simp only [diagWord, diagPref, List.append_assoc]
    have sA := hA.1 e (List.replicate c true ++ false :: List.replicate k false) w none []
    have sB := hB.1 c (List.replicate k false) w none (diagRawEC e ++ [none])
    have s6 : Executes (step p)
        (base + 6, (diagRawEC c ++ none :: (diagRawEC e ++ [none]), none,
          (encodeDelimX (List.replicate k false) ++ w).map some)) 1
        (base + 7, (none :: diagRawEC c ++ [none] ++ diagRawEC e ++ [none],
          ((encodeDelimX (List.replicate k false) ++ w).map some).head?.getD none,
          ((encodeDelimX (List.replicate k false) ++ w).map some).tail)) := by
      have s := programBlock_step hinst (by decide : 6 < 10) (by decide : 7 < 12)
        (by decide : BinaryMachine.lookup parseDiagInputProg 6 none = some (7, 2))
        (rfl : action 2 (diagRawEC c ++ none :: (diagRawEC e ++ [none]), none,
            (encodeDelimX (List.replicate k false) ++ w).map some) =
          some (none :: diagRawEC c ++ none :: (diagRawEC e ++ [none]),
            ((encodeDelimX (List.replicate k false) ++ w).map some).head?.getD none,
            ((encodeDelimX (List.replicate k false) ++ w).map some).tail))
      simpa only [right, List.append_assoc, List.cons_append, List.nil_append] using s
    have sC := hC.1 k w (none :: diagRawEC c ++ [none] ++ diagRawEC e ++ [none])
    have hcomb := execComp sA (execComp sB (execComp s6 sC))
    have htm : 3 * e + 3 + (3 * c + 3 + (1 + (2 * k + 3))) = 3 * e + 3 * c + 2 * k + 10 := by omega
    rw [htm] at hcomb
    simpa only [Nat.add_zero, List.append_assoc, List.cons_append, List.nil_append] using hcomb
  · intro hnone
    cases h1 : parseDiagTruePrefix x with
    | none =>
        obtain ⟨t, ht, td, hrun⟩ := hA.2 x w none [] h1
        exact ⟨t, by omega, td, hrun⟩
    | some p1 =>
        rcases p1 with ⟨e, rest1⟩
        have hx1 : x = List.replicate e true ++ false :: rest1 := parseDiagTruePrefix_sound h1
        rw [parseDiagWord, h1] at hnone
        dsimp only at hnone
        cases h2 : parseDiagTruePrefix rest1 with
        | none =>
            have hlen : (List.replicate e true ++ false :: rest1).length = e + 1 + rest1.length := by
              simp only [List.length_append, List.length_replicate, List.length_cons]; omega
            rw [hx1]
            have sA := hA.1 e rest1 w none []
            obtain ⟨t, ht, td, hrun⟩ := hB.2 rest1 w none (diagRawEC e ++ [none]) h2
            refine ⟨3 * e + 3 + t, by omega, td, execComp sA hrun⟩
        | some p2 =>
            rcases p2 with ⟨c, rest2⟩
            have hx2 : rest1 = List.replicate c true ++ false :: rest2 := parseDiagTruePrefix_sound h2
            rw [h2] at hnone
            dsimp only at hnone
            have h3 : parseDiagAllFalse rest2 = none := by simpa only [Option.map_eq_none_iff] using hnone
            have hlen : (List.replicate e true ++ false :: (List.replicate c true ++ false :: rest2)).length =
                e + 1 + (c + 1 + rest2.length) := by
              simp only [List.length_append, List.length_replicate, List.length_cons]; omega
            rw [hx1, hx2]
            have sA := hA.1 e (List.replicate c true ++ false :: rest2) w none []
            have sB := hB.1 c rest2 w none (diagRawEC e ++ [none])
            have s6 := programBlock_step hinst (by decide : 6 < 10) (by decide : 7 < 12)
              (by decide : BinaryMachine.lookup parseDiagInputProg 6 none = some (7, 2))
              (rfl : action 2 (diagRawEC c ++ none :: (diagRawEC e ++ [none]), none,
                  (encodeDelimX rest2 ++ w).map some) =
                some (none :: diagRawEC c ++ none :: (diagRawEC e ++ [none]),
                  ((encodeDelimX rest2 ++ w).map some).head?.getD none,
                  ((encodeDelimX rest2 ++ w).map some).tail))
            obtain ⟨t, ht, td, hrun⟩ := hC.2 rest2 w (none :: diagRawEC c ++ none :: (diagRawEC e ++ [none])) h3
            refine ⟨3 * e + 3 + (3 * c + 3 + (1 + t)), by omega, td,
              execComp sA (execComp sB (execComp s6 hrun))⟩

/-! ### Additional Tape Primitives (`jumpExit`, `loop2`, `wipeRightNonBlank`) -/

/-- Relates `BinaryMachine.toTape` to right-shifted configurations with `d` leading blank cells on the left. -/
theorem toTape_replicate_none (d : Nat) (c : Symbol) (r : List Symbol) :
    toTape (List.replicate d none, c, r) = toTape ([], c, r) := by
  simp only [toTape, Turing.Tape.mk.injEq, true_and, and_true]
  exact Turing.ListBlank.ext fun i => by
    simp only [Turing.ListBlank.nth_mk, List.getI, Inhabited.default]
    by_cases hi : i < d <;> simp [List.getD_eq_getElem?_getD, hi]

/-- Initial configuration `toConfig` after shifting `d` cells right onto `u` matches `toTape` shifted
left by `d` blanks. -/
theorem toConfig_blanks_initial (q d : Nat) (u : Word) :
    toConfig (q, (List.replicate d none, (u.map some).head?.getD none, (u.map some).tail)) =
      toConfig (shiftConfig q (initial u)) := by
  simp only [toConfig, shiftConfig, initial, Nat.add_zero]
  exact congrArg (Turing.TM0.Cfg.mk q) (toTape_replicate_none d _ _)

/-- One-step `Block k` unconditionally routing to exit `i`. -/
def jumpExit {k : Nat} (i : Fin k) : Block k := Block.branch3 (i, 3) (i, 4) (i, 5)

/-- `jumpExit i` has block length `1`. -/
theorem jumpExit_len {k : Nat} (i : Fin k) : (jumpExit i).len = 1 := rfl

/-- Executing `jumpExit i` takes 2 transitions and preserves the tape. -/
theorem jumpExit_exec {k : Nat} (i : Fin k) {p : Program} {base : Nat}
    {exits : Fin k → Nat} (hinst : Installed (jumpExit i) p base exits) (t : TapeData) :
    Executes (step p) (entry (jumpExit i) base exits, t) 1 (exits i, t) := by
  rw [entry_of_pos (by rw [jumpExit_len]; exact Nat.zero_lt_one)]
  rcases t with ⟨l, none | false | true, r⟩
  · exact Block.branch3_exec hinst (t := (l, none, r)) (t' := (l, none, r)) rfl
  · exact Block.branch3_exec hinst (t := (l, some false, r)) (t' := (l, some false, r)) rfl
  · exact Block.branch3_exec hinst (t := (l, some true, r)) (t' := (l, some true, r)) rfl

/-- Feedback loop `Block 2` wrapping a `Block 3` body (`0 ↦ iterate`, `1 ↦ exit 0`, `2 ↦ exit 1`). -/
def loop2 (body : Block 3) : Block 2 :=
  ⟨body.len, fun base exits => body.rows base (exits3 (exits 0) (exits 1) base),
   fun _ _ => body.rows_length _ _⟩

/-- `loop2 body` has the same length as `body`. -/
theorem loop2_len (body : Block 3) : (loop2 body).len = body.len := rfl

/-- Installation theorem for `loop2 body` from an inner `Block 3` installation. -/
theorem installed_loop2 {body : Block 3} {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hpos : 0 < body.len) (h : Installed (loop2 body) p base exits) :
    Installed body p base (exits3 (exits 0) (exits 1) base) :=
  ⟨fun i => by fin_cases i <;> [exact h.1 0; exact h.1 1;
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos base) h.2.1],
   h.2.1, h.2.2⟩

/-- Variant-bounded termination and invariant preservation theorem for `loop2 body`. -/
theorem loop2_exec {p : Program} (body : Block 3) (hpos : 0 < body.len)
    {base : Nat} {exits : Fin 2 → Nat} (_hinst : Installed (loop2 body) p base exits)
    (inv : Nat → TapeData → Prop) (post0 post1 : TapeData → Prop) (bound : Nat → Nat)
    (hstep : ∀ k t, inv (k + 1) t →
      ∃ st ≤ bound (k + 1) - bound k, ∃ t',
        Executes (step p) (base, t) st (base, t') ∧ inv k t' ∧ bound k ≤ bound (k + 1))
    (hstop : ∀ t, inv 0 t →
      (∃ st ≤ bound 0, ∃ t', Executes (step p) (base, t) st (exits 0, t') ∧ post0 t') ∨
      (∃ st ≤ bound 0, ∃ t', Executes (step p) (base, t) st (exits 1, t') ∧ post1 t')) :
    ∀ k t₀, inv k t₀ →
      (∃ total ≤ bound k, ∃ t_end,
        Executes (step p) (entry (loop2 body) base exits, t₀) total (exits 0, t_end) ∧ post0 t_end) ∨
      (∃ total ≤ bound k, ∃ t_end,
        Executes (step p) (entry (loop2 body) base exits, t₀) total (exits 1, t_end) ∧ post1 t_end) := by
  intro k
  have hloop_pos : 0 < (loop2 body).len := hpos
  induction k with
  | zero =>
      intro t₀ ht₀
      rw [entry_of_pos hloop_pos]
      exact hstop t₀ ht₀
  | succ k ih =>
      intro t₀ ht₀
      obtain ⟨st, hst, t₁, he₁, hinv₁, hmono⟩ := hstep k t₀ ht₀
      rw [entry_of_pos hloop_pos]
      rcases ih t₁ hinv₁ with ⟨rem, hrem, te, he₂, hp⟩ | ⟨rem, hrem, te, he₂, hp⟩
      · rw [entry_of_pos hloop_pos] at he₂
        exact Or.inl ⟨st + rem, by omega, te, execComp he₁ he₂, hp⟩
      · rw [entry_of_pos hloop_pos] at he₂
        exact Or.inr ⟨st + rem, by omega, te, execComp he₁ he₂, hp⟩

/-- `Block 1` erasing a contiguous non-blank word `xs` to `none`s rightward. -/
def wipeRightNonBlankProg : Program :=
  [[(1, 2), (1, 2), (1, 2)],
   [(3, 3), (2, 3), (2, 3)],
   [(1, 2), (1, 2), (1, 2)]]

/-- Relocatable `Block 1` wrapper erasing a contiguous non-blank word rightward. -/
def wipeRightNonBlank : Block 1 := programBlock 1 wipeRightNonBlankProg

/-- Erasing `xs` via `wipeRightNonBlank` consumes `2 * xs.length + 3` steps and preserves `r`. -/
theorem wipeRightNonBlank_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed wipeRightNonBlank p base exits) (xs : Word) (l r : List Symbol) :
    Executes (step p) (entry wipeRightNonBlank base exits, (l, none, xs.map some ++ none :: r))
      (2 * xs.length + 3) (exits 0, (List.replicate (xs.length + 1) none ++ l, none, r)) := by
  rw [entry_of_pos (by decide : 0 < wipeRightNonBlank.len)]
  have s0 := programBlock_step hinst (by decide : 0 < 3) (by decide : 1 < 4)
    (by decide : BinaryMachine.lookup wipeRightNonBlankProg 0 none = some (1, 2))
    (rfl : action 2 (l, none, xs.map some ++ none :: r) =
      some (none :: l, (xs.map some ++ none :: r).head?.getD none, (xs.map some ++ none :: r).tail))
  have loop : ∀ (ys : Word) (ll : List Symbol),
      Executes (step p) (base + 1, (ll, ((ys.map some) ++ none :: r).head?.getD none,
        ((ys.map some) ++ none :: r).tail)) (2 * ys.length + 2)
        (exits 0, (List.replicate ys.length none ++ ll, none, r)) := by
    intro ys
    induction ys with
    | nil =>
        intro ll
        simp only [List.map_nil, List.nil_append, List.head?_cons, Option.getD_some,
          List.tail_cons, List.length_nil, Nat.mul_zero, Nat.zero_add, List.replicate_zero]
        have s1 := programBlock_step hinst (by decide : 1 < 3) (by decide : 3 < 4)
          (by decide : BinaryMachine.lookup wipeRightNonBlankProg 1 none = some (3, 3))
          (rfl : action 3 (ll, none, r) = some (ll, none, r))
        exact execComp s1 (programBlock_exit hinst 0 (ll, none, r))
    | cons b bs ih =>
        intro ll
        simp only [List.map_cons, List.cons_append, List.head?_cons, Option.getD_some,
          List.tail_cons, List.length_cons]
        have s1 := programBlock_step hinst (by decide : 1 < 3) (by decide : 2 < 4)
          (by cases b <;> exact of_decide_eq_true rfl)
          (by cases b <;> rfl : action 3 (ll, some b, bs.map some ++ none :: r) =
            some (ll, none, bs.map some ++ none :: r))
        have s2 := programBlock_step hinst (by decide : 2 < 3) (by decide : 1 < 4)
          (by decide : BinaryMachine.lookup wipeRightNonBlankProg 2 none = some (1, 2))
          (rfl : action 2 (ll, none, bs.map some ++ none :: r) =
            some (none :: ll, (bs.map some ++ none :: r).head?.getD none,
              (bs.map some ++ none :: r).tail))
        have hrec := ih (none :: ll)
        have hrep : List.replicate (bs.length + 1) none ++ ll =
            List.replicate bs.length none ++ none :: ll := by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        rw [← hrep] at hrec
        have htm : 1 + (1 + (2 * bs.length + 2)) = 2 * (bs.length + 1) + 2 := by omega
        simpa only [htm] using execComp s1 (execComp s2 hrec)
  have s0' : Executes (step p) (base, (l, none, xs.map some ++ none :: r)) 1
      (base + 1, (none :: l, (xs.map some ++ none :: r).head?.getD none, (xs.map some ++ none :: r).tail)) := s0
  simpa only [List.replicate_succ', List.append_assoc, List.singleton_append,
    show 1 + (2 * xs.length + 2) = 2 * xs.length + 3 by omega] using
    execComp s0' (loop xs (none :: l))

/-! ### Left-Stack `StackBlock` Machine Compiler -/

/-- Encodes a non-empty list of delimited words left-of-head separated by single `none`s. -/
def stEncodeLeft : List Word → List Symbol
  | [] => []
  | [w] => w.map some
  | w :: ws => w.map some ++ none :: stEncodeLeft ws

/-- Appends a `true` sentinel bit to every stack register word so empty registers remain non-empty on tape. -/
def stWords (regs : List Word) : List Word :=
  regs.map (· ++ [true])

/-- Canonical left-stack tape representation holding `k` registers separated by `none`s plus `M` guard blanks. -/
def stLeftTape (regs : List Word) (M : Nat) (R : List Symbol) : TapeData :=
  (stEncodeLeft (stWords regs) ++ List.replicate M none, none, R)

/-- Sum of bit lengths of all register words in `regs`. -/
def regsTotalLen : List Word → Nat
  | [] => 0
  | w :: ws => w.length + regsTotalLen ws

private theorem regsTotalLen_append (xs ys : List Word) :
    regsTotalLen (xs ++ ys) = regsTotalLen xs + regsTotalLen ys := by
  induction xs with
  | nil => simp [regsTotalLen]
  | cons x xs ih => simp [regsTotalLen, ih, Nat.add_assoc]

private theorem regsTotalLen_set_le (regs : List Word) (i : Nat) (w : Word) :
    regsTotalLen (regs.set i w) ≤ regsTotalLen regs + w.length := by
  induction regs generalizing i with
  | nil => simp [regsTotalLen]
  | cons r rs ih =>
      cases i with
      | zero => simp [List.set, regsTotalLen]; omega
      | succ i => have := ih i; simp [List.set, regsTotalLen]; omega

private theorem regsTotalLen_set_succ (regs : List Word) (i : Nat) (b : Bool) (hi : i < regs.length) :
    regsTotalLen (regs.set i (b :: regs[i])) = regsTotalLen regs + 1 := by
  induction regs generalizing i with
  | nil => cases hi
  | cons r rs ih =>
      cases i with
      | zero => simp [List.set, regsTotalLen]; omega
      | succ i => simp [List.set, regsTotalLen, ih i (Nat.lt_of_succ_lt_succ hi)]; omega

private theorem regsTotalLen_set_cons (regs : List Word) (i : Nat) (b : Bool) (tl : Word)
    (hi : regs[i]? = some (b :: tl)) :
    regsTotalLen (regs.set i tl) + 1 = regsTotalLen regs := by
  induction regs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; simp [List.set, regsTotalLen, hi]; omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          have := ih i hi
          simp [List.set, regsTotalLen]; omega

private theorem list_set_split {α : Type*} (l : List α) (i : Nat) (z : α) (hi : i < l.length) :
    l.set i z = l.take i ++ z :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => cases hi
  | cons a as ih =>
      cases i with
      | zero => rfl
      | succ i => simp [List.set, ih i (Nat.lt_of_succ_lt_succ hi)]
private theorem stEncodeLeft_append_nonempty (xs ys : List Word) (hx : xs ≠ []) (hy : ys ≠ []) :
    stEncodeLeft (xs ++ ys) = stEncodeLeft xs ++ none :: stEncodeLeft ys := by
  induction xs with
  | nil => exact absurd rfl hx
  | cons x xs ih =>
      cases xs with
      | nil => cases ys with | nil => exact absurd rfl hy | cons _ _ => rfl
      | cons x' xs' =>
          simp only [List.cons_append, stEncodeLeft] at ih ⊢
          rw [ih (by simp), List.append_assoc, List.cons_append]
private theorem stWords_ne_nil (regs : List Word) : ∀ w ∈ stWords regs, w ≠ [] := by
  intro w hw
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
  simp

private def shiftLeftInsertProg (b : Bool) : Program :=
  let wrB := if b then 5 else 4
  [[(1, 1), (11, 3), (11, 3)],
   [(11, 3), (2, wrB), (3, wrB)],
   [(4, 1), (4, 1), (4, 1)],
   [(5, 1), (5, 1), (5, 1)],
   [(6, 4), (2, 4), (3, 4)],
   [(6, 5), (2, 5), (3, 5)],
   [(7, 1), (7, 1), (7, 1)],
   [(8, 1), (2, 3), (3, 3)],
   [(9, 1), (9, 1), (9, 1)],
   [(10, 2), (10, 2), (10, 2)],
   [(11, 2), (11, 2), (11, 2)]]

private def shiftLeftInsert (b : Bool) : Block 1 := programBlock 1 (shiftLeftInsertProg b)
private theorem shiftLeftInsertProg_len (b : Bool) : (shiftLeftInsertProg b).length = 11 := by
  cases b <;> rfl

private theorem lookup_shiftLeft_any (b : Bool) :
    (∀ s, BinaryMachine.lookup (shiftLeftInsertProg b) 2 s = some (4, 1)) ∧
    (∀ s, BinaryMachine.lookup (shiftLeftInsertProg b) 3 s = some (5, 1)) ∧
    (∀ s, BinaryMachine.lookup (shiftLeftInsertProg b) 6 s = some (7, 1)) ∧
    (∀ s, BinaryMachine.lookup (shiftLeftInsertProg b) 8 s = some (9, 1)) ∧
    (∀ s, BinaryMachine.lookup (shiftLeftInsertProg b) 9 s = some (10, 2)) ∧
    (∀ s, BinaryMachine.lookup (shiftLeftInsertProg b) 10 s = some (11, 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro s <;> cases b <;> rcases s with _ | (_ | _) <;> exact of_decide_eq_true rfl

private theorem lookup_shiftLeft_0 (b : Bool) :
    BinaryMachine.lookup (shiftLeftInsertProg b) 0 none = some (1, 1) := by
  cases b <;> exact of_decide_eq_true rfl

private theorem lookup_shiftLeft_1 (b x : Bool) :
    BinaryMachine.lookup (shiftLeftInsertProg b) 1 (some x) =
      some (if x then 3 else 2, if b then 5 else 4) := by
  cases b <;> cases x <;> exact of_decide_eq_true rfl

private theorem lookup_shiftLeft_4 (b : Bool) :
    BinaryMachine.lookup (shiftLeftInsertProg b) 4 none = some (6, 4) := by
  cases b <;> exact of_decide_eq_true rfl

private theorem lookup_shiftLeft_4_some (b x : Bool) :
    BinaryMachine.lookup (shiftLeftInsertProg b) 4 (some x) = some (if x then 3 else 2, 4) := by
  cases b <;> cases x <;> exact of_decide_eq_true rfl

private theorem lookup_shiftLeft_5 (b : Bool) :
    BinaryMachine.lookup (shiftLeftInsertProg b) 5 none = some (6, 5) := by
  cases b <;> exact of_decide_eq_true rfl

private theorem lookup_shiftLeft_5_some (b x : Bool) :
    BinaryMachine.lookup (shiftLeftInsertProg b) 5 (some x) = some (if x then 3 else 2, 5) := by
  cases b <;> cases x <;> exact of_decide_eq_true rfl

private theorem lookup_shiftLeft_7 (b : Bool) :
    BinaryMachine.lookup (shiftLeftInsertProg b) 7 none = some (8, 1) := by
  cases b <;> exact of_decide_eq_true rfl

private theorem lookup_shiftLeft_7_some (b x : Bool) :
    BinaryMachine.lookup (shiftLeftInsertProg b) 7 (some x) = some (if x then 3 else 2, 3) := by
  cases b <;> cases x <;> exact of_decide_eq_true rfl

private theorem shiftLeftInsert_word_scan (b : Bool) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (shiftLeftInsert b) p base exits) :
    ∀ (u : Word) (c : Bool) (prev : Symbol) (L_tail R_acc : List Symbol),
      Executes (step p)
        (base + (if c then 3 else 2), (u.map some ++ none :: L_tail, prev, R_acc))
        (2 * u.length + 3)
        (base + 7, (L_tail.tail, L_tail.head?.getD none,
          u.reverse.map some ++ some c :: prev :: R_acc)) := by
  have hl := lookup_shiftLeft_any b
  intro u
  induction u with
  | nil =>
      intro c prev L_tail R_acc
      simp only [List.map_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add,
        List.reverse_nil]
      cases c
      · have s1 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
          (by rw [shiftLeftInsertProg_len]; decide) (hl.1 prev)
          (rfl : action 1 (none :: L_tail, prev, R_acc) = some (L_tail, none, prev :: R_acc))
        have s2 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
          (by rw [shiftLeftInsertProg_len]; decide) (lookup_shiftLeft_4 b)
          (rfl : action 4 (L_tail, none, prev :: R_acc) = some (L_tail, some false, prev :: R_acc))
        have s3 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
          (by rw [shiftLeftInsertProg_len]; decide) (hl.2.2.1 (some false))
          (rfl : action 1 (L_tail, some false, prev :: R_acc) =
            some (L_tail.tail, L_tail.head?.getD none, some false :: prev :: R_acc))
        exact execComp s1 (execComp s2 s3)
      · have s1 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
          (by rw [shiftLeftInsertProg_len]; decide) (hl.2.1 prev)
          (rfl : action 1 (none :: L_tail, prev, R_acc) = some (L_tail, none, prev :: R_acc))
        have s2 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
          (by rw [shiftLeftInsertProg_len]; decide) (lookup_shiftLeft_5 b)
          (rfl : action 5 (L_tail, none, prev :: R_acc) = some (L_tail, some true, prev :: R_acc))
        have s3 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
          (by rw [shiftLeftInsertProg_len]; decide) (hl.2.2.1 (some true))
          (rfl : action 1 (L_tail, some true, prev :: R_acc) =
            some (L_tail.tail, L_tail.head?.getD none, some true :: prev :: R_acc))
        exact execComp s1 (execComp s2 s3)
  | cons x xs ih =>
      intro c prev L_tail R_acc
      simp only [List.map_cons, List.cons_append, List.length_cons]
      have hstep2 : Executes (step p)
          (base + (if c then 3 else 2), (some x :: (xs.map some ++ none :: L_tail), prev, R_acc)) 2
          (base + (if x then 3 else 2), (xs.map some ++ none :: L_tail, some c, prev :: R_acc)) := by
        cases c <;> cases x
        · refine execComp
            (programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
              (by rw [shiftLeftInsertProg_len]; decide) (hl.1 prev) rfl)
            (programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
              (by rw [shiftLeftInsertProg_len]; decide) (lookup_shiftLeft_4_some b false) rfl)
        · refine execComp
            (programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
              (by rw [shiftLeftInsertProg_len]; decide) (hl.1 prev) rfl)
            (programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
              (by rw [shiftLeftInsertProg_len]; decide) (lookup_shiftLeft_4_some b true) rfl)
        · refine execComp
            (programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
              (by rw [shiftLeftInsertProg_len]; decide) (hl.2.1 prev) rfl)
            (programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
              (by rw [shiftLeftInsertProg_len]; decide) (lookup_shiftLeft_5_some b false) rfl)
        · refine execComp
            (programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
              (by rw [shiftLeftInsertProg_len]; decide) (hl.2.1 prev) rfl)
            (programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
              (by rw [shiftLeftInsertProg_len]; decide) (lookup_shiftLeft_5_some b true) rfl)
      have hrec := ih x (some c) L_tail (prev :: R_acc)
      have htm : 2 + (2 * xs.length + 3) = 2 * (xs.length + 1) + 3 := by omega
      rw [← htm]
      simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using execComp hstep2 hrec

private theorem shiftLeftInsert_ws_end (b : Bool) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (shiftLeftInsert b) p base exits) (d : Nat) (R_acc : List Symbol) :
    ∃ M' ≥ 2, Executes (step p) (base + 7, (List.replicate d none, none, R_acc)) 5
      (exits 0, (List.replicate M' none, none, R_acc)) := by
  have hl := lookup_shiftLeft_any b
  have s7 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
    (by rw [shiftLeftInsertProg_len]; decide) (lookup_shiftLeft_7 b)
    (by cases d <;> rfl : action 1 (List.replicate d none, none, R_acc) =
      some (List.replicate (d - 1) none, none, none :: R_acc))
  have s8 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
    (by rw [shiftLeftInsertProg_len]; decide) (hl.2.2.2.1 none)
    (by cases d with | zero => rfl | succ d' => cases d' <;> rfl :
      action 1 (List.replicate (d - 1) none, none, none :: R_acc) =
      some (List.replicate (d - 2) none, none, none :: none :: R_acc))
  have s9 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
    (by rw [shiftLeftInsertProg_len]; decide) (hl.2.2.2.2.1 none)
    (rfl : action 2 (List.replicate (d - 2) none, none, none :: none :: R_acc) =
      some (none :: List.replicate (d - 2) none, none, none :: R_acc))
  have s10 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
    (by rw [shiftLeftInsertProg_len]; decide) (hl.2.2.2.2.2 none)
    (rfl : action 2 (none :: List.replicate (d - 2) none, none, none :: R_acc) =
      some (none :: none :: List.replicate (d - 2) none, none, R_acc))
  have s11 := programBlock_exit hinst (0 : Fin 1) (none :: none :: List.replicate (d - 2) none, none, R_acc)
  refine ⟨(d - 2) + 2, by omega, ?_⟩
  rw [show (d - 2) + 2 = (d - 2 + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
  exact execComp s7 (execComp s8 (execComp s9 (execComp s10 s11)))

private theorem shiftLeftInsert_ws_scan (b : Bool) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (shiftLeftInsert b) p base exits) :
    ∀ (ws : List Word) (_hne : ws ≠ []) (_hws : ∀ w ∈ ws, w ≠ []) (M : Nat) (_hM : 2 ≤ M) (R_acc : List Symbol),
      let L := stEncodeLeft ws ++ List.replicate M none
      ∃ M' ≥ 2, Executes (step p)
        (base + 7, (L.tail, L.head?.getD none, R_acc))
        (2 * (stEncodeLeft ws).length + 7)
        (exits 0, (List.replicate M' none, none, (stEncodeLeft ws).reverse ++ none :: R_acc)) := by
  intro ws
  induction ws with
  | nil => intro hne; exact absurd rfl hne
  | cons w ws ih =>
      intro _ hws M hM R_acc
      obtain ⟨x, xs, hx⟩ : ∃ x xs, w = x :: xs := by
        rcases w with _ | ⟨x, xs⟩
        · exact absurd rfl (hws [] List.mem_cons_self)
        · exact ⟨x, xs, rfl⟩
      subst hx
      have hws' : ∀ u ∈ ws, u ≠ [] := fun u hu => hws u (List.mem_cons_of_mem _ hu)
      cases ws with
      | nil =>
          simp only [stEncodeLeft, List.map_cons, List.cons_append, List.tail_cons, List.head?_cons,
            Option.getD_some]
          have s7 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
            (by rw [shiftLeftInsertProg_len]; cases x <;> decide)
            (lookup_shiftLeft_7_some b x)
            (by cases x <;> rfl : action 3 (xs.map some ++ List.replicate M none, some x, R_acc) =
              some (xs.map some ++ List.replicate M none, none, R_acc))
          obtain ⟨M'', rfl⟩ : ∃ M'', M = M'' + 2 := ⟨M - 2, by omega⟩
          have hw_scan := shiftLeftInsert_word_scan b hinst xs x none
            (List.replicate (M'' + 1) none) R_acc
          rw [← List.replicate_succ] at hw_scan
          simp only [List.tail_replicate, List.head?_replicate, Nat.add_one_ne_zero, ↓reduceIte,
            Option.getD_some] at hw_scan
          obtain ⟨M_out, hMo, hend⟩ := shiftLeftInsert_ws_end b hinst M''
            (xs.reverse.map some ++ some x :: none :: R_acc)
          have htm : 1 + (2 * xs.length + 3) + 5 = 2 * (some x :: xs.map some).length + 7 := by
            simp only [List.length_map, List.length_cons]; omega
          refine ⟨M_out, hMo, ?_⟩
          rw [← htm, Nat.add_assoc 1 (2 * xs.length + 3) 5]
          simpa only [List.reverse_cons, List.reverse_append, List.reverse_singleton,
            List.map_reverse, List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.cons_append, List.nil_append] using
            execComp s7 (execComp hw_scan hend)
      | cons w' ws' =>
          simp only [stEncodeLeft, List.map_cons, List.cons_append, List.tail_cons, List.head?_cons,
            Option.getD_some, List.append_assoc]
          have s7 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
            (by rw [shiftLeftInsertProg_len]; cases x <;> decide)
            (lookup_shiftLeft_7_some b x)
            (by cases x <;> rfl :
              action 3 (xs.map some ++ none :: (stEncodeLeft (w' :: ws') ++ List.replicate M none),
                some x, R_acc) =
              some (xs.map some ++ none :: (stEncodeLeft (w' :: ws') ++ List.replicate M none), none, R_acc))
          have hw_scan := shiftLeftInsert_word_scan b hinst xs x none
            (stEncodeLeft (w' :: ws') ++ List.replicate M none) R_acc
          obtain ⟨M_out, hMo, hih⟩ := ih (by simp) hws' M hM (xs.reverse.map some ++ some x :: none :: R_acc)
          have htm : 1 + (2 * xs.length + 3) + (2 * (stEncodeLeft (w' :: ws')).length + 7) =
              2 * (some x :: (xs.map some ++ none :: stEncodeLeft (w' :: ws'))).length + 7 := by
            simp only [List.length_append, List.length_cons, List.length_map]; omega
          refine ⟨M_out, hMo, ?_⟩
          rw [← htm, Nat.add_assoc 1 (2 * xs.length + 3)]
          simpa only [List.reverse_cons, List.reverse_append, List.reverse_singleton,
            List.map_reverse, List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.cons_append, List.nil_append] using
            execComp s7 (execComp hw_scan hih)

private theorem shiftLeftInsert_exec (b : Bool) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (shiftLeftInsert b) p base exits)
    (w : Word) (ws : List Word) (hw : w ≠ []) (hws : ∀ u ∈ ws, u ≠ [])
    (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ M' ≥ 2, Executes (step p)
      (entry (shiftLeftInsert b) base exits, (stEncodeLeft (w :: ws) ++ List.replicate M none, none, R))
      (2 * (stEncodeLeft (w :: ws)).length + 8)
      (exits 0, (List.replicate M' none, none,
        (stEncodeLeft ((b :: w) :: ws)).reverse ++ none :: R)) := by
  dsimp only [shiftLeftInsert] at hinst ⊢
  rw [entry_of_pos (by rw [programBlock_len, shiftLeftInsertProg_len]; omega)]
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, w = x :: xs := by
    rcases w with _ | ⟨x, xs⟩
    · exact absurd rfl hw
    · exact ⟨x, xs, rfl⟩
  cases ws with
  | nil =>
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 2 := ⟨M - 2, by omega⟩
      simp only [stEncodeLeft, List.map_cons, List.cons_append]
      have s0 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
        (by rw [shiftLeftInsertProg_len]; decide) (lookup_shiftLeft_0 b)
        (rfl : action 1 (some x :: (xs.map some ++ List.replicate (M' + 2) none), none, R) =
          some (xs.map some ++ List.replicate (M' + 2) none, some x, none :: R))
      have s1 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
        (by rw [shiftLeftInsertProg_len]; cases x <;> decide) (lookup_shiftLeft_1 b x)
        (by cases x <;> cases b <;> rfl :
          action (if b then 5 else 4) (xs.map some ++ List.replicate (M' + 2) none, some x, none :: R) =
          some (xs.map some ++ List.replicate (M' + 2) none, some b, none :: R))
      have hw_scan := shiftLeftInsert_word_scan b hinst xs x (some b) (List.replicate (M' + 1) none) (none :: R)
      rw [← List.replicate_succ] at hw_scan
      simp only [List.tail_replicate, List.head?_replicate, Nat.add_one_ne_zero, ↓reduceIte,
        Option.getD_some] at hw_scan
      obtain ⟨M_out, hMo, hend⟩ := shiftLeftInsert_ws_end b hinst M'
        (xs.reverse.map some ++ some x :: some b :: none :: R)
      have htm : 1 + (1 + (2 * xs.length + 3 + 5)) = 2 * (some x :: xs.map some).length + 8 := by
        simp only [List.length_map, List.length_cons]; omega
      refine ⟨M_out, hMo, ?_⟩
      rw [← htm]
      simpa only [Nat.add_zero, List.reverse_cons, List.reverse_append, List.reverse_singleton,
        List.map_reverse, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using
        execComp s0 (execComp s1 (execComp hw_scan hend))
  | cons w' ws' =>
      simp only [stEncodeLeft, List.map_cons, List.cons_append, List.append_assoc]
      have s0 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
        (by rw [shiftLeftInsertProg_len]; decide) (lookup_shiftLeft_0 b)
        (rfl :
          action 1 (some x :: (xs.map some ++ none :: (stEncodeLeft (w' :: ws') ++ List.replicate M none)),
            none, R) =
          some (xs.map some ++ none :: (stEncodeLeft (w' :: ws') ++ List.replicate M none), some x, none :: R))
      have s1 := programBlock_step hinst (by rw [shiftLeftInsertProg_len]; decide)
        (by rw [shiftLeftInsertProg_len]; cases x <;> decide) (lookup_shiftLeft_1 b x)
        (by cases x <;> cases b <;> rfl : action (if b then 5 else 4)
            (xs.map some ++ none :: (stEncodeLeft (w' :: ws') ++ List.replicate M none), some x, none :: R) =
          some (xs.map some ++ none :: (stEncodeLeft (w' :: ws') ++ List.replicate M none), some b, none :: R))
      have hw_scan := shiftLeftInsert_word_scan b hinst xs x (some b)
        (stEncodeLeft (w' :: ws') ++ List.replicate M none) (none :: R)
      obtain ⟨M_out, hMo, hws_scan⟩ := shiftLeftInsert_ws_scan b hinst (w' :: ws') (by simp) hws M hM
        (xs.reverse.map some ++ some x :: some b :: none :: R)
      have htm : 1 + (1 + (2 * xs.length + 3 + (2 * (stEncodeLeft (w' :: ws')).length + 7))) =
          2 * (some x :: (xs.map some ++ none :: stEncodeLeft (w' :: ws'))).length + 8 := by
        simp only [List.length_append, List.length_cons, List.length_map]; omega
      refine ⟨M_out, hMo, ?_⟩
      rw [← htm]
      simpa only [Nat.add_zero, List.reverse_cons, List.reverse_append, List.reverse_singleton,
        List.map_reverse, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using
        execComp s0 (execComp s1 (execComp hw_scan hws_scan))

private def stPushLeft (k : Nat) (r : Fin k) (b : Bool) : Block 1 :=
  (repBlock1 r.val hopLeft1).seq ((shiftLeftInsert b).seq (repBlock1 k hopRight1))

private theorem stEncodeLeft_concat (ws : List Word) (w : Word) (hws : ws ≠ []) :
    stEncodeLeft (ws ++ [w]) = stEncodeLeft ws ++ none :: w.map some :=
  stEncodeLeft_append_nonempty ws [w] hws (by simp)

private theorem stEncodeLeft_length_le (ws : List Word) :
    (stEncodeLeft ws).length ≤ regsTotalLen ws + ws.length := by
  induction ws with
  | nil => simp [stEncodeLeft, regsTotalLen]
  | cons w ws ih =>
      cases ws with
      | nil => simp [stEncodeLeft, regsTotalLen]
      | cons w' ws' =>
          simp only [stEncodeLeft, List.length_append, List.length_map, List.length_cons,
            regsTotalLen] at ih ⊢
          omega

private theorem regsTotalLen_stWords (regs : List Word) :
    regsTotalLen (stWords regs) = regsTotalLen regs + regs.length := by
  induction regs with
  | nil => rfl
  | cons r rs ih =>
      dsimp only [stWords] at ih ⊢
      simp only [List.map_cons, regsTotalLen, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

private theorem stEncodeLeft_stWords_length_le (regs : List Word) :
    (stEncodeLeft (stWords regs)).length ≤ regsTotalLen regs + 2 * regs.length := by
  have h := stEncodeLeft_length_le (stWords regs)
  have hl : (stWords regs).length = regs.length := by simp [stWords]
  rw [regsTotalLen_stWords, hl] at h; omega
private theorem repHopLeft1_exec {p : Program} :
    ∀ (ws : List Word) (_hne : ws ≠ []) (_hws : ∀ w ∈ ws, w ≠ [])
      (tailL R : List Symbol) (base : Nat) (exits : Fin 1 → Nat),
      Installed (repBlock1 ws.length hopLeft1) p base exits →
      Executes (step p)
        (entry (repBlock1 ws.length hopLeft1) base exits, (stEncodeLeft ws ++ none :: tailL, none, R))
        ((stEncodeLeft ws).length + ws.length + 1)
        (exits 0, (tailL, none, (stEncodeLeft ws).reverse ++ none :: R)) := by
  intro ws
  induction ws with
  | nil => intro hne; exact absurd rfl hne
  | cons w ws ih =>
      intro _ hws tailL R base exits hinst
      have hw : w ≠ [] := hws w List.mem_cons_self
      have hws' : ∀ u ∈ ws, u ≠ [] := fun u hu => hws u (List.mem_cons_of_mem _ hu)
      dsimp only [List.length_cons, repBlock1] at hinst ⊢
      rw [entry_seq]
      have hleft := hinst.seq_left (Or.inl Nat.zero_lt_one)
      have hright := hinst.seq_right
      cases ws with
      | nil =>
          have s1 := hopLeft1_exec hleft (by simpa using hw : w.reverse ≠ []) tailL R
          rw [List.reverse_reverse] at s1
          have htm : w.reverse.length + 2 = (stEncodeLeft [w]).length + (([] : List Word).length + 1) + 1 := by
            simp [stEncodeLeft]
          rw [← htm]
          simpa only [stEncodeLeft, List.length_nil, repBlock1, entry_nop, exits1_app,
            List.map_reverse] using s1
      | cons w' ws' =>
          have s1 := hopLeft1_exec hleft (by simpa using hw : w.reverse ≠ [])
            (stEncodeLeft (w' :: ws') ++ none :: tailL) R
          rw [exits1_app, List.reverse_reverse] at s1
          have s2 := ih (by simp) hws' tailL (w.reverse.map some ++ none :: R)
            (base + hopLeft1.len) exits hright
          have htm : w.reverse.length + 2 + ((stEncodeLeft (w' :: ws')).length + (w' :: ws').length + 1) =
              (stEncodeLeft (w :: w' :: ws')).length + ((w' :: ws').length + 1) + 1 := by
            simp only [stEncodeLeft, List.length_append, List.length_map, List.length_cons,
              List.length_reverse]; omega
          rw [← htm]
          simpa only [stEncodeLeft, List.reverse_append, List.reverse_cons, List.reverse_singleton,
            List.map_reverse, List.append_assoc, List.cons_append, List.nil_append] using
            execComp s1 s2

private theorem repHopRight1_exec {p : Program} :
    ∀ (ws : List Word) (l R : List Symbol) (base : Nat) (exits : Fin 1 → Nat),
      Installed (repBlock1 ws.length hopRight1) p base exits →
      ws ≠ [] →
      Executes (step p)
        (entry (repBlock1 ws.length hopRight1) base exits, (l, none, (stEncodeLeft ws).reverse ++ none :: R))
        ((stEncodeLeft ws).length + ws.length + 1)
        (exits 0, (stEncodeLeft ws ++ none :: l, none, R)) := by
  intro ws
  induction ws using List.reverseRecOn with
  | nil => intro _ _ _ _ _ hne; exact absurd rfl hne
  | append_singleton ws w ih =>
      intro l R base exits hinst _
      rw [List.length_append, List.length_singleton] at hinst ⊢
      dsimp only [repBlock1] at hinst ⊢
      rw [entry_seq]
      have hleft := hinst.seq_left (Or.inl Nat.zero_lt_one)
      have hright := hinst.seq_right
      cases ws with
      | nil =>
          have s1 := hopRight1_exec hleft w.reverse l R
          have htm : w.reverse.length + 2 = (stEncodeLeft ([] ++ [w])).length + (([] : List Word).length + 1) + 1 := by
            simp [stEncodeLeft]
          rw [← htm]
          simpa only [List.nil_append, stEncodeLeft, List.length_nil, repBlock1, entry_nop, exits1_app,
            List.map_reverse, List.reverse_reverse] using s1
      | cons w₀ ws₀ =>
          have hne' : w₀ :: ws₀ ≠ [] := by simp
          rw [stEncodeLeft_concat (w₀ :: ws₀) w hne']
          simp only [List.reverse_append, List.reverse_cons, List.nil_append,
            List.append_assoc, List.cons_append, ← List.map_reverse]
          have s1 := hopRight1_exec hleft w.reverse l ((stEncodeLeft (w₀ :: ws₀)).reverse ++ none :: R)
          rw [exits1_app, List.reverse_reverse] at s1
          have s2 := ih (w.map some ++ none :: l) R (base + hopRight1.len) exits hright hne'
          have htm : w.reverse.length + 2 + ((stEncodeLeft (w₀ :: ws₀)).length + (w₀ :: ws₀).length + 1) =
              (stEncodeLeft (w₀ :: ws₀) ++ none :: w.map some).length + ((w₀ :: ws₀).length + 1) + 1 := by
            simp only [List.length_append, List.length_map, List.length_cons, List.length_reverse]; omega
          rw [← htm]
          simpa only [List.append_assoc, List.cons_append] using execComp s1 s2
private theorem stLeftTape_split (regs : List Word) {i : Nat} (hi : i < regs.length)
    (M : Nat) (hM : 1 ≤ M) (R : List Symbol) :
    stLeftTape regs M R =
      (if i = 0 then (stEncodeLeft (stWords regs) ++ none :: List.replicate (M - 1) none, none, R)
       else (stEncodeLeft (stWords (regs.take i)) ++ none ::
              (stEncodeLeft (stWords (regs.drop i)) ++ none :: List.replicate (M - 1) none), none, R)) := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  dsimp only [stLeftTape]
  split_ifs with h0
  · simp [List.replicate_succ]
  · have hregs_ne : regs ≠ [] := by intro h; simp [h] at hi
    have htake : stWords (regs.take i) ≠ [] := by simp [stWords, List.take_eq_nil_iff, h0, hregs_ne]
    have hdrop : stWords (regs.drop i) ≠ [] := by simp [stWords, List.drop_eq_nil_iff]; omega
    have hcat : stWords (regs.take i) ++ stWords (regs.drop i) = stWords regs := by
      rw [stWords, stWords, stWords, ← List.map_append, List.take_append_drop]
    rw [← hcat, stEncodeLeft_append_nonempty _ _ htake hdrop, List.replicate_succ]
    simp only [List.append_assoc, List.cons_append]

private theorem stPushLeft_exec {k : Nat} (r : Fin k) (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (stPushLeft k r b) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 4 * regsTotalLen regs + 8 * k + 15, ∃ M' ≥ 2,
      Executes (step p) (entry (stPushLeft k r b) base exits, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val (b :: regs[r.val]'(hlen.symm ▸ r.isLt))) M' R) := by
  dsimp only [stPushLeft] at hinst ⊢
  rw [entry_seq]
  have hrk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hsh_pos : 0 < (shiftLeftInsert b).len := by
    dsimp [shiftLeftInsert]; rw [programBlock_len, shiftLeftInsertProg_len]; omega
  have hrk_pos : 0 < (repBlock1 k hopRight1).len := by
    cases k with | zero => cases hrk | succ k' => simp [repBlock1, Block.seq_len, hopRight1_len]
  have h1 := hinst.seq_left (Or.inr (by simp [Block.seq_len, hsh_pos]))
  have h2 := hinst.seq_right.seq_left (Or.inr hrk_pos)
  have h3 := hinst.seq_right.seq_right
  have hr_lt : r.val < regs.length := hlen.symm ▸ r.isLt
  have hdrop_ne : regs.drop r.val ≠ [] := by simp [List.drop_eq_nil_iff]; omega
  obtain ⟨wr, ws_tail, hdrop_eq⟩ : ∃ wr ws_tail, stWords (regs.drop r.val) = wr :: ws_tail := by
    cases h : stWords (regs.drop r.val) with
    | nil => simp [stWords, List.drop_eq_nil_iff] at h; omega
    | cons a as => exact ⟨a, as, rfl⟩
  have hwr_ne : wr ≠ [] := by
    have : wr ∈ stWords (regs.drop r.val) := hdrop_eq ▸ List.mem_cons_self
    exact stWords_ne_nil _ wr this
  have hws_ne : ∀ u ∈ ws_tail, u ≠ [] := fun u hu =>
    stWords_ne_nil _ u (hdrop_eq ▸ List.mem_cons_of_mem _ hu)
  have htake_len : (stWords (regs.take r.val)).length = r.val := by
    simp [stWords, List.length_take, Nat.min_eq_left (le_of_lt hr_lt)]
  have hdrop_rw : stWords (regs.drop r.val) = (regs[r.val] ++ [true]) :: stWords (regs.drop (r.val + 1)) := by
    rw [List.drop_eq_getElem_cons hr_lt]; rfl
  have hwr_val : wr = regs[r.val] ++ [true] ∧ ws_tail = stWords (regs.drop (r.val + 1)) := by
    rw [hdrop_eq] at hdrop_rw; exact List.cons.inj hdrop_rw
  have hset_st : stWords (regs.set r.val (b :: regs[r.val])) =
      stWords (regs.take r.val) ++ ((b :: wr) :: ws_tail) := by
    rw [list_set_split regs r.val (b :: regs[r.val]) hr_lt]
    simp only [stWords, List.map_append, List.map_cons, hwr_val.1, hwr_val.2, List.cons_append]
  have hset_ne : stWords (regs.set r.val (b :: regs[r.val])) ≠ [] := by rw [hset_st]; simp
  have hlen_set : (stWords (regs.set r.val (b :: regs[r.val]))).length = k := by simp [stWords, hlen]
  by_cases hr0 : r.val = 0
  · have htk : regs.take r.val = [] := by simp [hr0]
    have hdr : regs.drop r.val = regs := by simp [hr0]
    have hsplit : stLeftTape regs M R =
        (stEncodeLeft (wr :: ws_tail) ++ List.replicate M none, none, R) := by
      dsimp only [stLeftTape]; rw [← hdr, hdrop_eq]
    have s1 : Executes (step p) (entry (repBlock1 r.val hopLeft1) base (exits1 (base + (repBlock1 r.val hopLeft1).len)),
          stLeftTape regs M R) 0
        (base + (repBlock1 r.val hopLeft1).len, (stEncodeLeft (wr :: ws_tail) ++ List.replicate M none, none, R)) := by
      rw [hr0, repBlock1, entry_nop, ← hsplit]; exact Executes.refl _
    obtain ⟨M', hM', s2⟩ := shiftLeftInsert_exec b h2 wr ws_tail hwr_ne hws_ne M hM R
    have hrk_eq : k = ((b :: wr) :: ws_tail).length := by
      have := hlen_set; rw [hset_st, htk, stWords, List.map_nil, List.nil_append] at this; exact this.symm
    have h3' : Installed (repBlock1 ((b :: wr) :: ws_tail).length hopRight1) p
        (base + (repBlock1 r.val hopLeft1).len + (shiftLeftInsert b).len) exits := by
      simpa only [← hrk_eq] using h3
    have s3 := repHopRight1_exec ((b :: wr) :: ws_tail) (List.replicate M' none) R
      (base + (repBlock1 r.val hopLeft1).len + (shiftLeftInsert b).len) exits h3' (by simp)
    have hs_enc : stEncodeLeft (stWords (regs.set r.val (b :: regs[r.val]))) = stEncodeLeft ((b :: wr) :: ws_tail) := by
      rw [hset_st, htk]; rfl
    have s2' : Executes (step p) (base + (repBlock1 r.val hopLeft1).len,
          (stEncodeLeft (wr :: ws_tail) ++ List.replicate M none, none, R))
        (2 * (stEncodeLeft (wr :: ws_tail)).length + 8)
        (base + (repBlock1 r.val hopLeft1).len + (shiftLeftInsert b).len,
          (List.replicate M' none, none, (stEncodeLeft ((b :: wr) :: ws_tail)).reverse ++ none :: R)) := by
      rw [entry_of_pos hsh_pos, exits1_app, entry_of_pos hrk_pos] at s2; exact s2
    have hpos_r : 0 < (repBlock1 ((b :: wr) :: ws_tail).length hopRight1).len := by
      rw [← hrk_eq]; exact hrk_pos
    have s3' : Executes (step p)
        (base + (repBlock1 r.val hopLeft1).len + (shiftLeftInsert b).len,
          (List.replicate M' none, none, (stEncodeLeft ((b :: wr) :: ws_tail)).reverse ++ none :: R))
        ((stEncodeLeft ((b :: wr) :: ws_tail)).length + ((b :: wr) :: ws_tail).length + 1)
        (exits 0, (stEncodeLeft ((b :: wr) :: ws_tail) ++ none :: List.replicate M' none, none, R)) := by
      rw [entry_of_pos hpos_r] at s3; exact s3
    have hcomb := execComp s1 (execComp s2' s3')
    have hst_len : (stEncodeLeft ((b :: wr) :: ws_tail)).length ≤ regsTotalLen regs + 2 * k + 1 := by
      have h1' := stEncodeLeft_stWords_length_le (regs.set r.val (b :: regs[r.val]))
      have h2' := regsTotalLen_set_succ regs r.val b hr_lt
      rw [hs_enc, List.length_set, hlen] at h1'; omega
    have hwr_len : (stEncodeLeft (wr :: ws_tail)).length ≤ regsTotalLen regs + 2 * k := by
      have h1' := stEncodeLeft_stWords_length_le regs
      have hwl_eq : stWords regs = wr :: ws_tail := hdr ▸ hdrop_eq
      rw [hwl_eq, hlen] at h1'; omega
    refine ⟨0 + ((2 * (stEncodeLeft (wr :: ws_tail)).length + 8) +
        ((stEncodeLeft ((b :: wr) :: ws_tail)).length + ((b :: wr) :: ws_tail).length + 1)),
      by rw [← hrk_eq] at *; omega, M' + 1, by omega, ?_⟩
    rw [show stLeftTape (regs.set r.val (b :: regs[r.val])) (M' + 1) R =
        (stEncodeLeft ((b :: wr) :: ws_tail) ++ none :: List.replicate M' none, none, R) by
      dsimp only [stLeftTape]; rw [hs_enc, List.replicate_succ]]
    simpa only [entry_seq, entry_of_pos hsh_pos, hr0, repBlock1, entry_nop, Block.nop_len,
      Nat.add_zero, exits1_app] using hcomb
  · have hsplit := stLeftTape_split regs hr_lt M (by omega) R
    simp only [hr0, ↓reduceIte] at hsplit
    rw [hdrop_eq] at hsplit
    have hws_take : ∀ u ∈ stWords (regs.take r.val), u ≠ [] := fun u hu => stWords_ne_nil _ u hu
    have htake_ne : stWords (regs.take r.val) ≠ [] := by
      have : regs ≠ [] := by intro h; simp [h] at hr_lt
      simp [stWords, List.take_eq_nil_iff, hr0, this]
    have h1' : Installed (repBlock1 (stWords (regs.take r.val)).length hopLeft1) p base
        (exits1 (base + (repBlock1 r.val hopLeft1).len)) := by
      rw [htake_len]
      rw [entry_seq, entry_of_pos hsh_pos] at h1; exact h1
    have s1 := repHopLeft1_exec (stWords (regs.take r.val)) htake_ne hws_take
      (stEncodeLeft (wr :: ws_tail) ++ none :: List.replicate (M - 1) none) R base
      (exits1 (base + (repBlock1 r.val hopLeft1).len)) h1'
    rw [htake_len] at s1
    have hM_rep : (none : Symbol) :: List.replicate (M - 1) none = List.replicate M none := by
      rw [← List.replicate_succ, show M - 1 + 1 = M by omega]
    rw [hM_rep] at s1 hsplit
    obtain ⟨M', hM', s2⟩ := shiftLeftInsert_exec b h2 wr ws_tail hwr_ne hws_ne M hM
      ((stEncodeLeft (stWords (regs.take r.val))).reverse ++ none :: R)
    have hst_rev : (stEncodeLeft ((b :: wr) :: ws_tail)).reverse ++ none ::
          ((stEncodeLeft (stWords (regs.take r.val))).reverse ++ none :: R) =
        (stEncodeLeft (stWords (regs.set r.val (b :: regs[r.val])))).reverse ++ none :: R := by
      rw [hset_st, stEncodeLeft_append_nonempty _ _ htake_ne (by simp)]
      simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append]
    rw [hst_rev] at s2
    have h3' : Installed (repBlock1 (stWords (regs.set r.val (b :: regs[r.val]))).length hopRight1) p
        (base + (repBlock1 r.val hopLeft1).len + (shiftLeftInsert b).len) exits := by
      simpa only [hlen_set] using h3
    have s3 := repHopRight1_exec (stWords (regs.set r.val (b :: regs[r.val])))
      (List.replicate M' none) R (base + (repBlock1 r.val hopLeft1).len + (shiftLeftInsert b).len)
      exits h3' hset_ne
    rw [hlen_set] at s3
    have s1' : Executes (step p)
        (entry (repBlock1 r.val hopLeft1) base (exits1 (entry ((shiftLeftInsert b).seq (repBlock1 k hopRight1))
          (base + (repBlock1 r.val hopLeft1).len) exits)), stLeftTape regs M R)
        ((stEncodeLeft (stWords (regs.take r.val))).length + r.val + 1)
        (base + (repBlock1 r.val hopLeft1).len, (stEncodeLeft (wr :: ws_tail) ++ List.replicate M none, none,
          (stEncodeLeft (stWords (regs.take r.val))).reverse ++ none :: R)) := by
      rw [hsplit, entry_seq, entry_of_pos hsh_pos]
      exact s1
    have s2' : Executes (step p)
        (base + (repBlock1 r.val hopLeft1).len, (stEncodeLeft (wr :: ws_tail) ++ List.replicate M none, none,
          (stEncodeLeft (stWords (regs.take r.val))).reverse ++ none :: R))
        (2 * (stEncodeLeft (wr :: ws_tail)).length + 8)
        (base + (repBlock1 r.val hopLeft1).len + (shiftLeftInsert b).len,
          (List.replicate M' none, none,
            (stEncodeLeft (stWords (regs.set r.val (b :: regs[r.val])))).reverse ++ none :: R)) := by
      rw [entry_of_pos hsh_pos, exits1_app, entry_of_pos hrk_pos] at s2; exact s2
    have s3' : Executes (step p)
        (base + (repBlock1 r.val hopLeft1).len + (shiftLeftInsert b).len,
          (List.replicate M' none, none,
            (stEncodeLeft (stWords (regs.set r.val (b :: regs[r.val])))).reverse ++ none :: R))
        ((stEncodeLeft (stWords (regs.set r.val (b :: regs[r.val])))).length + k + 1)
        (exits 0,
          (stEncodeLeft (stWords (regs.set r.val (b :: regs[r.val]))) ++ none :: List.replicate M' none,
            none, R)) := by rw [entry_of_pos hrk_pos] at s3; exact s3
    have hcomb := execComp s1' (execComp s2' s3')
    have hlen_pre : (stEncodeLeft (stWords (regs.take r.val))).length +
        (stEncodeLeft (wr :: ws_tail)).length ≤ regsTotalLen regs + 2 * k := by
      have h1'' := stEncodeLeft_stWords_length_le (regs.take r.val)
      have h2'' := stEncodeLeft_stWords_length_le (regs.drop r.val)
      have htot_r : regsTotalLen (regs.take r.val) + regsTotalLen (regs.drop r.val) = regsTotalLen regs := by
        rw [← regsTotalLen_append, List.take_append_drop]
      have hlen_r : (regs.take r.val).length + (regs.drop r.val).length = k := by
        simp only [List.length_take, List.length_drop, hlen]; omega
      rw [hdrop_eq] at h2''; omega
    have hlen_set_enc : (stEncodeLeft (stWords (regs.set r.val (b :: regs[r.val])))).length ≤
        regsTotalLen regs + 2 * k + 1 := by
      have h1'' := stEncodeLeft_stWords_length_le (regs.set r.val (b :: regs[r.val]))
      have h2'' := regsTotalLen_set_succ regs r.val b hr_lt
      rw [List.length_set, hlen] at h1''; omega
    refine ⟨((stEncodeLeft (stWords (regs.take r.val))).length + r.val + 1) +
        ((2 * (stEncodeLeft (wr :: ws_tail)).length + 8) +
        ((stEncodeLeft (stWords (regs.set r.val (b :: regs[r.val])))).length + k + 1)),
      by omega, M' + 1, by omega, ?_⟩
    rw [show stLeftTape (regs.set r.val (b :: regs[r.val])) (M' + 1) R =
        (stEncodeLeft (stWords (regs.set r.val (b :: regs[r.val]))) ++ none :: List.replicate M' none, none, R) by
      dsimp only [stLeftTape]; rw [List.replicate_succ]]
    exact hcomb

private theorem progBlock_retLeft_none {k : Nat} {sub p : Program} {base : Nat} {exits : Fin k → Nat}
    (hinst : Installed (programBlock k sub) p base exits) (q : Nat) (ex : Fin k) (hq : q < sub.length)
    (hhl : BinaryMachine.lookup sub q none = some (sub.length + ex.1, 3)) (l r : List Symbol) :
    Executes (step p) (base + q, (l, none, r)) 2 (exits ex, (l, none, r)) :=
  execComp (programBlock_step hinst hq (by omega) hhl (rfl : action 3 (l, none, r) = some (l, none, r)))
    (programBlock_exit hinst ex (l, none, r))

private theorem progBlock_retLeft_some {k : Nat} {sub p : Program} {base : Nat} {exits : Fin k → Nat}
    (hinst : Installed (programBlock k sub) p base exits) (q : Nat) (ex : Fin k) (hq : q < sub.length)
    (hhl : BinaryMachine.lookup sub q none = some (sub.length + ex.1, 3))
    (hhs : ∀ b, BinaryMachine.lookup sub q (some b) = some (q, 1)) :
    ∀ (zs : Word) (b : Bool) (l r : List Symbol),
      Executes (step p) (base + q, (zs.map some ++ none :: l, some b, r)) (zs.length + 3)
        (exits ex, (l, none, zs.reverse.map some ++ some b :: r))
  | [], b, l, r => by
      have s := programBlock_step hinst hq (by omega) (hhs b)
        (rfl : action 1 (none :: l, some b, r) = some (l, none, some b :: r))
      simpa only [List.map_nil, List.nil_append, List.reverse_nil, List.length_nil, Nat.zero_add] using
        execComp s (progBlock_retLeft_none hinst q ex hq hhl l (some b :: r))
  | z :: zs, b, l, r => by
      have s := programBlock_step hinst hq (by omega) (hhs b)
        (rfl : action 1 (some z :: (zs.map some ++ none :: l), some b, r) =
          some (zs.map some ++ none :: l, some z, some b :: r))
      simpa only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
        show 1 + (zs.length + 3) = zs.length + 1 + 3 by omega] using
        execComp s (progBlock_retLeft_some hinst q ex hq hhl hhs zs z l (some b :: r))

/-- Sequential 3-way dispatch combining a `Block 3` with three `Block m` continuations. -/
def seq3 {m : Nat} (B : Block 3) (C₀ C₁ C₂ : Block m) : Block m :=
  ⟨B.len + C₀.len + C₁.len + C₂.len,
   fun base exits =>
     B.rows base (exits3 (entry C₀ (base + B.len) exits)
       (entry C₁ (base + B.len + C₀.len) exits)
       (entry C₂ (base + B.len + C₀.len + C₁.len) exits)) ++
     C₀.rows (base + B.len) exits ++
     C₁.rows (base + B.len + C₀.len) exits ++
     C₂.rows (base + B.len + C₀.len + C₁.len) exits,
   fun _ _ => by simp only [List.length_append, B.rows_length, C₀.rows_length,
     C₁.rows_length, C₂.rows_length, Nat.add_assoc]⟩

/-- Total row length of `seq3 B C₀ C₁ C₂`. -/
theorem seq3_len {m : Nat} (B : Block 3) (C₀ C₁ C₂ : Block m) :
    (seq3 B C₀ C₁ C₂).len = B.len + C₀.len + C₁.len + C₂.len := rfl

/-- Entry state resolution for `seq3 B C₀ C₁ C₂`. -/
theorem entry_seq3 {m : Nat} (B : Block 3) (C₀ C₁ C₂ : Block m)
    (hB : 0 < B.len) (base : Nat) (exits : Fin m → Nat) :
    entry (seq3 B C₀ C₁ C₂) base exits = base :=
  entry_of_pos (B := seq3 B C₀ C₁ C₂) (by rw [seq3_len]; omega) base exits

/-- Decomposes an `Installed (seq3 B C₀ C₁ C₂)` hypothesis into component installations. -/
theorem Installed.seq3_parts {m : Nat} (hm : 0 < m) {B : Block 3} {C₀ C₁ C₂ : Block m}
    {p : Program} {base : Nat} {exits : Fin m → Nat}
    (h : Installed (seq3 B C₀ C₁ C₂) p base exits) :
    Installed B p base (exits3 (entry C₀ (base + B.len) exits)
      (entry C₁ (base + B.len + C₀.len) exits) (entry C₂ (base + B.len + C₀.len + C₁.len) exits)) ∧
    Installed C₀ p (base + B.len) exits ∧
    Installed C₁ p (base + B.len + C₀.len) exits ∧
    Installed C₂ p (base + B.len + C₀.len + C₁.len) exits := by
  obtain ⟨he, hb, hg⟩ := h
  simp only [seq3_len] at hb
  have hb' : base + B.len + C₀.len + C₁.len + C₂.len ≤ p.length := by omega
  let rows := B.rows base (exits3 (entry C₀ (base + B.len) exits)
      (entry C₁ (base + B.len + C₀.len) exits)
      (entry C₂ (base + B.len + C₀.len + C₁.len) exits)) ++
    C₀.rows (base + B.len) exits ++
    C₁.rows (base + B.len + C₀.len) exits ++
    C₂.rows (base + B.len + C₀.len + C₁.len) exits
  have hrow : ∀ j < B.len + C₀.len + C₁.len + C₂.len, p[base + j]? = rows[j]? :=
    fun j hj => hg j (by rw [seq3_len]; omega)
  have hc0 : Installed C₀ p (base + B.len) exits := ⟨he, by omega, fun j hj => by
    rw [Nat.add_assoc, hrow (B.len + j) (by omega)]
    dsimp only [rows]
    rw [List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by rw [B.rows_length]; omega),
      B.rows_length, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [C₀.rows_length]; exact hj)]⟩
  have hc1 : Installed C₁ p (base + B.len + C₀.len) exits := ⟨he, by omega, fun j hj => by
    rw [show base + B.len + C₀.len + j = base + (B.len + C₀.len + j) by omega,
      hrow (B.len + C₀.len + j) (by omega)]
    dsimp only [rows]
    rw [List.append_assoc]
    rw [List.getElem?_append_right]
    · simp only [List.length_append, B.rows_length, C₀.rows_length,
        show B.len + C₀.len + j - (B.len + C₀.len) = j by omega]
      rw [List.getElem?_append_left (by rw [C₁.rows_length]; exact hj)]
    · simp only [List.length_append, B.rows_length, C₀.rows_length]; omega⟩
  have hc2 : Installed C₂ p (base + B.len + C₀.len + C₁.len) exits := ⟨he, hb', fun j _ => by
    rw [show base + B.len + C₀.len + C₁.len + j = base + (B.len + C₀.len + C₁.len + j) by omega,
      hrow (B.len + C₀.len + C₁.len + j) (by omega)]
    dsimp only [rows]
    rw [List.getElem?_append_right]
    · simp only [List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length,
        show B.len + C₀.len + C₁.len + j - (B.len + C₀.len + C₁.len) = j by omega]
    · simp only [List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length]; omega⟩
  refine ⟨⟨fun i => by
    fin_cases i <;>
      first | exact hc0.entry_lt (Or.inl hm) | exact hc1.entry_lt (Or.inl hm) |
        exact hc2.entry_lt (Or.inl hm),
    by omega, fun j hj => ?_⟩, hc0, hc1, hc2⟩
  rw [hrow j (by omega)]
  dsimp only [rows]
  rw [List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by rw [B.rows_length]; exact hj)]

private def checkPopHeadProg : Program :=
  [[(1, 1), (1, 1), (1, 1)],
   [(2, 1), (2, 1), (2, 1)],
   [(3, 2), (4, 2), (4, 2)],
   [(5, 2), (5, 2), (5, 2)],
   [(6, 2), (6, 2), (6, 2)]]

private def checkPopHead : Block 2 := programBlock 2 checkPopHeadProg

private theorem checkPopHead_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed checkPopHead p base exits)
    (b : Bool) (x_hd : Symbol) (tl R : List Symbol) :
    Executes (step p) (entry checkPopHead base exits, (some b :: x_hd :: tl, none, R)) 5
      (exits (match x_hd with | none => 0 | some _ => 1), (some b :: x_hd :: tl, none, R)) := by
  dsimp only [checkPopHead] at hinst ⊢
  rw [entry_of_pos (by decide : 0 < (programBlock 2 checkPopHeadProg).len)]
  have s0 := programBlock_step hinst (by decide : 0 < 5) (by decide : 1 < 7)
    (by decide : BinaryMachine.lookup checkPopHeadProg 0 none = some (1, 1))
    (rfl : action 1 (some b :: x_hd :: tl, none, R) = some (x_hd :: tl, some b, none :: R))
  have s1 := programBlock_step hinst (by decide : 1 < 5) (by decide : 2 < 7)
    (by cases b <;> decide : BinaryMachine.lookup checkPopHeadProg 1 (some b) = some (2, 1))
    (rfl : action 1 (x_hd :: tl, some b, none :: R) = some (tl, x_hd, some b :: none :: R))
  cases x_hd with
  | none =>
      have s2 := programBlock_step hinst (by decide : 2 < 5) (by decide : 3 < 7)
        (by decide : BinaryMachine.lookup checkPopHeadProg 2 none = some (3, 2))
        (rfl : action 2 (tl, none, some b :: none :: R) = some (none :: tl, some b, none :: R))
      have s3 := programBlock_step hinst (by decide : 3 < 5) (by decide : 5 < 7)
        (by cases b <;> decide : BinaryMachine.lookup checkPopHeadProg 3 (some b) = some (5, 2))
        (rfl : action 2 (none :: tl, some b, none :: R) = some (some b :: none :: tl, none, R))
      simpa only [Nat.add_zero, right, List.head?_cons, List.tail_cons, Option.getD_some] using
        execComp s0 (execComp s1 (execComp s2 (execComp s3 (programBlock_exit hinst 0 _))))
  | some c =>
      have s2 := programBlock_step hinst (by decide : 2 < 5) (by decide : 4 < 7)
        (by cases c <;> decide : BinaryMachine.lookup checkPopHeadProg 2 (some c) = some (4, 2))
        (rfl : action 2 (tl, some c, some b :: none :: R) = some (some c :: tl, some b, none :: R))
      have s3 := programBlock_step hinst (by decide : 4 < 5) (by decide : 6 < 7)
        (by cases b <;> decide : BinaryMachine.lookup checkPopHeadProg 4 (some b) = some (6, 2))
        (rfl : action 2 (some c :: tl, some b, none :: R) = some (some b :: some c :: tl, none, R))
      simpa only [Nat.add_zero, right, List.head?_cons, List.tail_cons, Option.getD_some] using
        execComp s0 (execComp s1 (execComp s2 (execComp s3 (programBlock_exit hinst 1 _))))

private def shiftWordCarryCoreProg : Program :=
  [[(1, 3), (1, 3), (2, 3)],
   [(3, 2), (3, 2), (3, 2)],
   [(4, 2), (4, 2), (4, 2)],
   [(5, 4), (1, 4), (2, 4)],
   [(5, 5), (1, 5), (2, 5)],
   [(6, 2), (6, 2), (6, 2)]]

private def shiftWordCarryCore : Block 1 := programBlock 1 shiftWordCarryCoreProg

private theorem shiftWordCarryCore_loop {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed shiftWordCarryCore p base exits) :
    ∀ (u : Word) (c : Bool) (prev : Symbol) (acc R_rest : List Symbol),
      Executes (step p)
        (base + (if c then 2 else 1), (acc, prev, u.map some ++ none :: R_rest))
        (2 * u.length + 4)
        (exits 0, (u.reverse.map some ++ some c :: prev :: acc, R_rest.head?.getD none, R_rest.tail)) := by
  intro u
  induction u with
  | nil =>
      intro c prev acc R_rest
      simp only [List.map_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add,
        List.reverse_nil]
      cases c
      · have s1 := programBlock_step hinst (by decide : 1 < 6) (by decide : 3 < 7)
          (by rcases prev with _ | (_ | _) <;> exact of_decide_eq_true rfl)
          (rfl : action 2 (acc, prev, none :: R_rest) = some (prev :: acc, none, R_rest))
        have s2 := programBlock_step hinst (by decide : 3 < 6) (by decide : 5 < 7)
          (by decide : BinaryMachine.lookup shiftWordCarryCoreProg 3 none = some (5, 4))
          (rfl : action 4 (prev :: acc, none, R_rest) = some (prev :: acc, some false, R_rest))
        have s3 := programBlock_step hinst (by decide : 5 < 6) (by decide : 6 < 7)
          (by decide : BinaryMachine.lookup shiftWordCarryCoreProg 5 (some false) = some (6, 2))
          (rfl : action 2 (prev :: acc, some false, R_rest) =
            some (some false :: prev :: acc, R_rest.head?.getD none, R_rest.tail))
        exact execComp s1 (execComp s2 (execComp s3 (programBlock_exit hinst 0 _)))
      · have s1 := programBlock_step hinst (by decide : 2 < 6) (by decide : 4 < 7)
          (by rcases prev with _ | (_ | _) <;> exact of_decide_eq_true rfl)
          (rfl : action 2 (acc, prev, none :: R_rest) = some (prev :: acc, none, R_rest))
        have s2 := programBlock_step hinst (by decide : 4 < 6) (by decide : 5 < 7)
          (by decide : BinaryMachine.lookup shiftWordCarryCoreProg 4 none = some (5, 5))
          (rfl : action 5 (prev :: acc, none, R_rest) = some (prev :: acc, some true, R_rest))
        have s3 := programBlock_step hinst (by decide : 5 < 6) (by decide : 6 < 7)
          (by decide : BinaryMachine.lookup shiftWordCarryCoreProg 5 (some true) = some (6, 2))
          (rfl : action 2 (prev :: acc, some true, R_rest) =
            some (some true :: prev :: acc, R_rest.head?.getD none, R_rest.tail))
        exact execComp s1 (execComp s2 (execComp s3 (programBlock_exit hinst 0 _)))
  | cons x xs ih =>
      intro c prev acc R_rest
      simp only [List.map_cons, List.cons_append, List.length_cons]
      have hstep2 : Executes (step p)
          (base + (if c then 2 else 1), (acc, prev, some x :: (xs.map some ++ none :: R_rest))) 2
          (base + (if x then 2 else 1), (prev :: acc, some c, xs.map some ++ none :: R_rest)) := by
        have s1 := programBlock_step hinst (q := if c then 2 else 1) (next := if c then 4 else 3)
          (op := 2) (by cases c <;> decide) (by cases c <;> decide)
          (by cases c <;> rcases prev with _ | (_ | _) <;> exact of_decide_eq_true rfl)
          (rfl : action 2 (acc, prev, some x :: (xs.map some ++ none :: R_rest)) =
            some (prev :: acc, some x, xs.map some ++ none :: R_rest))
        have s2 := programBlock_step hinst (q := if c then 4 else 3) (next := if x then 2 else 1)
          (op := if c then 5 else 4) (by cases c <;> decide) (by cases x <;> decide)
          (by cases c <;> cases x <;> exact of_decide_eq_true rfl)
          (by cases c <;> rfl : action (if c then 5 else 4)
              (prev :: acc, some x, xs.map some ++ none :: R_rest) =
            some (prev :: acc, some c, xs.map some ++ none :: R_rest))
        exact execComp s1 s2
      have hrec := ih x (some c) (prev :: acc) R_rest
      have htm : 2 + (2 * xs.length + 4) = 2 * (xs.length + 1) + 4 := by omega
      rw [← htm]
      simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using execComp hstep2 hrec

private theorem shiftWordCarryCore_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed shiftWordCarryCore p base exits) (w : Word) (hw : w ≠ [])
    (L_acc R_rest : List Symbol) :
    Executes (step p)
      (entry shiftWordCarryCore base exits,
        (L_acc, (w.reverse.map some).head?.getD none, (w.reverse.map some).tail ++ none :: R_rest))
      (2 * w.length + 3)
      (exits 0, (w.map some ++ none :: L_acc, R_rest.head?.getD none, R_rest.tail)) := by
  dsimp only [shiftWordCarryCore] at hinst ⊢
  rw [entry_of_pos (by decide : 0 < (programBlock 1 shiftWordCarryCoreProg).len)]
  obtain ⟨u, y, rfl⟩ : ∃ u y, w = u ++ [y] := by
    induction w using List.reverseRecOn with
    | nil => exact absurd rfl hw
    | append_singleton u y _ => exact ⟨u, y, rfl⟩
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
    List.head?_cons, Option.getD_some, List.tail_cons, List.length_append, List.length_singleton]
  have s0 := programBlock_step hinst (by decide : 0 < 6) (by cases y <;> decide)
    (by cases y <;> decide : BinaryMachine.lookup shiftWordCarryCoreProg 0 (some y) =
      some (if y then 2 else 1, 3))
    (by cases y <;> rfl : action 3 (L_acc, some y, u.reverse.map some ++ none :: R_rest) =
      some (L_acc, none, u.reverse.map some ++ none :: R_rest))
  have hloop := shiftWordCarryCore_loop hinst u.reverse y none L_acc R_rest
  have htm : 1 + (2 * u.reverse.length + 4) = 2 * (u.length + 1) + 3 := by rw [List.length_reverse]; omega
  rw [← htm]
  simpa only [Nat.add_zero, List.map_reverse, List.reverse_reverse, List.map_append, List.map_cons,
    List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using execComp s0 hloop

private theorem repShiftWordCarry_exec {p : Program} :
    ∀ (ws : List Word) (_hws : ∀ w ∈ ws, w ≠ []) (L_acc R_rest : List Symbol) (base : Nat)
      (exits : Fin 1 → Nat),
      Installed (repBlock1 ws.length shiftWordCarryCore) p base exits →
      ws ≠ [] →
      Executes (step p)
        (entry (repBlock1 ws.length shiftWordCarryCore) base exits,
          (L_acc, ((stEncodeLeft ws).reverse).head?.getD none,
            ((stEncodeLeft ws).reverse).tail ++ none :: R_rest))
        (2 * (stEncodeLeft ws).length + ws.length + 2)
        (exits 0, (stEncodeLeft ws ++ none :: L_acc, R_rest.head?.getD none, R_rest.tail)) := by
  intro ws
  induction ws using List.reverseRecOn with
  | nil => intro _ _ _ _ _ _ hne; exact absurd rfl hne
  | append_singleton ws w ih =>
      intro hws L_acc R_rest base exits hinst _
      have hw : w ≠ [] := hws w (by simp)
      have hws' : ∀ u ∈ ws, u ≠ [] := fun u hu => hws u (by simp [hu])
      rw [List.length_append, List.length_singleton] at hinst ⊢
      dsimp only [repBlock1] at hinst ⊢
      rw [entry_seq]
      have hleft := hinst.seq_left (Or.inl Nat.zero_lt_one)
      have hright := hinst.seq_right
      cases ws with
      | nil =>
          have s1 := shiftWordCarryCore_exec hleft w hw L_acc R_rest
          have htm : 2 * w.length + 3 = 2 * (stEncodeLeft ([] ++ [w])).length + (([] : List Word).length + 1) + 2 := by
            simp [stEncodeLeft]
          rw [← htm]
          simpa only [List.nil_append, stEncodeLeft, List.length_nil, repBlock1, entry_nop,
            exits1_app, List.map_reverse] using s1
      | cons w₀ ws₀ =>
          have hne' : w₀ :: ws₀ ≠ [] := by simp
          rw [stEncodeLeft_concat (w₀ :: ws₀) w hne']
          simp only [List.reverse_append, List.reverse_cons, List.nil_append,
            List.append_assoc, List.cons_append]
          have hrev_ne : (w.map some).reverse ≠ [] := by simp [hw]
          rcases hhd : (w.map some).reverse with _ | ⟨hd_s, tl_s⟩
          · exact absurd hhd hrev_ne
          · have s1 := shiftWordCarryCore_exec hleft w hw L_acc ((stEncodeLeft (w₀ :: ws₀)).reverse ++ none :: R_rest)
            rw [List.map_reverse, hhd] at s1
            simp only [List.head?_cons, List.tail_cons, Option.getD_some, exits1_app] at s1
            have s2 := ih hws' (w.map some ++ none :: L_acc) R_rest (base + shiftWordCarryCore.len)
              exits hright hne'
            have hst_rev_ne : (stEncodeLeft (w₀ :: ws₀)).reverse ≠ [] := by
              rcases w₀ with _ | ⟨x₀, xs₀⟩
              · exact absurd rfl (hws' [] List.mem_cons_self)
              · cases ws₀ <;> simp [stEncodeLeft]
            rcases hhd2 : (stEncodeLeft (w₀ :: ws₀)).reverse with _ | ⟨hd2, tl2⟩
            · exact absurd hhd2 hst_rev_ne
            · rw [hhd2] at s1 s2
              simp only [List.head?_cons, List.tail_cons, Option.getD_some] at s1 s2
              have htm : 2 * w.length + 3 + (2 * (stEncodeLeft (w₀ :: ws₀)).length + (w₀ :: ws₀).length + 2) =
                  2 * (stEncodeLeft (w₀ :: ws₀) ++ none :: w.map some).length + ((w₀ :: ws₀).length + 1) + 2 := by
                simp only [List.length_append, List.length_map, List.length_cons]; omega
              rw [← htm]
              simpa only [hhd, List.head?_cons, List.tail_cons, Option.getD_some,
                List.append_assoc, List.cons_append] using execComp s1 s2

private def shiftLastWordPopCoreProg : Program :=
  [[(1, 3), (1, 3), (2, 3)],
   [(3, 2), (3, 2), (3, 2)],
   [(4, 2), (4, 2), (4, 2)],
   [(5, 3), (1, 4), (2, 4)],
   [(6, 3), (1, 5), (2, 5)]]

private def shiftLastWordPopCore : Block 2 := programBlock 2 shiftLastWordPopCoreProg

private theorem shiftLastWordPopCore_loop {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed shiftLastWordPopCore p base exits) :
    ∀ (rem : Word) (c b : Bool) (prev : Symbol) (acc R_mid : List Symbol),
      Executes (step p)
        (base + (if c then 2 else 1), (acc, prev, rem.map some ++ some b :: none :: R_mid))
        (2 * rem.length + 5)
        (exits (if b then 1 else 0), (rem.reverse.map some ++ some c :: prev :: acc, none, R_mid)) := by
  intro rem
  induction rem with
  | nil =>
      intro c b prev acc R_mid
      simp only [List.map_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add,
        List.reverse_nil]
      have s1 := programBlock_step hinst (q := if c then 2 else 1) (next := if c then 4 else 3)
        (op := 2) (by cases c <;> decide) (by cases c <;> decide)
        (by cases c <;> rcases prev with _ | (_ | _) <;> exact of_decide_eq_true rfl)
        (rfl : action 2 (acc, prev, some b :: none :: R_mid) =
          some (prev :: acc, some b, none :: R_mid))
      have s2 := programBlock_step hinst (q := if c then 4 else 3) (next := if b then 2 else 1)
        (op := if c then 5 else 4) (by cases c <;> decide) (by cases b <;> decide)
        (by cases c <;> cases b <;> exact of_decide_eq_true rfl)
        (by cases c <;> rfl : action (if c then 5 else 4) (prev :: acc, some b, none :: R_mid) =
          some (prev :: acc, some c, none :: R_mid))
      have s3 := programBlock_step hinst (q := if b then 2 else 1) (next := if b then 4 else 3)
        (op := 2) (by cases b <;> decide) (by cases b <;> decide)
        (by cases c <;> cases b <;> exact of_decide_eq_true rfl)
        (rfl : action 2 (prev :: acc, some c, none :: R_mid) =
          some (some c :: prev :: acc, none, R_mid))
      have s4 := programBlock_step hinst (q := if b then 4 else 3) (next := 5 + (if b then 1 else 0))
        (op := 3) (by cases b <;> decide) (by cases b <;> decide)
        (by cases b <;> exact of_decide_eq_true rfl)
        (rfl : action 3 (some c :: prev :: acc, none, R_mid) =
          some (some c :: prev :: acc, none, R_mid))
      have s5 := programBlock_exit hinst (if b then 1 else 0) (some c :: prev :: acc, none, R_mid)
      rw [show List.length shiftLastWordPopCoreProg + ↑(if b then (1 : Fin 2) else 0) =
          5 + (if b then 1 else 0) by cases b <;> rfl] at s5
      simpa only [Nat.add_zero] using
        execComp s1 (execComp s2 (execComp s3 (execComp s4 s5)))
  | cons x xs ih =>
      intro c b prev acc R_mid
      simp only [List.map_cons, List.cons_append, List.length_cons]
      have hstep2 : Executes (step p)
          (base + (if c then 2 else 1), (acc, prev, some x :: (xs.map some ++ some b :: none :: R_mid))) 2
          (base + (if x then 2 else 1), (prev :: acc, some c, xs.map some ++ some b :: none :: R_mid)) := by
        have s1 := programBlock_step hinst (q := if c then 2 else 1) (next := if c then 4 else 3)
          (op := 2) (by cases c <;> decide) (by cases c <;> decide)
          (by cases c <;> rcases prev with _ | (_ | _) <;> exact of_decide_eq_true rfl)
          (rfl : action 2 (acc, prev, some x :: (xs.map some ++ some b :: none :: R_mid)) =
            some (prev :: acc, some x, xs.map some ++ some b :: none :: R_mid))
        have s2 := programBlock_step hinst (q := if c then 4 else 3) (next := if x then 2 else 1)
          (op := if c then 5 else 4) (by cases c <;> decide) (by cases x <;> decide)
          (by cases c <;> cases x <;> exact of_decide_eq_true rfl)
          (by cases c <;> rfl : action (if c then 5 else 4)
              (prev :: acc, some x, xs.map some ++ some b :: none :: R_mid) =
            some (prev :: acc, some c, xs.map some ++ some b :: none :: R_mid))
        exact execComp s1 s2
      have hrec := ih x b (some c) (prev :: acc) R_mid
      have htm : 2 + (2 * xs.length + 5) = 2 * (xs.length + 1) + 5 := by omega
      rw [← htm]
      simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using execComp hstep2 hrec

private theorem shiftLastWordPopCore_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed shiftLastWordPopCore p base exits) (b : Bool) (w' : Word) (hw' : w' ≠ [])
    (L_acc R_mid : List Symbol) :
    Executes (step p)
      (entry shiftLastWordPopCore base exits,
        (L_acc, (w'.reverse.map some).head?.getD none,
          (w'.reverse.map some).tail ++ some b :: none :: R_mid))
      (2 * w'.length + 4)
      (exits (if b then 1 else 0), (w'.map some ++ none :: L_acc, none, R_mid)) := by
  dsimp only [shiftLastWordPopCore] at hinst ⊢
  rw [entry_of_pos (by decide : 0 < (programBlock 2 shiftLastWordPopCoreProg).len)]
  obtain ⟨u, y, rfl⟩ : ∃ u y, w' = u ++ [y] := by
    induction w' using List.reverseRecOn with
    | nil => exact absurd rfl hw'
    | append_singleton u y _ => exact ⟨u, y, rfl⟩
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
    List.head?_cons, Option.getD_some, List.tail_cons, List.length_append, List.length_singleton]
  have s0 := programBlock_step hinst (by decide : 0 < 5) (by cases y <;> decide)
    (by cases y <;> decide : BinaryMachine.lookup shiftLastWordPopCoreProg 0 (some y) =
      some (if y then 2 else 1, 3))
    (by cases y <;> rfl : action 3 (L_acc, some y, u.reverse.map some ++ some b :: none :: R_mid) =
      some (L_acc, none, u.reverse.map some ++ some b :: none :: R_mid))
  have hloop := shiftLastWordPopCore_loop hinst u.reverse y b none L_acc R_mid
  have htm : 1 + (2 * u.reverse.length + 5) = 2 * (u.length + 1) + 4 := by rw [List.length_reverse]; omega
  rw [← htm]
  simpa only [Nat.add_zero, List.map_reverse, List.reverse_reverse, List.map_append, List.map_cons,
    List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using execComp s0 hloop

private def stPopLeftBody (k : Nat) (r : Fin k) : Block 3 :=
  let popShift : Block 2 :=
    (repBlock1 (k - r.val) hopLeft1).seq
      ((Block.atom 2).seq ((repBlock1 (k - r.val - 1) shiftWordCarryCore).seq shiftLastWordPopCore))
  checkPopHead.seq2
    (Block.nop.retarget (fun _ => 0))
    (popShift.retarget (fun i => if i.val = 0 then 1 else 2))

private def stPopLeft (k : Nat) (r : Fin k) : Block 3 :=
  if r.val = 0 then stPopLeftBody k r
  else
    (repBlock1 r.val hopLeft1).seq
      (seq3 (stPopLeftBody k r)
        ((repBlock1 r.val hopRight1).retarget (fun _ => 0))
        ((repBlock1 r.val hopRight1).retarget (fun _ => 1))
        ((repBlock1 r.val hopRight1).retarget (fun _ => 2)))

private def peekPopInputProg : Program :=
  [[(1, 2), (1, 2), (1, 2)],
   [(4, 1), (2, 3), (3, 3)],
   [(5, 1), (5, 1), (5, 1)],
   [(6, 1), (6, 1), (6, 1)]]

private def peekPopInputBlock : Block 3 := programBlock 3 peekPopInputProg

private theorem peekPopInput_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (hinst : Installed peekPopInputBlock p base exits) (L : List Symbol) (w : Word) :
    (w = [] → Executes (step p) (entry peekPopInputBlock base exits, (L, none, w.map some)) 3
      (exits 0, (L, none, [none]))) ∧
    (∀ b w', w = b :: w' →
      Executes (step p) (entry peekPopInputBlock base exits, (L, none, w.map some)) 4
        (exits (if b then 2 else 1), (L, none, none :: w'.map some))) := by
  dsimp only [peekPopInputBlock] at hinst ⊢
  rw [entry_of_pos (by decide : 0 < (programBlock 3 peekPopInputProg).len)]
  constructor
  · intro hw; subst hw
    have s0 := programBlock_step hinst (by decide : 0 < 4) (by decide : 1 < 7)
      (by decide : BinaryMachine.lookup peekPopInputProg 0 none = some (1, 2))
      (rfl : action 2 (L, none, []) = some (none :: L, none, []))
    have s1 := programBlock_step hinst (by decide : 1 < 4) (by decide : 4 < 7)
      (by decide : BinaryMachine.lookup peekPopInputProg 1 none = some (4, 1))
      (rfl : action 1 (none :: L, none, []) = some (L, none, [none]))
    simpa only [Nat.add_zero, left, List.head?_cons, List.tail_cons, Option.getD_some,
      List.map_nil] using execComp s0 (execComp s1 (programBlock_exit hinst 0 _))
  · intro b w' hw; subst hw
    have s0 := programBlock_step hinst (by decide : 0 < 4) (by decide : 1 < 7)
      (by decide : BinaryMachine.lookup peekPopInputProg 0 none = some (1, 2))
      (rfl : action 2 (L, none, some b :: w'.map some) = some (none :: L, some b, w'.map some))
    cases b
    · have s1 := programBlock_step hinst (by decide : 1 < 4) (by decide : 2 < 7)
        (by decide : BinaryMachine.lookup peekPopInputProg 1 (some false) = some (2, 3))
        (rfl : action 3 (none :: L, some false, w'.map some) = some (none :: L, none, w'.map some))
      have s2 := programBlock_step hinst (by decide : 2 < 4) (by decide : 5 < 7)
        (by decide : BinaryMachine.lookup peekPopInputProg 2 none = some (5, 1))
        (rfl : action 1 (none :: L, none, w'.map some) = some (L, none, none :: w'.map some))
      simpa only [Nat.add_zero, left, List.head?_cons, List.tail_cons, Option.getD_some,
        List.map_cons, Bool.false_eq_true, ↓reduceIte] using
        execComp s0 (execComp s1 (execComp s2 (programBlock_exit hinst 1 _)))
    · have s1 := programBlock_step hinst (by decide : 1 < 4) (by decide : 3 < 7)
        (by decide : BinaryMachine.lookup peekPopInputProg 1 (some true) = some (3, 3))
        (rfl : action 3 (none :: L, some true, w'.map some) = some (none :: L, none, w'.map some))
      have s2 := programBlock_step hinst (by decide : 3 < 4) (by decide : 6 < 7)
        (by decide : BinaryMachine.lookup peekPopInputProg 3 none = some (6, 1))
        (rfl : action 1 (none :: L, none, w'.map some) = some (L, none, none :: w'.map some))
      simpa only [Nat.add_zero, left, List.head?_cons, List.tail_cons, Option.getD_some,
        List.map_cons, ↓reduceIte] using
        execComp s0 (execComp s1 (execComp s2 (programBlock_exit hinst 2 _)))

private def stDropNonePrefix (k : Nat) : Block 1 :=
  (repBlock1 k hopLeft1).seq ((Block.atom 2).seq (repBlock1 k shiftWordCarryCore))

private def stPopInput (k : Nat) (r : Fin k) : Block 3 :=
  seq3 peekPopInputBlock
    ((stDropNonePrefix k).retarget (fun _ => 0))
    (((stPushLeft k r false).seq (stDropNonePrefix k)).retarget (fun _ => 1))
    (((stPushLeft k r true).seq (stDropNonePrefix k)).retarget (fun _ => 2))

private theorem stDropNonePrefix_exec {k : Nat} (hk : 0 < k) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (stDropNonePrefix k) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 1 ≤ M) (R : List Symbol) :
    ∃ t ≤ 3 * regsTotalLen regs + 8 * k + 5,
      Executes (step p) (entry (stDropNonePrefix k) base exits, stLeftTape regs M (none :: R)) t
        (exits 0, stLeftTape regs (M + 1) R) := by
  dsimp only [stDropNonePrefix] at hinst ⊢
  have hrk_pos : 0 < (repBlock1 k hopLeft1).len := by
    cases k with | zero => cases hk | succ k' => simp [repBlock1, Block.seq_len, hopLeft1_len]
  have hsh_pos : 0 < (repBlock1 k shiftWordCarryCore).len := by
    cases k with | zero => cases hk | succ k' => simp [repBlock1, Block.seq_len]; exact Or.inl (by decide)
  rw [entry_seq, entry_of_pos hrk_pos]
  have h1 := hinst.seq_left (Or.inr (by simp [Block.seq_len]))
  have h2 := hinst.seq_right.seq_left (Or.inr hsh_pos)
  have h3 := hinst.seq_right.seq_right
  have hne : stWords regs ≠ [] := by
    intro h; simp [stWords] at h; rw [h] at hlen; simp at hlen; omega
  have hws : ∀ w ∈ stWords regs, w ≠ [] := stWords_ne_nil regs
  have hst_len : (stWords regs).length = k := by simp [stWords, hlen]
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have s1 := repHopLeft1_exec (stWords regs) hne hws (List.replicate M' none) (none :: R) base
    (exits1 (entry ((Block.atom 2).seq (repBlock1 k shiftWordCarryCore))
      (base + (repBlock1 k hopLeft1).len) exits))
    (by simpa only [hst_len] using h1)
  have hseq_pos : 0 < ((Block.atom 2).seq (repBlock1 k shiftWordCarryCore)).len := by
    rw [Block.seq_len, Block.atom_len]; omega
  rw [hst_len, entry_of_pos hseq_pos] at s1
  have hrev_ne : (stEncodeLeft (stWords regs)).reverse ≠ [] := by
    intro h; have h2' := List.reverse_eq_nil_iff.mp h
    rcases regs with _ | ⟨r0, rs⟩
    · simp at hlen; omega
    · cases rs <;> simp [stWords, stEncodeLeft] at h2'
  rcases hhd : (stEncodeLeft (stWords regs)).reverse with _ | ⟨hd, tl⟩
  · exact absurd hhd hrev_ne
  · have s2 := Block.atom_exec h2
      (rfl : action 2 (List.replicate M' none, none, hd :: (tl ++ none :: none :: R)) =
        some (none :: List.replicate M' none, hd, tl ++ none :: none :: R))
    rw [exits1_app, entry_of_pos hsh_pos] at s2
    have s3 := repShiftWordCarry_exec (stWords regs) hws (List.replicate (M' + 1) none) (none :: R)
      (base + (repBlock1 k hopLeft1).len + (Block.atom 2).len) exits (by simpa only [hst_len] using h3) hne
    rw [hst_len, hhd] at s3
    simp only [List.head?_cons, List.tail_cons, Option.getD_some] at s3
    have s1' : Executes (step p) (base, stLeftTape regs (M' + 1) (none :: R))
        ((stEncodeLeft (stWords regs)).length + k + 1)
        (base + (repBlock1 k hopLeft1).len, (List.replicate M' none, none, hd :: tl ++ none :: none :: R)) := by
      simpa only [entry_of_pos hrk_pos, exits1_app, stLeftTape, List.replicate_succ, List.append_assoc,
        List.cons_append, hhd] using s1
    have s2' : Executes (step p)
        (base + (repBlock1 k hopLeft1).len, (List.replicate M' none, none, hd :: tl ++ none :: none :: R)) 1
        (base + (repBlock1 k hopLeft1).len + (Block.atom 2).len,
          (List.replicate (M' + 1) none, hd, tl ++ none :: none :: R)) := by
      simpa only [right, List.head?_cons, List.tail_cons, Option.getD_some,
        List.append_assoc, List.cons_append, List.replicate_succ] using s2
    have s3' : Executes (step p)
        (base + (repBlock1 k hopLeft1).len + (Block.atom 2).len,
          (List.replicate (M' + 1) none, hd, tl ++ none :: none :: R))
        (2 * (stEncodeLeft (stWords regs)).length + k + 2)
        (exits 0, stLeftTape regs (M' + 1 + 1) R) := by
      simpa only [entry_of_pos hsh_pos, stLeftTape, List.head?_cons, List.tail_cons, Option.getD_some,
        List.replicate_succ, List.append_assoc, List.cons_append] using s3
    have hle := stEncodeLeft_stWords_length_le regs
    rw [hlen] at hle
    exact ⟨((stEncodeLeft (stWords regs)).length + k + 1) +
        (1 + (2 * (stEncodeLeft (stWords regs)).length + k + 2)),
      by omega, execComp s1' (execComp s2' s3')⟩

private theorem stPopLeftBody_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat}
    {exits : Fin 3 → Nat} (hinst : Installed (stPopLeftBody k r) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M)
    (wr : Word) (ws_tail : List Word)
    (hdrop_eq : stWords (regs.drop r.val) = wr :: ws_tail) (R_mid : List Symbol) :
    ∃ t ≤ 3 * regsTotalLen (regs.drop r.val) + 9 * k + 18, ∃ M' ≥ 2,
      Executes (step p)
        (entry (stPopLeftBody k r) base exits,
          (stEncodeLeft (wr :: ws_tail) ++ List.replicate M none, none, R_mid)) t
        (exits (match regs[r.val]'(hlen.symm ▸ r.isLt) with
          | [] => 0 | false :: _ => 1 | true :: _ => 2),
         (stEncodeLeft (stWords ((regs.set r.val (regs[r.val]'(hlen.symm ▸ r.isLt)).tail).drop r.val)) ++
            List.replicate M' none, none, R_mid)) := by
  have hbody_pos : 0 < (stPopLeftBody k r).len := by
    dsimp [stPopLeftBody]; simp only [checkPopHead, programBlock_len]; omega
  dsimp only [stPopLeftBody] at hinst
  obtain ⟨hchk, _hnop0, hpop1⟩ := hinst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hpop_pos : 0 < ((repBlock1 (k - r.val) hopLeft1).seq ((Block.atom 2).seq
      ((repBlock1 (k - r.val - 1) shiftWordCarryCore).seq shiftLastWordPopCore))).len := by
    simp only [Block.seq_len, Block.atom_len]; omega
  have hr_lt : r.val < regs.length := hlen.symm ▸ r.isLt
  have hws_ne : ∀ u ∈ ws_tail, u ≠ [] := fun u hu =>
    stWords_ne_nil _ u (hdrop_eq ▸ List.mem_cons_of_mem _ hu)
  have hdrop_rw : stWords (regs.drop r.val) = (regs[r.val] ++ [true]) :: stWords (regs.drop (r.val + 1)) := by
    rw [List.drop_eq_getElem_cons hr_lt]; rfl
  have hwr_val : wr = regs[r.val] ++ [true] ∧ ws_tail = stWords (regs.drop (r.val + 1)) := by
    rw [hdrop_eq] at hdrop_rw; exact List.cons.inj hdrop_rw
  have hws_tail_len : ws_tail.length = k - r.val - 1 := by
    rw [hwr_val.2]; simp [stWords, List.length_drop, hlen]; omega
  cases hreg : regs[r.val] with
  | nil =>
      have hwr_eq : wr = [true] := by rw [hwr_val.1, hreg]; rfl
      have hs_enc : stEncodeLeft (wr :: ws_tail) ++ List.replicate M none =
          some true :: none :: (if ws_tail = [] then List.replicate (M - 1) none
            else stEncodeLeft ws_tail ++ List.replicate M none) := by
        rw [hwr_eq]; obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        cases ws_tail <;> simp [stEncodeLeft, List.replicate_succ]
      have schk := checkPopHead_exec hchk true none
        (if ws_tail = [] then List.replicate (M - 1) none else stEncodeLeft ws_tail ++ List.replicate M none) R_mid
      simp only [exits2_zero] at schk
      rw [← hs_enc] at schk
      have hset_nil : regs.set r.val ([] : Word).tail = regs := by
        rw [List.tail_nil, ← hreg]; exact List.set_getElem_self hr_lt
      have hchk_pos : 0 < checkPopHead.len := by decide
      have hnop_ex : entry (Block.nop.retarget (fun _ => (0 : Fin 3))) (base + checkPopHead.len) exits = exits 0 := rfl
      refine ⟨5, by omega, M, hM, ?_⟩
      rw [hset_nil]
      simp only [hdrop_eq, entry_of_pos hbody_pos]
      simpa only [entry_of_pos hchk_pos, Block.seq2_len, Block.retarget_len, Block.nop_len, hnop_ex] using schk
  | cons b tl =>
      have htl1_ne : tl ++ [true] ≠ [] := by simp
      have hwr_eq : wr = b :: (tl ++ [true]) := by rw [hwr_val.1, hreg]; rfl
      rcases hx0 : tl ++ [true] with _ | ⟨x0, xs0⟩
      · exact absurd hx0 htl1_ne
      · have hs_enc : stEncodeLeft (wr :: ws_tail) ++ List.replicate M none =
            some b :: some x0 :: (xs0.map some ++
              (if ws_tail = [] then List.replicate M none
               else none :: stEncodeLeft ws_tail ++ List.replicate M none)) := by
          rw [hwr_eq, hx0]; cases ws_tail <;> simp [stEncodeLeft]
        have schk := checkPopHead_exec hchk b (some x0)
          (xs0.map some ++ (if ws_tail = [] then List.replicate M none
            else none :: stEncodeLeft ws_tail ++ List.replicate M none))
          R_mid
        rw [← hs_enc] at schk
        simp only [exits2_one, Block.retarget_len] at schk
        rw [entry_of_pos (by decide : 0 < checkPopHead.len)] at schk
        rw [entry_of_pos (show 0 < (((repBlock1 (k - r.val) hopLeft1).seq ((Block.atom 2).seq
            ((repBlock1 (k - r.val - 1) shiftWordCarryCore).seq shiftLastWordPopCore))).retarget
              (fun i => if i.val = 0 then (1 : Fin 3) else 2)).len by rw [Block.retarget_len]; exact hpop_pos)] at schk
        have hpop1' := hpop1.retarget
        have hm_pos : 0 < k - r.val := by omega
        have hl1_pos : 0 < (repBlock1 (k - r.val) hopLeft1).len := by
          cases hkr : k - r.val with | zero => omega | succ m' => simp [repBlock1, Block.seq_len, hopLeft1_len]
        have hlast_pos : 0 < shiftLastWordPopCore.len := by decide
        have ha_pos : 0 < ((Block.atom 2).seq
            ((repBlock1 (k - r.val - 1) shiftWordCarryCore).seq shiftLastWordPopCore)).len := by
          simp [Block.seq_len, Block.atom_len]
        have hp_l := hpop1'.seq_left (Or.inr ha_pos)
        have hp_a := hpop1'.seq_right.seq_left (Or.inr (by simp [Block.seq_len, hlast_pos]))
        have hp_c := hpop1'.seq_right.seq_right.seq_left (Or.inr hlast_pos)
        have hp_last := hpop1'.seq_right.seq_right.seq_right
        have hws_full_ne : wr :: ws_tail ≠ [] := by simp
        have hws_full_all : ∀ u ∈ wr :: ws_tail, u ≠ [] := by
          intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
          · rw [hwr_eq]; simp
          · exact hws_ne u hu'
        have hws_full_len : (wr :: ws_tail).length = k - r.val := by simp [hws_tail_len]; omega
        have s_hl := repHopLeft1_exec (wr :: ws_tail) hws_full_ne hws_full_all (List.replicate (M - 1) none) R_mid _ _
          (by rw [hws_full_len]; exact hp_l)
        rw [hws_full_len, show (none : Symbol) :: List.replicate (M - 1) none = List.replicate M none by
          rw [← List.replicate_succ, show M - 1 + 1 = M by omega]] at s_hl
        obtain ⟨M_m, rfl⟩ : ∃ M_m, M = M_m + 1 := ⟨M - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at s_hl
        have s_last_case : ∃ t_c ≤ 2 * (stEncodeLeft (wr :: ws_tail)).length + 2 * k + 10,
            Executes (step p)
              (entry ((Block.atom 2).seq ((repBlock1 (k - r.val - 1) shiftWordCarryCore).seq shiftLastWordPopCore))
                (base + checkPopHead.len + Block.nop.len + (repBlock1 (k - r.val) hopLeft1).len)
                (fun i => exits (if i.val = 0 then 1 else 2)),
                (List.replicate M_m none, none, (stEncodeLeft (wr :: ws_tail)).reverse ++ none :: R_mid))
              t_c (exits (if b then 2 else 1),
                (stEncodeLeft ((tl ++ [true]) :: ws_tail) ++ List.replicate (M_m + 2) none, none, R_mid)) := by
          rw [entry_seq, entry_of_pos (by decide : 0 < (Block.atom 2).len)]
          cases hwt : ws_tail with
          | nil =>
              have hkr1 : k - r.val - 1 = 0 := by rw [← hws_tail_len, hwt]; rfl
              have hwr_rev : (stEncodeLeft (wr :: [])).reverse =
                  ((tl ++ [true]).reverse.map some) ++ [some b] := by
                rw [hwr_eq]; simp [stEncodeLeft]
              have htl_rev_ne : ((tl ++ [true]).reverse.map some) ≠ [] := by simp
              rcases hhd : (tl ++ [true]).reverse.map some with _ | ⟨hy, tys⟩
              · exact absurd hhd htl_rev_ne
              · have s_at := Block.atom_exec hp_a
                  (rfl : action 2 (List.replicate M_m none, none, hy :: (tys ++ [some b] ++ none :: R_mid)) =
                    some (none :: List.replicate M_m none, hy, tys ++ [some b] ++ none :: R_mid))
                rw [exits1_app, entry_seq, hkr1, repBlock1, entry_nop, exits1_app] at s_at
                have s_lc := shiftLastWordPopCore_exec hp_last b (tl ++ [true]) htl1_ne
                  (List.replicate (M_m + 1) none) R_mid
                rw [hhd] at s_lc
                simp only [List.head?_cons, List.tail_cons, Option.getD_some,
                  show (if (if b then (1 : Fin 2) else 0).val = 0 then (1 : Fin 3) else 2) =
                    if b then 2 else 1 by cases b <;> rfl] at s_lc
                have s_at' : Executes (step p)
                    (base + checkPopHead.len + Block.nop.len + (repBlock1 (k - r.val) hopLeft1).len,
                      (List.replicate M_m none, none, (stEncodeLeft (wr :: [])).reverse ++ none :: R_mid))
                    1
                    (entry shiftLastWordPopCore
                      (base + checkPopHead.len + (Block.nop.retarget (fun _ => (0 : Fin 3))).len +
                        (repBlock1 (k - r.val) hopLeft1).len + (Block.atom 2).len +
                        (repBlock1 (k - r.val - 1) shiftWordCarryCore).len)
                      (fun i => exits (if i.val = 0 then 1 else 2)),
                     (List.replicate (M_m + 1) none, hy, tys ++ some b :: none :: R_mid)) := by
                  rw [hwr_rev, hhd]
                  simpa only [Block.retarget_len, Block.nop_len, hkr1, repBlock1, Nat.add_zero, right,
                    List.head?_cons, List.tail_cons, Option.getD_some, List.replicate_succ,
                    List.append_assoc, List.cons_append, List.nil_append] using s_at
                refine ⟨1 + (2 * (tl ++ [true]).length + 4), by simp [stEncodeLeft, hwr_eq] at *; omega, ?_⟩
                simpa only [stEncodeLeft, List.replicate_succ, List.append_assoc, List.cons_append] using
                  execComp s_at' s_lc
          | cons w1 ws1 =>
              have hwt_ne : w1 :: ws1 ≠ [] := by simp
              have hwt_all : ∀ u ∈ w1 :: ws1, u ≠ [] := fun u hu => hws_ne u (hwt ▸ hu)
              have hwt_len : (w1 :: ws1).length = k - r.val - 1 := by rw [← hws_tail_len, hwt]
              have hwr_rev : (stEncodeLeft (wr :: w1 :: ws1)).reverse =
                  (stEncodeLeft (w1 :: ws1)).reverse ++ none :: (((tl ++ [true]).reverse.map some) ++ [some b]) := by
                rw [hwr_eq]; simp [stEncodeLeft, List.reverse_append]
              have hrev1_ne : (stEncodeLeft (w1 :: ws1)).reverse ≠ [] := by
                rcases w1 with _ | ⟨a1, as1⟩
                · exact absurd rfl (hwt_all [] List.mem_cons_self)
                · cases ws1 <;> simp [stEncodeLeft]
              rcases hhd1 : (stEncodeLeft (w1 :: ws1)).reverse with _ | ⟨hd1, tl1⟩
              · exact absurd hhd1 hrev1_ne
              · have s_at := Block.atom_exec hp_a
                  (rfl : action 2 (List.replicate M_m none, none,
                      hd1 :: (tl1 ++ none :: ((tl ++ [true]).reverse.map some ++ [some b]) ++ none :: R_mid)) =
                    some (none :: List.replicate M_m none, hd1,
                      tl1 ++ none :: ((tl ++ [true]).reverse.map some ++ [some b]) ++ none :: R_mid))
                have hc_pos : 0 < (repBlock1 (k - r.val - 1) shiftWordCarryCore).len := by
                  rw [← hwt_len]; simp [repBlock1, Block.seq_len]; exact Or.inl (by decide)
                rw [exits1_app, entry_seq, entry_of_pos hc_pos] at s_at
                have s_wc := repShiftWordCarry_exec (w1 :: ws1) hwt_all (List.replicate (M_m + 1) none)
                  (((tl ++ [true]).reverse.map some ++ [some b]) ++ none :: R_mid) _ _
                  (by rw [hwt_len]; exact hp_c) hwt_ne
                rw [hwt_len, hhd1] at s_wc
                simp only [List.head?_cons, List.tail_cons, Option.getD_some, exits1_app] at s_wc
                have htl_rev_ne : ((tl ++ [true]).reverse.map some) ≠ [] := by simp
                rcases hhd2 : (tl ++ [true]).reverse.map some with _ | ⟨hy, tys⟩
                · exact absurd hhd2 htl_rev_ne
                · have s_lc := shiftLastWordPopCore_exec hp_last b (tl ++ [true]) htl1_ne
                    (stEncodeLeft (w1 :: ws1) ++ none :: List.replicate (M_m + 1) none) R_mid
                  rw [hhd2] at s_lc s_wc
                  simp only [List.head?_cons, List.tail_cons, Option.getD_some,
                    show (if (if b then (1 : Fin 2) else 0).val = 0 then (1 : Fin 3) else 2) =
                      if b then 2 else 1 by cases b <;> rfl] at s_lc
                  rw [hhd2] at s_at
                  simp only [List.append_assoc, List.cons_append, List.nil_append, List.head?_cons,
                    List.tail_cons, Option.getD_some] at s_wc
                  rw [entry_of_pos hc_pos] at s_wc
                  have s_at' : Executes (step p)
                      (base + checkPopHead.len + Block.nop.len + (repBlock1 (k - r.val) hopLeft1).len,
                        (List.replicate M_m none, none, (stEncodeLeft (wr :: w1 :: ws1)).reverse ++ none :: R_mid))
                      1
                      (base + checkPopHead.len + (Block.nop.retarget (fun _ => (0 : Fin 3))).len +
                          (repBlock1 (k - r.val) hopLeft1).len + (Block.atom 2).len,
                       (List.replicate (M_m + 1) none, hd1,
                         tl1 ++ none :: hy :: (tys ++ some b :: none :: R_mid))) := by
                    rw [hwr_rev, hhd1, hhd2]
                    simpa only [Block.retarget_len, Block.nop_len, Nat.add_zero, right, List.head?_cons,
                      List.tail_cons, Option.getD_some, List.replicate_succ, List.append_assoc,
                      List.cons_append, List.nil_append] using s_at
                  have hlen12 : (stEncodeLeft (w1 :: ws1)).length + (tl ++ [true]).length ≤
                      (stEncodeLeft (wr :: ws_tail)).length := by
                    rw [hwr_eq, hwt]; simp [stEncodeLeft]; omega
                  have hwt_le_k : (w1 :: ws1).length ≤ k := by omega
                  have ho : (stEncodeLeft (wr :: w1 :: ws1)).length =
                      (stEncodeLeft (wr :: ws_tail)).length := by rw [hwt]
                  refine ⟨1 + ((2 * (stEncodeLeft (w1 :: ws1)).length + (w1 :: ws1).length + 2) +
                      (2 * (tl ++ [true]).length + 4)),
                    by omega, ?_⟩
                  rw [show M_m + 2 = M_m + 1 + 1 by rfl]
                  have hcomb := execComp s_at' (execComp s_wc s_lc)
                  rw [← hwt_len] at hcomb
                  simp only [stEncodeLeft, List.replicate_succ, List.append_assoc, List.cons_append] at hcomb ⊢
                  exact hcomb
        obtain ⟨t_c, htc, sc⟩ := s_last_case
        rw [Block.nop_len, Nat.add_zero] at schk
        rw [entry_of_pos hl1_pos, exits1_app, Block.retarget_len, Block.nop_len, Nat.add_zero,
          entry_of_pos ha_pos] at s_hl
        rw [entry_of_pos ha_pos, Block.nop_len, Nat.add_zero] at sc
        have hdrop' : stWords ((regs.set r.val tl).drop r.val) = (tl ++ [true]) :: ws_tail := by
          rw [list_set_split regs r.val tl hr_lt, List.drop_append]
          simp [hr_lt.le, stWords, hwr_val.2]
        have henc_wr := stEncodeLeft_stWords_length_le (regs.drop r.val)
        rw [hdrop_eq] at henc_wr
        have hlen_wr : (regs.drop r.val).length ≤ k := by simp [hlen]
        refine ⟨5 + ((stEncodeLeft (wr :: ws_tail)).length + (k - r.val) + 1 + t_c), by omega, M_m + 2, by omega, ?_⟩
        rw [entry_of_pos hbody_pos]
        have hret_ex : (if b then (2 : Fin 3) else 1) =
            (match b :: tl with | [] => 0 | false :: _ => 1 | true :: _ => 2) := by
          cases b <;> rfl
        rw [hret_ex] at sc
        rw [List.tail_cons, hdrop']
        exact execComp schk (execComp s_hl sc)

private theorem stPopLeft_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat}
    {exits : Fin 3 → Nat} (hinst : Installed (stPopLeft k r) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 4 * regsTotalLen regs + 16 * k + 25, ∃ M' ≥ 2,
      Executes (step p) (entry (stPopLeft k r) base exits, stLeftTape regs M R) t
        (exits (match regs[r.val]'(hlen.symm ▸ r.isLt) with
          | [] => 0 | false :: _ => 1 | true :: _ => 2),
         stLeftTape (regs.set r.val (regs[r.val]'(hlen.symm ▸ r.isLt)).tail) M' R) := by
  have hrk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hr_lt : r.val < regs.length := hlen.symm ▸ r.isLt
  obtain ⟨wr, ws_tail, hdrop_eq⟩ : ∃ wr ws_tail, stWords (regs.drop r.val) = wr :: ws_tail := by
    cases h : stWords (regs.drop r.val) with
    | nil => simp [stWords, List.drop_eq_nil_iff] at h; omega
    | cons a as => exact ⟨a, as, rfl⟩
  by_cases hr0 : r.val = 0
  · simp only [stPopLeft, hr0, ↓reduceIte] at hinst ⊢
    obtain ⟨t, ht, M', hM', sb⟩ := stPopLeftBody_exec r hinst regs hlen M hM wr ws_tail hdrop_eq R
    have hrtot_dr : regsTotalLen (regs.drop r.val) ≤ regsTotalLen regs := by simp [hr0]
    have hdrop0 : stWords regs = wr :: ws_tail := by simpa only [hr0, List.drop_zero] using hdrop_eq
    refine ⟨t, by omega, M', hM', ?_⟩
    simp only [stLeftTape, hr0, List.drop_zero, hdrop0] at sb ⊢
    exact sb
  · simp only [stPopLeft, hr0, ↓reduceIte] at hinst ⊢
    rw [entry_seq]
    have hbody_pos : 0 < (stPopLeftBody k r).len := by
      dsimp [stPopLeftBody]; simp only [checkPopHead, programBlock_len]; omega
    have hseq3_pos : 0 < (seq3 (stPopLeftBody k r)
        ((repBlock1 r.val hopRight1).retarget (fun _ => (0 : Fin 3)))
        ((repBlock1 r.val hopRight1).retarget (fun _ => (1 : Fin 3)))
        ((repBlock1 r.val hopRight1).retarget (fun _ => (2 : Fin 3)))).len := by
      rw [seq3_len]; omega
    have h1 := hinst.seq_left (Or.inr hseq3_pos)
    obtain ⟨hb, hr0_inst, hr1_inst, hr2_inst⟩ := Installed.seq3_parts (by decide : 0 < 3) hinst.seq_right
    have htake_len : (stWords (regs.take r.val)).length = r.val := by
      simp [stWords, List.length_take, Nat.min_eq_left (le_of_lt hr_lt)]
    have htake_ne : stWords (regs.take r.val) ≠ [] := by
      have : regs ≠ [] := by intro h; simp [h] at hr_lt
      simp [stWords, List.take_eq_nil_iff, hr0, this]
    have hsplit := stLeftTape_split regs hr_lt M (by omega) R
    simp only [hr0, ↓reduceIte, hdrop_eq] at hsplit
    have h1' : Installed (repBlock1 (stWords (regs.take r.val)).length hopLeft1) p base
        (exits1 (base + (repBlock1 r.val hopLeft1).len)) := by
      rw [htake_len]; rw [entry_of_pos hseq3_pos] at h1; exact h1
    have sl := repHopLeft1_exec (stWords (regs.take r.val)) htake_ne (stWords_ne_nil _)
      (stEncodeLeft (wr :: ws_tail) ++ none :: List.replicate (M - 1) none) R base _ h1'
    rw [htake_len] at sl
    have hM_rep : (none : Symbol) :: List.replicate (M - 1) none = List.replicate M none := by
      rw [← List.replicate_succ, show M - 1 + 1 = M by omega]
    rw [hM_rep] at sl hsplit
    let R_mid := (stEncodeLeft (stWords (regs.take r.val))).reverse ++ none :: R
    let b0 := base + (repBlock1 r.val hopLeft1).len + (stPopLeftBody k r).len
    let ex_mid := exits3
      (entry ((repBlock1 r.val hopRight1).retarget (fun _ => (0 : Fin 3))) b0 exits)
      (entry ((repBlock1 r.val hopRight1).retarget (fun _ => (1 : Fin 3)))
        (b0 + ((repBlock1 r.val hopRight1).retarget (fun _ => (0 : Fin 3))).len) exits)
      (entry ((repBlock1 r.val hopRight1).retarget (fun _ => (2 : Fin 3)))
        (b0 + ((repBlock1 r.val hopRight1).retarget (fun _ => (0 : Fin 3))).len +
          ((repBlock1 r.val hopRight1).retarget (fun _ => (1 : Fin 3))).len) exits)
    have sl' : Executes (step p)
        (entry (repBlock1 r.val hopLeft1) base (exits1 (base + (repBlock1 r.val hopLeft1).len)),
          stLeftTape regs M R)
        ((stEncodeLeft (stWords (regs.take r.val))).length + r.val + 1)
        (base + (repBlock1 r.val hopLeft1).len,
         (stEncodeLeft (wr :: ws_tail) ++ List.replicate M none, none, R_mid)) := by
      simpa only [← hsplit, R_mid, exits1_app] using sl
    obtain ⟨t_b, htb, M', hM', sb⟩ := stPopLeftBody_exec r hb regs hlen M hM wr ws_tail hdrop_eq R_mid
    rw [entry_of_pos hbody_pos] at sb
    let regs' := regs.set r.val (regs[r.val]).tail
    let ex : Fin 3 := match regs[r.val] with | [] => 0 | false :: _ => 1 | true :: _ => 2
    have hlen' : regs'.length = k := by simp [regs', hlen]
    have hr_lt' : r.val < regs'.length := by rw [hlen']; exact r.isLt
    have htake' : regs'.take r.val = regs.take r.val := by
      dsimp only [regs']
      rw [list_set_split regs r.val (regs[r.val]).tail hr_lt,
        List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
    have hdrop_ne' : stWords (regs'.drop r.val) ≠ [] := by
      intro h; simp [stWords, List.drop_eq_nil_iff, hlen'] at h; omega
    have htake_ne' : stWords (regs'.take r.val) ≠ [] := by rw [htake']; exact htake_ne
    have htake_len' : (stWords (regs'.take r.val)).length = r.val := by rw [htake']; exact htake_len
    have hr_pos' : 0 < (repBlock1 r.val hopRight1).len := by
      cases hrv : r.val with
      | zero => exact absurd hrv hr0
      | succ m' => simp [repBlock1, Block.seq_len, hopRight1_len]
    have hr_i : Installed ((repBlock1 r.val hopRight1).retarget (fun _ => ex)) p
        (b0 + match ex.val with
          | 0 => 0 | 1 => (repBlock1 r.val hopRight1).len | _ => 2 * (repBlock1 r.val hopRight1).len) exits := by
      cases hreg : regs[r.val] with
      | nil => simpa [ex, hreg, b0, Block.retarget_len] using hr0_inst
      | cons b tl =>
          cases b
          · simpa [ex, hreg, b0, Block.retarget_len] using hr1_inst
          · simpa [ex, hreg, b0, Block.retarget_len, Nat.two_mul, Nat.add_assoc] using hr2_inst
    have sr := repHopRight1_exec (stWords (regs'.take r.val))
      (stEncodeLeft (stWords (regs'.drop r.val)) ++ none :: List.replicate (M' - 1) none) R
      (b0 + match ex.val with
        | 0 => 0 | 1 => (repBlock1 r.val hopRight1).len | _ => 2 * (repBlock1 r.val hopRight1).len)
      (fun _ => exits ex) (by rw [htake_len']; exact hr_i.retarget) htake_ne'
    rw [htake_len', htake'] at sr
    have hM_rep' : (none : Symbol) :: List.replicate (M' - 1) none = List.replicate M' none := by
      rw [← List.replicate_succ, show M' - 1 + 1 = M' by omega]
    rw [hM_rep'] at sr
    have hst' : stLeftTape regs' M' R =
        (stEncodeLeft (stWords (regs.take r.val)) ++ none ::
          (stEncodeLeft (stWords (regs'.drop r.val)) ++ List.replicate M' none), none, R) := by
      dsimp only [stLeftTape]
      have hr_split : regs' = regs.take r.val ++ regs'.drop r.val := by
        rw [← htake', List.take_append_drop]
      conv_lhs => rw [hr_split]
      have hstw_app : stWords (regs.take r.val ++ regs'.drop r.val) =
          stWords (regs.take r.val) ++ stWords (regs'.drop r.val) :=
        List.map_append
      rw [hstw_app, stEncodeLeft_append_nonempty _ _ (by rw [← htake']; exact htake_ne') hdrop_ne']
      simp only [List.append_assoc, List.cons_append]
    have sr' : Executes (step p)
        (ex_mid ex, (stEncodeLeft (stWords (regs'.drop r.val)) ++ List.replicate M' none, none, R_mid))
        ((stEncodeLeft (stWords (regs.take r.val))).length + r.val + 1)
        (exits ex, stLeftTape regs' M' R) := by
      have hpc : ex_mid ex = entry (repBlock1 r.val hopRight1)
            (b0 + match ex.val with
              | 0 => 0 | 1 => (repBlock1 r.val hopRight1).len | _ => 2 * (repBlock1 r.val hopRight1).len)
            (fun _ => exits ex) := by
        have hr_ret_pos : ∀ f : Fin 1 → Fin 3, 0 < ((repBlock1 r.val hopRight1).retarget f).len := fun f => by
          rw [Block.retarget_len]; exact hr_pos'
        cases hreg : regs[r.val] with
        | nil =>
            simp only [ex_mid, b0, ex, hreg, exits3_zero, entry_of_pos (hr_ret_pos _), entry_of_pos hr_pos',
              Fin.val_zero, Nat.add_zero]
        | cons b tl =>
            cases b
            · simp only [ex_mid, b0, ex, hreg, exits3_one, Block.retarget_len,
                entry_of_pos (hr_ret_pos _), entry_of_pos hr_pos', Fin.val_one]
            · simp only [ex_mid, b0, ex, hreg, exits3_two, Block.retarget_len,
                entry_of_pos (hr_ret_pos _), entry_of_pos hr_pos', Fin.val_two, Nat.two_mul, Nat.add_assoc]
      rw [hpc]
      simpa only [R_mid, ← hst'] using sr
    have htl_le := stEncodeLeft_stWords_length_le (regs.take r.val)
    have htk_len : (regs.take r.val).length ≤ k := by simp [hlen]
    have hrtot_split : regsTotalLen (regs.take r.val) + regsTotalLen (regs.drop r.val) = regsTotalLen regs := by
      rw [← regsTotalLen_append, List.take_append_drop]
    refine ⟨((stEncodeLeft (stWords (regs.take r.val))).length + r.val + 1) +
        (t_b + ((stEncodeLeft (stWords (regs.take r.val))).length + r.val + 1)), by omega, M', hM', ?_⟩
    rw [entry_of_pos hseq3_pos]
    exact execComp sl' (execComp sb sr')

private theorem stPopInput_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat}
    {exits : Fin 3 → Nat} (hinst : Installed (stPopInput k r) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (w : Word) :
    (w = [] → ∃ t ≤ 3 * regsTotalLen regs + 8 * k + 10, ∃ M' ≥ 2,
      Executes (step p) (entry (stPopInput k r) base exits, stLeftTape regs M []) t
        (exits 0, stLeftTape regs M' [])) ∧
    (∀ b w', w = b :: w' →
      ∃ t ≤ 7 * regsTotalLen regs + 16 * k + 30, ∃ M' ≥ 2,
        Executes (step p) (entry (stPopInput k r) base exits, stLeftTape regs M (w.map some)) t
          (exits (if b then 2 else 1),
            stLeftTape (regs.set r.val (b :: regs[r.val]'(hlen.symm ▸ r.isLt))) M' (w'.map some))) := by
  dsimp only [stPopInput] at hinst ⊢
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  obtain ⟨hpk, hd0, hp1, hp2⟩ := Installed.seq3_parts (by decide : 0 < 3) hinst
  have hpk_pos : 0 < peekPopInputBlock.len := by decide
  have hd_pos : 0 < (stDropNonePrefix k).len := by
    dsimp [stDropNonePrefix]; omega
  have hd_ret_pos : 0 < ((stDropNonePrefix k).retarget (fun _ => (0 : Fin 3))).len := by
    rw [Block.retarget_len]; exact hd_pos
  constructor
  · intro hw; subst hw
    have s0 := (peekPopInput_exec hpk (stEncodeLeft (stWords regs) ++ List.replicate M none) []).1 rfl
    rw [entry_of_pos hpk_pos, exits3_zero, entry_of_pos hd_ret_pos] at s0
    obtain ⟨t_d, htd, sd⟩ := stDropNonePrefix_exec hk hd0.retarget regs hlen M (by omega) []
    rw [entry_of_pos hd_pos] at sd
    refine ⟨3 + t_d, by omega, M + 1, by omega, ?_⟩
    rw [entry_seq3 _ _ _ _ hpk_pos]
    simpa only [stLeftTape, List.map_nil] using execComp s0 sd
  · intro b w' hw; subst hw
    have s0 := (peekPopInput_exec hpk (stEncodeLeft (stWords regs) ++ List.replicate M none) (b :: w')).2 b w' rfl
    rw [entry_of_pos hpk_pos] at s0
    have hshift : ∀ (b_base : Nat)
        (hpb : Installed (((stPushLeft k r b).seq (stDropNonePrefix k)).retarget (fun _ => if b then 2 else 1))
        p b_base exits),
        ∃ t ≤ 7 * regsTotalLen regs + 16 * k + 25, ∃ M' ≥ 2,
          Executes (step p)
            (entry (((stPushLeft k r b).seq (stDropNonePrefix k)).retarget (fun _ => if b then 2 else 1)) b_base exits,
              stLeftTape regs M (none :: w'.map some)) t
            (exits (if b then 2 else 1), stLeftTape (regs.set r.val (b :: regs[r.val])) M' (w'.map some)) := by
      intro b_base hpb
      have hpb' := hpb.retarget
      have hsl_pos : 0 < ((stPushLeft k r b).seq (stDropNonePrefix k)).len := by
        simp [Block.seq_len]; omega
      have hpl_pos : 0 < (stPushLeft k r b).len := by
        dsimp only [stPushLeft]
        have : 0 < (shiftLeftInsert b).len := by
          rw [shiftLeftInsert, programBlock_len, shiftLeftInsertProg_len]; omega
        simp [Block.seq_len]; omega
      obtain ⟨t_p, htp, M_p, hMp, sp⟩ := stPushLeft_exec r b (hpb'.seq_left (Or.inr hd_pos)) regs
        hlen M hM (none :: w'.map some)
      rw [entry_of_pos hpl_pos, exits1_app, entry_of_pos hd_pos] at sp
      obtain ⟨t_d, htd, sd⟩ := stDropNonePrefix_exec hk hpb'.seq_right (regs.set r.val (b :: regs[r.val]))
        (by simp [hlen]) M_p (by omega) (w'.map some)
      rw [entry_of_pos hd_pos] at sd
      have hrtot_set := regsTotalLen_set_succ regs r.val b (hlen.symm ▸ r.isLt)
      refine ⟨t_p + t_d, by omega, M_p + 1, by omega, ?_⟩
      rw [entry_of_pos (by simpa only [Block.retarget_len] using hsl_pos)]
      exact execComp sp sd
    cases b
    · obtain ⟨t_s, hts, M', hM', ss⟩ := hshift _ (by simpa only [Bool.false_eq_true, ite_false] using hp1)
      refine ⟨4 + t_s, by omega, M', hM', ?_⟩
      rw [entry_seq3 _ _ _ _ hpk_pos]
      simpa only [exits3_one, Bool.false_eq_true, ite_false, stLeftTape] using execComp s0 ss
    · obtain ⟨t_s, hts, M', hM', ss⟩ := hshift _ (by simpa only [ite_true] using hp2)
      refine ⟨4 + t_s, by omega, M', hM', ?_⟩
      rw [entry_seq3 _ _ _ _ hpk_pos]
      simpa only [exits3_two, ite_true, stLeftTape] using execComp s0 ss

/-! ### Piece C: `stPushRight`, `stInitLeftRegs`, and Structured `LStackBlock` ISA -/

private def shiftWordLeftCoreProg : Program :=
  [[(1, 2), (1, 2), (1, 2)],
   [(7, 1), (2, 3), (3, 3)],
   [(4, 1), (4, 1), (4, 1)],
   [(5, 1), (5, 1), (5, 1)],
   [(6, 4), (6, 4), (6, 4)],
   [(6, 5), (6, 5), (6, 5)],
   [(0, 2), (0, 2), (0, 2)]]

private def shiftWordLeftCore : Block 1 := programBlock 1 shiftWordLeftCoreProg

private theorem shiftWordLeftCore_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed shiftWordLeftCore p base exits) :
    ∀ (w : Word) (L_acc R_rest : List Symbol),
      Executes (step p) (entry shiftWordLeftCore base exits,
        (L_acc, none, w.reverse.map some ++ none :: R_rest)) (5 * w.length + 3)
        (exits 0, (w.map some ++ L_acc, none, none :: R_rest)) := by
  intro w
  dsimp only [shiftWordLeftCore] at hinst ⊢
  rw [entry_of_pos (by decide : 0 < (programBlock 1 shiftWordLeftCoreProg).len)]
  induction w using List.reverseRecOn with
  | nil =>
      intro L_acc R_rest
      have s0 := programBlock_step hinst (by decide : 0 < 7) (by decide : 1 < 8)
        (by decide : BinaryMachine.lookup shiftWordLeftCoreProg 0 none = some (1, 2))
        (rfl : action 2 (L_acc, none, none :: R_rest) = some (none :: L_acc, none, R_rest))
      have s1 := programBlock_step hinst (by decide : 1 < 7) (by decide : 7 < 8)
        (by decide : BinaryMachine.lookup shiftWordLeftCoreProg 1 none = some (7, 1))
        (rfl : action 1 (none :: L_acc, none, R_rest) = some (L_acc, none, none :: R_rest))
      simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.map_nil, List.nil_append,
        List.reverse_nil, left, List.head?_cons, Option.getD_some, List.tail_cons,
        Nat.add_zero] using execComp s0 (execComp s1 (programBlock_exit hinst 0 (L_acc, none, none :: R_rest)))
  | append_singleton ws b ih =>
      intro L_acc R_rest
      simp only [List.reverse_append, List.reverse_singleton, List.map_cons, List.cons_append]
      have s0 := programBlock_step hinst (by decide : 0 < 7) (by decide : 1 < 8)
        (by decide : BinaryMachine.lookup shiftWordLeftCoreProg 0 none = some (1, 2))
        (rfl : action 2 (L_acc, none, some b :: (ws.reverse.map some ++ none :: R_rest)) =
          some (none :: L_acc, some b, ws.reverse.map some ++ none :: R_rest))
      have h1 : BinaryMachine.lookup shiftWordLeftCoreProg 1 (some b) =
          some (if b then 3 else 2, 3) := by cases b <;> decide
      have s1 := programBlock_step hinst (by decide : 1 < 7)
        (by cases b <;> decide : (if b then 3 else 2) < 8) h1
        (rfl : action 3 (none :: L_acc, some b, ws.reverse.map some ++ none :: R_rest) =
          some (none :: L_acc, none, ws.reverse.map some ++ none :: R_rest))
      have h2 : BinaryMachine.lookup shiftWordLeftCoreProg (if b then 3 else 2) none =
          some (if b then 5 else 4, 1) := by cases b <;> decide
      have s2 := programBlock_step hinst (by cases b <;> decide : (if b then 3 else 2) < 7)
        (by cases b <;> decide : (if b then 5 else 4) < 8) h2
        (rfl : action 1 (none :: L_acc, none, ws.reverse.map some ++ none :: R_rest) =
          some (L_acc, none, none :: (ws.reverse.map some ++ none :: R_rest)))
      have h4 : BinaryMachine.lookup shiftWordLeftCoreProg (if b then 5 else 4) none =
          some (6, if b then 5 else 4) := by cases b <;> decide
      have s4 := programBlock_step hinst (by cases b <;> decide : (if b then 5 else 4) < 7)
        (by decide : 6 < 8) h4
        (by cases b <;> rfl : action (if b then 5 else 4)
          (L_acc, none, none :: (ws.reverse.map some ++ none :: R_rest)) =
          some (L_acc, some b, none :: (ws.reverse.map some ++ none :: R_rest)))
      have s6 := programBlock_step hinst (by decide : 6 < 7) (by decide : 0 < 8)
        (by cases b <;> decide : BinaryMachine.lookup shiftWordLeftCoreProg 6 (some b) = some (0, 2))
        (rfl : action 2 (L_acc, some b, none :: (ws.reverse.map some ++ none :: R_rest)) =
          some (some b :: L_acc, none, ws.reverse.map some ++ none :: R_rest))
      have hrec := ih (some b :: L_acc) R_rest
      have htm : 1 + (1 + (1 + (1 + (1 + (5 * ws.length + 3))))) = 5 * (ws ++ [b]).length + 3 := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [← htm]
      simpa only [Nat.add_zero, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using
        execComp s0 (execComp s1 (execComp s2 (execComp s4 (execComp s6 hrec))))

private def repShiftWordLeftBlock : Nat → Block 1
  | 0 => shiftWordLeftCore
  | m + 1 => shiftWordLeftCore.seq ((Block.atom 2).seq (repShiftWordLeftBlock m))

private theorem repShiftWordLeftBlock_pos (m : Nat) : 0 < (repShiftWordLeftBlock m).len := by
  cases m with
  | zero => decide
  | succ m' => simp [repShiftWordLeftBlock, Block.seq_len]

private theorem repShiftWordLeftBlock_exec {p : Program} :
    ∀ (ws : List Word) (_hne : ws ≠ []) (L_acc R_rest : List Symbol) (base : Nat) (exits : Fin 1 → Nat),
      Installed (repShiftWordLeftBlock (ws.length - 1)) p base exits →
      ∃ t ≤ 5 * (stEncodeLeft ws).length + 3 * ws.length + 1,
        Executes (step p)
          (entry (repShiftWordLeftBlock (ws.length - 1)) base exits,
            (L_acc, none, (stEncodeLeft ws).reverse ++ none :: R_rest)) t
          (exits 0, (stEncodeLeft ws ++ L_acc, none, none :: R_rest)) := by
  intro ws
  induction ws using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton ws w ih =>
      intro _ L_acc R_rest base exits hinst
      cases ws with
      | nil =>
          simp only [List.nil_append, List.length_singleton, Nat.sub_self, repShiftWordLeftBlock,
            stEncodeLeft] at hinst ⊢
          rw [← List.map_reverse]
          exact ⟨5 * w.length + 3, by simp only [List.length_map]; omega,
            shiftWordLeftCore_exec hinst w L_acc R_rest⟩
      | cons w₀ ws₀ =>
          have hne' : w₀ :: ws₀ ≠ [] := by simp
          have hlen_sub : ((w₀ :: ws₀) ++ [w]).length - 1 = (w₀ :: ws₀).length - 1 + 1 := by
            simp [List.length_append]
          rw [hlen_sub] at hinst ⊢
          dsimp only [repShiftWordLeftBlock] at hinst ⊢
          rw [entry_seq, entry_of_pos (by decide : 0 < shiftWordLeftCore.len)]
          have hsh_pos : 0 < ((Block.atom 2).seq (repShiftWordLeftBlock ((w₀ :: ws₀).length - 1))).len := by
            rw [Block.seq_len, Block.atom_len]; omega
          have h1 := hinst.seq_left (Or.inr hsh_pos)
          have h2 := hinst.seq_right.seq_left (Or.inr (repShiftWordLeftBlock_pos _))
          have h3 := hinst.seq_right.seq_right
          rw [stEncodeLeft_concat (w₀ :: ws₀) w hne']
          simp only [List.reverse_append, List.reverse_cons, List.nil_append,
            List.append_assoc, List.cons_append, ← List.map_reverse]
          have s1 := shiftWordLeftCore_exec h1 w L_acc ((stEncodeLeft (w₀ :: ws₀)).reverse ++ none :: R_rest)
          rw [entry_of_pos (by decide : 0 < shiftWordLeftCore.len), exits1_app, entry_of_pos hsh_pos] at s1
          have s2 := Block.atom_exec h2
            (rfl : action 2 (w.map some ++ L_acc, none, none :: (stEncodeLeft (w₀ :: ws₀)).reverse ++ none :: R_rest) =
              some (none :: (w.map some ++ L_acc), none, (stEncodeLeft (w₀ :: ws₀)).reverse ++ none :: R_rest))
          rw [exits1_app] at s2
          obtain ⟨t3, ht3, s3⟩ := ih hne' (none :: (w.map some ++ L_acc)) R_rest
            (base + shiftWordLeftCore.len + (Block.atom 2).len) exits h3
          refine ⟨(5 * w.length + 3) + (1 + t3), ?_, ?_⟩
          · simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at ht3 ⊢
            omega
          · simpa only [← List.map_reverse, List.append_assoc, List.cons_append] using execComp s1 (execComp s2 s3)

private def padLeft2Prog : Program :=
  [[(1, 1), (1, 1), (1, 1)],
   [(2, 1), (2, 1), (2, 1)],
   [(3, 2), (3, 2), (3, 2)],
   [(4, 2), (4, 2), (4, 2)]]

private def padLeft2 : Block 1 := programBlock 1 padLeft2Prog

private theorem padLeft2_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed padLeft2 p base exits) (d : Nat) (R_acc : List Symbol) :
    Executes (step p) (entry padLeft2 base exits, (List.replicate d none, none, R_acc)) 5
      (exits 0, (List.replicate ((d - 2) + 2) none, none, R_acc)) := by
  dsimp only [padLeft2] at hinst ⊢
  rw [entry_of_pos (by decide : 0 < (programBlock 1 padLeft2Prog).len)]
  have s0 := programBlock_step hinst (by decide : 0 < 4) (by decide : 1 < 5)
    (by decide : BinaryMachine.lookup padLeft2Prog 0 none = some (1, 1))
    (by cases d <;> rfl : action 1 (List.replicate d none, none, R_acc) =
      some (List.replicate (d - 1) none, none, none :: R_acc))
  have s1 := programBlock_step hinst (by decide : 1 < 4) (by decide : 2 < 5)
    (by decide : BinaryMachine.lookup padLeft2Prog 1 none = some (2, 1))
    (by cases d with | zero => rfl | succ d' => cases d' <;> rfl :
      action 1 (List.replicate (d - 1) none, none, none :: R_acc) =
      some (List.replicate (d - 2) none, none, none :: none :: R_acc))
  have s2 := programBlock_step hinst (by decide : 2 < 4) (by decide : 3 < 5)
    (by decide : BinaryMachine.lookup padLeft2Prog 2 none = some (3, 2))
    (rfl : action 2 (List.replicate (d - 2) none, none, none :: none :: R_acc) =
      some (none :: List.replicate (d - 2) none, none, none :: R_acc))
  have s3 := programBlock_step hinst (by decide : 3 < 4) (by decide : 4 < 5)
    (by decide : BinaryMachine.lookup padLeft2Prog 3 none = some (4, 2))
    (rfl : action 2 (none :: List.replicate (d - 2) none, none, none :: R_acc) =
      some (none :: none :: List.replicate (d - 2) none, none, R_acc))
  rw [show (d - 2) + 2 = (d - 2 + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
  exact execComp s0 (execComp s1 (execComp s2 (execComp s3 (programBlock_exit hinst 0 _))))

private def writeRightBitProg (b : Bool) : Program :=
  [[(1, 2), (1, 2), (1, 2)],
   [(2, if b then 5 else 4), (2, if b then 5 else 4), (2, if b then 5 else 4)],
   [(3, 1), (3, 1), (3, 1)]]

private def writeRightBitBlock (b : Bool) : Block 1 := programBlock 1 (writeRightBitProg b)

private theorem writeRightBitBlock_len (b : Bool) : (writeRightBitBlock b).len = 4 := by
  cases b <;> decide

private theorem writeRightBitBlock_exec (b : Bool) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (writeRightBitBlock b) p base exits) (L R : List Symbol) :
    Executes (step p) (entry (writeRightBitBlock b) base exits, (L, none, none :: R)) 4
      (exits 0, (L, none, some b :: R)) := by
  dsimp only [writeRightBitBlock] at hinst ⊢
  rw [entry_of_pos (by cases b <;> decide : 0 < (programBlock 1 (writeRightBitProg b)).len)]
  have s0 := programBlock_step hinst (by cases b <;> decide : 0 < (writeRightBitProg b).length)
    (by cases b <;> decide : 1 < (writeRightBitProg b).length + 1)
    (by cases b <;> decide : BinaryMachine.lookup (writeRightBitProg b) 0 none = some (1, 2))
    (rfl : action 2 (L, none, none :: R) = some (none :: L, none, R))
  have s1 := programBlock_step hinst (by cases b <;> decide : 1 < (writeRightBitProg b).length)
    (by cases b <;> decide : 2 < (writeRightBitProg b).length + 1)
    (by cases b <;> decide : BinaryMachine.lookup (writeRightBitProg b) 1 none = some (2, if b then 5 else 4))
    (by cases b <;> rfl : action (if b then 5 else 4) (none :: L, none, R) = some (none :: L, some b, R))
  have s2 := programBlock_step hinst (by cases b <;> decide : 2 < (writeRightBitProg b).length)
    (by cases b <;> decide : 3 < (writeRightBitProg b).length + 1)
    (by cases b <;> decide : BinaryMachine.lookup (writeRightBitProg b) 2 (some b) = some (3, 1))
    (rfl : action 1 (none :: L, some b, R) = some (L, none, some b :: R))
  exact execComp s0 (execComp s1 (execComp s2 (programBlock_exit hinst 0 _)))

private def stPushRight (k : Nat) (b : Bool) : Block 1 :=
  match k with
  | 0 => (Block.atom 1).seq (padLeft2.seq (writeRightBitBlock b))
  | k' + 1 => (repBlock1 (k' + 1) hopLeft1).seq
      (padLeft2.seq ((repShiftWordLeftBlock k').seq (writeRightBitBlock b)))

private theorem stPushRight_pos (k : Nat) (b : Bool) : 0 < (stPushRight k b).len := by
  cases k with
  | zero => simp [stPushRight, Block.seq_len, Block.atom_len]
  | succ k' =>
      have : 0 < padLeft2.len := by decide
      simp only [stPushRight, Block.seq_len]
      omega

private theorem stPushRight_exec {k : Nat} (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (stPushRight k b) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 7 * regsTotalLen regs + 16 * k + 15, ∃ M' ≥ 2,
      Executes (step p) (entry (stPushRight k b) base exits, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' (some b :: R)) := by
  cases k with
  | zero =>
      obtain ⟨rfl⟩ : regs = [] := List.length_eq_zero_iff.mp hlen
      dsimp only [stPushRight] at hinst ⊢
      rw [entry_seq, entry_of_pos (by decide : 0 < (Block.atom 1).len)]
      have hpw_pos : 0 < (padLeft2.seq (writeRightBitBlock b)).len := by
        rw [Block.seq_len, writeRightBitBlock_len]; omega
      have h1 := hinst.seq_left (Or.inr hpw_pos)
      have h2 := hinst.seq_right.seq_left (Or.inr (by rw [writeRightBitBlock_len]; omega))
      have h3 := hinst.seq_right.seq_right
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have s1 := Block.atom_exec h1
        (rfl : action 1 (none :: List.replicate M' none, none, R) =
          some (List.replicate M' none, none, none :: R))
      rw [exits1_app, entry_seq, entry_of_pos (by decide : 0 < padLeft2.len)] at s1
      have s2 := padLeft2_exec h2 M' (none :: R)
      rw [entry_of_pos (by decide : 0 < padLeft2.len), exits1_app] at s2
      have s3 := writeRightBitBlock_exec b h3 (List.replicate ((M' - 2) + 2) none) R
      refine ⟨1 + (5 + 4), by omega, (M' - 2) + 2, by omega, ?_⟩
      simpa only [stLeftTape, stWords, List.map_nil, stEncodeLeft, List.nil_append,
        List.replicate_succ] using execComp s1 (execComp s2 s3)
  | succ k' =>
      dsimp only [stPushRight] at hinst ⊢
      have hrk_pos : 0 < (repBlock1 (k' + 1) hopLeft1).len := by
        simp [repBlock1, Block.seq_len, hopLeft1_len]
      have hwr_pos : 0 < ((repShiftWordLeftBlock k').seq (writeRightBitBlock b)).len := by
        rw [Block.seq_len, writeRightBitBlock_len]; omega
      have hmid_pos : 0 < (padLeft2.seq ((repShiftWordLeftBlock k').seq (writeRightBitBlock b))).len := by
        rw [Block.seq_len]; omega
      rw [entry_seq, entry_of_pos hrk_pos]
      have h1 := hinst.seq_left (Or.inl Nat.zero_lt_one)
      have h2 := hinst.seq_right.seq_left (Or.inl Nat.zero_lt_one)
      have h3 := hinst.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
      have h4 := hinst.seq_right.seq_right.seq_right
      have hne : stWords regs ≠ [] := by
        rcases regs with _ | ⟨_, _⟩
        · simp at hlen
        · simp [stWords]
      have hst_len : (stWords regs).length = k' + 1 := by simp [stWords, hlen]
      obtain ⟨M₁, rfl⟩ : ∃ M₁, M = M₁ + 1 := ⟨M - 1, by omega⟩
      have s1 := repHopLeft1_exec (stWords regs) hne (stWords_ne_nil _)
        (List.replicate M₁ none) R base _ (by simpa only [hst_len] using h1)
      rw [hst_len, entry_of_pos hrk_pos, exits1_app, entry_seq, entry_of_pos (by decide : 0 < padLeft2.len)] at s1
      have s2 := padLeft2_exec h2 M₁ ((stEncodeLeft (stWords regs)).reverse ++ none :: R)
      rw [entry_of_pos (by decide : 0 < padLeft2.len), exits1_app, entry_seq,
        entry_of_pos (repShiftWordLeftBlock_pos k')] at s2
      obtain ⟨t3, ht3, s3⟩ := repShiftWordLeftBlock_exec (stWords regs) hne
        (List.replicate ((M₁ - 2) + 2) none) R _ _ (by simpa only [hst_len, Nat.add_sub_cancel] using h3)
      rw [hst_len, Nat.add_sub_cancel, entry_of_pos (repShiftWordLeftBlock_pos k'), exits1_app] at s3
      have s4 := writeRightBitBlock_exec b h4 (stEncodeLeft (stWords regs) ++ List.replicate ((M₁ - 2) + 2) none) R
      have henc := stEncodeLeft_stWords_length_le regs
      rw [hlen] at henc
      refine ⟨((stEncodeLeft (stWords regs)).length + (k' + 1) + 1) + (5 + (t3 + 4)), by omega,
        (M₁ - 2) + 2, by omega, ?_⟩
      simp only [stLeftTape]
      rw [show List.replicate (M₁ + 1) (none : Symbol) = none :: List.replicate M₁ none from rfl]
      exact execComp s1 (execComp s2 (execComp s3 s4))

private def stInitFill : Nat → Block 1
  | 0 => Block.nop
  | 1 => (Block.atom 5).seq (Block.atom 2)
  | m + 2 => (Block.atom 5).seq ((Block.atom 2).seq ((Block.atom 2).seq (stInitFill (m + 1))))
private theorem stInitFill_exec {p : Program} :
    ∀ (k : Nat) (L_acc R : List Symbol) (base : Nat) (exits : Fin 1 → Nat),
      Installed (stInitFill k) p base exits →
      Executes (step p)
        (entry (stInitFill k) base exits, (L_acc, none, List.replicate (if k = 0 then 0 else 2 * k - 1) none ++ R))
        (if k = 0 then 0 else 3 * k - 1)
        (exits 0, (stEncodeLeft (stWords (List.replicate k [])) ++ L_acc, none, R)) := by
  intro k
  induction k with
  | zero =>
      intro L_acc R base exits _
      simp only [stInitFill, ↓reduceIte, entry_nop, List.replicate_zero, List.nil_append,
        stWords, List.map_nil, stEncodeLeft]
      exact Executes.refl _
  | succ k' ih =>
      intro L_acc R base exits hinst
      cases k' with
      | zero =>
          simp only [stInitFill, stWords, List.replicate_succ, List.replicate_zero, List.map_cons,
            List.map_nil, List.nil_append, List.singleton_append, stEncodeLeft, Nat.add_eq_zero_iff,
            Nat.one_ne_zero, and_false, ↓reduceIte] at hinst ⊢
          rw [entry_seq, entry_of_pos (by decide : 0 < (Block.atom 5).len)]
          have s1 := Block.atom_exec (hinst.seq_left (Or.inl Nat.zero_lt_one))
            (rfl : action 5 (L_acc, none, none :: R) = some (L_acc, some true, none :: R))
          have s2 := Block.atom_exec hinst.seq_right
            (rfl : action 2 (L_acc, some true, none :: R) = some (some true :: L_acc, none, R))
          rw [exits1_app] at s1
          exact execComp s1 s2
      | succ m =>
          dsimp only [stInitFill] at hinst ⊢
          rw [entry_seq, entry_of_pos (by decide : 0 < (Block.atom 5).len)]
          have h1 := hinst.seq_left (Or.inl Nat.zero_lt_one)
          have h2 := hinst.seq_right.seq_left (Or.inl Nat.zero_lt_one)
          have h3 := hinst.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
          have h4 := hinst.seq_right.seq_right.seq_right
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
          rw [show 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 by omega,
            List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
          have s1 := Block.atom_exec h1
            (rfl : action 5 (L_acc, none, none :: none :: (List.replicate (2 * (m + 1) - 1) none ++ R)) =
              some (L_acc, some true, none :: none :: (List.replicate (2 * (m + 1) - 1) none ++ R)))
          have s2 := Block.atom_exec h2
            (rfl : action 2 (L_acc, some true, none :: none :: (List.replicate (2 * (m + 1) - 1) none ++ R)) =
              some (some true :: L_acc, none, none :: (List.replicate (2 * (m + 1) - 1) none ++ R)))
          have s3 := Block.atom_exec h3
            (rfl : action 2 (some true :: L_acc, none, none :: (List.replicate (2 * (m + 1) - 1) none ++ R)) =
              some (none :: some true :: L_acc, none, List.replicate (2 * (m + 1) - 1) none ++ R))
          rw [exits1_app, entry_seq, entry_of_pos (by decide : 0 < (Block.atom 2).len)] at s1
          rw [exits1_app, entry_seq, entry_of_pos (by decide : 0 < (Block.atom 2).len)] at s2
          rw [exits1_app] at s3
          have s4 := ih (none :: some true :: L_acc) R _ _ h4
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at s4
          have htm : 1 + (1 + (1 + (3 * (m + 1) - 1))) = 3 * (m + 1 + 1) - 1 := by omega
          have henc_st : stEncodeLeft (stWords (List.replicate (m + 2) [])) =
              stEncodeLeft (stWords (List.replicate (m + 1) [])) ++ [none, some true] := by
            clear! L_acc R base exits p htm
            induction m with
            | zero => rfl
            | succ j ihj =>
                change some true :: none :: stEncodeLeft (stWords (List.replicate (j + 2) [])) =
                  (some true :: none :: stEncodeLeft (stWords (List.replicate (j + 1) []))) ++ [none, some true]
                rw [ihj]; rfl
          rw [← htm, show m + 1 + 1 = m + 2 by rfl, henc_st]
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            execComp s1 (execComp s2 (execComp s3 s4))

/-- Initializes an empty `k`-register left-stack tape `stLeftTape (replicate k []) 2 R` from
an untouched blank left tape `([], none, R)` in `O(k)` transitions without modifying `R`. -/
def stInitLeftRegs (k : Nat) : Block 1 :=
  (repBlock1 (if k = 0 then 2 else 2 * k + 1) (Block.atom 1)).seq
    ((Block.atom 2).seq ((Block.atom 2).seq (stInitFill k)))

/-- `stInitLeftRegs k` has strictly positive length for every `k`. -/
theorem stInitLeftRegs_pos (k : Nat) : 0 < (stInitLeftRegs k).len := by
  dsimp only [stInitLeftRegs]
  have : 0 < ((Block.atom 2).seq ((Block.atom 2).seq (stInitFill k))).len := by
    simp [Block.seq_len, Block.atom_len]
  rw [Block.seq_len]; omega

/-- Executing `stInitLeftRegs k` from `([], none, R)` reaches `stLeftTape (replicate k []) 2 R`
in at most `5 * k + 6` transitions. -/
theorem stInitLeftRegs_exec (k : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (stInitLeftRegs k) p base exits) (R : List Symbol) :
    ∃ t ≤ 5 * k + 6, Executes (step p) (entry (stInitLeftRegs k) base exits, ([], none, R)) t
      (exits 0, stLeftTape (List.replicate k []) 2 R) := by
  dsimp only [stInitLeftRegs] at hinst ⊢
  let d := if k = 0 then 2 else 2 * k + 1
  have hd_pos : 0 < (repBlock1 d (Block.atom 1)).len := by
    cases hd : d with
    | zero => dsimp [d] at hd; split at hd <;> omega
    | succ d' => simp [repBlock1, Block.seq_len, Block.atom_len]
  have hr_pos : 0 < ((Block.atom 2).seq ((Block.atom 2).seq (stInitFill k))).len := by
    simp [Block.seq_len, Block.atom_len]
  have hr2_pos : 0 < ((Block.atom 2).seq (stInitFill k)).len := by
    simp [Block.seq_len, Block.atom_len]
  rw [entry_seq, entry_of_pos hd_pos]
  have h1 := hinst.seq_left (Or.inr hr_pos)
  have h2 := hinst.seq_right.seq_left (Or.inr hr2_pos)
  have h3 := hinst.seq_right.seq_right.seq_left (Or.inl (by decide : 0 < (Block.atom 2).len))
  have h4 := hinst.seq_right.seq_right.seq_right
  have inv_step : ∀ (i : Nat) (b : Nat) (ex : Fin 1 → Nat) (t : TapeData),
      Installed (Block.atom 1) p b ex →
      (i + 1 ≤ d ∧ t = ([], none, List.replicate (d - (i + 1)) none ++ R)) →
      ∃ t', Executes (step p) (entry (Block.atom 1) b ex, t) 1 (ex 0, t') ∧
        (i ≤ d ∧ t' = ([], none, List.replicate (d - i) none ++ R)) := by
    rintro i b ex t hbi ⟨hi_le, rfl⟩
    refine ⟨([], none, none :: List.replicate (d - (i + 1)) none ++ R), ?_, by omega, ?_⟩
    · exact Block.atom_exec hbi (rfl : action 1 ([], none, List.replicate (d - (i + 1)) none ++ R) =
        some ([], none, none :: List.replicate (d - (i + 1)) none ++ R))
    · rw [show d - i = (d - (i + 1)) + 1 by omega, List.replicate_succ, List.cons_append]
  obtain ⟨t_mid, s1, _, hmid⟩ := repBlock1_exec d h1
    (fun rem t => rem ≤ d ∧ t = ([], none, List.replicate (d - rem) none ++ R)) 1
    inv_step ([], none, R) ⟨Nat.le_refl _, by simp⟩
  rw [Nat.sub_zero] at hmid
  rw [exits1_app, entry_seq, entry_of_pos (by decide : 0 < (Block.atom 2).len)] at s1
  rw [hmid] at s1
  have hd_ge2 : 2 ≤ d := by dsimp [d]; split <;> omega
  have hrep_d : List.replicate d (none : Symbol) = none :: none :: List.replicate (d - 2) none := by
    conv_lhs => rw [show d = (d - 2) + 1 + 1 by omega]; rw [List.replicate_succ, List.replicate_succ]
  rw [hrep_d] at s1
  have s2 := Block.atom_exec h2
    (rfl : action 2 ([], none, none :: (none :: (List.replicate (d - 2) none ++ R))) =
      some ([none], none, none :: (List.replicate (d - 2) none ++ R)))
  have s3 := Block.atom_exec h3
    (rfl : action 2 ([none], none, none :: (List.replicate (d - 2) none ++ R)) =
      some ([none, none], none, List.replicate (d - 2) none ++ R))
  rw [exits1_app, entry_seq, entry_of_pos (by decide : 0 < (Block.atom 2).len)] at s2
  rw [exits1_app] at s3
  dsimp only [right] at s2 s3
  simp only [List.head?_cons, List.tail_cons, Option.getD_some] at s2 s3
  have s4 := stInitFill_exec k [none, none] R
    (base + (repBlock1 d (Block.atom 1)).len + (Block.atom 2).len + (Block.atom 2).len) exits h4
  have hrem_eq : d - 2 = if k = 0 then 0 else 2 * k - 1 := by
    dsimp [d]; split <;> omega
  rw [← hrem_eq] at s4
  refine ⟨d * 1 + (1 + (1 + (if k = 0 then 0 else 3 * k - 1))), ?_, ?_⟩
  · dsimp [d]; split <;> omega
  · rw [entry_of_pos hd_pos] at s1
    simpa only [d, stLeftTape, List.replicate_succ, List.replicate_zero, List.append_assoc,
      List.cons_append] using execComp s1 (execComp s2 (execComp s3 s4))

/-- Structured multi-stack machine with `k` binary-word registers stored left of the tape head
and a right-hand symbol/word stream `R`. Every block has strictly positive row length and
preserves the `M ≥ 2` blank guard invariant on the far left of the stack tape.
Constructors cover stack push/pop (`push`, `pop`), right-tape streaming (`popInput`, `pushRight`),
control routing (`jump`, `retarget`), sequential/3-way composition (`seq`, `seq3`), and loops (`loop`). -/
inductive LStackBlock (k : Nat) : Nat → Type
  -- Pushes bit `b` onto stack register `r` (exit `0`), leaving the right tape `R` unchanged.
  | push (r : Fin k) (b : Bool) : LStackBlock k 1
  -- Pops stack register `r`, branching to `0` if empty, `1` if head is `false`, `2` if `true`.
  | pop (r : Fin k) : LStackBlock k 3
  -- Reads one input symbol from the right tape `w.map some`, branching to `0` if empty or
  -- pushing the bit onto register `r` and branching to `1` (`false`) or `2` (`true`).
  | popInput (r : Fin k) : LStackBlock k 3
  -- Prepends `some b` onto the right tape `R` (`R ↦ some b :: R`), preserving all registers.
  | pushRight (b : Bool) : LStackBlock k 1
  -- One-step unconditional jump to exit `i : Fin m`.
  | jump {m : Nat} (i : Fin m) : LStackBlock k m
  -- Remaps exit labels via `f : Fin n → Fin m`.
  | retarget {n m : Nat} (B : LStackBlock k n) (f : Fin n → Fin m) : LStackBlock k m
  -- Sequential composition chaining exit `0` of `B` into `C`.
  | seq {m : Nat} (B : LStackBlock k 1) (C : LStackBlock k m) : LStackBlock k m
  -- 3-way continuation dispatch chaining the 3 exits of `B` into `C₀`, `C₁`, `C₂`.
  | seq3 {m : Nat} (B : LStackBlock k 3) (C₀ C₁ C₂ : LStackBlock k m) : LStackBlock k m
  -- Feedback loop wrapping a 2-exit body (`0 ↦ iterate`, `1 ↦ exit 0`).
  | loop (B : LStackBlock k 2) : LStackBlock k 1

/-- Compiles an `LStackBlock k m` into a relocatable `BinaryBlock.Block m`. -/
def compileLStackBlock {k m : Nat} : LStackBlock k m → Block m
  | .push r b => stPushLeft k r b
  | .pop r => stPopLeft k r
  | .popInput r => stPopInput k r
  | .pushRight b => stPushRight k b
  | .jump i => jumpExit i
  | .retarget B f => (compileLStackBlock B).retarget f
  | .seq B C => (compileLStackBlock B).seq (compileLStackBlock C)
  | .seq3 B C₀ C₁ C₂ => seq3 (compileLStackBlock B) (compileLStackBlock C₀)
      (compileLStackBlock C₁) (compileLStackBlock C₂)
  | .loop B => Block.loop (compileLStackBlock B)

/-- Every compiled `LStackBlock` has strictly positive length, avoiding zero-length retarget traps. -/
theorem compileLStackBlock_pos {k m : Nat} (B : LStackBlock k m) :
    0 < (compileLStackBlock B).len := by
  induction B with
  | push r b =>
      dsimp only [compileLStackBlock, stPushLeft]
      have : 0 < (shiftLeftInsert b).len := by
        rw [shiftLeftInsert, programBlock_len, shiftLeftInsertProg_len]; omega
      rw [Block.seq_len, Block.seq_len]; omega
  | pop r =>
      dsimp only [compileLStackBlock, stPopLeft]
      split
      · dsimp [stPopLeftBody]; simp [checkPopHead, programBlock_len]
      · simp only [Block.seq_len, seq3_len]; dsimp [stPopLeftBody]
        simp [checkPopHead, programBlock_len]
  | popInput r =>
      dsimp only [compileLStackBlock, stPopInput]
      rw [seq3_len]
      have : 0 < peekPopInputBlock.len := by decide
      omega
  | pushRight b => exact stPushRight_pos k b
  | jump i => exact Nat.zero_lt_one
  | retarget B f ih => rw [compileLStackBlock, Block.retarget_len]; exact ih
  | seq B C ihB ihC => rw [compileLStackBlock, Block.seq_len]; omega
  | seq3 B C₀ C₁ C₂ ihB _ _ _ => rw [compileLStackBlock, seq3_len]; omega
  | loop B ih => exact ih

/-- Atomic execution theorem for `LStackBlock.push`. -/
theorem lstack_push_exec {k : Nat} (r : Fin k) (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (.push r b)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 5 * regsTotalLen regs + 10 * k + 15, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val (b :: regs[r.val]'(hlen.symm ▸ r.isLt))) M' R) := by
  dsimp only [compileLStackBlock] at hinst
  rw [← entry_of_pos (compileLStackBlock_pos (.push r b)) base exits]
  obtain ⟨t, ht, M', hM', s⟩ := stPushLeft_exec r b hinst regs hlen M hM R
  exact ⟨t, by omega, M', hM', s⟩

/-- Atomic execution theorem for `LStackBlock.pop`. -/
theorem lstack_pop_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat}
    {exits : Fin 3 → Nat} (hinst : Installed (compileLStackBlock (.pop r)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 4 * regsTotalLen regs + 16 * k + 25, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits (match regs[r.val]'(hlen.symm ▸ r.isLt) with
          | [] => 0 | false :: _ => 1 | true :: _ => 2),
         stLeftTape (regs.set r.val (regs[r.val]'(hlen.symm ▸ r.isLt)).tail) M' R) := by
  dsimp only [compileLStackBlock] at hinst
  rw [← entry_of_pos (compileLStackBlock_pos (.pop r)) base exits]
  exact stPopLeft_exec r hinst regs hlen M hM R

/-- Atomic execution theorem for `LStackBlock.popInput`. -/
theorem lstack_popInput_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat}
    {exits : Fin 3 → Nat} (hinst : Installed (compileLStackBlock (.popInput r)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (w : Word) :
    (w = [] → ∃ t ≤ 3 * regsTotalLen regs + 8 * k + 10, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M []) t
        (exits 0, stLeftTape regs M' [])) ∧
    (∀ b w', w = b :: w' →
      ∃ t ≤ 7 * regsTotalLen regs + 16 * k + 30, ∃ M' ≥ 2,
        Executes (step p) (base, stLeftTape regs M (w.map some)) t
          (exits (if b then 2 else 1),
            stLeftTape (regs.set r.val (b :: regs[r.val]'(hlen.symm ▸ r.isLt))) M' (w'.map some))) := by
  dsimp only [compileLStackBlock] at hinst
  rw [← entry_of_pos (compileLStackBlock_pos (.popInput r)) base exits]
  exact stPopInput_exec r hinst regs hlen M hM w

/-- Atomic execution theorem for `LStackBlock.pushRight`. -/
theorem lstack_pushRight_exec {k : Nat} (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (.pushRight b : LStackBlock k 1)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 7 * regsTotalLen regs + 16 * k + 15, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' (some b :: R)) := by
  dsimp only [compileLStackBlock] at hinst
  rw [← entry_of_pos (compileLStackBlock_pos (.pushRight b : LStackBlock k 1)) base exits]
  exact stPushRight_exec b hinst regs hlen M hM R

/-- Atomic execution theorem for `LStackBlock.jump`. -/
theorem lstack_jump_exec {k m : Nat} (i : Fin m) {p : Program} {base : Nat}
    {exits : Fin m → Nat} (hinst : Installed (compileLStackBlock (.jump i : LStackBlock k m)) p base exits)
    (td : TapeData) :
    Executes (step p) (base, td) 1 (exits i, td) := by
  dsimp only [compileLStackBlock] at hinst
  rw [← entry_of_pos (compileLStackBlock_pos (.jump i : LStackBlock k m)) base exits]
  exact jumpExit_exec i hinst td

/-- Eliminates `compileLStackBlock (.retarget B f)` via `Installed.retarget` without empty-block traps. -/
theorem lstack_retarget_exec {k n m : Nat} (B : LStackBlock k n) (f : Fin n → Fin m)
    {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (.retarget B f)) p base exits) :
    Installed (compileLStackBlock B) p base (fun i => exits (f i)) :=
  hinst.retarget

/-- Exact sequential composition theorem for `LStackBlock.seq`. -/
theorem lstack_seq_run {k m : Nat} {B : LStackBlock k 1} {C : LStackBlock k m}
    {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (.seq B C)) p base exits)
    {s₀ s₁ : TapeData} {t₁ t₂ : Nat} {sf : Nat × TapeData}
    (hB : Installed (compileLStackBlock B) p base (exits1 (base + (compileLStackBlock B).len)) →
      Executes (step p) (base, s₀) t₁ (base + (compileLStackBlock B).len, s₁))
    (hC : Installed (compileLStackBlock C) p (base + (compileLStackBlock B).len) exits →
      Executes (step p) (base + (compileLStackBlock B).len, s₁) t₂ sf) :
    Executes (step p) (base, s₀) (t₁ + t₂) sf := by
  have h1 := hinst.seq_left (Or.inr (compileLStackBlock_pos C))
  rw [entry_of_pos (compileLStackBlock_pos C)] at h1
  exact execComp (hB h1) (hC hinst.seq_right)

/-- Exact 3-way dispatch composition theorem for `LStackBlock.seq3`. -/
theorem lstack_seq3_parts {k m : Nat} (hm : 0 < m)
    {B : LStackBlock k 3} {C₀ C₁ C₂ : LStackBlock k m}
    {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (.seq3 B C₀ C₁ C₂)) p base exits) :
    Installed (compileLStackBlock B) p base
      (exits3 (base + (compileLStackBlock B).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len + (compileLStackBlock C₁).len)) ∧
    Installed (compileLStackBlock C₀) p (base + (compileLStackBlock B).len) exits ∧
    Installed (compileLStackBlock C₁) p
      (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len) exits ∧
    Installed (compileLStackBlock C₂) p
      (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len + (compileLStackBlock C₁).len)
      exits := by
  obtain ⟨hB, h0, h1, h2⟩ := Installed.seq3_parts hm hinst
  rw [entry_of_pos (compileLStackBlock_pos C₀), entry_of_pos (compileLStackBlock_pos C₁),
    entry_of_pos (compileLStackBlock_pos C₂)] at hB
  exact ⟨hB, h0, h1, h2⟩

/-- Exact invariant-driven loop termination theorem for `LStackBlock.loop` (`0 ↦ break`, `1 ↦ iterate`). -/
theorem lstack_loop_exec {k : Nat} (B : LStackBlock k 2) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (.loop B)) p base exits)
    (inv : Nat → TapeData → Prop) (post : TapeData → Prop) (bound : Nat → Nat)
    (hstep : ∀ n t,
      Installed (compileLStackBlock B) p base (exits2 (exits 0) base) → inv (n + 1) t →
      ∃ stepT ≤ bound (n + 1) - bound n, ∃ t',
        Executes (step p) (base, t) stepT (base, t') ∧ inv n t' ∧ bound n ≤ bound (n + 1))
    (hzero : ∀ t,
      Installed (compileLStackBlock B) p base (exits2 (exits 0) base) → inv 0 t →
      ∃ stepT ≤ bound 0, ∃ t',
        Executes (step p) (base, t) stepT (exits 0, t') ∧ post t') :
    ∀ n t₀, inv n t₀ →
      ∃ tot ≤ bound n, ∃ t_end, Executes (step p) (base, t₀) tot (exits 0, t_end) ∧ post t_end := by
  have hB : Installed (compileLStackBlock B) p base (exits2 (exits 0) base) :=
    hinst.loop (compileLStackBlock_pos B)
  intro n t₀ hinv
  rw [← entry_of_pos (compileLStackBlock_pos (.loop B)) base exits]
  exact blockLoop_exec (compileLStackBlock B) (compileLStackBlock_pos B) hinst inv post bound
    (fun m t hm => hstep m t hB hm) (fun t ht => hzero t hB ht) n t₀ hinv

end PNP.WilliamsBinaryInstantiation
