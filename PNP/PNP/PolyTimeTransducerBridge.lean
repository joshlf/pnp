import PNP.OptimalProofSystems
import PNP.UniversalMachineNKt
import PNP.ClockedAlternationSelfReduce
import PNP.ClockedAlternationHierarchy
import PNP.ClockedAlternationCookLevin
import PNP.ConstructiveKarpLipton
import PNP.HeytingFPBinaryBridge
import PNP.SecondOrderBoundedArithWitnessing

/-!
# Polynomial-Time Machine Bridges and Constructive Cook–Levin Reduction

This module establishes the foundational polynomial-time complexity bridges between
clocked `BinaryMachine` transducers, `StackBlock` compilers, `WordExpr` programs, and
relocatable `Block 1` transducers:

1. **Decision Complexity Bridges (`InBM_P`, `InP`, `CorePolyTimeFn`):**
   - Equivalence of `SecondOrderBoundedArith.InBM_P`, `SATCertificate.InP`,
     `ClockedAlternationCore.InBM_P`, and `CorePolyTimeFn (fun x => [L x])`.
   - Embedding `InBM_P → UniversalMachineNKt.InBM_NP` and closure under complement
     (`inBM_P_complement`) and `CorePolyTimeFn` precomposition (`inBM_P_comp_corePolyTimeFn`).
2. **Bidirectional Transducer Equivalence (`BMPolyTimeFn ↔ PolyTimeBlockMap ↔ CorePolyTimeFn`):**
   - `polyTimeBlockMap_implies_bmPolyTimeFn` compiles relocatable `Block 1` transducers into
     clocked `BinaryMachine` transducers (`BMPolyTimeFn`).
   - `stackBlock_to_polyTimeBlockMap` and `bmPolyTimeFn_implies_polyTimeBlockMap` simulate
     arbitrary clocked `BinaryMachine` transducers on `StackBlock 24 1` and lift back to
     `PolyTimeBlockMap`.
3. **Nondeterministic Closure and Constructive Cook–Levin Reduction:**
   - Downward closure `inBM_NP_of_corePolyTimeReduces` of `UniversalMachineNKt.InBM_NP` under
     `CorePolyTimeFn` reductions.
   - Constructive Cook–Levin reduction `inBM_NP_cookLevin_reduction` mapping any
     `UniversalMachineNKt.InBM_NP` language to `SATCertificate.satWord` via `CorePolyTimeFn`.
-/

set_option autoImplicit false

namespace PNP.PolyTimeTransducerBridge

open PNP.BinaryMachine
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.SATCertificate
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le unpairWord_pairWord pairWord_inj)
open PNP.HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton
open PNP.ClockedAlternationCore
open PNP.ClockedAlternationHierarchy
open PNP.ClockedAlternationCookLevin
open PNP.ClockedAlternationSelfReduce
open PNP.UniversalMachineNKt (InBM_NP inBM_NP_iff_satCertificate_inNP inBM_NP_satWord)
open PNP.SecondOrderBoundedArith

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Polynomial-Time Complexity and Machine Bridges -/

/-- `pairWord` from `HeytingRefutationLattice` is definitionally identical to
`OptimalProofSystems.pairProof`. -/
theorem pairWord_eq_pairProof (x y : Word) :
    pairWord x y = OptimalProofSystems.pairProof x y := rfl

/-- `unpairWord` from `HeytingRefutationLattice` agrees with `OptimalProofSystems.unpackPairProof`
on every word. -/
theorem unpairWord_eq_unpackPairProof (z : Word) :
    unpairWord z = OptimalProofSystems.unpackPairProof z := by
  unfold unpairWord OptimalProofSystems.unpackPairProof
  cases parseUnary z <;> rfl

/-- `SecondOrderBoundedArith.InBM_P` is equivalent to `SATCertificate.InP`. -/
theorem inBM_P_iff_satInP (L : Word → Bool) :
    SecondOrderBoundedArith.InBM_P L ↔ SATCertificate.InP L := by
  constructor
  · rintro ⟨w⟩; exact ⟨w.prog, w.coeff, w.deg, w.spec⟩
  · rintro ⟨p, c, k, hp⟩; exact ⟨⟨p, c, k, hp⟩⟩

/-- `SecondOrderBoundedArith.InBM_P` is equivalent to `ClockedAlternationCore.InBM_P`. -/
theorem inBM_P_iff_clockedInBM_P (L : Word → Bool) :
    SecondOrderBoundedArith.InBM_P L ↔ ClockedAlternationCore.InBM_P L :=
  (inBM_P_iff_satInP L).trans (ClockedAlternationHierarchy.inP_iff_inBM_P L)

/-- `SecondOrderBoundedArith.InBM_P` is equivalent to `CorePolyTimeFn (fun x => [L x])`. -/
theorem inBM_P_iff_corePolyTimeFn_singleton (L : Word → Bool) :
    SecondOrderBoundedArith.InBM_P L ↔ CorePolyTimeFn (fun x => [L x]) :=
  (bmPolyTimeFn_singleton_iff_inBM_P L).symm.trans (corePolyTimeFn_iff_bmPolyTimeFn _).symm

/-- Every `InBM_P` language belongs to `UniversalMachineNKt.InBM_NP`. -/
theorem inBM_P_implies_inBM_NP {L : Word → Bool}
    (h : SecondOrderBoundedArith.InBM_P L) : UniversalMachineNKt.InBM_NP L := by
  obtain ⟨p, c, k, hp⟩ := (inBM_P_iff_satInP L).mp h
  refine (inBM_NP_iff_satCertificate_inNP L).mpr ⟨p, 0, 0, c, k, fun x => ?_⟩
  constructor
  · intro hLx
    refine ⟨[], by simp, ?_⟩
    simpa [hp x] using hLx
  · rintro ⟨w, hw, hev⟩
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    subst hwnil
    rw [List.append_nil, hp x] at hev
    exact Option.some.inj hev

/-- Complement of a language in `SecondOrderBoundedArith.InBM_P` stays in `InBM_P`. -/
theorem inBM_P_complement {L : Word → Bool}
    (h : SecondOrderBoundedArith.InBM_P L) :
    SecondOrderBoundedArith.InBM_P (fun x => !L x) := by
  rw [inBM_P_iff_clockedInBM_P] at h ⊢
  exact ClockedAlternationHierarchy.inBM_P_complement h

/-- Precomposition of an `InBM_P` predicate with a `CorePolyTimeFn` remains in `InBM_P`. -/
theorem inBM_P_comp_corePolyTimeFn {L : Word → Bool} {f : Word → Word}
    (hL : SecondOrderBoundedArith.InBM_P L) (hf : CorePolyTimeFn f) :
    SecondOrderBoundedArith.InBM_P (fun x => L (f x)) := by
  have hS : BMPolyTimeFn (fun y => [L y]) :=
    (bmPolyTimeFn_singleton_iff_inBM_P L).mpr hL
  have hfBM : BMPolyTimeFn f := (corePolyTimeFn_iff_bmPolyTimeFn f).mp hf
  exact (bmPolyTimeFn_singleton_iff_inBM_P _).mp (bmPolyTimeFn_comp hS hfBM)

/-! ### `PolyTimeBlockMap ↔ BMPolyTimeFn` via `StackBlock` Simulation -/

/-- Terminal halt block emitting `[constRow base 0]` so `haltWordOutput` returns `tapeWord`. -/
private def haltWordBlock : Block 0 :=
  ⟨1, fun base _ => [constRow base 0], fun _ _ => rfl⟩

/-- Entry block positioning `BinaryMachine.initial x` onto `(L, none, encodeFields [x] ++ blanks 1)`. -/
private def prepInitialFieldBlock : Block 1 :=
  Block.branch3 (0, 3) (0, 1) (0, 1)

private theorem prepInitialFieldBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed prepInitialFieldBlock p base exits) (x : Word) :
    ∃ t, t ≤ 1 ∧ ∃ c',
      Executes (step p) (base, (BinaryMachine.initial x).2) t c' ∧
      toConfig c' = toConfig (exits 0, [], none, encodeFields [x] ++ blanks 1) := by
  cases x with
  | nil =>
      have e1 := Block.branch3_exec h (t := ([], none, [])) (t' := ([], none, [])) rfl
      refine ⟨1, le_rfl, (exits 0, [], none, []), e1, ?_⟩
      simpa [encodeFields, blanks] using
        (BinaryTapeCongruence.padding (exits 0) [] [] none 0 2).symm
  | cons b xs =>
      have e1 := Block.branch3_exec h
        (t := ([], some b, xs.map some))
        (t' := BinaryMachine.left ([], some b, xs.map some))
        (by cases b <;> rfl)
      cases b
      · have he1 : BinaryMachine.left ([], some false, xs.map some) =
            ([], none, some false :: xs.map some) := rfl
        simp only [he1] at e1
        refine ⟨1, le_rfl, (exits 0, [], none, some false :: xs.map some), e1, ?_⟩
        simpa [encodeFields, blanks, List.cons_append, List.append_assoc] using
          (BinaryTapeCongruence.padding (exits 0) [] (some false :: xs.map some) none 0 2).symm
      · have he1 : BinaryMachine.left ([], some true, xs.map some) =
            ([], none, some true :: xs.map some) := rfl
        simp only [he1] at e1
        refine ⟨1, le_rfl, (exits 0, [], none, some true :: xs.map some), e1, ?_⟩
        simpa [encodeFields, blanks, List.cons_append, List.append_assoc] using
          (BinaryTapeCongruence.padding (exits 0) [] (some true :: xs.map some) none 0 2).symm

/-- Any `PolyTimeBlockMap f` compiles to a `BMPolyTimeFn f` transducer. -/
theorem polyTimeBlockMap_implies_bmPolyTimeFn {f : Word → Word}
    (hf : PolyTimeBlockMap f) : BMPolyTimeFn f := by
  obtain ⟨B, c, k, hBpos, _, hB⟩ := hf
  let full : Block 0 := (prepInitialFieldBlock.seq B).seq ((Block.atom 2).seq haltWordBlock)
  let prog := full.toProgram
  refine ⟨⟨prog, c * 10 ^ k + 10, k, fun x => ?_⟩⟩
  have hfull : Installed full prog 0 Fin.elim0 := Installed.toProgram full
  have iPrep : Installed prepInitialFieldBlock prog 0
      (exits1 prepInitialFieldBlock.len) := by
    have hL := hfull.seq_left (Or.inr (by simp [Block.atom]))
    have hP := hL.seq_left (Or.inl Nat.zero_lt_one)
    simpa [Nat.zero_add, entry_of_pos hBpos] using hP
  have iB : Installed B prog prepInitialFieldBlock.len
      (exits1 (prepInitialFieldBlock.len + B.len)) := by
    have hL := hfull.seq_left (Or.inr (by simp [Block.atom]))
    have hBR := hL.seq_right
    simpa [Nat.zero_add, entry_of_pos
      (show 0 < ((Block.atom 2).seq haltWordBlock).len by simp [Block.atom, haltWordBlock])]
      using hBR
  have iMove : Installed (Block.atom 2) prog (prepInitialFieldBlock.len + B.len)
      (exits1 (prepInitialFieldBlock.len + B.len + 1)) := by
    have hR := hfull.seq_right
    have hM := hR.seq_left (Or.inr (by simp [haltWordBlock]))
    simpa [Nat.zero_add, Block.atom_len,
      entry_of_pos (show 0 < haltWordBlock.len by simp [haltWordBlock])] using hM
  have iHalt : Installed haltWordBlock prog (prepInitialFieldBlock.len + B.len + 1) Fin.elim0 := by
    have hR := hfull.seq_right
    simpa [Nat.zero_add, Block.atom_len, Nat.add_assoc] using hR.seq_right
  obtain ⟨t1, ht1, c1, e1, hcfg1⟩ := prepInitialFieldBlock_exec iPrep x
  rw [exits1_app] at hcfg1
  obtain ⟨t2, M2, ht2, eB⟩ := hB ([] : List Symbol) 1 iB x
  rw [exits1_app] at eB
  obtain ⟨c2, e2, hcfg2⟩ := BinaryTapeCongruence.executes prog eB hcfg1.symm
  let rOut := encodeFields [f x] ++ blanks M2
  have eStep : Executes (step prog)
      (prepInitialFieldBlock.len + B.len, [], none, rOut) 1
      (prepInitialFieldBlock.len + B.len + 1, BinaryMachine.right ([], none, rOut)) := by
    simpa [exits1_app, Nat.add_assoc] using
      Block.atom_exec iMove (t := ([], none, rOut)) (t' := BinaryMachine.right ([], none, rOut)) rfl
  obtain ⟨c3, e3, hcfg3⟩ := BinaryTapeCongruence.executes prog eStep hcfg2
  have hlt_std : haltWordOutput prog
      (prepInitialFieldBlock.len + B.len + 1, BinaryMachine.right ([], none, rOut)) = some (f x) := by
    have hrow := Nat.add_zero (prepInitialFieldBlock.len + B.len + 1) ▸ iHalt.2.2 0 Nat.zero_lt_one
    have hlook : BinaryMachine.lookup prog (prepInitialFieldBlock.len + B.len + 1)
        (BinaryMachine.right ([], none, rOut)).2.1 =
        some (prepInitialFieldBlock.len + B.len + 1, 0) := by
      simp only [BinaryMachine.lookup, hrow, haltWordBlock, List.getElem?_cons_zero,
        Option.bind_some, constRow_get]
    have hhalt_cfg : isHaltConfig prog
        (prepInitialFieldBlock.len + B.len + 1, BinaryMachine.right ([], none, rOut)) = true := by
      simp [isHaltConfig, hlook]
    have htw : tapeWord (BinaryMachine.right ([], none, rOut)) = f x := by
      dsimp only [rOut, encodeFields, blanks, BinaryMachine.right]
      cases hfx : f x with
      | nil =>
          simp only [List.map_nil, List.nil_append, List.singleton_append,
            List.head?_cons, Option.getD_some, tapeWord, readTapePrefix]
      | cons b bs =>
          simp only [List.map_cons, List.cons_append, List.append_assoc,
            List.head?_cons, Option.getD_some, List.tail_cons, tapeWord, readTapePrefix]
          rw [readTapePrefix_map_some_cons_none]
    simp [haltWordOutput, hhalt_cfg, htw]
  have hlt_c3 : haltWordOutput prog c3 = some (f x) :=
    (haltWordOutput_of_toConfig_eq prog hcfg3.symm).trans hlt_std
  have hbound : t1 + t2 + 1 ≤ (c * 10 ^ k + 10) * (x.length + 1) ^ k := by
    have hx10 : x.length + 10 ≤ 10 * (x.length + 1) := by omega
    have hp : (x.length + 10) ^ k ≤ (10 * (x.length + 1)) ^ k := Nat.pow_le_pow_left hx10 k
    rw [Nat.mul_pow] at hp
    have hmul : c * (x.length + 10) ^ k ≤ c * 10 ^ k * (x.length + 1) ^ k := by
      have hm := Nat.mul_le_mul_left c hp
      rwa [← Nat.mul_assoc] at hm
    have h1 : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k (x.length + 1) (by omega)
    rw [Nat.add_mul]
    omega
  have hall : Executes (step prog) (BinaryMachine.initial x) (t1 + t2 + 1) c3 :=
    execComp (execComp e1 e2) e3
  exact (evalTransducer_spec prog x ((c * 10 ^ k + 10) * (x.length + 1) ^ k) (f x)).mpr
    ⟨t1 + t2 + 1, hbound, c3, hall, hlt_c3⟩

/-! ### `StackBlock k 1 → PolyTimeBlockMap` and Universal Transducer Simulation -/

private theorem regsTotalLen_set_push (regs : List Word) (i : Nat) (b : Bool)
    (hi : i < regs.length) :
    regsTotalLen (regs.set i (b :: regs[i])) = regsTotalLen regs + 1 := by
  induction regs generalizing i with
  | nil => cases hi
  | cons r rs ih =>
      cases i with
      | zero => simp [List.set, regsTotalLen]; omega
      | succ i =>
          have hi' : i < rs.length := by simpa using hi
          have h := ih i hi'
          simp only [List.set_cons_succ, regsTotalLen, List.getElem_cons_succ]
          omega

private theorem regsTotalLen_set_cons (regs : List Word) (i : Nat) (b : Bool) (tl : Word)
    (hi : regs[i]? = some (b :: tl)) :
    regsTotalLen (regs.set i tl) + 1 = regsTotalLen regs := by
  induction regs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          simp [List.set, regsTotalLen, hi]; omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          have h := ih i hi
          simp [List.set, regsTotalLen]; omega

private theorem stackExec_len_pk {k m : Nat} {B : StackBlock k m}
    {regs : List Word} {q : Fin m} {regs' : List Word} {s pk : Nat}
    (h : StackExec k B regs q regs' s pk) (hlen : regs.length = k) :
    regs'.length = k ∧ regsTotalLen regs' ≤ regsTotalLen regs + s ∧ pk ≤ regsTotalLen regs + s := by
  induction h with
  | nop regs => exact ⟨hlen, by omega, by omega⟩
  | push r b regs hlen' =>
      refine ⟨by simp [hlen'], ?_, le_rfl⟩
      have hi : r.val < regs.length := hlen'.symm ▸ r.isLt
      have hs := regsTotalLen_set_push regs r.val b hi
      omega
  | pop_empty r regs hlen' _ => exact ⟨hlen', by omega, by omega⟩
  | pop_cons r regs hlen' c tl hcons =>
      refine ⟨by simp [hlen'], ?_, by omega⟩
      have heq := regsTotalLen_set_cons regs r.val c tl
        (by rw [List.getElem?_eq_getElem (hlen'.symm ▸ r.isLt)]; exact congrArg some hcons)
      omega
  | retarget _ _ _ _ _ _ _ _ ih => exact ih hlen
  | seq _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨h1, _, _⟩ := ih₁ hlen
      obtain ⟨h2, _, _⟩ := ih₂ h1
      exact ⟨h2, by omega, by omega⟩
  | loop_exit _ _ _ _ _ _ ih => exact ih hlen
  | loop_step _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨h1, _, _⟩ := ih₁ hlen
      obtain ⟨h2, _, _⟩ := ih₂ h1
      exact ⟨h2, by omega, by omega⟩

private theorem stEncodeFields_eq_encodeFields :
    ∀ ws : List Word, stEncodeFields ws = encodeFields ws
  | [] => rfl
  | w :: ws => by simp [stEncodeFields, encodeFields, stEncodeFields_eq_encodeFields ws]

private theorem stStackTape_eq_encodeFields (regs : List Word) (M : Nat) :
    stStackTape regs M = encodeFields (stackWords regs) ++ blanks M := by
  simp [stStackTape, stEncodeFields_eq_encodeFields, stBlanks, blanks]

/-- 4-state block ensuring at least `2` blank cells at the right end of `blanks M` while
preserving the left tape `L` identically. -/
private def ensureBlanks2 : Block 1 :=
  (Block.atom 2).seq ((Block.atom 2).seq ((Block.atom 1).seq (Block.atom 1)))

@[simp] private theorem ensureBlanks2_len : ensureBlanks2.len = 4 := rfl
private theorem ensureBlanks2_len_pos : 0 < ensureBlanks2.len := by simp

private theorem ensureBlanks2_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed ensureBlanks2 p base exits) (L : List Symbol) (M : Nat) :
    Executes (step p) (base, L, none, blanks M) 4 (exits 0, L, none, blanks (max M 2)) := by
  have i1 := h.seq_left (Or.inr (by simp))
  have i2 := h.seq_right.seq_left (Or.inr (by simp))
  have i3 := h.seq_right.seq_right.seq_left (Or.inr (by simp))
  have i4 := h.seq_right.seq_right.seq_right
  cases M with
  | zero =>
      have s1 := Block.atom_exec i1 (t := (L, none, [])) (t' := right (L, none, [])) rfl
      have s2 := Block.atom_exec i2 (t := (none :: L, none, []))
        (t' := right (none :: L, none, [])) rfl
      have s3 := Block.atom_exec i3 (t := (none :: none :: L, none, []))
        (t' := left (none :: none :: L, none, [])) rfl
      have s4 := Block.atom_exec i4 (t := (none :: L, none, [none]))
        (t' := left (none :: L, none, [none])) rfl
      simpa [right, left, blanks, exits1_app, Nat.add_assoc, ensureBlanks2] using
        execComp s1 (execComp s2 (execComp s3 s4))
  | succ m =>
      cases m with
      | zero =>
          have s1 := Block.atom_exec i1 (t := (L, none, [none]))
            (t' := right (L, none, [none])) rfl
          have s2 := Block.atom_exec i2 (t := (none :: L, none, []))
            (t' := right (none :: L, none, [])) rfl
          have s3 := Block.atom_exec i3 (t := (none :: none :: L, none, []))
            (t' := left (none :: none :: L, none, [])) rfl
          have s4 := Block.atom_exec i4 (t := (none :: L, none, [none]))
            (t' := left (none :: L, none, [none])) rfl
          simpa [right, left, blanks, exits1_app, Nat.add_assoc, ensureBlanks2] using
            execComp s1 (execComp s2 (execComp s3 s4))
      | succ m' =>
          have s1 := Block.atom_exec i1 (t := (L, none, blanks (m' + 2)))
            (t' := right (L, none, blanks (m' + 2))) rfl
          have s2 := Block.atom_exec i2 (t := (none :: L, none, blanks (m' + 1)))
            (t' := right (none :: L, none, blanks (m' + 1))) rfl
          have s3 := Block.atom_exec i3 (t := (none :: none :: L, none, blanks m'))
            (t' := left (none :: none :: L, none, blanks m')) rfl
          have s4 := Block.atom_exec i4 (t := (none :: L, none, blanks (m' + 1)))
            (t' := left (none :: L, none, blanks (m' + 1))) rfl
          have hr1 : right (L, none, blanks (m' + 2)) = (none :: L, none, blanks (m' + 1)) := by
            simp [right, blanks, List.replicate_succ]
          have hr2 : right (none :: L, none, blanks (m' + 1)) =
              (none :: none :: L, none, blanks m') := by
            simp [right, blanks, List.replicate_succ]
          have hl3 : left (none :: none :: L, none, blanks m') =
              (none :: L, none, blanks (m' + 1)) := by
            simp [left, blanks, List.replicate_succ]
          have hl4 : left (none :: L, none, blanks (m' + 1)) =
              (L, none, blanks (m' + 2)) := by
            simp [left, blanks, List.replicate_succ]
          rw [hr1] at s1; rw [hr2] at s2; rw [hl3] at s3; rw [hl4] at s4
          have hm : max (m' + 2) 2 = m' + 2 := Nat.max_eq_left (by omega)
          rw [hm]
          simpa [exits1_app, Nat.add_assoc, ensureBlanks2] using
            execComp s1 (execComp s2 (execComp s3 s4))

private def pushTrueFieldBlock : Block 1 :=
  pushEmptyField.seq (appendConst [true])

private theorem pushTrueFieldBlock_len_pos : 0 < pushTrueFieldBlock.len := by
  simp [pushTrueFieldBlock, pushEmptyField, appendConst]

private theorem pushTrueFieldBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed pushTrueFieldBlock p base exits) (L : List Symbol) (M : Nat) :
    ∃ t ≤ 10, Executes (step p) (base, L, none, blanks M) t
      (exits 0, L, none, encodeFields [[true]] ++ blanks (M - 1 - 1)) := by
  have i1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have i2 := h.seq_right
  have s1 := pushEmptyField_exec i1 L M
  obtain ⟨t2, ht2, s2⟩ := appendConst_exec [true] i2 [] L (M - 1)
  have hent2 : entry (appendConst [true]) (base + pushEmptyField.len) exits =
      base + pushEmptyField.len := entry_of_pos (by simp [appendConst]) _ _
  rw [hent2, List.nil_append] at s2
  rw [exits1_app, entry_of_pos (by simp [appendConst])] at s1
  simp only [List.length_nil, List.length_singleton] at ht2
  exact ⟨2 + t2, by omega, execComp s1 s2⟩

attribute [irreducible] ensureBlanks2 pushTrueFieldBlock

private def appendTrueFields (idx n : Nat) : Block 1 :=
  match n with
  | 0 => acrossFields1 idx ensureBlanks2
  | n + 1 => (acrossFields1 idx pushTrueFieldBlock).seq (appendTrueFields (idx + 1) n)

private theorem appendTrueFields_len_pos (idx n : Nat) :
    0 < (appendTrueFields idx n).len := by
  induction n generalizing idx with
  | zero => simp [appendTrueFields, acrossFields1, ensureBlanks2_len]
  | succ n ih =>
      simp only [appendTrueFields, Block.seq_len]
      exact Nat.add_pos_right _ (ih (idx + 1))

private theorem fieldsCost_append (xs ys : List Word) :
    fieldsCost (xs ++ ys) = fieldsCost xs + fieldsCost ys := by
  induction xs with
  | nil => simp [fieldsCost]
  | cons w xs ih => simp [fieldsCost, ih, Nat.add_assoc]

private theorem fieldsCost_true_singleton : fieldsCost [[true]] = 3 := by
  simp [fieldsCost]

private theorem appendTrueFields_arith (t1 t2 fc n : Nat)
    (ht1 : t1 ≤ 2 * fc + 10)
    (ht2 : t2 ≤ 2 * (n + 1) * (fc + 3 + 3 * n + 15)) :
    t1 + t2 ≤ 2 * (n + 1 + 1) * (fc + 3 * (n + 1) + 15) := by
  have h1 : t1 ≤ 2 * (fc + 3 * (n + 1) + 15) := by omega
  have h2 : t2 ≤ 2 * (n + 1) * (fc + 3 * (n + 1) + 15) := by
    have heq : fc + 3 + 3 * n + 15 = fc + 3 * (n + 1) + 15 := by omega
    rwa [heq] at ht2
  have hmul : 2 * (fc + 3 * (n + 1) + 15) + 2 * (n + 1) * (fc + 3 * (n + 1) + 15) =
      2 * (n + 1 + 1) * (fc + 3 * (n + 1) + 15) := by ring
  omega

private theorem appendTrueFields_exec {p : Program} :
    ∀ (n idx : Nat) (pre : List Word) (_hpre : pre.length = idx)
      {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (appendTrueFields idx n) p base exits)
      (L : List Symbol) (M : Nat),
      ∃ t ≤ 2 * (n + 1) * (fieldsCost pre + 3 * n + 15), ∃ M' ≥ 2,
        Executes (step p)
          (base, L, none, encodeFields pre ++ blanks M) t
          (exits 0, L, none, encodeFields (pre ++ List.replicate n [true]) ++ blanks M')
  | 0, idx, pre, hpre, base, exits, h, L, M => by
      subst hpre
      dsimp only [appendTrueFields] at h
      obtain ⟨t, ht, hex⟩ :=
        acrossFields1_bound (B := ensureBlanks2) (Bnd := 4) pre h
          (R := blanks M) (R' := blanks (max M 2))
          (fun hB => ⟨4, le_rfl, by rw [entry_of_pos ensureBlanks2_len_pos]; exact ensureBlanks2_exec hB _ M⟩)
      have hpos0 : 0 < (acrossFields1 pre.length ensureBlanks2).len := by
        rw [acrossFields1_len, ensureBlanks2_len]; omega
      rw [entry_of_pos hpos0] at hex
      rw [List.replicate_zero, List.append_nil]
      refine ⟨t, ?_, max M 2, le_max_right _ _, hex⟩
      generalize fieldsCost pre = fc at ht ⊢
      omega
  | n + 1, idx, pre, hpre, base, exits, h, L, M => by
      subst hpre
      dsimp only [appendTrueFields] at h
      have hpos_l : 0 < (acrossFields1 pre.length pushTrueFieldBlock).len := by
        rw [acrossFields1_len]
        exact Nat.add_pos_right _ (Nat.add_pos_left pushTrueFieldBlock_len_pos _)
      have hpos_r := appendTrueFields_len_pos (pre.length + 1) n
      have iL := h.seq_left (Or.inr hpos_r)
      have iR := h.seq_right
      obtain ⟨t1, ht1, e1⟩ :=
        acrossFields1_bound (B := pushTrueFieldBlock) (Bnd := 10) pre iL
          (R := blanks M) (R' := encodeFields [[true]] ++ blanks (M - 1 - 1))
          (fun hB => by
            obtain ⟨tb, htb, eb⟩ := pushTrueFieldBlock_exec hB (leftStack pre L) M
            exact ⟨tb, htb, by rw [entry_of_pos pushTrueFieldBlock_len_pos]; exact eb⟩)
      rw [entry_of_pos hpos_l, exits1_app, entry_of_pos hpos_r] at e1
      obtain ⟨t2, ht2, M', hM', e2⟩ :=
        appendTrueFields_exec n (pre.length + 1) (pre ++ [[true]]) (by simp) iR L (M - 1 - 1)
      have hfc : fieldsCost (pre ++ [[true]]) = fieldsCost pre + 3 := by
        rw [fieldsCost_append, fieldsCost_true_singleton]
      have hrep : (pre ++ [[true]]) ++ List.replicate n [true] =
          pre ++ List.replicate (n + 1) [true] := by
        rw [List.append_assoc, List.replicate_succ]; rfl
      rw [hrep] at e2
      rw [← List.append_assoc, ← encodeFields_append] at e1
      rw [hfc] at ht2
      exact ⟨t1 + t2, appendTrueFields_arith t1 t2 (fieldsCost pre) n ht1 ht2, M', hM',
        execComp e1 e2⟩

attribute [irreducible] appendTrueFields

private def wipeTrailingTrueFields (n : Nat) : Block 1 :=
  match n with
  | 0 => Block.nop
  | n + 1 => (acrossFields1 (n + 1) wipeFieldRight).seq (wipeTrailingTrueFields n)

private theorem wipeTrailingTrueFields_exec {p : Program} :
    ∀ (n : Nat) (w0 : Word) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (wipeTrailingTrueFields n) p base exits)
      (L : List Symbol) (M : Nat),
      ∃ t ≤ 2 * (n + 1) * (w0.length + 3 * n + 10), ∃ M',
        Executes (step p)
          (entry (wipeTrailingTrueFields n) base exits, L, none,
            encodeFields (w0 :: List.replicate n [true]) ++ blanks M) t
          (exits 0, L, none, encodeFields [w0] ++ blanks M')
  | 0, w0, base, exits, _, L, M =>
      ⟨0, Nat.zero_le _, M, by simpa [wipeTrailingTrueFields] using Executes.refl _⟩
  | n + 1, w0, base, exits, h, L, M => by
      dsimp only [wipeTrailingTrueFields] at h
      have hpos_l : 0 < (acrossFields1 (n + 1) wipeFieldRight).len := by
        simp [acrossFields1, wipeFieldRight]
      have iL := h.seq_left (Or.inl Nat.zero_lt_one)
      have iR := h.seq_right
      let pre := w0 :: List.replicate n [true]
      have hpre_len : pre.length = n + 1 := by simp [pre]
      have iL' : Installed (acrossFields1 pre.length wipeFieldRight) p base
          (exits1 (entry (wipeTrailingTrueFields n)
            (base + (acrossFields1 (n + 1) wipeFieldRight).len) exits)) :=
        hpre_len.symm ▸ iL
      obtain ⟨t1, ht1, e1⟩ :=
        acrossFields1_bound (B := wipeFieldRight) (Bnd := 7) pre iL'
          (R := encodeFields [[true]] ++ blanks M) (R' := blanks (2 + M))
          (fun hB => by
            have ew := wipeFieldRight_exec hB [true] (leftStack pre L) M
            rw [entry_of_pos (by simp [wipeFieldRight])]
            have h11m : ([true] : Word).length + 1 + M = 2 + M := by simp
            rw [h11m] at ew
            exact ⟨7, le_rfl, ew⟩)
      rw [exits1_app] at e1
      obtain ⟨t2, ht2, M', e2⟩ := wipeTrailingTrueFields_exec n w0 iR L (2 + M)
      have hpre_app : pre ++ [[true]] = w0 :: List.replicate (n + 1) [true] := by
        simp [pre, List.replicate_succ']
      rw [← List.append_assoc, ← encodeFields_append, hpre_app] at e1
      rw [show pre.length = n + 1 from hpre_len] at e1
      rw [entry_of_pos hpos_l] at e1
      have hent : entry (wipeTrailingTrueFields (n + 1)) base exits = base :=
        entry_of_pos (by simp [wipeTrailingTrueFields, acrossFields1, wipeFieldRight]) _ _
      rw [hent]
      have hfc : fieldsCost pre = w0.length + 2 + 3 * n := by
        have hrep : fieldsCost (List.replicate n ([true] : Word)) = 3 * n := by
          clear * - ; induction n with
          | zero => simp [fieldsCost]
          | succ m ihm => simp [List.replicate_succ, fieldsCost, ihm]; omega
        simp [pre, fieldsCost, hrep]
      have hbd : t1 + t2 ≤ 2 * (n + 1 + 1) * (w0.length + 3 * (n + 1) + 10) := by
        rw [hfc] at ht1
        set C1 := w0.length + 3 * (n + 1) + 10
        have ht1' : t1 ≤ 2 * C1 := by clear * - ht1; dsimp [C1]; omega
        have ht2' : t2 ≤ 2 * (n + 1) * C1 := by
          have hm : 2 * (n + 1) * (w0.length + 3 * n + 10) ≤ 2 * (n + 1) * C1 := by
            apply Nat.mul_le_mul_left; clear * -; dsimp [C1]; omega
          exact le_trans ht2 hm
        have hmul : 2 * C1 + 2 * (n + 1) * C1 = 2 * (n + 1 + 1) * C1 := by ring
        clear * - ht1' ht2' hmul; omega
      exact ⟨t1 + t2, hbd, M', execComp e1 e2⟩

private theorem wipeTrailingTrueFields_len_pos (n : Nat) :
    0 < (wipeTrailingTrueFields (n + 1)).len := by
  simp [wipeTrailingTrueFields, acrossFields1, wipeFieldRight]

attribute [irreducible] wipeTrailingTrueFields

private theorem stackBlock_compile_len_pos (k : Nat) {m : Nat} (B : StackBlock k m) :
    0 < (compileStackBlock k B).len := by
  induction B with
  | push r b => simp [compileStackBlock, stPushBlock, Block.atom]
  | pop r => simp [compileStackBlock, stPopBlock]
  | nop => simp [compileStackBlock]
  | retarget _ _ ih => simp [compileStackBlock, ih]
  | seq _ _ ihA _ => simp [compileStackBlock, ihA]
  | loop _ ih => simp [compileStackBlock, Block.loop, ih]

private theorem stackBlock_poly_arith (nx fx s pk k C d cOut dOut tA tM tD tP1 tB tW tQ1 tQ2 tQ3 : Nat)
    (hfx : fx ≤ cOut * (nx + 1) ^ dOut) (hs : s ≤ C * (nx + 2) ^ d) (hpk : pk ≤ nx + s)
    (htA : tA ≤ 2 * (nx + 2) + 10)
    (htM : tM ≤ (nx + 1) * (2 * nx + 2 * 0 + 2 * (1 + nx * (max 1 1 + 1)) + 3 * (max 1 1 + 1) + 16))
    (htD : tD ≤ (nx + 2) * (8 * nx + 6 * (nx + 1) + 24))
    (htP1 : tP1 ≤ 2 * (k - 1 + 1) * (nx + 3 + 3 * (k - 1) + 15))
    (htB : tB ≤ s * (8 * pk + 20 * k + 15))
    (htW : tW ≤ 2 * (k - 1 + 1) * ((fx + 1) + 3 * (k - 1) + 10))
    (htQ1 : tQ1 ≤ 2 * (fx + 3) + 2)
    (htQ2 : tQ2 ≤ ((fx + 1) + 1) * (2 * (fx + 1) + 2 * 0 +
      2 * (0 + (fx + 1) * (max 1 1 + 1)) + 3 * (max 1 1 + 1) + 16) + 4)
    (htQ3 : tQ3 ≤ ((fx + 1) + 2) * (8 * (fx + 1) + 6 * fx + 24)) :
    tA + (tM + (tD + tP1)) + (tB + (tW + (tQ1 + (tQ2 + tQ3)))) ≤
      (100 * (C + cOut + k + 10) ^ 2 + 1000) * (nx + 10) ^ (2 * max d dOut + 3) := by
  let N := nx + 10
  let K := max d dOut
  let S := C + cOut + k + 10
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hN10 : 10 ≤ N := by dsimp [N]; omega
  have hN_powK : 1 ≤ N ^ K := Nat.one_le_pow K N hN1
  have hN_leK1 : N ≤ N ^ (K + 1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (show 1 ≤ K + 1 by omega)
  have hN_pow1 : N ^ K ≤ N ^ (K + 1) := Nat.pow_le_pow_right hN1 (Nat.le_succ K)
  have hPow1 : N ≤ N ^ (2 * K + 3) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (show 1 ≤ 2 * K + 3 by omega)
  have hPow2 : N ^ 2 ≤ N ^ (2 * K + 3) := Nat.pow_le_pow_right hN1 (by omega)
  have hPowK1 : N ^ (K + 1) ≤ N ^ (2 * K + 3) := Nat.pow_le_pow_right hN1 (by omega)
  have hPow2K2 : N ^ (2 * K + 2) ≤ N ^ (2 * K + 3) := Nat.pow_le_pow_right hN1 (by omega)
  have h1_K1 : 1 ≤ N ^ (K + 1) := Nat.one_le_pow (K + 1) N hN1
  have h1_2K2 : 1 ≤ N ^ (2 * K + 2) := Nat.one_le_pow (2 * K + 2) N hN1
  have hnx_N : nx ≤ N := by dsimp [N]; omega
  have hnx_K1 : nx ≤ N ^ (K + 1) := le_trans hnx_N hN_leK1
  have hdK : (nx + 2) ^ d ≤ N ^ K :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) d) (Nat.pow_le_pow_right hN1 (le_max_left d dOut))
  have hdOutK : (nx + 1) ^ dOut ≤ N ^ K :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) dOut) (Nat.pow_le_pow_right hN1 (le_max_right d dOut))
  have hsN : s ≤ C * N ^ K := le_trans hs (Nat.mul_le_mul_left C hdK)
  have hsK1 : s ≤ C * N ^ (K + 1) := le_trans hsN (Nat.mul_le_mul_left C hN_pow1)
  have hfxN : fx ≤ cOut * N ^ K := le_trans hfx (Nat.mul_le_mul_left cOut hdOutK)
  have hfxK1 : fx ≤ cOut * N ^ (K + 1) := le_trans hfxN (Nat.mul_le_mul_left cOut hN_pow1)
  have hfx_N1 : fx + 3 ≤ (cOut + 1) * N ^ (K + 1) := by
    have h3 : 3 ≤ N ^ (K + 1) := le_trans (by omega) hN_leK1
    rw [Nat.add_mul, Nat.one_mul]; clear * - h3 hfxK1; omega
  have hpk_bd : pk ≤ (C + 1) * N ^ (K + 1) := by
    rw [Nat.add_mul, Nat.one_mul]; clear * - hpk hnx_K1 hsK1; omega
  have hPow2K2_mul : N ^ (K + 1) * N ^ (K + 1) = N ^ (2 * K + 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have htA' : tA ≤ 20 * N ^ (2 * K + 3) := by
    have : tA ≤ 20 * N := by clear * - htA hnx_N hN10; dsimp [N] at *; omega
    exact le_trans this (Nat.mul_le_mul_left 20 hPow1)
  have htM' : tM ≤ 8 * N ^ (2 * K + 3) := by
    have hm1 : 2 * nx + 2 * 0 + 2 * (1 + nx * (max 1 1 + 1)) + 3 * (max 1 1 + 1) + 16 ≤ 8 * N := by
      rw [Nat.max_self]; clear * - hnx_N hN10; dsimp [N] at *; omega
    have hm := Nat.mul_le_mul (show nx + 1 ≤ N by clear * -; dsimp [N]; omega) hm1
    have hm2 : tM ≤ 8 * N ^ 2 := by
      calc tM ≤ N * (8 * N) := le_trans htM hm
        _ = 8 * N ^ 2 := by ring
    exact le_trans hm2 (Nat.mul_le_mul_left 8 hPow2)
  have htD' : tD ≤ 20 * N ^ (2 * K + 3) := by
    have hm1 : 8 * nx + 6 * (nx + 1) + 24 ≤ 20 * N := by
      clear * - hnx_N hN10; dsimp [N] at *; omega
    have hm := Nat.mul_le_mul (show nx + 2 ≤ N by clear * -; dsimp [N]; omega) hm1
    have hm2 : tD ≤ 20 * N ^ 2 := by
      calc tD ≤ N * (20 * N) := le_trans htD hm
        _ = 20 * N ^ 2 := by ring
    exact le_trans hm2 (Nat.mul_le_mul_left 20 hPow2)
  have htP1' : tP1 ≤ 8 * S ^ 2 * N ^ (2 * K + 3) := by
    have h1 : k - 1 + 1 ≤ S := by dsimp [S]; omega
    have h2 : nx + 3 + 3 * (k - 1) + 15 ≤ 4 * S * N := by
      have hk1 : 3 * (k - 1) + 18 ≤ 3 * S := by dsimp [S]; omega
      have hmul : 3 * S ≤ 3 * S * N := Nat.le_mul_of_pos_right _ hN1
      have hnxSN : nx ≤ 1 * S * N := by
        have hS1 : 1 ≤ S := by dsimp [S]; omega
        calc nx ≤ N := hnx_N
          _ = 1 * 1 * N := by ring
          _ ≤ 1 * S * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 1 hS1)
      have h13 : 1 * S * N + 3 * S * N = 4 * S * N := by ring
      omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
    have hmul : tP1 ≤ 8 * S ^ 2 * N := by
      calc tP1 ≤ 2 * (k - 1 + 1) * (nx + 3 + 3 * (k - 1) + 15) := htP1
        _ ≤ 2 * S * (4 * S * N) := hm
        _ = 8 * S ^ 2 * N := by ring
    exact le_trans hmul (Nat.mul_le_mul_left _ hPow1)
  have htB' : tB ≤ (8 * C * (C + 1) + 20 * C * k + 15 * C) * N ^ (2 * K + 3) := by
    have hk1 : 20 * k + 15 ≤ (20 * k + 15) * N ^ (K + 1) := Nat.le_mul_of_pos_right _ h1_K1
    have hp8 : 8 * pk ≤ (8 * (C + 1)) * N ^ (K + 1) := by
      have hm := Nat.mul_le_mul_left 8 hpk_bd
      rwa [← Nat.mul_assoc] at hm
    have h8 : 8 * pk + 20 * k + 15 ≤ (8 * (C + 1) + 20 * k + 15) * N ^ (K + 1) := by
      have hsum := Nat.add_le_add hp8 hk1
      rw [← Nat.add_mul] at hsum
      clear * - hsum; omega
    have hm := Nat.mul_le_mul hsK1 h8
    have hmul : tB ≤ (8 * C * (C + 1) + 20 * C * k + 15 * C) * N ^ (2 * K + 2) := by
      calc tB ≤ s * (8 * pk + 20 * k + 15) := htB
        _ ≤ C * N ^ (K + 1) * ((8 * (C + 1) + 20 * k + 15) * N ^ (K + 1)) := hm
        _ = (8 * C * (C + 1) + 20 * C * k + 15 * C) * (N ^ (K + 1) * N ^ (K + 1)) := by ring
        _ = (8 * C * (C + 1) + 20 * C * k + 15 * C) * N ^ (2 * K + 2) := by rw [hPow2K2_mul]
    exact le_trans hmul (Nat.mul_le_mul_left _ hPow2K2)
  have htW' : tW ≤ (2 * (k + 1) * (cOut + 1) + 6 * (k + 1) ^ 2 + 20 * (k + 1)) * N ^ (2 * K + 3) := by
    have h1 : (fx + 1) + 3 * (k - 1) + 10 ≤ (cOut + 1 + (3 * k + 10)) * N ^ (K + 1) := by
      have hkm : 3 * k + 10 ≤ (3 * k + 10) * N ^ (K + 1) := Nat.le_mul_of_pos_right _ h1_K1
      have hsum := Nat.add_le_add hfx_N1 hkm
      rw [← Nat.add_mul] at hsum
      clear * - hsum; omega
    have hk1 : k - 1 + 1 ≤ k + 1 := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk1) h1
    have hc : 2 * (k + 1) * (cOut + 1 + (3 * k + 10)) ≤
        2 * (k + 1) * (cOut + 1) + 6 * (k + 1) ^ 2 + 20 * (k + 1) := by
      have hk_sq : k ≤ k + 1 := Nat.le_succ k
      have hk_mul : 6 * (k + 1) * k ≤ 6 * (k + 1) ^ 2 := by
        calc 6 * (k + 1) * k ≤ 6 * (k + 1) * (k + 1) := Nat.mul_le_mul_left _ hk_sq
          _ = 6 * (k + 1) ^ 2 := by ring
      calc 2 * (k + 1) * (cOut + 1 + (3 * k + 10)) =
            2 * (k + 1) * (cOut + 1) + 6 * (k + 1) * k + 20 * (k + 1) := by ring
        _ ≤ 2 * (k + 1) * (cOut + 1) + 6 * (k + 1) ^ 2 + 20 * (k + 1) := by omega
    have hmul : tW ≤ (2 * (k + 1) * (cOut + 1) + 6 * (k + 1) ^ 2 + 20 * (k + 1)) * N ^ (K + 1) := by
      calc tW ≤ 2 * (k - 1 + 1) * ((fx + 1) + 3 * (k - 1) + 10) := htW
        _ ≤ 2 * (k + 1) * ((cOut + 1 + (3 * k + 10)) * N ^ (K + 1)) := hm
        _ = 2 * (k + 1) * (cOut + 1 + (3 * k + 10)) * N ^ (K + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hc
    exact le_trans hmul (Nat.mul_le_mul_left _ hPowK1)
  have htQ1' : tQ1 ≤ 4 * (cOut + 1) * N ^ (2 * K + 3) := by
    have hm : 2 * (fx + 3) ≤ 2 * (cOut + 1) * N ^ (K + 1) := by
      have h := Nat.mul_le_mul_left 2 hfx_N1
      rwa [← Nat.mul_assoc] at h
    have h2 : 2 ≤ 2 * (cOut + 1) * N ^ (K + 1) := by
      have ha : 1 ≤ cOut + 1 := by omega
      calc (2 : Nat) ≤ 2 * (1 * 1) := by decide
        _ ≤ 2 * ((cOut + 1) * N ^ (K + 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul ha h1_K1)
        _ = 2 * (cOut + 1) * N ^ (K + 1) := by ring
    have hq : tQ1 ≤ 4 * (cOut + 1) * N ^ (K + 1) := by
      calc tQ1 ≤ 2 * (fx + 3) + 2 := htQ1
        _ ≤ 2 * (cOut + 1) * N ^ (K + 1) + 2 * (cOut + 1) * N ^ (K + 1) := Nat.add_le_add hm h2
        _ = 4 * (cOut + 1) * N ^ (K + 1) := by ring
    exact le_trans hq (Nat.mul_le_mul_left _ hPowK1)
  have htQ2' : tQ2 ≤ 10 * (cOut + 1) ^ 2 * N ^ (2 * K + 3) := by
    have h1 : (fx + 1) + 1 ≤ (cOut + 1) * N ^ (K + 1) := by clear * - hfx_N1; omega
    have h2 : 2 * (fx + 1) + 2 * 0 + 2 * (0 + (fx + 1) * (max 1 1 + 1)) +
        3 * (max 1 1 + 1) + 16 ≤ 8 * (cOut + 1) * N ^ (K + 1) := by
      rw [Nat.max_self]
      have hm : 6 * (fx + 3) ≤ 6 * (cOut + 1) * N ^ (K + 1) := by
        have h := Nat.mul_le_mul_left 6 hfx_N1
        rwa [← Nat.mul_assoc] at h
      have h20 : 20 ≤ 2 * (cOut + 1) * N ^ (K + 1) := by
        have hN10_K1 : 10 ≤ N ^ (K + 1) := le_trans hN10 hN_leK1
        calc (20 : Nat) = 2 * (1 * 10) := by decide
          _ ≤ 2 * ((cOut + 1) * N ^ (K + 1)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul (show 1 ≤ cOut + 1 by omega) hN10_K1)
          _ = 2 * (cOut + 1) * N ^ (K + 1) := by ring
      have hsp : 8 * (cOut + 1) * N ^ (K + 1) =
          6 * (cOut + 1) * N ^ (K + 1) + 2 * (cOut + 1) * N ^ (K + 1) := by ring
      clear * - hm h20 hsp; omega
    have hm := Nat.mul_le_mul h1 h2
    have h4 : 4 ≤ 2 * (cOut + 1) ^ 2 * N ^ (2 * K + 2) := by
      have ha : 1 ≤ (cOut + 1) ^ 2 := Nat.one_le_pow 2 (cOut + 1) (by omega)
      have h10_2K2 : 10 ≤ N ^ (2 * K + 2) :=
        le_trans hN10 (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (show 1 ≤ 2 * K + 2 by omega))
      calc (4 : Nat) ≤ 2 * (1 * 10) := by decide
        _ ≤ 2 * ((cOut + 1) ^ 2 * N ^ (2 * K + 2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul ha h10_2K2)
        _ = 2 * (cOut + 1) ^ 2 * N ^ (2 * K + 2) := by ring
    have hmul : tQ2 ≤ 10 * (cOut + 1) ^ 2 * N ^ (2 * K + 2) := by
      calc tQ2 ≤ ((fx + 1) + 1) * (2 * (fx + 1) + 2 * 0 + 2 * (0 + (fx + 1) * (max 1 1 + 1)) +
              3 * (max 1 1 + 1) + 16) + 4 := htQ2
        _ ≤ (cOut + 1) * N ^ (K + 1) * (8 * (cOut + 1) * N ^ (K + 1)) +
              2 * (cOut + 1) ^ 2 * N ^ (2 * K + 2) := Nat.add_le_add hm h4
        _ = 8 * (cOut + 1) ^ 2 * (N ^ (K + 1) * N ^ (K + 1)) +
              2 * (cOut + 1) ^ 2 * N ^ (2 * K + 2) := by ring
        _ = 10 * (cOut + 1) ^ 2 * N ^ (2 * K + 2) := by rw [hPow2K2_mul]; ring
    exact le_trans hmul (Nat.mul_le_mul_left _ hPow2K2)
  have htQ3' : tQ3 ≤ 15 * (cOut + 1) ^ 2 * N ^ (2 * K + 3) := by
    have h1 : (fx + 1) + 2 ≤ (cOut + 1) * N ^ (K + 1) := by clear * - hfx_N1; omega
    have h2 : 8 * (fx + 1) + 6 * fx + 24 ≤ 15 * (cOut + 1) * N ^ (K + 1) := by
      have hm : 15 * (fx + 3) ≤ 15 * (cOut + 1) * N ^ (K + 1) := by
        have h := Nat.mul_le_mul_left 15 hfx_N1
        rwa [← Nat.mul_assoc] at h
      clear * - hm; omega
    have hm := Nat.mul_le_mul h1 h2
    have hmul : tQ3 ≤ 15 * (cOut + 1) ^ 2 * N ^ (2 * K + 2) := by
      calc tQ3 ≤ ((fx + 1) + 2) * (8 * (fx + 1) + 6 * fx + 24) := htQ3
        _ ≤ (cOut + 1) * N ^ (K + 1) * (15 * (cOut + 1) * N ^ (K + 1)) := hm
        _ = 15 * (cOut + 1) ^ 2 * (N ^ (K + 1) * N ^ (K + 1)) := by ring
        _ = 15 * (cOut + 1) ^ 2 * N ^ (2 * K + 2) := by rw [hPow2K2_mul]
    exact le_trans hmul (Nat.mul_le_mul_left _ hPow2K2)
  have hC_S : C ≤ S := by dsimp [S]; omega
  have hC1_S : C + 1 ≤ S := by dsimp [S]; omega
  have hk1_S : k + 1 ≤ S := by dsimp [S]; omega
  have hk_S : k ≤ S := by dsimp [S]; omega
  have hco1_S : cOut + 1 ≤ S := by dsimp [S]; omega
  have hS10 : 10 ≤ S := by dsimp [S]; omega
  have hS_sq : S ≤ S ^ 2 := by
    have : 1 ≤ S := by omega
    calc S = S * 1 := by ring
      _ ≤ S * S := Nat.mul_le_mul_left S this
      _ = S ^ 2 := by ring
  have hCC1 : 8 * C * (C + 1) + 20 * C * k + 15 * C ≤ 30 * S ^ 2 := by
    have h1 : 8 * C * (C + 1) ≤ 8 * S ^ 2 := by
      calc 8 * C * (C + 1) ≤ 8 * S * S := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hC_S) hC1_S
        _ = 8 * S ^ 2 := by ring
    have h2 : 20 * C * k ≤ 20 * S ^ 2 := by
      calc 20 * C * k ≤ 20 * S * S := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hC_S) hk_S
        _ = 20 * S ^ 2 := by ring
    have h3 : 15 * C ≤ 2 * S ^ 2 := by
      have hC_15 : 15 * C ≤ 15 * S := Nat.mul_le_mul_left 15 hC_S
      have h15_S : 15 ≤ 2 * S := by clear * - hS10; omega
      calc 15 * C ≤ 15 * S := hC_15
        _ ≤ (2 * S) * S := Nat.mul_le_mul_right S h15_S
        _ = 2 * S ^ 2 := by ring
    clear * - h1 h2 h3; omega
  have hk_S2 : 2 * (k + 1) * (cOut + 1) + 6 * (k + 1) ^ 2 + 20 * (k + 1) ≤ 10 * S ^ 2 := by
    have h1 : 2 * (k + 1) * (cOut + 1) ≤ 2 * S ^ 2 := by
      calc 2 * (k + 1) * (cOut + 1) ≤ 2 * S * S :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk1_S) hco1_S
        _ = 2 * S ^ 2 := by ring
    have h2 : 6 * (k + 1) ^ 2 ≤ 6 * S ^ 2 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hk1_S 2)
    have h3 : 20 * (k + 1) ≤ 2 * S ^ 2 := by
      have h20 : 20 ≤ 2 * S := by clear * - hS10; omega
      calc 20 * (k + 1) ≤ 20 * S := Nat.mul_le_mul_left 20 hk1_S
        _ ≤ (2 * S) * S := Nat.mul_le_mul_right S h20
        _ = 2 * S ^ 2 := by ring
    clear * - h1 h2 h3; omega
  have hco_S2 : (cOut + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hco1_S 2
  have hco_S : cOut + 1 ≤ S ^ 2 := le_trans hco1_S hS_sq
  have hsum_coef : 20 + 8 + 20 + 8 * S ^ 2 + (8 * C * (C + 1) + 20 * C * k + 15 * C) +
      (2 * (k + 1) * (cOut + 1) + 6 * (k + 1) ^ 2 + 20 * (k + 1)) + 4 * (cOut + 1) +
      10 * (cOut + 1) ^ 2 + 15 * (cOut + 1) ^ 2 ≤ 100 * S ^ 2 + 1000 := by
    clear * - hCC1 hk_S2 hco_S2 hco_S
    omega
  have hsum_lhs : tA + (tM + (tD + tP1)) + (tB + (tW + (tQ1 + (tQ2 + tQ3)))) ≤
      20 * N ^ (2 * K + 3) + 8 * N ^ (2 * K + 3) + 20 * N ^ (2 * K + 3) +
        8 * S ^ 2 * N ^ (2 * K + 3) +
        (8 * C * (C + 1) + 20 * C * k + 15 * C) * N ^ (2 * K + 3) +
        (2 * (k + 1) * (cOut + 1) + 6 * (k + 1) ^ 2 + 20 * (k + 1)) * N ^ (2 * K + 3) +
        4 * (cOut + 1) * N ^ (2 * K + 3) +
        10 * (cOut + 1) ^ 2 * N ^ (2 * K + 3) +
        15 * (cOut + 1) ^ 2 * N ^ (2 * K + 3) := by
    clear * - htA' htM' htD' htP1' htB' htW' htQ1' htQ2' htQ3'
    omega
  have hsum_fac : 20 * N ^ (2 * K + 3) + 8 * N ^ (2 * K + 3) + 20 * N ^ (2 * K + 3) +
        8 * S ^ 2 * N ^ (2 * K + 3) +
        (8 * C * (C + 1) + 20 * C * k + 15 * C) * N ^ (2 * K + 3) +
        (2 * (k + 1) * (cOut + 1) + 6 * (k + 1) ^ 2 + 20 * (k + 1)) * N ^ (2 * K + 3) +
        4 * (cOut + 1) * N ^ (2 * K + 3) +
        10 * (cOut + 1) ^ 2 * N ^ (2 * K + 3) +
        15 * (cOut + 1) ^ 2 * N ^ (2 * K + 3) =
      (20 + 8 + 20 + 8 * S ^ 2 + (8 * C * (C + 1) + 20 * C * k + 15 * C) +
        (2 * (k + 1) * (cOut + 1) + 6 * (k + 1) ^ 2 + 20 * (k + 1)) + 4 * (cOut + 1) +
        10 * (cOut + 1) ^ 2 + 15 * (cOut + 1) ^ 2) * N ^ (2 * K + 3) := by
    ring
  exact le_trans hsum_lhs (le_trans (le_of_eq hsum_fac) (Nat.mul_le_mul_right _ hsum_coef))

/-- Lift any `StackBlock k 1` (`0 < k`) computing `f` in polynomial stack transitions and
emptying registers `1..k-1` to a `PolyTimeBlockMap f`. -/
theorem stackBlock_to_polyTimeBlockMap {k : Nat} (hk : 0 < k) (B : StackBlock k 1)
    (f : Word → Word) (C d cOut dOut : Nat)
    (hflen : ∀ x : Word, (f x).length ≤ cOut * (x.length + 1) ^ dOut)
    (hspec : ∀ x : Word, ∃ s pk,
      s ≤ C * (x.length + 2) ^ d ∧
      StackExec k B (x :: List.replicate (k - 1) []) 0 (f x :: List.replicate (k - 1) []) s pk) :
    PolyTimeBlockMap f := by
  let prep0 : Block 1 :=
    (acrossFields1 1 pushTrueFieldBlock).seq ((mapScanWord 0 (fun b => [b])).seq dropFirstField)
  let prep : Block 1 := prep0.seq (appendTrueFields 1 (k - 1))
  let cleanup0 : Block 1 :=
    (wipeTrailingTrueFields (k - 1)).seq
      ((acrossFields1 1 pushEmptyField).seq ((mapTailWord 0 (fun b => [b])).seq dropFirstField))
  let full : Block 1 := prep.seq ((compileStackBlock k B).seq cleanup0)
  have hprep0_pos : 0 < prep0.len := by
    simp only [prep0, Block.seq_len, acrossFields1_len]
    exact Nat.add_pos_left (Nat.add_pos_right _ (Nat.add_pos_left pushTrueFieldBlock_len_pos _)) _
  have hprep_pos : 0 < prep.len := by
    simp only [prep, Block.seq_len]; exact Nat.add_pos_left hprep0_pos _
  have hfull_pos : 0 < full.len := by
    simp only [full, Block.seq_len]; exact Nat.add_pos_left hprep_pos _
  have hclean0_pos : 0 < cleanup0.len := by
    simp only [cleanup0, Block.seq_len]
    refine Nat.add_pos_right _ (Nat.add_pos_left ?_ _)
    simp only [acrossFields1_len, pushEmptyField_len]; omega
  let K := max d dOut
  let Bnd := 100 * (C + cOut + k + 10) ^ 2 + 1000
  have hflen_bnd : ∀ x : Word, (f x).length ≤ Bnd * (x.length + 1) ^ (2 * K + 3) := by
    intro x
    have h1 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow K (x.length + 1) (by omega)
    have hp1 : (x.length + 1) ^ dOut ≤ (x.length + 1) ^ K :=
      Nat.pow_le_pow_right (by omega) (le_max_right d dOut)
    have hp2 : (x.length + 1) ^ K ≤ (x.length + 1) ^ (2 * K + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hco : cOut ≤ Bnd := by
      have hsq : cOut ≤ (C + cOut + k + 10) ^ 2 :=
        Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (C + cOut + k + 10))
      omega
    exact Nat.le_trans (hflen x) (Nat.mul_le_mul hco (Nat.le_trans hp1 hp2))
  refine ⟨full, Bnd, 2 * K + 3, hfull_pos, hflen_bnd, fun {p base exits} L M hInst x => ?_⟩
  have hP := hInst.seq_left (Or.inl Nat.zero_lt_one)
  have hRest := hInst.seq_right
  have hC := hRest.seq_left (Or.inl Nat.zero_lt_one)
  have hQ := hRest.seq_right
  have iP0 := hP.seq_left (Or.inl Nat.zero_lt_one)
  have iP1 := hP.seq_right
  have iA := iP0.seq_left (Or.inl Nat.zero_lt_one)
  have iM := iP0.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have iD := iP0.seq_right.seq_right
  have iW := hQ.seq_left (Or.inl Nat.zero_lt_one)
  have iQ1 := hQ.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have iQ2 := hQ.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have iQ3 := hQ.seq_right.seq_right.seq_right
  have hposA : 0 < (acrossFields1 1 pushTrueFieldBlock).len := by
    rw [acrossFields1_len]; exact Nat.add_pos_right _ (Nat.add_pos_left pushTrueFieldBlock_len_pos _)
  have hposM : 0 < (mapScanWord 0 (fun b => [b])).len := by simp [mapScanWord]
  have hposD : 0 < dropFirstField.len := by simp [dropFirstField]
  have hposQ1 : 0 < (acrossFields1 1 pushEmptyField).len := by
    simp [acrossFields1, pushEmptyField]
  have hposQ2 : 0 < (mapTailWord 0 (fun b => [b])).len := by simp [mapTailWord]
  obtain ⟨tA, htA, eA⟩ :=
    acrossFields1_bound (B := pushTrueFieldBlock) (Bnd := 10) [x] iA
      (R := blanks M) (R' := encodeFields [[true]] ++ blanks (M - 1 - 1))
      (fun hB => by
        obtain ⟨tb, htb, eb⟩ := pushTrueFieldBlock_exec hB (leftStack [x] L) M
        exact ⟨tb, htb, by rw [entry_of_pos pushTrueFieldBlock_len_pos]; exact eb⟩)
  rw [show ([x] : List Word).length = 1 from rfl, entry_of_pos hposA, exits1_app,
    entry_seq, entry_of_pos hposM,
    show encodeFields [x] ++ (encodeFields [[true]] ++ blanks (M - 1 - 1)) =
      encodeFields (x :: ([] ++ [[true]])) ++ blanks (M - 1 - 1) by
        simp [encodeFields, List.append_assoc]] at eA
  obtain ⟨tM, M1, htM, eM⟩ := mapScanWord_exec [] (fun b => [b]) iM x [true] L (M - 1 - 1)
  have hflat : x.flatMap (fun b => [b]) = x := by
    clear * - ; induction x with | nil => rfl | cons b bs ih => simp only [List.flatMap_cons, List.singleton_append, ih]
  rw [hflat, show ([] ++ [[true]] : List Word) = [[true]] by rfl,
    show ([] ++ [[true] ++ x] : List Word) = [true :: x] by rfl] at eM
  rw [exits1_app, entry_of_pos hposD] at eM
  have heM_eq : encodeFields (x :: [true :: x]) = encodeFields [x, true :: x] := rfl
  rw [heM_eq] at eM
  obtain ⟨tD, M2, htD, eD⟩ := dropFirstField_exec iD x (true :: x) L M1
  rw [exits1_app, entry_of_pos (appendTrueFields_len_pos 1 (k - 1))] at eD
  obtain ⟨tP1, htP1, M3, hM3, eP1⟩ :=
    appendTrueFields_exec (k - 1) 1 [true :: x] rfl iP1 L M2
  rw [exits1_app, entry_seq, entry_of_pos (stackBlock_compile_len_pos k B)] at eP1
  obtain ⟨s, pk, hs, hex⟩ := hspec x
  have hlen0 : (x :: List.replicate (k - 1) ([] : Word)).length = k := by
    simp only [List.length_cons, List.length_replicate]; omega
  have hpk := (stackExec_len_pk hex hlen0).2.2
  have htot0 : regsTotalLen (x :: List.replicate (k - 1) []) = x.length := by
    have hrep0 : regsTotalLen (List.replicate (k - 1) ([] : Word)) = 0 := by
      clear * - ; generalize k - 1 = m; induction m with
      | zero => rfl | succ m ih => simp [List.replicate_succ, regsTotalLen, ih]
    simp [regsTotalLen, hrep0]
  obtain ⟨tB, htB, M4, hM4, eB⟩ := compileStackBlock_exec hex hlen0 hC L M3 hM3
  have hsw0 : stackWords (x :: List.replicate (k - 1) []) =
      [true :: x] ++ List.replicate (k - 1) [true] := by
    simp [stackWords, List.map_replicate]
  have hsw1 : stackWords (f x :: List.replicate (k - 1) []) =
      (true :: f x) :: List.replicate (k - 1) [true] := by
    simp [stackWords, List.map_replicate]
  rw [stStackTape_eq_encodeFields, hsw0] at eB
  rw [stStackTape_eq_encodeFields, hsw1] at eB
  rw [exits1_app] at eB
  have hclean_entry : entry cleanup0 (base + prep.len + (compileStackBlock k B).len) exits =
      entry (wipeTrailingTrueFields (k - 1))
        (base + prep.len + (compileStackBlock k B).len)
        (exits1 (entry ((acrossFields1 1 pushEmptyField).seq
          ((mapTailWord 0 fun b => [b]).seq dropFirstField))
          (base + prep.len + (compileStackBlock k B).len +
            (wipeTrailingTrueFields (k - 1)).len) exits)) := by
    dsimp only [cleanup0]
    rw [entry_seq]
  have htail_entry : entry ((acrossFields1 1 pushEmptyField).seq
      ((mapTailWord 0 fun b => [b]).seq dropFirstField))
      (base + prep.len + (compileStackBlock k B).len +
        (wipeTrailingTrueFields (k - 1)).len) exits =
      base + prep.len + (compileStackBlock k B).len +
        (wipeTrailingTrueFields (k - 1)).len := by
    rw [entry_seq, entry_of_pos hposQ1]
  rw [hclean_entry, htail_entry] at eB
  obtain ⟨tW, htW, M5, eW⟩ := wipeTrailingTrueFields_exec (k - 1) (true :: f x) iW L M4
  rw [exits1_app, entry_seq, entry_of_pos hposQ1] at eW
  obtain ⟨tQ1, htQ1, eQ1⟩ :=
    acrossFields1_bound (B := pushEmptyField) (Bnd := 2) [true :: f x] iQ1
      (R := blanks M5) (R' := encodeFields [[]] ++ blanks (M5 - 1))
      (fun hB => ⟨2, le_rfl, by rw [entry_of_pos (by simp [pushEmptyField])]; exact pushEmptyField_exec hB _ M5⟩)
  rw [show ([true :: f x] : List Word).length = 1 from rfl, entry_of_pos hposQ1,
    exits1_app, entry_seq, entry_of_pos hposQ2,
    show encodeFields [true :: f x] ++ (encodeFields [[]] ++ blanks (M5 - 1)) =
      encodeFields ((true :: f x) :: ([] ++ [[]])) ++ blanks (M5 - 1) by
        simp [encodeFields, List.append_assoc]] at eQ1
  obtain ⟨tQ2, M6, htQ2, eQ2⟩ := mapTailWord_exec [] (fun b => [b]) iQ2 (true :: f x) [] L (M5 - 1)
  have hflatF : (f x).flatMap (fun b => [b]) = f x := by
    clear * - ; induction (f x) with
      | nil => rfl
      | cons b bs ih => simp only [List.flatMap_cons, List.singleton_append, ih]
  simp only [List.tail_cons, hflatF, List.nil_append] at eQ2
  rw [exits1_app, entry_of_pos hposD] at eQ2
  have heQ2_eq : encodeFields ((true :: f x) :: [f x]) = encodeFields [true :: f x, f x] := rfl
  rw [heQ2_eq] at eQ2
  obtain ⟨tQ3, M7, htQ3, eQ3⟩ := dropFirstField_exec iQ3 (true :: f x) (f x) L M6
  have ePrep := execComp eA (execComp eM (execComp eD eP1))
  have eClean := execComp eW (execComp eQ1 (execComp eQ2 eQ3))
  have eB' : Executes (step p)
      (base + prep.len, L, none, encodeFields ([true :: x] ++ List.replicate (k - 1) [true]) ++ blanks M3)
      tB
      (entry (wipeTrailingTrueFields (k - 1)) (base + prep.len + (compileStackBlock k B).len)
        (exits1 (base + prep.len + (compileStackBlock k B).len + (wipeTrailingTrueFields (k - 1)).len)),
        L, none, encodeFields ((true :: f x) :: List.replicate (k - 1) [true]) ++ blanks M4) := by
    simpa only [show bmStep p = BinaryMachine.step p from funext (bmStep_eq_step p)] using eB
  have eAll := execComp ePrep (execComp eB' eClean)
  have hfc_x : fieldsCost [x] = x.length + 2 := by simp [fieldsCost]
  have hfc_tx : fieldsCost [true :: x] = x.length + 3 := by simp [fieldsCost]
  have hfc_tfx : fieldsCost [true :: f x] = (f x).length + 3 := by simp [fieldsCost]
  have hfc_nil : fieldsCost ([] : List Word) = 0 := rfl
  rw [hfc_x] at htA
  rw [hfc_nil] at htM
  rw [hfc_tx] at htP1
  rw [hfc_tfx] at htQ1
  rw [hfc_nil] at htQ2
  rw [htot0] at hpk
  simp only [List.length_cons] at htM htD htW htQ2 htQ3
  have htot_bd := stackBlock_poly_arith x.length (f x).length s pk k C d cOut dOut
    tA tM tD tP1 tB tW tQ1 tQ2 tQ3 (hflen x) hs hpk htA htM htD htP1 htB htW htQ1 htQ2 htQ3
  exact ⟨_, M7, htot_bd, eAll⟩


/-! ### Universal `BinaryMachine` Transducer Simulation on `StackBlock 24 1` -/

private def encSym : Symbol → Word
  | none => [false, false]
  | some false => [true, false]
  | some true => [true, true]

private def encSyms : List Symbol → Word
  | [] => []
  | s :: ss => encSym s ++ encSyms ss

private def symToWord : Symbol → Word
  | none => []
  | some false => [false]
  | some true => [true]

private theorem sb_pushSym (r : Fin 24) (s : Symbol) (st : SBState 24) :
    SB (match s with
      | none => sbSeq1 (.push r false) (.push r false)
      | some false => sbSeq1 (.push r false) (.push r true)
      | some true => sbSeq1 (.push r true) (.push r true))
      st 0 (sbUpd st r (encSym s ++ st r)) 2 := by
  cases s with
  | none =>
      have h := sb_seq1 (sb_push r false st) (sb_push r false (sbUpd st r (false :: st r)))
      simpa [encSym, sbUpd_self, sbUpd_override] using h
  | some b =>
      cases b
      · have h := sb_seq1 (sb_push r false st) (sb_push r true (sbUpd st r (false :: st r)))
        simpa [encSym, sbUpd_self, sbUpd_override] using h
      · have h := sb_seq1 (sb_push r true st) (sb_push r true (sbUpd st r (true :: st r)))
        simpa [encSym, sbUpd_self, sbUpd_override] using h

private def pushSymSB (r : Fin 24) (s : Symbol) : StackBlock 24 1 :=
  match s with
  | none => sbSeq1 (.push r false) (.push r false)
  | some false => sbSeq1 (.push r false) (.push r true)
  | some true => sbSeq1 (.push r true) (.push r true)

private theorem sb_pushSymSB (r : Fin 24) (s : Symbol) (st : SBState 24) :
    SB (pushSymSB r s) st 0 (sbUpd st r (encSym s ++ st r)) 2 :=
  sb_pushSym r s st

private def popSymToHeadSB (r rHd : Fin 24) : StackBlock 24 1 :=
  sbIfPop r .nop
    (sbIfPop r .nop .nop .nop)
    (sbIfPop r .nop (.push rHd false) (.push rHd true))

private theorem sb_popSymToHeadSB {r rHd : Fin 24} (hne : r ≠ rHd)
    (st : SBState 24) (hHd : st rHd = []) (ss : List Symbol)
    (hr : st r = encSyms ss) :
    SB (popSymToHeadSB r rHd) st 0
      (sbUpd (sbUpd st r (encSyms ss.tail)) rHd (symToWord (ss.head?.getD none))) 3 := by
  cases ss with
  | nil =>
      have hn : st r = [] := hr
      have heq : sbUpd (sbUpd st r (encSyms ([] : List Symbol).tail)) rHd
          (symToWord (([ ] : List Symbol).head?.getD none)) = st := by
        funext i; by_cases h1 : i = rHd <;> by_cases h2 : i = r <;>
          simp [sbUpd, h1, h2, hHd, hn, symToWord, encSyms]
      rw [heq]
      exact sb_weaken (sb_ifPop_empty hn (sb_nop st)) (by omega)
  | cons s tl =>
      cases s with
      | none =>
          have hcons : st r = false :: (false :: encSyms tl) := by simpa [encSyms, encSym] using hr
          have heq : sbUpd (sbUpd st r (encSyms (none :: tl).tail)) rHd
              (symToWord ((none :: tl).head?.getD none)) =
              sbUpd st r (encSyms tl) := by
            funext i; by_cases h1 : i = r <;> by_cases h2 : i = rHd <;>
              simp [sbUpd, h1, h2, hHd, hne, hne.symm, symToWord]
          rw [heq]
          dsimp only [popSymToHeadSB]
          have hpop := sb_ifPop_false (B0 := StackBlock.nop) (Bt := StackBlock.nop)
            (sbUpd_self st r (false :: encSyms tl))
            (sb_nop (sbUpd (sbUpd st r (false :: encSyms tl)) r (encSyms tl)))
          rw [sbUpd_override] at hpop
          exact sb_weaken (sb_ifPop_false hcons hpop) (by omega)
      | some b =>
          cases b
          · have hcons : st r = true :: (false :: encSyms tl) := by simpa [encSyms, encSym] using hr
            have h1 := sb_push rHd false (sbUpd st r (encSyms tl))
            have hrHd' : (sbUpd st r (encSyms tl)) rHd = [] := by rw [sbUpd_ne _ hne.symm, hHd]
            rw [hrHd'] at h1
            have heq : sbUpd (sbUpd st r (encSyms (some false :: tl).tail)) rHd
                (symToWord ((some false :: tl).head?.getD none)) =
                sbUpd (sbUpd st r (encSyms tl)) rHd [false] := by
              simp [symToWord]
            rw [heq]
            dsimp only [popSymToHeadSB]
            exact sb_weaken (sb_ifPop_true hcons
              (sb_ifPop_false (B0 := StackBlock.nop) (Bt := .push rHd true)
                (sbUpd_self st r (false :: encSyms tl))
                (by rw [sbUpd_override]; exact h1))) (by omega)
          · have hcons : st r = true :: (true :: encSyms tl) := by simpa [encSyms, encSym] using hr
            have h1 := sb_push rHd true (sbUpd st r (encSyms tl))
            have hrHd' : (sbUpd st r (encSyms tl)) rHd = [] := by rw [sbUpd_ne _ hne.symm, hHd]
            rw [hrHd'] at h1
            have heq : sbUpd (sbUpd st r (encSyms (some true :: tl).tail)) rHd
                (symToWord ((some true :: tl).head?.getD none)) =
                sbUpd (sbUpd st r (encSyms tl)) rHd [true] := by
              simp [symToWord]
            rw [heq]
            exact sb_weaken (sb_ifPop_true hcons (sb_ifPop_true (sbUpd_self st r (true :: encSyms tl))
              (by rw [sbUpd_override]; exact h1))) (by omega)

private def pushHeadWordSB (r : Fin 24) : Symbol → StackBlock 24 1
  | none => .nop
  | some false => .push r false
  | some true => .push r true

private theorem sb_pushHeadWordSB (r : Fin 24) (s : Symbol) (st : SBState 24) (hr : st r = []) :
    SB (pushHeadWordSB r s) st 0 (sbUpd st r (symToWord s)) 1 := by
  cases s with
  | none =>
      have heq : sbUpd st r (symToWord none) = st := by
        funext i; by_cases h : i = r <;> simp [sbUpd, h, hr, symToWord]
      rw [heq]; exact sb_nop st
  | some b =>
      cases b <;> simpa [pushHeadWordSB, symToWord, hr] using sb_push r _ st

private def execInstrSB (pLen : Nat) (hd : Symbol) (opt : Option Instruction) : StackBlock 24 2 :=
  match opt with
  | none => sbSeq1 (pushHeadWordSB 6 hd) (sbRet 0)
  | some (q', op) =>
      if q' < pLen then
        if op = 1 then
          sbSeq1 (pushSymSB 3 hd) (sbSeq1 (popSymToHeadSB 1 6)
            (sbSeq1 (sbPushWord 24 5 (List.replicate q' true)) (sbRet 1)))
        else if op = 2 then
          sbSeq1 (pushSymSB 1 hd) (sbSeq1 (popSymToHeadSB 3 6)
            (sbSeq1 (sbPushWord 24 5 (List.replicate q' true)) (sbRet 1)))
        else if op = 3 then
          sbSeq1 (sbPushWord 24 5 (List.replicate q' true)) (sbRet 1)
        else if op = 4 then
          sbSeq1 (.push 6 false) (sbSeq1 (sbPushWord 24 5 (List.replicate q' true)) (sbRet 1))
        else if op = 5 then
          sbSeq1 (.push 6 true) (sbSeq1 (sbPushWord 24 5 (List.replicate q' true)) (sbRet 1))
        else
          sbSeq1 (pushHeadWordSB 6 hd) (sbRet 0)
      else
        sbSeq1 (pushHeadWordSB 6 hd) (sbRet 0)

private def dispatchRowSB (pLen : Nat) (row : List Instruction) : StackBlock 24 2 :=
  sbIfPop 6
    (execInstrSB pLen none row[0]?)
    (execInstrSB pLen (some false) row[1]?)
    (execInstrSB pLen (some true) row[2]?)

private def dispatchStateSB (pLen : Nat) : List (List Instruction) → StackBlock 24 2
  | [] => sbRet 0
  | row :: rs => sbIfPop 5 (dispatchRowSB pLen row) (dispatchStateSB pLen rs) (dispatchStateSB pLen rs)

private theorem sb_execInstrSB (p : Program) (q : Nat) (hd : Symbol) (L R : List Symbol)
    (st : SBState 24)
    (h1 : st 1 = encSyms L) (h3 : st 3 = encSyms R) (h5 : st 5 = []) (h6 : st 6 = [])
    (opt : Option Instruction) (hopt : lookup p q hd = opt) :
    match (opt.bind fun ins =>
      if ins.1 < p.length then (BinaryMachine.action ins.2 (L, hd, R)).map (ins.1, ·) else none) with
    | none =>
        SB (execInstrSB p.length hd opt) st 0 (sbUpd st 6 (symToWord hd)) 2
    | some c' =>
        SB (execInstrSB p.length hd opt) st 1
          (sbUpd (sbUpd (sbUpd (sbUpd st 1 (encSyms c'.2.1)) 3 (encSyms c'.2.2.2))
            5 (List.replicate c'.1 true)) 6 (symToWord c'.2.2.1))
          (p.length + 10) := by
  have _ := hopt
  cases opt with
  | none =>
      dsimp only [execInstrSB, Option.bind]
      exact sb_seq1 (sb_pushHeadWordSB 6 hd st h6) (sb_ret 0 _)
  | some ins =>
      rcases ins with ⟨q', op⟩
      dsimp only [execInstrSB, Option.bind]
      by_cases hq' : q' < p.length
      · simp only [hq', ↓reduceIte]
        by_cases hop1 : op = 1
        · subst hop1
          simp only [↓reduceIte, BinaryMachine.action, Option.map_some]
          have s1 := sb_pushSymSB 3 hd st
          have s2 := sb_popSymToHeadSB (by decide : (1 : Fin 24) ≠ 6) (sbUpd st 3 (encSym hd ++ st 3))
            (by rw [sbUpd_ne _ (by decide), h6]) L (by rw [sbUpd_ne _ (by decide), h1])
          have s3 := sb_pushWord (k := 24) (5 : Fin 24) (List.replicate q' true)
            (sbUpd (sbUpd (sbUpd st 3 (encSym hd ++ st 3)) 1 (encSyms L.tail)) 6
              (symToWord (L.head?.getD none)))
          have heq : sbUpd (sbUpd (sbUpd (sbUpd st 3 (encSym hd ++ st 3)) 1 (encSyms L.tail)) 6
                (symToWord (L.head?.getD none))) 5
                (List.replicate q' true ++
                  (sbUpd (sbUpd (sbUpd st 3 (encSym hd ++ st 3)) 1 (encSyms L.tail)) 6
                    (symToWord (L.head?.getD none))) 5) =
              sbUpd (sbUpd (sbUpd (sbUpd st 1 (encSyms L.tail)) 3 (encSyms (hd :: R)))
                5 (List.replicate q' true)) 6 (symToWord (L.head?.getD none)) := by
            funext i
            have hi5 : (sbUpd (sbUpd (sbUpd st 3 (encSym hd ++ st 3)) 1 (encSyms L.tail)) 6
                (symToWord (L.head?.getD none))) 5 = [] := by
              rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), h5]
            rw [hi5, List.append_nil]
            by_cases a6 : i = 6; · subst a6; simp [sbUpd]
            by_cases a5 : i = 5; · subst a5; simp [sbUpd]
            by_cases a3 : i = 3; · subst a3; simp [sbUpd, h3, encSyms]
            by_cases a1 : i = 1; · subst a1; simp [sbUpd]
            simp [sbUpd, a6, a5, a3, a1]
          rw [heq] at s3
          have s4 := sb_seq1 s1 (sb_seq1 s2 (sb_seq1 s3 (sb_ret (1 : Fin 2) _)))
          exact sb_weaken s4 (by simp only [List.length_replicate]; omega)
        · by_cases hop2 : op = 2
          · subst hop2
            simp only [hop1, ↓reduceIte, BinaryMachine.action, Option.map_some]
            have s1 := sb_pushSymSB 1 hd st
            have s2 := sb_popSymToHeadSB (by decide : (3 : Fin 24) ≠ 6) (sbUpd st 1 (encSym hd ++ st 1))
              (by rw [sbUpd_ne _ (by decide), h6]) R (by rw [sbUpd_ne _ (by decide), h3])
            have s3 := sb_pushWord (k := 24) (5 : Fin 24) (List.replicate q' true)
              (sbUpd (sbUpd (sbUpd st 1 (encSym hd ++ st 1)) 3 (encSyms R.tail)) 6
                (symToWord (R.head?.getD none)))
            have heq : sbUpd (sbUpd (sbUpd (sbUpd st 1 (encSym hd ++ st 1)) 3 (encSyms R.tail)) 6
                  (symToWord (R.head?.getD none))) 5
                  (List.replicate q' true ++
                    (sbUpd (sbUpd (sbUpd st 1 (encSym hd ++ st 1)) 3 (encSyms R.tail)) 6
                      (symToWord (R.head?.getD none))) 5) =
                sbUpd (sbUpd (sbUpd (sbUpd st 1 (encSyms (hd :: L))) 3 (encSyms R.tail))
                  5 (List.replicate q' true)) 6 (symToWord (R.head?.getD none)) := by
              funext i
              have hi5 : (sbUpd (sbUpd (sbUpd st 1 (encSym hd ++ st 1)) 3 (encSyms R.tail)) 6
                  (symToWord (R.head?.getD none))) 5 = [] := by
                rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), h5]
              rw [hi5, List.append_nil]
              by_cases a6 : i = 6; · subst a6; simp [sbUpd]
              by_cases a5 : i = 5; · subst a5; simp [sbUpd]
              by_cases a3 : i = 3; · subst a3; simp [sbUpd]
              by_cases a1 : i = 1; · subst a1; simp [sbUpd, h1, encSyms]
              simp [sbUpd, a6, a5, a3, a1]
            rw [heq] at s3
            have s4 := sb_seq1 s1 (sb_seq1 s2 (sb_seq1 s3 (sb_ret (1 : Fin 2) _)))
            exact sb_weaken s4 (by simp only [List.length_replicate]; omega)
          · by_cases hop3 : op = 3
            · subst hop3
              simp only [hop1, hop2, ↓reduceIte, BinaryMachine.action, Option.map_some]
              have s3 := sb_pushWord (k := 24) (5 : Fin 24) (List.replicate q' true) st
              have heq : sbUpd st 5 (List.replicate q' true ++ st 5) =
                  sbUpd (sbUpd (sbUpd (sbUpd st 1 (encSyms L)) 3 (encSyms R))
                    5 (List.replicate q' true)) 6 (symToWord none) := by
                funext i
                by_cases a6 : i = 6; · subst a6; simp [sbUpd, h6, symToWord]
                by_cases a5 : i = 5; · subst a5; simp [sbUpd, h5]
                by_cases a3 : i = 3; · subst a3; simp [sbUpd, h3]
                by_cases a1 : i = 1; · subst a1; simp [sbUpd, h1]
                simp [sbUpd, a6, a5, a3, a1]
              rw [heq] at s3
              exact sb_weaken (sb_seq1 s3 (sb_ret (1 : Fin 2) _)) (by simp only [List.length_replicate]; omega)
            · by_cases hop4 : op = 4
              · subst hop4
                simp only [hop1, hop2, hop3, ↓reduceIte, BinaryMachine.action, Option.map_some]
                have s1 := sb_push (6 : Fin 24) false st
                rw [h6] at s1
                have s3 := sb_pushWord (k := 24) (5 : Fin 24) (List.replicate q' true) (sbUpd st 6 [false])
                have heq : sbUpd (sbUpd st 6 [false]) 5
                      (List.replicate q' true ++ (sbUpd st 6 [false]) 5) =
                    sbUpd (sbUpd (sbUpd (sbUpd st 1 (encSyms L)) 3 (encSyms R))
                      5 (List.replicate q' true)) 6 (symToWord (some false)) := by
                  funext i
                  have hi5 : (sbUpd st 6 [false]) 5 = [] := by rw [sbUpd_ne _ (by decide), h5]
                  rw [hi5, List.append_nil]
                  by_cases a6 : i = 6; · subst a6; simp [sbUpd, symToWord]
                  by_cases a5 : i = 5; · subst a5; simp [sbUpd]
                  by_cases a3 : i = 3; · subst a3; simp [sbUpd, h3]
                  by_cases a1 : i = 1; · subst a1; simp [sbUpd, h1]
                  simp [sbUpd, a6, a5, a3, a1]
                rw [heq] at s3
                exact sb_weaken (sb_seq1 s1 (sb_seq1 s3 (sb_ret (1 : Fin 2) _)))
                  (by simp only [List.length_replicate]; omega)
              · by_cases hop5 : op = 5
                · subst hop5
                  simp only [hop1, hop2, hop3, hop4, ↓reduceIte, BinaryMachine.action, Option.map_some]
                  have s1 := sb_push (6 : Fin 24) true st
                  rw [h6] at s1
                  have s3 := sb_pushWord (k := 24) (5 : Fin 24) (List.replicate q' true) (sbUpd st 6 [true])
                  have heq : sbUpd (sbUpd st 6 [true]) 5
                        (List.replicate q' true ++ (sbUpd st 6 [true]) 5) =
                      sbUpd (sbUpd (sbUpd (sbUpd st 1 (encSyms L)) 3 (encSyms R))
                        5 (List.replicate q' true)) 6 (symToWord (some true)) := by
                    funext i
                    have hi5 : (sbUpd st 6 [true]) 5 = [] := by rw [sbUpd_ne _ (by decide), h5]
                    rw [hi5, List.append_nil]
                    by_cases a6 : i = 6; · subst a6; simp [sbUpd, symToWord]
                    by_cases a5 : i = 5; · subst a5; simp [sbUpd]
                    by_cases a3 : i = 3; · subst a3; simp [sbUpd, h3]
                    by_cases a1 : i = 1; · subst a1; simp [sbUpd, h1]
                    simp [sbUpd, a6, a5, a3, a1]
                  rw [heq] at s3
                  exact sb_weaken (sb_seq1 s1 (sb_seq1 s3 (sb_ret (1 : Fin 2) _)))
                    (by simp only [List.length_replicate]; omega)
                · simp only [hop1, hop2, hop3, hop4, hop5, ↓reduceIte, BinaryMachine.action,
                    Option.map_none]
                  exact sb_seq1 (sb_pushHeadWordSB 6 hd st h6) (sb_ret 0 _)
      · simp only [hq', ↓reduceIte]
        exact sb_seq1 (sb_pushHeadWordSB 6 hd st h6) (sb_ret 0 _)

private theorem sb_dispatchRowSB (p : Program) (q : Nat) (row : List Instruction)
    (hrow : p[q]? = some row) (L : List Symbol) (hd : Symbol) (R : List Symbol)
    (st : SBState 24)
    (h1 : st 1 = encSyms L) (h3 : st 3 = encSyms R) (h5 : st 5 = [])
    (h6 : st 6 = symToWord hd) :
    match BinaryMachine.step p (q, L, hd, R) with
    | none =>
        SB (dispatchRowSB p.length row) st 0 st 3
    | some c' =>
        SB (dispatchRowSB p.length row) st 1
          (sbUpd (sbUpd (sbUpd (sbUpd st 1 (encSyms c'.2.1)) 3 (encSyms c'.2.2.2))
            5 (List.replicate c'.1 true)) 6 (symToWord c'.2.2.1))
          (p.length + 11) := by
  have hstep : BinaryMachine.step p (q, L, hd, R) =
      (BinaryMachine.lookup p q hd).bind fun ins =>
        if ins.1 < p.length then (BinaryMachine.action ins.2 (L, hd, R)).map (ins.1, ·) else none := rfl
  rw [hstep]
  cases hd with
  | none =>
      have hl : BinaryMachine.lookup p q none = row[0]? := by
        simp [BinaryMachine.lookup, hrow]
      have hsub := sb_execInstrSB p q none L R (sbUpd st 6 [])
        (by rw [sbUpd_ne _ (by decide), h1]) (by rw [sbUpd_ne _ (by decide), h3])
        (by rw [sbUpd_ne _ (by decide), h5]) (sbUpd_self _ _ _) row[0]? hl
      rw [hl]
      have h6_nil : st 6 = [] := h6
      have hst6 : sbUpd st 6 [] = st := by rw [← h6_nil]; exact sbUpd_eq_self st 6
      rw [hst6] at hsub
      cases hs : ((row[0]?).bind fun ins =>
          if ins.1 < p.length then (BinaryMachine.action ins.2 (L, none, R)).map (ins.1, ·) else none) with
      | none =>
          rw [hs] at hsub
          have heq : sbUpd st 6 (symToWord none) = st := by
            funext i; by_cases hi : i = 6 <;> simp [sbUpd, hi, h6, symToWord]
          rw [heq] at hsub
          exact sb_weaken (sb_ifPop_empty h6_nil hsub) (by omega)
      | some c' =>
          rw [hs] at hsub
          exact sb_weaken (sb_ifPop_empty h6_nil hsub) (by omega)
  | some b =>
      cases b
      · have hl : BinaryMachine.lookup p q (some false) = row[1]? := by
          simp [BinaryMachine.lookup, hrow]
        have hsub := sb_execInstrSB p q (some false) L R (sbUpd st 6 [])
          (by rw [sbUpd_ne _ (by decide), h1]) (by rw [sbUpd_ne _ (by decide), h3])
          (by rw [sbUpd_ne _ (by decide), h5]) (sbUpd_self _ _ _) row[1]? hl
        rw [hl]
        have h6f : st 6 = [false] := by simp [h6, symToWord]
        cases hs : ((row[1]?).bind fun ins =>
            if ins.1 < p.length then (BinaryMachine.action ins.2 (L, some false, R)).map (ins.1, ·) else none) with
        | none =>
            rw [hs] at hsub
            have heq : sbUpd (sbUpd st 6 []) 6 (symToWord (some false)) = st := by
              funext i; by_cases hi : i = 6 <;> simp [sbUpd, hi, h6f, symToWord]
            rw [heq] at hsub
            exact sb_weaken (sb_ifPop_false h6f hsub) (by omega)
        | some c' =>
            rw [hs] at hsub
            dsimp only at hsub
            have heq : ∀ w1 w3 w5 w6,
                sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st 6 []) 1 w1) 3 w3) 5 w5) 6 w6 =
                sbUpd (sbUpd (sbUpd (sbUpd st 1 w1) 3 w3) 5 w5) 6 w6 := by
              intro w1 w3 w5 w6; funext i
              by_cases a6 : i = 6; · subst a6; simp [sbUpd]
              by_cases a5 : i = 5; · subst a5; simp [sbUpd]
              by_cases a3 : i = 3; · subst a3; simp [sbUpd]
              by_cases a1 : i = 1; · subst a1; simp [sbUpd]
              simp [sbUpd, a6, a5, a3, a1]
            rw [heq] at hsub
            exact sb_weaken (sb_ifPop_false h6f hsub) (by omega)
      · have hl : BinaryMachine.lookup p q (some true) = row[2]? := by
          simp [BinaryMachine.lookup, hrow]
        have hsub := sb_execInstrSB p q (some true) L R (sbUpd st 6 [])
          (by rw [sbUpd_ne _ (by decide), h1]) (by rw [sbUpd_ne _ (by decide), h3])
          (by rw [sbUpd_ne _ (by decide), h5]) (sbUpd_self _ _ _) row[2]? hl
        rw [hl]
        have h6t : st 6 = [true] := by simp [h6, symToWord]
        cases hs : ((row[2]?).bind fun ins =>
            if ins.1 < p.length then (BinaryMachine.action ins.2 (L, some true, R)).map (ins.1, ·) else none) with
        | none =>
            rw [hs] at hsub
            have heq : sbUpd (sbUpd st 6 []) 6 (symToWord (some true)) = st := by
              funext i; by_cases hi : i = 6 <;> simp [sbUpd, hi, h6t, symToWord]
            rw [heq] at hsub
            exact sb_weaken (sb_ifPop_true h6t hsub) (by omega)
        | some c' =>
            rw [hs] at hsub
            dsimp only at hsub
            have heq : ∀ w1 w3 w5 w6,
                sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st 6 []) 1 w1) 3 w3) 5 w5) 6 w6 =
                sbUpd (sbUpd (sbUpd (sbUpd st 1 w1) 3 w3) 5 w5) 6 w6 := by
              intro w1 w3 w5 w6; funext i
              by_cases a6 : i = 6; · subst a6; simp [sbUpd]
              by_cases a5 : i = 5; · subst a5; simp [sbUpd]
              by_cases a3 : i = 3; · subst a3; simp [sbUpd]
              by_cases a1 : i = 1; · subst a1; simp [sbUpd]
              simp [sbUpd, a6, a5, a3, a1]
            rw [heq] at hsub
            exact sb_weaken (sb_ifPop_true h6t hsub) (by omega)

private theorem sb_dispatchStateSB (p : Program) :
    ∀ (off : Nat) (rows : List (List Instruction)) (_hrows : p.drop off = rows)
      (k : Nat) (L : List Symbol) (hd : Symbol) (R : List Symbol) (st : SBState 24)
      (_h1 : st 1 = encSyms L) (_h3 : st 3 = encSyms R) (_h5 : st 5 = List.replicate k true)
      (_h6 : st 6 = symToWord hd),
      match BinaryMachine.step p (off + k, L, hd, R) with
      | none =>
          ∃ st', (∀ i : Fin 24, i ≠ 5 → st' i = st i) ∧
            SB (dispatchStateSB p.length rows) st 0 st' (rows.length + 12)
      | some c' =>
          SB (dispatchStateSB p.length rows) st 1
            (sbUpd (sbUpd (sbUpd (sbUpd st 1 (encSyms c'.2.1)) 3 (encSyms c'.2.2.2))
              5 (List.replicate c'.1 true)) 6 (symToWord c'.2.2.1))
            (p.length + rows.length + 12)
  | off, [], hrows, k, L, hd, R, st, _, _, _, _ => by
      have hp : p[off + k]? = none := by
        apply List.getElem?_eq_none
        have hd_len : (p.drop off).length = 0 := by rw [hrows]; rfl
        rw [List.length_drop] at hd_len
        omega
      have hs : BinaryMachine.step p (off + k, L, hd, R) = none := by
        simp [BinaryMachine.step, BinaryMachine.lookup, hp]
      rw [hs]
      exact ⟨st, fun _ _ => rfl, sb_weaken (sb_ret 0 st) (by omega)⟩
  | off, row :: rs, hrows, k, L, hd, R, st, h1, h3, h5, h6 => by
      have hlt : off < p.length := by
        by_contra hge
        have heq : p.drop off = [] := List.drop_eq_nil_of_le (Nat.not_lt.mp hge)
        rw [heq] at hrows; cases hrows
      have hc := List.drop_eq_getElem_cons hlt
      have hinj := List.cons.inj (hc.symm.trans hrows)
      have hdrop : p.drop (off + 1) = rs := hinj.2
      have hp_off : p[off]? = some row := (List.getElem?_eq_getElem hlt).trans (congrArg some hinj.1)
      cases k with
      | zero =>
          simp only [Nat.add_zero]
          have h5e : st 5 = [] := by simpa using h5
          have hrow := sb_dispatchRowSB p off row hp_off L hd R st h1 h3 h5e h6
          cases hs : BinaryMachine.step p (off, L, hd, R) with
          | none =>
              rw [hs] at hrow
              exact ⟨st, fun _ _ => rfl,
                sb_weaken (sb_ifPop_empty h5e hrow) (by simp only [List.length_cons]; omega)⟩
          | some c' =>
              rw [hs] at hrow
              exact sb_weaken (sb_ifPop_empty h5e hrow) (by simp only [List.length_cons]; omega)
      | succ k' =>
          have h5c : st 5 = true :: List.replicate k' true := by
            simpa [List.replicate_succ] using h5
          have hih := sb_dispatchStateSB p (off + 1) rs hdrop k' L hd R (sbUpd st 5 (List.replicate k' true))
            (by rw [sbUpd_ne _ (by decide), h1]) (by rw [sbUpd_ne _ (by decide), h3])
            (sbUpd_self _ _ _) (by rw [sbUpd_ne _ (by decide), h6])
          rw [show off + 1 + k' = off + (k' + 1) by omega] at hih
          cases hs : BinaryMachine.step p (off + (k' + 1), L, hd, R) with
          | none =>
              rw [hs] at hih
              dsimp only at hih
              obtain ⟨st', hst', hsb⟩ := hih
              refine ⟨st', fun i hi => (hst' i hi).trans (sbUpd_ne _ hi _), ?_⟩
              exact sb_weaken (sb_ifPop_true h5c hsb) (by simp only [List.length_cons]; omega)
          | some c' =>
              rw [hs] at hih
              dsimp only at hih
              have heq : sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st 5 (List.replicate k' true))
                    1 (encSyms c'.2.1)) 3 (encSyms c'.2.2.2)) 5 (List.replicate c'.1 true))
                    6 (symToWord c'.2.2.1) =
                  sbUpd (sbUpd (sbUpd (sbUpd st 1 (encSyms c'.2.1)) 3 (encSyms c'.2.2.2))
                    5 (List.replicate c'.1 true)) 6 (symToWord c'.2.2.1) := by
                funext i
                by_cases a6 : i = 6; · subst a6; simp [sbUpd]
                by_cases a5 : i = 5; · subst a5; simp [sbUpd]
                by_cases a3 : i = 3; · subst a3; simp [sbUpd]
                by_cases a1 : i = 1; · subst a1; simp [sbUpd]
                simp [sbUpd, a6, a5, a3, a1]
              rw [heq] at hih
              exact sb_weaken (sb_ifPop_true h5c hih) (by simp only [List.length_cons]; omega)

private def simLoopSB (p : Program) : StackBlock 24 1 :=
  .loop (sbIfPop 7 (sbRet 0) (dispatchStateSB p.length p) (dispatchStateSB p.length p))

private theorem sb_simLoopSB (p : Program) (final : Config) (hf : BinaryMachine.step p final = none) :
    ∀ (t : Nat) (cfg : Config) (fuel : Nat), t ≤ fuel →
      Executes (BinaryMachine.step p) cfg t final →
      ∀ st : SBState 24,
        st 1 = encSyms cfg.2.1 → st 3 = encSyms cfg.2.2.2 →
        st 5 = List.replicate cfg.1 true → st 6 = symToWord cfg.2.2.1 →
        st 7 = List.replicate fuel true →
        ∃ st', (∀ i : Fin 24, i ≠ 1 → i ≠ 3 → i ≠ 5 → i ≠ 6 → i ≠ 7 → st' i = st i) ∧
          st' 6 = symToWord final.2.2.1 ∧ st' 3 = encSyms final.2.2.2 ∧
          SB (simLoopSB p) st 0 st' ((t + 1) * (2 * p.length + 20)) := by
  intro t
  induction t with
  | zero =>
      intro cfg fuel _ hex st h1 h3 h5 h6 h7
      cases hex
      cases fuel with
      | zero =>
          have h7e : st 7 = [] := by simpa using h7
          refine ⟨st, fun _ _ _ _ _ _ => rfl, h6, h3, ?_⟩
          exact sb_weaken (sb_loop_exit (sb_ifPop_empty h7e (sb_ret 0 st))) (by omega)
      | succ m =>
          have h7c : st 7 = true :: List.replicate m true := by simpa [List.replicate_succ] using h7
          have hds := sb_dispatchStateSB p 0 p rfl final.1 final.2.1 final.2.2.1 final.2.2.2
            (sbUpd st 7 (List.replicate m true))
            (by rw [sbUpd_ne _ (by decide), h1]) (by rw [sbUpd_ne _ (by decide), h3])
            (by rw [sbUpd_ne _ (by decide), h5]) (by rw [sbUpd_ne _ (by decide), h6])
          rw [Nat.zero_add, hf] at hds
          obtain ⟨st', hst', hsb⟩ := hds
          refine ⟨st', fun i a1 a3 a5 a6 a7 => by
              rw [hst' i a5, sbUpd_ne _ a7],
            by rw [hst' 6 (by decide), sbUpd_ne _ (by decide), h6],
            by rw [hst' 3 (by decide), sbUpd_ne _ (by decide), h3], ?_⟩
          exact sb_weaken (sb_loop_exit (sb_ifPop_true h7c hsb)) (by omega)
  | succ t' ih =>
      intro cfg fuel htf hex st h1 h3 h5 h6 h7
      cases hex with
      | next hstep hrest =>
          rename_i cfg'
          cases fuel with
          | zero => omega
          | succ m =>
              have h7c : st 7 = true :: List.replicate m true := by simpa [List.replicate_succ] using h7
              have hds := sb_dispatchStateSB p 0 p rfl cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2
                (sbUpd st 7 (List.replicate m true))
                (by rw [sbUpd_ne _ (by decide), h1]) (by rw [sbUpd_ne _ (by decide), h3])
                (by rw [sbUpd_ne _ (by decide), h5]) (by rw [sbUpd_ne _ (by decide), h6])
              rw [Nat.zero_add, hstep] at hds
              let st1 := sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st 7 (List.replicate m true))
                  1 (encSyms cfg'.2.1)) 3 (encSyms cfg'.2.2.2))
                5 (List.replicate cfg'.1 true)) 6 (symToWord cfg'.2.2.1)
              obtain ⟨st', hst', h6', h3', hloop⟩ := ih cfg' m (by omega) hrest st1
                (by simp [st1, sbUpd]) (by simp [st1, sbUpd]) (by simp [st1, sbUpd])
                (by simp [st1]) (by simp [st1])
              refine ⟨st', fun i a1 a3 a5 a6 a7 => by
                  rw [hst' i a1 a3 a5 a6 a7]
                  simp [st1, sbUpd, a1, a3, a5, a6, a7],
                h6', h3', ?_⟩
              exact sb_weaken (sb_loop_step
                (sb_ifPop_true (B0 := sbRet 0) (Bf := dispatchStateSB p.length p) h7c hds) hloop) (by
                have : (t' + 1 + 1) * (2 * p.length + 20) =
                    (2 * p.length + 20) + (t' + 1) * (2 * p.length + 20) := by ring
                omega)

private def extractLoopSB : StackBlock 24 1 :=
  .loop (sbIfPop 6 (sbRet 0)
    (sbSeq1 (.push 2 false) (sbSeq1 (popSymToHeadSB 3 6) (sbRet 1)))
    (sbSeq1 (.push 2 true) (sbSeq1 (popSymToHeadSB 3 6) (sbRet 1))))

private theorem sb_extractLoopSB :
    ∀ (R : List Symbol) (hd : Symbol) (acc : Word) (st : SBState 24),
      st 2 = acc.reverse → st 3 = encSyms R → st 6 = symToWord hd →
      ∃ rem : Word, rem.length ≤ (encSyms R).length ∧
        SB extractLoopSB st 0
          (sbUpd (sbUpd (sbUpd st 3 rem) 6 []) 2
            ((acc ++ match hd with | none => [] | some b => b :: readTapePrefix R).reverse))
          (8 * (R.length + 1)) := by
  intro R
  induction R with
  | nil =>
      intro hd acc st h2 h3 h6
      cases hd with
      | none =>
          have h6e : st 6 = [] := by simpa [symToWord] using h6
          have heq : sbUpd (sbUpd (sbUpd st 3 []) 6 []) 2 (List.reverse (acc ++ [])) = st := by
            funext i; by_cases a2 : i = 2; · subst a2; simp [sbUpd, h2]
            by_cases a6 : i = 6; · subst a6; simp [sbUpd, h6e]
            by_cases a3 : i = 3; · subst a3; simp [sbUpd, h3, encSyms]
            simp [sbUpd, a2, a6, a3]
          refine ⟨[], le_rfl, ?_⟩
          dsimp only
          rw [heq]
          exact sb_weaken (sb_loop_exit (sb_ifPop_empty h6e (sb_ret 0 st))) (by omega)
      | some b =>
          have hb : st 6 = [b] := by cases b <;> simp [h6, symToWord]
          let st1 := sbUpd st 6 []
          let st2 := sbUpd st1 2 (b :: st1 2)
          have hpop := sb_popSymToHeadSB (by decide : (3 : Fin 24) ≠ 6) st2
            (by simp [st2, st1, sbUpd]) [] (by simp [st2, st1, sbUpd, h3])
          let st3 := sbUpd (sbUpd st2 3 (encSyms ([] : List Symbol).tail)) 6
            (symToWord (([ ] : List Symbol).head?.getD none))
          have heq3 : st3 = sbUpd (sbUpd (sbUpd st 3 []) 6 []) 2 (b :: acc.reverse) := by
            funext i
            by_cases a2 : i = 2; · subst a2; simp [st3, st2, st1, sbUpd, h2]
            by_cases a6 : i = 6; · subst a6; simp [st3, st2, st1, sbUpd, symToWord]
            by_cases a3 : i = 3; · subst a3; simp [st3, st2, st1, sbUpd, encSyms]
            simp [st3, st2, st1, sbUpd, a2, a6, a3]
          have h3_6 : st3 6 = [] := by simp [heq3, sbUpd]
          have eExit : SB extractLoopSB st3 0 st3 2 :=
            sb_loop_exit (sb_ifPop_empty h3_6 (sb_ret 0 st3))
          have eStep : SB extractLoopSB st 0 st3 8 := by
            have ePush := sb_push (2 : Fin 24) b st1
            have eBody := sb_seq1 ePush (sb_seq1 hpop (sb_ret (1 : Fin 2) _))
            cases b
            · exact sb_weaken (sb_loop_step (sb_ifPop_false hb eBody) eExit) (by omega)
            · exact sb_weaken (sb_loop_step (sb_ifPop_true hb eBody) eExit) (by omega)
          refine ⟨[], le_rfl, ?_⟩
          have hfin : (acc ++ b :: readTapePrefix []).reverse = b :: acc.reverse := by
            simp [readTapePrefix]
          rw [hfin, ← heq3]
          exact sb_weaken eStep (by omega)
  | cons s tl ih =>
      intro hd acc st h2 h3 h6
      cases hd with
      | none =>
          have h6e : st 6 = [] := by simpa [symToWord] using h6
          have heq : sbUpd (sbUpd (sbUpd st 3 (encSyms (s :: tl))) 6 []) 2
              ((acc ++ ([] : Word)).reverse) = st := by
            funext i; by_cases a2 : i = 2; · subst a2; simp [sbUpd, h2]
            by_cases a6 : i = 6; · subst a6; simp [sbUpd, h6e]
            by_cases a3 : i = 3; · subst a3; simp [sbUpd, h3]
            simp [sbUpd, a2, a6, a3]
          refine ⟨encSyms (s :: tl), le_rfl, ?_⟩
          dsimp only
          rw [heq]
          exact sb_weaken (sb_loop_exit (sb_ifPop_empty h6e (sb_ret 0 st))) (by omega)
      | some b =>
          have hb : st 6 = [b] := by cases b <;> simp [h6, symToWord]
          let st1 := sbUpd st 6 []
          let st2 := sbUpd st1 2 (b :: st1 2)
          have hpop := sb_popSymToHeadSB (by decide : (3 : Fin 24) ≠ 6) st2
            (by simp [st2, st1, sbUpd]) (s :: tl) (by simp [st2, st1, sbUpd, h3])
          let st3 := sbUpd (sbUpd st2 3 (encSyms tl)) 6 (symToWord s)
          obtain ⟨rem, hrem_le, eRest⟩ := ih s (acc ++ [b]) st3
            (by simp [st3, st2, st1, sbUpd, h2])
            (by simp [st3])
            (by simp [st3])
          have hrem_le' : rem.length ≤ (encSyms (s :: tl)).length := by
            have : (encSyms tl).length ≤ (encSyms (s :: tl)).length := by simp [encSyms]
            exact le_trans hrem_le this
          cases s with
          | none =>
              dsimp only at eRest ⊢
              have hfin_st : sbUpd (sbUpd (sbUpd st3 3 rem) 6 []) 2 ((acc ++ [b] ++ []).reverse) =
                  sbUpd (sbUpd (sbUpd st 3 rem) 6 []) 2
                    ((acc ++ (b :: readTapePrefix (none :: tl))).reverse) := by
                simp only [readTapePrefix, List.append_nil]
                funext i
                by_cases a2 : i = 2; · subst a2; simp [sbUpd]
                by_cases a6 : i = 6; · subst a6; simp [sbUpd]
                by_cases a3 : i = 3; · subst a3; simp [sbUpd]
                simp [st3, st2, st1, sbUpd, a2, a6, a3]
              rw [hfin_st] at eRest
              refine ⟨rem, hrem_le', ?_⟩
              have ePush := sb_push (2 : Fin 24) b st1
              have eBody := sb_seq1 ePush (sb_seq1 hpop (sb_ret (1 : Fin 2) _))
              cases b
              · exact sb_weaken (sb_loop_step (sb_ifPop_false hb eBody) eRest) (by simp; omega)
              · exact sb_weaken (sb_loop_step (sb_ifPop_true hb eBody) eRest) (by simp; omega)
          | some b' =>
              dsimp only at eRest ⊢
              have hfin_st : sbUpd (sbUpd (sbUpd st3 3 rem) 6 []) 2
                    ((acc ++ [b] ++ (b' :: readTapePrefix tl)).reverse) =
                  sbUpd (sbUpd (sbUpd st 3 rem) 6 []) 2
                    ((acc ++ (b :: readTapePrefix (some b' :: tl))).reverse) := by
                simp only [readTapePrefix, List.append_assoc, List.cons_append, List.nil_append]
                funext i
                by_cases a2 : i = 2; · subst a2; simp [sbUpd]
                by_cases a6 : i = 6; · subst a6; simp [sbUpd]
                by_cases a3 : i = 3; · subst a3; simp [sbUpd]
                simp [st3, st2, st1, sbUpd, a2, a6, a3]
              rw [hfin_st] at eRest
              refine ⟨rem, hrem_le', ?_⟩
              have ePush := sb_push (2 : Fin 24) b st1
              have eBody := sb_seq1 ePush (sb_seq1 hpop (sb_ret (1 : Fin 2) _))
              cases b
              · exact sb_weaken (sb_loop_step (sb_ifPop_false hb eBody) eRest) (by simp; omega)
              · exact sb_weaken (sb_loop_step (sb_ifPop_true hb eBody) eRest) (by simp; omega)

private def extractTapeWordSB : StackBlock 24 1 :=
  sbSeq1 extractLoopSB (sbSeq1 (sbRevInto 24 2 0) (sbClear 24 3))

private theorem sb_extractTapeWordSB (R : List Symbol) (hd : Symbol) (st : SBState 24)
    (h0 : st 0 = []) (h2 : st 2 = []) (h3 : st 3 = encSyms R) (h6 : st 6 = symToWord hd) :
    SB extractTapeWordSB st 0
      (sbUpd (sbUpd (sbUpd (sbUpd st 3 []) 6 []) 2 []) 0 (tapeWord ([], hd, R)))
      (8 * (R.length + 1) + 4 * (R.length + 2) + 8 * (R.length + 2) + 10) := by
  have e1 := sb_extractLoopSB R hd [] st (by simp [h2]) h3 h6
  obtain ⟨rem, hrem_le, hsb1⟩ := e1
  let st1 := sbUpd (sbUpd (sbUpd st 3 rem) 6 []) 2
    ((match hd with | none => [] | some b => b :: readTapePrefix R).reverse)
  have eRev := sb_revInto (by decide : (2 : Fin 24) ≠ 0) st1
  have hst1_2 : (st1 2).length ≤ R.length + 1 := by
    have hr_le : (readTapePrefix R).length ≤ R.length := by
      clear * - ; induction R with | nil => simp [readTapePrefix] | cons s tl ih =>
        cases s with | none => simp [readTapePrefix] | some _ => simp [readTapePrefix]; omega
    simp only [st1, sbUpd_self, List.length_reverse]
    cases hd with
    | none => simp
    | some _ => simp; omega
  have heq2 : sbUpd (sbUpd st1 2 []) 0 ((st1 2).reverse ++ st1 0) =
      sbUpd (sbUpd (sbUpd (sbUpd st 3 rem) 6 []) 2 []) 0 (tapeWord ([], hd, R)) := by
    have h0_1 : st1 0 = [] := by simp [st1, sbUpd, h0]
    rw [h0_1, List.append_nil]
    have hrev2 : (st1 2).reverse = tapeWord ([], hd, R) := by
      simp only [st1, sbUpd_self, List.reverse_reverse]
      cases hd with
      | none => rfl
      | some _ => rfl
    rw [hrev2]
    funext i
    by_cases a0 : i = 0; · subst a0; simp [sbUpd]
    by_cases a2 : i = 2; · subst a2; simp [sbUpd]
    simp [st1, sbUpd, a0, a2]
  rw [heq2] at eRev
  let st2 := sbUpd (sbUpd (sbUpd (sbUpd st 3 rem) 6 []) 2 []) 0 (tapeWord ([], hd, R))
  have eClr := sb_clear (3 : Fin 24) st2
  have hst2_3 : (st2 3).length ≤ 2 * R.length := by
    have hlen_enc : (encSyms R).length = 2 * R.length := by
      clear * - ; induction R with | nil => rfl | cons s tl ih =>
        cases s with
        | none => simp [encSyms, encSym, ih]; omega
        | some b => cases b <;> (simp [encSyms, encSym, ih]; omega)
    have : st2 3 = rem := by simp [st2, sbUpd]
    rw [this]; exact le_trans hrem_le (le_of_eq hlen_enc)
  have heq3 : sbUpd st2 3 [] =
      sbUpd (sbUpd (sbUpd (sbUpd st 3 []) 6 []) 2 []) 0 (tapeWord ([], hd, R)) := by
    funext i
    by_cases a3 : i = 3; · subst a3; simp [st2, sbUpd]
    by_cases a0 : i = 0; · subst a0; simp [st2, sbUpd]
    by_cases a2 : i = 2; · subst a2; simp [st2, sbUpd]
    by_cases a6 : i = 6; · subst a6; simp [st2, sbUpd]
    simp [st2, sbUpd, a3, a0, a2, a6]
  rw [heq3] at eClr
  exact sb_weaken (sb_seq1 hsb1 (sb_seq1 eRev eClr)) (by omega)

private def pushTailAsSymsSB : StackBlock 24 1 :=
  .loop (sbIfPop 2 (sbRet 0)
    (sbSeq1 (pushSymSB 3 (some false)) (sbRet 1))
    (sbSeq1 (pushSymSB 3 (some true)) (sbRet 1)))

private theorem sb_pushTailAsSymsSB :
    ∀ (u : Word) (R : List Symbol) (st : SBState 24),
      st 2 = u → st 3 = encSyms R →
      SB pushTailAsSymsSB st 0
        (sbUpd (sbUpd st 2 []) 3 (encSyms (u.reverse.map some ++ R)))
        (4 * (u.length + 1)) := by
  intro u
  induction u with
  | nil =>
      intro R st h2 h3
      have heq : sbUpd (sbUpd st 2 []) 3 (encSyms (([] : Word).reverse.map some ++ R)) = st := by
        funext i; by_cases a3 : i = 3; · subst a3; simp [sbUpd, h3]
        by_cases a2 : i = 2; · subst a2; simp [sbUpd, h2]
        simp [sbUpd, a3, a2]
      rw [heq]
      exact sb_weaken (sb_loop_exit (sb_ifPop_empty h2 (sb_ret 0 st))) (by omega)
  | cons b tl ih =>
      intro R st h2 h3
      let st1 := sbUpd st 2 tl
      have ePush := sb_pushSymSB 3 (some b) st1
      have h3' : st1 3 = encSyms R := by simp [st1, h3]
      rw [h3'] at ePush
      have eNext := ih (some b :: R) (sbUpd st1 3 (encSym (some b) ++ encSyms R))
        (by simp [st1, sbUpd]) rfl
      have heq_f : sbUpd (sbUpd (sbUpd st1 3 (encSym (some b) ++ encSyms R)) 2 []) 3
          (encSyms (tl.reverse.map some ++ (some b :: R))) =
          sbUpd (sbUpd st 2 []) 3 (encSyms ((b :: tl).reverse.map some ++ R)) := by
        funext i
        by_cases a3 : i = 3
        · subst a3; simp [sbUpd, List.reverse_cons, List.map_append, List.append_assoc]
        · by_cases a2 : i = 2; · subst a2; simp [sbUpd]
          simp [st1, sbUpd, a3, a2]
      rw [heq_f] at eNext
      have eBody := sb_seq1 ePush (sb_ret (1 : Fin 2) _)
      cases b
      · exact sb_weaken (sb_loop_step (sb_ifPop_false h2 eBody) eNext) (by simp; omega)
      · exact sb_weaken (sb_loop_step (sb_ifPop_true h2 eBody) eNext) (by simp; omega)

private def initTapeFromInputSB : StackBlock 24 1 :=
  sbIfPop 0 .nop
    (sbSeq1 (.push 6 false) (sbSeq1 (sbRevInto 24 0 2) pushTailAsSymsSB))
    (sbSeq1 (.push 6 true) (sbSeq1 (sbRevInto 24 0 2) pushTailAsSymsSB))

private theorem sb_initTapeFromInputSB (x : Word) (st : SBState 24)
    (h0 : st 0 = x) (h2 : st 2 = []) (h3 : st 3 = []) (h6 : st 6 = []) :
    SB initTapeFromInputSB st 0
      (sbUpd (sbUpd (sbUpd st 0 []) 6 (symToWord (BinaryMachine.initial x).2.2.1))
        3 (encSyms (BinaryMachine.initial x).2.2.2))
      (8 * (x.length + 1)) := by
  cases x with
  | nil =>
      have heq : sbUpd (sbUpd (sbUpd st 0 []) 6 (symToWord (BinaryMachine.initial []).2.2.1))
          3 (encSyms (BinaryMachine.initial []).2.2.2) = st := by
        funext i
        by_cases a3 : i = 3; · subst a3; simp [sbUpd, BinaryMachine.initial, encSyms, h3]
        by_cases a6 : i = 6; · subst a6; simp [sbUpd, BinaryMachine.initial, symToWord, h6]
        by_cases a0 : i = 0; · subst a0; simp [sbUpd, h0]
        simp [sbUpd, a3, a6, a0]
      rw [heq]
      exact sb_weaken (sb_ifPop_empty h0 (sb_nop st)) (by omega)
  | cons b tl =>
      let st0 := sbUpd st 0 tl
      have eP6 := sb_push (6 : Fin 24) b st0
      rw [show st0 6 = [] by simp [st0, h6]] at eP6
      let st1 := sbUpd st0 6 [b]
      have eRev := sb_revInto (by decide : (0 : Fin 24) ≠ 2) st1
      rw [show st1 0 = tl by simp [st1, st0, sbUpd],
        show st1 2 = [] by simp [st1, st0, sbUpd, h2], List.append_nil] at eRev
      let st2 := sbUpd (sbUpd st1 0 []) 2 tl.reverse
      have ePush := sb_pushTailAsSymsSB tl.reverse [] st2
        (by simp [st2]) (by simp [st2, st1, st0, sbUpd, h3, encSyms])
      have heq_f : sbUpd (sbUpd st2 2 []) 3 (encSyms (tl.reverse.reverse.map some ++ [])) =
          sbUpd (sbUpd (sbUpd st 0 []) 6 (symToWord (BinaryMachine.initial (b :: tl)).2.2.1))
            3 (encSyms (BinaryMachine.initial (b :: tl)).2.2.2) := by
        simp only [List.reverse_reverse, List.append_nil, BinaryMachine.initial,
          List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons, symToWord]
        funext i
        by_cases a3 : i = 3; · subst a3; simp [sbUpd]
        by_cases a6 : i = 6; · subst a6; cases b <;> simp [st2, st1, sbUpd]
        by_cases a0 : i = 0; · subst a0; simp [st2, st1, st0, sbUpd]
        by_cases a2 : i = 2; · subst a2; simp [st2, sbUpd, h2]
        simp [st2, st1, st0, sbUpd, a3, a6, a0, a2]
      rw [heq_f] at ePush
      have eBody := sb_seq1 eP6 (sb_seq1 eRev ePush)
      cases b
      · exact sb_weaken (sb_ifPop_false h0 eBody) (by simp; omega)
      · exact sb_weaken (sb_ifPop_true h0 eBody) (by simp; omega)

private theorem readTapePrefix_length_le (R : List Symbol) :
    (readTapePrefix R).length ≤ R.length := by
  induction R with
  | nil => simp [readTapePrefix]
  | cons s tl ih =>
      cases s with
      | none => simp [readTapePrefix]
      | some _ => simp [readTapePrefix]; omega

private theorem action_right_length_le (op : Nat) (L : List Symbol) (hd : Symbol) (R : List Symbol)
    {td : TapeData} (h : action op (L, hd, R) = some td) :
    td.2.2.length ≤ R.length + 1 := by
  dsimp only [BinaryMachine.action] at h
  by_cases h1 : op = 1
  · subst h1; simp only [↓reduceIte, Option.some.injEq] at h; subst h
    simp [BinaryMachine.left]
  · by_cases h2 : op = 2
    · subst h2; simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
      cases R with
      | nil => simp [BinaryMachine.right]
      | cons _ _ => simp [BinaryMachine.right]; omega
    · by_cases h3 : op = 3
      · subst h3; simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h; subst h
        exact Nat.le_succ _
      · by_cases h4 : op = 4
        · subst h4; simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at h; subst h
          simp [BinaryMachine.write]
        · by_cases h5 : op = 5
          · subst h5; simp only [h1, h2, h3, h4, ↓reduceIte, Option.some.injEq] at h; subst h
            simp [BinaryMachine.write]
          · simp [h1, h2, h3, h4, h5] at h

private theorem executes_right_length_le (prog : Program) :
    ∀ {c final : Config} {t : Nat}, Executes (step prog) c t final →
      final.2.2.2.length ≤ c.2.2.2.length + t
  | _, _, _, .refl _ => by omega
  | c, final, _ + 1, .next hs hrest => by
      have ih := executes_right_length_le prog hrest
      dsimp only [BinaryMachine.step] at hs
      cases hl : BinaryMachine.lookup prog c.1 c.2.2.1 with
      | none => simp [hl] at hs
      | some ins =>
          simp only [hl, Option.bind] at hs
          split_ifs at hs with hq
          rcases Option.map_eq_some_iff.mp hs with ⟨td, hact, heq⟩
          have htd := action_right_length_le ins.2 c.2.1 c.2.2.1 c.2.2.2 hact
          subst heq
          dsimp only at ih
          omega

private theorem reg_length_le_regsTotalLen :
    ∀ (regs : List Word) (i : Nat), (regs[i]?.getD []).length ≤ regsTotalLen regs
  | [], _ => by simp [regsTotalLen]
  | w :: ws, 0 => by simp [regsTotalLen]
  | w :: ws, i + 1 => by
      have ih := reg_length_le_regsTotalLen ws i
      simp only [List.getElem?_cons_succ, regsTotalLen]
      omega

private theorem totalLen_init_24 (x : Word) :
    totalLen (fun i : Fin 24 => if i.val = 0 then x else []) = x.length := by
  dsimp only [totalLen, stoList]
  have hf : List.finRange 24 =
      ⟨0, by decide⟩ :: (List.finRange 23).map Fin.succ := by decide
  rw [hf, List.map_cons, List.map_cons, List.sum_cons]
  have hzero : (List.map (fun a : Word => a.length)
      (List.map (fun i : Fin 24 => if i.val = 0 then x else [])
        ((List.finRange 23).map Fin.succ))).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha
    rw [List.mem_map] at ha; rcases ha with ⟨w, hw, rfl⟩
    rw [List.mem_map] at hw; rcases hw with ⟨i, hi, rfl⟩
    rw [List.mem_map] at hi; rcases hi with ⟨j, _, rfl⟩
    simp
  rw [hzero]; simp

private theorem sb_reg_length_le {k m : Nat} {B : StackBlock k m} {st st' : SBState k}
    {q : Fin m} {bd : Nat} (h : SB B st q st' bd) (r : Fin k) :
    (st' r).length ≤ totalLen st + bd := by
  obtain ⟨s, pk, hs, hex⟩ := h
  have hlen := (stackExec_len_pk hex List.length_ofFn).2.1
  have hreg := reg_length_le_regsTotalLen (List.ofFn st') r.val
  simp only [List.getElem?_ofFn, r.isLt, ↓reduceDIte, Option.getD_some, Fin.eta] at hreg
  have htot_eq : ∀ s0 : SBState k, regsTotalLen (List.ofFn s0) = totalLen s0 := by
    intro s0
    dsimp only [totalLen, stoList]
    have hmap : List.ofFn s0 = List.map s0 (List.finRange k) := List.ofFn_eq_map
    rw [hmap]
    generalize List.map s0 (List.finRange k) = ws
    induction ws with | nil => rfl | cons z zs ih => simp [regsTotalLen, ih]
  rw [htot_eq st, htot_eq st'] at hlen
  rw [htot_eq st'] at hreg
  clear * - hlen hreg hs
  omega

private theorem bmTransducer_poly_arith (nx finLen initLen t c k pLen w1 w5 w7 s : Nat)
    (ht : t ≤ c * (nx + 1) ^ k) (hfin_len : finLen ≤ initLen + t) (hinit_len : initLen ≤ nx + 2)
    (hw1 : w1 ≤ nx + ((k + 1) * ((nx + 1) ^ k * (7 * (nx + 1) + 14) + 5) +
      c * (7 * (nx + 1) ^ k + 7) + 6 * (nx + 1) ^ k + 10 * nx + 30 +
      (8 * (nx + 1) + ((t + 1) * (2 * pLen + 20) +
        (8 * (finLen + 1) + 4 * (finLen + 2) + 8 * (finLen + 2) + 10)))))
    (hw5 : w5 ≤ nx + ((k + 1) * ((nx + 1) ^ k * (7 * (nx + 1) + 14) + 5) +
      c * (7 * (nx + 1) ^ k + 7) + 6 * (nx + 1) ^ k + 10 * nx + 30 +
      (8 * (nx + 1) + ((t + 1) * (2 * pLen + 20) +
        (8 * (finLen + 1) + 4 * (finLen + 2) + 8 * (finLen + 2) + 10)))))
    (hw7 : w7 ≤ nx + ((k + 1) * ((nx + 1) ^ k * (7 * (nx + 1) + 14) + 5) +
      c * (7 * (nx + 1) ^ k + 7) + 6 * (nx + 1) ^ k + 10 * nx + 30 +
      (8 * (nx + 1) + ((t + 1) * (2 * pLen + 20) +
        (8 * (finLen + 1) + 4 * (finLen + 2) + 8 * (finLen + 2) + 10)))))
    (hs : s ≤ ((k + 1) * ((nx + 1) ^ k * (7 * (nx + 1) + 14) + 5) +
        c * (7 * (nx + 1) ^ k + 7) + 6 * (nx + 1) ^ k + 10 * nx + 30 +
        (8 * (nx + 1) + ((t + 1) * (2 * pLen + 20) +
          (8 * (finLen + 1) + 4 * (finLen + 2) + 8 * (finLen + 2) + 10)))) +
        ((2 * w1 + 2) + ((2 * w5 + 2) + (2 * w7 + 2)))) :
    s ≤ (200 * (c + pLen + k + 20) ^ 2 + 2000) * (nx + 2) ^ (max k 1 + 1) := by
  let D := max k 1
  let M := nx + 2
  let Ssim := c + pLen + k + 20
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hN_le_M : nx + 1 ≤ M := by dsimp [M]; omega
  have hND : (nx + 1) ^ k ≤ M ^ D :=
    Nat.le_trans (Nat.pow_le_pow_left hN_le_M k) (Nat.pow_le_pow_right hM1 (le_max_left k 1))
  have hM_D : M ≤ M ^ D := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hM1 (le_max_right k 1)
  have hM_D1 : M ^ D ≤ M ^ (D + 1) := Nat.pow_le_pow_right hM1 (Nat.le_succ D)
  have h1_D1 : 1 ≤ M ^ (D + 1) := Nat.one_le_pow (D + 1) M hM1
  have hND1 : (nx + 1) ^ k ≤ M ^ (D + 1) := le_trans hND hM_D1
  have hM_D1' : M ≤ M ^ (D + 1) := le_trans hM_D hM_D1
  have hnx_D1 : nx + 1 ≤ M ^ (D + 1) := le_trans hN_le_M hM_D1'
  have h0_bd : (k + 1) * ((nx + 1) ^ k * (7 * (nx + 1) + 14) + 5) +
      c * (7 * (nx + 1) ^ k + 7) + 6 * (nx + 1) ^ k + 10 * nx + 30 ≤
      (20 * (k + 2) + 20 * (c + 1) + 60) * M ^ (D + 1) := by
    have hmul : (nx + 1) ^ k * (7 * (nx + 1) + 14) ≤ 14 * M ^ (D + 1) := by
      have ha : 7 * (nx + 1) + 14 ≤ 14 * M := by clear * -; dsimp [M]; omega
      have hb := Nat.mul_le_mul hND ha
      calc (nx + 1) ^ k * (7 * (nx + 1) + 14) ≤ M ^ D * (14 * M) := hb
        _ = 14 * (M ^ D * M) := by ring
        _ = 14 * M ^ (D + 1) := by ring
    have h5 : 5 ≤ 5 * M ^ (D + 1) := Nat.le_mul_of_pos_right 5 h1_D1
    have h14 : (nx + 1) ^ k * (7 * (nx + 1) + 14) + 5 ≤ 19 * M ^ (D + 1) := by
      calc (nx + 1) ^ k * (7 * (nx + 1) + 14) + 5 ≤
            14 * M ^ (D + 1) + 5 * M ^ (D + 1) := Nat.add_le_add hmul h5
        _ = 19 * M ^ (D + 1) := by ring
    have hm1 : (k + 1) * ((nx + 1) ^ k * (7 * (nx + 1) + 14) + 5) ≤
        (k + 1) * 19 * M ^ (D + 1) := by
      calc (k + 1) * ((nx + 1) ^ k * (7 * (nx + 1) + 14) + 5) ≤
            (k + 1) * (19 * M ^ (D + 1)) := Nat.mul_le_mul_left (k + 1) h14
        _ = (k + 1) * 19 * M ^ (D + 1) := by ring
    have h7c : 7 * (nx + 1) ^ k + 7 ≤ 14 * M ^ (D + 1) := by
      have h7 : 7 ≤ 7 * M ^ (D + 1) := Nat.le_mul_of_pos_right 7 h1_D1
      calc 7 * (nx + 1) ^ k + 7 ≤ 7 * M ^ (D + 1) + 7 * M ^ (D + 1) := by omega
        _ = 14 * M ^ (D + 1) := by ring
    have hm2 : c * (7 * (nx + 1) ^ k + 7) ≤ c * 14 * M ^ (D + 1) := by
      calc c * (7 * (nx + 1) ^ k + 7) ≤ c * (14 * M ^ (D + 1)) := Nat.mul_le_mul_left c h7c
        _ = c * 14 * M ^ (D + 1) := by ring
    have h6 : 6 * (nx + 1) ^ k ≤ 6 * M ^ (D + 1) := Nat.mul_le_mul_left 6 hND1
    have h10 : 10 * nx + 30 ≤ 30 * M ^ (D + 1) := by
      calc 10 * nx + 30 ≤ 10 * (nx + 2) + 20 * 1 := by omega
        _ ≤ 10 * M ^ (D + 1) + 20 * M ^ (D + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left 10 hM_D1') (Nat.mul_le_mul_left 20 h1_D1)
        _ = 30 * M ^ (D + 1) := by ring
    have hcoef : (k + 1) * 19 + c * 14 + 6 + 30 ≤ 20 * (k + 2) + 20 * (c + 1) + 60 := by omega
    calc (k + 1) * ((nx + 1) ^ k * (7 * (nx + 1) + 14) + 5) +
          c * (7 * (nx + 1) ^ k + 7) + 6 * (nx + 1) ^ k + 10 * nx + 30
        ≤ (k + 1) * 19 * M ^ (D + 1) + c * 14 * M ^ (D + 1) +
            6 * M ^ (D + 1) + 30 * M ^ (D + 1) := by omega
      _ = ((k + 1) * 19 + c * 14 + 6 + 30) * M ^ (D + 1) := by ring
      _ ≤ (20 * (k + 2) + 20 * (c + 1) + 60) * M ^ (D + 1) := Nat.mul_le_mul_right _ hcoef
  have ht_le : t ≤ c * M ^ D := le_trans ht (Nat.mul_le_mul_left c hND)
  have ht1 : t + 1 ≤ (c + 1) * M ^ (D + 1) := by
    have htM := le_trans ht_le (Nat.mul_le_mul_left c hM_D1)
    calc t + 1 ≤ c * M ^ (D + 1) + M ^ (D + 1) := Nat.add_le_add htM h1_D1
      _ = (c + 1) * M ^ (D + 1) := by ring
  have hloop_bd : (t + 1) * (2 * pLen + 20) ≤ (c + 1) * (2 * pLen + 20) * M ^ (D + 1) := by
    calc (t + 1) * (2 * pLen + 20) ≤ (c + 1) * M ^ (D + 1) * (2 * pLen + 20) :=
          Nat.mul_le_mul_right _ ht1
      _ = (c + 1) * (2 * pLen + 20) * M ^ (D + 1) := by ring
  have hfin_M : finLen ≤ (c + 1) * M ^ (D + 1) := by
    have hinit_M : initLen ≤ M ^ (D + 1) := le_trans hinit_len hM_D1'
    have ht_M : t ≤ c * M ^ (D + 1) := le_trans ht_le (Nat.mul_le_mul_left c hM_D1)
    calc finLen ≤ initLen + t := hfin_len
      _ ≤ M ^ (D + 1) + c * M ^ (D + 1) := Nat.add_le_add hinit_M ht_M
      _ = (c + 1) * M ^ (D + 1) := by ring
  have hext_bd : 8 * (finLen + 1) + 4 * (finLen + 2) + 8 * (finLen + 2) + 10 ≤
      (20 * (c + 1) + 42) * M ^ (D + 1) := by
    calc 8 * (finLen + 1) + 4 * (finLen + 2) + 8 * (finLen + 2) + 10
        = 20 * finLen + 42 := by ring
      _ ≤ 20 * ((c + 1) * M ^ (D + 1)) + 42 * M ^ (D + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left 20 hfin_M) (Nat.le_mul_of_pos_right 42 h1_D1)
      _ = (20 * (c + 1) + 42) * M ^ (D + 1) := by ring
  have hsum_all : (20 * (k + 2) + 20 * (c + 1) + 60) + 8 +
      (c + 1) * (2 * pLen + 20) + (20 * (c + 1) + 42) ≤ 25 * Ssim ^ 2 + 200 := by
    have hc1 : c + 1 ≤ Ssim := by dsimp [Ssim]; omega
    have hk2 : k + 2 ≤ Ssim := by dsimp [Ssim]; omega
    have hpr : 2 * pLen + 20 ≤ 2 * Ssim := by dsimp [Ssim]; omega
    have h20_S : 20 ≤ Ssim := by dsimp [Ssim]; omega
    have h20S : 20 * Ssim ≤ Ssim ^ 2 := by
      calc 20 * Ssim ≤ Ssim * Ssim := Nat.mul_le_mul_right Ssim h20_S
        _ = Ssim ^ 2 := by ring
    have hk2_sq : 20 * (k + 2) ≤ Ssim ^ 2 := le_trans (Nat.mul_le_mul_left 20 hk2) h20S
    have hc1_sq : 40 * (c + 1) ≤ 2 * Ssim ^ 2 := by
      calc 40 * (c + 1) ≤ 40 * Ssim := Nat.mul_le_mul_left 40 hc1
        _ = 2 * (20 * Ssim) := by ring
        _ ≤ 2 * Ssim ^ 2 := Nat.mul_le_mul_left 2 h20S
    have hm_pr : (c + 1) * (2 * pLen + 20) ≤ 2 * Ssim ^ 2 := by
      calc (c + 1) * (2 * pLen + 20) ≤ Ssim * (2 * Ssim) := Nat.mul_le_mul hc1 hpr
        _ = 2 * Ssim ^ 2 := by ring
    calc (20 * (k + 2) + 20 * (c + 1) + 60) + 8 +
          (c + 1) * (2 * pLen + 20) + (20 * (c + 1) + 42)
        = 20 * (k + 2) + 40 * (c + 1) + (c + 1) * (2 * pLen + 20) + 110 := by ring
      _ ≤ Ssim ^ 2 + 2 * Ssim ^ 2 + 2 * Ssim ^ 2 + 200 := by
          clear * - hk2_sq hc1_sq hm_pr; omega
      _ ≤ 25 * Ssim ^ 2 + 200 := by omega
  have hpre_bd : (k + 1) * ((nx + 1) ^ k * (7 * (nx + 1) + 14) + 5) +
        c * (7 * (nx + 1) ^ k + 7) + 6 * (nx + 1) ^ k + 10 * nx + 30 +
        (8 * (nx + 1) + ((t + 1) * (2 * pLen + 20) +
          (8 * (finLen + 1) + 4 * (finLen + 2) + 8 * (finLen + 2) + 10))) ≤
      (25 * Ssim ^ 2 + 200) * M ^ (D + 1) := by
    have h8 : 8 * (nx + 1) ≤ 8 * M ^ (D + 1) := Nat.mul_le_mul_left 8 hnx_D1
    calc _ ≤ (20 * (k + 2) + 20 * (c + 1) + 60) * M ^ (D + 1) +
            (8 * M ^ (D + 1) + ((c + 1) * (2 * pLen + 20) * M ^ (D + 1) +
              (20 * (c + 1) + 42) * M ^ (D + 1))) :=
          Nat.add_le_add h0_bd (Nat.add_le_add h8 (Nat.add_le_add hloop_bd hext_bd))
      _ = ((20 * (k + 2) + 20 * (c + 1) + 60) + 8 +
            (c + 1) * (2 * pLen + 20) + (20 * (c + 1) + 42)) * M ^ (D + 1) := by ring
      _ ≤ (25 * Ssim ^ 2 + 200) * M ^ (D + 1) := Nat.mul_le_mul_right _ hsum_all
  have hw_ub : ∀ w, w ≤ nx + ((k + 1) * ((nx + 1) ^ k * (7 * (nx + 1) + 14) + 5) +
        c * (7 * (nx + 1) ^ k + 7) + 6 * (nx + 1) ^ k + 10 * nx + 30 +
        (8 * (nx + 1) + ((t + 1) * (2 * pLen + 20) +
          (8 * (finLen + 1) + 4 * (finLen + 2) + 8 * (finLen + 2) + 10)))) →
      2 * w + 2 ≤ 2 * (M ^ (D + 1) + (25 * Ssim ^ 2 + 200) * M ^ (D + 1)) + 2 := by
    intro w hw
    have hnxM : nx ≤ M ^ (D + 1) := le_trans (by clear * -; dsimp [M]; omega) hM_D1'
    have hwm : w ≤ M ^ (D + 1) + (25 * Ssim ^ 2 + 200) * M ^ (D + 1) :=
      le_trans hw (Nat.add_le_add hnxM hpre_bd)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hwm) 2
  have hs_ub := le_trans hs (Nat.add_le_add hpre_bd
    (Nat.add_le_add (hw_ub w1 hw1) (Nat.add_le_add (hw_ub w5 hw5) (hw_ub w7 hw7))))
  have h2_6 : 6 ≤ 6 * M ^ (D + 1) := Nat.le_mul_of_pos_right 6 h1_D1
  have hc_fin : (25 * Ssim ^ 2 + 200) + (6 + 6 * (25 * Ssim ^ 2 + 200)) + 6 ≤
      200 * Ssim ^ 2 + 2000 := by omega
  calc s ≤ (25 * Ssim ^ 2 + 200) * M ^ (D + 1) +
        ((2 * (M ^ (D + 1) + (25 * Ssim ^ 2 + 200) * M ^ (D + 1)) + 2) +
         ((2 * (M ^ (D + 1) + (25 * Ssim ^ 2 + 200) * M ^ (D + 1)) + 2) +
          (2 * (M ^ (D + 1) + (25 * Ssim ^ 2 + 200) * M ^ (D + 1)) + 2))) := hs_ub
    _ = ((25 * Ssim ^ 2 + 200) + 6 + 6 * (25 * Ssim ^ 2 + 200)) * M ^ (D + 1) + 6 := by ring
    _ ≤ ((25 * Ssim ^ 2 + 200) + 6 + 6 * (25 * Ssim ^ 2 + 200)) * M ^ (D + 1) +
          6 * M ^ (D + 1) := Nat.add_le_add_left h2_6 _
    _ = ((25 * Ssim ^ 2 + 200) + (6 + 6 * (25 * Ssim ^ 2 + 200)) + 6) * M ^ (D + 1) := by ring
    _ ≤ (200 * Ssim ^ 2 + 2000) * M ^ (D + 1) := Nat.mul_le_mul_right _ hc_fin

/-- Any `BMPolyTimeFn f` compiles back to a `PolyTimeBlockMap f`. -/
theorem bmPolyTimeFn_implies_polyTimeBlockMap {f : Word → Word}
    (hf : BMPolyTimeFn f) : PolyTimeBlockMap f := by
  obtain ⟨⟨prog, c, k, hspec⟩⟩ := hf
  let fullSB : StackBlock 24 1 :=
    sbSeq1 (sbPushMonomial c k false 0 7)
      (sbSeq1 initTapeFromInputSB
        (sbSeq1 (simLoopSB prog)
          (sbSeq1 extractTapeWordSB
            (sbSeq1 (sbClear 24 1) (sbSeq1 (sbClear 24 5) (sbClear 24 7))))))
  let D := max k 1
  have hflen : ∀ x : Word, (f x).length ≤ (c + 2) * (x.length + 1) ^ D := by
    intro x
    obtain ⟨t, ht, final, hex, ho⟩ :=
      (evalTransducer_spec prog x (c * (x.length + 1) ^ k) (f x)).mp (hspec x)
    have htw : tapeWord final.2 = f x := by
      unfold haltWordOutput at ho
      split at ho
      · exact (Option.some.inj ho)
      · cases ho
    rw [← htw]
    have hrt : (tapeWord final.2).length ≤ final.2.2.2.length + 1 := by
      dsimp only [tapeWord]
      cases final.2.2.1 with
      | none => exact Nat.zero_le _
      | some _ =>
          simp only [readTapePrefix, List.length_cons]
          exact Nat.succ_le_succ (readTapePrefix_length_le _)
    have hlen_f := executes_right_length_le prog hex
    have hinit : (BinaryMachine.initial x).2.2.2.length ≤ x.length := by
      cases x <;> simp [BinaryMachine.initial]
    have hx_le : x.length + 1 ≤ (x.length + 1) ^ D := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 1 ≤ x.length + 1 by omega) (le_max_right k 1)
    have hk_le : (x.length + 1) ^ k ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right (by omega) (le_max_left k 1)
    have ht' : t ≤ c * (x.length + 1) ^ D := le_trans ht (Nat.mul_le_mul_left c hk_le)
    have h1 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D (x.length + 1) (by omega)
    have hc2 : (c + 2) * (x.length + 1) ^ D =
        c * (x.length + 1) ^ D + (x.length + 1) ^ D + (x.length + 1) ^ D := by ring
    rw [hc2]
    clear * - hrt hlen_f hinit hx_le ht' h1
    omega
  apply stackBlock_to_polyTimeBlockMap (k := 24) (by decide) fullSB f
    (200 * (c + prog.length + k + 20) ^ 2 + 2000) (D + 1) (c + 2) D hflen
  intro x
  obtain ⟨t, ht, final, hex, ho⟩ :=
    (evalTransducer_spec prog x (c * (x.length + 1) ^ k) (f x)).mp (hspec x)
  have hhalts := haltWordOutput_halts prog final ho
  have htw : tapeWord final.2 = f x := by
    unfold haltWordOutput at ho; split at ho <;> [exact Option.some.inj ho; cases ho]
  let st0 : SBState 24 := fun i => if i.val = 0 then x else []
  have e0 := sb_pushMonomial c k false (rY := 0) (rOut := 7) (by decide) (by decide) (by decide)
    st0 rfl rfl rfl rfl rfl
  let st1 := sbUpd st0 7 (List.replicate (c * (x.length + 1) ^ k) true)
  have e1 := sb_initTapeFromInputSB x st1 (by simp [st1, st0])
    (by simp [st1, st0]) (by simp [st1, st0]) (by simp [st1, st0])
  let st2 := sbUpd (sbUpd (sbUpd st1 0 []) 6 (symToWord (BinaryMachine.initial x).2.2.1))
    3 (encSyms (BinaryMachine.initial x).2.2.2)
  have hloop := sb_simLoopSB prog final hhalts t (BinaryMachine.initial x)
    (c * (x.length + 1) ^ k) ht hex st2
    (by simp [st2, st1, st0, sbUpd, BinaryMachine.initial, encSyms])
    (by simp [st2])
    (by simp [st2, st1, st0, sbUpd, BinaryMachine.initial])
    (by simp [st2])
    (by simp [st2, st1, sbUpd])
  obtain ⟨st3, hst3, h3_6, h3_3, e2⟩ := hloop
  have hst3_0 : st3 0 = [] := by
    rw [hst3 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [st2, sbUpd]
  have hst3_2 : st3 2 = [] := by
    rw [hst3 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [st2, st1, st0, sbUpd]
  have e3 := sb_extractTapeWordSB final.2.2.2 final.2.2.1 st3 hst3_0 hst3_2 h3_3 h3_6
  let st4 := sbUpd (sbUpd (sbUpd (sbUpd st3 3 []) 6 []) 2 []) 0 (tapeWord ([], final.2.2.1, final.2.2.2))
  have e4 := sb_clear (1 : Fin 24) st4
  let st5 := sbUpd st4 1 []
  have e5 := sb_clear (5 : Fin 24) st5
  let st6 := sbUpd st5 5 []
  have e6 := sb_clear (7 : Fin 24) st6
  have ePre := sb_seq1 e0 (sb_seq1 e1 (sb_seq1 e2 e3))
  have hlen4_1 := sb_reg_length_le ePre 1
  have hlen4_5 := sb_reg_length_le ePre 5
  have hlen4_7 := sb_reg_length_le ePre 7
  rw [totalLen_init_24] at hlen4_1 hlen4_5 hlen4_7
  have hst5_5 : st5 5 = st4 5 := by simp [st5]
  have hst6_7 : st6 7 = st4 7 := by simp [st6, st5, sbUpd]
  have hfin_st : sbUpd st6 7 [] = sbUpd (fun _ => []) 0 (f x) := by
    have htw_eq : tapeWord ([], final.2.2.1, final.2.2.2) = f x := by
      rw [← htw]; rfl
    funext i
    rcases i with ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨
        (v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 5 ∧ v ≠ 6 ∧ v ≠ 7) := by omega
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hother
    · simp [st6, st5, st4, sbUpd, htw_eq]
    · simp [st6, st5, sbUpd]
    · simp [st6, st5, st4, sbUpd]
    · simp [st6, st5, st4, sbUpd]
    · simp [st6, sbUpd]
    · simp [st6, st5, st4, sbUpd]
    · simp [sbUpd]
    · have ha : st3 ⟨v, hv⟩ = st2 ⟨v, hv⟩ :=
        hst3 ⟨v, hv⟩ (by intro h; apply hother.2.1; exact congrArg Fin.val h)
          (by intro h; apply hother.2.2.2.1; exact congrArg Fin.val h)
          (by intro h; apply hother.2.2.2.2.1; exact congrArg Fin.val h)
          (by intro h; apply hother.2.2.2.2.2.1; exact congrArg Fin.val h)
          (by intro h; apply hother.2.2.2.2.2.2; exact congrArg Fin.val h)
      have hb : st2 ⟨v, hv⟩ = st1 ⟨v, hv⟩ := by
        simp [st2, sbUpd, Fin.ext_iff, hother.1, hother.2.2.2.1, hother.2.2.2.2.2.1]
      have hc : st1 ⟨v, hv⟩ = st0 ⟨v, hv⟩ := by
        simp [st1, Fin.ext_iff, hother.2.2.2.2.2.2]
      have hd : st0 ⟨v, hv⟩ = [] := by simp [st0, hother.1]
      simp [st6, st5, st4, sbUpd, Fin.ext_iff, hother.1, hother.2.1, hother.2.2.1,
        hother.2.2.2.1, hother.2.2.2.2.1, hother.2.2.2.2.2.1, hother.2.2.2.2.2.2, ha, hb, hc, hd]
  have eAll := sb_seq1 e0 (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 e6)))))
  rw [hfin_st] at eAll
  obtain ⟨s, pk, hs, hexSB⟩ := eAll
  have hof1 : List.ofFn st0 = x :: List.replicate 23 [] := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    cases i with
    | zero => simp [st0]
    | succ i' => simp [st0]
  have hof2 : List.ofFn (sbUpd (fun _ : Fin 24 => ([] : Word)) (0 : Fin 24) (f x)) =
      f x :: List.replicate 23 [] := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    cases i with
    | zero => simp [sbUpd]
    | succ i' =>
        have hlt : i' + 1 < 24 := by simpa using hi1
        have hne : (⟨i' + 1, hlt⟩ : Fin 24) ≠ (0 : Fin 24) := fun h => by cases h
        simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_replicate]
        exact sbUpd_ne _ hne _
  rw [hof1, hof2] at hexSB
  have hfin_len := executes_right_length_le prog hex
  have hinit_len : (BinaryMachine.initial x).2.2.2.length ≤ x.length + 2 := by
    cases x with
    | nil => simp [BinaryMachine.initial]
    | cons _ tl => simp [BinaryMachine.initial]; omega
  have hs_assoc : ∀ a b c d e f g : Nat,
      a + (b + (c + (d + (e + (f + g))))) = (a + (b + (c + d))) + (e + (f + g)) := by
    intro a b c d e f g; ring
  rw [hs_assoc, hst5_5, hst6_7] at hs
  exact ⟨s, pk, bmTransducer_poly_arith x.length final.2.2.2.length (BinaryMachine.initial x).2.2.2.length
    t c k prog.length (st4 1).length (st4 5).length (st4 7).length s
    ht hfin_len hinit_len hlen4_1 hlen4_5 hlen4_7 hs, hexSB⟩

/-- Equivalence of clocked `BinaryMachine` polynomial-time transducers (`BMPolyTimeFn`) and
relocatable `Block 1` polynomial-time maps (`PolyTimeBlockMap`). -/
theorem bmPolyTimeFn_iff_polyTimeBlockMap (f : Word → Word) :
    BMPolyTimeFn f ↔ PolyTimeBlockMap f :=
  ⟨bmPolyTimeFn_implies_polyTimeBlockMap, polyTimeBlockMap_implies_bmPolyTimeFn⟩

/-- Equivalence of `CorePolyTimeFn f` and `PolyTimeBlockMap f`. -/
theorem corePolyTimeFn_iff_polyTimeBlockMap (f : Word → Word) :
    CorePolyTimeFn f ↔ PolyTimeBlockMap f :=
  (corePolyTimeFn_iff_bmPolyTimeFn f).trans (bmPolyTimeFn_iff_polyTimeBlockMap f)

/-- `UniversalMachineNKt.InBM_NP` is closed downward under `CorePolyTimeFn` many-one reductions. -/
theorem inBM_NP_of_corePolyTimeReduces {L₁ L₂ : Word → Bool} (f : Word → Word)
    (hf : CorePolyTimeFn f) (hcorr : ∀ x : Word, L₁ x = L₂ (f x))
    (hL₂ : UniversalMachineNKt.InBM_NP L₂) : UniversalMachineNKt.InBM_NP L₁ := by
  rw [inBM_NP_iff_satCertificate_inNP] at hL₂ ⊢
  exact OptimalProofSystems.inNP_of_polyTimeReduces
    ⟨f, (corePolyTimeFn_iff_polyTimeBlockMap f).mp hf, hcorr⟩ hL₂

/-- Constructive Cook–Levin reduction in `CorePolyTimeFn`: every `UniversalMachineNKt.InBM_NP`
language admits a `CorePolyTimeFn` many-one reduction `f` to `SATCertificate.satWord`. -/
theorem inBM_NP_cookLevin_reduction {L : Word → Bool} (h : UniversalMachineNKt.InBM_NP L) :
    ∃ f : Word → Word, CorePolyTimeFn f ∧ ∀ x : Word, L x = satWord (f x) := by
  obtain ⟨V, cw, kw, ct, kt, hV⟩ := (inBM_NP_iff_satCertificate_inNP L).mp h
  let f : Word → Word := fun x =>
    bmTableauWord V x (cw * (x.length + 1) ^ kw) (ct * (x.length + 1) ^ kt)
  refine ⟨f, ?_, fun x => ?_⟩
  · refine (corePolyTimeFn_iff_polyTimeBlockMap f).mpr ?_
    let compSB : StackBlock 24 1 :=
      sbSeq1 (sbPushMonomial cw kw false 0 1)
        (sbSeq1 (sbPushMonomial ct kt false 0 2)
          (ClockedAlternationCookLevinCompiler.sbShiftBlock 0 (by decide : 0 + 16 ≤ 24)
            (sbCompileTableau V)))
    obtain ⟨cTab, hcTab⟩ := bmTableauCompileBound_poly V
    let D := max (max kw kt) 1
    let cOut := 15000 * (bmTabQ V + 4) ^ 2 * (ct + cw + 3) ^ 4
    let Btot := 20 * (kw + 2) + 20 * (cw + 1) + 60 + (20 * (kt + 2) + 20 * (ct + 1) + 60) +
      cTab * (ct + cw + 3) ^ 5
    have hD_pos : 1 ≤ D := le_max_right _ _
    have hkw_D : kw ≤ D := le_trans (le_max_left kw kt) (le_max_left _ _)
    have hkt_D : kt ≤ D := le_trans (le_max_right kw kt) (le_max_left _ _)
    have hflen : ∀ x : Word, (f x).length ≤ cOut * (x.length + 1) ^ (4 * D) := by
      intro x
      have hlen0 := bmTableauWord_length_le V x (cw * (x.length + 1) ^ kw) (ct * (x.length + 1) ^ kt)
      have hN1 : 1 ≤ x.length + 1 := Nat.succ_pos _
      have h1D : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D (x.length + 1) hN1
      have hxD : x.length + 1 ≤ (x.length + 1) ^ D := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 hD_pos
      have hkwD : (x.length + 1) ^ kw ≤ (x.length + 1) ^ D := Nat.pow_le_pow_right hN1 hkw_D
      have hktD : (x.length + 1) ^ kt ≤ (x.length + 1) ^ D := Nat.pow_le_pow_right hN1 hkt_D
      have hsum : ct * (x.length + 1) ^ kt + x.length + cw * (x.length + 1) ^ kw + 2 ≤
          (ct + cw + 3) * (x.length + 1) ^ D := by
        have hct : ct * (x.length + 1) ^ kt ≤ ct * (x.length + 1) ^ D := Nat.mul_le_mul_left ct hktD
        have hcw : cw * (x.length + 1) ^ kw ≤ cw * (x.length + 1) ^ D := Nat.mul_le_mul_left cw hkwD
        calc ct * (x.length + 1) ^ kt + x.length + cw * (x.length + 1) ^ kw + 2
            ≤ ct * (x.length + 1) ^ D + (x.length + 1) ^ D + cw * (x.length + 1) ^ D +
                2 * (x.length + 1) ^ D := by clear * - hct hcw hxD h1D; omega
          _ = (ct + cw + 3) * (x.length + 1) ^ D := by ring
      have hpow4 : (ct * (x.length + 1) ^ kt + x.length + cw * (x.length + 1) ^ kw + 2) ^ 4 ≤
          (ct + cw + 3) ^ 4 * (x.length + 1) ^ (4 * D) := by
        calc _ ≤ ((ct + cw + 3) * (x.length + 1) ^ D) ^ 4 := Nat.pow_le_pow_left hsum 4
          _ = (ct + cw + 3) ^ 4 * (x.length + 1) ^ (4 * D) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
      calc (f x).length ≤ 15000 * (bmTabQ V + 4) ^ 2 *
              (ct * (x.length + 1) ^ kt + x.length + cw * (x.length + 1) ^ kw + 2) ^ 4 := hlen0
        _ ≤ 15000 * (bmTabQ V + 4) ^ 2 * ((ct + cw + 3) ^ 4 * (x.length + 1) ^ (4 * D)) :=
            Nat.mul_le_mul_left _ hpow4
        _ = cOut * (x.length + 1) ^ (4 * D) := by dsimp [cOut]; ring
    apply stackBlock_to_polyTimeBlockMap (k := 24) (by decide) compSB f Btot (5 * D + 1) cOut (4 * D) hflen
    intro x
    let m := cw * (x.length + 1) ^ kw
    let T := ct * (x.length + 1) ^ kt
    let st0 : SBState 24 := fun i => if i.val = 0 then x else []
    have e0 := sb_pushMonomial cw kw false (rY := 0) (rOut := 1) (by decide) (by decide) (by decide)
      st0 rfl rfl rfl rfl rfl
    let st1 := sbUpd st0 1 (List.replicate m true)
    have e1 := sb_pushMonomial ct kt false (rY := 0) (rOut := 2) (by decide) (by decide) (by decide)
      st1 (by simp [st1, st0]) (by simp [st1, st0]) (by simp [st1, st0])
      (by simp [st1, st0]) (by simp [st1, st0])
    rw [show st1 0 = x by simp [st1, st0]] at e1
    let st2 := sbUpd st1 2 (List.replicate T true)
    have hk16 : 0 + 16 ≤ 24 := by decide
    have eTab0 := sb_compileTableau V x m T
      (ClockedAlternationCookLevinCompiler.sbWindowState 0 hk16 st2)
      (by simp [ClockedAlternationCookLevinCompiler.sbWindowState, st2, st1, st0, sbUpd])
      (by simp [ClockedAlternationCookLevinCompiler.sbWindowState, st2, st1, sbUpd])
      (by simp [ClockedAlternationCookLevinCompiler.sbWindowState, st2])
      (by intro r hr0 hr1 hr2
          rcases r with ⟨v, hv⟩
          have hv0 : v ≠ 0 := fun h => hr0 (Fin.ext h)
          have hv1 : v ≠ 1 := fun h => hr1 (Fin.ext h)
          have hv2 : v ≠ 2 := fun h => hr2 (Fin.ext h)
          have hne0 : (⟨v, by omega⟩ : Fin 24) ≠ (0 : Fin 24) := fun h => hv0 (congrArg Fin.val h)
          have hne1 : (⟨v, by omega⟩ : Fin 24) ≠ (1 : Fin 24) := fun h => hv1 (congrArg Fin.val h)
          have hne2 : (⟨v, by omega⟩ : Fin 24) ≠ (2 : Fin 24) := fun h => hv2 (congrArg Fin.val h)
          dsimp only [ClockedAlternationCookLevinCompiler.sbWindowState, Fin.val_zero]
          simp only [st2, st1, st0, Nat.zero_add]
          rw [sbUpd_ne _ hne2, sbUpd_ne _ hne1]
          simp [hv0])
    have eTab := ClockedAlternationCookLevinCompiler.sb_shift 0 hk16 eTab0
    have hpatch : ClockedAlternationCookLevinCompiler.sbPatchState 0 hk16 st2
        (sbUpd (fun _ => []) ⟨0, by decide⟩ (bmTableauWord V x m T)) =
        sbUpd (fun _ : Fin 24 => ([] : Word)) (0 : Fin 24) (f x) := by
      funext i; rcases i with ⟨v, hv⟩
      by_cases hv16 : v < 16
      · by_cases hv0 : v = 0
        · subst hv0; simp [ClockedAlternationCookLevinCompiler.sbPatchState, sbUpd, f, m, T]
        · simp [ClockedAlternationCookLevinCompiler.sbPatchState, hv16, sbUpd, hv0,
            show ¬ (⟨v, hv⟩ : Fin 24) = 0 from fun h => hv0 (congrArg Fin.val h)]
      · have hne0 : (⟨v, hv⟩ : Fin 24) ≠ (0 : Fin 24) := by
          intro h; have h1 := congrArg Fin.val h; change v = 0 at h1; omega
        have hne1 : (⟨v, hv⟩ : Fin 24) ≠ (1 : Fin 24) := by
          intro h; have h1 := congrArg Fin.val h; change v = 1 at h1; omega
        have hne2 : (⟨v, hv⟩ : Fin 24) ≠ (2 : Fin 24) := by
          intro h; have h1 := congrArg Fin.val h; change v = 2 at h1; omega
        simp [ClockedAlternationCookLevinCompiler.sbPatchState, hv16, st2, st1, st0, sbUpd,
          hne0, hne1, hne2]
    rw [hpatch] at eTab
    obtain ⟨s, pk, hs, hexSB⟩ := sb_seq1 e0 (sb_seq1 e1 eTab)
    have hof1 : List.ofFn st0 = x :: List.replicate 23 [] := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; cases i with | zero => simp [st0] | succ _ => simp [st0]
    have hof2 : List.ofFn (sbUpd (fun _ : Fin 24 => ([] : Word)) (0 : Fin 24) (f x)) =
        f x :: List.replicate 23 [] := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      cases i with
      | zero => simp [sbUpd]
      | succ i' =>
          have hlt : i' + 1 < 24 := by simpa using hi1
          have hne : (⟨i' + 1, hlt⟩ : Fin 24) ≠ (0 : Fin 24) := fun h => by cases h
          simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_replicate]
          exact sbUpd_ne _ hne _
    rw [hof1, hof2] at hexSB
    refine ⟨s, pk, ?_, hexSB⟩
    let M := x.length + 2
    have hM1 : 1 ≤ M := by omega
    have hNM : x.length + 1 ≤ M := by omega
    have hMD : M ≤ M ^ D := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hM1 hD_pos
    have hMD1 : M ^ D ≤ M ^ (5 * D + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h1_big : 1 ≤ M ^ (5 * D + 1) := Nat.one_le_pow (5 * D + 1) M hM1
    have hkw_big : (x.length + 1) ^ kw ≤ M ^ D :=
      Nat.le_trans (Nat.pow_le_pow_left hNM kw) (Nat.pow_le_pow_right hM1 hkw_D)
    have hkt_big : (x.length + 1) ^ kt ≤ M ^ D :=
      Nat.le_trans (Nat.pow_le_pow_left hNM kt) (Nat.pow_le_pow_right hM1 hkt_D)
    have hpush_bd : ∀ cP kP, kP ≤ D →
        (kP + 1) * ((x.length + 1) ^ kP * (7 * (x.length + 1) + 14) + 5) +
          cP * (7 * (x.length + 1) ^ kP + 7) + 6 * (x.length + 1) ^ kP + 10 * x.length + 30 ≤
          (20 * (kP + 2) + 20 * (cP + 1) + 60) * M ^ (5 * D + 1) := by
      intro cP kP hkP
      have hkM : (x.length + 1) ^ kP ≤ M ^ D :=
        Nat.le_trans (Nat.pow_le_pow_left hNM kP) (Nat.pow_le_pow_right hM1 hkP)
      have hkM' : (x.length + 1) ^ kP ≤ M ^ (5 * D + 1) := le_trans hkM hMD1
      have hMD5 : M ^ D * M = M ^ (D + 1) := by ring
      have hD1_5 : M ^ (D + 1) ≤ M ^ (5 * D + 1) := Nat.pow_le_pow_right hM1 (by omega)
      have hmul : (x.length + 1) ^ kP * (7 * (x.length + 1) + 14) ≤ 14 * M ^ (5 * D + 1) := by
        have ha : 7 * (x.length + 1) + 14 ≤ 14 * M := by clear * -; dsimp [M]; omega
        calc (x.length + 1) ^ kP * (7 * (x.length + 1) + 14) ≤ M ^ D * (14 * M) :=
              Nat.mul_le_mul hkM ha
          _ = 14 * (M ^ D * M) := by ring
          _ = 14 * M ^ (D + 1) := by rw [hMD5]
          _ ≤ 14 * M ^ (5 * D + 1) := Nat.mul_le_mul_left 14 hD1_5
      have h5 : 5 ≤ 5 * M ^ (5 * D + 1) := Nat.le_mul_of_pos_right 5 h1_big
      have h14 : (x.length + 1) ^ kP * (7 * (x.length + 1) + 14) + 5 ≤ 19 * M ^ (5 * D + 1) := by
        omega
      have hm1 : (kP + 1) * ((x.length + 1) ^ kP * (7 * (x.length + 1) + 14) + 5) ≤
          (kP + 1) * 19 * M ^ (5 * D + 1) := by
        calc _ ≤ (kP + 1) * (19 * M ^ (5 * D + 1)) := Nat.mul_le_mul_left _ h14
          _ = _ := by ring
      have h7c : 7 * (x.length + 1) ^ kP + 7 ≤ 14 * M ^ (5 * D + 1) := by
        have h7 : 7 ≤ 7 * M ^ (5 * D + 1) := Nat.le_mul_of_pos_right 7 h1_big
        omega
      have hm2 : cP * (7 * (x.length + 1) ^ kP + 7) ≤ cP * 14 * M ^ (5 * D + 1) := by
        calc _ ≤ cP * (14 * M ^ (5 * D + 1)) := Nat.mul_le_mul_left _ h7c
          _ = _ := by ring
      have h6 : 6 * (x.length + 1) ^ kP ≤ 6 * M ^ (5 * D + 1) := Nat.mul_le_mul_left 6 hkM'
      have h10 : 10 * x.length + 30 ≤ 30 * M ^ (5 * D + 1) := by
        have hM_5 : M ≤ M ^ (5 * D + 1) := le_trans hMD hMD1
        clear * - hM_5 h1_big; dsimp [M] at *; omega
      have hcoef : (kP + 1) * 19 + cP * 14 + 6 + 30 ≤ 20 * (kP + 2) + 20 * (cP + 1) + 60 := by
        omega
      calc _ ≤ (kP + 1) * 19 * M ^ (5 * D + 1) + cP * 14 * M ^ (5 * D + 1) +
              6 * M ^ (5 * D + 1) + 30 * M ^ (5 * D + 1) := by
            clear * - hm1 hm2 h6 h10; omega
        _ = ((kP + 1) * 19 + cP * 14 + 6 + 30) * M ^ (5 * D + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hcoef
    have hp0 := hpush_bd cw kw hkw_D
    have hp1 := hpush_bd ct kt hkt_D
    have htab_bd : bmTableauCompileBound V x.length m T ≤
        cTab * (ct + cw + 3) ^ 5 * M ^ (5 * D + 1) := by
      have hsum : x.length + m + T + 2 ≤ (ct + cw + 3) * M ^ D := by
        have hct : T ≤ ct * M ^ D := Nat.mul_le_mul_left ct hkt_big
        have hcw : m ≤ cw * M ^ D := Nat.mul_le_mul_left cw hkw_big
        have hx2 : x.length + 2 ≤ M ^ D := hMD
        calc x.length + m + T + 2 ≤ M ^ D + cw * M ^ D + ct * M ^ D := by
              clear * - hct hcw hx2; omega
          _ = (1 + cw + ct) * M ^ D := by ring
          _ ≤ (ct + cw + 3) * M ^ D := Nat.mul_le_mul_right _ (by omega)
      have hpow5 : (x.length + m + T + 2) ^ 5 ≤ (ct + cw + 3) ^ 5 * M ^ (5 * D + 1) := by
        have h5 : (M ^ D) ^ 5 ≤ M ^ (5 * D + 1) := by
          rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right hM1 (by omega)
        calc _ ≤ ((ct + cw + 3) * M ^ D) ^ 5 := Nat.pow_le_pow_left hsum 5
          _ = (ct + cw + 3) ^ 5 * (M ^ D) ^ 5 := Nat.mul_pow _ _ 5
          _ ≤ (ct + cw + 3) ^ 5 * M ^ (5 * D + 1) := Nat.mul_le_mul_left _ h5
      calc bmTableauCompileBound V x.length m T
          ≤ cTab * (x.length + m + T + 2) ^ 5 := hcTab x.length m T
        _ ≤ cTab * ((ct + cw + 3) ^ 5 * M ^ (5 * D + 1)) := Nat.mul_le_mul_left _ hpow5
        _ = cTab * (ct + cw + 3) ^ 5 * M ^ (5 * D + 1) := by ring
    calc s ≤ _ := hs
      _ ≤ (20 * (kw + 2) + 20 * (cw + 1) + 60) * M ^ (5 * D + 1) +
            ((20 * (kt + 2) + 20 * (ct + 1) + 60) * M ^ (5 * D + 1) +
              cTab * (ct + cw + 3) ^ 5 * M ^ (5 * D + 1)) :=
          Nat.add_le_add hp0 (Nat.add_le_add hp1 htab_bd)
      _ = Btot * M ^ (5 * D + 1) := by dsimp [Btot]; ring
  · have hiff : satWord (f x) = true ↔ L x = true := by
      dsimp only [f]
      rw [bmTableauWord_eq, SATCertificate.satWord_encodeFormula_iff,
        satisfiable_bmTableauFormula_iff, ← hV x]
    cases hLx : L x with
    | false =>
        cases hS : satWord (f x) with
        | false => rfl
        | true => rw [hiff, hLx] at hS; cases hS
    | true => exact (hiff.mpr hLx).symm

