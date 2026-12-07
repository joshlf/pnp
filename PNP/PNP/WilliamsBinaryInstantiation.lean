/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.WilliamsBinaryInstantiationHierarchy

/-!
# Concrete `BinaryMachine` Instantiation of Williams's Algorithmic-Method Bridge

This top-level module completes the concrete physical `PNP.BinaryMachine` instantiation of
Williams's algorithmic-method lower-bound pipeline (`EasyWitnessWilliamsBridge`,
`WilliamsPolynomialMethod`, `WilliamsACC0Bridge`, and `WilliamsTC0AndNonUniformBarrier`),
completely free of unproved assumption fields and custom axioms (pure combinators and arithmetic
lemmas depend only on `[propext, Quot.sound]`, while theorems mentioning `BinaryMachine.step` or
`BinaryMachine.evaluate` inherit `Classical.choice` solely from upstream `BinaryMachine.lookup`):

1. **Physical Zero-Overhead Sequential Composition (`Section 4A`):**
   - `programToBlock` embeds an arbitrary `BinaryMachine.Program` `q` as a closed tail `Block 0`
     with shifted next-state indices (`shiftInstr`), preserving `step`, `Executes`, and
     `haltOutput` one-for-one with zero multiplicative overhead (`programToBlock_exec`,
     `programToBlock_haltOutput`).
   - `composeTransducerDecider` wires a two-exit physical tape transducer `B_tr : Block 2` to
     reject (`false`) on exit `0` and execute a physical `CircuitUNSAT` decider `p_sat` directly
     on exit `1` (`composeTransducerDecider_eval_reject`, `composeTransducerDecider_eval_pass`).

2. **Computable `BinaryMachine` Williams System (`Section 4B`):**
   - Because `WilliamsBinaryInstantiationDiag.williamsComplexitySystem_uninhabitable` proves that
     the abstract `EasyWitnessWilliamsBridge.WilliamsComplexitySystem` is uninhabited without
     computability bounds on `defect` and `verifyUNSAT`, we formalize physical `BinaryMachine`
     counterparts (`ComputableDefectTransducer`, `ComputableFasterThanBruteForceSAT`,
     `ComputableSymPlusBatchSAT`, and `BMWilliamsComplexitySystem`).
   - Instantiates `binaryMachineWilliamsSystem : BMWilliamsComplexitySystem` with **zero unproved
     assumption fields**, backed directly by `bm_nexp_verifier`,
     `bm_compressed_witness_to_ntime_witness`, `bm_ntime_witness_hierarchy`, and
     `inBM_ntime_witness_eventually_scale`.

3. **Unconditional Concrete `BinaryMachine` Lower-Bound Specializations (`Section 5`):**
   - Proves `diagLang_in_bm_ne`, `diagLang_in_bm_nexp`, and parameter-free concrete `BinaryMachine`
     specializations of the Williams bridge (`concrete_bm_williams_nexp_bridge`), the `SYM⁺` batch
     bridge (`concrete_bm_symPlus_implies_nexp_lower_bound`), the multi-layer `ACC^0[p^e]` bridge
     (`concrete_bm_multiLayer_acc0_implies_nexp_lower_bound`), the `O(1)`-advice non-uniform
     extension (`concrete_bm_multiLayer_acc0_advice_implies_nexp_lower_bound`), and the explicit
     `InBM_NEXP` vs `InMultiLayerACC0` separations
     (`concrete_bm_symPlus_batch_implies_nexp_not_in_acc0`,
     `concrete_bm_symPlus_batch_contradicts_nexp_in_acc0`).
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

/-! ## Section 4A: Physical Zero-Overhead Sequential Composition on `BinaryMachine` -/

/-- Shift the target state index of a single `BinaryMachine.Instruction` by `base`. -/
def shiftInstr (base : Nat) (ins : Instruction) : Instruction :=
  (base + ins.1, ins.2)

/-- Ensure a `BinaryMachine.Program` has at least one row without altering any halting execution
(since the empty program `[]` never yields `some b`). -/
def ensureNonEmptyProg (q : Program) : Program :=
  if q.isEmpty then [constRow 0 0] else q

/-- `ensureNonEmptyProg q` always has strictly positive row count. -/
theorem ensureNonEmptyProg_pos (q : Program) : 0 < (ensureNonEmptyProg q).length := by
  cases q with
  | nil => decide
  | cons _ _ => exact Nat.zero_lt_succ _

/-- Any program producing a halting Boolean answer has strictly positive length. -/
theorem program_length_pos_of_evaluate {q : Program} {u : Word} {B : Nat} {b : Bool}
    (h : BinaryMachine.evaluate q u B = some b) : 0 < q.length := by
  obtain ⟨_, _, c, _, ho⟩ := (BinaryMachine.evaluate_spec q u B b).mp h
  cases q with
  | nil => simp [haltOutput, BinaryMachine.lookup] at ho
  | cons _ _ => exact Nat.zero_lt_succ _

/-- `ensureNonEmptyProg q` equals `q` whenever `q` halts with a Boolean answer on some input. -/
theorem ensureNonEmptyProg_eq_of_evaluate {q : Program} {u : Word} {B : Nat} {b : Bool}
    (h : BinaryMachine.evaluate q u B = some b) : ensureNonEmptyProg q = q := by
  have hpos := program_length_pos_of_evaluate h
  cases q with
  | nil => cases hpos
  | cons _ _ => rfl

/-- Embed an arbitrary `BinaryMachine.Program` `q` as a closed (`0`-exit) relocatable tail
`Block 0`, shifting every target state index by `base`. -/
def programToBlock (q : Program) : Block 0 :=
  ⟨q.length,
   fun base _ => q.map (fun row => row.map (shiftInstr base)),
   fun _ _ => by simp only [List.length_map]⟩

/-- The row count of `programToBlock q` is identically `q.length`. -/
@[simp]
theorem programToBlock_len (q : Program) : (programToBlock q).len = q.length := rfl

/-- Transition-table lookup inside an installed `programToBlock q` shifts the target state by
`base` and leaves the tape opcode unchanged. -/
theorem programToBlock_lookup {q p : Program} {base : Nat} {exits : Fin 0 → Nat}
    (hinst : Installed (programToBlock q) p base exits) {s : Nat} (hs : s < q.length)
    (a : Symbol) :
    BinaryMachine.lookup p (base + s) a = (BinaryMachine.lookup q s a).map (shiftInstr base) := by
  have hrow := hinst.2.2 s hs
  dsimp only [programToBlock] at hrow
  rw [BinaryMachine.lookup, BinaryMachine.lookup, hrow, List.getElem?_map]
  cases hqs : q[s]? with
  | none => rfl
  | some row =>
      simp only [Option.map_some, Option.bind_some, List.getElem?_map]

/-- Single-step preservation for a tail-installed `programToBlock q` (`p.length = base + q.length`):
every active transition of `q` corresponds one-for-one to an active transition of `p`. -/
theorem programToBlock_step {q p : Program} {base : Nat} {exits : Fin 0 → Nat}
    (hinst : Installed (programToBlock q) p base exits) (hlen : p.length = base + q.length)
    {s s' : Nat} {td td' : TapeData} (hs : s < q.length)
    (hstep : step q (s, td) = some (s', td')) :
    step p (base + s, td) = some (base + s', td') ∧ s' < q.length := by
  unfold step at hstep ⊢
  rw [programToBlock_lookup hinst hs td.2.1]
  cases hl : lookup q s td.2.1 with
  | none => simp only [hl, Option.bind_none] at hstep; cases hstep
  | some ins =>
      simp only [hl, Option.map_some, Option.bind_some] at hstep ⊢
      by_cases hlt : ins.1 < q.length
      · have hltp : base + ins.1 < p.length := by omega
        simp only [hlt, ↓reduceIte, shiftInstr, hltp] at hstep ⊢
        cases ha : action ins.2 td with
        | none => simp only [ha, Option.map_none] at hstep; cases hstep
        | some t' =>
            simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            exact ⟨rfl, hlt⟩
      · simp only [hlt, ↓reduceIte] at hstep; cases hstep

/-- Exact zero-overhead multi-step preservation for a tail-installed `programToBlock q`: any
`t`-step execution of `q` from a valid state `s < q.length` runs in exact `t` transitions of `p`. -/
theorem programToBlock_exec {q p : Program} {base : Nat} {exits : Fin 0 → Nat}
    (hinst : Installed (programToBlock q) p base exits) (hlen : p.length = base + q.length) :
    ∀ {t s s' : Nat} {td td' : TapeData}, s < q.length →
      Executes (step q) (s, td) t (s', td') →
      Executes (step p) (base + s, td) t (base + s', td') ∧ s' < q.length := by
  intro t s s' td td' hs hex
  generalize hc₁ : (s, td) = c₁ at hex
  generalize hc₂ : (s', td') = c₂ at hex
  induction hex generalizing s td with
  | refl =>
      cases hc₁.trans hc₂.symm
      exact ⟨Executes.refl _, hs⟩
  | next hst _ ih =>
      rename_i a b c n
      rcases b with ⟨s₁, td₁⟩
      subst hc₁
      obtain ⟨hst', hs₁⟩ := programToBlock_step hinst hlen hs hst
      obtain ⟨hex', hs'⟩ := ih hs₁ rfl hc₂
      exact ⟨Executes.next hst' hex', hs'⟩

/-- Halting-output preservation for an installed `programToBlock q`: `haltOutput` depends only on
the opcode (`ins.2`) and head symbol, both preserved identically by `shiftInstr`. -/
theorem programToBlock_haltOutput {q p : Program} {base : Nat} {exits : Fin 0 → Nat}
    (hinst : Installed (programToBlock q) p base exits) {s : Nat} (hs : s < q.length)
    (td : TapeData) :
    haltOutput p (base + s, td) = haltOutput q (s, td) := by
  unfold haltOutput
  rw [programToBlock_lookup hinst hs td.2.1]
  cases lookup q s td.2.1 with
  | none => rfl
  | some ins => rfl

/-- Closed physical `BinaryMachine.Program` wiring a two-exit tape transducer `B_tr : Block 2`
to halt with `false` on exit `0` and execute `p_sat` directly with zero overhead on exit `1`. -/
def composeTransducerDecider (B_tr : Block 2) (p_sat : Program) : Program :=
  (B_tr.seq2 (Block.haltBool false) (programToBlock (ensureNonEmptyProg p_sat))).toProgram

/-- Installed-block projections for `composeTransducerDecider B_tr p_sat`. -/
theorem composeTransducerDecider_parts (B_tr : Block 2) (p_sat : Program) :
    let p := composeTransducerDecider B_tr p_sat
    let q := ensureNonEmptyProg p_sat
    let bRej := 0 + B_tr.len
    let bSat := bRej + (Block.haltBool false).len
    Installed B_tr p 0 (exits2 bRej bSat) ∧
      Installed (Block.haltBool false) p bRej Fin.elim0 ∧
      Installed (programToBlock q) p bSat Fin.elim0 ∧
      p.length = bSat + q.length := by
  dsimp only [composeTransducerDecider]
  have hH0_pos : 0 < (Block.haltBool false).len := by rw [Block.haltBool_len]; decide
  have hQ_pos : 0 < (programToBlock (ensureNonEmptyProg p_sat)).len := ensureNonEmptyProg_pos p_sat
  have hfull := Installed.toProgram
    (B_tr.seq2 (Block.haltBool false) (programToBlock (ensureNonEmptyProg p_sat)))
  obtain ⟨hTr, hRej, hSat⟩ := hfull.seq2_parts (Or.inr hH0_pos) (Or.inr hQ_pos)
  rw [entry_of_pos hH0_pos, entry_of_pos hQ_pos] at hTr
  refine ⟨hTr, hRej, hSat, ?_⟩
  simp only [Block.toProgram, Block.rows_length, Block.seq2_len, programToBlock_len, Nat.zero_add]

/-- Reject-branch physical execution of `composeTransducerDecider B_tr p_sat`: if `B_tr` reaches
exit `0` in `t₁` steps, the composite machine halts with `some false` within `t₁ + 2` steps. -/
theorem composeTransducerDecider_eval_reject {B_tr : Block 2} {p_sat : Program} {u : Word}
    {t₁ B : Nat} {td : TapeData}
    (htr : Executes (step (composeTransducerDecider B_tr p_sat)) (initial u) t₁
      (0 + B_tr.len, td))
    (hB : t₁ + 2 ≤ B) :
    BinaryMachine.evaluate (composeTransducerDecider B_tr p_sat) u B = some false := by
  obtain ⟨_, hRej, _, _⟩ := composeTransducerDecider_parts B_tr p_sat
  have hH := Block.haltBool_exec false hRej td
  exact evaluate_of_executes_halt (by clear * - hB; omega) (execComp htr hH.1) hH.2

/-- Accept/pass-branch physical execution of `composeTransducerDecider B_tr p_sat`: if `B_tr`
reaches exit `1` in `t₁` steps with tape `(initial v).2`, and `p_sat` evaluates `v` to `some b`
within `B₂` steps, then the composite machine halts with `some b` within `t₁ + B₂` steps. -/
theorem composeTransducerDecider_eval_pass {B_tr : Block 2} {p_sat : Program} {u v : Word}
    {t₁ B₂ B : Nat} {b : Bool}
    (htr : Executes (step (composeTransducerDecider B_tr p_sat)) (initial u) t₁
      (0 + B_tr.len + (Block.haltBool false).len, (initial v).2))
    (hsat : BinaryMachine.evaluate p_sat v B₂ = some b)
    (hB : t₁ + B₂ ≤ B) :
    BinaryMachine.evaluate (composeTransducerDecider B_tr p_sat) u B = some b := by
  obtain ⟨_, _, hSat, hplen⟩ := composeTransducerDecider_parts B_tr p_sat
  have hqeq : ensureNonEmptyProg p_sat = p_sat := ensureNonEmptyProg_eq_of_evaluate hsat
  have hpos : 0 < p_sat.length := program_length_pos_of_evaluate hsat
  rw [hqeq] at hSat hplen
  obtain ⟨t₂, ht₂, ⟨s', td'⟩, hex₂, ho₂⟩ := (BinaryMachine.evaluate_spec p_sat v B₂ b).mp hsat
  obtain ⟨hex₂', hs'⟩ := programToBlock_exec hSat hplen hpos hex₂
  have ho₂' : haltOutput (composeTransducerDecider B_tr p_sat)
      (0 + B_tr.len + (Block.haltBool false).len + s', td') = some b := by
    rw [programToBlock_haltOutput hSat hs' td', ho₂]
  rw [Nat.add_zero] at hex₂'
  exact evaluate_of_executes_halt (by clear * - ht₂ hB; omega) (execComp htr hex₂') ho₂'

/-! ## Section 4B: Computable `BinaryMachine` Williams System (`BMWilliamsComplexitySystem`) -/

/-- Canonical binary tape encoding of a `CircuitUNSAT` query `(n, π, D)` for physical
`BinaryMachine` deciders. -/
def satQueryWord (n : Nat) (π : Word) (D : OracleCircuit.Circuit) : Word :=
  bmPairWord (OracleCircuit.unary n ++ OracleCircuit.encode D) π

/-- Predicate asserting that witness word `y` decodes via `bmPairWord xs π` to an easy-witness
circuit `C` (`|xs| ≤ S (|x| + pad)`, `C.varCount = |x| + pad`) paired with a certificate `π`
(`|π| ≤ certLen (|x| + pad)`). -/
def ValidDefectWitness (pad : Nat) (S certLen : Nat → Nat) (x y : Word)
    (C : OracleCircuit.Circuit) (π : Word) : Prop :=
  ∃ xs : Word, y = bmPairWord xs π ∧ xs.length ≤ S (x.length + pad) ∧
    π.length ≤ certLen (x.length + pad) ∧
    OracleCircuit.parse xs = some C ∧ C.varCount = x.length + pad

/-- Uniqueness of `(C, π)` decoded from `ValidDefectWitness`, by injectivity of `bmPairWord`. -/
theorem validDefectWitness_unique {pad : Nat} {S certLen : Nat → Nat} {x y : Word}
    {C₁ C₂ : OracleCircuit.Circuit} {cert₁ cert₂ : Word}
    (h₁ : ValidDefectWitness pad S certLen x y C₁ cert₁)
    (h₂ : ValidDefectWitness pad S certLen x y C₂ cert₂) :
    C₁ = C₂ ∧ cert₁ = cert₂ := by
  rcases h₁ with ⟨xs₁, hy₁, _, _, hp₁, _⟩
  rcases h₂ with ⟨xs₂, hy₂, _, _, hp₂, _⟩
  have heq : bmPairWord xs₁ cert₁ = bmPairWord xs₂ cert₂ := hy₁.symm.trans hy₂
  have hunp := congrArg bmUnpairWord heq
  rw [bmUnpairWord_bmPairWord, bmUnpairWord_bmPairWord] at hunp
  cases hunp
  rw [hp₁] at hp₂
  cases hp₂
  exact ⟨rfl, rfl⟩

/-- Exact length bound on any witness word `y` satisfying `ValidDefectWitness`. -/
theorem validDefectWitness_length_le {pad : Nat} {S certLen : Nat → Nat} {x y : Word}
    {C : OracleCircuit.Circuit} {π : Word}
    (h : ValidDefectWitness pad S certLen x y C π) :
    y.length ≤ 2 * S (x.length + pad) + certLen (x.length + pad) + 2 := by
  rcases h with ⟨xs, rfl, hxs, hπ, _, _⟩
  rw [bmPairWord_length]
  omega

/-- Physical `BinaryMachine` transducer realizing a `DefectCircuitSpec V D_bound`:
given `bmPairWord x y` on the tape, `block` runs in `O(T_tr |x| + |x| + 1)` transitions and either
rejects via exit `0` when `y` is not a valid `(C, π)` witness, or compiles `D := spec.defect x' C`
onto the tape as `satQueryWord (|x| + pad) π D` and exits `1`. -/
structure ComputableDefectTransducer (V : SuccinctTableVerifier) (pad : Nat)
    (S D_bound certLen T_tr : Nat → Nat) where
  spec : DefectCircuitSpec V D_bound
  block : Block 2
  len_pos : 0 < block.len
  c_tr : Nat
  runs : ∀ (p : Program) (exits : Fin 2 → Nat),
    Installed block p 0 exits →
    ∀ (x y : Word),
      ∃ t ≤ c_tr * (T_tr x.length + x.length + 1),
        (∃ td, Executes (step p) (initial (bmPairWord x y)) t (exits 0, td) ∧
          ∀ C π, ¬ ValidDefectWitness pad S certLen x y C π) ∨
        (∃ C π, ValidDefectWitness pad S certLen x y C π ∧
          Executes (step p) (initial (bmPairWord x y)) t
            (exits 1, (initial (satQueryWord (x.length + pad) π
              (spec.defect (x ++ List.replicate pad false) C))).2))

/-- Physical `BinaryMachine` realization of `FasterThanBruteForceSAT D_bound T_fast`:
`prog` evaluates `spec.verifyUNSAT n π D` on `satQueryWord n π D` within
`c_sat * (T_fast n + n + 1)` transitions for every valid `(n, π, D)` query. -/
structure ComputableFasterThanBruteForceSAT (D_bound T_fast : Nat → Nat) where
  spec : FasterThanBruteForceSAT D_bound T_fast
  prog : BinaryMachine.Program
  c_sat : Nat
  evaluates : ∀ (n : Nat) (D : OracleCircuit.Circuit) (π : Word),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    π.length ≤ spec.certLen n →
    BinaryMachine.evaluate prog (satQueryWord n π D) (c_sat * (T_fast n + n + 1)) =
      some (spec.verifyUNSAT n π D)

/-- Physical `BinaryMachine` realization of `AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile`:
`prog` executes the `fastZetaNat`-based `SYM⁺` batch `CircuitUNSAT` verifier on `satQueryWord n [] D`
within `c_sat * (symPlusSatTime splitK M_bound T_compile n + n + 1)` transitions. -/
structure ComputableSymPlusBatchSAT (D_bound splitK M_bound T_compile : Nat → Nat) where
  batch : AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile
  prog : BinaryMachine.Program
  c_sat : Nat
  evaluates : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    BinaryMachine.evaluate prog (satQueryWord n [] D)
      (c_sat * (symPlusSatTime splitK M_bound T_compile n + n + 1)) =
      some ((symPlusBatch_to_fasterThanBruteForceSAT batch).verifyUNSAT n [] D)

/-- Convert any `ComputableSymPlusBatchSAT` into a `ComputableFasterThanBruteForceSAT` with zero
certificate length (`certLen _ := 0`) and identical transition budget `symPlusSatTime`. -/
def ComputableSymPlusBatchSAT.toFasterThanBruteForceSAT
    {D_bound splitK M_bound T_compile : Nat → Nat}
    (hBatch : ComputableSymPlusBatchSAT D_bound splitK M_bound T_compile) :
    ComputableFasterThanBruteForceSAT D_bound (symPlusSatTime splitK M_bound T_compile) where
  spec := symPlusBatch_to_fasterThanBruteForceSAT hBatch.batch
  prog := hBatch.prog
  c_sat := hBatch.c_sat
  evaluates n D π hWf hVar hLen hπ := by
    obtain rfl : π = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hπ)
    exact hBatch.evaluates n D hWf hVar hLen

/-- **Physical `BinaryMachine` Witness-Compression Execution (`bm_compressed_witness_to_ntime_witness`):**
combining a `ComputableDefectTransducer` `tr` with a `ComputableFasterThanBruteForceSAT` decider
`sat` via `composeTransducerDecider` places `L` unconditionally in
`InBM_NTIME_Witness (S(n+pad) + certLen(n+pad)) (T_tr n + T_fast(n+pad))`. -/
theorem bm_compressed_witness_to_ntime_witness
    (V : SuccinctTableVerifier) (pad : Nat) (L : Word → Bool)
    (S D_bound T_tr T_fast : Nat → Nat)
    (sat : ComputableFasterThanBruteForceSAT D_bound T_fast)
    (tr : ComputableDefectTransducer V pad S D_bound sat.spec.certLen T_tr)
    (hEasy : HasEasyWitnesses V S)
    (hV : ∀ x : Word, L x = true ↔ ∃ W : Word, AcceptsTable V (x ++ List.replicate pad false) W = true) :
    InBM_NTIME_Witness
      (fun n => S (n + pad) + sat.spec.certLen (n + pad))
      (fun n => T_tr n + T_fast (n + pad)) L := by
  let p_comb := composeTransducerDecider tr.block sat.prog
  let c_comb := tr.c_tr + sat.c_sat * (pad + 1) + 4
  refine ⟨p_comb, c_comb, fun x => ?_⟩
  let x' := x ++ List.replicate pad false
  have hx'_len : x'.length = x.length + pad := by
    simp only [x', List.length_append, List.length_replicate]
  let B := c_comb * (T_tr x.length + T_fast (x.length + pad) + x.length + 1)
  obtain ⟨hTr, _, _, _⟩ := composeTransducerDecider_parts tr.block sat.prog
  have hB_tr : tr.c_tr * (T_tr x.length + x.length + 1) + 2 ≤ B := by
    dsimp only [B, c_comb]
    have h1 : tr.c_tr * (T_tr x.length + x.length + 1) ≤
        tr.c_tr * (T_tr x.length + T_fast (x.length + pad) + x.length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ≤ 4 * (T_tr x.length + T_fast (x.length + pad) + x.length + 1) := by omega
    rw [Nat.add_mul, Nat.add_mul]
    clear * - h1 h2; omega
  have hB_both : tr.c_tr * (T_tr x.length + x.length + 1) +
      sat.c_sat * (T_fast (x.length + pad) + (x.length + pad) + 1) ≤ B := by
    dsimp only [B, c_comb]
    have h1 : tr.c_tr * (T_tr x.length + x.length + 1) ≤
        tr.c_tr * (T_tr x.length + T_fast (x.length + pad) + x.length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hpad_lin : T_fast (x.length + pad) + (x.length + pad) + 1 ≤
        (pad + 1) * (T_fast (x.length + pad) + x.length + 1) := by
      have hpa : pad ≤ pad * (T_fast (x.length + pad) + x.length + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      rw [Nat.add_mul, Nat.one_mul]
      clear * - hpa; omega
    have h2 : sat.c_sat * (T_fast (x.length + pad) + (x.length + pad) + 1) ≤
        sat.c_sat * (pad + 1) * (T_tr x.length + T_fast (x.length + pad) + x.length + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (le_trans hpad_lin (Nat.mul_le_mul_left _ (by omega)))
    rw [Nat.add_mul, Nat.add_mul]
    clear * - h1 h2; omega
  have hrun : ∀ y : Word,
      (BinaryMachine.evaluate p_comb (bmPairWord x y) B = some false ∧
        ∀ C π, ¬ ValidDefectWitness pad S sat.spec.certLen x y C π) ∨
      (∃ C π, ValidDefectWitness pad S sat.spec.certLen x y C π ∧
        BinaryMachine.evaluate p_comb (bmPairWord x y) B =
          some (sat.spec.verifyUNSAT (x.length + pad) π (tr.spec.defect x' C))) := fun y => by
    obtain ⟨t₁, ht₁, hcase⟩ := tr.runs p_comb _ hTr x y
    rcases hcase with ⟨td, hex, hno⟩ | ⟨C, π, hval, hex⟩
    · left
      dsimp only [exits2] at hex
      exact ⟨composeTransducerDecider_eval_reject hex (by clear * - ht₁ hB_tr; omega), hno⟩
    · right
      dsimp only [exits2] at hex
      rcases hval with ⟨xs, hy_eq, hxs_le, hπ_le, hp_xs, hvc_C⟩
      have hwf_C : C.WellFormed := OracleCircuit.parse_wellFormed xs C hp_xs
      have hvc_x' : C.varCount = x'.length := hvc_C.trans hx'_len.symm
      have hwf_D := tr.spec.wellFormed x' C hwf_C hvc_x'
      have hvc_D : (tr.spec.defect x' C).varCount = x.length + pad :=
        (tr.spec.varCount_eq x' C hwf_C hvc_x').trans hx'_len
      have hlen_D : (OracleCircuit.encode (tr.spec.defect x' C)).length ≤ D_bound (x.length + pad) :=
        hx'_len ▸ tr.spec.size_le x' C hwf_C hvc_x'
      have hsat := sat.evaluates (x.length + pad) (tr.spec.defect x' C) π hwf_D hvc_D hlen_D hπ_le
      refine ⟨C, π, ⟨xs, hy_eq, hxs_le, hπ_le, hp_xs, hvc_C⟩, ?_⟩
      exact composeTransducerDecider_eval_pass hex hsat (by clear * - ht₁ hB_both; omega)
  refine ⟨fun y => ?_, fun y hy_acc => ?_, ?_⟩
  · rcases hrun y with ⟨hev, _⟩ | ⟨C, π, _, hev⟩
    · exact ⟨false, hev⟩
    · exact ⟨sat.spec.verifyUNSAT (x.length + pad) π (tr.spec.defect x' C), hev⟩
  · rcases hrun y with ⟨hev, _⟩ | ⟨C, π, hval, _⟩
    · rw [hy_acc] at hev; cases hev
    · have hlen := validDefectWitness_length_le hval
      have h4 : 4 ≤ c_comb := by dsimp only [c_comb]; omega
      have hmul : 4 * (S (x.length + pad) + sat.spec.certLen (x.length + pad) + x.length + 1) ≤
          c_comb * (S (x.length + pad) + sat.spec.certLen (x.length + pad) + x.length + 1) :=
        Nat.mul_le_mul_right _ h4
      dsimp only
      clear * - hlen hmul; omega
  · rw [hV x, easy_witness_defect_unsat_collapse V hEasy tr.spec sat.spec x']
    constructor
    · rintro ⟨xs, hxs_mem, C, hp_xs, hvc_x', π, hπ_le, hver⟩
      have hxs_le : xs.length ≤ S (x.length + pad) := hx'_len ▸ (mem_wordsUpTo_iff _ xs).mp hxs_mem
      have hπ_le' : π.length ≤ sat.spec.certLen (x.length + pad) := hx'_len ▸ hπ_le
      have hvc_C : C.varCount = x.length + pad := hvc_x'.trans hx'_len
      have hval : ValidDefectWitness pad S sat.spec.certLen x (bmPairWord xs π) C π :=
        ⟨xs, rfl, hxs_le, hπ_le', hp_xs, hvc_C⟩
      refine ⟨bmPairWord xs π, ?_⟩
      rcases hrun (bmPairWord xs π) with ⟨_, hno⟩ | ⟨C', π', hval', hev⟩
      · exact absurd hval (hno C π)
      · obtain ⟨rfl, rfl⟩ := validDefectWitness_unique hval hval'
        have hver' : sat.spec.verifyUNSAT (x.length + pad) π (tr.spec.defect x' C) = true := by
          simpa only [hx'_len] using hver
        rw [hev, hver']
    · rintro ⟨y, hy_acc⟩
      rcases hrun y with ⟨hev, _⟩ | ⟨C, π, hval, hev⟩
      · rw [hy_acc] at hev; cases hev
      · rw [hy_acc, Option.some.injEq] at hev
        rcases hval with ⟨xs, _, hxs_le, hπ_le, hp_xs, hvc_C⟩
        refine ⟨xs, (mem_wordsUpTo_iff _ xs).mpr (hx'_len.symm ▸ hxs_le), C, hp_xs,
          hvc_C.trans hx'_len.symm, π, hx'_len.symm ▸ hπ_le, ?_⟩
        simpa only [hx'_len] using hev.symm

/-- Constructive prefix maximum `max_{k < n₀} f k`, used to absorb finite prefixes into the
multiplicative constant of `InBM_NTIME_Witness`. -/
private def maxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxUpTo f n) (f n)

private theorem le_maxUpTo (f : Nat → Nat) : ∀ {n₀ n : Nat}, n < n₀ → f n ≤ maxUpTo f n₀
  | 0, _, h => nomatch h
  | n₀ + 1, n, h => by
      by_cases heq : n = n₀
      · subst heq; exact Nat.le_max_right _ _
      · exact le_trans (le_maxUpTo f (by omega)) (Nat.le_max_left _ _)

/-- **Constant-Factor & Eventual Monotonicity of `InBM_NTIME_Witness`:**
if `W₁ n ≤ c_w * (W₂ n + n + 1)` and `T₁ n ≤ c_t * (T₂ n + n + 1)` hold for all `n ≥ n₀`, then
`InBM_NTIME_Witness W₁ T₁ L → InBM_NTIME_Witness W₂ T₂ L` using the exact same physical
`BinaryMachine.Program` with an appropriately scaled constant. -/
theorem inBM_ntime_witness_eventually_scale {W₁ W₂ T₁ T₂ : Nat → Nat} {L : Word → Bool}
    (hW : ∃ n₀ c_w, ∀ n ≥ n₀, W₁ n ≤ c_w * (W₂ n + n + 1))
    (hT : ∃ n₀ c_t, ∀ n ≥ n₀, T₁ n ≤ c_t * (T₂ n + n + 1))
    (hL : InBM_NTIME_Witness W₁ T₁ L) :
    InBM_NTIME_Witness W₂ T₂ L := by
  rcases hW with ⟨nW, c_w, hW⟩
  rcases hT with ⟨nT, c_t, hT⟩
  rcases hL with ⟨p, c, hp⟩
  let n₀ := max nW nT
  let K := c_w + c_t + maxUpTo W₁ n₀ + maxUpTo T₁ n₀ + 1
  have hW_all : ∀ n, W₁ n + n + 1 ≤ K * (W₂ n + n + 1) := fun n => by
    have h1 : W₁ n ≤ (c_w + maxUpTo W₁ n₀) * (W₂ n + n + 1) := by
      if hlt : n < n₀ then
        have hm := le_maxUpTo W₁ hlt
        have hmul : maxUpTo W₁ n₀ ≤ (c_w + maxUpTo W₁ n₀) * (W₂ n + n + 1) :=
          le_trans (Nat.le_add_left _ c_w) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        exact le_trans hm hmul
      else
        have hge : nW ≤ n := le_trans (Nat.le_max_left _ _) (Nat.le_of_not_lt hlt)
        exact le_trans (hW n hge) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have h2 : n + 1 ≤ 1 * (W₂ n + n + 1) := by rw [Nat.one_mul]; omega
    have h3 : (c_w + maxUpTo W₁ n₀) + 1 ≤ K := by dsimp only [K]; omega
    have h4 := Nat.add_le_add h1 h2
    rw [← Nat.add_mul] at h4
    exact le_trans (by clear * - h4; omega) (Nat.mul_le_mul_right _ h3)
  have hT_all : ∀ n, T₁ n + n + 1 ≤ K * (T₂ n + n + 1) := fun n => by
    have h1 : T₁ n ≤ (c_t + maxUpTo T₁ n₀) * (T₂ n + n + 1) := by
      if hlt : n < n₀ then
        have hm := le_maxUpTo T₁ hlt
        have hmul : maxUpTo T₁ n₀ ≤ (c_t + maxUpTo T₁ n₀) * (T₂ n + n + 1) :=
          le_trans (Nat.le_add_left _ c_t) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        exact le_trans hm hmul
      else
        have hge : nT ≤ n := le_trans (Nat.le_max_right _ _) (Nat.le_of_not_lt hlt)
        exact le_trans (hT n hge) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have h2 : n + 1 ≤ 1 * (T₂ n + n + 1) := by rw [Nat.one_mul]; omega
    have h3 : (c_t + maxUpTo T₁ n₀) + 1 ≤ K := by dsimp only [K]; omega
    have h4 := Nat.add_le_add h1 h2
    rw [← Nat.add_mul] at h4
    exact le_trans (by clear * - h4; omega) (Nat.mul_le_mul_right _ h3)
  refine ⟨p, c * K, fun x => ?_⟩
  have hB : c * (T₁ x.length + x.length + 1) ≤ c * K * (T₂ x.length + x.length + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (hT_all x.length)
  have hWle : c * (W₁ x.length + x.length + 1) + 1 ≤ c * K * (W₂ x.length + x.length + 1) + 1 := by
    rw [Nat.mul_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_left c (hW_all x.length)) 1
  refine ⟨fun y => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (hp x).1 y
    exact ⟨b, evaluate_mono hB hb⟩
  · obtain ⟨b, hb⟩ := (hp x).1 y
    have hsame := evaluate_mono hB hb
    rw [hy] at hsame
    cases hsame
    exact le_trans ((hp x).2.1 y hb) hWle
  · rw [(hp x).2.2]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, evaluate_mono hB hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨b, hb⟩ := (hp x).1 y
      have hsame := evaluate_mono hB hb
      rw [hy] at hsame
      cases hsame
      exact ⟨y, hb⟩

/-- Concrete computable complexity-class system for Williams's algorithmic method, replacing the
uninhabitable abstract `WilliamsComplexitySystem` with physically realized `BinaryMachine`
computability bounds (`ComputableDefectTransducer` and `ComputableFasterThanBruteForceSAT`). -/
structure BMWilliamsComplexitySystem where
  InNTIME : (Nat → Nat) → (Word → Bool) → Prop
  InNTIME_Witness : (Nat → Nat) → (Nat → Nat) → (Word → Bool) → Prop
  nexp_verifier : ∀ L : Word → Bool, InNTIME (fun n => 2 ^ n) L →
    ∃ (pad : Nat) (V : SuccinctTableVerifier), ∀ x : Word,
      L x = true ↔ ∃ W : Word, AcceptsTable V (x ++ List.replicate pad false) W = true
  compressed_witness_to_ntime_witness :
    ∀ (V : SuccinctTableVerifier) (pad : Nat) (L : Word → Bool)
      (S D_bound T_tr T_fast : Nat → Nat)
      (sat : ComputableFasterThanBruteForceSAT D_bound T_fast),
      ComputableDefectTransducer V pad S D_bound sat.spec.certLen T_tr →
      HasEasyWitnesses V S →
      (∀ x : Word, L x = true ↔ ∃ W : Word, AcceptsTable V (x ++ List.replicate pad false) W = true) →
      InNTIME_Witness (fun n => S (n + pad) + sat.spec.certLen (n + pad))
        (fun n => T_tr n + T_fast (n + pad)) L
  ntime_witness_eventually_scale :
    ∀ {W₁ W₂ T₁ T₂ : Nat → Nat} {L : Word → Bool},
      (∃ n₀ c_w, ∀ n ≥ n₀, W₁ n ≤ c_w * (W₂ n + n + 1)) →
      (∃ n₀ c_t, ∀ n ≥ n₀, T₁ n ≤ c_t * (T₂ n + n + 1)) →
      InNTIME_Witness W₁ T₁ L → InNTIME_Witness W₂ T₂ L
  ntime_witness_hierarchy :
    ∀ {W T : Nat → Nat},
      (∃ n₀, ∀ n ≥ n₀, W n ≤ 2 ^ (n / 3)) →
      (∃ n₀, ∀ n ≥ n₀, T n * (n + 2) ^ 15 ≤ 2 ^ n) →
      ∃ L : Word → Bool, InNTIME (fun n => 2 ^ n) L ∧ ¬ InNTIME_Witness W T L

/-- **Concrete Physical `BinaryMachine` Instantiation of `BMWilliamsComplexitySystem`:**
zero unproved assumption fields, backed entirely by physical `BinaryMachine` execution,
exponential witness compilation (`bm_nexp_verifier`), zero-overhead transducer-decider composition
(`bm_compressed_witness_to_ntime_witness`), and delayed diagonalization
(`bm_ntime_witness_hierarchy`). -/
def binaryMachineWilliamsSystem : BMWilliamsComplexitySystem where
  InNTIME := InBM_NTIME
  InNTIME_Witness := InBM_NTIME_Witness
  nexp_verifier := bm_nexp_verifier
  compressed_witness_to_ntime_witness := bm_compressed_witness_to_ntime_witness
  ntime_witness_eventually_scale := inBM_ntime_witness_eventually_scale
  ntime_witness_hierarchy := bm_ntime_witness_hierarchy

/-! ## Section 5: Unconditional Concrete `BinaryMachine` Lower-Bound Specializations -/

/-- `diagLang` belongs to `InBM_NE`. -/
theorem diagLang_in_bm_ne : InBM_NE diagLang :=
  inBM_ntime_2pow_implies_inBM_ne 1 (inBM_ntime_mono_eventually
    ⟨0, fun n _ => Nat.pow_le_pow_right (by decide) (by omega)⟩ diagLang_in_bm_ntime_2pow)

/-- `diagLang` belongs to `InBM_NEXP`. -/
theorem diagLang_in_bm_nexp : InBM_NEXP diagLang :=
  inBM_ne_implies_inBM_nexp diagLang_in_bm_ne

/-- Helper absorbing a constant input padding `pad` into a `2 ^ pad` multiplicative factor for
witness bounds `W n ≤ 2 ^ (n / 3)`. -/
private theorem bm_pad_witness_scale {W : Nat → Nat} (pad : Nat)
    (hW : ∃ n₀, ∀ n ≥ n₀, W n ≤ 2 ^ (n / 3)) :
    ∃ n₀ c_w, ∀ n ≥ n₀, W (n + pad) ≤ c_w * (2 ^ (n / 3) + n + 1) := by
  rcases hW with ⟨n₀, hn₀⟩
  refine ⟨n₀, 2 ^ pad, fun n hn => ?_⟩
  have h1 := hn₀ (n + pad) (by omega)
  have hdiv : (n + pad) / 3 ≤ n / 3 + pad := by omega
  have h2 : 2 ^ ((n + pad) / 3) ≤ 2 ^ (n / 3 + pad) := Nat.pow_le_pow_right (by decide) hdiv
  rw [Nat.pow_add, Nat.mul_comm (2 ^ (n / 3)) (2 ^ pad)] at h2
  exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left _ (by omega)))

/-- Helper absorbing a constant input padding `pad` into a `2 ^ pad` multiplicative factor for
runtime bounds `T n * (n + 2) ^ 15 ≤ 2 ^ n`. -/
private theorem bm_pad_time_scale {T_tr T_fast : Nat → Nat} (pad : Nat)
    (hTr : ∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n)
    (hSat : ∃ n₀, ∀ n ≥ n₀, T_fast n * (n + 2) ^ 15 ≤ 2 ^ n) :
    ∃ n₀ c_t, ∀ n ≥ n₀, T_tr n + T_fast (n + pad) ≤ c_t * (2 ^ n / (n + 2) ^ 15 + n + 1) := by
  rcases hTr with ⟨n₁, hn₁⟩
  rcases hSat with ⟨n₂, hn₂⟩
  refine ⟨max n₁ n₂, 2 ^ pad + 1, fun n hn => ?_⟩
  have hD_pos : 0 < (n + 2) ^ 15 := Nat.pow_pos (Nat.succ_pos _)
  have htr : T_tr n ≤ 2 ^ n / (n + 2) ^ 15 :=
    (Nat.le_div_iff_mul_le hD_pos).mpr (hn₁ n (le_trans (Nat.le_max_left _ _) hn))
  have hsat_mul : T_fast (n + pad) * (n + 2) ^ 15 ≤ 2 ^ pad * 2 ^ n := by
    have hle_p : (n + 2) ^ 15 ≤ (n + pad + 2) ^ 15 := Nat.pow_le_pow_left (by omega) 15
    have h2 := hn₂ (n + pad) (le_trans (Nat.le_max_right _ _) (le_trans hn (Nat.le_add_right n pad)))
    rw [Nat.pow_add, Nat.mul_comm (2 ^ n) (2 ^ pad)] at h2
    exact le_trans (Nat.mul_le_mul_left _ hle_p) h2
  have hdiv_lt : 2 ^ n < (2 ^ n / (n + 2) ^ 15 + 1) * (n + 2) ^ 15 := by
    have hdm := Nat.div_add_mod (2 ^ n) ((n + 2) ^ 15)
    have hrm := Nat.mod_lt (2 ^ n) hD_pos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ n / (n + 2) ^ 15)]
    clear * - hdm hrm; omega
  have hsat : T_fast (n + pad) ≤ 2 ^ pad * (2 ^ n / (n + 2) ^ 15 + 1) := by
    if hle : T_fast (n + pad) ≤ 2 ^ pad * (2 ^ n / (n + 2) ^ 15 + 1) then
      exact hle
    else
      have hgt : 2 ^ pad * (2 ^ n / (n + 2) ^ 15 + 1) < T_fast (n + pad) := Nat.lt_of_not_ge hle
      have hm1 : (2 ^ pad * (2 ^ n / (n + 2) ^ 15 + 1)) * (n + 2) ^ 15 <
          T_fast (n + pad) * (n + 2) ^ 15 :=
        Nat.mul_lt_mul_of_pos_right hgt hD_pos
      have hm2 : 2 ^ pad * 2 ^ n < 2 ^ pad * ((2 ^ n / (n + 2) ^ 15 + 1) * (n + 2) ^ 15) :=
        Nat.mul_lt_mul_of_pos_left hdiv_lt Nat.one_le_two_pow
      rw [Nat.mul_assoc] at hm1
      clear * - hsat_mul hm1 hm2; omega
  have hsat' : T_fast (n + pad) ≤ 2 ^ pad * (2 ^ n / (n + 2) ^ 15 + n + 1) :=
    le_trans hsat (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.add_mul, Nat.one_mul]
  clear * - htr hsat'; omega

/-- General algorithmic-method contradiction inside any `BMWilliamsComplexitySystem`. -/
theorem bm_williams_nexp_bridge (sys : BMWilliamsComplexitySystem)
    {S D_bound T_tr T_fast : Nat → Nat}
    (sat : ComputableFasterThanBruteForceSAT D_bound T_fast)
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ (V : SuccinctTableVerifier) (pad : Nat),
      ComputableDefectTransducer V pad S D_bound sat.spec.certLen T_tr)
    (hWitnessSmall : ∃ n₀, ∀ n ≥ n₀, S n + sat.spec.certLen n ≤ 2 ^ (n / 3))
    (hTrSmall : ∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n)
    (hSatFast : ∃ n₀, ∀ n ≥ n₀, T_fast n * (n + 2) ^ 15 ≤ 2 ^ n) : False := by
  have hT_div : ∃ n₀, ∀ n ≥ n₀, (2 ^ n / (n + 2) ^ 15) * (n + 2) ^ 15 ≤ 2 ^ n :=
    ⟨0, fun n _ => Nat.div_mul_le_self (2 ^ n) ((n + 2) ^ 15)⟩
  obtain ⟨L, hL_nexp, hL_not⟩ := sys.ntime_witness_hierarchy ⟨0, fun _ _ => le_rfl⟩ hT_div
  obtain ⟨pad, V, hV⟩ := sys.nexp_verifier L hL_nexp
  have hcomp := sys.compressed_witness_to_ntime_witness V pad L S D_bound T_tr T_fast sat
    (hDefectAll V pad) (hEasyAll V) hV
  have hW_sc := bm_pad_witness_scale (W := fun n => S n + sat.spec.certLen n) pad hWitnessSmall
  have hT_sc := bm_pad_time_scale pad hTrSmall hSatFast
  exact hL_not (sys.ntime_witness_eventually_scale hW_sc hT_sc hcomp)

/-- **Unconditional Concrete `BinaryMachine` Williams Bridge (`concrete_bm_williams_nexp_bridge`):**
completely free of any abstract complexity-system parameter. Universal easy witnesses
(`S n + certLen n ≤ 2^(n/3)`), computable defect compilation (`T_tr n * (n + 2)^15 ≤ 2^n`), and a
physical `BinaryMachine` `CircuitUNSAT` solver beating `2^n / (n + 2)^15` directly contradict
`bm_ntime_witness_hierarchy` on `diagLang`. -/
theorem concrete_bm_williams_nexp_bridge
    {S D_bound T_tr T_fast : Nat → Nat}
    (sat : ComputableFasterThanBruteForceSAT D_bound T_fast)
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ (V : SuccinctTableVerifier) (pad : Nat),
      ComputableDefectTransducer V pad S D_bound sat.spec.certLen T_tr)
    (hWitnessSmall : ∃ n₀, ∀ n ≥ n₀, S n + sat.spec.certLen n ≤ 2 ^ (n / 3))
    (hTrSmall : ∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n)
    (hSatFast : ∃ n₀, ∀ n ≥ n₀, T_fast n * (n + 2) ^ 15 ≤ 2 ^ n) : False :=
  bm_williams_nexp_bridge binaryMachineWilliamsSystem sat hEasyAll hDefectAll
    hWitnessSmall hTrSmall hSatFast

/-- Arithmetic criterion showing `symPlusSatTime splitK M_bound T_compile n * (n + 2)^15 ≤ 2^n`. -/
theorem symPlus_general_beats_n15 {splitK M_bound T_compile : Nat → Nat} (n : Nat)
    (hk : splitK n ≤ n)
    (h1 : (n - splitK n + 2) * (n + 2) ^ 15 ≤ 2 ^ splitK n)
    (h2 : T_compile n + 2 ^ splitK n * M_bound n ≤ 2 ^ (n - splitK n)) :
    symPlusSatTime splitK M_bound T_compile n * (n + 2) ^ 15 ≤ 2 ^ n := by
  have htot : symPlusSatTime splitK M_bound T_compile n ≤
      (n - splitK n + 2) * 2 ^ (n - splitK n) := by
    unfold symPlusSatTime
    rw [show n - splitK n + 2 = (n - splitK n + 1) + 1 from rfl,
      Nat.add_mul (n - splitK n + 1) 1, Nat.one_mul]
    clear * - h2; omega
  have hmul := Nat.mul_le_mul_right (2 ^ (n - splitK n)) h1
  rw [← Nat.pow_add, Nat.add_sub_of_le hk] at hmul
  have hre : (n - splitK n + 2) * 2 ^ (n - splitK n) * (n + 2) ^ 15 =
      (n - splitK n + 2) * (n + 2) ^ 15 * 2 ^ (n - splitK n) := by
    rw [Nat.mul_right_comm]
  exact le_trans (Nat.mul_le_mul_right _ htot) (by rw [hre]; exact hmul)

/-- **Unconditional Concrete `BinaryMachine` `SYM⁺` Lower-Bound Bridge
(`concrete_bm_symPlus_implies_nexp_lower_bound`):** parameter-free concrete specialization of
`WilliamsACC0Bridge.williams_symPlus_implies_nexp_lower_bound`. -/
theorem concrete_bm_symPlus_implies_nexp_lower_bound
    {S D_bound splitK M_bound T_compile T_tr : Nat → Nat}
    (hBatch : ComputableSymPlusBatchSAT D_bound splitK M_bound T_compile)
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ (V : SuccinctTableVerifier) (pad : Nat),
      ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr)
    (hS_small : ∃ n₀, ∀ n ≥ n₀, S n ≤ 2 ^ (n / 3))
    (hTrSmall : ∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n)
    (hFast : ∃ n₀, ∀ n ≥ n₀, symPlusSatTime splitK M_bound T_compile n * (n + 2) ^ 15 ≤ 2 ^ n) :
    False :=
  concrete_bm_williams_nexp_bridge hBatch.toFasterThanBruteForceSAT hEasyAll hDefectAll
    (let ⟨n₀, hn₀⟩ := hS_small
     ⟨n₀, fun n hn => by
       simpa only [ComputableSymPlusBatchSAT.toFasterThanBruteForceSAT,
         symPlusBatch_to_fasterThanBruteForceSAT, Nat.add_zero] using hn₀ n hn⟩)
    hTrSmall hFast

/-- Logarithmic split parameter `min n (16 * (floorLog2 (n + 2) + 2))` calibrated so `2 ^ splitK n`
dominates `(n + 2) ^ 16` for the concrete `BinaryMachine` `ACC^0[p^e]` bridge. -/
def bmACC0SplitK (n : Nat) : Nat :=
  min n (16 * (floorLog2 (n + 2) + 2))

/-- Monomial-count upper bound produced by `compileACC0PrimePower` at split `bmACC0SplitK`. -/
def bmACC0MonomialBound (p e : Nat) (S_acc : Nat → Nat) (d_cap b_cap n : Nat) : Nat :=
  acc0LenBound (max 1 (S_acc n)) (max 1 b_cap) (p ^ e) e (ceilLog2 (bmACC0SplitK n + 1)) d_cap

/-- Compiles a `MultiLayerACC0SimSpec` into a concrete `AdmitsSymPlusBatchSAT` at split
`bmACC0SplitK` via `acc0_primePower_representsMod_sound`. -/
def bmMultiLayerACC0_to_admitsSymPlusBatchSAT {p e d_cap b_cap : Nat}
    (hp : IsPrimeNat p) (he : 1 ≤ e) {D_bound S_acc T_compile : Nat → Nat}
    (sim : MultiLayerACC0SimSpec p e D_bound S_acc d_cap b_cap) :
    AdmitsSymPlusBatchSAT D_bound bmACC0SplitK (bmACC0MonomialBound p e S_acc d_cap b_cap)
      T_compile where
  splitK_le n := Nat.min_le_left _ _
  modBase n _ := p ^ (bmACC0SplitK n + 1)
  compileSymPlus n D :=
    if hvc : (sim.accOf n D).varCount = n then
      castSymPlusCircuit hvc (compileACC0PrimePower p e (bmACC0SplitK n + 1) (sim.accOf n D))
    else
      { symGate := fun _ => false, terms := [], deg := 0, weightBound := 0,
        terms_wf := fun _ hu => nomatch hu }
  modBase_gt n _ _ _ _ :=
    lt_of_lt_of_le (nat_pow_lt_pow_right (Nat.lt_succ_self 1) (Nat.lt_succ_self (bmACC0SplitK n)))
      (Nat.pow_le_pow_left hp.1 (bmACC0SplitK n + 1))
  terms_length_le n D hWf hVar hLen := by
    have hvc := sim.varCount_eq n D hWf hVar hLen
    simp only [hvc, ↓reduceDIte, castSymPlusCircuit_terms_len, bmACC0MonomialBound]
    have hsnd := acc0_primePower_representsMod_sound hp he
      (Nat.succ_pos (bmACC0SplitK n)) (sim.accOf n D)
    dsimp only at hsnd
    have hS_mono : acc0MaxModFanIn (sim.accOf n D).gates ≤ max 1 (S_acc n) :=
      le_trans (sim.modFanIn_le n D hWf hVar hLen) (Nat.le_max_right _ _)
    have hb_mono : acc0MaxBoolFanIn (sim.accOf n D).gates ≤ max 1 b_cap :=
      le_trans (sim.boolFanIn_le n D hWf hVar hLen) (Nat.le_max_right _ _)
    have hstep_mono : ∀ (S₁ S₂ b₁ b₂ m e_p t L₁ L₂ : Nat),
        S₁ ≤ S₂ → b₁ ≤ b₂ → L₁ ≤ L₂ →
        acc0LenStep S₁ b₁ m e_p t L₁ ≤ acc0LenStep S₂ b₂ m e_p t L₂ := by
      intro S₁ S₂ b₁ b₂ m e_p t L₁ L₂ hS hb hL
      dsimp only [acc0LenStep]
      have h1 : S₁ * L₁ + 2 ≤ S₂ * L₂ + 2 := Nat.add_le_add_right (Nat.mul_le_mul hS hL) 2
      have h2 : ((S₁ * L₁ + 2) ^ m + 2) ^ e_p + 2 ≤ ((S₂ * L₂ + 2) ^ m + 2) ^ e_p + 2 :=
        Nat.add_le_add_right
          (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left h1 m) 2) e_p) 2
      have hb1 : (L₁ + 2) ^ b₁ ≤ (L₂ + 2) ^ b₂ :=
        le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hL 2) b₁)
          (Nat.pow_le_pow_right (Nat.succ_pos _) hb)
      exact Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left h2 (3 ^ t + 1)) hb1) hL) le_rfl
    have hsame : ∀ d, acc0LenBound (acc0MaxModFanIn (sim.accOf n D).gates)
        (acc0MaxBoolFanIn (sim.accOf n D).gates) (p ^ e) e (ceilLog2 (bmACC0SplitK n + 1)) d ≤
        acc0LenBound (max 1 (S_acc n)) (max 1 b_cap) (p ^ e) e (ceilLog2 (bmACC0SplitK n + 1)) d := by
      intro d
      induction d with
      | zero => exact le_rfl
      | succ d ihd => exact hstep_mono _ _ _ _ _ _ _ _ _ hS_mono hb_mono ihd
    exact le_trans hsnd.2.2.1 (le_trans (hsame _)
      (acc0LenBound_mono _ _ _ _ _ _ _ (sim.depth_le n D hWf hVar hLen)))
  represents_eval n D hWf hVar hLen x hx := by
    have hvc := sim.varCount_eq n D hWf hVar hLen
    simp only [hvc, ↓reduceDIte, castSymPlusCircuit_evalPolyMask]
    have hsnd := acc0_primePower_representsMod_sound hp he
      (Nat.succ_pos (bmACC0SplitK n)) (sim.accOf n D)
    dsimp only at hsnd
    have hx' : x < 2 ^ (sim.accOf n D).varCount := by rw [hvc]; exact hx
    have hr := hsnd.2.2.2.1 x hx'
    have hev := sim.eval_eq n D hWf hVar hLen (maskToWord n x)
      (WilliamsPolynomialMethod.maskToWord_length n x)
    have heq_b : (sim.accOf n D).eval (maskToWord (sim.accOf n D).varCount x) =
        evalPure D (maskToWord n x) :=
      (congrArg (sim.accOf n D).eval (by rw [hvc])).trans hev
    dsimp only [SymPlusCircuit.evalPolyMask]
    rw [hr]
    simp only [heq_b]
    have h2le : 2 ≤ p ^ (bmACC0SplitK n).succ :=
      le_trans (Nat.le_self_pow (Nat.succ_ne_zero _) 2) (Nat.pow_le_pow_left hp.1 _)
    rw [Nat.mod_eq_of_lt (by clear * - h2le; omega)]

/-- Physical `BinaryMachine` multi-layer `ACC^0[p^e]` simulation specification: pairs a
`MultiLayerACC0SimSpec` with a concrete `BinaryMachine.Program` realizing the compiled
`fastZetaNat` `SYM⁺` batch `CircuitUNSAT` verifier within `symPlusSatTime` transitions. -/
structure ComputableMultiLayerACC0SimSpec {p e : Nat} (hp : IsPrimeNat p) (he : 1 ≤ e)
    (D_bound S_acc T_compile : Nat → Nat) (d_cap b_cap : Nat) where
  sim : MultiLayerACC0SimSpec p e D_bound S_acc d_cap b_cap
  prog : BinaryMachine.Program
  c_sat : Nat
  evaluates : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    BinaryMachine.evaluate prog (satQueryWord n [] D)
      (c_sat * (symPlusSatTime bmACC0SplitK (bmACC0MonomialBound p e S_acc d_cap b_cap)
        T_compile n + n + 1)) =
      some ((symPlusBatch_to_fasterThanBruteForceSAT
        (bmMultiLayerACC0_to_admitsSymPlusBatchSAT (T_compile := T_compile) hp he sim)).verifyUNSAT
          n [] D)

/-- Constructive polynomial domination `C * (n + 2) ^ E ≤ 2 ^ (n / 3)` for all sufficiently large `n`. -/
private theorem poly_le_two_pow_div3 (C E : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, C * (n + 2) ^ E ≤ 2 ^ (n / 3) := by
  rcases poly_lt_two_pow (C * 3 ^ E) E with ⟨m₀, hm₀⟩
  refine ⟨3 * m₀, fun n hn => ?_⟩
  have hdiv : m₀ ≤ n / 3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact hn)
  have h1 : n + 2 ≤ 3 * (n / 3 + 2) := by omega
  have h2 := Nat.pow_le_pow_left h1 E
  rw [Nat.mul_pow] at h2
  have h3 : C * (n + 2) ^ E ≤ C * 3 ^ E * (n / 3 + 2) ^ E := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C h2
  exact le_trans h3 (le_of_lt (hm₀ (n / 3) hdiv))

/-- Constructive polynomial domination `C * (n + 2) ^ E * (n + 2) ^ 15 ≤ 2 ^ n` for large `n`. -/
private theorem poly_mul_n15_le_two_pow (C E : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, C * (n + 2) ^ E * (n + 2) ^ 15 ≤ 2 ^ n := by
  rcases poly_lt_two_pow C (E + 15) with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun n hn => ?_⟩
  have hlt := hn₀ n hn
  rw [Nat.pow_add, ← Nat.mul_assoc] at hlt
  exact le_of_lt hlt

/-- **Unconditional Concrete `BinaryMachine` Multi-Layer `ACC^0[p^e]` Lower-Bound Bridge
(`concrete_bm_multiLayer_acc0_implies_nexp_lower_bound`):** parameter-free concrete specialization
of `WilliamsTC0AndNonUniformBarrier.williams_multiLayer_acc0_implies_nexp_lower_bound`. -/
theorem concrete_bm_multiLayer_acc0_implies_nexp_lower_bound
    {p e d_cap b_cap c_S k_S c_acc k_acc c_T k_T c_tr k_tr : Nat}
    (hp : IsPrimeNat p) (he : 1 ≤ e)
    {S D_bound S_acc T_compile T_tr : Nat → Nat}
    (hS_le : ∀ n, S n ≤ c_S * (n + 2) ^ k_S)
    (hAcc_le : ∀ n, S_acc n ≤ c_acc * (n + 2) ^ k_acc)
    (hT_le : ∀ n, T_compile n ≤ c_T * (n + 2) ^ k_T)
    (hTr_le : ∀ n, T_tr n ≤ c_tr * (n + 2) ^ k_tr)
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ (V : SuccinctTableVerifier) (pad : Nat),
      ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr)
    (sim : ComputableMultiLayerACC0SimSpec hp he D_bound S_acc T_compile d_cap b_cap) :
    False := by
  let bEff := max 1 b_cap
  let M_bound := bmACC0MonomialBound p e S_acc d_cap b_cap
  let hBatch : ComputableSymPlusBatchSAT D_bound bmACC0SplitK M_bound T_compile :=
    { batch := bmMultiLayerACC0_to_admitsSymPlusBatchSAT hp he sim.sim
      prog := sim.prog
      c_sat := sim.c_sat
      evaluates := sim.evaluates }
  have hp2 : 2 ≤ p := hp.1
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp2)
  let K_of : Nat → Nat := fun n => bmACC0SplitK n + 1
  let K_upper : Nat → Nat := fun n => 16 * (floorLog2 (n + 2) + 2) + 1
  have hK_le_up : ∀ n, K_of n ≤ K_upper n := fun n =>
    Nat.add_le_add_right (Nat.min_le_right _ _) 1
  have h3_le : ∀ n, 3 ^ ceilLog2 (K_of n) ≤ 4 * (K_upper n) ^ 2 := fun n =>
    le_trans (three_pow_ceilLog2_le (K_of n) (Nat.succ_pos _))
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (hK_le_up n) 2))
  let C_Q := ((p ^ e + 1) * e + 1) * 1157 + bEff + 2
  have hQ_bound : ∀ n,
      2 * (((p ^ e + 1) * e + 1) * (3 ^ ceilLog2 (K_of n) + 1) + bEff + 2) ≤
        2 * C_Q * (floorLog2 (n + 2) + 2) ^ 2 := fun n => by
    let lg := floorLog2 (n + 2) + 2
    have hlg1 : 1 ≤ lg := Nat.succ_pos _
    have hK_sq : (16 * lg + 1) ^ 2 ≤ 289 * lg ^ 2 := by
      have h1 : 16 * lg + 1 ≤ 17 * lg := by clear * - hlg1; omega
      have h2 := Nat.pow_le_pow_left h1 2
      have h3 : (17 * lg) ^ 2 = 289 * lg ^ 2 := by rw [Nat.mul_pow]
      exact le_trans h2 (le_of_eq h3)
    have hlg_sq1 : 1 ≤ lg ^ 2 := Nat.one_le_pow _ _ hlg1
    have h3_sq : 3 ^ ceilLog2 (K_of n) + 1 ≤ 1157 * lg ^ 2 := by
      have h1 := h3_le n
      dsimp only [K_upper] at h1
      dsimp only [lg] at hK_sq hlg_sq1 ⊢
      clear * - h1 hK_sq hlg_sq1; omega
    have hmult : ((p ^ e + 1) * e + 1) * (3 ^ ceilLog2 (K_of n) + 1) + bEff + 2 ≤ C_Q * lg ^ 2 := by
      have h1 := Nat.mul_le_mul_left ((p ^ e + 1) * e + 1) h3_sq
      have h2 : bEff + 2 ≤ (bEff + 2) * lg ^ 2 := Nat.le_mul_of_pos_right _ hlg_sq1
      have hsum := Nat.add_le_add h1 h2
      dsimp only [C_Q]
      rw [Nat.add_mul (((p ^ e + 1) * e + 1) * 1157 + bEff) 2 (lg ^ 2),
        Nat.add_mul (((p ^ e + 1) * e + 1) * 1157) bEff (lg ^ 2),
        Nat.mul_assoc ((p ^ e + 1) * e + 1) 1157 (lg ^ 2), Nat.add_assoc]
      conv_rhs => rw [Nat.add_assoc, ← Nat.add_mul bEff 2 (lg ^ 2)]
      exact hsum
    dsimp only [lg] at hmult
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hmult
  let A_S := c_acc + k_acc + 4
  have hS_pow : ∀ n, max 1 (S_acc n) + 4 ≤ 2 ^ (A_S * (floorLog2 (n + 2) + 2)) := fun n => by
    let lg := floorLog2 (n + 2) + 2
    have hlg1 : 1 ≤ lg := Nat.succ_pos _
    have hacc := hAcc_le n
    have hn_lt : n + 2 ≤ 2 ^ lg :=
      le_trans (le_of_lt (lt_two_pow_floorLog2_succ (n + 2) (Nat.succ_pos _)))
        (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_succ _))
    have hnk : (n + 2) ^ k_acc ≤ 2 ^ (k_acc * lg) := by
      have hp' := Nat.pow_le_pow_left hn_lt k_acc
      rw [← Nat.pow_mul, Nat.mul_comm lg k_acc] at hp'
      exact hp'
    have hprod : c_acc * (n + 2) ^ k_acc ≤ 2 ^ (c_acc + k_acc * lg) := by
      have hm := Nat.mul_le_mul (le_of_lt (lt_two_pow_nat c_acc)) hnk
      rwa [← Nat.pow_add] at hm
    have h5_le : max 1 (S_acc n) + 4 ≤ 2 ^ (c_acc + k_acc * lg) + 5 := by
      clear * - hacc hprod; omega
    have hexp_le : c_acc + k_acc * lg + 3 ≤ A_S * lg := by
      have h1 : c_acc ≤ c_acc * lg := Nat.le_mul_of_pos_right _ hlg1
      have hsum : A_S * lg = c_acc * lg + k_acc * lg + 4 * lg := by
        dsimp only [A_S]; rw [Nat.add_mul, Nat.add_mul]
      clear * - h1 hlg1 hsum; omega
    have hpow3 : 2 ^ (c_acc + k_acc * lg) + 5 ≤ 2 ^ (c_acc + k_acc * lg + 3) := by
      rw [Nat.pow_add 2 _ 3, show (2 ^ 3 : Nat) = 8 from rfl]
      have h1 := @Nat.one_le_two_pow (c_acc + k_acc * lg)
      clear * - h1; omega
    exact le_trans h5_le (le_trans hpow3 (Nat.pow_le_pow_right (Nat.succ_pos 1) hexp_le))
  let A_M := A_S * (2 * C_Q) ^ d_cap + 16
  have hM_bound_pow : ∀ n,
      2 ^ bmACC0SplitK n * M_bound n ≤ 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * d_cap + 1)) := fun n => by
    let lg := floorLog2 (n + 2) + 2
    have hlg1 : 1 ≤ lg := Nat.succ_pos _
    have hM_exp := acc0LenBound_pow_le (max 1 (S_acc n)) bEff (p ^ e) e
      (ceilLog2 (K_of n)) d_cap hpe_pos he (Nat.le_max_left 1 _)
    dsimp only at hM_exp
    have hQ_rhs : (2 * C_Q * lg ^ 2) ^ d_cap = (2 * C_Q) ^ d_cap * lg ^ (2 * d_cap) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 2 d_cap]
    have hpow_M : M_bound n ≤ 2 ^ (A_S * lg * ((2 * C_Q) ^ d_cap * lg ^ (2 * d_cap))) := by
      rw [Nat.pow_mul]
      exact le_trans (le_trans hM_exp (Nat.pow_le_pow_left (hS_pow n) _))
        (Nat.pow_le_pow_right Nat.one_le_two_pow
          (le_trans (Nat.pow_le_pow_left (hQ_bound n) d_cap) (le_of_eq hQ_rhs)))
    have hexp_eq : A_S * lg * ((2 * C_Q) ^ d_cap * lg ^ (2 * d_cap)) =
        A_S * (2 * C_Q) ^ d_cap * lg ^ (2 * d_cap + 1) := by
      calc A_S * lg * ((2 * C_Q) ^ d_cap * lg ^ (2 * d_cap))
          = A_S * (2 * C_Q) ^ d_cap * (lg ^ (2 * d_cap) * lg) := by
              simp only [Nat.mul_assoc]
              rw [Nat.mul_comm lg ((2 * C_Q) ^ d_cap * lg ^ (2 * d_cap)), Nat.mul_assoc]
        _ = A_S * (2 * C_Q) ^ d_cap * lg ^ (2 * d_cap + 1) := by rw [← Nat.pow_succ]
    rw [hexp_eq] at hpow_M
    have hsk_le : bmACC0SplitK n ≤ 16 * lg ^ (2 * d_cap + 1) := by
      have hlg_p : lg ≤ lg ^ (2 * d_cap + 1) := by
        calc lg = lg ^ 1 := (Nat.pow_one lg).symm
          _ ≤ lg ^ (2 * d_cap + 1) := Nat.pow_le_pow_right hlg1 (Nat.le_add_left 1 _)
      exact le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left 16 hlg_p)
    have htot := Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.le_succ 1) hsk_le) hpow_M
    rw [← Nat.pow_add] at htot
    have hA_eq : A_M * lg ^ (2 * d_cap + 1) =
        16 * lg ^ (2 * d_cap + 1) + A_S * (2 * C_Q) ^ d_cap * lg ^ (2 * d_cap + 1) := by
      dsimp only [A_M]; rw [Nat.add_mul, Nat.add_comm]
    rwa [← hA_eq] at htot
  rcases pow_polylog_lt_two_pow_half (c_T + 1) k_T A_M (2 * d_cap + 1) with ⟨n₁, hn₁⟩
  rcases polylog_lt_div 16 1 2 (Nat.le_succ 1) with ⟨n₂, hn₂⟩
  have hFast : ∃ n₀, ∀ n ≥ n₀,
      symPlusSatTime bmACC0SplitK M_bound T_compile n * (n + 2) ^ 15 ≤ 2 ^ n := by
    refine ⟨max n₁ n₂, fun n hn => ?_⟩
    have hn_n1 : n₁ ≤ n := le_trans (Nat.le_max_left _ _) hn
    have hn_n2 : n₂ ≤ n := le_trans (Nat.le_max_right _ _) hn
    have hsplit_le := hn₂ n hn_n2
    rw [Nat.pow_one] at hsplit_le
    have hsplit_eq : bmACC0SplitK n = 16 * (floorLog2 (n + 2) + 2) :=
      Nat.min_eq_right (by clear * - hsplit_le; omega)
    have h1 : (n - bmACC0SplitK n + 2) * (n + 2) ^ 15 ≤ 2 ^ bmACC0SplitK n := by
      have hnl : n + 2 ≤ 2 ^ (floorLog2 (n + 2) + 2) :=
        le_trans (le_of_lt (lt_two_pow_floorLog2_succ (n + 2) (Nat.succ_pos _)))
          (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_succ _))
      have hpow16 : (n + 2) ^ 16 ≤ 2 ^ bmACC0SplitK n := by
        rw [hsplit_eq, Nat.mul_comm 16 _, Nat.pow_mul]
        exact Nat.pow_le_pow_left hnl 16
      have hle : (n - bmACC0SplitK n + 2) * (n + 2) ^ 15 ≤ (n + 2) ^ 16 := by
        rw [show (16 : Nat) = 1 + 15 from rfl, Nat.pow_add, Nat.pow_one]
        exact Nat.mul_le_mul_right _ (by omega)
      exact le_trans hle hpow16
    have h2 : T_compile n + 2 ^ bmACC0SplitK n * M_bound n ≤ 2 ^ (n - bmACC0SplitK n) := by
      have hpow_half : 2 ^ (n / 2) ≤ 2 ^ (n - bmACC0SplitK n) :=
        Nat.pow_le_pow_right (Nat.succ_pos 1) (by rw [hsplit_eq]; clear * - hsplit_le; omega)
      have hT1 : T_compile n ≤
          c_T * (n + 2) ^ k_T * 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * d_cap + 1)) :=
        le_trans (hT_le n) (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
      have hM1 : 2 ^ bmACC0SplitK n * M_bound n ≤
          1 * (n + 2) ^ k_T * 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * d_cap + 1)) := by
        rw [Nat.one_mul]
        exact le_trans (hM_bound_pow n)
          (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
      have hsum : T_compile n + 2 ^ bmACC0SplitK n * M_bound n ≤
          (c_T + 1) * (n + 2) ^ k_T * 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * d_cap + 1)) := by
        rw [Nat.add_mul c_T 1, Nat.add_mul]
        exact Nat.add_le_add hT1 hM1
      exact le_trans hsum (le_trans (le_of_lt (hn₁ n hn_n1)) hpow_half)
    exact symPlus_general_beats_n15 n (Nat.min_le_left _ _) h1 h2
  have hS_small : ∃ n₀, ∀ n ≥ n₀, S n ≤ 2 ^ (n / 3) := by
    rcases poly_le_two_pow_div3 c_S k_S with ⟨n₀, hn₀⟩
    exact ⟨n₀, fun n hn => le_trans (hS_le n) (hn₀ n hn)⟩
  have hTr_small : ∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n := by
    rcases poly_mul_n15_le_two_pow c_tr k_tr with ⟨n₀, hn₀⟩
    exact ⟨n₀, fun n hn => le_trans (Nat.mul_le_mul_right _ (hTr_le n)) (hn₀ n hn)⟩
  exact concrete_bm_symPlus_implies_nexp_lower_bound hBatch hEasyAll hDefectAll
    hS_small hTr_small hFast

/-- Non-uniform `O(1)`-advice physical `BinaryMachine` multi-layer `ACC^0[p^e]` simulation
specification: per-input-length advice `adv n` of length `≤ advCap` plus a physical decider
realizing the compiled `SYM⁺` batch verifier of the advice-hardwired `ACC^0[p^e]` family. -/
def ComputableMultiLayerACC0WithAdviceSimSpec {p e : Nat} (hp : IsPrimeNat p) (he : 1 ≤ e)
    (D_bound S_acc T_compile : Nat → Nat) (d_cap b_cap advCap : Nat) : Prop :=
  ∃ (adv : Nat → OracleCircuit.Word) (accOf : Nat → OracleCircuit.Circuit → ACC0Circuit (p ^ e)),
    (∀ n, (adv n).length ≤ advCap) ∧
    ∃ (hspec : ∀ (n : Nat) (D : OracleCircuit.Circuit),
        D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
        acc0Depth (accOf n D).gates ≤ d_cap ∧
          acc0MaxBoolFanIn (accOf n D).gates ≤ b_cap ∧
          acc0MaxModFanIn (accOf n D).gates ≤ S_acc n ∧
          ∀ x : OracleCircuit.Word, x.length = n → (accOf n D).eval (x ++ adv n) = evalPure D x),
      let sim : MultiLayerACC0SimSpec p e D_bound S_acc d_cap b_cap :=
        { accOf := fun n D => hardwireACC0Advice n (adv n) (accOf n D)
          varCount_eq := fun _ _ _ _ _ => rfl
          depth_le := fun n D hWf hVar hLen => by
            rw [hardwireACC0Advice_depth]; exact (hspec n D hWf hVar hLen).1
          boolFanIn_le := fun n D hWf hVar hLen => by
            rw [hardwireACC0Advice_maxBoolFanIn]; exact (hspec n D hWf hVar hLen).2.1
          modFanIn_le := fun n D hWf hVar hLen => by
            rw [hardwireACC0Advice_maxModFanIn]; exact (hspec n D hWf hVar hLen).2.2.1
          eval_eq := fun n D hWf hVar hLen x hx => by
            rw [hardwireACC0Advice_eval n (adv n) (accOf n D) hx]
            exact (hspec n D hWf hVar hLen).2.2.2 x hx }
      ∃ (prog : BinaryMachine.Program) (c_sat : Nat),
        ∀ (n : Nat) (D : OracleCircuit.Circuit),
          D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
          BinaryMachine.evaluate prog (satQueryWord n [] D)
            (c_sat * (symPlusSatTime bmACC0SplitK (bmACC0MonomialBound p e S_acc d_cap b_cap)
              T_compile n + n + 1)) =
            some ((symPlusBatch_to_fasterThanBruteForceSAT
              (bmMultiLayerACC0_to_admitsSymPlusBatchSAT (T_compile := T_compile) hp he sim)).verifyUNSAT
                n [] D)

/-- **Unconditional Concrete `BinaryMachine` Non-Uniform Advice `ACC^0[p^e]` Lower-Bound Bridge
(`concrete_bm_multiLayer_acc0_advice_implies_nexp_lower_bound`):** folds `adv n` into `.const`
gates via `hardwireACC0Advice` and reduces directly to
`concrete_bm_multiLayer_acc0_implies_nexp_lower_bound`. -/
theorem concrete_bm_multiLayer_acc0_advice_implies_nexp_lower_bound
    {p e d_cap b_cap advCap c_S k_S c_acc k_acc c_T k_T c_tr k_tr : Nat}
    (hp : IsPrimeNat p) (he : 1 ≤ e)
    {S D_bound S_acc T_compile T_tr : Nat → Nat}
    (hS_le : ∀ n, S n ≤ c_S * (n + 2) ^ k_S)
    (hAcc_le : ∀ n, S_acc n ≤ c_acc * (n + 2) ^ k_acc)
    (hT_le : ∀ n, T_compile n ≤ c_T * (n + 2) ^ k_T)
    (hTr_le : ∀ n, T_tr n ≤ c_tr * (n + 2) ^ k_tr)
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ (V : SuccinctTableVerifier) (pad : Nat),
      ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr)
    (hSimAdv : ComputableMultiLayerACC0WithAdviceSimSpec hp he D_bound S_acc T_compile
      d_cap b_cap advCap) :
    False := by
  rcases hSimAdv with ⟨adv, accOf, _, hspec, prog, c_sat, heval⟩
  let sim : ComputableMultiLayerACC0SimSpec hp he D_bound S_acc T_compile d_cap b_cap :=
    { sim :=
        { accOf := fun n D => hardwireACC0Advice n (adv n) (accOf n D)
          varCount_eq := fun _ _ _ _ _ => rfl
          depth_le := fun n D hWf hVar hLen => by
            rw [hardwireACC0Advice_depth]; exact (hspec n D hWf hVar hLen).1
          boolFanIn_le := fun n D hWf hVar hLen => by
            rw [hardwireACC0Advice_maxBoolFanIn]; exact (hspec n D hWf hVar hLen).2.1
          modFanIn_le := fun n D hWf hVar hLen => by
            rw [hardwireACC0Advice_maxModFanIn]; exact (hspec n D hWf hVar hLen).2.2.1
          eval_eq := fun n D hWf hVar hLen x hx => by
            rw [hardwireACC0Advice_eval n (adv n) (accOf n D) hx]
            exact (hspec n D hWf hVar hLen).2.2.2 x hx }
      prog := prog
      c_sat := c_sat
      evaluates := heval }
  exact concrete_bm_multiLayer_acc0_implies_nexp_lower_bound hp he
    hS_le hAcc_le hT_le hTr_le hEasyAll hDefectAll sim

/-- **Concrete `BinaryMachine` Separation `InBM_NEXP ⊈ InMultiLayerACC0` from Multi-Layer
`ACC^0[p^e]` `SYM⁺` Batch Compilation (`concrete_bm_symPlus_batch_implies_nexp_not_in_acc0`):**
completely free of any abstract `WilliamsComplexitySystem` parameter. If membership of `diagLang`
in `InMultiLayerACC0` induces polynomial easy witnesses, polynomial-time physical defect
transduction, and a computable multi-layer `ACC^0[p^e]` simulator for `CircuitUNSAT` (compiled via
`acc0_primePower_representsMod_sound` into `SYM⁺`), then `diagLang` witnesses
`∃ L, InBM_NEXP L ∧ ¬ InMultiLayerACC0 L`. -/
theorem concrete_bm_symPlus_batch_implies_nexp_not_in_acc0
    (hCollapse : InMultiLayerACC0 diagLang →
      ∃ (p e d_cap b_cap c_S k_S c_acc k_acc c_T k_T c_tr k_tr : Nat)
        (hp : IsPrimeNat p) (he : 1 ≤ e)
        (S D_bound S_acc T_compile T_tr : Nat → Nat),
        (∀ n, S n ≤ c_S * (n + 2) ^ k_S) ∧
        (∀ n, S_acc n ≤ c_acc * (n + 2) ^ k_acc) ∧
        (∀ n, T_compile n ≤ c_T * (n + 2) ^ k_T) ∧
        (∀ n, T_tr n ≤ c_tr * (n + 2) ^ k_tr) ∧
        (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S) ∧
        Nonempty (∀ (V : SuccinctTableVerifier) (pad : Nat),
          ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr) ∧
        Nonempty (ComputableMultiLayerACC0SimSpec hp he D_bound S_acc T_compile d_cap b_cap)) :
    ∃ L : Word → Bool, InBM_NEXP L ∧ ¬ InMultiLayerACC0 L := by
  refine ⟨diagLang, diagLang_in_bm_nexp, fun hACC => ?_⟩
  rcases hCollapse hACC with ⟨p, e, d_cap, b_cap, c_S, k_S, c_acc, k_acc, c_T, k_T, c_tr, k_tr,
    hp, he, S, D_bound, S_acc, T_compile, T_tr, hS_le, hAcc_le, hT_le, hTr_le,
    hEasyAll, ⟨hDefectAll⟩, ⟨sim⟩⟩
  exact concrete_bm_multiLayer_acc0_implies_nexp_lower_bound hp he
    hS_le hAcc_le hT_le hTr_le hEasyAll hDefectAll sim

/-- **Direct `SYM⁺` Batch Variant of `InBM_NEXP ⊈ InMultiLayerACC0`
(`concrete_bm_symPlus_batch_contradicts_nexp_in_acc0`):** if `InMultiLayerACC0 diagLang` yields
easy witnesses (`S n ≤ 2^(n/3)`), computable defect compilation (`T_tr n * (n + 2)^15 ≤ 2^n`), and
a physical `ComputableSymPlusBatchSAT` solver beating `2^n / (n + 2)^15`, then
`∃ L, InBM_NEXP L ∧ ¬ InMultiLayerACC0 L`. -/
theorem concrete_bm_symPlus_batch_contradicts_nexp_in_acc0
    (hCollapse : InMultiLayerACC0 diagLang →
      ∃ (S D_bound splitK M_bound T_compile T_tr : Nat → Nat),
        Nonempty (ComputableSymPlusBatchSAT D_bound splitK M_bound T_compile) ∧
        (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S) ∧
        Nonempty (∀ (V : SuccinctTableVerifier) (pad : Nat),
          ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr) ∧
        (∃ n₀, ∀ n ≥ n₀, S n ≤ 2 ^ (n / 3)) ∧
        (∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n) ∧
        (∃ n₀, ∀ n ≥ n₀, symPlusSatTime splitK M_bound T_compile n * (n + 2) ^ 15 ≤ 2 ^ n)) :
    ∃ L : Word → Bool, InBM_NEXP L ∧ ¬ InMultiLayerACC0 L := by
  refine ⟨diagLang, diagLang_in_bm_nexp, fun hACC => ?_⟩
  rcases hCollapse hACC with ⟨S, D_bound, splitK, M_bound, T_compile, T_tr,
    ⟨hBatch⟩, hEasyAll, ⟨hDefectAll⟩, hS_small, hTr_small, hFast⟩
  exact concrete_bm_symPlus_implies_nexp_lower_bound hBatch hEasyAll hDefectAll
    hS_small hTr_small hFast

end PNP.WilliamsBinaryInstantiation
