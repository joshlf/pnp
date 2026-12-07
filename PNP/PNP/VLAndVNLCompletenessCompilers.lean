/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLAndVNLWitnessExtraction

/-!
# `VNL → NL` and `VNC² → NC²` Completeness Compilers

This module implements the nondeterministic log-space and uniform `NC²` circuit witnessing
compilers in namespace `PNP.VLVNLSecondOrder`:

1. **`VNL → NL` Witnessing Compiler (`vnl_witnessing_in_NL`, `vnl_defines_to_inNL`):**
   - Reuses deterministic numeric term compilation (`compileNumTermLS`, `compileNumTermLSClosed`)
     and compiles bounded `SigmaB0Form` formulas and `SOWitCN .vnl` witness DAGs into
     self-certifying `NLBitOracle` blocks via `nlEvalConnOracle`.
   - Proves `vnl_witnessing_in_NL` (`NLWitnessable`) and `vnl_defines_to_inNL`
     (`ProvablyDefinesLangCN .vnl L → InNL L`).
2. **`VNC² → NC²` Witnessing Compiler (`vnc2_witnessing_in_NC2`, `vnc2_defines_to_inNC2Circuit`):**
   - Compiles bounded `SigmaB0Form` formulas and `SOWitCN .vnc2` witness DAGs into uniform
     `O(log² n)`-depth, polynomial-size fan-in-2 `NC2Circuit` families via `nc2Mux`,
     `nc2ReduceTree`, and `nc2MatPowTable`.
   - Proves `vnc2_witnessing_in_NC2` (`NC2Witnessable`) and `vnc2_defines_to_inNC2Circuit`
     (`ProvablyDefinesLangCN .vnc2 L → InNC2Circuit L`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Nondeterministic `O(log n)`-Space Witnessing Compiler (`VNL → NL`) -/

private theorem nlBlockAt_haltTail_eq (b : List LSInstr) : LSBlockAt (b ++ [.halt false]) 0 b :=
  lsBlockAt_haltTail b

private theorem nlNatRegOracle_sound {nReg : List (Nat × Nat × Nat)}
    {valFn : Word → (Nat → Nat) → Nat} (O : LSNatRegOracle nReg valFn)
    {base outReg r B : Nat} {x : Word} {P : List NLInstr} {off k : Nat}
    {regs : Nat → Nat} {cOut : Nat} (hB0 : 0 < B)
    (hnReg : ∀ e ∈ nReg, e.2.1 < base) (hOutNReg : ∀ e ∈ nReg, e.2.1 ≠ outReg)
    (hRegBd : ∀ e ∈ nReg, regs e.2.1 < lsRegBound e.2.2 x.length)
    (ho : outReg < base) (hr : base + O.scratch ≤ r)
    (hB : lsRegBound O.minExp x.length ≤ B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off ((O.build base outReg).map NLInstr.det))
    (hSteps : NLBlockSteps P r B x off (off + ((O.build base outReg).map NLInstr.det).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + ((O.build base outReg).map NLInstr.det).length) :
    decodeRegs B r cOut outReg = valFn x (ρOf nReg regs) ∧
    ∀ j < base, j ≠ outReg → decodeRegs B r cOut j = regs j := by
  have hEx : off + ((O.build base outReg).map NLInstr.det).length < P.length := by
    have hpcLt : pcOf B r cOut < P.length := by
      dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
    rwa [hpcOut] at hpcLt
  have hVal : LSBlockValid r 0 (O.build base outReg) :=
    lsBlockValid_mono hr (Nat.le_refl 0) (O.valid base outReg hnReg ho)
  obtain ⟨rg', hReach, _, hout, hpres⟩ := O.spec base outReg r B x (O.build base outReg ++ [.halt false])
    0 regs hnReg hOutNReg hRegBd ho hr hB hvr (nlBlockAt_haltTail_eq _) (by simp)
  have hDec := nlBlockSteps_det_block_sound hB0 hvr hVal hAt hEx hSteps hpcOut (by simpa using hReach)
  rw [hDec]
  exact ⟨hout, hpres⟩

private theorem nlNatRegOracle_complete {nReg : List (Nat × Nat × Nat)}
    {valFn : Word → (Nat → Nat) → Nat} (O : LSNatRegOracle nReg valFn)
    {base outReg r B : Nat} {x : Word} {P : List NLInstr} {off : Nat}
    {regs : Nat → Nat} (hB0 : 0 < B)
    (hnReg : ∀ e ∈ nReg, e.2.1 < base) (hOutNReg : ∀ e ∈ nReg, e.2.1 ≠ outReg)
    (hRegBd : ∀ e ∈ nReg, regs e.2.1 < lsRegBound e.2.2 x.length)
    (ho : outReg < base) (hr : base + O.scratch ≤ r)
    (hB : lsRegBound O.minExp x.length ≤ B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off ((O.build base outReg).map NLInstr.det))
    (hEx : off + ((O.build base outReg).map NLInstr.det).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + ((O.build base outReg).map NLInstr.det).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + ((O.build base outReg).map NLInstr.det).length) rg') ∧
      ValidRegs B r rg' ∧ rg' outReg = valFn x (ρOf nReg regs) ∧
      ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hVal : LSBlockValid r 0 (O.build base outReg) :=
    lsBlockValid_mono hr (Nat.le_refl 0) (O.valid base outReg hnReg ho)
  obtain ⟨rg', hReach, hvr', hout, hpres⟩ := O.spec base outReg r B x (O.build base outReg ++ [.halt false])
    0 regs hnReg hOutNReg hRegBd ho hr hB hvr (nlBlockAt_haltTail_eq _) (by simp)
  obtain ⟨k, hs⟩ := nlBlockSteps_det_block_complete hB0 hvr hVal hAt hEx (by simpa using hReach)
  exact ⟨k, rg', hs, hvr', hout, hpres⟩

private theorem nlNatOracle_sound {valFn : Word → Nat} (O : LSNatOracle valFn)
    {base outReg r B : Nat} {x : Word} {P : List NLInstr} {off k : Nat}
    {regs : Nat → Nat} {cOut : Nat} (hB0 : 0 < B)
    (ho : outReg < base) (hr : base + O.scratch ≤ r)
    (hB : lsRegBound (max 1 O.minExp) x.length ≤ B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off ((O.build base outReg).map NLInstr.det))
    (hSteps : NLBlockSteps P r B x off (off + ((O.build base outReg).map NLInstr.det).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + ((O.build base outReg).map NLInstr.det).length) :
    decodeRegs B r cOut outReg = valFn x ∧
    ∀ j < base, j ≠ outReg → decodeRegs B r cOut j = regs j :=
  nlNatRegOracle_sound (lsNatRegOfClosed [] O) hB0
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    ho hr hB hvr hAt hSteps hpcOut

private theorem nlNatOracle_complete {valFn : Word → Nat} (O : LSNatOracle valFn)
    {base outReg r B : Nat} {x : Word} {P : List NLInstr} {off : Nat}
    {regs : Nat → Nat} (hB0 : 0 < B)
    (ho : outReg < base) (hr : base + O.scratch ≤ r)
    (hB : lsRegBound (max 1 O.minExp) x.length ≤ B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off ((O.build base outReg).map NLInstr.det))
    (hEx : off + ((O.build base outReg).map NLInstr.det).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + ((O.build base outReg).map NLInstr.det).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + ((O.build base outReg).map NLInstr.det).length) rg') ∧
      ValidRegs B r rg' ∧ rg' outReg = valFn x ∧
      ∀ j < base, j ≠ outReg → rg' j = regs j :=
  nlNatRegOracle_complete (lsNatRegOfClosed [] O) hB0
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    ho hr hB hvr hAt hEx

private theorem nlBitOracle_complete_cfg {ePred : Word → (Nat → Nat) → Nat → Bool}
    (O : NLBitOracle ePred) {base idxReg outReg r B : Nat} {x : Word} {P : List NLInstr}
    {off : Nat} {regs : Nat → Nat}
    (hi : idxReg < base) (ho : outReg < base) (hr : base + O.scratch ≤ r)
    (hB : lsRegBound O.minExp x.length ≤ B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (O.build base idxReg outReg))
    (hEx : off + (O.build base idxReg outReg).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + (O.build base idxReg outReg).length) k
        (encodeCfg B r off regs) (encodeCfg B r (off + (O.build base idxReg outReg).length) rg') ∧
      ValidRegs B r rg' ∧
      rg' outReg = (if ePred x regs (regs idxReg) then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
  obtain ⟨k, cOut, hs, hpc⟩ := O.complete base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx
  obtain ⟨hout, hpres⟩ := O.sound base idxReg outReg r B x P off k regs cOut hi ho hr hB hvr hAt hs hpc
  have hcEq : cOut = encodeCfg B r (off + (O.build base idxReg outReg).length) (decodeRegs B r cOut) := by
    rw [← hpc]; exact (encodeCfg_decode hB0 r cOut).symm
  exact ⟨k, decodeRegs B r cOut, hcEq ▸ hs, validRegs_decodeRegs hB0 r cOut, hout, hpres⟩

/-- Rewrites the predicate of an `NLBitOracle`, preserving `scratch` and `minExp`. -/
def NLBitOracle.eq_fun {p q : Word → (Nat → Nat) → Nat → Bool} (heq : p = q)
    (O : NLBitOracle p) : NLBitOracle q where
  scratch := O.scratch
  minExp := O.minExp
  build := O.build
  valid := O.valid
  sound := fun b i o r B x P off k regs cOut hi ho hr hB hvr hAt hs hpc =>
    heq ▸ O.sound b i o r B x P off k regs cOut hi ho hr hB hvr hAt hs hpc
  complete := O.complete

/-- Nondeterministic self-certifying `O(log n)`-space Boolean formula oracle reading bound
numeric variables `nReg`. -/
structure NLBoolRegOracle (nReg : List (Nat × Nat × Nat))
    (pred : Word → (Nat → Nat) → Bool) where
  -- Scratch registers required above `base`.
  scratch : Nat
  -- Minimum polynomial space exponent `≥ 1`.
  minExp : Nat
  -- At least exponent `1`.
  minExp_pos : 1 ≤ minExp
  -- Single-exit `NLBlock` builder writing `1`/`0` to `outReg`.
  build : (base outReg : Nat) → List NLInstr
  -- Structural validity whenever `outReg < base` and all `nReg` registers lie `< base`.
  valid : ∀ base outReg : Nat, (∀ e ∈ nReg, e.2.1 < base) → outReg < base →
    NLBlockValid (base + scratch) 0 (build base outReg)
  -- Soundness: every exiting path computes `pred x (ρOf nReg regs)` and preserves `< base` other than `outReg`.
  sound : ∀ (base outReg r B : Nat) (x : Word) (P : List NLInstr) (off k : Nat)
    (regs : Nat → Nat) (cOut : Nat),
    (∀ e ∈ nReg, e.2.1 < base) →
    (∀ e ∈ nReg, e.2.1 ≠ outReg) →
    (∀ e ∈ nReg, regs e.2.1 < lsRegBound e.2.2 x.length) →
    outReg < base → base + scratch ≤ r → lsRegBound minExp x.length ≤ B → ValidRegs B r regs →
    NLBlockAt P off (build base outReg) →
    NLBlockSteps P r B x off (off + (build base outReg).length) k (encodeCfg B r off regs) cOut →
    pcOf B r cOut = off + (build base outReg).length →
    let rg' := decodeRegs B r cOut
    rg' outReg = (if pred x (ρOf nReg regs) then 1 else 0) ∧
    ∀ j < base, j ≠ outReg → rg' j = regs j
  -- Completeness: there always exists an exiting trace whenever the block fits below `P.length`.
  complete : ∀ (base outReg r B : Nat) (x : Word) (P : List NLInstr) (off : Nat)
    (regs : Nat → Nat),
    (∀ e ∈ nReg, e.2.1 < base) →
    (∀ e ∈ nReg, e.2.1 ≠ outReg) →
    (∀ e ∈ nReg, regs e.2.1 < lsRegBound e.2.2 x.length) →
    outReg < base → base + scratch ≤ r → lsRegBound minExp x.length ≤ B → ValidRegs B r regs →
    NLBlockAt P off (build base outReg) → off + (build base outReg).length < P.length →
    ∃ k cOut,
      NLBlockSteps P r B x off (off + (build base outReg).length) k (encodeCfg B r off regs) cOut ∧
      pcOf B r cOut = off + (build base outReg).length

/-- Rewrites the predicate of an `NLBoolRegOracle`, preserving `scratch` and `minExp`. -/
def NLBoolRegOracle.eq_fun {nReg : List (Nat × Nat × Nat)}
    {p q : Word → (Nat → Nat) → Bool} (heq : p = q) (O : NLBoolRegOracle nReg p) :
    NLBoolRegOracle nReg q where
  scratch := O.scratch
  minExp := O.minExp
  minExp_pos := O.minExp_pos
  build := O.build
  valid := O.valid
  sound := fun base outReg r B x P off k regs cOut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    heq ▸ O.sound base outReg r B x P off k regs cOut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  complete := O.complete

private theorem nlBoolRegOracle_complete_cfg {nReg : List (Nat × Nat × Nat)}
    {pred : Word → (Nat → Nat) → Bool} (O : NLBoolRegOracle nReg pred)
    {base outReg r B : Nat} {x : Word} {P : List NLInstr} {off : Nat} {regs : Nat → Nat}
    (hnReg : ∀ e ∈ nReg, e.2.1 < base) (hOutNReg : ∀ e ∈ nReg, e.2.1 ≠ outReg)
    (hRegBd : ∀ e ∈ nReg, regs e.2.1 < lsRegBound e.2.2 x.length)
    (ho : outReg < base) (hr : base + O.scratch ≤ r)
    (hB : lsRegBound O.minExp x.length ≤ B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (O.build base outReg))
    (hEx : off + (O.build base outReg).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + (O.build base outReg).length) k
        (encodeCfg B r off regs) (encodeCfg B r (off + (O.build base outReg).length) rg') ∧
      ValidRegs B r rg' ∧
      rg' outReg = (if pred x (ρOf nReg regs) then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
  obtain ⟨k, cOut, hs, hpc⟩ :=
    O.complete base outReg r B x P off regs hnReg hOutNReg hRegBd ho hr hB hvr hAt hEx
  obtain ⟨hout, hpres⟩ :=
    O.sound base outReg r B x P off k regs cOut hnReg hOutNReg hRegBd ho hr hB hvr hAt hs hpc
  have hcEq : cOut = encodeCfg B r (off + (O.build base outReg).length) (decodeRegs B r cOut) := by
    rw [← hpc]; exact (encodeCfg_decode hB0 r cOut).symm
  exact ⟨k, decodeRegs B r cOut, hcEq ▸ hs, validRegs_decodeRegs hB0 r cOut, hout, hpres⟩

/-- Bundled nondeterministic `O(log n)`-space string oracle (`lenO` + `bitO`) for `SOWitCN .vnl`. -/
structure NLWordOracle (fn : Word → Word) where
  -- Deterministic log-space length calculator for `|(fn x)|`.
  lenO : LSNatOracle (fun x => (fn x).length)
  -- Nondeterministic self-certifying log-space bit-query oracle for `(fn x)[idx]`.
  bitO : NLBitOracle (fun x _ idx => OracleCircuit.lookup (fn x) idx)

/-- Rewrites the word function of an `NLWordOracle`. -/
def NLWordOracle.eq_fun {f g : Word → Word} (heq : f = g) (O : NLWordOracle f) :
    NLWordOracle g where
  lenO := LSNatOracle.eq_fun (congrArg (fun fn x => (fn x).length) heq) O.lenO
  bitO := NLBitOracle.eq_fun (by funext x _ idx; rw [heq]) O.bitO

/-- Decodes the two-sorted string environment `σ` at input `x` from `sEnv`. -/
def nlStrEnvOf (sEnv : List (Nat × Sigma NLWordOracle)) (x : Word) (U : Nat) : Word :=
  match natListLookup sEnv U with
  | some p => p.1 x
  | none => singleStr x U

/-- Extracts the deterministic length-oracle list from an `NLWordOracle` environment. -/
def nlLenEnvOf (sEnv : List (Nat × Sigma NLWordOracle)) : List (Nat × Sigma LSNatOracle) :=
  sEnv.map fun p => (p.1, ⟨fun x => (p.2.1 x).length, p.2.2.lenO⟩)

private theorem lenEnvOf_nlLenEnvOf (sEnv : List (Nat × Sigma NLWordOracle)) (x : Word) (U : Nat) :
    lenEnvOf (nlLenEnvOf sEnv) x U = (nlStrEnvOf sEnv x U).length := by
  induction sEnv with
  | nil =>
      simp only [nlLenEnvOf, List.map_nil, lenEnvOf, nlStrEnvOf, natListLookup, singleStr]
      split_ifs <;> simp
  | cons a rest ih =>
      by_cases ha : a.1 = U
      · simp only [nlLenEnvOf, List.map_cons, lenEnvOf, nlStrEnvOf, natListLookup, ha, ite_true]
      · simp only [nlLenEnvOf, List.map_cons, lenEnvOf, nlStrEnvOf, natListLookup, ha, ite_false]
        exact ih

private theorem numTerm_eval_nlStrEnvOf (sEnv : List (Nat × Sigma NLWordOracle))
    (ρ : Nat → Nat) (x : Word) (t : NumTerm) :
    t.eval ρ (nlStrEnvOf sEnv x) = t.evalLen ρ (lenEnvOf (nlLenEnvOf sEnv) x) := by
  dsimp only [NumTerm.eval]
  congr 1
  funext U
  exact (lenEnvOf_nlLenEnvOf sEnv x U).symm

private theorem nlStrEnvOf_cons (sEnv : List (Nat × Sigma NLWordOracle)) (Z : Nat)
    (fn : Word → Word) (O : NLWordOracle fn) (x : Word) :
    nlStrEnvOf ((Z, ⟨fn, O⟩) :: sEnv) x = updateEnv (nlStrEnvOf sEnv x) Z (fn x) := by
  funext U
  dsimp only [nlStrEnvOf, natListLookup, updateEnv]
  by_cases hZU : Z = U
  · simp [hZU]
  · have hUZ : U ≠ Z := Ne.symm hZU
    simp [hZU, hUZ]

private def lookupNLWordOracle (sEnv : List (Nat × Sigma NLWordOracle)) (U : Nat) :
    NLWordOracle (fun x => nlStrEnvOf sEnv x U) :=
  match h : natListLookup sEnv U with
  | some p =>
      { lenO := LSNatOracle.eq_fun (by funext x; dsimp only [nlStrEnvOf]; rw [h]) p.2.lenO
        bitO := NLBitOracle.eq_fun (by funext x _ idx; dsimp only [nlStrEnvOf]; rw [h]) p.2.bitO }
  | none =>
      if hU : U = 0 then
        { lenO := LSNatOracle.eq_fun (by
              funext x; dsimp only [nlStrEnvOf, singleStr]; rw [h]; simp only [hU, ite_true]; rfl)
            (compileNumTermLSClosed [] (.len 0))
          bitO := NLBitOracle.eq_fun (by
              funext x _ idx; dsimp only [nlStrEnvOf, singleStr]; rw [h]; simp only [hU, ite_true])
            nlInputOracle }
      else
        { lenO := LSNatOracle.eq_fun (by
              funext x; dsimp only [nlStrEnvOf, singleStr]; rw [h]; simp only [hU, ite_false]; rfl)
            (compileNumTermLSClosed [] .zero)
          bitO := NLBitOracle.eq_fun (by
              funext x _ idx; dsimp only [nlStrEnvOf, singleStr]; rw [h]; simp only [hU, ite_false]; rfl)
            nlFalseOracle }

private def nlBoolRegOfLS {nReg : List (Nat × Nat × Nat)} {pred : Word → (Nat → Nat) → Bool}
    (O : LSBoolRegOracle nReg pred) : NLBoolRegOracle nReg pred where
  scratch := O.scratch
  minExp := O.minExp
  minExp_pos := O.minExp_pos
  build := fun base outReg => (O.build base outReg).map NLInstr.det
  valid := fun base outReg hnReg ho => nlBlockValid_of_ls (O.valid base outReg hnReg ho)
  sound := fun base outReg r B x P off k regs cOut hnReg hOutNReg hRegBd ho hr hB hvr hAt hSteps hpc => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hEx : off + ((O.build base outReg).map NLInstr.det).length < P.length := by
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
      rwa [hpc] at hpcLt
    have hVal : LSBlockValid r 0 (O.build base outReg) :=
      lsBlockValid_mono hr (Nat.le_refl 0) (O.valid base outReg hnReg ho)
    obtain ⟨rg', hReach, _, hout, hpres⟩ := O.spec base outReg r B x (O.build base outReg ++ [.halt false])
      0 regs hnReg hOutNReg hRegBd ho hr hB hvr (nlBlockAt_haltTail_eq _) (by simp)
    have hDec := nlBlockSteps_det_block_sound hB0 hvr hVal hAt hEx hSteps hpc (by simpa using hReach)
    rw [hDec]
    exact ⟨hout, hpres⟩
  complete := fun base outReg r B x P off regs hnReg hOutNReg hRegBd ho hr hB hvr hAt hEx => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hVal : LSBlockValid r 0 (O.build base outReg) :=
      lsBlockValid_mono hr (Nat.le_refl 0) (O.valid base outReg hnReg ho)
    obtain ⟨rg', hReach, _, _, _⟩ := O.spec base outReg r B x (O.build base outReg ++ [.halt false])
      0 regs hnReg hOutNReg hRegBd ho hr hB hvr (nlBlockAt_haltTail_eq _) (by simp)
    obtain ⟨k, hs⟩ := nlBlockSteps_det_block_complete hB0 hvr hVal hAt hEx (by simpa using hReach)
    exact ⟨k, encodeCfg B r (off + ((O.build base outReg).map NLInstr.det).length) rg',
      hs, pcOf_encodeCfg hB0 r _ _⟩

private theorem nlBlockValid_setConst {R r0 v : Nat} (hr : r0 < R) :
    NLBlockValid R 0 [.det (.setConst r0 v 1)] :=
  nlBlockValid_of_ls (lsBlockValid_setConst hr)

private def nlBoolRegMem {nReg : List (Nat × Nat × Nat)} {idxFn : Word → (Nat → Nat) → Nat}
    {strFn : Word → Word} (Oidx : LSNatRegOracle nReg idxFn)
    (Obit : NLBitOracle (fun x _ idx => OracleCircuit.lookup (strFn x) idx)) :
    NLBoolRegOracle nReg (fun x ρ => OracleCircuit.lookup (strFn x) (idxFn x ρ)) where
  scratch := 1 + max Oidx.scratch Obit.scratch
  minExp := max Oidx.minExp (max 1 Obit.minExp)
  minExp_pos := le_trans Oidx.minExp_pos (le_max_left _ _)
  build := fun base outReg =>
    nlSeq ((Oidx.build (base + 1) base).map NLInstr.det) (Obit.build (base + 1) base outReg)
  valid := fun base outReg hnReg ho => by
    let R := base + (1 + max Oidx.scratch Obit.scratch)
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 1 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hV1 : NLBlockValid R 0 ((Oidx.build (base + 1) base).map NLInstr.det) :=
      nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (nlBlockValid_of_ls (Oidx.valid (base + 1) base hnSub (by omega)))
    have hV2 : NLBlockValid R 0 (Obit.build (base + 1) base outReg) :=
      nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (Obit.valid (base + 1) base outReg (by omega) (by omega))
    exact nlBlockValid_seq hV1 hV2
  sound := fun base outReg r B x P off k regs cOut hnReg hOutNReg hRegBd ho hr hB hvr hAt hSteps hpc => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB1 : lsRegBound Oidx.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hB2 : lsRegBound Obit.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_right 1 Obit.minExp) (le_max_right _ _)) x.length) hB
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 1 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hV1 : NLBlockValid r 0 ((Oidx.build (base + 1) base).map NLInstr.det) :=
      nlBlockValid_mono (by omega) (Nat.le_refl 0)
        (nlBlockValid_of_ls (Oidx.valid (base + 1) base hnSub (by omega)))
    have hV2 : NLBlockValid r 0 (Obit.build (base + 1) base outReg) :=
      nlBlockValid_mono (by omega) (Nat.le_refl 0)
        (Obit.valid (base + 1) base outReg (by omega) (by omega))
    obtain ⟨_, _, c1, _, hs1, hpc1, hrest⟩ := nlBlockSteps_seq_split hB0 x hV1 hV2 hAt hSteps
      (pcOf_encodeCfg hB0 r _ _) hpc
    obtain ⟨hidx1, hpres1⟩ := nlNatRegOracle_sound Oidx hB0 hnSub
      (fun e he => Nat.ne_of_lt (hnReg e he)) hRegBd (by omega) (by omega) hB1 hvr
      (nlBlockAt_seq_left hAt) hs1 hpc1
    let rg1 := decodeRegs B r c1
    have hvr1 : ValidRegs B r rg1 := validRegs_decodeRegs hB0 r c1
    have hc1Eq : c1 = encodeCfg B r (off + ((Oidx.build (base + 1) base).map NLInstr.det).length) rg1 := by
      dsimp only [rg1]; rw [← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
    rw [hc1Eq] at hrest
    obtain ⟨hout2, hpres2⟩ := Obit.sound (base + 1) base outReg r B x P
      (off + ((Oidx.build (base + 1) base).map NLInstr.det).length) _ rg1 cOut
      (by omega) (by omega) (by omega) hB2 hvr1 (nlBlockAt_seq_right hAt) hrest
      (by rw [hpc, nlSeq_length, Nat.add_assoc])
    refine ⟨?_, fun j hj hne =>
      (hpres2 j (by omega) hne).trans (by dsimp only [rg1]; exact hpres1 j (by omega) (by omega))⟩
    rw [hout2]; dsimp only [rg1]; simp only [hidx1]
  complete := fun base outReg r B x P off regs hnReg hOutNReg hRegBd ho hr hB hvr hAt hEx => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB1 : lsRegBound Oidx.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hB2 : lsRegBound Obit.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_right 1 Obit.minExp) (le_max_right _ _)) x.length) hB
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 1 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    rw [nlSeq_length] at hEx
    obtain ⟨k1, rg1, hs1, hvr1, _, _⟩ := nlNatRegOracle_complete Oidx hB0 hnSub
      (fun e he => Nat.ne_of_lt (hnReg e he)) hRegBd (by omega) (by omega) hB1 hvr
      (nlBlockAt_seq_left hAt) (by omega)
    obtain ⟨k2, rg2, hs2, _, _, _⟩ := nlBitOracle_complete_cfg Obit
      (by omega) (by omega) (by omega) hB2 hvr1 (nlBlockAt_seq_right hAt) (by omega)
    have hsAll := nlBlockSteps_seq hs1 hs2
    have hlenAll : off + ((Oidx.build (base + 1) base).map NLInstr.det).length +
        (Obit.build (base + 1) base outReg).length =
        off + (nlSeq ((Oidx.build (base + 1) base).map NLInstr.det)
          (Obit.build (base + 1) base outReg)).length := by
      simp only [nlSeq_length]; omega
    rw [hlenAll] at hsAll
    exact ⟨k1 + k2, encodeCfg B r (off + (nlSeq ((Oidx.build (base + 1) base).map NLInstr.det)
        (Obit.build (base + 1) base outReg)).length) rg2,
      hsAll, pcOf_encodeCfg hB0 r _ _⟩

private def nlBoolRegNeg {nReg : List (Nat × Nat × Nat)} {p : Word → (Nat → Nat) → Bool}
    (O : NLBoolRegOracle nReg p) : NLBoolRegOracle nReg (fun x ρ => !p x ρ) where
  scratch := 2 + O.scratch
  minExp := O.minExp
  minExp_pos := O.minExp_pos
  build := fun base outReg =>
    nlSeq (O.build (base + 2) base)
      (nlSeq [.det (.setConst (base + 1) 0 1)]
        (nlIfEq base (base + 1) [.det (.setConst outReg 1 1)] [.det (.setConst outReg 0 1)]))
  valid := fun base outReg hnReg ho => by
    let R := base + (2 + O.scratch)
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hV1 : NLBlockValid R 0 (O.build (base + 2) base) :=
      nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0) (O.valid (base + 2) base hnSub (by omega))
    have hVif : NLBlockValid R 0
        (nlIfEq base (base + 1) [.det (.setConst outReg 1 1)] [.det (.setConst outReg 0 1)]) :=
      nlBlockValid_ifEq hR1 (by dsimp [R]; omega) (by dsimp [R]; omega)
        (nlBlockValid_setConst (by dsimp [R]; omega)) (nlBlockValid_setConst (by dsimp [R]; omega))
    exact nlBlockValid_seq hV1 (nlBlockValid_seq (nlBlockValid_setConst (by omega)) hVif)
  sound := fun base outReg r B x P off k regs cOut hnReg hOutNReg hRegBd ho hr hB hvr hAt hSteps hpc => by
    let bIf := nlIfEq base (base + 1) [.det (.setConst outReg 1 1)] [.det (.setConst outReg 0 1)]
    have hbIfL : bIf.length = 4 := by dsimp only [bIf]; simp only [nlIfEq_length, List.length_singleton]
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two O.minExp_pos x.length) hB)
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hExit : off + (O.build (base + 2) base).length + 1 + bIf.length < P.length := by
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
      simp only [nlSeq_length, List.length_singleton] at hpc
      dsimp only [bIf]; omega
    have hV1 : NLBlockValid r 0 (O.build (base + 2) base) :=
      nlBlockValid_mono (by omega) (Nat.le_refl 0) (O.valid (base + 2) base hnSub (by omega))
    have hVs : NLBlockValid r 0 [.det (.setConst (base + 1) 0 1)] := nlBlockValid_setConst (by omega)
    have hVif : NLBlockValid r 0 bIf := nlBlockValid_ifEq (by omega) (by omega) (by omega)
      (nlBlockValid_setConst (by omega)) (nlBlockValid_setConst (by omega))
    obtain ⟨_, _, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB0 x hV1
      (nlBlockValid_seq hVs hVif) hAt hSteps (pcOf_encodeCfg hB0 r _ _) hpc
    obtain ⟨hbit1, hpres1⟩ := O.sound (base + 2) base r B x P off _ regs c1
      hnSub (fun e he => Nat.ne_of_lt (hnReg e he)) hRegBd (by omega) (by omega) hB hvr
      (nlBlockAt_seq_left hAt) hs1 hpc1
    let rg1 := decodeRegs B r c1
    have hvr1 : ValidRegs B r rg1 := validRegs_decodeRegs hB0 r c1
    have hc1Eq : c1 = encodeCfg B r (off + (O.build (base + 2) base).length) rg1 := by
      dsimp only [rg1]; rw [← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
    rw [hc1Eq] at hrest1
    obtain ⟨k2, hrest2⟩ := nlBlockSteps_setConst_seq_split hB0 (by omega) hvr1 hVif
      (nlBlockAt_seq_right hAt) (by omega) hrest1
      (by rw [hpc, nlSeq_length, nlSeq_length, List.length_singleton, Nat.add_assoc])
    let rg2 := updateReg r B rg1 (base + 1) 0
    have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 (base + 1) 0
    have hAif : NLBlockAt P (off + (O.build (base + 2) base).length + 1) bIf := by
      simpa only [List.length_singleton] using nlBlockAt_seq_right (nlBlockAt_seq_right hAt)
    have hIf := nlBlockSteps_ifEq_sound (base := 0) hB0 x
      (nlBlockValid_setConst (by omega)) (nlBlockValid_setConst (by omega))
      hAif hvr2 hrest2 (by rw [hpc, nlSeq_length, nlSeq_length, List.length_singleton, hbIfL]; omega)
    have hbit2 : rg2 base = rg1 base := updateReg_ne (by omega) rg1
    have hz2 : rg2 (base + 1) = 0 := by dsimp only [rg2]; rw [updateReg_same (by omega), Nat.zero_mod]
    cases hp : p x (ρOf nReg regs)
    · obtain ⟨_, _, hsM, hpcM, hEqM⟩ := hIf.1 (by rw [hbit2]; dsimp only [rg1]; rw [hbit1, hp, hz2]; rfl)
      have hrgM := nlBlockSteps_setConst_sound hB0 (by omega) hvr2 (nlBlockAt_branch2_left hAif)
        (by omega) hsM (by simpa only [List.length_singleton] using hpcM)
      rw [hEqM, hrgM]
      refine ⟨by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]; rfl, fun j hj hne => ?_⟩
      rw [updateReg_ne hne]; dsimp only [rg2]; rw [updateReg_ne (by omega)]
      dsimp only [rg1]; exact hpres1 j (by omega) (by omega)
    · obtain ⟨_, hsE⟩ := hIf.2 (by rw [hbit2]; dsimp only [rg1]; rw [hbit1, hp, hz2]; simp)
      have hrgE := nlBlockSteps_setConst_sound hB0 (by omega) hvr2 (nlBlockAt_branch2_right hAif)
        (by simp only [List.length_singleton]; omega)
        (by simp only [nlIfEq_length, List.length_singleton, Nat.add_assoc] at hsE ⊢; exact hsE)
        (by rw [hpc, nlSeq_length, nlSeq_length, hbIfL]; simp only [List.length_singleton]; omega)
      rw [hrgE]
      refine ⟨by rw [updateReg_same (by omega), Nat.zero_mod]; rfl, fun j hj hne => ?_⟩
      rw [updateReg_ne hne]; dsimp only [rg2]; rw [updateReg_ne (by omega)]
      dsimp only [rg1]; exact hpres1 j (by omega) (by omega)
  complete := fun base outReg r B x P off regs hnReg hOutNReg hRegBd ho hr hB hvr hAt hEx => by
    let bIf := nlIfEq base (base + 1) [.det (.setConst outReg 1 1)] [.det (.setConst outReg 0 1)]
    have hbIfL : bIf.length = 4 := by dsimp only [bIf]; simp only [nlIfEq_length, List.length_singleton]
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two O.minExp_pos x.length) hB)
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hEx' : off + (O.build (base + 2) base).length + 1 + bIf.length < P.length := by
      dsimp only [bIf]; simp only [nlSeq_length, List.length_singleton] at hEx; omega
    obtain ⟨k1, rg1, hs1, hvr1, hbit1, hpres1⟩ := nlBoolRegOracle_complete_cfg O
      hnSub (fun e he => Nat.ne_of_lt (hnReg e he)) hRegBd (by omega) (by omega) hB hvr
      (nlBlockAt_seq_left hAt) (by omega)
    let rg2 := updateReg r B rg1 (base + 1) 0
    have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 (base + 1) 0
    have hAif : NLBlockAt P (off + (O.build (base + 2) base).length + 1) bIf := by
      simpa only [List.length_singleton] using nlBlockAt_seq_right (nlBlockAt_seq_right hAt)
    have hbit2 : rg2 base = rg1 base := updateReg_ne (by omega) rg1
    have hz2 : rg2 (base + 1) = 0 := by dsimp only [rg2]; rw [updateReg_same (by omega), Nat.zero_mod]
    obtain ⟨kIf, rg3, hsIf⟩ : ∃ kIf rg3, NLBlockSteps P r B x (off + (O.build (base + 2) base).length + 1)
        (off + (O.build (base + 2) base).length + 1 + bIf.length) kIf
        (encodeCfg B r (off + (O.build (base + 2) base).length + 1) rg2)
        (encodeCfg B r (off + (O.build (base + 2) base).length + 1 + bIf.length) rg3) := by
      cases hp : p x (ρOf nReg regs)
      · obtain ⟨kT, hsT⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr2
          (nlBlockAt_branch2_left hAif) (by omega)
        obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr2 hAif (by omega)
          (by rw [hbit2, hbit1, hp, hz2]; rfl) (by simpa only [List.length_singleton] using hsT)
          (pcOf_encodeCfg hB0 r _ _)
        exact ⟨kIf, _, hsIf⟩
      · obtain ⟨kE, hsE⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr2
          (nlBlockAt_branch2_right hAif) (by rw [hbIfL] at hEx'; omega)
        have hEnd : off + (O.build (base + 2) base).length + 1 + 1 + 1 + 1 + 1 =
            off + (O.build (base + 2) base).length + 1 + bIf.length := by rw [hbIfL]
        simp only [List.length_singleton] at hsE; rw [hEnd] at hsE
        obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvr2 hAif (by omega)
          (by rw [hbit2, hbit1, hp, hz2]; simp) hsE
        exact ⟨kIf, _, hsIf⟩
    obtain ⟨k23, hs23⟩ := nlBlockSteps_setConst_seq hB0 (by omega) hvr1 (nlBlockAt_seq_right hAt)
      (by omega) hsIf
    have hsAll := nlBlockSteps_seq hs1 hs23
    have hEndAll : off + (O.build (base + 2) base).length + 1 + bIf.length =
        off + (nlSeq (O.build (base + 2) base) (nlSeq [.det (.setConst (base + 1) 0 1)] bIf)).length := by
      simp only [nlSeq_length, List.length_singleton]; omega
    rw [hEndAll] at hsAll
    exact ⟨_, _, hsAll, pcOf_encodeCfg hB0 r _ _⟩

private def nlBoolRegBinOp {nReg : List (Nat × Nat × Nat)} {p q : Word → (Nat → Nat) → Bool}
    (isOr : Bool) (O₁ : NLBoolRegOracle nReg p) (O₂ : NLBoolRegOracle nReg q) :
    NLBoolRegOracle nReg (fun x ρ => if isOr then p x ρ || q x ρ else p x ρ && q x ρ) where
  scratch := 2 + max O₁.scratch O₂.scratch
  minExp := max O₁.minExp O₂.minExp
  minExp_pos := le_trans O₁.minExp_pos (le_max_left _ _)
  build := fun base outReg =>
    nlSeq (O₁.build (base + 2) base)
      (nlSeq [.det (.setConst (base + 1) 0 1)]
        (if isOr then nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]
         else nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)))
  valid := fun base outReg hnReg ho => by
    let R := base + (2 + max O₁.scratch O₂.scratch)
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hV1 : NLBlockValid R 0 (O₁.build (base + 2) base) :=
      nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (O₁.valid (base + 2) base hnSub (by omega))
    have hV2 : NLBlockValid R 0 (O₂.build (base + 2) outReg) :=
      nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (O₂.valid (base + 2) outReg hnSub (by omega))
    have hVb : NLBlockValid R 0
        (if isOr then nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]
         else nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)) := by
      cases isOr
      · exact nlBlockValid_ifEq hR1 (by dsimp [R]; omega) (by dsimp [R]; omega)
          (nlBlockValid_setConst (by dsimp [R]; omega)) hV2
      · exact nlBlockValid_ifEq hR1 (by dsimp [R]; omega) (by dsimp [R]; omega)
          hV2 (nlBlockValid_setConst (by dsimp [R]; omega))
    exact nlBlockValid_seq hV1 (nlBlockValid_seq (nlBlockValid_setConst (by omega)) hVb)
  sound := fun base outReg r B x P off k regs cOut hnReg hOutNReg hRegBd ho hr hB hvr hAt hSteps hpc => by
    have hR1 : base + 2 + O₁.scratch ≤ r := by
      have hm := le_max_left O₁.scratch O₂.scratch
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 2) base) hr
    have hR2 : base + 2 + O₂.scratch ≤ r := by
      have hm := le_max_right O₁.scratch O₂.scratch
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 2) base) hr
    clear hr
    let br := if isOr then nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]
      else nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB1 : lsRegBound O₁.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hB2 : lsRegBound O₂.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_right _ _) x.length) hB
    have hB2ge : 2 ≤ B :=
      Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two O₁.minExp_pos x.length) hB1)
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hExit : off + (O₁.build (base + 2) base).length + 1 + br.length < P.length := by
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
      dsimp only [br]; simp only [nlSeq_length, List.length_singleton] at hpc; omega
    have hV1 : NLBlockValid r 0 (O₁.build (base + 2) base) :=
      nlBlockValid_mono (by omega) (Nat.le_refl 0) (O₁.valid (base + 2) base hnSub (by omega))
    have hVs : NLBlockValid r 0 [.det (.setConst (base + 1) 0 1)] := nlBlockValid_setConst (by omega)
    have hV2 : NLBlockValid r 0 (O₂.build (base + 2) outReg) :=
      nlBlockValid_mono (by omega) (Nat.le_refl 0) (O₂.valid (base + 2) outReg hnSub (by omega))
    have hVbr : NLBlockValid r 0 br := by
      dsimp only [br]; cases isOr
      · exact nlBlockValid_ifEq (by omega) (by omega) (by omega) (nlBlockValid_setConst (by omega)) hV2
      · exact nlBlockValid_ifEq (by omega) (by omega) (by omega) hV2 (nlBlockValid_setConst (by omega))
    obtain ⟨_, _, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB0 x hV1
      (nlBlockValid_seq hVs hVbr) hAt hSteps (pcOf_encodeCfg hB0 r _ _) hpc
    obtain ⟨hbit1, hpres1⟩ := O₁.sound (base + 2) base r B x P off _ regs c1
      hnSub (fun e he => Nat.ne_of_lt (hnReg e he)) hRegBd (by omega) (by omega) hB1 hvr
      (nlBlockAt_seq_left hAt) hs1 hpc1
    let rg1 := decodeRegs B r c1
    have hvr1 : ValidRegs B r rg1 := validRegs_decodeRegs hB0 r c1
    have hc1Eq : c1 = encodeCfg B r (off + (O₁.build (base + 2) base).length) rg1 := by
      dsimp only [rg1]; rw [← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
    rw [hc1Eq] at hrest1
    obtain ⟨k2, hrest2⟩ := nlBlockSteps_setConst_seq_split hB0 (by omega) hvr1 hVbr
      (nlBlockAt_seq_right hAt) (by omega) hrest1
      (by dsimp only [br]; rw [hpc, nlSeq_length, nlSeq_length, List.length_singleton, Nat.add_assoc])
    let rg2 := updateReg r B rg1 (base + 1) 0
    have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 (base + 1) 0
    have hRegBd2 : ∀ e ∈ nReg, rg2 e.2.1 < lsRegBound e.2.2 x.length := fun e he => by
      dsimp only [rg2]; rw [updateReg_ne (by have := hnReg e he; omega)]
      dsimp only [rg1]; rw [hpres1 e.2.1 (hnSub e he) (by have := hnReg e he; omega)]; exact hRegBd e he
    have hρ2 : ρOf nReg rg2 = ρOf nReg regs :=
      ρOf_congr_mem fun e he => by
        dsimp only [rg2]; rw [updateReg_ne (by have := hnReg e he; omega)]
        dsimp only [rg1]; exact hpres1 e.2.1 (hnSub e he) (by have := hnReg e he; omega)
    have hAif : NLBlockAt P (off + (O₁.build (base + 2) base).length + 1) br := by
      simpa only [List.length_singleton] using nlBlockAt_seq_right (nlBlockAt_seq_right hAt)
    have hbit2 : rg2 base = rg1 base := updateReg_ne (by omega) rg1
    have hz2 : rg2 (base + 1) = 0 := by dsimp only [rg2]; rw [updateReg_same (by omega), Nat.zero_mod]
    cases hOr : isOr
    · have hAif' : NLBlockAt P (off + (O₁.build (base + 2) base).length + 1)
          (nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)) := by
        simpa [br, hOr] using hAif
      have hrest2' : NLBlockSteps P r B x (off + (O₁.build (base + 2) base).length + 1)
          (off + (O₁.build (base + 2) base).length + 1 +
            (nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)).length)
          k2 (encodeCfg B r (off + (O₁.build (base + 2) base).length + 1) rg2) cOut := by
        simpa [br, hOr] using hrest2
      have hpc2' : pcOf B r cOut = off + (O₁.build (base + 2) base).length + 1 +
          (nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)).length := by
        simp only [hOr, Bool.false_eq_true, ↓reduceIte, nlSeq_length, nlIfEq_length,
          List.length_singleton] at hpc ⊢
        omega
      have hExit' : off + (O₁.build (base + 2) base).length + 1 +
          (nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)).length < P.length := by
        dsimp only [br] at hExit; rw [hOr] at hExit; exact hExit
      have hIf := nlBlockSteps_ifEq_sound (base := 0) hB0 x
        (nlBlockValid_setConst (by omega)) hV2 hAif' hvr2 hrest2' hpc2'
      cases hp : p x (ρOf nReg regs)
      · obtain ⟨_, _, hsM, hpcM, hEqM⟩ := hIf.1 (by rw [hbit2]; dsimp only [rg1]; rw [hbit1, hp, hz2]; rfl)
        have hrgM := nlBlockSteps_setConst_sound hB0 (by omega) hvr2 (nlBlockAt_branch2_left hAif')
          (by rw [nlIfEq_length, List.length_singleton] at hExit'; omega)
          hsM (by simpa only [List.length_singleton] using hpcM)
        rw [hEqM, hrgM]
        refine ⟨by rw [updateReg_same (by omega), Nat.zero_mod]; simp, fun j hj hne => ?_⟩
        rw [updateReg_ne hne]; dsimp only [rg2]
        rw [updateReg_ne (by omega)]; dsimp only [rg1]; rw [hpres1 j (by omega) (by omega)]
      · obtain ⟨_, hsE⟩ := hIf.2 (by rw [hbit2]; dsimp only [rg1]; rw [hbit1, hp, hz2]; simp)
        have hEndE : off + (O₁.build (base + 2) base).length + 1 +
            (nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)).length =
            off + (O₁.build (base + 2) base).length + 1 + 1 + 1 + 1 + (O₂.build (base + 2) outReg).length := by
          rw [nlIfEq_length, List.length_singleton]; omega
        rw [hEndE] at hsE
        have hAtE := nlBlockAt_branch2_right hAif'
        have hOffE : off + (O₁.build (base + 2) base).length + 1 + 1 +
            [NLInstr.det (.setConst outReg 0 1)].length + 1 =
            off + (O₁.build (base + 2) base).length + 1 + 1 + 1 + 1 := by
          rw [List.length_singleton]
        have hAtE' : NLBlockAt P (off + (O₁.build (base + 2) base).length + 1 + 1 + 1 + 1)
            (O₂.build (base + 2) outReg) := hOffE ▸ hAtE
        rw [hOffE] at hsE
        obtain ⟨houtE, hpresE⟩ := O₂.sound (base + 2) outReg r B x P
          (off + (O₁.build (base + 2) base).length + 1 + 1 + 1 + 1) _ rg2 cOut
          hnSub hOutNReg hRegBd2 (by omega) (by omega) hB2 hvr2 hAtE' hsE
          (by rw [nlIfEq_length, List.length_singleton] at hpc2'; omega)
        refine ⟨by rw [houtE, hρ2]; simp, fun j hj hne => ?_⟩
        rw [hpresE j (by omega) hne]; dsimp only [rg2]
        rw [updateReg_ne (by omega)]; dsimp only [rg1]; rw [hpres1 j (by omega) (by omega)]
    · have hAif' : NLBlockAt P (off + (O₁.build (base + 2) base).length + 1)
          (nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]) := by
        simpa [br, hOr] using hAif
      have hrest2' : NLBlockSteps P r B x (off + (O₁.build (base + 2) base).length + 1)
          (off + (O₁.build (base + 2) base).length + 1 +
            (nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]).length)
          k2 (encodeCfg B r (off + (O₁.build (base + 2) base).length + 1) rg2) cOut := by
        simpa [br, hOr] using hrest2
      have hpc2' : pcOf B r cOut = off + (O₁.build (base + 2) base).length + 1 +
          (nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]).length := by
        simp only [hOr, ↓reduceIte, nlSeq_length, nlIfEq_length, List.length_singleton] at hpc ⊢
        omega
      have hExit' : off + (O₁.build (base + 2) base).length + 1 +
          (nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]).length < P.length := by
        dsimp only [br] at hExit; rw [hOr] at hExit; exact hExit
      have hIf := nlBlockSteps_ifEq_sound (base := 0) hB0 x
        hV2 (nlBlockValid_setConst (by omega)) hAif' hvr2 hrest2' hpc2'
      cases hp : p x (ρOf nReg regs)
      · obtain ⟨_, _, hsM, hpcM, hEqM⟩ := hIf.1 (by rw [hbit2]; dsimp only [rg1]; rw [hbit1, hp, hz2]; rfl)
        obtain ⟨houtM, hpresM⟩ := O₂.sound (base + 2) outReg r B x P
          (off + (O₁.build (base + 2) base).length + 1 + 1) _ rg2 _
          hnSub hOutNReg hRegBd2 (by omega) (by omega) hB2 hvr2
          (nlBlockAt_branch2_left hAif') hsM hpcM
        rw [hEqM]
        refine ⟨by rw [houtM, hρ2]; simp, fun j hj hne => ?_⟩
        rw [hpresM j (by omega) hne]; dsimp only [rg2]
        rw [updateReg_ne (by omega)]; dsimp only [rg1]; rw [hpres1 j (by omega) (by omega)]
      · obtain ⟨_, hsE⟩ := hIf.2 (by rw [hbit2]; dsimp only [rg1]; rw [hbit1, hp, hz2]; simp)
        have hEndE : off + (O₁.build (base + 2) base).length + 1 +
            (nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]).length =
            off + (O₁.build (base + 2) base).length + 1 + 1 + (O₂.build (base + 2) outReg).length + 1 + 1 := by
          rw [nlIfEq_length, List.length_singleton]; omega
        rw [hEndE] at hsE
        have hrgE := nlBlockSteps_setConst_sound hB0 (by omega) hvr2 (nlBlockAt_branch2_right hAif')
          (by rw [nlIfEq_length, List.length_singleton] at hExit'; omega)
          hsE (by rw [nlIfEq_length, List.length_singleton] at hpc2'; omega)
        rw [hrgE]
        refine ⟨by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2ge]; simp, fun j hj hne => ?_⟩
        rw [updateReg_ne hne]; dsimp only [rg2]
        rw [updateReg_ne (by omega)]; dsimp only [rg1]; rw [hpres1 j (by omega) (by omega)]
  complete := fun base outReg r B x P off regs hnReg hOutNReg hRegBd ho hr hB hvr hAt hEx => by
    have hR1 : base + 2 + O₁.scratch ≤ r := by
      have hm := le_max_left O₁.scratch O₂.scratch
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 2) base) hr
    have hR2 : base + 2 + O₂.scratch ≤ r := by
      have hm := le_max_right O₁.scratch O₂.scratch
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 2) base) hr
    clear hr
    let br := if isOr then nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]
      else nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB1 : lsRegBound O₁.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hB2 : lsRegBound O₂.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_right _ _) x.length) hB
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hEx' : off + (O₁.build (base + 2) base).length + 1 + br.length < P.length := by
      dsimp only [br]; simp only [nlSeq_length, List.length_singleton] at hEx; omega
    obtain ⟨k1, rg1, hs1, hvr1, hbit1, hpres1⟩ := nlBoolRegOracle_complete_cfg O₁
      hnSub (fun e he => Nat.ne_of_lt (hnReg e he)) hRegBd (by omega) (by omega) hB1 hvr
      (nlBlockAt_seq_left hAt) (by omega)
    let rg2 := updateReg r B rg1 (base + 1) 0
    have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 (base + 1) 0
    have hRegBd2 : ∀ e ∈ nReg, rg2 e.2.1 < lsRegBound e.2.2 x.length := fun e he => by
      dsimp only [rg2]; rw [updateReg_ne (by have := hnReg e he; omega)]
      rw [hpres1 e.2.1 (hnSub e he) (by have := hnReg e he; omega)]; exact hRegBd e he
    have hAif : NLBlockAt P (off + (O₁.build (base + 2) base).length + 1) br := by
      simpa only [List.length_singleton] using nlBlockAt_seq_right (nlBlockAt_seq_right hAt)
    have hbit2 : rg2 base = rg1 base := updateReg_ne (by omega) rg1
    have hz2 : rg2 (base + 1) = 0 := by dsimp only [rg2]; rw [updateReg_same (by omega), Nat.zero_mod]
    obtain ⟨kIf, rg3, hsIf⟩ : ∃ kIf rg3, NLBlockSteps P r B x (off + (O₁.build (base + 2) base).length + 1)
        (off + (O₁.build (base + 2) base).length + 1 + br.length) kIf
        (encodeCfg B r (off + (O₁.build (base + 2) base).length + 1) rg2)
        (encodeCfg B r (off + (O₁.build (base + 2) base).length + 1 + br.length) rg3) := by
      cases hOr : isOr
      · have hAif' : NLBlockAt P (off + (O₁.build (base + 2) base).length + 1)
            (nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)) := by
          simpa [br, hOr] using hAif
        have hExIf' : off + (O₁.build (base + 2) base).length + 1 +
            (nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)).length <
            P.length := by simpa [br, hOr] using hEx'
        cases hp : p x (ρOf nReg regs)
        · obtain ⟨kT, hsT⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr2
            (nlBlockAt_branch2_left hAif') (by rw [nlIfEq_length, List.length_singleton] at hExIf'; omega)
          obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr2 hAif' hExIf'
            (by rw [hbit2, hbit1, hp, hz2]; rfl) (by simpa only [List.length_singleton] using hsT)
            (pcOf_encodeCfg hB0 r _ _)
          exact ⟨kIf, _, by simpa [br, hOr] using hsIf⟩
        · obtain ⟨kE, rg3, hsE, _⟩ := nlBoolRegOracle_complete_cfg O₂ hnSub hOutNReg hRegBd2
            (by omega) (by omega) hB2 hvr2 (by simpa [List.length_singleton] using nlBlockAt_branch2_right hAif')
            (by rw [nlIfEq_length, List.length_singleton] at hExIf'; omega)
          have hEnd : off + (O₁.build (base + 2) base).length + 1 + 1 + 1 + 1 +
              (O₂.build (base + 2) outReg).length =
              off + (O₁.build (base + 2) base).length + 1 +
                (nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)).length := by
            rw [nlIfEq_length, List.length_singleton]; omega
          have hsE' : NLBlockSteps P r B x
              (off + (O₁.build (base + 2) base).length + 1 + 1 + [NLInstr.det (.setConst outReg 0 1)].length + 1)
              (off + (O₁.build (base + 2) base).length + 1 +
                (nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)).length)
              kE (encodeCfg B r (off + (O₁.build (base + 2) base).length + 1 + 1 +
                [NLInstr.det (.setConst outReg 0 1)].length + 1) rg2)
              (encodeCfg B r (off + (O₁.build (base + 2) base).length + 1 +
                (nlIfEq base (base + 1) [.det (.setConst outReg 0 1)] (O₂.build (base + 2) outReg)).length) rg3) := by
            simp only [List.length_singleton]; rw [← hEnd]; simpa [Nat.add_assoc] using hsE
          obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvr2 hAif' hExIf'
            (by rw [hbit2, hbit1, hp, hz2]; simp) hsE'
          exact ⟨kIf, _, by simpa [br, hOr] using hsIf⟩
      · have hAif' : NLBlockAt P (off + (O₁.build (base + 2) base).length + 1)
            (nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]) := by
          simpa [br, hOr] using hAif
        have hExIf' : off + (O₁.build (base + 2) base).length + 1 +
            (nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]).length <
            P.length := by simpa [br, hOr] using hEx'
        cases hp : p x (ρOf nReg regs)
        · obtain ⟨kT, rg3, hsT, _⟩ := nlBoolRegOracle_complete_cfg O₂ hnSub hOutNReg hRegBd2
            (by omega) (by omega) hB2 hvr2 (nlBlockAt_branch2_left hAif')
            (by rw [nlIfEq_length, List.length_singleton] at hExIf'; omega)
          obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr2 hAif' hExIf'
            (by rw [hbit2, hbit1, hp, hz2]; rfl) hsT (pcOf_encodeCfg hB0 r _ _)
          exact ⟨kIf, _, by simpa [br, hOr] using hsIf⟩
        · obtain ⟨kE, hsE⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr2
            (nlBlockAt_branch2_right hAif') (by rw [nlIfEq_length, List.length_singleton] at hExIf'; omega)
          have hEnd : off + (O₁.build (base + 2) base).length + 1 + 1 +
              (O₂.build (base + 2) outReg).length + 1 + 1 =
              off + (O₁.build (base + 2) base).length + 1 +
                (nlIfEq base (base + 1) (O₂.build (base + 2) outReg) [.det (.setConst outReg 1 1)]).length := by
            rw [nlIfEq_length, List.length_singleton]; omega
          rw [hEnd] at hsE
          obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvr2 hAif' hExIf'
            (by rw [hbit2, hbit1, hp, hz2]; simp) hsE
          exact ⟨kIf, _, by simpa [br, hOr] using hsIf⟩
    obtain ⟨k23, hs23⟩ := nlBlockSteps_setConst_seq hB0 (by omega) hvr1 (nlBlockAt_seq_right hAt)
      (by omega) hsIf
    have hsAll := nlBlockSteps_seq hs1 hs23
    have hEndAll : off + (O₁.build (base + 2) base).length + 1 + br.length =
        off + (nlSeq (O₁.build (base + 2) base) (nlSeq [.det (.setConst (base + 1) 0 1)] br)).length := by
      simp only [nlSeq_length, List.length_singleton]; omega
    rw [hEndAll] at hsAll
    exact ⟨_, _, hsAll, pcOf_encodeCfg hB0 r _ _⟩

private def nlBoolRegQuant {nReg : List (Nat × Nat × Nat)}
    {bFn : Word → (Nat → Nat) → Nat}
    {p : Word → (Nat → Nat) → Bool}
    (isAll : Bool) (z : Nat)
    (Ob : LSNatRegOracle nReg bFn)
    (Oφ : (rZ : Nat) → NLBoolRegOracle ((z, rZ, Ob.minExp) :: nReg) p)
    (hSc : ∀ rZ, (Oφ rZ).scratch = (Oφ 0).scratch)
    (hExp : ∀ rZ, (Oφ rZ).minExp = (Oφ 0).minExp) :
    NLBoolRegOracle nReg (fun x ρ =>
      if isAll then (List.range (bFn x ρ)).all fun i => p x (updateEnv ρ z i)
      else (List.range (bFn x ρ)).any fun i => p x (updateEnv ρ z i)) where
  scratch := max (2 + Ob.scratch) (4 + (Oφ 0).scratch)
  minExp := max Ob.minExp (Oφ 0).minExp
  minExp_pos := le_trans Ob.minExp_pos (le_max_left _ _)
  build := fun base outReg =>
    let body := nlSeq ((Oφ base).build (base + 4) (base + 2))
      (nlSeq (nlIfEq (base + 2) (base + 3) [.det (.setConst outReg (if isAll then 0 else 1) 1)]
          [.det (.setConst (base + 2) 0 1)])
        [.det (.inc base 1)])
    nlSeq [.det (.setConst outReg (if isAll then 1 else 0) 1)]
      (nlSeq [.det (.setConst base 0 1)]
        (nlSeq ((Ob.build (base + 2) (base + 1)).map NLInstr.det)
          (nlSeq [.det (.setConst (base + 3) (if isAll then 0 else 1) 1)]
            (nlWhileLt base (base + 1) body))))
  valid := fun base outReg hnReg ho => by
    let R := base + max (2 + Ob.scratch) (4 + (Oφ 0).scratch)
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hnSubB : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hnSubP : ∀ e ∈ ((z, base, Ob.minExp) :: nReg), e.2.1 < base + 4 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · simp
      · exact Nat.lt_trans (hnReg e he') (by omega)
    have hVb : NLBlockValid R 0 ((Ob.build (base + 2) (base + 1)).map NLInstr.det) :=
      nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (nlBlockValid_of_ls (Ob.valid (base + 2) (base + 1) hnSubB (by omega)))
    have hVp : NLBlockValid R 0 ((Oφ base).build (base + 4) (base + 2)) :=
      nlBlockValid_mono (by have := hSc base; dsimp [R]; omega) (Nat.le_refl 0)
        ((Oφ base).valid (base + 4) (base + 2) hnSubP (by omega))
    have hVif : NLBlockValid R 0
        (nlIfEq (base + 2) (base + 3) [.det (.setConst outReg (if isAll then 0 else 1) 1)]
          [.det (.setConst (base + 2) 0 1)]) :=
      nlBlockValid_ifEq hR1 (by dsimp [R]; omega) (by dsimp [R]; omega)
        (nlBlockValid_setConst (by dsimp [R]; omega))
        (nlBlockValid_setConst (by dsimp [R]; omega))
    have hVinc : NLBlockValid R 0 [.det (.inc base 1)] :=
      nlBlockValid_of_ls (r := R) (base := 0) (b := [.inc base 1]) fun ins hins => by
        rcases List.mem_singleton.mp hins with rfl
        have hBaseR : base < R := Nat.lt_of_lt_of_le (by omega : base < base + (2 + Ob.scratch))
          (Nat.add_le_add_left (le_max_left _ _) base)
        exact ⟨(by simp only [LSInstr.valid, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq]
                   exact ⟨hBaseR, by omega⟩),
          rfl, by simp [LSInstr.preservesBelow]⟩
    have hVw : NLBlockValid R 0
        (nlWhileLt base (base + 1)
          (nlSeq ((Oφ base).build (base + 4) (base + 2))
            (nlSeq (nlIfEq (base + 2) (base + 3) [.det (.setConst outReg (if isAll then 0 else 1) 1)]
                [.det (.setConst (base + 2) 0 1)])
              [.det (.inc base 1)]))) :=
      nlBlockValid_whileLt hR1 (by dsimp [R]; omega) (by dsimp [R]; omega)
        (nlBlockValid_seq hVp (nlBlockValid_seq hVif hVinc))
    exact nlBlockValid_seq (nlBlockValid_setConst (R := R) (by dsimp [R]; omega))
      (nlBlockValid_seq (nlBlockValid_setConst (R := R) (by dsimp [R]; omega))
        (nlBlockValid_seq hVb (nlBlockValid_seq (nlBlockValid_setConst (R := R) (by dsimp [R]; omega)) hVw)))
  sound := fun base outReg r B x P off k regs cOut hnReg hOutNReg hRegBd ho hr hB hvr hAt hSteps hpc => by
    have hRb : base + 2 + Ob.scratch ≤ r := by
      have hm := le_max_left (2 + Ob.scratch) (4 + (Oφ 0).scratch)
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hm base) hr
    have hRp : base + 4 + (Oφ base).scratch ≤ r := by
      rw [hSc base]
      have hm := le_max_right (2 + Ob.scratch) (4 + (Oφ 0).scratch)
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hm base) hr
    clear hr
    let body := nlSeq ((Oφ base).build (base + 4) (base + 2))
      (nlSeq (nlIfEq (base + 2) (base + 3) [.det (.setConst outReg (if isAll then 0 else 1) 1)]
          [.det (.setConst (base + 2) 0 1)])
        [.det (.inc base 1)])
    let bnd := bFn x (ρOf nReg regs)
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hBb : lsRegBound Ob.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hBp : lsRegBound (Oφ base).minExp x.length ≤ B := by
      rw [hExp base]
      exact Nat.le_trans (lsRegBound_mono (le_max_right _ _) x.length) hB
    have hB2 : 2 ≤ B :=
      Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two Ob.minExp_pos x.length) hBb)
    have hbndLt : bnd < lsRegBound Ob.minExp x.length :=
      Ob.bound x (ρOf nReg regs) (natListLookup_bound_of_mem hRegBd) (fun _ h => natListLookup_none_ρOf h)
    have hbndB : bnd < B := Nat.lt_of_lt_of_le hbndLt hBb
    have hExit : off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length + 1 +
        (nlWhileLt base (base + 1) body).length < P.length := by
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
      dsimp only [body]; simp only [nlSeq_length, List.length_singleton] at hpc; omega
    have hnSubB : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hneB : ∀ e ∈ nReg, e.2.1 ≠ base + 1 := fun e he => by have := hnReg e he; omega
    have hnSubPhi : ∀ e ∈ ((z, base, Ob.minExp) :: nReg), e.2.1 < base + 4 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · simp
      · exact Nat.lt_trans (hnReg e he') (by omega)
    have hnePhi : ∀ e ∈ ((z, base, Ob.minExp) :: nReg), e.2.1 ≠ base + 2 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · simp
      · have := hnReg e he'; omega
    have hVb : NLBlockValid r 0 ((Ob.build (base + 2) (base + 1)).map NLInstr.det) :=
      nlBlockValid_mono (by omega) (Nat.le_refl 0)
        (nlBlockValid_of_ls (Ob.valid (base + 2) (base + 1) hnSubB (by omega)))
    have hVp : NLBlockValid r 0 ((Oφ base).build (base + 4) (base + 2)) :=
      nlBlockValid_mono hRp (Nat.le_refl 0)
        ((Oφ base).valid (base + 4) (base + 2) hnSubPhi (by omega))
    have hVif : NLBlockValid r 0
        (nlIfEq (base + 2) (base + 3) [.det (.setConst outReg (if isAll then 0 else 1) 1)]
          [.det (.setConst (base + 2) 0 1)]) :=
      nlBlockValid_ifEq (by omega) (by omega) (by omega)
        (nlBlockValid_setConst (by omega)) (nlBlockValid_setConst (by omega))
    have hVinc : NLBlockValid r 0 [.det (.inc base 1)] :=
      nlBlockValid_of_ls (r := r) (base := 0) (b := [.inc base 1]) fun ins hins => by
        rcases List.mem_singleton.mp hins with rfl
        exact ⟨(by simp only [LSInstr.valid, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq]
                   exact ⟨by omega, by omega⟩),
          rfl, by simp [LSInstr.preservesBelow]⟩
    have hVbody : NLBlockValid r 0 body := nlBlockValid_seq hVp (nlBlockValid_seq hVif hVinc)
    have hVw : NLBlockValid r 0 (nlWhileLt base (base + 1) body) :=
      nlBlockValid_whileLt (by omega) (by omega) (by omega) hVbody
    obtain ⟨kRest1, hrest1⟩ := nlBlockSteps_setConst_seq_split hB0 (by omega) hvr
      (nlBlockValid_seq (nlBlockValid_setConst (by omega))
        (nlBlockValid_seq hVb (nlBlockValid_seq (nlBlockValid_setConst (by omega)) hVw)))
      hAt (by omega) hSteps hpc
    let rg1 := updateReg r B regs outReg (if isAll then 1 else 0)
    have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr outReg (if isAll then 1 else 0)
    have hA1 : NLBlockAt P (off + 1)
        (nlSeq [.det (.setConst base 0 1)]
          (nlSeq ((Ob.build (base + 2) (base + 1)).map NLInstr.det)
            (nlSeq [.det (.setConst (base + 3) (if isAll then 0 else 1) 1)]
              (nlWhileLt base (base + 1) body)))) := by
      simpa only [List.length_singleton] using nlBlockAt_seq_right hAt
    obtain ⟨_, hrest2⟩ := nlBlockSteps_setConst_seq_split hB0 (by omega) hvr1
      (nlBlockValid_seq hVb (nlBlockValid_seq (nlBlockValid_setConst (by omega)) hVw))
      hA1 (by omega) hrest1
      (by dsimp only [body] at hpc ⊢; simp only [nlSeq_length, List.length_singleton] at hpc ⊢; omega)
    let rg2 := updateReg r B rg1 base 0
    have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 base 0
    have hRegBd2 : ∀ e ∈ nReg, rg2 e.2.1 < lsRegBound e.2.2 x.length := fun e he => by
      dsimp only [rg2, rg1]
      rw [updateReg_ne (by have := hnReg e he; omega), updateReg_ne (hOutNReg e he)]
      exact hRegBd e he
    have hρ2 : ρOf nReg rg2 = ρOf nReg regs :=
      ρOf_congr_mem fun e he => by
        dsimp only [rg2, rg1]
        rw [updateReg_ne (by have := hnReg e he; omega), updateReg_ne (hOutNReg e he)]
    have hA2 : NLBlockAt P (off + 1 + 1)
        (nlSeq ((Ob.build (base + 2) (base + 1)).map NLInstr.det)
          (nlSeq [.det (.setConst (base + 3) (if isAll then 0 else 1) 1)]
            (nlWhileLt base (base + 1) body))) := by
      simpa only [List.length_singleton] using nlBlockAt_seq_right hA1
    obtain ⟨_, _, c3, _, hs3, hpc3, hrest3⟩ := nlBlockSteps_seq_split hB0 x hVb
      (nlBlockValid_seq (nlBlockValid_setConst (by omega)) hVw) hA2
      hrest2 (pcOf_encodeCfg hB0 r _ _)
      (by dsimp only [body] at hpc ⊢; simp only [nlSeq_length, List.length_singleton] at hpc ⊢; omega)
    obtain ⟨hObVal, hpresOb⟩ := nlNatRegOracle_sound Ob hB0 hnSubB hneB hRegBd2 (by omega) hRb hBb hvr2
      (nlBlockAt_seq_left hA2) hs3 hpc3
    let rg3 := decodeRegs B r c3
    have hvr3 : ValidRegs B r rg3 := validRegs_decodeRegs hB0 r c3
    have hc3Eq : c3 = encodeCfg B r (off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length)
        rg3 := by dsimp only [rg3]; rw [← hpc3]; exact (encodeCfg_decode hB0 r c3).symm
    rw [hc3Eq] at hrest3
    obtain ⟨_, hrest4⟩ := nlBlockSteps_setConst_seq_split hB0 (by omega) hvr3 hVw
      (nlBlockAt_seq_right hA2) (by omega) hrest3
      (by dsimp only [body] at hpc ⊢; simp only [nlSeq_length, List.length_singleton] at hpc ⊢; omega)
    let rg4 := updateReg r B rg3 (base + 3) (if isAll then 0 else 1)
    have hvr4 : ValidRegs B r rg4 := validRegs_updateReg hB0 hvr3 (base + 3) (if isAll then 0 else 1)
    let offLoop := off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length + 1
    have hAtW : NLBlockAt P offLoop (nlWhileLt base (base + 1) body) := by
      simpa only [offLoop, nlSeq_length, List.length_singleton, Nat.add_assoc] using
        nlBlockAt_seq_right (nlBlockAt_seq_right hA2)
    let Inv : (Nat → Nat) → Prop := fun rg =>
      (∀ j < base, j ≠ outReg → rg j = regs j) ∧
      rg base ≤ bnd ∧ rg (base + 1) = bnd ∧
      rg (base + 3) = (if isAll then 0 else 1) ∧
      rg outReg = (if (if isAll then (List.range (rg base)).all fun i => p x (updateEnv (ρOf nReg regs) z i)
        else (List.range (rg base)).any fun i => p x (updateEnv (ρOf nReg regs) z i)) then 1 else 0)
    have hInv4 : Inv rg4 := by
      have hpres4 : ∀ j < base, j ≠ outReg → rg4 j = regs j := fun j hj hne => by
        dsimp only [rg4]; rw [updateReg_ne (by omega)]; dsimp only [rg3]; rw [hpresOb j (by omega) (by omega)]
        dsimp only [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne hne]
      have hz4 : rg4 base = 0 := by
        dsimp only [rg4]; rw [updateReg_ne (by omega)]; dsimp only [rg3]; rw [hpresOb base (by omega) (by omega)]
        dsimp only [rg2]; rw [updateReg_same (by omega), Nat.zero_mod]
      have hb4 : rg4 (base + 1) = bnd := by
        dsimp only [rg4]; rw [updateReg_ne (by omega)]; dsimp only [rg3]; rw [hObVal, hρ2]
      have hbad4 : rg4 (base + 3) = (if isAll then 0 else 1) := by
        dsimp only [rg4]; rw [updateReg_same (by omega)]
        exact Nat.mod_eq_of_lt (by cases isAll <;> simp <;> omega)
      have hout4 : rg4 outReg = (if isAll then 1 else 0) := by
        dsimp only [rg4]; rw [updateReg_ne (by omega)]; dsimp only [rg3]; rw [hpresOb outReg (by omega) (by omega)]
        dsimp only [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_same (by omega)]
        exact Nat.mod_eq_of_lt (by cases isAll <;> simp <;> omega)
      refine ⟨hpres4, by omega, hb4, hbad4, ?_⟩
      rw [hz4, hout4]; cases isAll <;> simp
    have hStep : ∀ rg k1 cMid, ValidRegs B r rg → Inv rg → rg base < rg (base + 1) →
        NLBlockSteps P r B x (offLoop + 1) (offLoop + 1 + body.length) k1
          (encodeCfg B r (offLoop + 1) rg) cMid →
        pcOf B r cMid = offLoop + 1 + body.length → Inv (decodeRegs B r cMid) := by
      intro rg k1 cMid hvrg ⟨hpresg, hle_bnd, hbnd_eq, hbad_eq, hout_eq⟩ hlt hsBody hpcBody
      have hAtB : NLBlockAt P (offLoop + 1) body := nlBlockAt_whileLt_body hAtW
      have hRegBdPhi : ∀ e ∈ ((z, base, Ob.minExp) :: nReg), rg e.2.1 < lsRegBound e.2.2 x.length := by
        intro e he; rcases List.mem_cons.mp he with rfl | he'
        · dsimp only; omega
        · rw [hpresg e.2.1 (hnReg e he') (hOutNReg e he')]; exact hRegBd e he'
      obtain ⟨_, _, cA, _, hsA, hpcA, hrestA⟩ := nlBlockSteps_seq_split hB0 x hVp
        (nlBlockValid_seq hVif hVinc) hAtB hsBody (pcOf_encodeCfg hB0 r _ _) hpcBody
      obtain ⟨hbitA, hpresA⟩ := (Oφ base).sound (base + 4) (base + 2) r B x P (offLoop + 1) _ rg cA
        hnSubPhi hnePhi hRegBdPhi (by omega) hRp hBp hvrg
        (nlBlockAt_seq_left hAtB) hsA hpcA
      have hρA : ρOf ((z, base, Ob.minExp) :: nReg) rg = updateEnv (ρOf nReg regs) z (rg base) := by
        rw [ρOf_cons_eq hnReg]; congr 1
        exact ρOf_congr_mem fun e he => hpresg e.2.1 (hnReg e he) (hOutNReg e he)
      rw [hρA] at hbitA
      let rgA := decodeRegs B r cA
      have hvrA : ValidRegs B r rgA := validRegs_decodeRegs hB0 r cA
      have hcAEq : cA = encodeCfg B r (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length) rgA := by
        dsimp only [rgA]; rw [← hpcA]; exact (encodeCfg_decode hB0 r cA).symm
      rw [hcAEq] at hrestA
      let ifBlk := nlIfEq (base + 2) (base + 3) [.det (.setConst outReg (if isAll then 0 else 1) 1)]
        [.det (.setConst (base + 2) 0 1)]
      have hAtIf : NLBlockAt P (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length) ifBlk :=
        nlBlockAt_seq_left (nlBlockAt_seq_right hAtB)
      obtain ⟨_, _, cB, _, hsB, hpcB, hrestB⟩ := nlBlockSteps_seq_split hB0 x hVif hVinc
        (nlBlockAt_seq_right hAtB) hrestA (pcOf_encodeCfg hB0 r _ _)
        (by rw [hpcBody]; dsimp only [body, ifBlk]; simp only [nlSeq_length, List.length_singleton]; omega)
      have hIf := nlBlockSteps_ifEq_sound (base := 0) hB0 x (nlBlockValid_setConst (by omega))
        (nlBlockValid_setConst (by omega)) hAtIf hvrA hsB hpcB
      have hbadA : rgA (base + 3) = (if isAll then 0 else 1) := by
        dsimp only [rgA]; rw [hpresA (base + 3) (by omega) (by omega), hbad_eq]
      let rgB := decodeRegs B r cB
      have hvrB : ValidRegs B r rgB := validRegs_decodeRegs hB0 r cB
      have hcBEq : cB = encodeCfg B r (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length +
          ifBlk.length) rgB := by
        dsimp only [rgB]; rw [← hpcB]; exact (encodeCfg_decode hB0 r cB).symm
      rw [hcBEq] at hrestB
      have hAtInc : NLBlockAt P (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length)
          [.det (.inc base 1)] := by
        simpa only [nlSeq_length, Nat.add_assoc] using nlBlockAt_seq_right (nlBlockAt_seq_right hAtB)
      have hlenInc : offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length + 1 =
          offLoop + 1 + body.length := by
        dsimp only [body, ifBlk]; simp only [nlSeq_length, List.length_singleton]; omega
      have hrgC := nlBlockSteps_inc_sound hB0 (by omega) hvrB hAtInc
        (by rw [hlenInc]; rw [nlWhileLt_length] at hExit; omega)
        (by dsimp only [ifBlk] at hrestB ⊢; simp only [List.length_singleton] at hrestB; exact hrestB)
        (by rw [hpcBody, hlenInc])
      rw [hrgC]
      have hRgB_props : (∀ j < base, j ≠ outReg → rgB j = regs j) ∧ rgB base = rg base ∧
          rgB (base + 1) = bnd ∧ rgB (base + 3) = (if isAll then 0 else 1) ∧
          rgB outReg = (if (if isAll then (List.range (rg base + 1)).all fun i => p x (updateEnv (ρOf nReg regs) z i)
            else (List.range (rg base + 1)).any fun i => p x (updateEnv (ρOf nReg regs) z i)) then 1 else 0) := by
        have hRangeNext : (if isAll then (List.range (rg base + 1)).all fun i => p x (updateEnv (ρOf nReg regs) z i)
              else (List.range (rg base + 1)).any fun i => p x (updateEnv (ρOf nReg regs) z i)) =
            (if isAll then ((List.range (rg base)).all (fun i => p x (updateEnv (ρOf nReg regs) z i)) &&
                p x (updateEnv (ρOf nReg regs) z (rg base)))
              else ((List.range (rg base)).any (fun i => p x (updateEnv (ρOf nReg regs) z i)) ||
                p x (updateEnv (ρOf nReg regs) z (rg base)))) := by
          cases isAll <;> simp [List.range_succ]
        by_cases hEqAB : rgA (base + 2) = rgA (base + 3)
        · obtain ⟨_, _, hsM, hpcM, hEqM⟩ := hIf.1 hEqAB
          have hrgM := nlBlockSteps_setConst_sound hB0 (by omega) hvrA (nlBlockAt_branch2_left hAtIf)
            (by rw [nlWhileLt_length] at hExit; dsimp only [body] at hExit
                simp only [nlSeq_length, List.length_singleton] at hExit ⊢; omega)
            hsM (by simpa only [List.length_singleton] using hpcM)
          have hBdef : rgB = updateReg r B rgA outReg (if isAll then 0 else 1) := hEqM.trans hrgM
          rw [hBdef]
          refine ⟨fun j hj hne => by
              rw [updateReg_ne hne]; dsimp only [rgA]; rw [hpresA j (by omega) (by omega), hpresg j hj hne],
            by rw [updateReg_ne (by omega)]; dsimp only [rgA]; rw [hpresA base (by omega) (by omega)],
            by rw [updateReg_ne (by omega)]; dsimp only [rgA]; rw [hpresA (base + 1) (by omega) (by omega), hbnd_eq],
            by rw [updateReg_ne (by omega), hbadA], ?_⟩
          rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by cases isAll <;> simp <;> omega), hRangeNext]
          dsimp only [rgA] at hEqAB
          rw [hbitA] at hEqAB
          have hbadA' : decodeRegs B r cA (base + 3) = (if isAll then 0 else 1) := hbadA
          rw [hbadA'] at hEqAB
          cases isAll <;> cases hpv : p x (updateEnv (ρOf nReg regs) z (rg base)) <;> simp [hpv] at hEqAB ⊢
        · obtain ⟨_, hsE⟩ := hIf.2 hEqAB
          have hEndE : offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length =
              offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + 1 +
                [NLInstr.det (.setConst outReg (if isAll then 0 else 1) 1)].length + 1 +
                [NLInstr.det (.setConst (base + 2) 0 1)].length := by
            dsimp only [ifBlk]; rw [nlIfEq_length, List.length_singleton, List.length_singleton]
          rw [hEndE] at hsE
          have hrgE := nlBlockSteps_setConst_sound hB0 (by omega) hvrA (nlBlockAt_branch2_right hAtIf)
            (by rw [nlWhileLt_length] at hExit; dsimp only [body] at hExit
                simp only [nlSeq_length, nlIfEq_length, List.length_singleton] at hExit ⊢; omega)
            hsE
            (by rw [hpcB, nlIfEq_length, List.length_singleton, List.length_singleton])
          have hBdef : rgB = updateReg r B rgA (base + 2) 0 := hrgE
          rw [hBdef]
          refine ⟨fun j hj hne => by
              rw [updateReg_ne (by omega)]; dsimp only [rgA]; rw [hpresA j (by omega) (by omega), hpresg j hj hne],
            by rw [updateReg_ne (by omega)]; dsimp only [rgA]; rw [hpresA base (by omega) (by omega)],
            by rw [updateReg_ne (by omega)]; dsimp only [rgA]; rw [hpresA (base + 1) (by omega) (by omega), hbnd_eq],
            by rw [updateReg_ne (by omega), hbadA], ?_⟩
          rw [updateReg_ne (by omega : outReg ≠ base + 2)]; dsimp only [rgA]
          rw [hpresA outReg (by omega) (by omega), hout_eq, hRangeNext]
          dsimp only [rgA] at hEqAB; rw [hbitA] at hEqAB
          have hbadA' : decodeRegs B r cA (base + 3) = (if isAll then 0 else 1) := hbadA
          rw [hbadA'] at hEqAB
          cases isAll <;> cases hpv : p x (updateEnv (ρOf nReg regs) z (rg base)) <;> simp [hpv] at hEqAB ⊢
      have hCbase : updateReg r B rgB base (rgB base + 1) base = rg base + 1 := by
        rw [updateReg_same (by omega), hRgB_props.2.1]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨fun j hj hne => by rw [updateReg_ne (by omega), hRgB_props.1 j hj hne],
        by omega,
        by rw [updateReg_ne (by omega), hRgB_props.2.2.1],
        by rw [updateReg_ne (by omega), hRgB_props.2.2.2.1],
        by rw [updateReg_ne (by omega), hRgB_props.2.2.2.2, hCbase]⟩
    obtain ⟨hInvOut, hNotLt⟩ := nlBlockSteps_whileLt_sound hB0 x hVbody hAtW hExit Inv hStep _ rg4 cOut
      hvr4 hInv4 (by simpa only [offLoop] using hrest4)
      (by dsimp only [offLoop, body] at hpc ⊢; simp only [nlSeq_length, List.length_singleton] at hpc ⊢; omega)
    have hEqBnd : decodeRegs B r cOut base = bnd := by
      have := hInvOut.2.1; have := hInvOut.2.2.1; omega
    refine ⟨?_, hInvOut.1⟩
    dsimp only [bnd] at hEqBnd; rw [← hEqBnd]; exact hInvOut.2.2.2.2
  complete := fun base outReg r B x P off regs hnReg hOutNReg hRegBd ho hr hB hvr hAt hEx => by
    have hRb : base + 2 + Ob.scratch ≤ r := by
      have hm := le_max_left (2 + Ob.scratch) (4 + (Oφ 0).scratch)
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hm base) hr
    have hRp : base + 4 + (Oφ base).scratch ≤ r := by
      rw [hSc base]
      have hm := le_max_right (2 + Ob.scratch) (4 + (Oφ 0).scratch)
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hm base) hr
    clear hr
    let body := nlSeq ((Oφ base).build (base + 4) (base + 2))
      (nlSeq (nlIfEq (base + 2) (base + 3) [.det (.setConst outReg (if isAll then 0 else 1) 1)]
          [.det (.setConst (base + 2) 0 1)])
        [.det (.inc base 1)])
    let bnd := bFn x (ρOf nReg regs)
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hBb : lsRegBound Ob.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hBp : lsRegBound (Oφ base).minExp x.length ≤ B := by
      rw [hExp base]; exact Nat.le_trans (lsRegBound_mono (le_max_right _ _) x.length) hB
    have hB2 : 2 ≤ B :=
      Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two Ob.minExp_pos x.length) hBb)
    have hbndLt : bnd < lsRegBound Ob.minExp x.length :=
      Ob.bound x (ρOf nReg regs) (natListLookup_bound_of_mem hRegBd) (fun _ h => natListLookup_none_ρOf h)
    have hbndB : bnd < B := Nat.lt_of_lt_of_le hbndLt hBb
    have hnSubB : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hneB : ∀ e ∈ nReg, e.2.1 ≠ base + 1 := fun e he => by have := hnReg e he; omega
    have hnSubPhi : ∀ e ∈ ((z, base, Ob.minExp) :: nReg), e.2.1 < base + 4 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · simp
      · exact Nat.lt_trans (hnReg e he') (by omega)
    have hnePhi : ∀ e ∈ ((z, base, Ob.minExp) :: nReg), e.2.1 ≠ base + 2 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · simp
      · have := hnReg e he'; omega
    let rg1 := updateReg r B regs outReg (if isAll then 1 else 0)
    have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr outReg (if isAll then 1 else 0)
    let rg2 := updateReg r B rg1 base 0
    have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 base 0
    have hRegBd2 : ∀ e ∈ nReg, rg2 e.2.1 < lsRegBound e.2.2 x.length := fun e he => by
      dsimp only [rg2, rg1]; rw [updateReg_ne (by have := hnReg e he; omega), updateReg_ne (hOutNReg e he)]
      exact hRegBd e he
    have hρ2 : ρOf nReg rg2 = ρOf nReg regs :=
      ρOf_congr_mem fun e he => by
        dsimp only [rg2, rg1]; rw [updateReg_ne (by have := hnReg e he; omega), updateReg_ne (hOutNReg e he)]
    have hA2 : NLBlockAt P (off + 1 + 1)
        (nlSeq ((Ob.build (base + 2) (base + 1)).map NLInstr.det)
          (nlSeq [.det (.setConst (base + 3) (if isAll then 0 else 1) 1)]
            (nlWhileLt base (base + 1) body))) := by
      simpa only [List.length_singleton, Nat.add_assoc] using nlBlockAt_seq_right (nlBlockAt_seq_right hAt)
    have hEx' : off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length + 1 +
        (nlWhileLt base (base + 1) body).length < P.length := by
      dsimp only [body]; simp only [nlSeq_length, List.length_singleton] at hEx; omega
    obtain ⟨k3, rg3, hs3, hvr3, hObVal, hpresOb⟩ := nlNatRegOracle_complete Ob hB0 hnSubB hneB hRegBd2
      (by omega) (by omega) hBb hvr2 (nlBlockAt_seq_left hA2) (by omega)
    let rg4 := updateReg r B rg3 (base + 3) (if isAll then 0 else 1)
    have hvr4 : ValidRegs B r rg4 := validRegs_updateReg hB0 hvr3 (base + 3) (if isAll then 0 else 1)
    let offLoop := off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length + 1
    have hAtW : NLBlockAt P offLoop (nlWhileLt base (base + 1) body) := by
      simpa only [offLoop, nlSeq_length, List.length_singleton, Nat.add_assoc] using
        nlBlockAt_seq_right (nlBlockAt_seq_right hA2)
    let Inv : (Nat → Nat) → Prop := fun rg =>
      (∀ j < base, j ≠ outReg → rg j = regs j) ∧ rg base ≤ bnd ∧ rg (base + 1) = bnd ∧
      rg (base + 3) = (if isAll then 0 else 1)
    have hInv4 : Inv rg4 :=
      ⟨fun j hj hne => by
          dsimp only [rg4]; rw [updateReg_ne (by omega), hpresOb j (by omega) (by omega)]
          dsimp only [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne hne],
        by dsimp only [rg4]; rw [updateReg_ne (by omega), hpresOb base (by omega) (by omega)]
           dsimp only [rg2]; rw [updateReg_same (by omega), Nat.zero_mod]; exact Nat.zero_le _,
        by dsimp only [rg4]; rw [updateReg_ne (by omega), hObVal, hρ2],
        by dsimp only [rg4]; rw [updateReg_same (by omega)]
           exact Nat.mod_eq_of_lt (by cases isAll <;> simp <;> omega)⟩
    have hStep : ∀ rg, ValidRegs B r rg → Inv rg → rg base < rg (base + 1) →
        ∃ k1 rg', NLBlockSteps P r B x (offLoop + 1) (offLoop + 1 + body.length) k1
          (encodeCfg B r (offLoop + 1) rg) (encodeCfg B r (offLoop + 1 + body.length) rg') ∧
          ValidRegs B r rg' ∧ Inv rg' ∧ rg' (base + 1) - rg' base < rg (base + 1) - rg base := by
      intro rg hvrg ⟨hpresg, hle_bnd, hbnd_eq, hbad_eq⟩ hlt
      have hAtB : NLBlockAt P (offLoop + 1) body := nlBlockAt_whileLt_body hAtW
      have hExB : offLoop + 1 + body.length < P.length := by rw [nlWhileLt_length] at hEx'; omega
      have hRegBdPhi : ∀ e ∈ ((z, base, Ob.minExp) :: nReg), rg e.2.1 < lsRegBound e.2.2 x.length := by
        intro e he; rcases List.mem_cons.mp he with rfl | he'
        · dsimp only; omega
        · rw [hpresg e.2.1 (hnReg e he') (hOutNReg e he')]; exact hRegBd e he'
      obtain ⟨kA, rgA, hsA, hvrA, hbitA, hpresA⟩ := nlBoolRegOracle_complete_cfg (Oφ base)
        hnSubPhi hnePhi hRegBdPhi (by omega) (by have := hSc base; omega) hBp hvrg
        (nlBlockAt_seq_left hAtB)
        (by dsimp only [body] at hExB; simp only [nlSeq_length, List.length_singleton] at hExB; omega)
      let ifBlk := nlIfEq (base + 2) (base + 3) [.det (.setConst outReg (if isAll then 0 else 1) 1)]
        [.det (.setConst (base + 2) 0 1)]
      have hAtIf : NLBlockAt P (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length) ifBlk :=
        nlBlockAt_seq_left (nlBlockAt_seq_right hAtB)
      have hExIf : offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length < P.length := by
        dsimp only [body] at hExB; simp only [nlSeq_length, List.length_singleton] at hExB; dsimp only [ifBlk]; omega
      have hbadA : rgA (base + 3) = (if isAll then 0 else 1) := by
        rw [hpresA (base + 3) (by omega) (by omega), hbad_eq]
      obtain ⟨kIf, rgB, hsIf, hvrB, hBpres, hBbase, hBbnd, hBbad⟩ : ∃ kIf rgB,
          NLBlockSteps P r B x (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length)
            (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length) kIf
            (encodeCfg B r (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length) rgA)
            (encodeCfg B r (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length) rgB) ∧
          ValidRegs B r rgB ∧ (∀ j < base, j ≠ outReg → rgB j = regs j) ∧ rgB base = rg base ∧
          rgB (base + 1) = bnd ∧ rgB (base + 3) = (if isAll then 0 else 1) := by
        by_cases hEqAB : rgA (base + 2) = rgA (base + 3)
        · obtain ⟨kM, hsM⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvrA
            (nlBlockAt_branch2_left hAtIf)
            (by dsimp only [ifBlk] at hExIf; rw [nlIfEq_length, List.length_singleton] at hExIf; omega)
          obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvrA hAtIf hExIf hEqAB
            (by simpa only [List.length_singleton] using hsM) (pcOf_encodeCfg hB0 r _ _)
          let rgB := updateReg r B rgA outReg (if isAll then 0 else 1)
          rw [decodeRegs_encodeCfg hB0 r _ (validRegs_updateReg hB0 hvrA _ _)] at hsIf
          exact ⟨kIf, rgB, hsIf, validRegs_updateReg hB0 hvrA _ _,
            fun j hj hne => by dsimp only [rgB]; rw [updateReg_ne hne, hpresA j (by omega) (by omega), hpresg j hj hne],
            by dsimp only [rgB]; rw [updateReg_ne (by omega), hpresA base (by omega) (by omega)],
            by dsimp only [rgB]; rw [updateReg_ne (by omega), hpresA (base + 1) (by omega) (by omega), hbnd_eq],
            by dsimp only [rgB]; rw [updateReg_ne (by omega), hbadA]⟩
        · obtain ⟨kE, hsE⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvrA
            (nlBlockAt_branch2_right hAtIf)
            (by dsimp only [ifBlk] at hExIf; rw [nlIfEq_length, List.length_singleton] at hExIf; omega)
          have hEnd : offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + 1 + 1 + 1 + 1 =
              offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length := by
            dsimp only [ifBlk]; rw [nlIfEq_length, List.length_singleton, List.length_singleton]
          simp only [List.length_singleton] at hsE
          rw [hEnd] at hsE
          obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvrA hAtIf hExIf hEqAB hsE
          let rgB := updateReg r B rgA (base + 2) 0
          exact ⟨kIf, rgB, hsIf, validRegs_updateReg hB0 hvrA _ _,
            fun j hj hne => by
              dsimp only [rgB]; rw [updateReg_ne (by omega), hpresA j (by omega) (by omega), hpresg j hj hne],
            by dsimp only [rgB]; rw [updateReg_ne (by omega), hpresA base (by omega) (by omega)],
            by dsimp only [rgB]; rw [updateReg_ne (by omega), hpresA (base + 1) (by omega) (by omega), hbnd_eq],
            by dsimp only [rgB]; rw [updateReg_ne (by omega), hbadA]⟩
      have hAtInc : NLBlockAt P (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length)
          [.det (.inc base 1)] := by
        simpa only [nlSeq_length, Nat.add_assoc] using nlBlockAt_seq_right (nlBlockAt_seq_right hAtB)
      have hExInc : offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length + 1 < P.length := by
        dsimp only [body, ifBlk] at hExB
        simp only [nlSeq_length, nlIfEq_length, List.length_singleton] at hExB
        dsimp only [ifBlk]; rw [nlIfEq_length, List.length_singleton, List.length_singleton]; omega
      obtain ⟨kInc, hsInc⟩ := nlBlockSteps_inc_complete x hB0 (by omega) hvrB hAtInc hExInc
      have hlenB : offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length + 1 =
          offLoop + 1 + body.length := by
        dsimp only [body, ifBlk]; simp only [nlSeq_length, List.length_singleton]; omega
      let rgC := updateReg r B rgB base (rgB base + 1)
      have hsInc' : NLBlockSteps P r B x
          (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length)
          (offLoop + 1 + body.length) kInc
          (encodeCfg B r (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length) rgB)
          (encodeCfg B r (offLoop + 1 + body.length) rgC) := by
        rw [← hlenB]; exact hsInc
      let offIf := offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length
      have hsInc'' : NLBlockSteps P r B x (offIf + ifBlk.length)
          (offIf + ifBlk.length + [NLInstr.det (.inc base 1)].length) kInc
          (encodeCfg B r (offIf + ifBlk.length) rgB)
          (encodeCfg B r (offIf + ifBlk.length + [NLInstr.det (.inc base 1)].length) rgC) := by
        simpa only [offIf, List.length_singleton, hlenB] using hsInc'
      have hsBC := nlBlockSteps_seq (b₁ := ifBlk) (b₂ := [.det (.inc base 1)]) hsIf hsInc''
      have hsStep := nlBlockSteps_seq (b₁ := (Oφ base).build (base + 4) (base + 2))
        (b₂ := nlSeq ifBlk [.det (.inc base 1)]) hsA
        (by dsimp only [offIf] at hsBC; rw [nlSeq_length, ← Nat.add_assoc]; exact hsBC)
      have hlenBody : offLoop + 1 +
          (nlSeq ((Oφ base).build (base + 4) (base + 2)) (nlSeq ifBlk [.det (.inc base 1)])).length =
          offLoop + 1 + body.length := by rfl
      rw [hlenBody] at hsStep
      have hCbase : rgC base = rg base + 1 := by
        dsimp only [rgC]; rw [updateReg_same (by omega), hBbase]; exact Nat.mod_eq_of_lt (by omega)
      have hRgCEnd : encodeCfg B r (offIf + ifBlk.length + [NLInstr.det (.inc base 1)].length) rgC =
          encodeCfg B r (offLoop + 1 + body.length) rgC := by
        have hpcEq : offIf + ifBlk.length + [NLInstr.det (.inc base 1)].length = offLoop + 1 + body.length := by
          dsimp only [offIf, body, ifBlk]; simp only [nlSeq_length, List.length_singleton]; omega
        rw [hpcEq]
      rw [hRgCEnd] at hsStep
      refine ⟨_, rgC, hsStep, validRegs_updateReg hB0 hvrB _ _,
        ⟨fun j hj hne => by dsimp only [rgC]; rw [updateReg_ne (by omega), hBpres j hj hne],
          by omega, by dsimp only [rgC]; rw [updateReg_ne (by omega), hBbnd],
          by dsimp only [rgC]; rw [updateReg_ne (by omega), hBbad]⟩,
        by rw [hCbase, show rgC (base + 1) = bnd by dsimp only [rgC]; rw [updateReg_ne (by omega), hBbnd]]; omega⟩
    obtain ⟨kW, rg5, hsW, _⟩ := nlBlockSteps_whileLt_complete hB0 x hAtW hEx' Inv hStep rg4 hvr4 hInv4
    have hExLoopEnd : off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length + 1 +
        (nlWhileLt base (base + 1) body).length < P.length := hEx'
    have hsW' : NLBlockSteps P r B x
        (off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length + 1)
        (off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length + 1 +
          (nlWhileLt base (base + 1) body).length) kW
        (encodeCfg B r (off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length + 1) rg4)
        (encodeCfg B r (off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length + 1 +
          (nlWhileLt base (base + 1) body).length) rg5) := hsW
    obtain ⟨k3W, hs3W⟩ := nlBlockSteps_setConst_seq hB0 (by omega) hvr3 (nlBlockAt_seq_right hA2)
      (by omega) hsW'
    have hEnd3W : off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length +
        (nlSeq [.det (.setConst (base + 3) (if isAll then 0 else 1) 1)]
          (nlWhileLt base (base + 1) body)).length =
        off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length + 1 +
          (nlWhileLt base (base + 1) body).length := by
      simp only [nlSeq_length, List.length_singleton]; omega
    rw [← hEnd3W] at hs3W
    have hs23W := nlBlockSteps_seq hs3 hs3W
    have hEnd23 : off + 1 + 1 + (nlSeq ((Ob.build (base + 2) (base + 1)).map NLInstr.det)
        (nlSeq [.det (.setConst (base + 3) (if isAll then 0 else 1) 1)]
          (nlWhileLt base (base + 1) body))).length =
        off + 1 + 1 + ((Ob.build (base + 2) (base + 1)).map NLInstr.det).length +
          (nlSeq [.det (.setConst (base + 3) (if isAll then 0 else 1) 1)]
            (nlWhileLt base (base + 1) body)).length := by
      simp only [nlSeq_length, List.length_singleton]; omega
    rw [← hEnd23] at hs23W
    have hA1' : NLBlockAt P (off + 1)
        (nlSeq [.det (.setConst base 0 1)]
          (nlSeq ((Ob.build (base + 2) (base + 1)).map NLInstr.det)
            (nlSeq [.det (.setConst (base + 3) (if isAll then 0 else 1) 1)]
              (nlWhileLt base (base + 1) body)))) := by
      simpa only [List.length_singleton] using nlBlockAt_seq_right hAt
    have hEx24 : off + 1 + 1 < P.length := by omega
    obtain ⟨k24, hs24⟩ := nlBlockSteps_setConst_seq hB0 (by omega) hvr1 hA1' hEx24 hs23W
    have hExAll : off + 1 < P.length := by omega
    obtain ⟨kAll, hsAll⟩ := nlBlockSteps_setConst_seq hB0 (by omega) hvr hAt hExAll hs24
    have hlenAll : off + 1 + 1 + (nlSeq ((Ob.build (base + 2) (base + 1)).map NLInstr.det)
        (nlSeq [.det (.setConst (base + 3) (if isAll then 0 else 1) 1)]
          (nlWhileLt base (base + 1) body))).length =
        off + (nlSeq [.det (.setConst outReg (if isAll then 1 else 0) 1)]
          (nlSeq [.det (.setConst base 0 1)]
            (nlSeq ((Ob.build (base + 2) (base + 1)).map NLInstr.det)
              (nlSeq [.det (.setConst (base + 3) (if isAll then 0 else 1) 1)]
                (nlWhileLt base (base + 1) body))))).length := by
      simp only [nlSeq_length, List.length_singleton]; omega
    rw [hlenAll] at hsAll
    exact ⟨kAll, encodeCfg B r _ rg5, hsAll, pcOf_encodeCfg hB0 r _ _⟩

private def nlFakeWordEnv (sEnv : List (Nat × Sigma NLWordOracle)) : List (Nat × Sigma LSWordOracle) :=
  (nlLenEnvOf sEnv).map fun p =>
    (p.1, ⟨fun x => List.replicate (p.2.1 x) false,
      { lenO := LSNatOracle.eq_fun (by funext x; simp) p.2.2
        bitO := LSBitOracle.eq_fun (by funext x _ idx; rw [lookup_replicate_false]) lsFalseOracle }⟩)

private theorem lsStrEnvOf_nlFakeWordEnv_len (sEnv : List (Nat × Sigma NLWordOracle)) (x : Word) (U : Nat) :
    (lsStrEnvOf (nlFakeWordEnv sEnv) x U).length = (nlStrEnvOf sEnv x U).length := by
  induction sEnv with
  | nil => simp [nlFakeWordEnv, nlLenEnvOf, lsStrEnvOf, nlStrEnvOf, natListLookup]
  | cons a rest ih =>
      change (lsStrEnvOf ((a.1, _) :: nlFakeWordEnv rest) x U).length =
        (nlStrEnvOf (a :: rest) x U).length
      dsimp only [lsStrEnvOf, nlStrEnvOf, natListLookup]
      by_cases ha : a.1 = U
      · simp [ha]
      · simp only [ha, ↓reduceIte]; exact ih

/-- Compiles any `SigmaB0Form` over `sEnv` into a parameterized `NLBoolRegOracle` family
whose `scratch` and `minExp` depend only on variable exponents (`nRegExps`). -/
def compileSigmaB0NL (sEnv : List (Nat × Sigma NLWordOracle)) (φ : SigmaB0Form) :
    { O : (nReg : List (Nat × Nat × Nat)) →
        NLBoolRegOracle nReg (fun x ρ => satSigmaB0 ρ (nlStrEnvOf sEnv x) φ) //
      ∀ nReg₁ nReg₂ : List (Nat × Nat × Nat),
        nRegExps nReg₁ = nRegExps nReg₂ →
        (O nReg₁).scratch = (O nReg₂).scratch ∧ (O nReg₁).minExp = (O nReg₂).minExp } :=
  match φ with
  | .eq t₁ t₂ =>
      let lsC := compileSigmaB0LS (nlFakeWordEnv sEnv) (.eq t₁ t₂)
      ⟨fun nReg => NLBoolRegOracle.eq_fun (by
          funext x ρ; dsimp only [satSigmaB0, NumTerm.eval]
          simp only [lsStrEnvOf_nlFakeWordEnv_len]; rfl)
          (nlBoolRegOfLS (lsC.1 nReg)),
        fun nReg₁ nReg₂ hEq => lsC.2 nReg₁ nReg₂ hEq⟩
  | .le t₁ t₂ =>
      let lsC := compileSigmaB0LS (nlFakeWordEnv sEnv) (.le t₁ t₂)
      ⟨fun nReg => NLBoolRegOracle.eq_fun (by
          funext x ρ; dsimp only [satSigmaB0, NumTerm.eval]
          simp only [lsStrEnvOf_nlFakeWordEnv_len]; rfl)
          (nlBoolRegOfLS (lsC.1 nReg)),
        fun nReg₁ nReg₂ hEq => lsC.2 nReg₁ nReg₂ hEq⟩
  | .lt t₁ t₂ =>
      let lsC := compileSigmaB0LS (nlFakeWordEnv sEnv) (.lt t₁ t₂)
      ⟨fun nReg => NLBoolRegOracle.eq_fun (by
          funext x ρ; dsimp only [satSigmaB0, NumTerm.eval]
          simp only [lsStrEnvOf_nlFakeWordEnv_len]; rfl)
          (nlBoolRegOfLS (lsC.1 nReg)),
        fun nReg₁ nReg₂ hEq => lsC.2 nReg₁ nReg₂ hEq⟩
  | .mem t X =>
      ⟨fun nReg => NLBoolRegOracle.eq_fun (by
          funext x ρ; dsimp only [satSigmaB0]; rw [numTerm_eval_nlStrEnvOf])
          (nlBoolRegMem (compileNumTermLS (nlLenEnvOf sEnv) nReg t) (lookupNLWordOracle sEnv X).bitO),
        fun nReg₁ nReg₂ hEq => by
          have hs := compileNumTermLS_shape (nlLenEnvOf sEnv) hEq t
          dsimp only [NLBoolRegOracle.eq_fun, nlBoolRegMem]; rw [hs.1, hs.2]; exact ⟨rfl, rfl⟩⟩
  | .const b =>
      let lsC := compileSigmaB0LS [] (.const b)
      ⟨fun nReg => NLBoolRegOracle.eq_fun (by funext x ρ; rfl) (nlBoolRegOfLS (lsC.1 nReg)),
        fun nReg₁ nReg₂ hEq => lsC.2 nReg₁ nReg₂ hEq⟩
  | .neg ψ =>
      let ih := compileSigmaB0NL sEnv ψ
      ⟨fun nReg => nlBoolRegNeg (ih.1 nReg),
        fun nReg₁ nReg₂ hEq => by
          have hs := ih.2 nReg₁ nReg₂ hEq; dsimp only [nlBoolRegNeg]; rw [hs.1, hs.2]; exact ⟨rfl, rfl⟩⟩
  | .and φ₁ φ₂ =>
      let ih1 := compileSigmaB0NL sEnv φ₁
      let ih2 := compileSigmaB0NL sEnv φ₂
      ⟨fun nReg => NLBoolRegOracle.eq_fun (by funext x ρ; rfl)
          (nlBoolRegBinOp false (ih1.1 nReg) (ih2.1 nReg)),
        fun nReg₁ nReg₂ hEq => by
          have hs1 := ih1.2 nReg₁ nReg₂ hEq; have hs2 := ih2.2 nReg₁ nReg₂ hEq
          dsimp only [NLBoolRegOracle.eq_fun, nlBoolRegBinOp]
          rw [hs1.1, hs1.2, hs2.1, hs2.2]; exact ⟨rfl, rfl⟩⟩
  | .or φ₁ φ₂ =>
      let ih1 := compileSigmaB0NL sEnv φ₁
      let ih2 := compileSigmaB0NL sEnv φ₂
      ⟨fun nReg => NLBoolRegOracle.eq_fun (by funext x ρ; rfl)
          (nlBoolRegBinOp true (ih1.1 nReg) (ih2.1 nReg)),
        fun nReg₁ nReg₂ hEq => by
          have hs1 := ih1.2 nReg₁ nReg₂ hEq; have hs2 := ih2.2 nReg₁ nReg₂ hEq
          dsimp only [NLBoolRegOracle.eq_fun, nlBoolRegBinOp]
          rw [hs1.1, hs1.2, hs2.1, hs2.2]; exact ⟨rfl, rfl⟩⟩
  | .bAll z bound ψ =>
      let ih := compileSigmaB0NL sEnv ψ
      ⟨fun nReg =>
          let Ob := compileNumTermLS (nlLenEnvOf sEnv) nReg bound
          NLBoolRegOracle.eq_fun (by
              funext x ρ; dsimp only [satSigmaB0]; rw [numTerm_eval_nlStrEnvOf]; rfl)
            (nlBoolRegQuant true z Ob (fun rZ => ih.1 ((z, rZ, Ob.minExp) :: nReg))
              (fun rZ => (ih.2 ((z, rZ, Ob.minExp) :: nReg) ((z, 0, Ob.minExp) :: nReg) rfl).1)
              (fun rZ => (ih.2 ((z, rZ, Ob.minExp) :: nReg) ((z, 0, Ob.minExp) :: nReg) rfl).2)),
        fun nReg₁ nReg₂ hEq => by
          have hsB := compileNumTermLS_shape (nlLenEnvOf sEnv) hEq bound
          have hExps : nRegExps ((z, 0, (compileNumTermLS (nlLenEnvOf sEnv) nReg₁ bound).minExp) :: nReg₁) =
              nRegExps ((z, 0, (compileNumTermLS (nlLenEnvOf sEnv) nReg₂ bound).minExp) :: nReg₂) := by
            simp only [nRegExps, List.map_cons, hsB.2]; congr 1
          have hsP := ih.2 _ _ hExps
          dsimp only [NLBoolRegOracle.eq_fun, nlBoolRegQuant]
          rw [hsP.1, hsP.2, hsB.1, hsB.2]; exact ⟨rfl, rfl⟩⟩
  | .bEx z bound ψ =>
      let ih := compileSigmaB0NL sEnv ψ
      ⟨fun nReg =>
          let Ob := compileNumTermLS (nlLenEnvOf sEnv) nReg bound
          NLBoolRegOracle.eq_fun (by
              funext x ρ; dsimp only [satSigmaB0]; rw [numTerm_eval_nlStrEnvOf]; rfl)
            (nlBoolRegQuant false z Ob (fun rZ => ih.1 ((z, rZ, Ob.minExp) :: nReg))
              (fun rZ => (ih.2 ((z, rZ, Ob.minExp) :: nReg) ((z, 0, Ob.minExp) :: nReg) rfl).1)
              (fun rZ => (ih.2 ((z, rZ, Ob.minExp) :: nReg) ((z, 0, Ob.minExp) :: nReg) rfl).2)),
        fun nReg₁ nReg₂ hEq => by
          have hsB := compileNumTermLS_shape (nlLenEnvOf sEnv) hEq bound
          have hExps : nRegExps ((z, 0, (compileNumTermLS (nlLenEnvOf sEnv) nReg₁ bound).minExp) :: nReg₁) =
              nRegExps ((z, 0, (compileNumTermLS (nlLenEnvOf sEnv) nReg₂ bound).minExp) :: nReg₂) := by
            simp only [nRegExps, List.map_cons, hsB.2]; congr 1
          have hsP := ih.2 _ _ hExps
          dsimp only [NLBoolRegOracle.eq_fun, nlBoolRegQuant]
          rw [hsP.1, hsP.2, hsB.1, hsB.2]; exact ⟨rfl, rfl⟩⟩

private def nlBitOraclePad {wFn : Word → Word} {lenFn : Word → Nat}
    (O : NLBitOracle (fun x _ k => OracleCircuit.lookup (wFn x) k))
    (Olen : LSNatOracle lenFn) :
    NLBitOracle (fun x _ k => OracleCircuit.lookup (padToLen (wFn x) (lenFn x)) k) where
  scratch := 1 + max Olen.scratch O.scratch
  minExp := max 1 (max Olen.minExp O.minExp)
  build := fun base idxReg outReg =>
    nlSeq ((Olen.build (base + 1) base).map NLInstr.det)
      (nlIfLt idxReg base (O.build (base + 1) idxReg outReg) [.det (.setConst outReg 0 1)])
  valid := fun base idxReg outReg hi ho => by
    let R := base + (1 + max Olen.scratch O.scratch)
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hVl : NLBlockValid R 0 ((Olen.build (base + 1) base).map NLInstr.det) :=
      nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (nlBlockValid_of_ls (Olen.valid (base + 1) base (by omega)))
    have hVo : NLBlockValid R 0 (O.build (base + 1) idxReg outReg) :=
      nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (O.valid (base + 1) idxReg outReg (by omega) (by omega))
    have hVif : NLBlockValid R 0
        (nlIfLt idxReg base (O.build (base + 1) idxReg outReg) [.det (.setConst outReg 0 1)]) :=
      nlBlockValid_ifLt hR1 (by dsimp [R]; omega) (by dsimp [R]; omega)
        hVo (nlBlockValid_setConst (by dsimp [R]; omega))
    exact nlBlockValid_seq hVl hVif
  sound := fun base idxReg outReg r B x P off k regs cOut hi ho hr hB hvr hAt hSteps hpc => by
    have hScLen : base + 1 + Olen.scratch ≤ r := by
      have hm := le_max_left Olen.scratch O.scratch
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 1) base) hr
    have hScO : base + 1 + O.scratch ≤ r := by
      have hm := le_max_right Olen.scratch O.scratch
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 1) base) hr
    clear hr
    let br := nlIfLt idxReg base (O.build (base + 1) idxReg outReg) [.det (.setConst outReg 0 1)]
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hBlen : lsRegBound (max 1 Olen.minExp) x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (max_le (le_max_left 1 _)
        (le_trans (le_max_left _ _) (le_max_right 1 _))) x.length) hB
    have hBo : lsRegBound O.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_right _ _) (le_max_right 1 _)) x.length) hB
    have hExit : off + ((Olen.build (base + 1) base).map NLInstr.det).length + br.length < P.length := by
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
      dsimp only [br]; simp only [nlSeq_length] at hpc; omega
    have hVl : NLBlockValid r 0 ((Olen.build (base + 1) base).map NLInstr.det) :=
      nlBlockValid_mono (by omega) (Nat.le_refl 0) (nlBlockValid_of_ls (Olen.valid (base + 1) base (by omega)))
    have hVo : NLBlockValid r 0 (O.build (base + 1) idxReg outReg) :=
      nlBlockValid_mono (by omega) (Nat.le_refl 0) (O.valid (base + 1) idxReg outReg (by omega) (by omega))
    have hVbr : NLBlockValid r 0 br := nlBlockValid_ifLt (by omega) (by omega) (by omega) hVo
      (nlBlockValid_setConst (by omega))
    obtain ⟨_, _, c1, _, hs1, hpc1, hrest⟩ := nlBlockSteps_seq_split hB0 x hVl hVbr hAt hSteps
      (pcOf_encodeCfg hB0 r _ _) hpc
    obtain ⟨hlen1, hpres1⟩ := nlNatOracle_sound Olen hB0 (by omega) hScLen hBlen hvr
      (nlBlockAt_seq_left hAt) hs1 hpc1
    let rg1 := decodeRegs B r c1
    have hvr1 : ValidRegs B r rg1 := validRegs_decodeRegs hB0 r c1
    have hc1Eq : c1 = encodeCfg B r (off + ((Olen.build (base + 1) base).map NLInstr.det).length) rg1 := by
      dsimp only [rg1]; rw [← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
    rw [hc1Eq] at hrest
    have hidx1 : rg1 idxReg = regs idxReg := by dsimp only [rg1]; exact hpres1 idxReg (by omega) (by omega)
    have hIf := nlBlockSteps_ifLt_sound (base := 0) hB0 x hVo (nlBlockValid_setConst (by omega))
      (nlBlockAt_seq_right hAt) hvr1 hrest (by rw [hpc, nlSeq_length]; omega)
    rcases Decidable.em (regs idxReg < lenFn x) with hlt | hge
    · obtain ⟨_, _, hsM, hpcM, hEqM⟩ := hIf.1 (by rw [hidx1]; dsimp only [rg1]; rw [hlen1]; exact hlt)
      obtain ⟨hout2, hpres2⟩ := O.sound (base + 1) idxReg outReg r B x P
        (off + ((Olen.build (base + 1) base).map NLInstr.det).length + 1) _ rg1 _
        (by omega) (by omega) hScO hBo hvr1 (nlBlockAt_branch2_left (nlBlockAt_seq_right hAt))
        hsM hpcM
      rw [hEqM]
      refine ⟨?_, fun j hj hne =>
      (hpres2 j (by omega) hne).trans (by dsimp only [rg1]; exact hpres1 j (by omega) (by omega))⟩
      rw [hout2, hidx1, lookup_padToLen_gen, decide_eq_true hlt, Bool.true_and]
    · obtain ⟨_, hsE⟩ := hIf.2 (by rw [hidx1]; dsimp only [rg1]; rw [hlen1]; exact hge)
      have hEndE : off + ((Olen.build (base + 1) base).map NLInstr.det).length + br.length =
          off + ((Olen.build (base + 1) base).map NLInstr.det).length + 1 +
            (O.build (base + 1) idxReg outReg).length + 1 + 1 := by
        dsimp only [br]; rw [nlIfLt_length, List.length_singleton]; omega
      rw [hEndE] at hsE
      have hrgE := nlBlockSteps_setConst_sound hB0 (by omega) hvr1
        (nlBlockAt_branch2_right (nlBlockAt_seq_right hAt))
        (by dsimp only [br] at hExit; rw [nlIfLt_length, List.length_singleton] at hExit; omega)
        hsE (by rw [hpc, nlSeq_length, nlIfLt_length, List.length_singleton]; omega)
      rw [hrgE]
      refine ⟨?_, fun j hj hne => ?_⟩
      · rw [updateReg_same (by omega), Nat.zero_mod, lookup_padToLen_gen, decide_eq_false hge, Bool.false_and]
        rfl
      · rw [updateReg_ne hne]; dsimp only [rg1]; exact hpres1 j (by omega) (by omega)
  complete := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
    have hScLen : base + 1 + Olen.scratch ≤ r := by
      have hm := le_max_left Olen.scratch O.scratch
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 1) base) hr
    have hScO : base + 1 + O.scratch ≤ r := by
      have hm := le_max_right Olen.scratch O.scratch
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 1) base) hr
    clear hr
    let br := nlIfLt idxReg base (O.build (base + 1) idxReg outReg) [.det (.setConst outReg 0 1)]
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hBlen : lsRegBound (max 1 Olen.minExp) x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (max_le (le_max_left 1 _)
        (le_trans (le_max_left _ _) (le_max_right 1 _))) x.length) hB
    have hBo : lsRegBound O.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_right _ _) (le_max_right 1 _)) x.length) hB
    have hEx' : off + ((Olen.build (base + 1) base).map NLInstr.det).length + br.length < P.length := by
      dsimp only [br]; simp only [nlSeq_length] at hEx; omega
    obtain ⟨k1, rg1, hs1, hvr1, hlen1, hpres1⟩ := nlNatOracle_complete Olen hB0
      (by omega) hScLen hBlen hvr (nlBlockAt_seq_left hAt) (by omega)
    have hidx1 : rg1 idxReg = regs idxReg := hpres1 idxReg (by omega) (by omega)
    have hAif : NLBlockAt P (off + ((Olen.build (base + 1) base).map NLInstr.det).length) br :=
      nlBlockAt_seq_right hAt
    obtain ⟨k2, rg2, hs2⟩ : ∃ k2 rg2,
        NLBlockSteps P r B x (off + ((Olen.build (base + 1) base).map NLInstr.det).length)
          (off + ((Olen.build (base + 1) base).map NLInstr.det).length + br.length) k2
          (encodeCfg B r (off + ((Olen.build (base + 1) base).map NLInstr.det).length) rg1)
          (encodeCfg B r (off + ((Olen.build (base + 1) base).map NLInstr.det).length + br.length) rg2) := by
      rcases Decidable.em (regs idxReg < lenFn x) with hlt | hge
      · obtain ⟨kT, rg2, hsT, _⟩ := nlBitOracle_complete_cfg O (by omega) (by omega) hScO hBo hvr1
          (nlBlockAt_branch2_left hAif)
          (by dsimp only [br] at hEx'; rw [nlIfLt_length, List.length_singleton] at hEx'; omega)
        obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifLt_complete_pos hB0 hvr1 hAif hEx'
          (by rw [hidx1, hlen1]; exact hlt) hsT (pcOf_encodeCfg hB0 r _ _)
        exact ⟨kIf, _, hsIf⟩
      · obtain ⟨kE, hsE⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr1
          (nlBlockAt_branch2_right hAif)
          (by dsimp only [br] at hEx'; rw [nlIfLt_length, List.length_singleton] at hEx'; omega)
        have hEnd : off + ((Olen.build (base + 1) base).map NLInstr.det).length + 1 +
            (O.build (base + 1) idxReg outReg).length + 1 + 1 =
            off + ((Olen.build (base + 1) base).map NLInstr.det).length + br.length := by
          dsimp only [br]; rw [nlIfLt_length, List.length_singleton]; omega
        rw [hEnd] at hsE
        obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifLt_complete_neg hB0 hvr1 hAif hEx'
          (by rw [hidx1, hlen1]; exact hge) hsE
        exact ⟨kIf, _, hsIf⟩
    have hsAll := nlBlockSteps_seq hs1 hs2
    have hlenAll : off + ((Olen.build (base + 1) base).map NLInstr.det).length + br.length =
        off + (nlSeq ((Olen.build (base + 1) base).map NLInstr.det) br).length := by
      simp only [nlSeq_length]; omega
    rw [hlenAll] at hsAll
    exact ⟨_, _, hsAll, pcOf_encodeCfg hB0 r _ _⟩

private def nlBitOracleIte {cFn : Word → (Nat → Nat) → Bool} {w₁ w₂ : Word → Word}
    (Oc : NLBoolRegOracle [] cFn)
    (O₁ : NLBitOracle (fun x _ k => OracleCircuit.lookup (w₁ x) k))
    (O₂ : NLBitOracle (fun x _ k => OracleCircuit.lookup (w₂ x) k)) :
    NLBitOracle (fun x _ k => OracleCircuit.lookup (if cFn x (fun _ => 0) then w₁ x else w₂ x) k) where
  scratch := max (2 + Oc.scratch) (max O₁.scratch O₂.scratch)
  minExp := max Oc.minExp (max O₁.minExp O₂.minExp)
  build := fun base idxReg outReg =>
    nlSeq (Oc.build (base + 2) base)
      (nlSeq [.det (.setConst (base + 1) 1 1)]
        (nlIfEq base (base + 1) (O₁.build base idxReg outReg) (O₂.build base idxReg outReg)))
  valid := fun base idxReg outReg hi ho => by
    let R := base + max (2 + Oc.scratch) (max O₁.scratch O₂.scratch)
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hVc : NLBlockValid R 0 (Oc.build (base + 2) base) :=
      nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (Oc.valid (base + 2) base (fun _ h => by cases h) (by omega))
    have hV1 : NLBlockValid R 0 (O₁.build base idxReg outReg) :=
      nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0) (O₁.valid base idxReg outReg hi ho)
    have hV2 : NLBlockValid R 0 (O₂.build base idxReg outReg) :=
      nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0) (O₂.valid base idxReg outReg hi ho)
    exact nlBlockValid_seq hVc (nlBlockValid_seq (nlBlockValid_setConst (by omega))
      (nlBlockValid_ifEq (r := R) (base := 0) hR1 (by omega) (by omega) hV1 hV2))
  sound := fun base idxReg outReg r B x P off k regs cOut hi ho hr hB hvr hAt hSteps hpc => by
    have hRc : base + 2 + Oc.scratch ≤ r := by
      have hm := le_max_left (2 + Oc.scratch) (max O₁.scratch O₂.scratch)
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hm base) hr
    have hR1 : base + O₁.scratch ≤ r :=
      Nat.le_trans (Nat.add_le_add_left (le_trans (le_max_left _ _) (le_max_right _ _)) base) hr
    have hR2 : base + O₂.scratch ≤ r :=
      Nat.le_trans (Nat.add_le_add_left (le_trans (le_max_right _ _) (le_max_right _ _)) base) hr
    clear hr
    let br := nlIfEq base (base + 1) (O₁.build base idxReg outReg) (O₂.build base idxReg outReg)
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hBc : lsRegBound Oc.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hB1 : lsRegBound O₁.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_left _ _) (le_max_right _ _)) x.length) hB
    have hB2 : lsRegBound O₂.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_right _ _) (le_max_right _ _)) x.length) hB
    have hB2ge : 2 ≤ B :=
      Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two Oc.minExp_pos x.length) hBc)
    have hExit : off + (Oc.build (base + 2) base).length + 1 + br.length < P.length := by
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
      dsimp only [br]; simp only [nlSeq_length, List.length_singleton] at hpc; omega
    have hVc : NLBlockValid r 0 (Oc.build (base + 2) base) :=
      nlBlockValid_mono (by omega) (Nat.le_refl 0) (Oc.valid (base + 2) base (fun _ h => by cases h) (by omega))
    have hV1 : NLBlockValid r 0 (O₁.build base idxReg outReg) :=
      nlBlockValid_mono (by omega) (Nat.le_refl 0) (O₁.valid base idxReg outReg hi ho)
    have hV2 : NLBlockValid r 0 (O₂.build base idxReg outReg) :=
      nlBlockValid_mono (by omega) (Nat.le_refl 0) (O₂.valid base idxReg outReg hi ho)
    have hVbr : NLBlockValid r 0 br := nlBlockValid_ifEq (by omega) (by omega) (by omega) hV1 hV2
    obtain ⟨_, _, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB0 x hVc
      (nlBlockValid_seq (nlBlockValid_setConst (by omega)) hVbr) hAt hSteps (pcOf_encodeCfg hB0 r _ _) hpc
    obtain ⟨hcond1, hpres1⟩ := Oc.sound (base + 2) base r B x P off _ regs c1
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (by omega) hRc hBc hvr (nlBlockAt_seq_left hAt) hs1 hpc1
    have hρEmpty : ρOf [] regs = fun _ => 0 := rfl
    rw [hρEmpty] at hcond1
    let rg1 := decodeRegs B r c1
    have hvr1 : ValidRegs B r rg1 := validRegs_decodeRegs hB0 r c1
    have hc1Eq : c1 = encodeCfg B r (off + (Oc.build (base + 2) base).length) rg1 := by
      dsimp only [rg1]; rw [← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
    rw [hc1Eq] at hrest1
    obtain ⟨_, hrest2⟩ := nlBlockSteps_setConst_seq_split hB0 (by omega) hvr1 hVbr
      (nlBlockAt_seq_right hAt) (by omega) hrest1
      (by dsimp only [br]; rw [hpc, nlSeq_length, nlSeq_length, List.length_singleton, Nat.add_assoc])
    let rg2 := updateReg r B rg1 (base + 1) 1
    have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 (base + 1) 1
    have hAif : NLBlockAt P (off + (Oc.build (base + 2) base).length + 1) br := by
      simpa only [List.length_singleton] using nlBlockAt_seq_right (nlBlockAt_seq_right hAt)
    have hIf := nlBlockSteps_ifEq_sound (base := 0) hB0 x hV1 hV2 hAif hvr2 hrest2
      (by rw [hpc, nlSeq_length, nlSeq_length, List.length_singleton]; omega)
    have hb2 : rg2 base = rg1 base := updateReg_ne (by omega) rg1
    have ho2 : rg2 (base + 1) = 1 := by dsimp only [rg2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2ge]
    have hidx2 : rg2 idxReg = regs idxReg := by
      dsimp only [rg2]; rw [updateReg_ne (by omega)]; dsimp only [rg1]; exact hpres1 idxReg (by omega) (by omega)
    cases hc : cFn x (fun _ => 0)
    · obtain ⟨_, hsE⟩ := hIf.2 (by rw [hb2]; dsimp only [rg1]; rw [hcond1, hc, ho2]; simp)
      have hEndE : off + (Oc.build (base + 2) base).length + 1 + br.length =
          off + (Oc.build (base + 2) base).length + 1 + 1 + (O₁.build base idxReg outReg).length + 1 +
            (O₂.build base idxReg outReg).length := by
        dsimp only [br]; rw [nlIfEq_length]; omega
      rw [hEndE] at hsE
      obtain ⟨hout2, hpres2⟩ := O₂.sound base idxReg outReg r B x P
        (off + (Oc.build (base + 2) base).length + 1 + 1 + (O₁.build base idxReg outReg).length + 1) _
        rg2 cOut hi ho hR2 hB2 hvr2 (nlBlockAt_branch2_right hAif) hsE
        (by simp only [nlSeq_length, nlIfEq_length, List.length_singleton] at hpc ⊢; omega)
      refine ⟨by rw [hout2, hidx2]; simp, fun j hj hne => ?_⟩
      rw [hpres2 j hj hne]; dsimp only [rg2]; rw [updateReg_ne (by omega)]
      dsimp only [rg1]; exact hpres1 j (by omega) (by omega)
    · obtain ⟨_, _, hsM, hpcM, hEqM⟩ := hIf.1 (by rw [hb2]; dsimp only [rg1]; rw [hcond1, hc, ho2]; rfl)
      obtain ⟨hout1, hpresM⟩ := O₁.sound base idxReg outReg r B x P
        (off + (Oc.build (base + 2) base).length + 1 + 1) _ rg2 _
        hi ho hR1 hB1 hvr2 (nlBlockAt_branch2_left hAif) hsM hpcM
      rw [hEqM]
      refine ⟨by rw [hout1, hidx2]; simp, fun j hj hne => ?_⟩
      rw [hpresM j hj hne]; dsimp only [rg2]; rw [updateReg_ne (by omega)]
      dsimp only [rg1]; exact hpres1 j (by omega) (by omega)
  complete := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
    have hRc : base + 2 + Oc.scratch ≤ r := by
      have hm := le_max_left (2 + Oc.scratch) (max O₁.scratch O₂.scratch)
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hm base) hr
    have hR1 : base + O₁.scratch ≤ r :=
      Nat.le_trans (Nat.add_le_add_left (le_trans (le_max_left _ _) (le_max_right _ _)) base) hr
    have hR2 : base + O₂.scratch ≤ r :=
      Nat.le_trans (Nat.add_le_add_left (le_trans (le_max_right _ _) (le_max_right _ _)) base) hr
    clear hr
    let br := nlIfEq base (base + 1) (O₁.build base idxReg outReg) (O₂.build base idxReg outReg)
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hBc : lsRegBound Oc.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hB1 : lsRegBound O₁.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_left _ _) (le_max_right _ _)) x.length) hB
    have hB2 : lsRegBound O₂.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_right _ _) (le_max_right _ _)) x.length) hB
    have hB2ge : 2 ≤ B :=
      Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two Oc.minExp_pos x.length) hBc)
    have hEx' : off + (Oc.build (base + 2) base).length + 1 + br.length < P.length := by
      dsimp only [br]; simp only [nlSeq_length, List.length_singleton] at hEx; omega
    obtain ⟨k1, rg1, hs1, hvr1, hcond1, _⟩ := nlBoolRegOracle_complete_cfg Oc
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (by omega) hRc hBc hvr (nlBlockAt_seq_left hAt) (by omega)
    have hρEmpty : ρOf [] regs = fun _ => 0 := rfl
    rw [hρEmpty] at hcond1
    let rg2 := updateReg r B rg1 (base + 1) 1
    have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 (base + 1) 1
    have hAif : NLBlockAt P (off + (Oc.build (base + 2) base).length + 1) br := by
      simpa only [List.length_singleton] using nlBlockAt_seq_right (nlBlockAt_seq_right hAt)
    have hb2 : rg2 base = rg1 base := updateReg_ne (by omega) rg1
    have ho2 : rg2 (base + 1) = 1 := by dsimp only [rg2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2ge]
    obtain ⟨kIf, rg3, hsIf⟩ : ∃ kIf rg3, NLBlockSteps P r B x (off + (Oc.build (base + 2) base).length + 1)
        (off + (Oc.build (base + 2) base).length + 1 + br.length) kIf
        (encodeCfg B r (off + (Oc.build (base + 2) base).length + 1) rg2)
        (encodeCfg B r (off + (Oc.build (base + 2) base).length + 1 + br.length) rg3) := by
      cases hc : cFn x (fun _ => 0)
      · obtain ⟨kE, rg3, hsE, _⟩ := nlBitOracle_complete_cfg O₂ hi ho hR2 hB2 hvr2
          (nlBlockAt_branch2_right hAif)
          (by dsimp only [br] at hEx'; rw [nlIfEq_length] at hEx'; omega)
        have hEnd : off + (Oc.build (base + 2) base).length + 1 + 1 +
            (O₁.build base idxReg outReg).length + 1 + (O₂.build base idxReg outReg).length =
            off + (Oc.build (base + 2) base).length + 1 + br.length := by
          dsimp only [br]; rw [nlIfEq_length]; omega
        rw [hEnd] at hsE
        obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvr2 hAif hEx'
          (by rw [hb2, hcond1, hc, ho2]; simp) hsE
        exact ⟨kIf, _, hsIf⟩
      · obtain ⟨kT, rg3, hsT, _⟩ := nlBitOracle_complete_cfg O₁ hi ho hR1 hB1 hvr2
          (nlBlockAt_branch2_left hAif)
          (by dsimp only [br] at hEx'; rw [nlIfEq_length] at hEx'; omega)
        obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr2 hAif hEx'
          (by rw [hb2, hcond1, hc, ho2]; rfl) hsT (pcOf_encodeCfg hB0 r _ _)
        exact ⟨kIf, _, hsIf⟩
    obtain ⟨k23, hs23⟩ := nlBlockSteps_setConst_seq hB0 (by omega) hvr1 (nlBlockAt_seq_right hAt)
      (by omega) hsIf
    have hsAll := nlBlockSteps_seq hs1 hs23
    have hEndAll : off + (Oc.build (base + 2) base).length + 1 + br.length =
        off + (nlSeq (Oc.build (base + 2) base) (nlSeq [.det (.setConst (base + 1) 1 1)] br)).length := by
      simp only [nlSeq_length, List.length_singleton]; omega
    rw [hEndAll] at hsAll
    exact ⟨_, _, hsAll, pcOf_encodeCfg hB0 r _ _⟩

private def nlStrDefBitOracle (sEnv : List (Nat × Sigma NLWordOracle)) (F : SigmaB0StrDef) :
    NLWordOracle (fun x => F.eval (fun _ => 0) (nlStrEnvOf sEnv x)) :=
  let lenCalcRaw := compileNumTermLSClosed (nlLenEnvOf sEnv) F.lenTerm
  let lenCalc : LSNatOracle (fun x => (F.eval (fun _ => 0) (nlStrEnvOf sEnv x)).length) :=
    LSNatOracle.eq_fun (by
      funext x; rw [SigmaB0StrDef.eval_length, numTerm_eval_nlStrEnvOf]) lenCalcRaw
  let compiled := compileSigmaB0NL sEnv F.bitForm
  let lenExp := lenCalc.minExp
  let ref := compiled.1 [(F.bitVar, 0, lenExp)]
  { lenO := lenCalc
    bitO :=
      { scratch := 2 + max lenCalc.scratch ref.scratch
        minExp := max 1 (max lenCalc.minExp ref.minExp)
        build := fun base idxReg outReg =>
          let O := compiled.1 [(F.bitVar, base, lenExp)]
          nlSeq ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det)
            (nlSeq [.det (.copy base idxReg 1)]
              (nlIfLt base (base + 1) (O.build (base + 2) outReg) [.det (.setConst outReg 0 1)]))
        valid := fun base idxReg outReg hi ho => by
          let O := compiled.1 [(F.bitVar, base, lenExp)]
          have hShape := compiled.2 [(F.bitVar, base, lenExp)] [(F.bitVar, 0, lenExp)] rfl
          let R := base + (2 + max lenCalc.scratch ref.scratch)
          have hR1 : 1 ≤ R := by dsimp [R]; omega
          have hVl : NLBlockValid R 0 ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det) :=
            nlBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
              (nlBlockValid_of_ls (lenCalc.valid (base + 2) (base + 1) (by omega)))
          have hVc : NLBlockValid R 0 [.det (.copy base idxReg 1)] :=
            nlBlockValid_of_ls (r := R) (base := 0) (b := [.copy base idxReg 1]) fun ins hins => by
              rcases List.mem_singleton.mp hins with rfl
              have hBaseR : base < R := Nat.lt_of_lt_of_le (by omega : base < base + (2 + lenCalc.scratch))
                (Nat.add_le_add_left (Nat.add_le_add_left (le_max_left _ _) 2) base)
              have hIdxR : idxReg < R := Nat.lt_trans hi hBaseR
              exact ⟨(by simp only [LSInstr.valid, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq]
                         exact ⟨⟨hBaseR, hIdxR⟩, by omega⟩),
                rfl, by simp [LSInstr.preservesBelow]⟩
          have hVo : NLBlockValid R 0 (O.build (base + 2) outReg) := by
            refine nlBlockValid_mono ?_ (Nat.le_refl 0)
              (O.valid (base + 2) outReg (fun e he => by
                rcases List.mem_singleton.mp he with rfl; simp) (by omega))
            dsimp only [O, R, ref]; rw [hShape.1]
            have hm := le_max_right lenCalc.scratch ref.scratch
            rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left hm 2) base
          exact nlBlockValid_seq hVl (nlBlockValid_seq hVc
            (nlBlockValid_ifLt (r := R) (base := 0) hR1 (by dsimp [R]; omega) (by dsimp [R]; omega)
              hVo (nlBlockValid_setConst (by dsimp [R]; omega))))
        sound := fun base idxReg outReg r B x P off k regs cOut hi ho hr hB hvr hAt hSteps hpc => by
          let O := compiled.1 [(F.bitVar, base, lenExp)]
          have hShape := compiled.2 [(F.bitVar, base, lenExp)] [(F.bitVar, 0, lenExp)] rfl
          have hScLen : base + 2 + lenCalc.scratch ≤ r := by
            have hm := le_max_left lenCalc.scratch ref.scratch
            rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 2) base) hr
          have hScO : base + 2 + O.scratch ≤ r := by
            dsimp only [O, ref]; rw [hShape.1]
            have hm := le_max_right lenCalc.scratch ref.scratch
            rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 2) base) hr
          clear hr
          let br := nlIfLt base (base + 1) (O.build (base + 2) outReg) [.det (.setConst outReg 0 1)]
          have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
          have hBlen : lsRegBound (max 1 lenCalc.minExp) x.length ≤ B :=
            Nat.le_trans (lsRegBound_mono (max_le (le_max_left 1 _)
              (le_trans (le_max_left _ _) (le_max_right 1 _))) x.length) hB
          have hBo : lsRegBound O.minExp x.length ≤ B := by
            rw [hShape.2]
            exact Nat.le_trans (lsRegBound_mono (le_trans (le_max_right _ _) (le_max_right 1 _)) x.length) hB
          have hExit : off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1 +
              br.length < P.length := by
            have hpcLt : pcOf B r cOut < P.length := by
              dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
            dsimp only [br, O]; simp only [nlSeq_length, List.length_singleton] at hpc; omega
          have hVl : NLBlockValid r 0 ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det) :=
            nlBlockValid_mono (by omega) (Nat.le_refl 0)
              (nlBlockValid_of_ls (lenCalc.valid (base + 2) (base + 1) (by omega)))
          have hVc : NLBlockValid r 0 [.det (.copy base idxReg 1)] :=
            nlBlockValid_of_ls (r := r) (base := 0) (b := [.copy base idxReg 1]) fun ins hins => by
              rcases List.mem_singleton.mp hins with rfl
              exact ⟨(by simp only [LSInstr.valid, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq]
                         exact ⟨⟨by omega, by omega⟩, by omega⟩),
                rfl, by simp [LSInstr.preservesBelow]⟩
          have hVo : NLBlockValid r 0 (O.build (base + 2) outReg) :=
            nlBlockValid_mono hScO (Nat.le_refl 0)
              (O.valid (base + 2) outReg (fun e he => by
                rcases List.mem_singleton.mp he with rfl; simp) (by omega))
          have hVbr : NLBlockValid r 0 br :=
            nlBlockValid_ifLt (by omega) (by omega) (by omega) hVo (nlBlockValid_setConst (by omega))
          obtain ⟨_, _, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB0 x hVl
            (nlBlockValid_seq hVc hVbr) hAt hSteps (pcOf_encodeCfg hB0 r _ _) hpc
          obtain ⟨hlen1, hpres1⟩ := nlNatOracle_sound lenCalc hB0 (by omega) hScLen hBlen hvr
            (nlBlockAt_seq_left hAt) hs1 hpc1
          let rg1 := decodeRegs B r c1
          have hvr1 : ValidRegs B r rg1 := validRegs_decodeRegs hB0 r c1
          have hc1Eq : c1 = encodeCfg B r (off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length)
              rg1 := by dsimp only [rg1]; rw [← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
          rw [hc1Eq] at hrest1
          obtain ⟨_, hrest2⟩ := nlBlockSteps_copy_seq_split hB0 (by omega) (by omega) hvr1 hVbr
            (nlBlockAt_seq_right hAt) (by omega) hrest1
            (by dsimp only [br, O]; rw [hpc, nlSeq_length, nlSeq_length, List.length_singleton, Nat.add_assoc])
          let rg2 := updateReg r B rg1 base (rg1 idxReg)
          have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 base (rg1 idxReg)
          have hAif : NLBlockAt P (off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1)
              br := by simpa only [List.length_singleton] using nlBlockAt_seq_right (nlBlockAt_seq_right hAt)
          have hIf := nlBlockSteps_ifLt_sound (base := 0) hB0 x hVo (nlBlockValid_setConst (by omega))
            hAif hvr2 hrest2 (by
              dsimp only [br, O] at hpc ⊢; simp only [nlSeq_length, List.length_singleton] at hpc; omega)
          have hidx1 : rg1 idxReg = regs idxReg := by
            dsimp only [rg1]; exact hpres1 idxReg (by omega) (by omega)
          have hidx2 : rg2 base = regs idxReg := by
            dsimp only [rg2]; rw [updateReg_same (by omega), hidx1, Nat.mod_eq_of_lt ((hvr idxReg).1 (by omega))]
          have hlen2 : rg2 (base + 1) = (F.eval (fun _ => 0) (nlStrEnvOf sEnv x)).length := by
            dsimp only [rg2]; rw [updateReg_ne (by omega)]; dsimp only [rg1]; exact hlen1
          rcases Decidable.em (regs idxReg < (F.eval (fun _ => 0) (nlStrEnvOf sEnv x)).length) with hlt | hge
          · have hltTerm : regs idxReg < F.lenTerm.eval (fun _ => 0) (nlStrEnvOf sEnv x) := by
              rwa [SigmaB0StrDef.eval_length] at hlt
            have hRegBd2 : ∀ e ∈ [(F.bitVar, base, lenExp)], rg2 e.2.1 < lsRegBound e.2.2 x.length := by
              intro e he; rcases List.mem_singleton.mp he with rfl
              dsimp only; rw [hidx2]; exact Nat.lt_trans hlt (lenCalc.bound x)
            obtain ⟨_, _, hsM, hpcM, hEqM⟩ := hIf.1 (by rw [hidx2, hlen2]; exact hlt)
            obtain ⟨hout3, hpres3⟩ := O.sound (base + 2) outReg r B x P
              (off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1 + 1) _ rg2 _
              (fun e he => by rcases List.mem_singleton.mp he with rfl; simp)
              (fun e he => by rcases List.mem_singleton.mp he with rfl; dsimp only; omega)
              hRegBd2 (by omega) hScO hBo hvr2
              (nlBlockAt_branch2_left hAif) hsM hpcM
            have hρ2 : ρOf [(F.bitVar, base, lenExp)] rg2 = updateEnv (fun _ => 0) F.bitVar (regs idxReg) := by
              rw [ρOf_cons_eq (fun _ h => by cases h), hidx2]; rfl
            rw [hEqM]
            refine ⟨?_, fun j hj hne => ?_⟩
            · rw [hout3, hρ2, SigmaB0StrDef.eval_lookup, decide_eq_true hltTerm, Bool.true_and]
            · rw [hpres3 j (by omega) hne]; dsimp only [rg2]
              rw [updateReg_ne (by omega)]; dsimp only [rg1]; exact hpres1 j (by omega) (by omega)
          · have hgeTerm : ¬(regs idxReg < F.lenTerm.eval (fun _ => 0) (nlStrEnvOf sEnv x)) := by
              rwa [SigmaB0StrDef.eval_length] at hge
            obtain ⟨_, hsE⟩ := hIf.2 (by rw [hidx2, hlen2]; exact hge)
            have hEndE : off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1 + br.length =
                off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1 + 1 +
                  (O.build (base + 2) outReg).length + 1 + 1 := by
              dsimp only [br]; rw [nlIfLt_length, List.length_singleton]; omega
            rw [hEndE] at hsE
            have hrgE := nlBlockSteps_setConst_sound hB0 (by omega) hvr2 (nlBlockAt_branch2_right hAif)
              (by dsimp only [br] at hExit; rw [nlIfLt_length, List.length_singleton] at hExit; omega)
              hsE
              (by
                dsimp only [br, O] at hpc ⊢
                simp only [nlSeq_length, nlIfLt_length, List.length_singleton] at hpc ⊢; omega)
            rw [hrgE]
            refine ⟨?_, fun j hj hne => ?_⟩
            · rw [updateReg_same (by omega), Nat.zero_mod, SigmaB0StrDef.eval_lookup,
                decide_eq_false hgeTerm, Bool.false_and]; rfl
            · rw [updateReg_ne hne]; dsimp only [rg2]
              rw [updateReg_ne (by omega)]; dsimp only [rg1]; exact hpres1 j (by omega) (by omega)
        complete := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
          let O := compiled.1 [(F.bitVar, base, lenExp)]
          have hShape := compiled.2 [(F.bitVar, base, lenExp)] [(F.bitVar, 0, lenExp)] rfl
          have hScLen : base + 2 + lenCalc.scratch ≤ r := by
            have hm := le_max_left lenCalc.scratch ref.scratch
            rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 2) base) hr
          have hScO : base + 2 + O.scratch ≤ r := by
            dsimp only [O, ref]; rw [hShape.1]
            have hm := le_max_right lenCalc.scratch ref.scratch
            rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hm 2) base) hr
          clear hr
          let br := nlIfLt base (base + 1) (O.build (base + 2) outReg) [.det (.setConst outReg 0 1)]
          have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
          have hBlen : lsRegBound (max 1 lenCalc.minExp) x.length ≤ B :=
            Nat.le_trans (lsRegBound_mono (max_le (le_max_left 1 _)
              (le_trans (le_max_left _ _) (le_max_right 1 _))) x.length) hB
          have hBo : lsRegBound O.minExp x.length ≤ B := by
            rw [hShape.2]
            exact Nat.le_trans (lsRegBound_mono (le_trans (le_max_right _ _) (le_max_right 1 _)) x.length) hB
          have hEx' : off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1 +
              br.length < P.length := by
            dsimp only [br, O]; simp only [nlSeq_length, List.length_singleton] at hEx; omega
          obtain ⟨k1, rg1, hs1, hvr1, hlen1, hpres1⟩ := nlNatOracle_complete lenCalc hB0
            (by omega) hScLen hBlen hvr (nlBlockAt_seq_left hAt) (by omega)
          let rg2 := updateReg r B rg1 base (rg1 idxReg)
          have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 base (rg1 idxReg)
          have hAif : NLBlockAt P (off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1)
              br := by simpa only [List.length_singleton] using nlBlockAt_seq_right (nlBlockAt_seq_right hAt)
          have hidx1 : rg1 idxReg = regs idxReg := hpres1 idxReg (by omega) (by omega)
          have hidx2 : rg2 base = regs idxReg := by
            dsimp only [rg2]; rw [updateReg_same (by omega), hidx1, Nat.mod_eq_of_lt ((hvr idxReg).1 (by omega))]
          have hlen2 : rg2 (base + 1) = (F.eval (fun _ => 0) (nlStrEnvOf sEnv x)).length := by
            dsimp only [rg2]; rw [updateReg_ne (by omega), hlen1]
          obtain ⟨kIf, rg3, hsIf⟩ : ∃ kIf rg3,
              NLBlockSteps P r B x (off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1)
                (off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1 + br.length) kIf
                (encodeCfg B r (off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1) rg2)
                (encodeCfg B r (off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1 +
                  br.length) rg3) := by
            rcases Decidable.em (regs idxReg < (F.eval (fun _ => 0) (nlStrEnvOf sEnv x)).length) with hlt | hge
            · have hRegBd2 : ∀ e ∈ [(F.bitVar, base, lenExp)], rg2 e.2.1 < lsRegBound e.2.2 x.length := by
                intro e he; rcases List.mem_singleton.mp he with rfl
                dsimp only; rw [hidx2]; exact Nat.lt_trans hlt (lenCalc.bound x)
              obtain ⟨kT, rg3, hsT, _⟩ := nlBoolRegOracle_complete_cfg O
                (fun e he => by rcases List.mem_singleton.mp he with rfl; simp)
                (fun e he => by rcases List.mem_singleton.mp he with rfl; dsimp only; omega)
                hRegBd2 (by omega) hScO hBo hvr2
                (nlBlockAt_branch2_left hAif)
                (by dsimp only [br] at hEx'; rw [nlIfLt_length, List.length_singleton] at hEx'; omega)
              obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifLt_complete_pos hB0 hvr2 hAif hEx'
                (by rw [hidx2, hlen2]; exact hlt) hsT (pcOf_encodeCfg hB0 r _ _)
              exact ⟨kIf, _, hsIf⟩
            · obtain ⟨kE, hsE⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr2
                (nlBlockAt_branch2_right hAif)
                (by dsimp only [br] at hEx'; rw [nlIfLt_length, List.length_singleton] at hEx'; omega)
              have hEnd : off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1 + 1 +
                  (O.build (base + 2) outReg).length + 1 + 1 =
                  off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1 + br.length := by
                dsimp only [br]; rw [nlIfLt_length, List.length_singleton]; omega
              rw [hEnd] at hsE
              obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifLt_complete_neg hB0 hvr2 hAif hEx'
                (by rw [hidx2, hlen2]; exact hge) hsE
              exact ⟨kIf, _, hsIf⟩
          obtain ⟨k23, hs23⟩ := nlBlockSteps_copy_seq hB0 (by omega) (by omega) hvr1 (nlBlockAt_seq_right hAt)
            (by omega) hsIf
          have hsAll := nlBlockSteps_seq hs1 hs23
          have hEndAll : off + ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det).length + 1 + br.length =
              off + (nlSeq ((lenCalc.build (base + 2) (base + 1)).map NLInstr.det)
                (nlSeq [.det (.copy base idxReg 1)] br)).length := by
            simp only [nlSeq_length, List.length_singleton]; omega
          rw [hEndAll] at hsAll
          exact ⟨_, _, hsAll, pcOf_encodeCfg hB0 r _ _⟩ } }

private theorem list_any_congr {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.any_cons, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem evalConnRow_map_lookup (e : Word) (a : Nat) :
    ∀ d : Nat, evalConnRow ((List.range (a * a)).map fun k => OracleCircuit.lookup e k) a d =
      evalConnRow e a d
  | 0 => rfl
  | d + 1 => by
      have ih := evalConnRow_map_lookup e a d
      dsimp only [evalConnRow]
      rw [ih]
      refine List.map_congr_left fun v hv => ?_
      have hvLt : v < a := List.mem_range.mp hv
      congr 1
      refine list_any_congr fun u hu => ?_
      have huLt : u < a := List.mem_range.mp hu
      have hua : u * a + v < a * a := by
        have h1 : u * a + v < (u + 1) * a := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right a huLt)
      congr 1
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hua),
        Option.getD_some, List.getElem_map, List.getElem_range]

private theorem evalConn_map_lookup (e : Word) (a s : Nat) :
    evalConn ((List.range (a * a)).map fun k => OracleCircuit.lookup e k) a s = evalConn e a s := by
  dsimp only [evalConn]
  congr 1
  exact List.map_congr_left fun d _ => evalConnRow_map_lookup e a d

private def nlEvalConnWordOracle {eFn : Word → Word} {aFn sFn : Word → Nat}
    (Oe : NLBitOracle (fun x _ k => OracleCircuit.lookup (eFn x) k))
    (Oa : LSNatOracle aFn) (Os : LSNatOracle sFn) :
    NLWordOracle (fun x => evalConn (eFn x) (aFn x) (sFn x)) where
  lenO := LSNatOracle.eq_fun (by
      funext x
      rw [evalConn_length]
      dsimp only [NumTerm.evalLen, lenEnvOf, natListLookup]
      simp)
    (compileNumTermLSClosed
      [(0, ⟨fun x => aFn x, Oa⟩), (1, ⟨fun x => sFn x, Os⟩)]
      (.mul (.add (.len 1) .one) (.len 0)))
  bitO := NLBitOracle.eq_fun (by
      funext x _ idx; rw [evalConn_map_lookup])
    (nlEvalConnOracle Oe Oa Os)

/-- Compiles any `SOWitCN .vnl` witness DAG under a closed `NLWordOracle` environment `sEnv` into
an `NLWordOracle` evaluating `w.eval (fun _ => 0) (nlStrEnvOf sEnv x)`. -/
def compileSOWitNL (sEnv : List (Nat × Sigma NLWordOracle)) :
    (w : SOWitCN .vnl) → NLWordOracle (fun x => w.eval (fun _ => 0) (nlStrEnvOf sEnv x))
  | .constFalse t =>
      { lenO := LSNatOracle.eq_fun (by
            funext x; dsimp only [SOWitCN.eval]; rw [List.length_replicate, numTerm_eval_nlStrEnvOf])
          (compileNumTermLSClosed (nlLenEnvOf sEnv) t)
        bitO := NLBitOracle.eq_fun (by
            funext x _ idx; dsimp only [SOWitCN.eval]; rw [lookup_replicate_false])
          nlFalseOracle }
  | .strVarClamp Z t =>
      let Oz := lookupNLWordOracle sEnv Z
      let Ot : LSNatOracle (fun x => t.eval (fun _ => 0) (nlStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_nlStrEnvOf])
          (compileNumTermLSClosed (nlLenEnvOf sEnv) t)
      { lenO := LSNatOracle.eq_fun (by
            funext x; dsimp only [SOWitCN.eval]; rw [padToLen_length]) Ot
        bitO := NLBitOracle.eq_fun (by funext x _ idx; rfl) (nlBitOraclePad Oz.bitO Ot) }
  | .strDef F => nlStrDefBitOracle sEnv F
  | .ite cond t w₁ w₂ =>
      let Oc := (compileSigmaB0NL sEnv cond).1 []
      let O₁ := compileSOWitNL sEnv w₁
      let O₂ := compileSOWitNL sEnv w₂
      let Ot : LSNatOracle (fun x => t.eval (fun _ => 0) (nlStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_nlStrEnvOf])
          (compileNumTermLSClosed (nlLenEnvOf sEnv) t)
      { lenO := LSNatOracle.eq_fun (by
            funext x; dsimp only [SOWitCN.eval]; rw [padToLen_length]) Ot
        bitO := NLBitOracle.eq_fun (by funext x _ idx; rfl)
          (nlBitOraclePad (nlBitOracleIte Oc O₁.bitO O₂.bitO) Ot) }
  | .iteSat Y cand φ t w₁ w₂ =>
      let Ocand := compileSOWitNL sEnv cand
      let sEnv' := (Y, ⟨_, Ocand⟩) :: sEnv
      let Oc : NLBoolRegOracle [] (fun x ρ =>
          satSigmaB0 ρ (updateEnv (nlStrEnvOf sEnv x) Y (cand.eval (fun _ => 0) (nlStrEnvOf sEnv x))) φ) :=
        NLBoolRegOracle.eq_fun (by
            funext x ρ; rw [nlStrEnvOf_cons])
          ((compileSigmaB0NL sEnv' φ).1 [])
      let O₁ := compileSOWitNL sEnv w₁
      let O₂ := compileSOWitNL sEnv w₂
      let Ot : LSNatOracle (fun x => t.eval (fun _ => 0) (nlStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_nlStrEnvOf])
          (compileNumTermLSClosed (nlLenEnvOf sEnv) t)
      { lenO := LSNatOracle.eq_fun (by
            funext x; dsimp only [SOWitCN.eval]; rw [padToLen_length]) Ot
        bitO := NLBitOracle.eq_fun (by funext x _ idx; rfl)
          (nlBitOraclePad (nlBitOracleIte Oc O₁.bitO O₂.bitO) Ot) }
  | .letStr Z t _ g body =>
      let Og := compileSOWitNL sEnv g
      let sEnv' := (Z, ⟨_, Og⟩) :: sEnv
      let Ob : NLWordOracle (fun x =>
          body.eval (fun _ => 0) (updateEnv (nlStrEnvOf sEnv x) Z (g.eval (fun _ => 0) (nlStrEnvOf sEnv x)))) :=
        NLWordOracle.eq_fun (by funext x; rw [nlStrEnvOf_cons])
          (compileSOWitNL sEnv' body)
      let Ot : LSNatOracle (fun x => t.eval (fun _ => 0) (nlStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_nlStrEnvOf])
          (compileNumTermLSClosed (nlLenEnvOf sEnv) t)
      { lenO := LSNatOracle.eq_fun (by
            funext x; dsimp only [SOWitCN.eval]; rw [padToLen_length]) Ot
        bitO := NLBitOracle.eq_fun (by funext x _ idx; rfl) (nlBitOraclePad Ob.bitO Ot) }
  | .conn _ E aTerm sTerm =>
      let Oe := lookupNLWordOracle sEnv E
      let Oa : LSNatOracle (fun x => aTerm.eval (fun _ => 0) (nlStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_nlStrEnvOf])
          (compileNumTermLSClosed (nlLenEnvOf sEnv) aTerm)
      let Os : LSNatOracle (fun x => sTerm.eval (fun _ => 0) (nlStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_nlStrEnvOf])
          (compileNumTermLSClosed (nlLenEnvOf sEnv) sTerm)
      nlEvalConnWordOracle Oe.bitO Oa Os
  | .numOnes hT _ _ _ => by cases hT
  | .bfv hT _ => by cases hT
  | .path hT _ _ _ => by cases hT
  | .matPow hT _ _ _ => by cases hT
  | .iterHead hT _ _ _ _ _ _ _ _ => by cases hT
  | .iterTail hT _ _ _ _ _ _ _ _ _ _ _ => by cases hT

private theorem nlBitOracle_acceptsFrom_iff {bitFn : Word → (Nat → Nat) → Nat → Bool}
    (B : NLBitOracle bitFn) (minLenExp : Nat) (x : Word) (i : Nat)
    (hiB : i < lsRegBound (max 1 (max minLenExp B.minExp)) x.length) :
    bitFn x (reg0Init i) i = true ↔
      nlAcceptsFrom
        (nlBlockToMachine (3 + B.scratch) (max 1 (max minLenExp B.minExp)) 1 2 (B.build 3 0 1))
        x i := by
  let expB := max 1 (max minLenExp B.minExp)
  let rB := 3 + B.scratch
  let bB := B.build 3 0 1
  have hVb : NLBlockValid rB 0 bB :=
    nlBlockValid_mono (by dsimp [rB]; omega) (Nat.le_refl 0) (B.valid 3 0 1 (by omega) (by omega))
  have hvr0 : ValidRegs (lsRegBound expB x.length) rB (reg0Init i) :=
    validRegs_reg0Init (by dsimp [rB]; omega) hiB
  have hcfg : encodeCfg (lsRegBound expB x.length) rB 0 (reg0Init i) = i :=
    encodeCfg_reg0Init (by dsimp [rB]; omega) hiB
  have hAcc : nlAcceptsFrom (nlBlockToMachine rB expB 1 2 bB) x i ↔
      ∃ k cOut, NLBlockSteps (nlBlockToMachine rB expB 1 2 bB).prog rB (lsRegBound expB x.length) x
        0 bB.length k (encodeCfg (lsRegBound expB x.length) rB 0 (reg0Init i)) cOut ∧
        pcOf (lsRegBound expB x.length) rB cOut = bB.length ∧
        decodeRegs (lsRegBound expB x.length) rB cOut 1 = 1 := by
    have hBase := nlBlockToMachine_acceptsFrom_iff (r := rB) (spaceExp := expB) (outReg := 1)
      (tmpReg := 2) (le_max_left _ _) (by dsimp [rB]; omega) (by dsimp [rB]; omega) (by omega) hVb x hvr0
    nth_rw 1 [hcfg] at hBase; exact hBase
  rw [hAcc]
  have hBB : lsRegBound B.minExp x.length ≤ lsRegBound expB x.length :=
    lsRegBound_mono (Nat.le_trans (le_max_right _ _) (le_max_right _ _)) x.length
  have hAt : NLBlockAt (nlBlockToMachine rB expB 1 2 bB).prog 0 bB := nlBlockAt_toMachine rB expB 1 2 bB
  have hEx : 0 + bB.length < (nlBlockToMachine rB expB 1 2 bB).prog.length := by
    simp only [nlBlockToMachine, List.length_append, List.length_cons, List.length_nil]; omega
  constructor
  · intro hT
    obtain ⟨k, cOut, hSteps, hpcOut⟩ := B.complete 3 0 1 rB (lsRegBound expB x.length)
      x _ 0 (reg0Init i) (by omega) (by omega) (by dsimp [rB]; omega) hBB hvr0 hAt hEx
    obtain ⟨hOut, _⟩ := B.sound 3 0 1 rB (lsRegBound expB x.length)
      x _ 0 k (reg0Init i) cOut (by omega) (by omega) (by dsimp [rB]; omega) hBB hvr0 hAt hSteps hpcOut
    rw [Nat.zero_add] at hSteps hpcOut
    exact ⟨k, cOut, hSteps, hpcOut, by simpa [reg0Init, hT] using hOut⟩
  · rintro ⟨k, cOut, hSteps, hpcOut, hOut1⟩
    rw [← Nat.zero_add bB.length] at hSteps hpcOut
    obtain ⟨hOut, _⟩ := B.sound 3 0 1 rB (lsRegBound expB x.length)
      x _ 0 k (reg0Init i) cOut (by omega) (by omega) (by dsimp [rB]; omega) hBB hvr0 hAt hSteps hpcOut
    rw [hOut1] at hOut; simp only [reg0Init, ↓reduceIte] at hOut
    cases hb : bitFn x (reg0Init i) i
    · simp [hb] at hOut
    · rfl

/-- Lifts any `NLWordOracle G` with input-length-only output length `lenFn |x|` into
`NLWitnessable G lenFn` using positive and negative bit-lookup machines. -/
theorem nlWordOracle_to_nlWitnessable {G : Word → Word} {lenFn : Nat → Nat}
    (O : NLWordOracle G) (hLen : ∀ x : Word, (G x).length = lenFn x.length) :
    NLWitnessable G lenFn := by
  let On := nlBitOracleNeg O.bitO
  let Mpos := nlBlockToMachine (3 + O.bitO.scratch) (max 1 (max O.lenO.minExp O.bitO.minExp)) 1 2 (O.bitO.build 3 0 1)
  let Mneg := nlBlockToMachine (3 + On.scratch) (max 1 (max O.lenO.minExp On.minExp)) 1 2 (On.build 3 0 1)
  have hVbPos : NLBlockValid (3 + O.bitO.scratch) 0 (O.bitO.build 3 0 1) :=
    nlBlockValid_mono (by omega) (Nat.le_refl 0) (O.bitO.valid 3 0 1 (by omega) (by omega))
  have hVbNeg : NLBlockValid (3 + On.scratch) 0 (On.build 3 0 1) :=
    nlBlockValid_mono (by omega) (Nat.le_refl 0) (On.valid 3 0 1 (by omega) (by omega))
  have hLenLt : ∀ expB, O.lenO.minExp ≤ expB → ∀ n, lenFn n < lsRegBound expB n := fun expB hE n => by
    have hbd := O.lenO.bound (List.replicate n false)
    rw [hLen, List.length_replicate] at hbd
    exact Nat.lt_of_lt_of_le hbd (lsRegBound_mono hE n)
  have hPosLt := hLenLt (max 1 (max O.lenO.minExp O.bitO.minExp)) (Nat.le_trans (le_max_left _ _) (le_max_right _ _))
  have hNegLt := hLenLt (max 1 (max O.lenO.minExp On.minExp)) (Nat.le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨hLen, Mpos, Mneg,
    nlBlockToMachine_wf (le_max_left _ _) (by omega) (by omega) hVbPos,
    nlBlockToMachine_wf (le_max_left _ _) (by omega) (by omega) hVbNeg,
    by dsimp [Mpos, nlBlockToMachine]; omega, by dsimp [Mneg, nlBlockToMachine]; omega,
    fun n => Nat.le_of_lt (hPosLt n), fun n => Nat.le_of_lt (hNegLt n), fun x i hi => ?_⟩
  constructor
  · exact nlBitOracle_acceptsFrom_iff O.bitO O.lenO.minExp x i (Nat.lt_trans hi (hPosLt x.length))
  · have h := nlBitOracle_acceptsFrom_iff On O.lenO.minExp x i (Nat.lt_trans hi (hNegLt x.length))
    rw [← h]; cases OracleCircuit.lookup (G x) i <;> simp

/-- Reading output bit `idxFn x` from an `NLWordOracle G` defines a language in `InNL`. -/
theorem nlWordOracle_lookup_inNL {G : Word → Word} {idxFn : Word → Nat}
    (OG : NLWordOracle G) (Oidx : LSNatOracle idxFn)
    {L : Word → Bool} (hL : ∀ x : Word, OracleCircuit.lookup (G x) (idxFn x) = L x) :
    InNL L := by
  let Obool : NLBoolRegOracle [] (fun x _ => OracleCircuit.lookup (G x) (idxFn x)) :=
    nlBoolRegMem (lsNatRegOfClosed [] Oidx) OG.bitO
  let r := 2 + Obool.scratch
  let k := max 1 Obool.minExp
  let blk := Obool.build 2 0
  let M := nlBlockToMachine r k 0 1 blk
  have hVb : NLBlockValid r 0 blk :=
    nlBlockValid_mono (by dsimp [r]; omega) (Nat.le_refl 0) (Obool.valid 2 0 (fun _ h => by cases h) (by omega))
  refine ⟨M, nlBlockToMachine_wf (le_max_left _ _) (by dsimp [r]; omega) (by dsimp [r]; omega) hVb, fun x => ?_⟩
  have hB0 : 0 < lsRegBound k x.length := lsRegBound_pos _ _
  have hvr0 : ValidRegs (lsRegBound k x.length) r (reg0Init 0) :=
    validRegs_reg0Init (by dsimp [r]; omega) hB0
  have hcfg0 : encodeCfg (lsRegBound k x.length) r 0 (reg0Init 0) = 0 :=
    encodeCfg_reg0Init (by dsimp [r]; omega) hB0
  rw [← hcfg0, nlBlockToMachine_acceptsFrom_iff (le_max_left _ _) (by dsimp [r]; omega)
    (by dsimp [r]; omega) (by omega) hVb x hvr0]
  have hBk : lsRegBound Obool.minExp x.length ≤ lsRegBound k x.length :=
    lsRegBound_mono (le_max_right _ _) x.length
  have hAt : NLBlockAt M.prog 0 blk := nlBlockAt_toMachine r k 0 1 blk
  have hEx : 0 + blk.length < M.prog.length := by
    dsimp [M, nlBlockToMachine]; simp
  constructor
  · intro hLx
    obtain ⟨steps, cOut, hSteps, hpcOut⟩ := Obool.complete 2 0 r (lsRegBound k x.length)
      x M.prog 0 (reg0Init 0) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (by omega) (by dsimp [r]; omega) hBk hvr0 hAt hEx
    obtain ⟨hOut, _⟩ := Obool.sound 2 0 r (lsRegBound k x.length)
      x M.prog 0 steps (reg0Init 0) cOut (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (by omega) (by dsimp [r]; omega) hBk hvr0 hAt hSteps hpcOut
    rw [hL x, hLx] at hOut
    rw [Nat.zero_add] at hSteps hpcOut
    exact ⟨steps, cOut, hSteps, hpcOut, hOut⟩
  · rintro ⟨steps, cOut, hSteps, hpcOut, hOut1⟩
    rw [← Nat.zero_add blk.length] at hSteps hpcOut
    obtain ⟨hOut, _⟩ := Obool.sound 2 0 r (lsRegBound k x.length)
      x M.prog 0 steps (reg0Init 0) cOut (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (by omega) (by dsimp [r]; omega) hBk hvr0 hAt hSteps hpcOut
    rw [hOut1, hL x] at hOut
    cases hLb : L x
    · simp [hLb] at hOut
    · rfl

/-- **`VNL` Witnessing Theorem:** Every `SOWitCN .vnl` witness DAG is witnessable in `NL`. -/
theorem vnl_witnessing_in_NL (w : SOWitCN .vnl) :
    NLWitnessable (fun x => w.eval (fun _ => 0) (singleStr x))
      (closedNumTermLenFn w.lenTerm) := by
  have Ow := NLWordOracle.eq_fun (by funext x; rfl) (compileSOWitNL [] w)
  exact nlWordOracle_to_nlWitnessable Ow fun x => by
    rw [SOWitCN.eval_length, NumTerm.eval, singleStr_len]; rfl

/-- **`VNL → NL` Soundness Theorem:** Every language `Σ^B_1`-provably defined in `VNL` lies in `InNL`. -/
theorem vnl_defines_to_inNL {L : Word → Bool} (hdef : ProvablyDefinesLangCN .vnl L) : InNL L := by
  obtain ⟨lenTerm, outTerm, φ, _, _, _, _, ⟨π⟩, hcorr⟩ := hdef
  obtain ⟨W, hW⟩ := extractSOWitnessCN π
  rcases W with ⟨⟨w, hwlen⟩, _⟩
  have hsatW : ∀ x : Word,
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (w.eval (fun _ => 0) (singleStr x))) φ =
        true := fun x => by
    have hsat := hW (fun _ => 0) (singleStr x) (fun _ h => by cases h) (fun _ h => by cases h)
    dsimp only [satSOWitListCN] at hsat
    exact hsat.resolve_right False.elim
  have hL : ∀ x : Word,
      OracleCircuit.lookup (w.eval (fun _ => 0) (singleStr x))
        (outTerm.eval (fun _ => 0) (singleStr x)) = L x := fun x =>
    hcorr x (w.eval (fun _ => 0) (singleStr x))
      (by rw [SOWitCN.eval_length, hwlen]) (hsatW x)
  have Ow := NLWordOracle.eq_fun (by funext x; rfl) (compileSOWitNL [] w)
  have Oout := LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_nlStrEnvOf (sEnv := [])])
    (compileNumTermLSClosed (nlLenEnvOf []) outTerm)
  exact nlWordOracle_lookup_inNL Ow Oout hL

/-! ## Section 2: `VNC² → NC²` Witnessing Compiler & Soundness (`vnc2_defines_to_inNC2Circuit`) -/

private theorem one_le_pow_add_two (n k : Nat) : 1 ≤ (n + 2) ^ k :=
  Nat.one_le_pow k (n + 2) (by omega)

private theorem nat_le_two_pow_self : ∀ a : Nat, a ≤ 2 ^ a
  | 0 => by decide
  | a + 1 => by
      have := nat_le_two_pow_self a; have := Nat.one_le_pow a 2 (by decide)
      rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem poly_absorb_const (A k n : Nat) : A * (n + 2) ^ k ≤ (n + 2) ^ (A + k) := by
  have h1 : A ≤ 2 ^ A := nat_le_two_pow_self A
  have h2 : 2 ^ A ≤ (n + 2) ^ A := Nat.pow_le_pow_left (by omega) A
  calc
    A * (n + 2) ^ k ≤ (n + 2) ^ A * (n + 2) ^ k := Nat.mul_le_mul_right _ (Nat.le_trans h1 h2)
    _ = (n + 2) ^ (A + k) := (Nat.pow_add (n + 2) A k).symm

private theorem log2_add_const_le_mul_log2 (E c n : Nat) :
    E * (Nat.log2 (n + 2) + 2) + c ≤ (3 * E + c) * Nat.log2 (n + 2) := by
  have hL := one_le_log2_add_two n
  have hc : c ≤ c * Nat.log2 (n + 2) := Nat.le_mul_of_pos_right c hL
  have h2E : 2 * E ≤ 2 * E * Nat.log2 (n + 2) := Nat.le_mul_of_pos_right (2 * E) hL
  rw [Nat.mul_add]
  nlinarith

/-- Initial `NC²` gate table for input length `n` containing `const false` (`0`), `const true` (`1`),
and `n` primary input wires (`2 .. n + 1`). -/
def nc2InitGates : Nat → List NC2Gate
  | 0 => [.const false, .const true]
  | m + 1 => nc2InitGates m ++ [.input m]

private theorem nc2InitGates_length : ∀ m : Nat, (nc2InitGates m).length = 2 + m
  | 0 => rfl
  | m + 1 => by simp only [nc2InitGates, List.length_append, List.length_singleton, nc2InitGates_length m]; omega

private theorem nc2InitGates_valid (n : Nat) : ∀ m ≤ n, nc2GatesValid n (nc2InitGates m)
  | 0, _ => fun i => by
      have hi : i.val < 2 := by simpa [nc2InitGates] using i.isLt
      rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
      · simp [nc2InitGates, h0, NC2Gate.valid]
      · simp [nc2InitGates, h1, NC2Gate.valid]
  | m + 1, hm =>
      nc2GatesValid_append_singleton (nc2InitGates_valid n m (Nat.le_of_succ_le hm))
        (by simp [NC2Gate.valid, Nat.lt_of_succ_le hm])

private theorem nc2InitGates_depth : ∀ m : Nat, nc2DepthBound 0 (nc2InitGates m)
  | 0 => fun w hw => by
      have hw2 : w < 2 := by simpa [nc2InitGates] using hw
      rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;>
        simp [nc2InitGates, nc2Depths, nc2DepthsAux, nc2GateDepth]
  | m + 1 =>
      nc2DepthBound_append_singleton (Nat.le_refl 0) (nc2InitGates_depth m)
        (by simp [nc2GateDepth])

private theorem nc2InitGates_lookup (x : Word) :
    ∀ m i : Nat, i < 2 + m →
      OracleCircuit.lookup (nc2EvalGates x (nc2InitGates m) []) i =
        (if i = 0 then false else if i = 1 then true else OracleCircuit.lookup x (i - 2))
  | 0, i, hi => by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
  | m + 1, i, hi => by
      rcases Decidable.em (i < 2 + m) with hlt | hge
      · rw [nc2InitGates, nc2EvalGates_lookup_mono x _ _ (by rw [nc2InitGates_length]; exact hlt)]
        exact nc2InitGates_lookup x m i hlt
      · have hiEq : i = 2 + m := by omega
        subst hiEq
        have hres : OracleCircuit.lookup (nc2EvalGates x (nc2InitGates m ++ [.input m]) []) (2 + m) =
            OracleCircuit.lookup x m := by rw [← nc2InitGates_length m, nc2EvalGates_lookup_last]; rfl
        dsimp only [nc2InitGates]; rw [hres]; simp [show 2 + m ≠ 1 by omega]

/-- Looks up the materialized circuit wires for string variable `U` under environment `sWires`,
defaulting to the input wires `2 .. n + 1` for `U = 0` when `U` is unbound. -/
def nc2LookupSWires (sWires : List (Nat × List Nat)) (n U : Nat) : List Nat :=
  match natListLookup sWires U with
  | some ws => ws
  | none => if U = 0 then (List.range n).map (· + 2) else []

private theorem nc2LookupSWires_cons (sWires : List (Nat × List Nat)) (Z : Nat)
    (ws : List Nat) (n U : Nat) :
    nc2LookupSWires ((Z, ws) :: sWires) n U = if U = Z then ws else nc2LookupSWires sWires n U := by
  dsimp only [nc2LookupSWires, natListLookup]
  by_cases hU : U = Z
  · subst hU; simp
  · have hZU : Z ≠ U := fun h => hU h.symm
    simp [hU, hZU]

/-- Static length profile defaulting to `singleLen n` outside `lenFns`. -/
def nc2LenEnvOf (lenFns : List (Nat × (Nat → Nat))) (n U : Nat) : Nat :=
  match natListLookup lenFns U with
  | some f => f n
  | none => singleLen n U

private theorem nc2LenEnvOf_cons (lenFns : List (Nat × (Nat → Nat))) (Z : Nat)
    (f : Nat → Nat) (n U : Nat) :
    nc2LenEnvOf ((Z, f) :: lenFns) n U = if U = Z then f n else nc2LenEnvOf lenFns n U := by
  dsimp only [nc2LenEnvOf, natListLookup]
  by_cases hU : U = Z
  · subst hU; simp
  · have hZU : Z ≠ U := fun h => hU h.symm
    simp [hU, hZU]

/-- Static wire validity invariant for a compiled `NC²` circuit environment: wires `0` (`false`)
and `1` (`true`) exist at depth `≤ D₀`, and every bound string variable has a wire list matching
`lenEnv U` at depth `≤ D₀`. -/
def nc2StaticEnvInv (n D₀ : Nat) (gs : List NC2Gate) (sWires : List (Nat × List Nat))
    (lenEnv : Nat → Nat) : Prop :=
  2 ≤ gs.length ∧ (nc2Depths gs).getD 0 0 ≤ D₀ ∧ (nc2Depths gs).getD 1 0 ≤ D₀ ∧
    ∀ U : Nat, (nc2LookupSWires sWires n U).length = lenEnv U ∧
      nc2WireListInv D₀ gs (nc2LookupSWires sWires n U)

private theorem nc2StaticEnvInv_append {n D₀ D' : Nat} (hD : D₀ ≤ D')
    {gs sfx : List NC2Gate} {sWires : List (Nat × List Nat)} {lenEnv : Nat → Nat}
    (h : nc2StaticEnvInv n D₀ gs sWires lenEnv) :
    nc2StaticEnvInv n D' (gs ++ sfx) sWires lenEnv := by
  rcases h with ⟨h2, hd0, hd1, hU⟩
  refine ⟨by simp; omega, ?_, ?_, fun U => ⟨(hU U).1, nc2WireListInv_mono hD (nc2WireListInv_append (hU U).2)⟩⟩
  · rw [nc2Depths_getD_mono gs sfx (by omega)]; exact Nat.le_trans hd0 hD
  · rw [nc2Depths_getD_mono gs sfx (by omega)]; exact Nat.le_trans hd1 hD

private theorem nc2StaticEnvInv_cons {n D₀ : Nat} {gs : List NC2Gate} {sWires : List (Nat × List Nat)}
    {lenEnv : Nat → Nat} (Z : Nat) (ws : List Nat) (f : Nat)
    (h : nc2StaticEnvInv n D₀ gs sWires lenEnv) (hlen : ws.length = f)
    (hinv : nc2WireListInv D₀ gs ws) :
    nc2StaticEnvInv n D₀ gs ((Z, ws) :: sWires) (fun U => if U = Z then f else lenEnv U) := by
  rcases h with ⟨h2, hd0, hd1, hU⟩
  refine ⟨h2, hd0, hd1, fun U => ?_⟩
  rw [nc2LookupSWires_cons]
  by_cases hUZ : U = Z
  · simp [hUZ, hlen, hinv]
  · simp [hUZ, hU U]

/-- Semantic agreement invariant between `nc2EvalGates x gs []` and concrete string assignment `σ`. -/
def nc2SemEnvOk (n : Nat) (gs : List NC2Gate) (sWires : List (Nat × List Nat))
    (x : Word) (σ : Nat → Word) : Prop :=
  OracleCircuit.lookup (nc2EvalGates x gs []) 0 = false ∧
  OracleCircuit.lookup (nc2EvalGates x gs []) 1 = true ∧
  ∀ U m : Nat, m < (σ U).length →
    OracleCircuit.lookup (nc2EvalGates x gs []) ((nc2LookupSWires sWires n U).getD m 0) =
      OracleCircuit.lookup (σ U) m

private theorem nc2SemEnvOk_append {n D₀ : Nat} {gs sfx : List NC2Gate}
    {sWires : List (Nat × List Nat)} {lenEnv : Nat → Nat} {x : Word} {σ : Nat → Word}
    (hst : nc2StaticEnvInv n D₀ gs sWires lenEnv) (hsem : nc2SemEnvOk n gs sWires x σ)
    (hσ : ∀ U, (σ U).length = lenEnv U) :
    nc2SemEnvOk n (gs ++ sfx) sWires x σ := by
  rcases hst with ⟨h2, _, _, hU⟩
  rcases hsem with ⟨h0, h1, hm⟩
  refine ⟨?_, ?_, fun U m hmlt => ?_⟩
  · rw [nc2EvalGates_lookup_mono x gs sfx (by omega), h0]
  · rw [nc2EvalGates_lookup_mono x gs sfx (by omega), h1]
  · have hm' : m < (nc2LookupSWires sWires n U).length := by rw [(hU U).1, ← hσ U]; exact hmlt
    have hwireLt : (nc2LookupSWires sWires n U).getD m 0 < gs.length := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
      exact ((hU U).2 _ (List.getElem_mem hm')).1
    rw [nc2EvalGates_lookup_mono x gs sfx hwireLt, hm U m hmlt]

private theorem nc2SemEnvOk_cons {n : Nat} {gs : List NC2Gate} {sWires : List (Nat × List Nat)}
    {x : Word} {σ : Nat → Word} (Z : Nat) (ws : List Nat) (w : Word)
    (hsem : nc2SemEnvOk n gs sWires x σ) (_hlen : ws.length = w.length)
    (heq : ws.map (OracleCircuit.lookup (nc2EvalGates x gs [])) = w) :
    nc2SemEnvOk n gs ((Z, ws) :: sWires) x (updateEnv σ Z w) := by
  rcases hsem with ⟨h0, h1, hm⟩
  refine ⟨h0, h1, fun U m hmlt => ?_⟩
  rw [nc2LookupSWires_cons]
  by_cases hUZ : U = Z
  · subst hUZ
    simp only [↓reduceIte, updateEnv_same] at hmlt ⊢
    exact nc2Lookup_wire_getD (dflt := 0) heq hmlt
  · simp only [hUZ, ↓reduceIte, updateEnv_ne σ w hUZ] at hmlt ⊢
    exact hm U m hmlt

private theorem nc2EnvInit (n : Nat) (x : Word) (hx : x.length = n) :
    nc2StaticEnvInv n 0 (nc2InitGates n) [] (singleLen n) ∧
      nc2SemEnvOk n (nc2InitGates n) [] x (singleStr x) := by
  have hlen : (nc2InitGates n).length = 2 + n := nc2InitGates_length n
  have hd : nc2DepthBound 0 (nc2InitGates n) := nc2InitGates_depth n
  refine ⟨⟨by omega, hd 0 (by omega), hd 1 (by omega), fun U => ?_⟩,
    ⟨by rw [nc2InitGates_lookup x n 0 (by omega)]; rfl,
     by rw [nc2InitGates_lookup x n 1 (by omega)]; rfl, fun U m hm => ?_⟩⟩
  · by_cases hU : U = 0
    · subst hU; refine ⟨by simp [nc2LookupSWires, singleLen, natListLookup], fun w hw => ?_⟩
      dsimp only [nc2LookupSWires, natListLookup] at hw
      simp only [↓reduceIte, List.mem_map, List.mem_range] at hw
      rcases hw with ⟨k, hk, rfl⟩; exact ⟨by omega, hd (k + 2) (by omega)⟩
    · refine ⟨by simp [nc2LookupSWires, singleLen, natListLookup, hU], fun w hw => ?_⟩
      dsimp only [nc2LookupSWires, natListLookup] at hw; simp [hU] at hw
  · by_cases hU : U = 0
    · subst hU; dsimp only [singleStr] at hm ⊢; simp only [↓reduceIte] at hm ⊢
      have hm' : m < n := hx ▸ hm
      have hwire : (nc2LookupSWires [] n 0).getD m 0 = m + 2 := by
        simp only [nc2LookupSWires, natListLookup, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hm'),
          Option.getD_some, List.getElem_map, List.getElem_range]
      rw [hwire, nc2InitGates_lookup x n (m + 2) (by omega)]; simp [show m + 2 ≠ 1 by omega]
    · simp [singleStr, hU] at hm

/-- Static logarithmic depth multiplier for `compileSigmaB0NC2`. -/
def sigmaB0DepthCoeff (E : Nat) : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 0
  | .neg φ => sigmaB0DepthCoeff E φ
  | .and φ ψ | .or φ ψ => sigmaB0DepthCoeff E φ + sigmaB0DepthCoeff E ψ + 1
  | .bAll _ b φ | .bEx _ b φ => sigmaB0DepthCoeff (E * b.polyExp) φ + (3 * (E * b.polyExp) + 2)

/-- Static polynomial constant coefficient for gate count of `compileSigmaB0NC2`. -/
def sigmaB0SizeA (E : Nat) : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 0
  | .neg φ => sigmaB0SizeA E φ + 1
  | .and φ ψ | .or φ ψ => sigmaB0SizeA E φ + sigmaB0SizeA E ψ + 1
  | .bAll _ b φ | .bEx _ b φ => sigmaB0SizeA (E * b.polyExp) φ + 1

/-- Static polynomial degree for gate count of `compileSigmaB0NC2`. -/
def sigmaB0SizeK (E : Nat) : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 0
  | .neg φ => sigmaB0SizeK E φ
  | .and φ ψ | .or φ ψ => max (sigmaB0SizeK E φ) (sigmaB0SizeK E ψ)
  | .bAll _ b φ | .bEx _ b φ => E * b.polyExp + sigmaB0SizeK (E * b.polyExp) φ

/-- Compiles a bounded `SigmaB0Form` into fan-in-2 `NC²` gates relative to input length `n`,
precomputed string-length map `lenEnv`, pre-materialized wire tables `sWires`, and number
assignment `ρ`. -/
def compileSigmaB0NC2 (n : Nat) (lenEnv : Nat → Nat) (sWires : List (Nat × List Nat)) :
    (ρ : Nat → Nat) → SigmaB0Form → List NC2Gate → List NC2Gate × Nat
  | ρ, .eq t₁ t₂, gs =>
      (gs, if t₁.evalLen ρ lenEnv = t₂.evalLen ρ lenEnv then 1 else 0)
  | ρ, .le t₁ t₂, gs =>
      (gs, if t₁.evalLen ρ lenEnv ≤ t₂.evalLen ρ lenEnv then 1 else 0)
  | ρ, .lt t₁ t₂, gs =>
      (gs, if t₁.evalLen ρ lenEnv < t₂.evalLen ρ lenEnv then 1 else 0)
  | ρ, .mem t X, gs =>
      let idx := t.evalLen ρ lenEnv
      (gs, if idx < lenEnv X then (nc2LookupSWires sWires n X).getD idx 0 else 0)
  | _, .const b, gs =>
      (gs, if b then 1 else 0)
  | ρ, .neg φ, gs =>
      let p := compileSigmaB0NC2 n lenEnv sWires ρ φ gs
      nc2Push p.1 (.notGate p.2)
  | ρ, .and φ ψ, gs =>
      let p1 := compileSigmaB0NC2 n lenEnv sWires ρ φ gs
      let p2 := compileSigmaB0NC2 n lenEnv sWires ρ ψ p1.1
      nc2Push p2.1 (.andGate p1.2 p2.2)
  | ρ, .or φ ψ, gs =>
      let p1 := compileSigmaB0NC2 n lenEnv sWires ρ φ gs
      let p2 := compileSigmaB0NC2 n lenEnv sWires ρ ψ p1.1
      nc2Push p2.1 (.orGate p1.2 p2.2)
  | ρ, .bAll z b φ, gs =>
      let bVal := b.evalLen ρ lenEnv
      let pMap := nc2MapAccum (fun i gsCur => compileSigmaB0NC2 n lenEnv sWires (updateEnv ρ z i) φ gsCur)
        (List.range bVal) gs
      nc2ReduceTree false pMap.1 pMap.2
  | ρ, .bEx z b φ, gs =>
      let bVal := b.evalLen ρ lenEnv
      let pMap := nc2MapAccum (fun i gsCur => compileSigmaB0NC2 n lenEnv sWires (updateEnv ρ z i) φ gsCur)
        (List.range bVal) gs
      nc2ReduceTree true pMap.1 pMap.2

private theorem nc2SigmaCmp_spec {n D₀ Dgs : Nat} {gs : List NC2Gate}
    {x : Word} (h2 : 2 ≤ gs.length) (hd0 : (nc2Depths gs).getD 0 0 ≤ D₀)
    (hd1 : (nc2Depths gs).getD 1 0 ≤ D₀) (h0 : OracleCircuit.lookup (nc2EvalGates x gs []) 0 = false)
    (h1 : OracleCircuit.lookup (nc2EvalGates x gs []) 1 = true)
    (hv : nc2GatesValid n gs) (hd : nc2DepthBound Dgs gs) (cond : Bool) :
    ∃ sfx, gs = gs ++ sfx ∧ sfx.length ≤ 0 * (n + 2) ^ 0 ∧
      (if cond then 1 else 0) < gs.length ∧
      (nc2Depths gs).getD (if cond then 1 else 0) 0 ≤ D₀ + 0 * Nat.log2 (n + 2) ∧
      nc2GatesValid n gs ∧ nc2DepthBound (max Dgs (D₀ + 0 * Nat.log2 (n + 2))) gs ∧
      OracleCircuit.lookup (nc2EvalGates x gs []) (if cond then 1 else 0) = cond := by
  cases cond <;> refine ⟨[], by simp, by simp, by simp; omega, ?_, hv, nc2DepthBound_mono (le_max_left _ _) hd, ?_⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]; exact hd0
  · simp [h0]
  · simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]; exact hd1
  · simp [h1]

private theorem nc2SigmaBin_spec (isOr : Bool) (n E D₀ Dgs : Nat) (hE : 1 ≤ E) (hD : D₀ ≤ Dgs)
    (lenEnv : Nat → Nat) (sWires : List (Nat × List Nat)) (φ ψ : SigmaB0Form)
    (ρ : Nat → Nat) (gs : List NC2Gate) (x : Word) (σ : Nat → Word)
    (hLenBd : ∀ X, lenEnv X ≤ (n + 2) ^ E) (hρ : ∀ v, ρ v ≤ (n + 2) ^ E)
    (hσ : ∀ U, (σ U).length = lenEnv U) (hv : nc2GatesValid n gs) (hd : nc2DepthBound Dgs gs)
    (hst : nc2StaticEnvInv n D₀ gs sWires lenEnv) (hsem : nc2SemEnvOk n gs sWires x σ)
    (hφ : ∀ (E₁ D₁ Dgs₁ : Nat), 1 ≤ E₁ → D₁ ≤ Dgs₁ → ∀ (ρ₁ : Nat → Nat) (gs₁ : List NC2Gate)
        (x₁ : Word) (σ₁ : Nat → Word), (∀ X, lenEnv X ≤ (n + 2) ^ E₁) → (∀ v, ρ₁ v ≤ (n + 2) ^ E₁) →
        (∀ U, (σ₁ U).length = lenEnv U) → nc2GatesValid n gs₁ → nc2DepthBound Dgs₁ gs₁ →
        nc2StaticEnvInv n D₁ gs₁ sWires lenEnv → nc2SemEnvOk n gs₁ sWires x₁ σ₁ →
        let Dnew := D₁ + sigmaB0DepthCoeff E₁ φ * Nat.log2 (n + 2)
        let res := compileSigmaB0NC2 n lenEnv sWires ρ₁ φ gs₁
        ∃ sfx, res.1 = gs₁ ++ sfx ∧ sfx.length ≤ sigmaB0SizeA E₁ φ * (n + 2) ^ sigmaB0SizeK E₁ φ ∧
          res.2 < res.1.length ∧ (nc2Depths res.1).getD res.2 0 ≤ Dnew ∧
          nc2GatesValid n res.1 ∧ nc2DepthBound (max Dgs₁ Dnew) res.1 ∧
          OracleCircuit.lookup (nc2EvalGates x₁ res.1 []) res.2 = satSigmaB0 ρ₁ σ₁ φ)
    (hψ : ∀ (E₁ D₁ Dgs₁ : Nat), 1 ≤ E₁ → D₁ ≤ Dgs₁ → ∀ (ρ₁ : Nat → Nat) (gs₁ : List NC2Gate)
        (x₁ : Word) (σ₁ : Nat → Word), (∀ X, lenEnv X ≤ (n + 2) ^ E₁) → (∀ v, ρ₁ v ≤ (n + 2) ^ E₁) →
        (∀ U, (σ₁ U).length = lenEnv U) → nc2GatesValid n gs₁ → nc2DepthBound Dgs₁ gs₁ →
        nc2StaticEnvInv n D₁ gs₁ sWires lenEnv → nc2SemEnvOk n gs₁ sWires x₁ σ₁ →
        let Dnew := D₁ + sigmaB0DepthCoeff E₁ ψ * Nat.log2 (n + 2)
        let res := compileSigmaB0NC2 n lenEnv sWires ρ₁ ψ gs₁
        ∃ sfx, res.1 = gs₁ ++ sfx ∧ sfx.length ≤ sigmaB0SizeA E₁ ψ * (n + 2) ^ sigmaB0SizeK E₁ ψ ∧
          res.2 < res.1.length ∧ (nc2Depths res.1).getD res.2 0 ≤ Dnew ∧
          nc2GatesValid n res.1 ∧ nc2DepthBound (max Dgs₁ Dnew) res.1 ∧
          OracleCircuit.lookup (nc2EvalGates x₁ res.1 []) res.2 = satSigmaB0 ρ₁ σ₁ ψ) :
    let comb := if isOr then SigmaB0Form.or φ ψ else SigmaB0Form.and φ ψ
    let Dnew := D₀ + sigmaB0DepthCoeff E comb * Nat.log2 (n + 2)
    let res := compileSigmaB0NC2 n lenEnv sWires ρ comb gs
    ∃ sfx, res.1 = gs ++ sfx ∧ sfx.length ≤ sigmaB0SizeA E comb * (n + 2) ^ sigmaB0SizeK E comb ∧
      res.2 < res.1.length ∧ (nc2Depths res.1).getD res.2 0 ≤ Dnew ∧
      nc2GatesValid n res.1 ∧ nc2DepthBound (max Dgs Dnew) res.1 ∧
      OracleCircuit.lookup (nc2EvalGates x res.1 []) res.2 = satSigmaB0 ρ σ comb := by
  obtain ⟨sfx1, hgs1, hlen1, hw1, hd1, hv1, hdb1, hev1⟩ :=
    hφ E D₀ Dgs hE hD ρ gs x σ hLenBd hρ hσ hv hd hst hsem
  let p1 := compileSigmaB0NC2 n lenEnv sWires ρ φ gs
  let D1 := D₀ + sigmaB0DepthCoeff E φ * Nat.log2 (n + 2)
  let Dgs1 := max Dgs D1
  have hst1 := nc2StaticEnvInv_append (Nat.le_refl D₀) (sfx := sfx1) hst
  have hsem1 := nc2SemEnvOk_append hst hsem hσ (sfx := sfx1)
  rw [← hgs1] at hst1 hsem1
  obtain ⟨sfx2, hgs2, hlen2, hw2, hd2, hv2, hdb2, hev2⟩ :=
    hψ E D₀ Dgs1 hE (Nat.le_trans hD (le_max_left _ _)) ρ p1.1 x σ hLenBd hρ hσ hv1 hdb1 hst1 hsem1
  let p2 := compileSigmaB0NC2 n lenEnv sWires ρ ψ p1.1
  let cAll := sigmaB0DepthCoeff E φ + sigmaB0DepthCoeff E ψ + 1
  let Dall := D₀ + cAll * Nat.log2 (n + 2)
  have hw1' : p1.2 < p2.1.length := by
    dsimp only [p1, p2]; rw [hgs2, List.length_append]; exact Nat.lt_of_lt_of_le hw1 (Nat.le_add_right _ _)
  have hd1' : (nc2Depths p2.1).getD p1.2 0 ≤ D1 := by
    dsimp only [p1, p2]; rw [hgs2, nc2Depths_getD_mono p1.1 sfx2 hw1]; exact hd1
  have hd2' : (nc2Depths p2.1).getD p2.2 0 ≤ D₀ + sigmaB0DepthCoeff E ψ * Nat.log2 (n + 2) := hd2
  have hL1 : 1 ≤ Nat.log2 (n + 2) := one_le_log2_add_two n
  have hD1le : D1 + 1 ≤ Dall := by
    dsimp only [D1, Dall, cAll]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have hD2le : D₀ + sigmaB0DepthCoeff E ψ * Nat.log2 (n + 2) + 1 ≤ Dall := by
    dsimp only [Dall, cAll]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  let gate := if isOr then NC2Gate.orGate p1.2 p2.2 else NC2Gate.andGate p1.2 p2.2
  have hgV : gate.valid n p2.1.length = true := by
    cases isOr <;> simp only [gate, ↓reduceIte, Bool.false_eq_true, NC2Gate.valid, decide_eq_true_eq] <;>
      exact ⟨hw1', hw2⟩
  have hgD : nc2GateDepth (nc2Depths p2.1) gate ≤ Dall := by
    cases isOr <;> simp only [gate, ↓reduceIte, Bool.false_eq_true, nc2GateDepth] <;> omega
  have hDgs2le : max Dgs1 (D₀ + sigmaB0DepthCoeff E ψ * Nat.log2 (n + 2)) ≤ max Dgs Dall :=
    max_le (max_le (le_max_left _ _) (le_trans (by omega : D1 ≤ Dall) (le_max_right _ _)))
      (le_trans (by omega : D₀ + sigmaB0DepthCoeff E ψ * Nat.log2 (n + 2) ≤ Dall) (le_max_right _ _))
  obtain ⟨hpEq, hpIdx, hpLt, hpD, hpV, hpDb⟩ :=
    nc2Push_spec n Dall (max Dgs1 (D₀ + sigmaB0DepthCoeff E ψ * Nat.log2 (n + 2))) p2.1 gate hv2 hdb2 hgV hgD
  let kAll := max (sigmaB0SizeK E φ) (sigmaB0SizeK E ψ)
  have hLenTot : (sfx1 ++ sfx2 ++ [gate]).length ≤ (sigmaB0SizeA E φ + sigmaB0SizeA E ψ + 1) * (n + 2) ^ kAll := by
    have h1' := Nat.le_trans hlen1
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left (sigmaB0SizeK E φ) (sigmaB0SizeK E ψ))))
    have h2' := Nat.le_trans hlen2
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right (sigmaB0SizeK E φ) (sigmaB0SizeK E ψ))))
    have h1k := one_le_pow_add_two n kAll
    simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add h1' h2') h1k
  cases isOr <;>
  · simp only [Bool.false_eq_true, ↓reduceIte] at gate hpEq hLenTot ⊢
    dsimp only [compileSigmaB0NC2, sigmaB0DepthCoeff, sigmaB0SizeA, sigmaB0SizeK, satSigmaB0]
    refine ⟨sfx1 ++ sfx2 ++ [gate], ?_, hLenTot, hpLt, hpD, hpV,
      nc2DepthBound_mono (max_le hDgs2le (le_max_right _ _)) hpDb, ?_⟩
    · dsimp only [p1, p2, gate] at hpEq ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hpEq ⊢
      rw [hpEq, hgs2, hgs1]; simp [List.append_assoc]
    · dsimp only [p1, p2, gate] at hpEq hpIdx ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hpEq hpIdx ⊢
      rw [hpEq, hpIdx, nc2EvalGates_lookup_last]; dsimp only [NC2Gate.eval]
      rw [hgs2, nc2EvalGates_lookup_mono x p1.1 sfx2 hw1, hev1, ← hgs2, hev2]

private theorem nc2SigmaQuant_spec (isAll : Bool) (n E D₀ Dgs : Nat) (hE : 1 ≤ E) (hD : D₀ ≤ Dgs)
    (lenEnv : Nat → Nat) (sWires : List (Nat × List Nat)) (z : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (ρ : Nat → Nat) (gs : List NC2Gate) (x : Word) (σ : Nat → Word)
    (hLenBd : ∀ X, lenEnv X ≤ (n + 2) ^ E) (hρ : ∀ v, ρ v ≤ (n + 2) ^ E)
    (hσ : ∀ U, (σ U).length = lenEnv U) (hv : nc2GatesValid n gs) (hd : nc2DepthBound Dgs gs)
    (hst : nc2StaticEnvInv n D₀ gs sWires lenEnv) (hsem : nc2SemEnvOk n gs sWires x σ)
    (ih : ∀ (E₁ D₁ Dgs₁ : Nat), 1 ≤ E₁ → D₁ ≤ Dgs₁ → ∀ (ρ₁ : Nat → Nat) (gs₁ : List NC2Gate)
        (x₁ : Word) (σ₁ : Nat → Word), (∀ X, lenEnv X ≤ (n + 2) ^ E₁) → (∀ v, ρ₁ v ≤ (n + 2) ^ E₁) →
        (∀ U, (σ₁ U).length = lenEnv U) → nc2GatesValid n gs₁ → nc2DepthBound Dgs₁ gs₁ →
        nc2StaticEnvInv n D₁ gs₁ sWires lenEnv → nc2SemEnvOk n gs₁ sWires x₁ σ₁ →
        let Dnew := D₁ + sigmaB0DepthCoeff E₁ φ * Nat.log2 (n + 2)
        let res := compileSigmaB0NC2 n lenEnv sWires ρ₁ φ gs₁
        ∃ sfx, res.1 = gs₁ ++ sfx ∧ sfx.length ≤ sigmaB0SizeA E₁ φ * (n + 2) ^ sigmaB0SizeK E₁ φ ∧
          res.2 < res.1.length ∧ (nc2Depths res.1).getD res.2 0 ≤ Dnew ∧
          nc2GatesValid n res.1 ∧ nc2DepthBound (max Dgs₁ Dnew) res.1 ∧
          OracleCircuit.lookup (nc2EvalGates x₁ res.1 []) res.2 = satSigmaB0 ρ₁ σ₁ φ) :
    let qForm := if isAll then SigmaB0Form.bAll z b φ else SigmaB0Form.bEx z b φ
    let Dnew := D₀ + sigmaB0DepthCoeff E qForm * Nat.log2 (n + 2)
    let res := compileSigmaB0NC2 n lenEnv sWires ρ qForm gs
    ∃ sfx, res.1 = gs ++ sfx ∧ sfx.length ≤ sigmaB0SizeA E qForm * (n + 2) ^ sigmaB0SizeK E qForm ∧
      res.2 < res.1.length ∧ (nc2Depths res.1).getD res.2 0 ≤ Dnew ∧
      nc2GatesValid n res.1 ∧ nc2DepthBound (max Dgs Dnew) res.1 ∧
      OracleCircuit.lookup (nc2EvalGates x res.1 []) res.2 = satSigmaB0 ρ σ qForm := by
  let E' := E * b.polyExp
  have hE' : 1 ≤ E' := Nat.mul_pos hE b.polyExp_pos
  have hEE' : E ≤ E' := Nat.le_mul_of_pos_right E b.polyExp_pos
  have hLenBd' : ∀ X, lenEnv X ≤ (n + 2) ^ E' := fun X =>
    Nat.le_trans (hLenBd X) (Nat.pow_le_pow_right (by omega) hEE')
  have hρ' : ∀ v, ρ v ≤ (n + 2) ^ E' := fun v =>
    Nat.le_trans (hρ v) (Nat.pow_le_pow_right (by omega) hEE')
  let bVal := b.evalLen ρ lenEnv
  have hbBd : bVal ≤ (n + 2) ^ E' := by
    have hp := NumTerm.evalLen_le_pow ((n + 2) ^ E)
      (Nat.le_trans (by omega : 2 ≤ n + 2) (Nat.le_self_pow (by omega) _)) ρ lenEnv hρ hLenBd b
    simpa only [E', ← Nat.pow_mul] using hp
  let Dnew := D₀ + sigmaB0DepthCoeff E' φ * Nat.log2 (n + 2)
  let gStep := sigmaB0SizeA E' φ * (n + 2) ^ sigmaB0SizeK E' φ
  have hMap := nc2MapAccum_spec n Dgs Dnew gStep x
    (fun i gsCur => compileSigmaB0NC2 n lenEnv sWires (updateEnv ρ z i) φ gsCur)
    (fun i => satSigmaB0 (updateEnv ρ z i) σ φ)
    (List.range bVal) gs hv hd (fun i gsCur Dcur hi hDc hvC hdC ⟨sfx0, hsfx0⟩ => by
      have hiLt : i < bVal := List.mem_range.mp hi
      have hρi : ∀ v, updateEnv ρ z i v ≤ (n + 2) ^ E' := fun v => by
        by_cases hvz : v = z
        · subst hvz; rw [updateEnv_same]; exact Nat.le_trans (Nat.le_of_lt hiLt) hbBd
        · rw [updateEnv_ne ρ i hvz]; exact hρ' v
      have hstC : nc2StaticEnvInv n D₀ gsCur sWires lenEnv := by
        rw [hsfx0]; exact nc2StaticEnvInv_append (Nat.le_refl D₀) hst
      have hsemC : nc2SemEnvOk n gsCur sWires x σ := by
        rw [hsfx0]; exact nc2SemEnvOk_append hst hsem hσ
      exact ih E' D₀ Dcur hE' (Nat.le_trans hD hDc) (updateEnv ρ z i) gsCur x σ hLenBd' hρi hσ hvC hdC hstC hsemC)
  rcases hMap with ⟨sfx1, hgs1, hlen1, hv1, hd1, hInv1, hev1⟩
  let pMap := nc2MapAccum (fun i gsCur => compileSigmaB0NC2 n lenEnv sWires (updateEnv ρ z i) φ gsCur)
    (List.range bVal) gs
  have hpmLen : pMap.2.length = bVal := by
    have hl := congrArg List.length hev1; simpa only [List.length_map, List.length_range] using hl
  obtain ⟨sfx2, hgs2, hlen2, hw2, hd2, hv2, hdB2, hev2⟩ :=
    nc2ReduceTree_spec (!isAll) n Dnew (max Dgs Dnew) (le_max_right _ _) pMap.1 pMap.2 hv1 hd1 hInv1 x
  rw [hpmLen] at hd2 hdB2 hlen2
  have hm1b : max 1 bVal ≤ (n + 2) ^ E' := max_le (one_le_pow_add_two n E') hbBd
  have hlogB : Nat.log2 (max 1 bVal) + 1 ≤ (3 * E' + 2) * Nat.log2 (n + 2) := by
    have h1 := log2_mono_cn hm1b; have h2 := log2_pow_le_cn (n + 2) E'
    have h3 := log2_add_const_le_mul_log2 E' 1 n
    have h4 : (3 * E' + 1) * Nat.log2 (n + 2) ≤ (3 * E' + 2) * Nat.log2 (n + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hDnewTot' : Dnew + (Nat.log2 (max 1 bVal) + 1) ≤
      D₀ + (sigmaB0DepthCoeff (E * b.polyExp) φ + (3 * (E * b.polyExp) + 2)) * Nat.log2 (n + 2) := by
    dsimp only [Dnew, E'] at *; rw [Nat.add_mul]; omega
  have hDnewLe := Nat.le_trans (Nat.le_add_right _ _) hDnewTot'
  have hLenTot : (sfx1 ++ sfx2).length ≤ (sigmaB0SizeA E' φ + 1) * (n + 2) ^ (E' + sigmaB0SizeK E' φ) := by
    have h1 : sfx1.length ≤ (n + 2) ^ E' * (sigmaB0SizeA E' φ * (n + 2) ^ sigmaB0SizeK E' φ) :=
      Nat.le_trans hlen1 (by rw [List.length_range]; exact Nat.mul_le_mul_right _ hbBd)
    have h1' : sfx1.length ≤ sigmaB0SizeA E' φ * (n + 2) ^ (E' + sigmaB0SizeK E' φ) := by
      calc sfx1.length ≤ (n + 2) ^ E' * (sigmaB0SizeA E' φ * (n + 2) ^ sigmaB0SizeK E' φ) := h1
        _ = sigmaB0SizeA E' φ * ((n + 2) ^ E' * (n + 2) ^ sigmaB0SizeK E' φ) := by ac_rfl
        _ = sigmaB0SizeA E' φ * (n + 2) ^ (E' + sigmaB0SizeK E' φ) := by rw [Nat.pow_add]
    have h2 : sfx2.length ≤ (n + 2) ^ (E' + sigmaB0SizeK E' φ) :=
      Nat.le_trans hlen2 (Nat.le_trans hm1b (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)))
    rw [List.length_append, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add h1' h2
  have hEval : b.eval ρ σ = bVal := by dsimp only [bVal, NumTerm.eval]; rw [funext hσ]
  cases isAll <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at hgs2 hw2 hd2 hv2 hdB2 hev2 ⊢
    dsimp only [compileSigmaB0NC2, sigmaB0DepthCoeff, sigmaB0SizeA, sigmaB0SizeK, satSigmaB0]
    refine ⟨sfx1 ++ sfx2, by rw [hgs2, hgs1, List.append_assoc], hLenTot, hw2,
      Nat.le_trans hd2 hDnewTot', hv2,
      nc2DepthBound_mono (max_le (max_le (le_max_left _ _) (Nat.le_trans hDnewLe (le_max_right _ _)))
        (Nat.le_trans hDnewTot' (le_max_right _ _))) hdB2, ?_⟩
    rw [hev2, hev1, hEval]; simp [nc2BoolFold, List.any_map, List.all_map]

private theorem compileSigmaB0NC2_spec (n : Nat) (lenEnv : Nat → Nat)
    (sWires : List (Nat × List Nat)) (E D₀ Dgs : Nat) (hE : 1 ≤ E) (hD : D₀ ≤ Dgs) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat) (gs : List NC2Gate) (x : Word) (σ : Nat → Word),
      (∀ X, lenEnv X ≤ (n + 2) ^ E) → (∀ v, ρ v ≤ (n + 2) ^ E) → (∀ U, (σ U).length = lenEnv U) →
      nc2GatesValid n gs → nc2DepthBound Dgs gs → nc2StaticEnvInv n D₀ gs sWires lenEnv →
      nc2SemEnvOk n gs sWires x σ →
      let Dnew := D₀ + sigmaB0DepthCoeff E φ * Nat.log2 (n + 2)
      let res := compileSigmaB0NC2 n lenEnv sWires ρ φ gs
      ∃ sfx, res.1 = gs ++ sfx ∧ sfx.length ≤ sigmaB0SizeA E φ * (n + 2) ^ sigmaB0SizeK E φ ∧
        res.2 < res.1.length ∧ (nc2Depths res.1).getD res.2 0 ≤ Dnew ∧ nc2GatesValid n res.1 ∧
        nc2DepthBound (max Dgs Dnew) res.1 ∧
        OracleCircuit.lookup (nc2EvalGates x res.1 []) res.2 = satSigmaB0 ρ σ φ := by
  intro φ
  induction φ generalizing E D₀ Dgs with
  | eq t₁ t₂ =>
      intro ρ gs x σ _ _ hσ hv hd hst hsem
      dsimp only [compileSigmaB0NC2, sigmaB0DepthCoeff, sigmaB0SizeA, sigmaB0SizeK, satSigmaB0]
      simp only [NumTerm.eval, funext hσ]
      simpa only [decide_eq_true_eq] using nc2SigmaCmp_spec hst.1 hst.2.1 hst.2.2.1 hsem.1 hsem.2.1 hv hd
        (decide (t₁.evalLen ρ lenEnv = t₂.evalLen ρ lenEnv))
  | le t₁ t₂ =>
      intro ρ gs x σ _ _ hσ hv hd hst hsem
      dsimp only [compileSigmaB0NC2, sigmaB0DepthCoeff, sigmaB0SizeA, sigmaB0SizeK, satSigmaB0]
      simp only [NumTerm.eval, funext hσ]
      simpa only [decide_eq_true_eq] using nc2SigmaCmp_spec hst.1 hst.2.1 hst.2.2.1 hsem.1 hsem.2.1 hv hd
        (decide (t₁.evalLen ρ lenEnv ≤ t₂.evalLen ρ lenEnv))
  | lt t₁ t₂ =>
      intro ρ gs x σ _ _ hσ hv hd hst hsem
      dsimp only [compileSigmaB0NC2, sigmaB0DepthCoeff, sigmaB0SizeA, sigmaB0SizeK, satSigmaB0]
      simp only [NumTerm.eval, funext hσ]
      simpa only [decide_eq_true_eq] using nc2SigmaCmp_spec hst.1 hst.2.1 hst.2.2.1 hsem.1 hsem.2.1 hv hd
        (decide (t₁.evalLen ρ lenEnv < t₂.evalLen ρ lenEnv))
  | const b =>
      intro ρ gs x σ _ _ _ hv hd hst hsem
      dsimp only [compileSigmaB0NC2, sigmaB0DepthCoeff, sigmaB0SizeA, sigmaB0SizeK, satSigmaB0]
      exact nc2SigmaCmp_spec hst.1 hst.2.1 hst.2.2.1 hsem.1 hsem.2.1 hv hd b
  | mem t X =>
      intro ρ gs x σ _ _ hσ hv hd hst hsem
      dsimp only [compileSigmaB0NC2, sigmaB0DepthCoeff, sigmaB0SizeA, sigmaB0SizeK, satSigmaB0]
      have hidxEq : t.eval ρ σ = t.evalLen ρ lenEnv := by dsimp only [NumTerm.eval]; rw [funext hσ]
      rw [hidxEq]
      by_cases hlt : t.evalLen ρ lenEnv < lenEnv X
      · have hm' : t.evalLen ρ lenEnv < (nc2LookupSWires sWires n X).length := by rw [(hst.2.2.2 X).1]; exact hlt
        let ws := nc2LookupSWires sWires n X
        have hget : ws.getD (t.evalLen ρ lenEnv) 0 = ws[t.evalLen ρ lenEnv]'hm' := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
        refine ⟨[], by simp, by simp, ?_, ?_, hv, nc2DepthBound_mono (le_max_left _ _) hd, ?_⟩
        · simp only [hlt, ↓reduceIte]; rw [hget]; exact ((hst.2.2.2 X).2 _ (List.getElem_mem hm')).1
        · simp only [hlt, ↓reduceIte]
          change (nc2Depths gs).getD (ws.getD (t.evalLen ρ lenEnv) 0) 0 ≤ D₀ + 0 * Nat.log2 (n + 2)
          rw [hget]; exact Nat.le_trans ((hst.2.2.2 X).2 _ (List.getElem_mem hm')).2 (by omega)
        · simp only [hlt, ↓reduceIte]; exact hsem.2.2 X (t.evalLen ρ lenEnv) (by rw [hσ X]; exact hlt)
      · refine ⟨[], by simp, by simp, ?_, ?_, hv, nc2DepthBound_mono (le_max_left _ _) hd, ?_⟩
        · have := hst.1; simp only [hlt, ↓reduceIte]; omega
        · simp only [hlt, ↓reduceIte, Nat.zero_mul, Nat.add_zero]; exact hst.2.1
        · simp only [hlt, ↓reduceIte, hsem.1]
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_none (by rw [hσ X]; omega)]; rfl
  | neg φ ih =>
      intro ρ gs x σ hLenBd hρ hσ hv hd hst hsem
      obtain ⟨sfx1, hgs1, hlen1, hw1, hd1, hv1, hdb1, hev1⟩ :=
        ih E D₀ Dgs hE hD ρ gs x σ hLenBd hρ hσ hv hd hst hsem
      let p1 := compileSigmaB0NC2 n lenEnv sWires ρ φ gs
      have hp := nc2Push_spec n (D₀ + sigmaB0DepthCoeff E φ * Nat.log2 (n + 2))
        (max Dgs (D₀ + sigmaB0DepthCoeff E φ * Nat.log2 (n + 2))) p1.1 (.notGate p1.2)
        hv1 hdb1 (by dsimp only [p1]; simp [NC2Gate.valid]; exact hw1) (by simpa [nc2GateDepth] using hd1)
      rcases hp with ⟨hpEq, hpIdx, hpLt, hpD, hpV, hpDb⟩
      dsimp only [compileSigmaB0NC2, sigmaB0DepthCoeff, sigmaB0SizeA, sigmaB0SizeK, satSigmaB0]
      refine ⟨sfx1 ++ [.notGate p1.2], by rw [hpEq, hgs1, List.append_assoc], ?_,
        hpLt, hpD, hpV, by simpa using hpDb, ?_⟩
      · rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add hlen1 (one_le_pow_add_two n (sigmaB0SizeK E φ))
      · rw [hpEq, hpIdx, nc2EvalGates_lookup_last]; dsimp only [NC2Gate.eval, p1]; rw [hev1]
  | and φ ψ ihφ ihψ =>
      intro ρ gs x σ hLenBd hρ hσ hv hd hst hsem
      exact nc2SigmaBin_spec false n E D₀ Dgs hE hD lenEnv sWires φ ψ ρ gs x σ
        hLenBd hρ hσ hv hd hst hsem (fun _ _ _ h1 h2 => ihφ _ _ _ h1 h2) (fun _ _ _ h1 h2 => ihψ _ _ _ h1 h2)
  | or φ ψ ihφ ihψ =>
      intro ρ gs x σ hLenBd hρ hσ hv hd hst hsem
      exact nc2SigmaBin_spec true n E D₀ Dgs hE hD lenEnv sWires φ ψ ρ gs x σ
        hLenBd hρ hσ hv hd hst hsem (fun _ _ _ h1 h2 => ihφ _ _ _ h1 h2) (fun _ _ _ h1 h2 => ihψ _ _ _ h1 h2)
  | bAll z b φ ih =>
      intro ρ gs x σ hLenBd hρ hσ hv hd hst hsem
      exact nc2SigmaQuant_spec true n E D₀ Dgs hE hD lenEnv sWires z b φ ρ gs x σ
        hLenBd hρ hσ hv hd hst hsem (fun _ _ _ h1 h2 => ih _ _ _ h1 h2)
  | bEx z b φ ih =>
      intro ρ gs x σ hLenBd hρ hσ hv hd hst hsem
      exact nc2SigmaQuant_spec false n E D₀ Dgs hE hD lenEnv sWires z b φ ρ gs x σ
        hLenBd hρ hσ hv hd hst hsem (fun _ _ _ h1 h2 => ih _ _ _ h1 h2)

private theorem log2_le_sq_cn (n : Nat) : Nat.log2 (n + 2) ≤ (Nat.log2 (n + 2)) ^ 2 := by
  rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (one_le_log2_add_two n)

private theorem one_le_log2_sq_cn (n : Nat) : 1 ≤ (Nat.log2 (n + 2)) ^ 2 :=
  Nat.le_trans (one_le_log2_add_two n) (log2_le_sq_cn n)

/-- Clamps or zero-pads wire list `ws` to exact length `L` using constant `false` wire `0`. -/
def nc2ClampWires (ws : List Nat) (L : Nat) : List Nat :=
  (List.range L).map fun m => ws.getD m 0

private theorem nc2ClampWires_spec (D : Nat) (gs : List NC2Gate) (ws : List Nat)
    (x w : Word) (L : Nat) (h2 : 2 ≤ gs.length) (hd0 : (nc2Depths gs).getD 0 0 ≤ D)
    (h0 : OracleCircuit.lookup (nc2EvalGates x gs []) 0 = false)
    (hinv : nc2WireListInv D gs ws)
    (heq : ws.map (OracleCircuit.lookup (nc2EvalGates x gs [])) = w) :
    (nc2ClampWires ws L).length = L ∧
    nc2WireListInv D gs (nc2ClampWires ws L) ∧
    (nc2ClampWires ws L).map (OracleCircuit.lookup (nc2EvalGates x gs [])) = padToLen w L := by
  refine ⟨by simp [nc2ClampWires], fun u hu => ?_, List.ext_getElem ?_ fun m hm _ => ?_⟩
  · dsimp only [nc2ClampWires] at hu; rw [List.mem_map] at hu
    rcases hu with ⟨m, _, rfl⟩
    by_cases hmw : m < ws.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmw, Option.getD_some]
      exact hinv _ (List.getElem_mem hmw)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact ⟨by omega, hd0⟩
  · simp [nc2ClampWires, padToLen_length]
  · simp only [List.length_map, nc2ClampWires, List.length_range] at hm
    simp only [nc2ClampWires, List.getElem_map, List.getElem_range]
    let pw := padToLen w L
    have hPad : pw[m]'(by dsimp only [pw]; rw [padToLen_length]; exact hm) = OracleCircuit.lookup w m := by
      have h1 : OracleCircuit.lookup pw m = OracleCircuit.lookup w m := padToLen_lookup w hm
      dsimp only [OracleCircuit.lookup] at h1
      rwa [List.getElem?_eq_getElem (by dsimp only [pw]; rw [padToLen_length]; exact hm), Option.getD_some] at h1
    rw [hPad]
    by_cases hmw : m < w.length
    · exact nc2Lookup_wire_getD (dflt := 0) heq hmw
    · have hl := congrArg List.length heq; rw [List.length_map] at hl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, h0]
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_eq_none (by omega), Option.getD_none]

/-- Builds `L` multiplexed output wires selecting `ws₁` when `sel` is `true` and `ws₂` otherwise,
zero-padding out-of-range indices via constant `false` wire `0`. -/
def nc2ItePadWires (sel : Nat) (ws₁ ws₂ : List Nat) (L : Nat) (gs : List NC2Gate) :
    List NC2Gate × List Nat :=
  nc2MapAccum (fun m gsCur => nc2Mux gsCur sel (ws₁.getD m 0) (ws₂.getD m 0)) (List.range L) gs

private theorem nc2ItePadWires_spec (vc D : Nat) (gs : List NC2Gate) (sel : Nat)
    (ws₁ ws₂ : List Nat) (L : Nat) (x : Word) (cond : Bool) (v₁ v₂ : Word)
    (h2 : 2 ≤ gs.length) (hd0 : (nc2Depths gs).getD 0 0 ≤ D)
    (h0 : OracleCircuit.lookup (nc2EvalGates x gs []) 0 = false)
    (hsel : sel < gs.length ∧ (nc2Depths gs).getD sel 0 ≤ D)
    (hselV : OracleCircuit.lookup (nc2EvalGates x gs []) sel = cond)
    (hinv1 : nc2WireListInv D gs ws₁) (hinv2 : nc2WireListInv D gs ws₂)
    (heq1 : ws₁.map (OracleCircuit.lookup (nc2EvalGates x gs [])) = v₁)
    (heq2 : ws₂.map (OracleCircuit.lookup (nc2EvalGates x gs [])) = v₂)
    (hv : nc2GatesValid vc gs) (hd : nc2DepthBound D gs) :
    let res := nc2ItePadWires sel ws₁ ws₂ L gs
    ∃ sfx, res.1 = gs ++ sfx ∧ sfx.length ≤ L * 4 ∧
      nc2GatesValid vc res.1 ∧ nc2DepthBound (D + 2) res.1 ∧
      nc2WireListInv (D + 2) res.1 res.2 ∧
      res.2.map (OracleCircuit.lookup (nc2EvalGates x res.1 [])) =
        padToLen (if cond then v₁ else v₂) L := by
  have hMap := nc2MapAccum_spec vc D (D + 2) 4 x
    (fun m gsCur => nc2Mux gsCur sel (ws₁.getD m 0) (ws₂.getD m 0))
    (fun m => OracleCircuit.lookup (padToLen (if cond then v₁ else v₂) L) m)
    (List.range L) gs hv hd (fun m gsCur Dcur hm hDc hvC hdC ⟨sfx0, hsfx0⟩ => by
      have hmLt : m < L := List.mem_range.mp hm
      have hwsC : ∀ (ws : List Nat) (v : Word), nc2WireListInv D gs ws →
          ws.map (OracleCircuit.lookup (nc2EvalGates x gs [])) = v →
          ws.getD m 0 < gsCur.length ∧ (nc2Depths gsCur).getD (ws.getD m 0) 0 ≤ D ∧
          OracleCircuit.lookup (nc2EvalGates x gsCur []) (ws.getD m 0) = OracleCircuit.lookup v m := by
        intro ws v hinv heq
        have hwBase : ws.getD m 0 < gs.length ∧ (nc2Depths gs).getD (ws.getD m 0) 0 ≤ D := by
          by_cases hmw : m < ws.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmw, Option.getD_some]
            exact hinv _ (List.getElem_mem hmw)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            exact ⟨by omega, hd0⟩
        refine ⟨by rw [hsfx0, List.length_append]; omega,
          by rw [hsfx0, nc2Depths_getD_mono gs sfx0 hwBase.1]; exact hwBase.2, ?_⟩
        rw [hsfx0, nc2EvalGates_lookup_mono x gs sfx0 hwBase.1]
        by_cases hmv : m < v.length
        · exact nc2Lookup_wire_getD (dflt := 0) heq hmv
        · have hl := congrArg List.length heq; rw [List.length_map] at hl
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, h0]
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_eq_none (by omega), Option.getD_none]
      obtain ⟨h1L, h1D, h1E⟩ := hwsC ws₁ v₁ hinv1 heq1
      obtain ⟨h2L, h2D, h2E⟩ := hwsC ws₂ v₂ hinv2 heq2
      have hselC : sel < gsCur.length ∧ (nc2Depths gsCur).getD sel 0 ≤ D :=
        ⟨by rw [hsfx0, List.length_append]; omega,
          by rw [hsfx0, nc2Depths_getD_mono gs sfx0 hsel.1]; exact hsel.2⟩
      have hmux := nc2Mux_spec vc D Dcur gsCur sel (ws₁.getD m 0) (ws₂.getD m 0) hvC hdC
        hselC ⟨h1L, h1D⟩ ⟨h2L, h2D⟩ x
      rcases hmux with ⟨hpEq, hpLt, hpD, hpV, hpDb, hpEv⟩
      refine ⟨_, hpEq, by simp, hpLt, hpD, hpV, hpDb, ?_⟩
      rw [hpEv, hsfx0, nc2EvalGates_lookup_mono x gs sfx0 hsel.1, hselV, ← hsfx0, h1E, h2E,
        padToLen_lookup _ hmLt]
      cases cond <;> rfl)
  rcases hMap with ⟨sfx, hgs, hlen, hv', hd', hinv', hev⟩
  refine ⟨sfx, hgs, by simpa [List.length_range] using hlen, hv',
    nc2DepthBound_mono (max_le (by omega) (le_refl _)) hd', hinv', ?_⟩
  dsimp only [nc2ItePadWires]
  rw [hev]
  refine List.ext_getElem (by simp [padToLen_length]) fun m hm _ => ?_
  simp only [List.length_map, List.length_range] at hm
  simp only [List.getElem_map, List.getElem_range]
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by rw [padToLen_length]; exact hm), Option.getD_some]

/-- Static `O(log² n)` depth multiplier for `compileSOWitNC2`. -/
def sowitDepthCoeff (E : Nat) : SOWitCN .vnc2 → Nat
  | .constFalse _ | .strVarClamp _ _ => 0
  | .strDef F => sigmaB0DepthCoeff (E * F.lenTerm.polyExp) F.bitForm
  | .ite cond _ w₁ w₂ =>
      sigmaB0DepthCoeff E cond + sowitDepthCoeff E w₁ + sowitDepthCoeff E w₂ + 2
  | .iteSat _ cand φ _ w₁ w₂ =>
      sowitDepthCoeff E cand + sigmaB0DepthCoeff (E * cand.lenTerm.polyExp) φ +
        sowitDepthCoeff E w₁ + sowitDepthCoeff E w₂ + 2
  | .letStr _ _ _ g body =>
      sowitDepthCoeff E g + sowitDepthCoeff (E * g.lenTerm.polyExp) body
  | .matPow _ _ aTerm qTerm =>
      (3 * (E * qTerm.polyExp) + 1) * (3 * (E * aTerm.polyExp) + 2)
  | .numOnes hT _ _ _ | .bfv hT _ | .path hT _ _ _ | .conn hT _ _ _
  | .iterHead hT _ _ _ _ _ _ _ _ | .iterTail hT _ _ _ _ _ _ _ _ _ _ _ => by cases hT

/-- Static polynomial constant coefficient for gate count of `compileSOWitNC2`. -/
def sowitSizeA (E : Nat) : SOWitCN .vnc2 → Nat
  | .constFalse _ | .strVarClamp _ _ => 0
  | .strDef F => sigmaB0SizeA (E * F.lenTerm.polyExp) F.bitForm
  | .ite cond _ w₁ w₂ =>
      sigmaB0SizeA E cond + sowitSizeA E w₁ + sowitSizeA E w₂ + 4
  | .iteSat _ cand φ _ w₁ w₂ =>
      sowitSizeA E cand + sigmaB0SizeA (E * cand.lenTerm.polyExp) φ +
        sowitSizeA E w₁ + sowitSizeA E w₂ + 4
  | .letStr _ _ _ g body =>
      sowitSizeA E g + sowitSizeA (E * g.lenTerm.polyExp) body
  | .matPow _ _ _ _ => 16
  | .numOnes hT _ _ _ | .bfv hT _ | .path hT _ _ _ | .conn hT _ _ _
  | .iterHead hT _ _ _ _ _ _ _ _ | .iterTail hT _ _ _ _ _ _ _ _ _ _ _ => by cases hT

/-- Static polynomial degree for gate count of `compileSOWitNC2`. -/
def sowitSizeK (E : Nat) : SOWitCN .vnc2 → Nat
  | .constFalse _ | .strVarClamp _ _ => 0
  | .strDef F => E * F.lenTerm.polyExp + sigmaB0SizeK (E * F.lenTerm.polyExp) F.bitForm
  | .ite cond t w₁ w₂ =>
      max (max (sigmaB0SizeK E cond) (sowitSizeK E w₁)) (max (sowitSizeK E w₂) (E * t.polyExp))
  | .iteSat _ cand φ t w₁ w₂ =>
      max (max (sowitSizeK E cand) (sigmaB0SizeK (E * cand.lenTerm.polyExp) φ))
        (max (max (sowitSizeK E w₁) (sowitSizeK E w₂)) (E * t.polyExp))
  | .letStr _ _ _ g body => max (sowitSizeK E g) (sowitSizeK (E * g.lenTerm.polyExp) body)
  | .matPow _ _ aTerm qTerm => 2 * (E * qTerm.polyExp) + 3 * (E * aTerm.polyExp)
  | .numOnes hT _ _ _ | .bfv hT _ | .path hT _ _ _ | .conn hT _ _ _
  | .iterHead hT _ _ _ _ _ _ _ _ | .iterTail hT _ _ _ _ _ _ _ _ _ _ _ => by cases hT

/-- Compiles any `SOWitCN .vnc2` witness DAG into a list of fan-in-2 `NC²` output wires over
input length `n`, static length profile `lenEnv`, and pre-materialized string wires `sWires`. -/
def compileSOWitNC2 (n : Nat) :
    (lenEnv : Nat → Nat) → (sWires : List (Nat × List Nat)) →
      SOWitCN .vnc2 → List NC2Gate → List NC2Gate × List Nat
  | lenEnv, _, .constFalse t, gs =>
      (gs, List.replicate (t.evalLen (fun _ => 0) lenEnv) 0)
  | lenEnv, sWires, .strVarClamp Z t, gs =>
      (gs, nc2ClampWires (nc2LookupSWires sWires n Z) (t.evalLen (fun _ => 0) lenEnv))
  | lenEnv, sWires, .strDef F, gs =>
      let L := F.lenTerm.evalLen (fun _ => 0) lenEnv
      nc2MapAccum (fun i gsCur =>
        compileSigmaB0NC2 n lenEnv sWires (updateEnv (fun _ => 0) F.bitVar i) F.bitForm gsCur)
        (List.range L) gs
  | lenEnv, sWires, .ite cond t w₁ w₂, gs =>
      let pCond := compileSigmaB0NC2 n lenEnv sWires (fun _ => 0) cond gs
      let p1 := compileSOWitNC2 n lenEnv sWires w₁ pCond.1
      let p2 := compileSOWitNC2 n lenEnv sWires w₂ p1.1
      nc2ItePadWires pCond.2 p1.2 p2.2 (t.evalLen (fun _ => 0) lenEnv) p2.1
  | lenEnv, sWires, .iteSat Y cand φ t w₁ w₂, gs =>
      let pCand := compileSOWitNC2 n lenEnv sWires cand gs
      let candLen := cand.lenTerm.evalLen (fun _ => 0) lenEnv
      let pPhi := compileSigmaB0NC2 n (updateEnv lenEnv Y candLen) ((Y, pCand.2) :: sWires)
        (fun _ => 0) φ pCand.1
      let p1 := compileSOWitNC2 n lenEnv sWires w₁ pPhi.1
      let p2 := compileSOWitNC2 n lenEnv sWires w₂ p1.1
      nc2ItePadWires pPhi.2 p1.2 p2.2 (t.evalLen (fun _ => 0) lenEnv) p2.1
  | lenEnv, sWires, .letStr Z t _ g body, gs =>
      let pg := compileSOWitNC2 n lenEnv sWires g gs
      let gLen := g.lenTerm.evalLen (fun _ => 0) lenEnv
      let pb := compileSOWitNC2 n (updateEnv lenEnv Z gLen) ((Z, pg.2) :: sWires) body pg.1
      (pb.1, nc2ClampWires pb.2 (t.evalLen (fun _ => 0) lenEnv))
  | lenEnv, sWires, .matPow _ Evar aTerm qTerm, gs =>
      let aVal := aTerm.evalLen (fun _ => 0) lenEnv
      let qVal := qTerm.evalLen (fun _ => 0) lenEnv
      let eWires := nc2ClampWires (nc2LookupSWires sWires n Evar) (aVal * aVal)
      nc2MatPowTable gs eWires aVal qVal
  | _, _, .numOnes hT _ _ _, _ | _, _, .bfv hT _, _ | _, _, .path hT _ _ _, _
  | _, _, .conn hT _ _ _, _ | _, _, .iterHead hT _ _ _ _ _ _ _ _, _
  | _, _, .iterTail hT _ _ _ _ _ _ _ _ _ _ _, _ => by cases hT

private theorem evalLen_pow_bound (n E : Nat) (hE : 1 ≤ E) (lenEnv : Nat → Nat)
    (hLen : ∀ X, lenEnv X ≤ (n + 2) ^ E) (t : NumTerm) :
    t.evalLen (fun _ => 0) lenEnv ≤ (n + 2) ^ (E * t.polyExp) := by
  have hp := NumTerm.evalLen_le_pow ((n + 2) ^ E)
    (Nat.le_trans (by omega : 2 ≤ n + 2) (Nat.le_self_pow (by omega) _))
    (fun _ => 0) lenEnv (fun _ => Nat.zero_le _) hLen t
  simpa only [← Nat.pow_mul] using hp

private theorem nc2SWiresMapEq {n D : Nat} {sWires : List (Nat × List Nat)} {gs : List NC2Gate}
    {x : Word} {σ : Nat → Word} {lenEnv : Nat → Nat} (hσ : ∀ U, (σ U).length = lenEnv U)
    (hst : nc2StaticEnvInv n D gs sWires lenEnv) (hsem : nc2SemEnvOk n gs sWires x σ) (Z : Nat) :
    (nc2LookupSWires sWires n Z).map (OracleCircuit.lookup (nc2EvalGates x gs [])) = σ Z :=
  List.ext_getElem (by simp [(hst.2.2.2 Z).1, hσ Z]) fun m hmL _ => by
    simp only [List.length_map] at hmL
    have hml : m < (σ Z).length := by rw [hσ Z, ← (hst.2.2.2 Z).1]; exact hmL
    simp only [List.getElem_map]
    have := hsem.2.2 Z m hml
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmL, Option.getD_some] at this
    rw [this]; dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hml, Option.getD_some]

private theorem nc2ExtendEnv_spec (n E D : Nat) (hE : 1 ≤ E) (lenEnv : Nat → Nat)
    (sWires : List (Nat × List Nat)) (gs : List NC2Gate) (x : Word) (σ : Nat → Word) (Y : Nat)
    (cand : SOWitCN .vnc2) (ws : List Nat) (hLen : ∀ X, lenEnv X ≤ (n + 2) ^ E)
    (hσ : ∀ U, (σ U).length = lenEnv U) (hst : nc2StaticEnvInv n D gs sWires lenEnv)
    (hsem : nc2SemEnvOk n gs sWires x σ) (hinv : nc2WireListInv D gs ws)
    (hev : ws.map (OracleCircuit.lookup (nc2EvalGates x gs [])) = cand.eval (fun _ => 0) σ) :
    let Ec := E * cand.lenTerm.polyExp
    let candLen := cand.lenTerm.evalLen (fun _ => 0) lenEnv
    let lenEnvY := updateEnv lenEnv Y candLen
    let σY := updateEnv σ Y (cand.eval (fun _ => 0) σ)
    1 ≤ Ec ∧ (∀ X, lenEnvY X ≤ (n + 2) ^ Ec) ∧ (∀ U, (σY U).length = lenEnvY U) ∧
      nc2StaticEnvInv n D gs ((Y, ws) :: sWires) lenEnvY ∧
      nc2SemEnvOk n gs ((Y, ws) :: sWires) x σY := by
  intro Ec candLen lenEnvY σY
  have hEc : 1 ≤ Ec := Nat.mul_pos hE cand.lenTerm.polyExp_pos
  have hEEc : E ≤ Ec := Nat.le_mul_of_pos_right E cand.lenTerm.polyExp_pos
  have hcandLen : (cand.eval (fun _ => 0) σ).length = candLen := by
    rw [SOWitCN.eval_length]; dsimp only [candLen, NumTerm.eval]; rw [funext hσ]
  have hwsCLen : ws.length = candLen := by
    have := congrArg List.length hev; rw [List.length_map, hcandLen] at this; exact this
  refine ⟨hEc, fun X => ?_, fun U => ?_, ?_, ?_⟩
  · by_cases hXY : X = Y
    · subst hXY; simp only [lenEnvY, updateEnv_same]; exact evalLen_pow_bound n E hE lenEnv hLen cand.lenTerm
    · simp only [lenEnvY, updateEnv_ne _ _ hXY]; exact Nat.le_trans (hLen X) (Nat.pow_le_pow_right (by omega) hEEc)
  · by_cases hUY : U = Y
    · subst hUY; simp only [σY, lenEnvY, updateEnv_same, hcandLen]
    · simp only [σY, lenEnvY, updateEnv_ne _ _ hUY, hσ U]
  · have h := nc2StaticEnvInv_cons Y ws candLen hst hwsCLen hinv
    refine ⟨h.1, h.2.1, h.2.2.1, fun U => ?_⟩
    have hU := h.2.2.2 U
    by_cases hUY : U = Y <;> simp only [lenEnvY, updateEnv, hUY, ↓reduceIte] at hU ⊢ <;> exact hU
  · exact nc2SemEnvOk_cons Y ws (cand.eval (fun _ => 0) σ) hsem (by rw [hwsCLen, hcandLen]) hev

private theorem nc2IteBranch_spec (n E D0 : Nat) (hE : 1 ≤ E) (lenEnv : Nat → Nat)
    (sWires : List (Nat × List Nat)) (gs0 : List NC2Gate) (x : Word) (σ : Nat → Word)
    (cWire : Nat) (condVal : Bool) (t : NumTerm) (w₁ w₂ : SOWitCN .vnc2)
    (hLen : ∀ X, lenEnv X ≤ (n + 2) ^ E) (hσ : ∀ U, (σ U).length = lenEnv U)
    (hst0 : nc2StaticEnvInv n D0 gs0 sWires lenEnv) (hsem0 : nc2SemEnvOk n gs0 sWires x σ)
    (hcWire : cWire < gs0.length ∧ (nc2Depths gs0).getD cWire 0 ≤ D0)
    (hcEval : OracleCircuit.lookup (nc2EvalGates x gs0 []) cWire = condVal)
    (hw1 : let p1 := compileSOWitNC2 n lenEnv sWires w₁ gs0
      ∃ sfx1, p1.1 = gs0 ++ sfx1 ∧ sfx1.length ≤ sowitSizeA E w₁ * (n + 2) ^ sowitSizeK E w₁ ∧
        nc2GatesValid n p1.1 ∧ nc2DepthBound (D0 + sowitDepthCoeff E w₁ * (Nat.log2 (n + 2)) ^ 2) p1.1 ∧
        nc2WireListInv (D0 + sowitDepthCoeff E w₁ * (Nat.log2 (n + 2)) ^ 2) p1.1 p1.2 ∧
        p1.2.map (OracleCircuit.lookup (nc2EvalGates x p1.1 [])) = w₁.eval (fun _ => 0) σ)
    (hw2 : let p1 := compileSOWitNC2 n lenEnv sWires w₁ gs0
      let D1 := D0 + sowitDepthCoeff E w₁ * (Nat.log2 (n + 2)) ^ 2
      nc2GatesValid n p1.1 → nc2DepthBound D1 p1.1 →
      nc2StaticEnvInv n D1 p1.1 sWires lenEnv → nc2SemEnvOk n p1.1 sWires x σ →
      let p2 := compileSOWitNC2 n lenEnv sWires w₂ p1.1
      ∃ sfx2, p2.1 = p1.1 ++ sfx2 ∧ sfx2.length ≤ sowitSizeA E w₂ * (n + 2) ^ sowitSizeK E w₂ ∧
        nc2GatesValid n p2.1 ∧ nc2DepthBound (D1 + sowitDepthCoeff E w₂ * (Nat.log2 (n + 2)) ^ 2) p2.1 ∧
        nc2WireListInv (D1 + sowitDepthCoeff E w₂ * (Nat.log2 (n + 2)) ^ 2) p2.1 p2.2 ∧
        p2.2.map (OracleCircuit.lookup (nc2EvalGates x p2.1 [])) = w₂.eval (fun _ => 0) σ) :
    let p1 := compileSOWitNC2 n lenEnv sWires w₁ gs0
    let p2 := compileSOWitNC2 n lenEnv sWires w₂ p1.1
    let res := nc2ItePadWires cWire p1.2 p2.2 (t.evalLen (fun _ => 0) lenEnv) p2.1
    let Dnew := D0 + (sowitDepthCoeff E w₁ + sowitDepthCoeff E w₂ + 2) * (Nat.log2 (n + 2)) ^ 2
    let kMax := max (max (sowitSizeK E w₁) (sowitSizeK E w₂)) (E * t.polyExp)
    ∃ sfx, res.1 = gs0 ++ sfx ∧ sfx.length ≤ (sowitSizeA E w₁ + sowitSizeA E w₂ + 4) * (n + 2) ^ kMax ∧
      nc2GatesValid n res.1 ∧ nc2DepthBound Dnew res.1 ∧ nc2WireListInv Dnew res.1 res.2 ∧
      res.2.map (OracleCircuit.lookup (nc2EvalGates x res.1 [])) =
        padToLen (if condVal then w₁.eval (fun _ => 0) σ else w₂.eval (fun _ => 0) σ) (t.eval (fun _ => 0) σ) := by
  obtain ⟨sfx1, hgs1, hlen1, hv1, hdb1, hinv1, hev1⟩ := hw1
  let p1 := compileSOWitNC2 n lenEnv sWires w₁ gs0
  let D1 := D0 + sowitDepthCoeff E w₁ * (Nat.log2 (n + 2)) ^ 2
  have hst1 := nc2StaticEnvInv_append (by omega : D0 ≤ D1) (sfx := sfx1) hst0
  have hsem1 := nc2SemEnvOk_append hst0 hsem0 hσ (sfx := sfx1)
  rw [← hgs1] at hst1 hsem1
  obtain ⟨sfx2, hgs2, hlen2, hv2, hdb2, hinv2, hev2⟩ := hw2 hv1 hdb1 hst1 hsem1
  let p2 := compileSOWitNC2 n lenEnv sWires w₂ p1.1
  let D2 := D1 + sowitDepthCoeff E w₂ * (Nat.log2 (n + 2)) ^ 2
  have hst2 := nc2StaticEnvInv_append (by omega : D1 ≤ D2) (sfx := sfx2) hst1
  have hsem2 := nc2SemEnvOk_append hst1 hsem1 hσ (sfx := sfx2)
  rw [← hgs2] at hst2 hsem2
  have hwC2 : cWire < p2.1.length := by rw [hgs2, hgs1, List.length_append, List.length_append]; omega
  have hdC2 : (nc2Depths p2.1).getD cWire 0 ≤ D2 := by
    rw [hgs2, hgs1, List.append_assoc, nc2Depths_getD_mono gs0 (sfx1 ++ sfx2) hcWire.1]
    exact Nat.le_trans hcWire.2 (by omega)
  have hevC2 : OracleCircuit.lookup (nc2EvalGates x p2.1 []) cWire = condVal := by
    rw [hgs2, hgs1, List.append_assoc, nc2EvalGates_lookup_mono x gs0 (sfx1 ++ sfx2) hcWire.1, hcEval]
  have hinv1_2 : nc2WireListInv D2 p2.1 p1.2 :=
    nc2WireListInv_mono (by omega : D1 ≤ D2) (by rw [hgs2]; exact nc2WireListInv_append hinv1)
  have hev1_2 : p1.2.map (OracleCircuit.lookup (nc2EvalGates x p2.1 [])) = w₁.eval (fun _ => 0) σ := by
    rw [← hev1]; exact List.map_congr_left fun u hu => by
      rw [hgs2, nc2EvalGates_lookup_mono x p1.1 sfx2 (hinv1 u hu).1]
  let L := t.evalLen (fun _ => 0) lenEnv
  obtain ⟨sfxI, hgsI, hlenI, hvI, hdbI, hinvI, hevI⟩ := nc2ItePadWires_spec n D2 p2.1 cWire p1.2 p2.2
    L x condVal (w₁.eval (fun _ => 0) σ) (w₂.eval (fun _ => 0) σ) hst2.1 hst2.2.1 hsem2.1
    ⟨hwC2, hdC2⟩ hevC2 hinv1_2 hinv2 hev1_2 hev2 hv2 hdb2
  have hD2eq : D2 + 2 ≤ D0 + (sowitDepthCoeff E w₁ + sowitDepthCoeff E w₂ + 2) * (Nat.log2 (n + 2)) ^ 2 := by
    dsimp only [D2, D1]; have := Nat.le_mul_of_pos_right 2 (one_le_log2_sq_cn n); simp only [Nat.add_mul]; omega
  refine ⟨sfx1 ++ sfx2 ++ sfxI, by rw [hgsI, hgs2, hgs1]; simp [List.append_assoc], ?_, hvI,
    nc2DepthBound_mono hD2eq hdbI, nc2WireListInv_mono hD2eq hinvI, ?_⟩
  · let kMax := max (max (sowitSizeK E w₁) (sowitSizeK E w₂)) (E * t.polyExp)
    have hLbd : L ≤ (n + 2) ^ (E * t.polyExp) := evalLen_pow_bound n E hE lenEnv hLen t
    have h1' : sfx1.length ≤ sowitSizeA E w₁ * (n + 2) ^ kMax := Nat.le_trans hlen1
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))))
    have h2' : sfx2.length ≤ sowitSizeA E w₂ * (n + 2) ^ kMax := Nat.le_trans hlen2
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hI' : sfxI.length ≤ 4 * (n + 2) ^ kMax :=
      Nat.le_trans hlenI (Nat.le_trans (by omega : L * 4 ≤ 4 * (n + 2) ^ (E * t.polyExp))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
    simp only [List.length_append, Nat.add_mul]
    dsimp only [kMax] at h1' h2' hI'; omega
  · have hTev : t.eval (fun _ => 0) σ = L := by dsimp only [L, NumTerm.eval]; rw [funext hσ]
    rw [hevI, hTev]

private theorem nc2MatPowBounds (n Ea Eq aVal qVal : Nat)
    (haBd : aVal ≤ (n + 2) ^ Ea) (hqBd : qVal ≤ (n + 2) ^ Eq) :
    (Nat.log2 qVal + 1) * (Nat.log2 (max 1 aVal) + 2) ≤
        ((3 * Eq + 1) * (3 * Ea + 2)) * (Nat.log2 (n + 2)) ^ 2 ∧
      2 * qVal * ((Nat.log2 qVal + 1) * (aVal * aVal * (2 * aVal + 1)) + 2) ≤
        16 * (n + 2) ^ (2 * Eq + 3 * Ea) := by
  have hmaBd : max 1 aVal ≤ (n + 2) ^ Ea := max_le (one_le_pow_add_two n Ea) haBd
  have hLogQ : Nat.log2 qVal + 1 ≤ (3 * Eq + 1) * Nat.log2 (n + 2) := by
    have h1 := log2_mono_cn hqBd; have h2 := log2_pow_le_cn (n + 2) Eq
    have h3 := log2_add_const_le_mul_log2 Eq 1 n; omega
  have hLogA : Nat.log2 (max 1 aVal) + 2 ≤ (3 * Ea + 2) * Nat.log2 (n + 2) := by
    have h1 := log2_mono_cn hmaBd; have h2 := log2_pow_le_cn (n + 2) Ea
    have h3 := log2_add_const_le_mul_log2 Ea 2 n; omega
  have hSq : ((3 * Eq + 1) * Nat.log2 (n + 2)) * ((3 * Ea + 2) * Nat.log2 (n + 2)) =
      ((3 * Eq + 1) * (3 * Ea + 2)) * (Nat.log2 (n + 2)) ^ 2 := by rw [Nat.pow_two]; ac_rfl
  constructor
  · exact hSq ▸ Nat.mul_le_mul hLogQ hLogA
  · have hLogQ1 : Nat.log2 qVal + 1 ≤ 2 * (n + 2) ^ Eq := by
      have := log2_le_self_cn qVal; have := one_le_pow_add_two n Eq; omega
    have h2a1 : 2 * aVal + 1 ≤ 3 * (n + 2) ^ Ea := by have := one_le_pow_add_two n Ea; omega
    have ha3 : aVal * aVal * (2 * aVal + 1) ≤ 3 * (n + 2) ^ (3 * Ea) := by
      calc aVal * aVal * (2 * aVal + 1)
          ≤ (n + 2) ^ Ea * (n + 2) ^ Ea * (3 * (n + 2) ^ Ea) :=
            Nat.mul_le_mul (Nat.mul_le_mul haBd haBd) h2a1
        _ = 3 * ((n + 2) ^ Ea * (n + 2) ^ Ea * (n + 2) ^ Ea) := by ac_rfl
        _ = 3 * (n + 2) ^ (3 * Ea) := by
            rw [← Nat.pow_add, ← Nat.pow_add, show Ea + Ea + Ea = 3 * Ea by omega]
    have hIn : (Nat.log2 qVal + 1) * (aVal * aVal * (2 * aVal + 1)) + 2 ≤
        8 * (n + 2) ^ (Eq + 3 * Ea) := by
      have hm := Nat.mul_le_mul hLogQ1 ha3
      have h1p := one_le_pow_add_two n (Eq + 3 * Ea)
      calc (Nat.log2 qVal + 1) * (aVal * aVal * (2 * aVal + 1)) + 2
          ≤ (2 * (n + 2) ^ Eq) * (3 * (n + 2) ^ (3 * Ea)) + 2 := Nat.add_le_add_right hm 2
        _ = (2 * 3) * ((n + 2) ^ Eq * (n + 2) ^ (3 * Ea)) + 2 := by ac_rfl
        _ = 6 * (n + 2) ^ (Eq + 3 * Ea) + 2 := by rw [show (2 : Nat) * 3 = 6 from rfl, Nat.pow_add]
        _ ≤ 8 * (n + 2) ^ (Eq + 3 * Ea) := by omega
    have h2q : 2 * qVal ≤ 2 * (n + 2) ^ Eq := Nat.mul_le_mul_left 2 hqBd
    calc 2 * qVal * ((Nat.log2 qVal + 1) * (aVal * aVal * (2 * aVal + 1)) + 2)
        ≤ (2 * (n + 2) ^ Eq) * (8 * (n + 2) ^ (Eq + 3 * Ea)) := Nat.mul_le_mul h2q hIn
      _ = (2 * 8) * ((n + 2) ^ Eq * (n + 2) ^ (Eq + 3 * Ea)) := by ac_rfl
      _ = 16 * (n + 2) ^ (2 * Eq + 3 * Ea) := by
          rw [show (2 : Nat) * 8 = 16 from rfl, ← Nat.pow_add,
            show Eq + (Eq + 3 * Ea) = 2 * Eq + 3 * Ea by omega]

private theorem compileSOWitNC2_spec (n E D : Nat) (hE : 1 ≤ E) :
    ∀ (w : SOWitCN .vnc2) (lenEnv : Nat → Nat) (sWires : List (Nat × List Nat))
      (gs : List NC2Gate) (x : Word) (σ : Nat → Word),
      (∀ X, lenEnv X ≤ (n + 2) ^ E) →
      (∀ U, (σ U).length = lenEnv U) →
      nc2GatesValid n gs → nc2DepthBound D gs →
      nc2StaticEnvInv n D gs sWires lenEnv →
      nc2SemEnvOk n gs sWires x σ →
      let Dnew := D + sowitDepthCoeff E w * (Nat.log2 (n + 2)) ^ 2
      let res := compileSOWitNC2 n lenEnv sWires w gs
      ∃ sfx, res.1 = gs ++ sfx ∧
        sfx.length ≤ sowitSizeA E w * (n + 2) ^ sowitSizeK E w ∧
        nc2GatesValid n res.1 ∧
        nc2DepthBound Dnew res.1 ∧
        nc2WireListInv Dnew res.1 res.2 ∧
        res.2.map (OracleCircuit.lookup (nc2EvalGates x res.1 [])) = w.eval (fun _ => 0) σ := by
  intro w
  induction w generalizing E D with
  | constFalse t =>
      intro lenEnv sWires gs x σ _ hσ hv hd hst hsem
      dsimp only [compileSOWitNC2, sowitDepthCoeff, sowitSizeA, sowitSizeK, SOWitCN.eval]
      rcases hst with ⟨h2, hd0, _, _⟩
      rcases hsem with ⟨h0, _, _⟩
      have hσLen : (fun U => (σ U).length) = lenEnv := funext hσ
      refine ⟨[], by simp, by simp, hv, by simpa using hd, fun u hu => ?_, ?_⟩
      · rcases List.mem_replicate.mp hu with ⟨_, rfl⟩; exact ⟨by omega, by simpa using hd0⟩
      · rw [List.map_replicate, h0]; dsimp only [NumTerm.eval]; rw [hσLen]
  | strVarClamp Z t =>
      intro lenEnv sWires gs x σ _ hσ hv hd hst hsem
      dsimp only [compileSOWitNC2, sowitDepthCoeff, sowitSizeA, sowitSizeK, SOWitCN.eval]
      have hσLen : (fun U => (σ U).length) = lenEnv := funext hσ
      obtain ⟨_, hinvC, hevC⟩ := nc2ClampWires_spec D gs (nc2LookupSWires sWires n Z) x (σ Z)
        (t.evalLen (fun _ => 0) lenEnv) hst.1 hst.2.1 hsem.1 (hst.2.2.2 Z).2
        (nc2SWiresMapEq hσ hst hsem Z)
      refine ⟨[], by simp, by simp, hv, by simpa using hd, by simpa using hinvC, ?_⟩
      rw [hevC]; dsimp only [NumTerm.eval]; rw [hσLen]
  | strDef F =>
      intro lenEnv sWires gs x σ hLen hσ hv hd hst hsem
      dsimp only [compileSOWitNC2, sowitDepthCoeff, sowitSizeA, sowitSizeK, SOWitCN.eval]
      let E' := E * F.lenTerm.polyExp
      have hE' : 1 ≤ E' := Nat.mul_pos hE F.lenTerm.polyExp_pos
      have hEE' : E ≤ E' := Nat.le_mul_of_pos_right E F.lenTerm.polyExp_pos
      have hLen' : ∀ X, lenEnv X ≤ (n + 2) ^ E' := fun X =>
        Nat.le_trans (hLen X) (Nat.pow_le_pow_right (by omega) hEE')
      let L := F.lenTerm.evalLen (fun _ => 0) lenEnv
      have hLBd : L ≤ (n + 2) ^ E' := evalLen_pow_bound n E hE lenEnv hLen F.lenTerm
      let Dnew := D + sigmaB0DepthCoeff E' F.bitForm * Nat.log2 (n + 2)
      let gStep := sigmaB0SizeA E' F.bitForm * (n + 2) ^ sigmaB0SizeK E' F.bitForm
      obtain ⟨sfx, hgs, hlen, hv', hd', hinv', hev⟩ := nc2MapAccum_spec n D Dnew gStep x
        (fun i gsCur => compileSigmaB0NC2 n lenEnv sWires (updateEnv (fun _ => 0) F.bitVar i) F.bitForm gsCur)
        (fun i => satSigmaB0 (updateEnv (fun _ => 0) F.bitVar i) σ F.bitForm)
        (List.range L) gs hv hd (fun i gsCur Dcur hi hDc hvC hdC ⟨sfx0, hsfx0⟩ => by
          have hiLt : i < L := List.mem_range.mp hi
          have hρi : ∀ v, updateEnv (fun _ => 0) F.bitVar i v ≤ (n + 2) ^ E' := fun v => by
            by_cases hvb : v = F.bitVar
            · subst hvb; rw [updateEnv_same]; exact Nat.le_trans (Nat.le_of_lt hiLt) hLBd
            · rw [updateEnv_ne _ _ hvb]; exact Nat.zero_le _
          have hstC : nc2StaticEnvInv n D gsCur sWires lenEnv := by
            rw [hsfx0]; exact nc2StaticEnvInv_append (Nat.le_refl D) hst
          have hsemC : nc2SemEnvOk n gsCur sWires x σ := by
            rw [hsfx0]; exact nc2SemEnvOk_append hst hsem hσ
          exact compileSigmaB0NC2_spec n lenEnv sWires E' D Dcur hE' hDc F.bitForm
            (updateEnv (fun _ => 0) F.bitVar i) gsCur x σ hLen' hρi hσ hvC hdC hstC hsemC)
      have hDle : Dnew ≤ D + sigmaB0DepthCoeff E' F.bitForm * (Nat.log2 (n + 2)) ^ 2 := by
        dsimp only [Dnew]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (log2_le_sq_cn n)) D
      refine ⟨sfx, hgs, ?_, hv', nc2DepthBound_mono (max_le (le_trans (Nat.le_add_right _ _) (by omega)) hDle) hd',
        nc2WireListInv_mono hDle hinv', ?_⟩
      · have h1 : sfx.length ≤ (n + 2) ^ E' * (sigmaB0SizeA E' F.bitForm * (n + 2) ^ sigmaB0SizeK E' F.bitForm) :=
          Nat.le_trans hlen (by rw [List.length_range]; exact Nat.mul_le_mul_right _ hLBd)
        calc sfx.length ≤ (n + 2) ^ E' * (sigmaB0SizeA E' F.bitForm * (n + 2) ^ sigmaB0SizeK E' F.bitForm) := h1
          _ = sigmaB0SizeA E' F.bitForm * ((n + 2) ^ E' * (n + 2) ^ sigmaB0SizeK E' F.bitForm) := by ac_rfl
          _ = sigmaB0SizeA E' F.bitForm * (n + 2) ^ (E' + sigmaB0SizeK E' F.bitForm) := by rw [Nat.pow_add]
      · have hEval : F.lenTerm.eval (fun _ => 0) σ = L := by dsimp only [L, NumTerm.eval]; rw [funext hσ]
        dsimp only [SigmaB0StrDef.eval]; rw [hev, hEval]
  | ite cond t w₁ w₂ ih₁ ih₂ =>
      intro lenEnv sWires gs x σ hLen hσ hv hd hst hsem
      dsimp only [compileSOWitNC2, sowitDepthCoeff, sowitSizeA, sowitSizeK, SOWitCN.eval]
      obtain ⟨sfxC, hgsC, hlenC, hwC, hdC, hvC, hdbC, hevC⟩ :=
        compileSigmaB0NC2_spec n lenEnv sWires E D D hE (le_refl D) cond (fun _ => 0) gs x σ
          hLen (fun _ => Nat.zero_le _) hσ hv hd hst hsem
      let pC := compileSigmaB0NC2 n lenEnv sWires (fun _ => 0) cond gs
      let D1 := D + sigmaB0DepthCoeff E cond * (Nat.log2 (n + 2)) ^ 2
      have hDCle : D + sigmaB0DepthCoeff E cond * Nat.log2 (n + 2) ≤ D1 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (log2_le_sq_cn n)) D
      have hst1 := nc2StaticEnvInv_append (by omega : D ≤ D1) (sfx := sfxC) hst
      have hsem1 := nc2SemEnvOk_append hst hsem hσ (sfx := sfxC)
      rw [← hgsC] at hst1 hsem1
      have hdb1 : nc2DepthBound D1 pC.1 := nc2DepthBound_mono (max_le (by omega : D ≤ D1) hDCle) hdbC
      obtain ⟨sfxB, hgsB, hlenB, hvB, hdbB, hinvB, hevB⟩ :=
        nc2IteBranch_spec n E D1 hE lenEnv sWires pC.1 x σ pC.2
          (satSigmaB0 (fun _ => 0) σ cond) t w₁ w₂ hLen hσ hst1 hsem1 ⟨hwC, Nat.le_trans hdC hDCle⟩
          hevC (ih₁ E D1 hE lenEnv sWires pC.1 x σ hLen hσ hvC hdb1 hst1 hsem1)
          (fun hv1 hdb1' hst2 hsem2 => ih₂ E _ hE lenEnv sWires _ x σ hLen hσ hv1 hdb1' hst2 hsem2)
      have hDtot : D1 + (sowitDepthCoeff E w₁ + sowitDepthCoeff E w₂ + 2) * (Nat.log2 (n + 2)) ^ 2 ≤
          D + (sigmaB0DepthCoeff E cond + sowitDepthCoeff E w₁ + sowitDepthCoeff E w₂ + 2) *
            (Nat.log2 (n + 2)) ^ 2 := by dsimp only [D1]; simp only [Nat.add_mul]; omega
      refine ⟨sfxC ++ sfxB, by rw [hgsB, hgsC, List.append_assoc], ?_, hvB,
        nc2DepthBound_mono hDtot hdbB, nc2WireListInv_mono hDtot hinvB, hevB⟩
      · let kAll := max (max (sigmaB0SizeK E cond) (sowitSizeK E w₁)) (max (sowitSizeK E w₂) (E * t.polyExp))
        have hc' : sfxC.length ≤ sigmaB0SizeA E cond * (n + 2) ^ kAll :=
          Nat.le_trans hlenC (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (le_trans (le_max_left _ _) (le_max_left _ _))))
        have hkMax : max (max (sowitSizeK E w₁) (sowitSizeK E w₂)) (E * t.polyExp) ≤ kAll :=
          max_le (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
            (le_trans (le_max_left _ _) (le_max_right _ _))) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hb' : sfxB.length ≤ (sowitSizeA E w₁ + sowitSizeA E w₂ + 4) * (n + 2) ^ kAll :=
          Nat.le_trans hlenB (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hkMax))
        rw [List.length_append]
        refine Nat.le_trans (Nat.add_le_add hc' hb') ?_
        dsimp only [kAll]; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  | iteSat Y cand φ t w₁ w₂ ihC ih₁ ih₂ =>
      intro lenEnv sWires gs x σ hLen hσ hv hd hst hsem
      dsimp only [compileSOWitNC2, sowitDepthCoeff, sowitSizeA, sowitSizeK, SOWitCN.eval]
      obtain ⟨sfxCa, hgsCa, hlenCa, hvCa, hdbCa, hinvCa, hevCa⟩ :=
        ihC E D hE lenEnv sWires gs x σ hLen hσ hv hd hst hsem
      let pCand := compileSOWitNC2 n lenEnv sWires cand gs
      let Dca := D + sowitDepthCoeff E cand * (Nat.log2 (n + 2)) ^ 2
      have hstCa := nc2StaticEnvInv_append (by omega : D ≤ Dca) (sfx := sfxCa) hst
      have hsemCa := nc2SemEnvOk_append hst hsem hσ (sfx := sfxCa)
      rw [← hgsCa] at hstCa hsemCa
      obtain ⟨hEc, hLenY, hσY, hstY, hsemY⟩ :=
        nc2ExtendEnv_spec n E Dca hE lenEnv sWires pCand.1 x σ Y cand pCand.2 hLen hσ hstCa hsemCa hinvCa hevCa
      let Ec := E * cand.lenTerm.polyExp
      let lenEnvY := updateEnv lenEnv Y (cand.lenTerm.evalLen (fun _ => 0) lenEnv)
      let σY := updateEnv σ Y (cand.eval (fun _ => 0) σ)
      obtain ⟨sfxP, hgsP, hlenP, hwP, hdP, hvP, hdbP, hevP⟩ :=
        compileSigmaB0NC2_spec n lenEnvY ((Y, pCand.2) :: sWires) Ec Dca Dca hEc (le_refl Dca)
          φ (fun _ => 0) pCand.1 x σY hLenY (fun _ => Nat.zero_le _) hσY hvCa hdbCa hstY hsemY
      let pPhi := compileSigmaB0NC2 n lenEnvY ((Y, pCand.2) :: sWires) (fun _ => 0) φ pCand.1
      let Dphi := Dca + sigmaB0DepthCoeff Ec φ * (Nat.log2 (n + 2)) ^ 2
      have hDPhiLe : Dca + sigmaB0DepthCoeff Ec φ * Nat.log2 (n + 2) ≤ Dphi :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (log2_le_sq_cn n)) Dca
      have hst1 := nc2StaticEnvInv_append (by omega : Dca ≤ Dphi) (sfx := sfxP) hstCa
      have hsem1 := nc2SemEnvOk_append hstCa hsemCa hσ (sfx := sfxP)
      rw [← hgsP] at hst1 hsem1
      have hdb1 : nc2DepthBound Dphi pPhi.1 := nc2DepthBound_mono (max_le (by omega : Dca ≤ Dphi) hDPhiLe) hdbP
      obtain ⟨sfxB, hgsB, hlenB, hvB, hdbB, hinvB, hevB⟩ :=
        nc2IteBranch_spec n E Dphi hE lenEnv sWires pPhi.1 x σ pPhi.2
          (satSigmaB0 (fun _ => 0) σY φ) t w₁ w₂ hLen hσ hst1 hsem1 ⟨hwP, Nat.le_trans hdP hDPhiLe⟩
          hevP (ih₁ E Dphi hE lenEnv sWires pPhi.1 x σ hLen hσ hvP hdb1 hst1 hsem1)
          (fun hv1 hdb1' hst2 hsem2 => ih₂ E _ hE lenEnv sWires _ x σ hLen hσ hv1 hdb1' hst2 hsem2)
      have hDtot : Dphi + (sowitDepthCoeff E w₁ + sowitDepthCoeff E w₂ + 2) * (Nat.log2 (n + 2)) ^ 2 ≤
          D + (sowitDepthCoeff E cand + sigmaB0DepthCoeff Ec φ +
            sowitDepthCoeff E w₁ + sowitDepthCoeff E w₂ + 2) * (Nat.log2 (n + 2)) ^ 2 := by
        dsimp only [Dphi, Dca]; simp only [Nat.add_mul]; omega
      refine ⟨sfxCa ++ sfxP ++ sfxB, by rw [hgsB, hgsP, hgsCa]; simp [List.append_assoc], ?_, hvB,
        nc2DepthBound_mono hDtot hdbB, nc2WireListInv_mono hDtot hinvB,
        by dsimp only [σY] at hevB; exact hevB⟩
      · let kAll := max (max (sowitSizeK E cand) (sigmaB0SizeK Ec φ))
          (max (max (sowitSizeK E w₁) (sowitSizeK E w₂)) (E * t.polyExp))
        have hca' : sfxCa.length ≤ sowitSizeA E cand * (n + 2) ^ kAll :=
          Nat.le_trans hlenCa (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (le_trans (le_max_left _ _) (le_max_left _ _))))
        have hp' : sfxP.length ≤ sigmaB0SizeA Ec φ * (n + 2) ^ kAll :=
          Nat.le_trans hlenP (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (le_trans (le_max_right _ _) (le_max_left _ _))))
        have hb' : sfxB.length ≤ (sowitSizeA E w₁ + sowitSizeA E w₂ + 4) * (n + 2) ^ kAll :=
          Nat.le_trans hlenB (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
        simp only [List.length_append]
        refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add hca' hp') hb') ?_
        dsimp only [kAll, Ec]; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  | letStr Z t _ g body ihG ihB =>
      intro lenEnv sWires gs x σ hLen hσ hv hd hst hsem
      dsimp only [compileSOWitNC2, sowitDepthCoeff, sowitSizeA, sowitSizeK, SOWitCN.eval]
      obtain ⟨sfxG, hgsG, hlenG, hvG, hdbG, hinvG, hevG⟩ :=
        ihG E D hE lenEnv sWires gs x σ hLen hσ hv hd hst hsem
      let pg := compileSOWitNC2 n lenEnv sWires g gs
      let Dg := D + sowitDepthCoeff E g * (Nat.log2 (n + 2)) ^ 2
      have hstG := nc2StaticEnvInv_append (by omega : D ≤ Dg) (sfx := sfxG) hst
      have hsemG := nc2SemEnvOk_append hst hsem hσ (sfx := sfxG)
      rw [← hgsG] at hstG hsemG
      obtain ⟨hEg, hLenZ, hσZ, hstZ, hsemZ⟩ :=
        nc2ExtendEnv_spec n E Dg hE lenEnv sWires pg.1 x σ Z g pg.2 hLen hσ hstG hsemG hinvG hevG
      let Eg := E * g.lenTerm.polyExp
      let lenEnvZ := updateEnv lenEnv Z (g.lenTerm.evalLen (fun _ => 0) lenEnv)
      let σZ := updateEnv σ Z (g.eval (fun _ => 0) σ)
      obtain ⟨sfxB, hgsB, hlenB, hvB, hdbB, hinvB, hevB⟩ :=
        ihB Eg Dg hEg lenEnvZ ((Z, pg.2) :: sWires) pg.1 x σZ hLenZ hσZ hvG hdbG hstZ hsemZ
      let pb := compileSOWitNC2 n lenEnvZ ((Z, pg.2) :: sWires) body pg.1
      let Db := Dg + sowitDepthCoeff Eg body * (Nat.log2 (n + 2)) ^ 2
      have hstZ_B := nc2StaticEnvInv_append (by omega : Dg ≤ Db) (sfx := sfxB) hstZ
      have hsemZ_B := nc2SemEnvOk_append hstZ hsemZ hσZ (sfx := sfxB)
      rw [← hgsB] at hstZ_B hsemZ_B
      obtain ⟨_, hinvC, hevC⟩ := nc2ClampWires_spec Db pb.1 pb.2 x (body.eval (fun _ => 0) σZ)
        (t.evalLen (fun _ => 0) lenEnv) hstZ_B.1 hstZ_B.2.1 hsemZ_B.1 hinvB hevB
      have hDtot : Db ≤ D + (sowitDepthCoeff E g + sowitDepthCoeff Eg body) * (Nat.log2 (n + 2)) ^ 2 := by
        dsimp only [Db, Dg]; rw [Nat.add_mul]; omega
      refine ⟨sfxG ++ sfxB, by rw [hgsB, hgsG, List.append_assoc], ?_, hvB,
        nc2DepthBound_mono hDtot hdbB, nc2WireListInv_mono hDtot hinvC, ?_⟩
      · let kAll := max (sowitSizeK E g) (sowitSizeK Eg body)
        have hg' : sfxG.length ≤ sowitSizeA E g * (n + 2) ^ kAll :=
          Nat.le_trans hlenG (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
        have hb' : sfxB.length ≤ sowitSizeA Eg body * (n + 2) ^ kAll :=
          Nat.le_trans hlenB (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
        rw [List.length_append, Nat.add_mul]; dsimp only [kAll, Eg] at hg' hb' ⊢; omega
      · have hTev : t.eval (fun _ => 0) σ = t.evalLen (fun _ => 0) lenEnv := by
          dsimp only [NumTerm.eval]; rw [funext hσ]
        rw [hevC, hTev]
  | matPow _ Evar aTerm qTerm =>
      intro lenEnv sWires gs x σ hLen hσ hv hd hst hsem
      dsimp only [compileSOWitNC2, sowitDepthCoeff, sowitSizeA, sowitSizeK, SOWitCN.eval]
      let aVal := aTerm.evalLen (fun _ => 0) lenEnv
      let qVal := qTerm.evalLen (fun _ => 0) lenEnv
      obtain ⟨heLen, heInv, heMap⟩ := nc2ClampWires_spec D gs (nc2LookupSWires sWires n Evar)
        x (σ Evar) (aVal * aVal) hst.1 hst.2.1 hsem.1 (hst.2.2.2 Evar).2 (nc2SWiresMapEq hσ hst hsem Evar)
      have heAgree : ∀ m < aVal * aVal,
          OracleCircuit.lookup (nc2EvalGates x gs [])
            ((nc2ClampWires (nc2LookupSWires sWires n Evar) (aVal * aVal)).getD m 0) =
            OracleCircuit.lookup (σ Evar) m := fun m hmLt => by
        rw [nc2Lookup_wire_getD (dflt := 0) heMap (by rw [padToLen_length]; exact hmLt)]
        exact padToLen_lookup (σ Evar) hmLt
      rcases nc2MatPowTable_spec n (σ Evar) aVal qVal D D x gs
        (nc2ClampWires (nc2LookupSWires sWires n Evar) (aVal * aVal))
        heLen hv hd (le_refl D) heInv heAgree with ⟨sfx, hgs, hlen, hv', hd', hinv', hev⟩
      obtain ⟨hDmp, hAll⟩ := nc2MatPowBounds n (E * aTerm.polyExp) (E * qTerm.polyExp) aVal qVal
        (evalLen_pow_bound n E hE lenEnv hLen aTerm) (evalLen_pow_bound n E hE lenEnv hLen qTerm)
      refine ⟨sfx, hgs, Nat.le_trans hlen hAll, hv',
        nc2DepthBound_mono (max_le (Nat.le_add_right _ _) (Nat.add_le_add_left hDmp D)) hd',
        nc2WireListInv_mono (Nat.add_le_add_left hDmp D) hinv', ?_⟩
      have hσLen : (fun U => (σ U).length) = lenEnv := funext hσ
      have haEq : aTerm.eval (fun _ => 0) σ = aVal := by dsimp only [aVal, NumTerm.eval]; rw [hσLen]
      have hqEq : qTerm.eval (fun _ => 0) σ = qVal := by dsimp only [qVal, NumTerm.eval]; rw [hσLen]
      rw [hev, haEq, hqEq]
  | numOnes hT _ _ _ | bfv hT _ | path hT _ _ _ | conn hT _ _ _
  | iterHead hT _ _ _ _ _ _ _ _ | iterTail hT _ _ _ _ _ _ _ _ _ _ _ => exact absurd hT (by decide)

/-- **`VNC²` Witnessing Theorem:** Every `SOWitCN .vnc2` witness DAG is witnessable in
polynomial-size, `O(log² n)`-depth `NC²` circuits. -/
theorem vnc2_witnessing_in_NC2 (w : SOWitCN .vnc2) :
    NC2Witnessable (fun x => w.eval (fun _ => 0) (singleStr x))
      (closedNumTermLenFn w.lenTerm) := by
  let lenFn := closedNumTermLenFn w.lenTerm
  let c := sowitDepthCoeff 1 w
  let A := 1 + sowitSizeA 1 w
  let k := max 1 (sowitSizeK 1 w)
  let C : Nat → Nat → NC2Circuit := fun n i =>
    let res := compileSOWitNC2 n (singleLen n) [] w (nc2InitGates n)
    { varCount := n, gates := res.1, output := res.2.getD i 0 }
  have hLenG : ∀ x : Word, (w.eval (fun _ => 0) (singleStr x)).length = lenFn x.length := fun x => by
    rw [SOWitCN.eval_length, NumTerm.eval, singleStr_len]; rfl
  refine ⟨hLenG, c, 0, A, k, C, fun n i hi => ?_⟩
  have hx0Len : (List.replicate n false).length = n := List.length_replicate
  obtain ⟨hst0, hsem0⟩ := nc2EnvInit n (List.replicate n false) hx0Len
  obtain ⟨sfx0, hgs0, hlen0, hv0, hd0, hinv0, hev0⟩ := compileSOWitNC2_spec n 1 0 (le_refl 1)
    w (singleLen n) [] (nc2InitGates n) (List.replicate n false) (singleStr (List.replicate n false))
    (fun X => by dsimp only [singleLen]; by_cases hX : X = 0 <;> simp [hX])
    (fun U => by simp only [singleStr, singleLen]; by_cases hU : U = 0 <;> simp [hU, hx0Len])
    (nc2InitGates_valid n n (le_refl n)) (nc2InitGates_depth n) hst0 hsem0
  have hResLen : (compileSOWitNC2 n (singleLen n) [] w (nc2InitGates n)).2.length = lenFn n := by
    have hl := congrArg List.length hev0
    rw [List.length_map, hLenG, List.length_replicate] at hl
    exact hl
  have hiRes : i < (compileSOWitNC2 n (singleLen n) [] w (nc2InitGates n)).2.length := hResLen ▸ hi
  have hOutMem : (C n i).output ∈ (compileSOWitNC2 n (singleLen n) [] w (nc2InitGates n)).2 := by
    dsimp only [C]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiRes, Option.getD_some]
    exact List.getElem_mem hiRes
  refine ⟨⟨(hinv0 _ hOutMem).1, hv0⟩, rfl, ?_, ?_, fun x hx => ?_⟩
  · dsimp only [NC2Circuit.depth, C, c]
    rw [Nat.add_zero]
    simpa only [Nat.zero_add] using nc2MaxDepth_le_of_bound _ _ hd0
  · dsimp only [C]
    rw [hgs0, List.length_append, nc2InitGates_length]
    have h1 : 2 + n ≤ 1 * (n + 2) ^ k := by
      rw [Nat.one_mul]
      exact Nat.le_trans (by simp only [Nat.pow_one]; omega : 2 + n ≤ (n + 2) ^ 1)
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have h2 : sfx0.length ≤ sowitSizeA 1 w * (n + 2) ^ k :=
      Nat.le_trans hlen0 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
    dsimp only [A]; rw [Nat.add_mul]; omega
  · obtain ⟨hstx, hsemx⟩ := nc2EnvInit n x hx
    obtain ⟨_, _, _, _, _, _, hevx⟩ := compileSOWitNC2_spec n 1 0 (le_refl 1)
      w (singleLen n) [] (nc2InitGates n) x (singleStr x)
      (fun X => by dsimp only [singleLen]; by_cases hX : X = 0 <;> simp [hX])
      (fun U => by simp only [singleStr, singleLen]; by_cases hU : U = 0 <;> simp [hU, hx])
      (nc2InitGates_valid n n (le_refl n)) (nc2InitGates_depth n) hstx hsemx
    dsimp only [NC2Circuit.eval, C]
    exact nc2Lookup_wire_getD (dflt := 0) hevx (by rw [hLenG, hx]; exact hi)

/-- **`VNC² → NC²` Soundness Theorem:** Every language `Σ^B_1`-provably defined in `VNC²` lies in
`InNC2Circuit`. -/
theorem vnc2_defines_to_inNC2Circuit {L : Word → Bool} (hdef : ProvablyDefinesLangCN .vnc2 L) :
    InNC2Circuit L := by
  obtain ⟨lenTerm, outTerm, φ, _, _, _, _, ⟨π⟩, hcorr⟩ := hdef
  obtain ⟨W, hW⟩ := extractSOWitnessCN π
  rcases W with ⟨⟨w, hwlen⟩, _⟩
  have hsatW : ∀ x : Word,
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (w.eval (fun _ => 0) (singleStr x))) φ =
        true := fun x => by
    have hsat := hW (fun _ => 0) (singleStr x) (fun _ h => by cases h) (fun _ h => by cases h)
    dsimp only [satSOWitListCN] at hsat
    exact hsat.resolve_right False.elim
  let idxFn : Nat → Nat := fun n => outTerm.evalLen (fun _ => 0) (singleLen n)
  have hL : ∀ x : Word,
      OracleCircuit.lookup (w.eval (fun _ => 0) (singleStr x)) (idxFn x.length) = L x := fun x => by
    have hIdx : idxFn x.length = outTerm.eval (fun _ => 0) (singleStr x) := by
      dsimp only [idxFn, NumTerm.eval]; rw [singleStr_len]
    rw [hIdx]
    exact hcorr x (w.eval (fun _ => 0) (singleStr x))
      (by rw [SOWitCN.eval_length, hwlen]) (hsatW x)
  have hIn := nc2Witnessable_lookup_inNC2Circuit (idxFn := idxFn) (vnc2_witnessing_in_NC2 w)
  exact (congrArg InNC2Circuit (funext hL)).mp hIn

end PNP.VLVNLSecondOrder
