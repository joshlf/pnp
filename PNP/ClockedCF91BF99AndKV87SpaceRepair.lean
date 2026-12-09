/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CF91A5CommutatorAndSafeStorageCore
import PNP.BF99OneSidedTwoSidedCore
import PNP.BF99BPPInPRPSeparationCore
import PNP.KV87ProbSpaceAndConstructibilityCore
import PNP.KV87MonteCarloSpaceSeparationCore
import PNP.CKSAlternatingTMCore
import PNP.HeytingFPBinaryBridge
import PNP.ClockedFL93LogSpaceArithCore

/-!
# Clocked Space-Bounded Repairs: Cai–Furst (1991), Buhrman–Fortnow (1999) Refutation, and Karpinski–Verbeek (1987)

This module establishes additive soundness refutations of unclocked complexity-class definitions
and re-anchors the Cai–Furst (1991) constant-width bottleneck characterization and the
Karpinski–Verbeek (1987) Monte Carlo space hierarchy over strictly `Type 0`, `Countable`,
non-collapsed clocked machine carriers.

Primary archival references:
- Jin-Yi Cai and Merrick Furst, *"PSPACE Survives Constant-Width Bottlenecks"*, *Internat. J.
  Found. Comput. Sci.* **2**(1):67-76 (1991), `doi:10.1142/s0129054191000054`.
- Harry Buhrman and Lance Fortnow, *"One-Sided Versus Two-Sided Error in Probabilistic
  Computation"*, *STACS 1999*, LNCS 1563, pp. 100-109, `doi:10.1007/3-540-49116-3_9`.
- Marek Karpinski and Rutger Verbeek, *"On the Monte Carlo space constructible functions and
  separation results for probabilistic complexity classes"*, *Inform. and Comput.*
  **75**(2):178-189 (1987), `doi:10.1016/0890-5401(87)90057-5`.

## Main Results

1. **Additive Soundness Refutations (`Section 1`):**
   - `cf91_unclocked_inPSPACE_collapses_all` and `cf91_unclocked_inUniformBottleneck_collapses_all`:
     proves that every language `L : List Bool → Bool` unconditionally satisfies the unclocked
     `InPSPACE L`, `InUniformBottleneck W L`, and `InUniformPermBottleneck W L` (`2 ≤ W`) in
     `PNP.CF91A5CommutatorAndSafeStorageCore`.
   - `bf99_unclocked_inP_collapses_all`: proves that for every oracle `A` and language `L`, all
     eight unclocked classes (`InP`, `InRP`, `InCoRP`, `InZPP`, `InBPP`, `InNP`, `InSigma2`,
     `InPi2`) in `PNP.BF99OneSidedTwoSidedCore` collapse to every language.
   - `kv87_hdiag_uninhabitable_of_unbounded` and `kv87_hdiag_uninhabitable_eq`: proves via an exact
     `ℚ` liar-paradox argument that the unguarded diagonalization hypothesis `hdiag` in
     `PNP.KV87MonteCarloSpaceSeparationCore.kv87_mc_space_hierarchy` is uninhabitable (`False`) for
     every monotone unbounded `g` and unbounded `f` (including `f = g`).
2. **Repaired Overhead-Guarded `KV87` Monte Carlo Space Hierarchy (`Section 2`):**
   - Defines strictly `Type 0`, `Countable` canonical probabilistic space machines
     `CanonicalPSpaceTM` embedding into `PackedPSpaceTM`.
   - Defines `kvDiagLangRepaired` and `kvDiagProgramRepaired` guarded by `SpaceLittleO f g` and
     explicit simulation overhead `overhead e ≥ 2`.
   - Constructively inhabits the repaired diagonalization hypothesis via zero-recursion `diag0Program`
     and `enumRepaired` (`enumRepaired 0 = kvDiagProgramRepaired enumRepaired overhead f g`),
     proving `clocked_kv87_mc_space_hierarchy` with an explicit `Nonempty` witness for all hypotheses,
     alongside the concrete `PSpaceTM` universal-simulator bridge and `kvWitnessLang` separation.
3. **Repaired Clocked `CF91` Core (`Section 3`):**
   - Defines `InClockedPSPACE` over `PNP.CKSAlternatingTMCore.DSPACE` and strictly `Type 0`,
     `Countable` `ClockedUniformBottleneckMachine W` / `ClockedUniformPermBottleneckMachine W`
     backed by physical `PNP.BinaryMachine.Program` transducers (`BMPolyTimeFn` / `CorePolyTimeFn`),
     with countable anti-collapse witnesses (`∃ L, ¬ InClockedPSPACE L ∧ ¬ InClockedUniformBottleneck W L`)
     and width-monotonicity lifting (`inClockedUniformBottleneck_mono`,
     `inClockedUniformPermBottleneck_mono`).
   - Direction 1 (`clocked_cf91_bottleneck_subset_pspace`) is proved in
     `PNP.ClockedCF91BottleneckToPSpaceCore`, and Direction 2 plus the full equivalence,
     `TQBF` membership, and `S₄` sharpness bridge are proved in
     `PNP.ClockedCF91PSpaceEquivTheorem`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedCF91BF99AndKV87SpaceRepair

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word pairWord unpairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (BMPolyTimeFn BMTransducerWitness evalTransducer CorePolyTimeFn CorePolyWitness
    corePolyTimeFn_iff_bmPolyTimeFn core_id core_const core_consBit core_headBit core_tailW
    core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
    core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool)

/-! ## Section 1: Additive Soundness Refutations (`CF91`, `BF99`, `KV87`) -/

section AdditiveRefutations

/-- Every language `L : List Bool → Bool` unconditionally inhabits the unclocked
`PNP.CF91A5CommutatorAndSafeStorageCore.InPSPACE` predicate via a zero-bit `Unit` state machine
embedding `L x` directly inside `accept`. -/
theorem cf91_unclocked_inPSPACE_collapses_all (L : List Bool → Bool) :
    PNP.CF91A5CommutatorAndSafeStorageCore.InPSPACE L := by
  refine ⟨{
    spaceBound := fun _ => 0
    spaceBound_poly := PNP.CF91A5CommutatorAndSafeStorageCore.polyBounded_const 0
    expBound := fun _ => 0
    expBound_poly := PNP.CF91A5CommutatorAndSafeStorageCore.polyBounded_const 0
    Cfg := fun _ => Unit
    encode := fun _ _ => []
    decode := fun _ _ => some ()
    encode_length := fun _ _ => rfl
    decode_encode := fun _ _ => rfl
    init := fun _ => ()
    step := fun _ _ => ()
    accept := fun x _ => L x
  }, fun x => rfl⟩

/-- Every language `L : List Bool → Bool` unconditionally inhabits the unclocked
`PNP.CF91A5CommutatorAndSafeStorageCore.InUniformPermBottleneck W` predicate for every `W ≥ 2`
via a single-pass `Equiv.swap 0 1` machine embedding `L x` directly inside `passInit`. -/
theorem cf91_unclocked_inUniformPermBottleneck_collapses_all (W : ℕ) (hW : 2 ≤ W)
    (L : List Bool → Bool) :
    PNP.CF91A5CommutatorAndSafeStorageCore.InUniformPermBottleneck W L := by
  let q0 : Fin W := ⟨0, by omega⟩
  let q1 : Fin W := ⟨1, by omega⟩
  let sw : Equiv.Perm (Fin W) := Equiv.swap q0 q1
  let passE : PNP.CF91A5CommutatorAndSafeStorageCore.PassEvaluator W := {
    passSpace := fun _ => Nat.size W
    passSpace_poly := PNP.CF91A5CommutatorAndSafeStorageCore.polyBounded_const (Nat.size W)
    passSteps := fun _ => 0
    passSteps_poly := PNP.CF91A5CommutatorAndSafeStorageCore.polyBounded_const 0
    State := fun _ => Fin W
    encode := fun _ q => PNP.CF91A5CommutatorAndSafeStorageCore.natToBits (Nat.size W) q.val
    decode := fun _ bs =>
      let v := PNP.CF91A5CommutatorAndSafeStorageCore.bitsToNat bs
      if hv : v < W then some ⟨v, hv⟩ else none
    encode_length := fun _ q =>
      PNP.CF91A5CommutatorAndSafeStorageCore.natToBits_length (Nat.size W) q.val
    decode_encode := fun _ q => by
      have hlt : q.val < 2 ^ Nat.size W :=
        lt_trans q.isLt (PNP.CF91A5CommutatorAndSafeStorageCore.lt_two_pow_size W)
      simp [PNP.CF91A5CommutatorAndSafeStorageCore.bitsToNat_natToBits_of_lt hlt, q.isLt]
    passInit := fun x _ q => if L x then sw q else q
    passNext := fun _ _ q => q
    passOut := fun _ q => q
  }
  refine ⟨{
    base := {
      expBound := fun _ => 0
      expBound_poly := PNP.CF91A5CommutatorAndSafeStorageCore.polyBounded_const 0
      numPasses := fun _ => 1
      numPasses_le := fun _ => by norm_num
      init := q0
      accept := fun q => decide (q = q1)
      passEval := passE
    }
    stepPerm := fun x _ => if L x then sw else 1
    passEval_eq_perm := fun x t q => by
      unfold PNP.CF91A5CommutatorAndSafeStorageCore.PassEvaluator.eval
      dsimp only [passE]
      cases hL : L x <;> simp [hL]
  }, fun x => by
    unfold PNP.CF91A5CommutatorAndSafeStorageCore.UniformPermBottleneckMachine.run
    unfold PNP.CF91A5CommutatorAndSafeStorageCore.UniformBottleneckMachine.run
    unfold PNP.CF91A5CommutatorAndSafeStorageCore.runBottleneck
    unfold PNP.CF91A5CommutatorAndSafeStorageCore.PassEvaluator.eval
    dsimp only [passE]
    have hne : q0 ≠ q1 := by
      intro h; have := congrArg Fin.val h; simp [q0, q1] at this
    cases hL : L x
    · simp [PNP.CF91A5CommutatorAndSafeStorageCore.runBottleneck, hne]
    · simp [PNP.CF91A5CommutatorAndSafeStorageCore.runBottleneck, sw, Equiv.swap_apply_left]⟩

/-- Every language `L : List Bool → Bool` unconditionally inhabits the unclocked
`PNP.CF91A5CommutatorAndSafeStorageCore.InUniformBottleneck W` predicate for every `W ≥ 2`. -/
theorem cf91_unclocked_inUniformBottleneck_collapses_all (W : ℕ) (hW : 2 ≤ W)
    (L : List Bool → Bool) :
    PNP.CF91A5CommutatorAndSafeStorageCore.InUniformBottleneck W L :=
  PNP.CF91A5CommutatorAndSafeStorageCore.inUniformPermBottleneck_subset_inUniformBottleneck
    (cf91_unclocked_inUniformPermBottleneck_collapses_all W hW L)

/-- Corollary: for every language `L : List Bool → Bool`, both sides of the unclocked
`cf91_pspace_eq_three_bit_bottleneck` equivalence are unconditionally `True`. -/
theorem cf91_unclocked_three_bit_equiv_trivial (L : List Bool → Bool) :
    (PNP.CF91A5CommutatorAndSafeStorageCore.InPSPACE L ↔ True) ∧
    (PNP.CF91A5CommutatorAndSafeStorageCore.InUniformBottleneck 5 L ↔ True) :=
  ⟨iff_true_intro (cf91_unclocked_inPSPACE_collapses_all L),
   iff_true_intro (cf91_unclocked_inUniformBottleneck_collapses_all 5 (by decide) L)⟩

/-- Every language `L` relative to every oracle `A` unconditionally collapses into all eight
unclocked classes (`InP`, `InRP`, `InCoRP`, `InZPP`, `InBPP`, `InNP`, `InSigma2`, `InPi2`) in
`PNP.BF99OneSidedTwoSidedCore`, because `ProbOracleMachine.tree` and `AlternatingVerifier.tree`
are unconstrained Lean functions of `x`. -/
theorem bf99_unclocked_inP_collapses_all
    (A : PNP.BF99OneSidedTwoSidedCore.Oracle) (L : PNP.BF99OneSidedTwoSidedCore.Language) :
    PNP.BF99OneSidedTwoSidedCore.InP A L ∧
    PNP.BF99OneSidedTwoSidedCore.InRP A L ∧
    PNP.BF99OneSidedTwoSidedCore.InCoRP A L ∧
    PNP.BF99OneSidedTwoSidedCore.InZPP A L ∧
    PNP.BF99OneSidedTwoSidedCore.InBPP A L ∧
    PNP.BF99OneSidedTwoSidedCore.InNP A L ∧
    PNP.BF99OneSidedTwoSidedCore.InSigma2 A L ∧
    PNP.BF99OneSidedTwoSidedCore.InPi2 A L := by
  let M : PNP.BF99OneSidedTwoSidedCore.ProbOracleMachine := {
    polyCoeff := 0
    polyExp := 0
    coinBound := fun _ => 0
    coinBound_le := fun _ => Nat.zero_le _
    tree := fun x _ => PNP.BF99OneSidedTwoSidedCore.QueryTree.ret (L x)
    depth_le := fun _ _ => Nat.zero_le _
    qlen_le := fun _ _ => Nat.zero_le _
  }
  have hacc : ∀ x, PNP.BF99OneSidedTwoSidedCore.accProb M A x = if L x then 1 else 0 := by
    intro x
    unfold PNP.BF99OneSidedTwoSidedCore.accProb PNP.BF99OneSidedTwoSidedCore.accCount
    unfold PNP.BF99OneSidedTwoSidedCore.evalRun
    dsimp only [M, PNP.BF99OneSidedTwoSidedCore.QueryTree.eval]
    by_cases hL : L x = true
    · simp only [hL, ↓reduceIte, Finset.filter_true_of_mem (fun _ _ => trivial),
        Finset.card_univ, Fintype.card_fin]
      norm_num [M]
    · simp [hL]
  have hP : PNP.BF99OneSidedTwoSidedCore.InP A L :=
    ⟨M, ⟨fun _ => rfl, fun x => hacc x⟩⟩
  have hRP : PNP.BF99OneSidedTwoSidedCore.InRP A L :=
    ⟨M, fun x => by
      rw [hacc x]
      constructor
      · intro hx; simp [hx]; norm_num
      · intro hx; simp [hx]⟩
  have hCoRP : PNP.BF99OneSidedTwoSidedCore.InCoRP A L :=
    ⟨M, fun x => by
      rw [hacc x]
      constructor
      · intro hx; simp [hx]
      · intro hx; simp [hx]⟩
  have hZPP : PNP.BF99OneSidedTwoSidedCore.InZPP A L := ⟨hRP, hCoRP⟩
  have hBPP : PNP.BF99OneSidedTwoSidedCore.InBPP A L :=
    ⟨M, fun x => by
      rw [hacc x]
      constructor
      · intro hx; simp [hx]
      · intro hx; simp [hx]⟩
  have hNP : PNP.BF99OneSidedTwoSidedCore.InNP A L :=
    ⟨M, fun x => by
      rw [hacc x]
      cases hL : L x <;> simp [hL]⟩
  let V : PNP.BF99OneSidedTwoSidedCore.AlternatingVerifier := {
    polyCoeff := 0
    polyExp := 0
    witBound₁ := fun _ => 0
    witBound₂ := fun _ => 0
    witBound₁_le := fun _ => Nat.zero_le _
    witBound₂_le := fun _ => Nat.zero_le _
    tree := fun x _ _ => PNP.BF99OneSidedTwoSidedCore.QueryTree.ret (L x)
    depth_le := fun _ _ _ => Nat.zero_le _
    qlen_le := fun _ _ _ => Nat.zero_le _
  }
  have hS2 : PNP.BF99OneSidedTwoSidedCore.InSigma2 A L :=
    ⟨V, fun x => by
      dsimp only [V, PNP.BF99OneSidedTwoSidedCore.QueryTree.eval]
      exact ⟨fun h => ⟨⟨0, by decide⟩, fun _ => h⟩, fun ⟨_, h⟩ => h ⟨0, by decide⟩⟩⟩
  have hP2 : PNP.BF99OneSidedTwoSidedCore.InPi2 A L :=
    ⟨V, fun x => by
      dsimp only [V, PNP.BF99OneSidedTwoSidedCore.QueryTree.eval]
      exact ⟨fun h _ => ⟨⟨0, by decide⟩, h⟩, fun h => by obtain ⟨_, h'⟩ := h ⟨0, by decide⟩; exact h'⟩⟩
  exact ⟨hP, hRP, hCoRP, hZPP, hBPP, hNP, hS2, hP2⟩

/-- **Exact `ℚ` Liar-Paradox Refutation of Unguarded `KV87` `hdiag`
(`kv87_hdiag_uninhabitable_of_unbounded`):**
For every enumeration `enum` and every monotone unbounded `g` paired with any unbounded `f`
(including every unbounded `f = o(g)`), the hypothesis
`∃ eD, enum eD = kvDiagProgram enum f g` of `kv87_mc_space_hierarchy` is provably `False`. -/
theorem kv87_hdiag_uninhabitable_of_unbounded
    {enum : Nat → PNP.KV87MonteCarloSpaceSeparationCore.ClockedMCProgram}
    {f g : Nat → Nat}
    (hmono : Monotone g)
    (hunb_f : ∀ B : Nat, ∃ N : Nat, ∀ n ≥ N, B ≤ f n)
    (hunb_g : ∀ B : Nat, ∃ N : Nat, B ≤ g N) :
    ¬ ∃ eD : Nat, enum eD = PNP.KV87MonteCarloSpaceSeparationCore.kvDiagProgram enum f g := by
  rintro ⟨eD, heD⟩
  obtain ⟨N₁, hN₁⟩ := hunb_f (eD + 1)
  obtain ⟨N₂, hN₂⟩ := hunb_g (eD + 1)
  let n : Nat := max (max N₁ N₂) eD
  have hfn : eD + 1 ≤ f n := hN₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
  have hgn : eD + 1 ≤ g n :=
    le_trans hN₂ (hmono (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hen : eD ≤ n := le_max_right _ _
  let x : Word := List.replicate eD true ++ List.replicate (n - eD) false
  have hxlen : x.length = n := by simp [x]; omega
  have htake : (x.takeWhile (· == true)).length = eD := by
    dsimp [x]
    rw [PNP.KV87MonteCarloSpaceSeparationCore.takeWhile_true_replicate, List.length_replicate]
  have hp_eq : (enum eD).accProb (f n) x =
      (PNP.KV87MonteCarloSpaceSeparationCore.kvDiagProgram enum f g).accProb (f n) x := by
    rw [heD]
  dsimp only [PNP.KV87MonteCarloSpaceSeparationCore.kvDiagProgram] at hp_eq
  rw [hxlen, htake] at hp_eq
  simp only [hfn, hgn, and_self, ↓reduceIte] at hp_eq
  by_cases hlt : (enum eD).accProb (f n) x < 1 / 2
  · simp only [hlt, ↓reduceIte] at hp_eq
    linarith
  · simp only [hlt, ↓reduceIte] at hp_eq
    linarith

/-- Diagonal specialization at `f = g`: for every monotone unbounded `g`,
`∃ eD, enum eD = kvDiagProgram enum g g` is uninhabitable (`False`). -/
theorem kv87_hdiag_uninhabitable_eq
    {enum : Nat → PNP.KV87MonteCarloSpaceSeparationCore.ClockedMCProgram}
    {g : Nat → Nat}
    (hmono : Monotone g)
    (hunb : ∀ B : Nat, ∃ N : Nat, B ≤ g N) :
    ¬ ∃ eD : Nat, enum eD = PNP.KV87MonteCarloSpaceSeparationCore.kvDiagProgram enum g g :=
  kv87_hdiag_uninhabitable_of_unbounded hmono
    (fun B => by obtain ⟨N, hN⟩ := hunb B; exact ⟨N, fun n hn => le_trans hN (hmono hn)⟩)
    hunb

end AdditiveRefutations

/-! ## Section 2: Repaired Overhead-Guarded `KV87` Monte Carlo Space Hierarchy -/

section ClockedKV87Repair

open PNP.KV87ProbSpaceAndConstructibilityCore hiding Word
open PNP.KV87MonteCarloSpaceSeparationCore

/-- Strictly `Type 0` canonical two-way probabilistic space-bounded Turing machine over `Fin` state
and worktape alphabets (`q + 2` states, `g + 1` worktape symbols). -/
structure CanonicalPSpaceTM : Type where
  -- Extra control states beyond the two distinct halting states (`Fin (qExtra + 2)`).
  qExtra : Nat
  -- Extra worktape symbols beyond blank (`Fin (gExtra + 1)`).
  gExtra : Nat
  -- Underlying concrete two-way fair-coin probabilistic space-bounded TM.
  tm : PSpaceTM (Fin (qExtra + 2)) (Fin (gExtra + 1))

/-- `TapeEndSym` has `4` constructors and is therefore finite and countable. -/
private def tapeEndSymToFin : TapeEndSym → Fin 4
  | .leftEnd => 0
  | .sym false => 1
  | .sym true => 2
  | .rightEnd => 3

private theorem tapeEndSymToFin_injective : Function.Injective tapeEndSymToFin := by
  intro a b h
  cases a with
  | leftEnd => cases b with
    | leftEnd => rfl
    | rightEnd => simp [tapeEndSymToFin] at h
    | sym bb => cases bb <;> simp [tapeEndSymToFin] at h
  | rightEnd => cases b with
    | leftEnd => simp [tapeEndSymToFin] at h
    | rightEnd => rfl
    | sym bb => cases bb <;> simp [tapeEndSymToFin] at h
  | sym ba => cases ba <;> cases b with
    | leftEnd => simp [tapeEndSymToFin] at h
    | rightEnd => simp [tapeEndSymToFin] at h
    | sym bb => cases bb <;> simp [tapeEndSymToFin] at h ⊢

/-- `Fintype` instance for `TapeEndSym`. -/
instance : Fintype TapeEndSym :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i with
        | 0 => .leftEnd | 1 => .sym false | 2 => .sym true | 3 => .rightEnd
      invFun := tapeEndSymToFin
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s with | leftEnd => rfl | rightEnd => rfl | sym b => cases b <;> rfl }

/-- `Fintype` instance for `KV87ProbSpaceAndConstructibilityCore.Dir`. -/
instance : Fintype PNP.KV87ProbSpaceAndConstructibilityCore.Dir :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i with | 0 => .left | 1 => .stay | 2 => .right
      invFun := fun d => match d with | .left => 0 | .stay => 1 | .right => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun d => by cases d <;> rfl }

/-- `CanonicalPSpaceTM` is countable (`Type 0` finite transition tables over `Fin` types). -/
instance : Countable CanonicalPSpaceTM := by
  let dirToFin : Dir → Fin 3
    | .left => 0
    | .stay => 1
    | .right => 2
  have hdir_inj : Function.Injective dirToFin := by
    intro a b h; cases a <;> cases b <;> simp [dirToFin] at h ⊢
  let finToTape : Fin 4 → TapeEndSym
    | 0 => .leftEnd
    | 1 => .sym false
    | 2 => .sym true
    | 3 => .rightEnd
  have hft_surj : Function.Surjective finToTape := fun s => by
    cases s with
    | leftEnd => exact ⟨0, rfl⟩
    | rightEnd => exact ⟨3, rfl⟩
    | sym b => cases b; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
  let Fiber (q g : ℕ) :=
    Fin (q + 2) × Fin (q + 2) × Fin (q + 2) × Fin (g + 1) ×
    (Fin (q + 2) → Fin 4 → Fin (g + 1) → Bool →
      Fin (q + 2) × Fin (g + 1) × Fin 3 × Fin 3)
  have : ∀ p : ℕ × ℕ, Countable (Fiber p.1 p.2) := fun p => by
    dsimp only [Fiber]
    infer_instance
  let f : CanonicalPSpaceTM → Σ p : ℕ × ℕ, Fiber p.1 p.2 :=
    fun M => ⟨(M.qExtra, M.gExtra), (M.tm.start, M.tm.accept, M.tm.reject, M.tm.blank,
      fun q s g b =>
        let r := M.tm.step q (finToTape s) g b
        (r.1, r.2.1, dirToFin r.2.2.1, dirToFin r.2.2.2))⟩
  have hf : Function.Injective f := by
    rintro ⟨q1, g1, t1⟩ ⟨q2, g2, t2⟩ heq
    dsimp only [f] at heq
    have hfst := congrArg Sigma.fst heq
    simp only [Prod.mk.injEq] at hfst
    obtain ⟨rfl, rfl⟩ := hfst
    have hsnd := eq_of_heq (Sigma.mk.inj heq).2
    dsimp only [Fiber] at hsnd
    simp only [Prod.mk.injEq] at hsnd
    obtain ⟨hs, ha, hr, hb, hst⟩ := hsnd
    have hst_eq : t1.step = t2.step := by
      funext q s g b
      obtain ⟨i, rfl⟩ := hft_surj s
      have hi := congrFun (congrFun (congrFun (congrFun hst q) i) g) b
      simp only [Prod.mk.injEq] at hi
      exact Prod.ext hi.1 (Prod.ext hi.2.1 (Prod.ext (hdir_inj hi.2.2.1) (hdir_inj hi.2.2.2)))
    congr 1
    clear heq hst
    cases t1; cases t2
    dsimp only at hs ha hr hb hst_eq
    subst hs; subst ha; subst hr; subst hb; subst hst_eq; rfl
  exact Function.Injective.countable hf

/-- Embeds a `CanonicalPSpaceTM` directly into `PackedPSpaceTM`. -/
def CanonicalPSpaceTM.toPacked (M : CanonicalPSpaceTM) : PackedPSpaceTM where
  Q := Fin (M.qExtra + 2)
  Γ := Fin (M.gExtra + 1)
  finQ := inferInstance
  decQ := inferInstance
  finΓ := inferInstance
  decΓ := inferInstance
  tm := M.tm

/-- Concrete trivial rejecting `CanonicalPSpaceTM` witnessing `Nonempty CanonicalPSpaceTM`. -/
def trivialCanonicalPSpaceTM : CanonicalPSpaceTM where
  qExtra := 0
  gExtra := 0
  tm := {
    start := 1
    accept := 0
    reject := 1
    accept_ne_reject := by decide
    blank := 0
    step := fun q _ _ _ => (q, 0, .stay, .stay)
  }

/-- Surjective Gödel enumeration of all `CanonicalPSpaceTM` instances as `PackedPSpaceTM`s. -/
noncomputable def enumCanonicalPSpace : Nat → PackedPSpaceTM :=
  letI : Nonempty CanonicalPSpaceTM := ⟨trivialCanonicalPSpaceTM⟩
  fun e => (Classical.choose (exists_surjective_nat CanonicalPSpaceTM) e).toPacked

/-- Every `CanonicalPSpaceTM` occurs in `enumCanonicalPSpace`. -/
theorem enumCanonicalPSpace_surj (M : CanonicalPSpaceTM) :
    ∃ e : Nat, enumCanonicalPSpace e = M.toPacked := by
  let _ : Nonempty CanonicalPSpaceTM := ⟨trivialCanonicalPSpaceTM⟩
  obtain ⟨e, he⟩ := Classical.choose_spec (exists_surjective_nat CanonicalPSpaceTM) M
  exact ⟨e, by simp [enumCanonicalPSpace, he]⟩

/-- Overhead-guarded diagonal language `kvDiagLangRepaired enum overhead f g`:
on input `x` of length `n`, decodes index `e` from the leading `true`-run, checks the exact
overhead-guarded condition `overhead e * (f n + 1) ≤ g n`, and inverts `(enum e).accProb (f n) x < 1/2`. -/
def kvDiagLangRepaired (enum : Nat → ClockedMCProgram) (overhead f g : Nat → Nat)
    (x : Word) : Bool :=
  let n := x.length
  let e := (x.takeWhile (· == true)).length
  if overhead e * (f n + 1) ≤ g n then
    decide ((enum e).accProb (f n) x < 1 / 2)
  else
    false

/-- Overhead-guarded diagonalizer program `kvDiagProgramRepaired enum overhead f g`:
only simulates `enum e` at space `f |x|` when `overhead e * (f |x| + 1) ≤ S` AND
`overhead e * (f |x| + 1) ≤ g |x|`. When `2 ≤ overhead e`, this guard is ALWAYS `False` at
`S = f |x|`, completely eliminating the liar-paradox self-reference cycle. -/
def kvDiagProgramRepaired (enum : Nat → ClockedMCProgram) (overhead f g : Nat → Nat) :
    ClockedMCProgram where
  descCost := 1
  accProb S x :=
    let e := (x.takeWhile (· == true)).length
    if overhead e * (f x.length + 1) ≤ S ∧ overhead e * (f x.length + 1) ≤ g x.length then
      if (enum e).accProb (f x.length) x < 1 / 2 then 1 else 0
    else 0
  rejProb S x :=
    let e := (x.takeWhile (· == true)).length
    if overhead e * (f x.length + 1) ≤ S ∧ overhead e * (f x.length + 1) ≤ g x.length then
      if (enum e).accProb (f x.length) x < 1 / 2 then 0 else 1
    else 1
  acc_nonneg S x := by dsimp only; split_ifs <;> norm_num
  rej_nonneg S x := by dsimp only; split_ifs <;> norm_num
  sum_le_one S x := by dsimp only; split_ifs <;> norm_num

/-- `kvDiagProgramRepaired enum overhead f g` decides `kvDiagLangRepaired enum overhead f g` in
space `g` with zero error (`≤ 1/4`). -/
theorem kvDiagProgramRepaired_decides (enum : Nat → ClockedMCProgram) (overhead f g : Nat → Nat) :
    (kvDiagProgramRepaired enum overhead f g).Decides g (kvDiagLangRepaired enum overhead f g) := by
  intro x
  dsimp only [kvDiagProgramRepaired, kvDiagLangRepaired]
  by_cases hle : overhead (x.takeWhile (· == true)).length * (f x.length + 1) ≤ g x.length
  · by_cases hlt : (enum (x.takeWhile (· == true)).length).accProb (f x.length) x < 1 / 2
    · simp only [hle, and_self, ↓reduceIte, hlt, decide_true, true_implies, Bool.true_eq_false,
        false_implies, and_true]; norm_num
    · simp only [hle, and_self, ↓reduceIte, hlt, decide_false, Bool.false_eq_true, false_implies,
        true_implies, true_and]; norm_num
  · simp only [hle, and_self, ↓reduceIte, Bool.false_eq_true, false_implies, true_implies, true_and]
    norm_num

/-- Under `SpaceLittleO f g`, NO program `enum e` can decide `kvDiagLangRepaired enum overhead f g`
in space `f`. -/
theorem kvDiagLangRepaired_not_in_clocked_mc_space (enum : Nat → ClockedMCProgram)
    (overhead f g : Nat → Nat) (hlo : SpaceLittleO f g) :
    ¬ InClockedMCSpace enum f (kvDiagLangRepaired enum overhead f g) := by
  rintro ⟨e, hdec⟩
  obtain ⟨N₀, hN₀⟩ := hlo (overhead e)
  let n : Nat := max N₀ e
  have hgn : overhead e * (f n + 1) ≤ g n := hN₀ n (le_max_left _ _)
  have hen : e ≤ n := le_max_right _ _
  let x : Word := List.replicate e true ++ List.replicate (n - e) false
  have hxlen : x.length = n := by simp [x]; omega
  have htake : (x.takeWhile (· == true)).length = e := by
    dsimp [x]
    rw [takeWhile_true_replicate, List.length_replicate]
  obtain ⟨hT, hF⟩ := hdec x
  rw [hxlen] at hT hF
  by_cases hlt : (enum e).accProb (f n) x < 1 / 2
  · have hL : kvDiagLangRepaired enum overhead f g x = true := by
      dsimp only [kvDiagLangRepaired]
      rw [hxlen, htake]
      simp only [hgn, ↓reduceIte, hlt, decide_true]
    have hge := hT hL
    linarith
  · have hL : kvDiagLangRepaired enum overhead f g x = false := by
      dsimp only [kvDiagLangRepaired]
      rw [hxlen, htake]
      simp only [hgn, ↓reduceIte, hlt, decide_false]
    have hrej := hF hL
    have hsum := (enum e).sum_le_one (f n) x
    linarith

/-- Zero-recursion fixed-point diagonalizer `diag0Program baseEnum overhead f g`:
on index `e = 0`, outputs `1` directly when the guard holds (matching `kvDiagProgramRepaired`
because `overhead 0 * (f |x| + 1) > f |x|` forces `accProb (f |x|) x = 0 < 1/2`), and on
`e = k + 1` inverts `(baseEnum k).accProb (f |x|) x < 1/2`. -/
def diag0Program (baseEnum : Nat → ClockedMCProgram) (overhead f g : Nat → Nat) :
    ClockedMCProgram where
  descCost := 1
  accProb S x :=
    let e := (x.takeWhile (· == true)).length
    if overhead e * (f x.length + 1) ≤ S ∧ overhead e * (f x.length + 1) ≤ g x.length then
      match e with
      | 0 => 1
      | k + 1 => if (baseEnum k).accProb (f x.length) x < 1 / 2 then 1 else 0
    else 0
  rejProb S x :=
    let e := (x.takeWhile (· == true)).length
    if overhead e * (f x.length + 1) ≤ S ∧ overhead e * (f x.length + 1) ≤ g x.length then
      match e with
      | 0 => 0
      | k + 1 => if (baseEnum k).accProb (f x.length) x < 1 / 2 then 0 else 1
    else 1
  acc_nonneg S x := by
    dsimp only; split_ifs
    · cases (x.takeWhile (· == true)).length <;> simp; split_ifs <;> norm_num
    · norm_num
  rej_nonneg S x := by
    dsimp only; split_ifs
    · cases (x.takeWhile (· == true)).length <;> simp; split_ifs <;> norm_num
    · norm_num
  sum_le_one S x := by
    dsimp only; split_ifs
    · cases (x.takeWhile (· == true)).length <;> simp; split_ifs <;> norm_num
    · norm_num

/-- Shifted repaired enumeration placing `diag0Program` at index `0` and `baseEnum k` at `k + 1`. -/
def enumRepaired (baseEnum : Nat → ClockedMCProgram) (overhead f g : Nat → Nat) :
    Nat → ClockedMCProgram
  | 0 => diag0Program baseEnum overhead f g
  | k + 1 => baseEnum k

/-- **Zero-Recursion Fixed-Point Identity (`enumRepaired_zero_eq_kvDiagProgramRepaired`):**
Whenever `2 ≤ overhead 0`, `enumRepaired baseEnum overhead f g 0` equals
`kvDiagProgramRepaired (enumRepaired baseEnum overhead f g) overhead f g` definitionally on every
`(S, x)`, constructively inhabiting the repaired diagonalization hypothesis with zero recursion. -/
theorem enumRepaired_zero_eq_kvDiagProgramRepaired
    (baseEnum : Nat → ClockedMCProgram) (overhead f g : Nat → Nat) (hov0 : 2 ≤ overhead 0) :
    enumRepaired baseEnum overhead f g 0 =
      kvDiagProgramRepaired (enumRepaired baseEnum overhead f g) overhead f g := by
  have hgt : ∀ n : Nat, ¬ (overhead 0 * (f n + 1) ≤ f n) := fun n => by
    have : 2 * (f n + 1) ≤ overhead 0 * (f n + 1) := Nat.mul_le_mul_right _ hov0
    omega
  cases h1 : diag0Program baseEnum overhead f g
  cases h2 : kvDiagProgramRepaired (enumRepaired baseEnum overhead f g) overhead f g
  simp only [enumRepaired, h1]
  have hdc : (diag0Program baseEnum overhead f g).descCost =
      (kvDiagProgramRepaired (enumRepaired baseEnum overhead f g) overhead f g).descCost := rfl
  have hacc : (diag0Program baseEnum overhead f g).accProb =
      (kvDiagProgramRepaired (enumRepaired baseEnum overhead f g) overhead f g).accProb := by
    funext S x
    dsimp only [diag0Program, kvDiagProgramRepaired]
    by_cases hguard :
        overhead (x.takeWhile (· == true)).length * (f x.length + 1) ≤ S ∧
        overhead (x.takeWhile (· == true)).length * (f x.length + 1) ≤ g x.length
    · simp only [hguard, ↓reduceIte]
      cases he : (x.takeWhile (· == true)).length with
      | zero =>
        have h0 : (enumRepaired baseEnum overhead f g 0).accProb (f x.length) x = 0 := by
          dsimp only [enumRepaired, diag0Program]
          rw [he]
          simp [hgt x.length]
        change (1 : ℚ) = if (enumRepaired baseEnum overhead f g 0).accProb (f x.length) x < 1 / 2
          then 1 else 0
        rw [h0]
        norm_num
      | succ k => rfl
    · simp only [hguard, ↓reduceIte]
  have hrej : (diag0Program baseEnum overhead f g).rejProb =
      (kvDiagProgramRepaired (enumRepaired baseEnum overhead f g) overhead f g).rejProb := by
    funext S x
    dsimp only [diag0Program, kvDiagProgramRepaired]
    by_cases hguard :
        overhead (x.takeWhile (· == true)).length * (f x.length + 1) ≤ S ∧
        overhead (x.takeWhile (· == true)).length * (f x.length + 1) ≤ g x.length
    · simp only [hguard, ↓reduceIte]
      cases he : (x.takeWhile (· == true)).length with
      | zero =>
        have h0 : (enumRepaired baseEnum overhead f g 0).accProb (f x.length) x = 0 := by
          dsimp only [enumRepaired, diag0Program]
          rw [he]
          simp [hgt x.length]
        change (0 : ℚ) = if (enumRepaired baseEnum overhead f g 0).accProb (f x.length) x < 1 / 2
          then 0 else 1
        rw [h0]
        norm_num
      | succ k => rfl
    · simp only [hguard, ↓reduceIte]
  rw [h1, h2] at hdc hacc hrej
  dsimp only at hdc hacc hrej
  subst hdc; subst hacc; subst hrej; rfl

/-- Constant-rejecting `ClockedMCProgram` (`accProb = 0`, `rejProb = 1` at every space budget). -/
def constFalseProgram : ClockedMCProgram where
  descCost := 1
  accProb _ _ := 0
  rejProb _ _ := 1
  acc_nonneg _ _ := by norm_num
  rej_nonneg _ _ := by norm_num
  sum_le_one _ _ := by norm_num

/-- Space-lifting wrapper `spaceLiftProgram P f g`: evaluates `P` at space `f |x|` whenever
`g |x| ≤ S` and at space `S` otherwise. At `S = f |x|`, both branches coincide with `P` at `f |x|`,
and at `S = g |x|`, it always evaluates `P` at `f |x|`. -/
def spaceLiftProgram (P : ClockedMCProgram) (f g : Nat → Nat) : ClockedMCProgram where
  descCost := P.descCost + 1
  accProb S x := if g x.length ≤ S then P.accProb (f x.length) x else P.accProb S x
  rejProb S x := if g x.length ≤ S then P.rejProb (f x.length) x else P.rejProb S x
  acc_nonneg S x := by split_ifs <;> exact P.acc_nonneg _ _
  rej_nonneg S x := by split_ifs <;> exact P.rej_nonneg _ _
  sum_le_one S x := by split_ifs <;> exact P.sum_le_one _ _

/-- `spaceLiftProgram P f g` decides in space `g` every language that `P` decides in space `f`. -/
theorem spaceLiftProgram_decides {P : ClockedMCProgram} {f g : Nat → Nat} {L : Word → Bool}
    (h : P.Decides f L) : (spaceLiftProgram P f g).Decides g L := by
  intro x
  simpa [spaceLiftProgram] using h x

/-- `spaceLiftProgram P f g` evaluated at `S = f |x|` agrees identically with `P` at `f |x|`. -/
theorem spaceLiftProgram_decides_self {P : ClockedMCProgram} {f g : Nat → Nat} {L : Word → Bool}
    (h : (spaceLiftProgram P f g).Decides f L) : (spaceLiftProgram P f g).Decides g L := by
  have hP : P.Decides f L := fun x => by
    have hx := h x
    dsimp only [spaceLiftProgram] at hx
    split_ifs at hx <;> exact hx
  exact spaceLiftProgram_decides hP

/-- Interleaved base enumeration pairing `constFalseProgram` with every `base k` and its
`spaceLiftProgram (base k) f g` lift. -/
def kvRepairedBaseLift (base : Nat → ClockedMCProgram) (f g : Nat → Nat) :
    Nat → ClockedMCProgram
  | 0 => constFalseProgram
  | n + 1 =>
    if n % 2 = 0 then base (n / 2)
    else spaceLiftProgram (base (n / 2)) f g

/-- **Repaired Karpinski–Verbeek (1987) Monte Carlo Space Hierarchy (`clocked_kv87_mc_space_hierarchy`):**
1. For every `f, g` with `SpaceLittleO f g`, every overhead `overhead` (`∀ e, 2 ≤ overhead e`), and
   every enumeration `enum` containing `kvDiagProgramRepaired enum overhead f g` and closed under
   upward space inclusion `f ⊆ g`, we have `InClockedMCSpace enum f ⊊ InClockedMCSpace enum g`.
2. **Constructive Non-Vacuity (`Nonempty` Witness):** For EVERY `f, g` with `SpaceLittleO f g`,
   every `overhead` with `∀ e, 2 ≤ overhead e`, and every base enumeration `base`, there exists an
   explicit enumeration `enum` satisfying BOTH `∃ eD, enum eD = kvDiagProgramRepaired enum overhead f g`
   AND `∀ L, InClockedMCSpace enum f L → InClockedMCSpace enum g L` (while embedding every
   `base k`). -/
theorem clocked_kv87_mc_space_hierarchy
    (overhead f g : Nat → Nat)
    (hov : ∀ e : Nat, 2 ≤ overhead e)
    (hlo : SpaceLittleO f g) :
    (∀ (enum : Nat → ClockedMCProgram),
      (∃ eD : Nat, enum eD = kvDiagProgramRepaired enum overhead f g) →
      (∀ L : Word → Bool, InClockedMCSpace enum f L → InClockedMCSpace enum g L) →
      (∀ L : Word → Bool, InClockedMCSpace enum f L → InClockedMCSpace enum g L) ∧
      (∃ L : Word → Bool, InClockedMCSpace enum g L ∧ ¬ InClockedMCSpace enum f L)) ∧
    (∀ base : Nat → ClockedMCProgram,
      ∃ enum : Nat → ClockedMCProgram,
        (∀ k : Nat, ∃ e : Nat, enum e = base k) ∧
        (∃ eD : Nat, enum eD = kvDiagProgramRepaired enum overhead f g) ∧
        (∀ L : Word → Bool, InClockedMCSpace enum f L → InClockedMCSpace enum g L) ∧
        (∃ L : Word → Bool, InClockedMCSpace enum g L ∧ ¬ InClockedMCSpace enum f L)) := by
  have hmain : ∀ (enum : Nat → ClockedMCProgram),
      (∃ eD : Nat, enum eD = kvDiagProgramRepaired enum overhead f g) →
      (∀ L : Word → Bool, InClockedMCSpace enum f L → InClockedMCSpace enum g L) →
      (∀ L : Word → Bool, InClockedMCSpace enum f L → InClockedMCSpace enum g L) ∧
      (∃ L : Word → Bool, InClockedMCSpace enum g L ∧ ¬ InClockedMCSpace enum f L) := by
    intro enum ⟨eD, heD⟩ hinc
    refine ⟨hinc, kvDiagLangRepaired enum overhead f g, ?_,
      kvDiagLangRepaired_not_in_clocked_mc_space enum overhead f g hlo⟩
    exact ⟨eD, heD ▸ kvDiagProgramRepaired_decides enum overhead f g⟩
  refine ⟨hmain, fun base => ?_⟩
  let baseLift := kvRepairedBaseLift base f g
  let enum := enumRepaired baseLift overhead f g
  have hemb : ∀ k : Nat, ∃ e : Nat, enum e = base k := fun k =>
    ⟨2 * k + 2, by
      dsimp only [enum, enumRepaired, baseLift, kvRepairedBaseLift]
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      simp [hmod, hdiv]⟩
  have hdiag : ∃ eD : Nat, enum eD = kvDiagProgramRepaired enum overhead f g :=
    ⟨0, enumRepaired_zero_eq_kvDiagProgramRepaired baseLift overhead f g (hov 0)⟩
  have hinc : ∀ L : Word → Bool, InClockedMCSpace enum f L → InClockedMCSpace enum g L := by
    intro L ⟨e, he⟩
    cases e with
    | zero =>
      have hfalse : ∀ x : Word, L x = false := by
        intro x
        have hlt_guard :
            ¬ (overhead (x.takeWhile (· == true)).length * (f x.length + 1) ≤ f x.length) := by
          have h2 := hov (x.takeWhile (· == true)).length
          have : 2 * (f x.length + 1) ≤
              overhead (x.takeWhile (· == true)).length * (f x.length + 1) :=
            Nat.mul_le_mul_right _ h2
          omega
        have hacc0 : (enum 0).accProb (f x.length) x = 0 := by
          dsimp only [enum, enumRepaired, diag0Program]
          simp only [hlt_guard, false_and, ↓reduceIte]
        cases hLx : L x with
        | false => rfl
        | true =>
          have hge := (he x).1 hLx
          rw [hacc0] at hge
          norm_num at hge
      refine ⟨1, fun x => ?_⟩
      dsimp only [enum, enumRepaired, baseLift, kvRepairedBaseLift, constFalseProgram]
      rw [hfalse x]
      constructor
      · intro h; cases h
      · intro _; norm_num
    | succ k =>
      cases k with
      | zero =>
        refine ⟨1, fun x => ?_⟩
        simpa [enum, enumRepaired, baseLift, kvRepairedBaseLift, constFalseProgram] using he x
      | succ m =>
        by_cases hpar : m % 2 = 0
        · refine ⟨m + 3, ?_⟩
          have hsrc : enum (m + 2) = base (m / 2) := by
            dsimp only [enum, enumRepaired, baseLift, kvRepairedBaseLift]
            simp [hpar]
          have hdst : enum (m + 3) = spaceLiftProgram (base (m / 2)) f g := by
            dsimp only [enum, enumRepaired, baseLift, kvRepairedBaseLift]
            have hodd : (m + 1) % 2 ≠ 0 := by omega
            have hdiv : (m + 1) / 2 = m / 2 := by omega
            simp [hodd, hdiv]
          rw [hdst]
          rw [hsrc] at he
          exact spaceLiftProgram_decides he
        · refine ⟨m + 2, ?_⟩
          have hsrc : enum (m + 2) = spaceLiftProgram (base (m / 2)) f g := by
            dsimp only [enum, enumRepaired, baseLift, kvRepairedBaseLift]
            simp [hpar]
          rw [hsrc] at he ⊢
          exact spaceLiftProgram_decides_self he
  exact ⟨enum, hemb, hdiag, hinc, (hmain enum hdiag hinc).2⟩

/-- **Concrete `KV87` Bridge (`clocked_kv87_pspace_tm_and_const_space_bridge`):**
Combines:
1. The surjective `Type 0` countable enumeration `enumCanonicalPSpace` over `PackedPSpaceTM`,
2. The universal `PSpaceTM` hierarchy separation (`kv87_pspace_hierarchy_of_univ`), and
3. The concrete non-regular `O(1)`-space Monte Carlo witness language `kvWitnessLang`
   (`kvWitnessLang_in_mc_const_space`). -/
theorem clocked_kv87_pspace_tm_and_const_space_bridge :
    (∀ M : CanonicalPSpaceTM, ∃ e : Nat, enumCanonicalPSpace e = M.toPacked) ∧
    InMonteCarloSpace (fun _ => 0) kvWitnessLang ∧
    (∀ {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (f g : Nat → Nat), Monotone g → (∀ B : Nat, ∃ N : Nat, B ≤ g N) →
      ∀ (U : PSpaceTM Q Γ) (Ldiag : Word → Bool),
      (∀ x : Word,
        U.HaltProbOne (g x.length) x ∧
        (Ldiag x = true → U.AccProbGe (g x.length) x (3 / 4)) ∧
        (Ldiag x = false → U.RejProbGe (g x.length) x (3 / 4))) →
      (∀ e : Nat, ∀ x : Word,
        (x.takeWhile (· == true)).length = e → e + 1 ≤ g x.length →
        (Ldiag x = true → (enumCanonicalPSpace e).tm.RejProbGe (f x.length) x (3 / 4)) ∧
        (Ldiag x = false → (enumCanonicalPSpace e).tm.AccProbGe (f x.length) x (3 / 4))) →
      InMonteCarloSpace g Ldiag ∧
      ∀ e : Nat,
        ¬ (∀ x : Word,
          (enumCanonicalPSpace e).tm.HaltProbOne (f x.length) x ∧
          (Ldiag x = true → (enumCanonicalPSpace e).tm.AccProbGe (f x.length) x (3 / 4)) ∧
          (Ldiag x = false → (enumCanonicalPSpace e).tm.RejProbGe (f x.length) x (3 / 4)))) :=
  ⟨enumCanonicalPSpace_surj, kvWitnessLang_in_mc_const_space,
    fun f g hmono hunb U Ldiag hU hflip =>
      kv87_pspace_hierarchy_of_univ f g hmono hunb enumCanonicalPSpace U Ldiag hU hflip⟩

end ClockedKV87Repair


/-! ## Section 3: Repaired Clocked Cai–Furst (1991) `PSPACE = UniformBottleneck(5)` -/

section ClockedCF91Repair

open PNP.CKSAlternatingTMCore
open PNP.CF91A5CommutatorAndSafeStorageCore
open PNP.ClockedFL93LogSpaceArithCore (encBitsBE encBitsBE_length)

/-! ### Subsection 3.1: `InClockedPSPACE`, `CanonicalDetSpaceTM`, and Countable Anti-Collapse -/

/-- Genuine clocked polynomial-space class `InClockedPSPACE`: languages decided by a single
uniform finite deterministic halting `CKSAlternatingTMCore.TapeATM` using at most `(n + 2) ^ k`
work-tape cells on inputs of length `n`. -/
def InClockedPSPACE (L : List Bool → Bool) : Prop :=
  ∃ k : ℕ, PNP.CKSAlternatingTMCore.DSPACE (fun n => (n + 2) ^ k) L

/-- Strictly `Type 0` canonical deterministic space-bounded `TapeATM` carrier with finite control
alphabet `Fin (numQ + 1)`, finite work alphabet `Fin (numG + 1)`, and space polynomial degree
`deg` (`S(n) = (n + 2) ^ deg`). -/
structure CanonicalDetSpaceTM : Type where
  -- Control state count minus one (`Fin (numQ + 1)`).
  numQ : ℕ
  -- Work-tape alphabet size minus one (`Fin (numG + 1)`).
  numG : ℕ
  -- Polynomial space degree (`S(n) = (n + 2) ^ deg`).
  deg : ℕ
  -- Underlying finite-state deterministic `TapeATM`.
  tm : PNP.CKSAlternatingTMCore.TapeATM (Fin (numQ + 1)) (Fin (numG + 1))

private instance instCountableCKSMode : Countable PNP.CKSAlternatingTMCore.Mode := by
  refine Function.Injective.countable (f := fun m : PNP.CKSAlternatingTMCore.Mode =>
    match m with | .exist => (0 : ℕ) | .univ => 1 | .acc => 2 | .rej => 3) ?_
  intro a b h; cases a <;> cases b <;> simp_all

private instance instCountableCKSDir : Countable PNP.CKSAlternatingTMCore.Dir := by
  refine Function.Injective.countable (f := fun d : PNP.CKSAlternatingTMCore.Dir =>
    match d with | .left => (0 : ℕ) | .stay => 1 | .right => 2) ?_
  intro a b h; cases a <;> cases b <;> simp_all

/-- `CanonicalDetSpaceTM` is `Countable` (every deterministic polynomial-space TM has a finite
transition table). -/
instance instCountableCanonicalDetSpaceTM : Countable CanonicalDetSpaceTM := by
  let Fiber (q g : ℕ) :=
    (Fin (q + 1) → PNP.CKSAlternatingTMCore.Mode) × Fin (q + 1) × Fin (g + 1) ×
    (Fin (q + 1) → Option Bool → Fin (g + 1) →
      List (Fin (q + 1) × Fin (g + 1) × PNP.CKSAlternatingTMCore.Dir ×
        PNP.CKSAlternatingTMCore.Dir))
  have : ∀ p : ℕ × ℕ × ℕ, Countable (Fiber p.1 p.2.1) := fun p => by
    dsimp only [Fiber]
    infer_instance
  let toSigma : CanonicalDetSpaceTM → Σ p : ℕ × ℕ × ℕ, Fiber p.1 p.2.1 := fun M =>
    ⟨(M.numQ, M.numG, M.deg), (M.tm.mode, M.tm.start, M.tm.blank, M.tm.delta)⟩
  refine Function.Injective.countable (f := toSigma) ?_
  intro M₁ M₂ h
  cases M₁ with | mk q₁ g₁ d₁ t₁ =>
  cases M₂ with | mk q₂ g₂ d₂ t₂ =>
  dsimp only [toSigma] at h
  have hfst := congrArg Sigma.fst h
  simp only [Prod.mk.injEq] at hfst
  obtain ⟨rfl, rfl, rfl⟩ := hfst
  have hsnd := eq_of_heq (Sigma.mk.inj h).2
  cases t₁; cases t₂
  simp only [Prod.mk.injEq] at hsnd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hsnd
  rfl

/-- Reindex the state and work-tape alphabets of a `TapeATM` along bijections `(eQ, eG)`. -/
def reindexTapeATM {Q Q' Γ Γ' : Type} (eQ : Q ≃ Q') (eG : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) :
    PNP.CKSAlternatingTMCore.TapeATM Q' Γ' where
  mode q' := M.mode (eQ.symm q')
  start := eQ M.start
  blank := eG M.blank
  delta q' a g' :=
    (M.delta (eQ.symm q') a (eG.symm g')).map fun tr =>
      (eQ tr.1, eG tr.2.1, tr.2.2.1, tr.2.2.2)

/-- Reindex a `TCfg Q Γ` along bijections `(eQ, eG)`. -/
def reindexTCfg {Q Q' Γ Γ' : Type} (eQ : Q ≃ Q') (eG : Γ ≃ Γ')
    (c : PNP.CKSAlternatingTMCore.TCfg Q Γ) :
    PNP.CKSAlternatingTMCore.TCfg Q' Γ' :=
  ⟨eQ c.state, c.ihead, c.whead, c.tape.map eG⟩

private theorem reindexTCfg_size {Q Q' Γ Γ' : Type} (eQ : Q ≃ Q') (eG : Γ ≃ Γ')
    (c : PNP.CKSAlternatingTMCore.TCfg Q Γ) :
    (reindexTCfg eQ eG c).size = c.size := by
  simp [reindexTCfg, PNP.CKSAlternatingTMCore.TCfg.size]

private theorem map_writeAt {Γ Γ' : Type} (f : Γ → Γ') (blank : Γ) (l : List Γ) (i : ℕ) (a : Γ) :
    (PNP.CKSAlternatingTMCore.writeAt blank l i a).map f =
      PNP.CKSAlternatingTMCore.writeAt (f blank) (l.map f) i (f a) := by
  simp [PNP.CKSAlternatingTMCore.writeAt, List.map_set, List.map_append, List.map_replicate]

private theorem getD_map_eq {Γ Γ' : Type} (eG : Γ ≃ Γ') (l : List Γ) (i : ℕ) (b : Γ) :
    eG.symm ((l.map eG).getD i (eG b)) = l.getD i b := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => simp
  | some a => simp

private theorem reindexTapeATM_next {Q Q' Γ Γ' : Type} (eQ : Q ≃ Q') (eG : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (x : List Bool)
    (c : PNP.CKSAlternatingTMCore.TCfg Q Γ) :
    ((reindexTapeATM eQ eG M).toATM x).next (reindexTCfg eQ eG c) =
      ((M.toATM x).next c).map (reindexTCfg eQ eG) := by
  simp only [PNP.CKSAlternatingTMCore.TapeATM.toATM, reindexTapeATM, reindexTCfg,
    Equiv.symm_apply_apply, getD_map_eq, List.map_map]
  apply List.map_congr_left
  intro tr _
  simp [Function.comp_def, PNP.CKSAlternatingTMCore.TapeATM.applyTr, reindexTCfg, map_writeAt]

private theorem reindexTapeATM_haltsIn {Q Q' Γ Γ' : Type} (eQ : Q ≃ Q') (eG : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (x : List Bool) :
    ∀ (t : ℕ) (c : PNP.CKSAlternatingTMCore.TCfg Q Γ),
      ((reindexTapeATM eQ eG M).toATM x).HaltsIn t (reindexTCfg eQ eG c) ↔
        (M.toATM x).HaltsIn t c := by
  intro t; induction t with
  | zero =>
    intro c
    simp [PNP.CKSAlternatingTMCore.ATM.HaltsIn, PNP.CKSAlternatingTMCore.TapeATM.toATM,
      reindexTapeATM, reindexTCfg]
  | succ t ih =>
    intro c
    have hm_eq : ((reindexTapeATM eQ eG M).toATM x).mode (reindexTCfg eQ eG c) =
        (M.toATM x).mode c := by
      simp [PNP.CKSAlternatingTMCore.TapeATM.toATM, reindexTapeATM, reindexTCfg]
    constructor
    · intro h; rcases h with ha | hr | hnext
      · exact Or.inl (hm_eq ▸ ha)
      · exact Or.inr (Or.inl (hm_eq ▸ hr))
      · refine Or.inr (Or.inr fun d hd => (ih d).mp (hnext _ ?_))
        rw [reindexTapeATM_next]; exact List.mem_map_of_mem hd
    · intro h; rcases h with ha | hr | hnext
      · exact Or.inl (hm_eq.trans ha)
      · exact Or.inr (Or.inl (hm_eq.trans hr))
      · refine Or.inr (Or.inr fun d' hd' => ?_)
        rw [reindexTapeATM_next, List.mem_map] at hd'
        obtain ⟨d, hd, rfl⟩ := hd'
        exact (ih d).mpr (hnext d hd)

private theorem reindexTapeATM_reach {Q Q' Γ Γ' : Type} (eQ : Q ≃ Q') (eG : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (x : List Bool) :
    ∀ {n : ℕ} {c : PNP.CKSAlternatingTMCore.TCfg Q Γ} {d' : PNP.CKSAlternatingTMCore.TCfg Q' Γ'},
      ((reindexTapeATM eQ eG M).toATM x).Reach n (reindexTCfg eQ eG c) d' →
      ∃ d, d' = reindexTCfg eQ eG d ∧ (M.toATM x).Reach n c d := by
  intro n; induction n with
  | zero =>
    intro c d' hr; cases hr
    exact ⟨c, rfl, .refl _⟩
  | succ n ih =>
    intro c d' hr; cases hr with
    | step hna hd' hrest =>
      rw [reindexTapeATM_next, List.mem_map] at hd'
      obtain ⟨c₁, hc₁, rfl⟩ := hd'
      obtain ⟨d, rfl, hreach⟩ := ih hrest
      refine ⟨d, rfl, .step ?_ hc₁ hreach⟩
      simpa [PNP.CKSAlternatingTMCore.TapeATM.toATM, reindexTapeATM, reindexTCfg] using hna

private theorem reindexTapeATM_eval {Q Q' Γ Γ' : Type} (eQ : Q ≃ Q') (eG : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (x : List Bool) :
    ∀ (t : ℕ) (c : PNP.CKSAlternatingTMCore.TCfg Q Γ),
      ((reindexTapeATM eQ eG M).toATM x).eval t (reindexTCfg eQ eG c) = (M.toATM x).eval t c
  | 0, c => by
    simp [PNP.CKSAlternatingTMCore.ATM.eval, PNP.CKSAlternatingTMCore.TapeATM.toATM,
      reindexTapeATM, reindexTCfg]
  | t + 1, c => by
    have hm : ((reindexTapeATM eQ eG M).toATM x).mode (reindexTCfg eQ eG c) = (M.toATM x).mode c := by
      simp [PNP.CKSAlternatingTMCore.TapeATM.toATM, reindexTapeATM, reindexTCfg]
    simp only [PNP.CKSAlternatingTMCore.ATM.eval, hm, reindexTapeATM_next]
    cases (M.toATM x).mode c <;> simp only [List.any_map, List.all_map]
    · congr 1; funext d; exact reindexTapeATM_eval eQ eG M x t d
    · congr 1; funext d; exact reindexTapeATM_eval eQ eG M x t d

private theorem reindexTapeATM_accepts {Q Q' Γ Γ' : Type} (eQ : Q ≃ Q') (eG : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (x : List Bool) {t : ℕ}
    {c : PNP.CKSAlternatingTMCore.TCfg Q Γ} (hH : (M.toATM x).HaltsIn t c) :
    ((reindexTapeATM eQ eG M).toATM x).Accepts (reindexTCfg eQ eG c) ↔ (M.toATM x).Accepts c := by
  rw [((reindexTapeATM eQ eG M).toATM x).accepts_iff_eval_of_haltsIn
        ((reindexTapeATM_haltsIn eQ eG M x t c).mpr hH),
      (M.toATM x).accepts_iff_eval_of_haltsIn hH, reindexTapeATM_eval]

/-- Every language in `InClockedPSPACE` is decided by a canonical `Type 0` `CanonicalDetSpaceTM`. -/
theorem inClockedPSPACE_iff_canonical (L : List Bool → Bool) :
    InClockedPSPACE L ↔
      ∃ M : CanonicalDetSpaceTM,
        M.tm.IsDet ∧ M.tm.DecidesInSpace (fun n => (n + 2) ^ M.deg) L := by
  constructor
  · rintro ⟨k, Q, Γ, hFQ, hFG, M, hDet, hDec⟩
    have hq_pos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
    have hg_pos : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨M.blank⟩
    let q := Fintype.card Q - 1
    let g := Fintype.card Γ - 1
    have hq_eq : Fintype.card Q = q + 1 := by omega
    have hg_eq : Fintype.card Γ = g + 1 := by omega
    let eQ : Q ≃ Fin (q + 1) := (Fintype.equivFin Q).trans (finCongr hq_eq)
    let eG : Γ ≃ Fin (g + 1) := (Fintype.equivFin Γ).trans (finCongr hg_eq)
    let M' : CanonicalDetSpaceTM := ⟨q, g, k, reindexTapeATM eQ eG M⟩
    refine ⟨M', ⟨fun q' => hDet.1 (eQ.symm q'), fun q' a g' => by
      simpa [M', reindexTapeATM] using hDet.2 (eQ.symm q') a (eG.symm g')⟩, fun x => ?_⟩
    obtain ⟨⟨t, hH⟩, hSB, hAcc⟩ := hDec x
    have hinit : M'.tm.init = reindexTCfg eQ eG M.init := by
      simp [M', reindexTapeATM, reindexTCfg, PNP.CKSAlternatingTMCore.TapeATM.init]
    refine ⟨⟨t, ?_⟩, ?_, ?_⟩
    · rw [hinit]; exact (reindexTapeATM_haltsIn eQ eG M x t M.init).mpr hH
    · intro n d' hreach
      rw [hinit] at hreach
      obtain ⟨d, rfl, hreachM⟩ := reindexTapeATM_reach eQ eG M x hreach
      rw [reindexTCfg_size]
      exact hSB n d hreachM
    · rw [hinit, reindexTapeATM_accepts eQ eG M x hH]
      exact hAcc
  · rintro ⟨M, hDet, hDec⟩
    exact ⟨M.deg, Fin (M.numQ + 1), Fin (M.numG + 1), inferInstance, inferInstance, M.tm, hDet, hDec⟩

/-- **Anti-Collapse for `InClockedPSPACE`:** Because `CanonicalDetSpaceTM` is `Countable` while
`List Bool → Bool` is uncountable, there exists a language outside `InClockedPSPACE`. -/
theorem clocked_cf91_pspace_not_all :
    ∃ L : List Bool → Bool, ¬ InClockedPSPACE L := by
  by_contra hall
  push Not at hall
  have hcan : ∀ L : List Bool → Bool,
      ∃ M : CanonicalDetSpaceTM,
        M.tm.IsDet ∧ M.tm.DecidesInSpace (fun n => (n + 2) ^ M.deg) L :=
    fun L => (inClockedPSPACE_iff_canonical L).mp (hall L)
  let f : (List Bool → Bool) → CanonicalDetSpaceTM := fun L => Classical.choose (hcan L)
  have hf_inj : Function.Injective f := by
    intro L₁ L₂ hEq
    have h1 := (Classical.choose_spec (hcan L₁)).2
    have h2 := (Classical.choose_spec (hcan L₂)).2
    funext x
    have ha1 := (h1 x).2.2
    have ha2 := (h2 x).2.2
    change (((f L₁).tm.toATM x).Accepts (f L₁).tm.init ↔ L₁ x = true) at ha1
    change (((f L₂).tm.toATM x).Accepts (f L₂).tm.init ↔ L₂ x = true) at ha2
    rw [hEq] at ha1
    have hiff : L₁ x = true ↔ L₂ x = true := ha1.symm.trans ha2
    cases hL1 : L₁ x <;> cases hL2 : L₂ x <;> simp_all
  exact absurd hf_inj.countable not_countable_of_uncountable_lang
where
  not_countable_of_uncountable_lang : ¬ Countable (List Bool → Bool) := by
    intro hC
    obtain ⟨g, hg⟩ := exists_surjective_nat (List Bool → Bool)
    let diag : List Bool → Bool := fun x => !g x.length x
    obtain ⟨k, hk⟩ := hg diag
    have hcontra : diag (List.replicate k false) = g k (List.replicate k false) :=
      congrFun hk.symm (List.replicate k false)
    simp only [diag, List.length_replicate] at hcontra
    cases h : g k (List.replicate k false) <;> simp [h] at hcontra

/-! ### Subsection 3.2: Clocked Uniform Bottleneck Machines (`Type 0`, `Countable`) -/

/-- Unary bitstring encoding of a constant-width bottleneck state `q : Fin W`. -/
def encFinUnary {W : ℕ} (q : Fin W) : Word :=
  List.replicate q.val true

/-- Decoder inverting `encFinUnary` on valid words (returning `0` on out-of-range inputs). -/
def decFinUnary (W : ℕ) (hW : 0 < W) (w : Word) : Fin W :=
  if h : w.length < W then ⟨w.length, h⟩ else ⟨0, hW⟩

/-- `decFinUnary` is an exact left inverse of `encFinUnary`. -/
@[simp] theorem decFinUnary_encFinUnary {W : ℕ} (hW : 0 < W) (q : Fin W) :
    decFinUnary W hW (encFinUnary q) = q := by
  simp [decFinUnary, encFinUnary, q.isLt]

/-- Strictly `Type 0`, `Countable` clocked width-`W` uniform bottleneck machine: executes
`2 ^ (expC * (|x| + 2) ^ expD)` passes, where each pass `(x, t, q) ↦ q'` is evaluated by a single
uniform physical `PNP.BinaryMachine.Program` within transition clock `passCoeff * (|pkt| + 1) ^ passDeg`. -/
structure ClockedUniformBottleneckMachine (W : ℕ) : Type where
  -- Leading coefficient of the pass-count exponent `E(n) = expC * (n + 2) ^ expD`.
  expC : ℕ
  -- Polynomial degree of the pass-count exponent.
  expD : ℕ
  -- Initial width-`W` bottleneck state.
  init : Fin W
  -- Final acceptance predicate on `Fin W`.
  accept : Fin W → Bool
  -- Uniform physical 3-symbol `BinaryMachine` transducer computing each pass transition.
  passProg : PNP.BinaryMachine.Program
  -- Leading coefficient of the per-pass physical transition clock.
  passCoeff : ℕ
  -- Polynomial degree of the per-pass physical transition clock.
  passDeg : ℕ

/-- `ClockedUniformBottleneckMachine W` is `Countable` for every width `W`. -/
instance instCountableClockedUniformBottleneckMachine (W : ℕ) :
    Countable (ClockedUniformBottleneckMachine W) := by
  let Pack := ℕ × ℕ × Fin W × (Fin W → Bool) × PNP.BinaryMachine.Program × ℕ × ℕ
  let toPack : ClockedUniformBottleneckMachine W → Pack := fun M =>
    (M.expC, M.expD, M.init, M.accept, M.passProg, M.passCoeff, M.passDeg)
  refine Function.Injective.countable (f := toPack) ?_
  intro M₁ M₂ h
  cases M₁; cases M₂
  simp only [toPack, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl

/-- Pass-count exponent `E(n) = expC * (n + 2) ^ expD`. -/
def ClockedUniformBottleneckMachine.expBound {W : ℕ}
    (M : ClockedUniformBottleneckMachine W) (n : ℕ) : ℕ :=
  M.expC * (n + 2) ^ M.expD

/-- Canonical input packet `pairWord x (pairWord (encBitsBE (E |x|) t) (encFinUnary q))` passed
to `M.passProg` on pass `t` and bottleneck state `q`. -/
def ClockedUniformBottleneckMachine.passPacket {W : ℕ}
    (M : ClockedUniformBottleneckMachine W) (x : Word) (t : ℕ) (q : Fin W) : Word :=
  pairWord x (pairWord (encBitsBE (M.expBound x.length) t) (encFinUnary q))

/-- Per-pass physical `BinaryMachine` transition clock `passCoeff * (|pkt| + 1) ^ passDeg`. -/
def ClockedUniformBottleneckMachine.passClock {W : ℕ}
    (M : ClockedUniformBottleneckMachine W) (pktLen : ℕ) : ℕ :=
  M.passCoeff * (pktLen + 1) ^ M.passDeg

/-- Single-pass transition `q ↦ q'` produced by running `M.passProg` under its polynomial clock. -/
def ClockedUniformBottleneckMachine.passStep {W : ℕ} (hW : 0 < W)
    (M : ClockedUniformBottleneckMachine W) (x : Word) (t : ℕ) (q : Fin W) : Fin W :=
  let pkt := M.passPacket x t q
  match evalTransducer M.passProg pkt (M.passClock pkt.length) with
  | some out => decFinUnary W hW out
  | none => ⟨0, hW⟩

/-- Every reachable pass `(x, t, q)` halts explicitly within `M.passClock |pkt|` transitions and
outputs a canonical state encoding `encFinUnary q'`. -/
def ClockedUniformBottleneckMachine.HaltsOnAll {W : ℕ} (_hW : 0 < W)
    (M : ClockedUniformBottleneckMachine W) : Prop :=
  ∀ (x : Word) (t : ℕ) (q : Fin W), t < 2 ^ M.expBound x.length →
    ∃ q' : Fin W,
      evalTransducer M.passProg (M.passPacket x t q)
        (M.passClock (M.passPacket x t q).length) = some (encFinUnary q')

/-- Every reachable pass induces a bijection (permutation) on `Fin W`. -/
def ClockedUniformBottleneckMachine.IsPerm {W : ℕ} (hW : 0 < W)
    (M : ClockedUniformBottleneckMachine W) : Prop :=
  ∀ (x : Word) (t : ℕ), t < 2 ^ M.expBound x.length → Function.Bijective (M.passStep hW x t)

/-- State reached after executing passes `0, 1, ..., k - 1` sequentially from `M.init`. -/
def ClockedUniformBottleneckMachine.runPasses {W : ℕ} (hW : 0 < W)
    (M : ClockedUniformBottleneckMachine W) (x : Word) : ℕ → Fin W
  | 0 => M.init
  | t + 1 => M.passStep hW x t (M.runPasses hW x t)

/-- Final Boolean output of `M` on input `x` after all `2 ^ M.expBound x.length` passes. -/
def ClockedUniformBottleneckMachine.eval {W : ℕ} (hW : 0 < W)
    (M : ClockedUniformBottleneckMachine W) (x : Word) : Bool :=
  M.accept (M.runPasses hW x (2 ^ M.expBound x.length))

/-- Genuine clocked width-`W` uniform bottleneck complexity class. -/
def InClockedUniformBottleneck (W : ℕ) (L : List Bool → Bool) : Prop :=
  ∃ (hW : 0 < W) (M : ClockedUniformBottleneckMachine W),
    M.HaltsOnAll hW ∧ ∀ x : Word, M.eval hW x = L x

/-- Genuine clocked width-`W` uniform permutation-bottleneck complexity class. -/
def InClockedUniformPermBottleneck (W : ℕ) (L : List Bool → Bool) : Prop :=
  ∃ (hW : 0 < W) (M : ClockedUniformBottleneckMachine W),
    M.HaltsOnAll hW ∧ M.IsPerm hW ∧ ∀ x : Word, M.eval hW x = L x

/-- Every clocked width-`W` permutation-bottleneck language is a clocked width-`W` bottleneck
language. -/
theorem inClockedUniformPermBottleneck_subset_inClockedUniformBottleneck {W : ℕ}
    {L : List Bool → Bool} (h : InClockedUniformPermBottleneck W L) :
    InClockedUniformBottleneck W L :=
  let ⟨hW, M, hH, _, hE⟩ := h
  ⟨hW, M, hH, hE⟩

/-- **Anti-Collapse for `InClockedUniformBottleneck`:** Because
`ClockedUniformBottleneckMachine W` is `Countable`, there exists a language outside
`InClockedUniformBottleneck W` for every width `W`. -/
theorem clocked_cf91_bottleneck_not_all (W : ℕ) :
    ∃ L : List Bool → Bool, ¬ InClockedUniformBottleneck W L := by
  by_cases hW : 0 < W
  · have : Nonempty (ClockedUniformBottleneckMachine W) := ⟨⟨0, 0, ⟨0, hW⟩, fun _ => false, [], 0, 0⟩⟩
    obtain ⟨g, hg⟩ := exists_surjective_nat (ClockedUniformBottleneckMachine W)
    refine ⟨fun x => !(g x.length).eval hW x, ?_⟩
    rintro ⟨_, M, _, hE⟩
    obtain ⟨k, hk⟩ := hg M
    have hcontra := hE (List.replicate k false)
    simp only [List.length_replicate, hk] at hcontra
    cases h : M.eval hW (List.replicate k false) <;> simp [h] at hcontra
  · refine ⟨fun _ => false, ?_⟩
    rintro ⟨hpos, _⟩; exact hW hpos

private theorem core_eq_encFinUnary_lt :
    ∀ k : ℕ, CorePolyTimeFn (fun w : Word => [decide (w.length < k ∧ w = List.replicate w.length true)])
  | 0 => (core_const [false]).of_eq fun _ => by simp
  | k + 1 => by
    have hprev := core_eq_encFinUnary_lt k
    have heq : CorePolyTimeFn (fun w : Word => [w == List.replicate k true]) :=
      core_eq core_id (core_const (List.replicate k true))
    refine (core_iteBool heq (core_const [true]) hprev).of_eq fun w => ?_
    by_cases h1 : w = List.replicate k true
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, List.length_replicate,
        Nat.lt_succ_self, true_and, decide_true]
    · have hbeq : (w == List.replicate k true) = false := beq_false_of_ne h1
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      congr 1; apply decide_eq_decide.mpr
      constructor
      · rintro ⟨hlt, hrep⟩; exact ⟨Nat.lt_succ_of_lt hlt, hrep⟩
      · rintro ⟨hlt, hrep⟩
        refine ⟨?_, hrep⟩
        by_contra hge
        have hlen : w.length = k := by omega
        exact h1 (hlen ▸ hrep)

private theorem runBM_extract_core (prog : PNP.BinaryMachine.Program) (coeff deg : ℕ) :
    CorePolyTimeFn (fun pkt : Word =>
      PNP.HeytingFPBinaryBridge.tapeWord
        (PNP.BinaryMachine.boundedRun prog (coeff * (pkt.length + 1) ^ deg)
          (PNP.BinaryMachine.initial pkt)).1.2) := by
  have hhr := core_snd_of (core_snd_of
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_runBMConfig prog coeff deg))
  refine (core_comp PNP.HeytingFPBinaryBridge.core_extractTapeWord
    (core_append (core_fst_of hhr) (core_snd_of hhr))).of_eq fun pkt => ?_
  set final := (PNP.BinaryMachine.boundedRun prog (coeff * (pkt.length + 1) ^ deg)
    (PNP.BinaryMachine.initial pkt)).1
  have hst : fstWord (sndWord (sndWord (PNP.HeytingFPBinaryBridge.encCfg final))) ++
      sndWord (sndWord (sndWord (PNP.HeytingFPBinaryBridge.encCfg final))) =
      PNP.HeytingFPBinaryBridge.encSymList (final.2.2.1 :: final.2.2.2) := by
    simp [PNP.HeytingFPBinaryBridge.encCfg, PNP.HeytingFPBinaryBridge.encSymList]
  rw [hst]
  rw [PNP.HeytingFPBinaryBridge.foldl_readPrefixStep_enc (final.2.2.1 :: final.2.2.2) _ [] _
    (by rw [PNP.HeytingFPBinaryBridge.encSymList_length]; omega)]
  simp only [sndWord_pairWord, List.append_nil, List.reverse_reverse]
  rfl

/-- Width lifting for clocked bottleneck machines (`W₁ ≤ W₂`), acting as the identity on states
`q ≥ W₁` so both `HaltsOnAll` and `IsPerm` are preserved simultaneously. -/
private theorem lift_bottleneck_width {W₁ W₂ : ℕ} (hW₁ : 0 < W₁) (hle : W₁ ≤ W₂)
    (M : ClockedUniformBottleneckMachine W₁) (hH : M.HaltsOnAll hW₁) :
    let hW₂ : 0 < W₂ := lt_of_lt_of_le hW₁ hle
    ∃ M' : ClockedUniformBottleneckMachine W₂,
      M'.expC = M.expC ∧ M'.expD = M.expD ∧
      M'.HaltsOnAll hW₂ ∧
      (∀ x t (q : Fin W₂), t < 2 ^ M.expBound x.length →
        M'.passStep hW₂ x t q =
          if hq : q.val < W₁ then ⟨(M.passStep hW₁ x t ⟨q.val, hq⟩).val,
            lt_of_lt_of_le (M.passStep hW₁ x t ⟨q.val, hq⟩).isLt hle⟩
          else q) ∧
      (∀ x, M'.eval hW₂ x = M.eval hW₁ x) := by
  intro hW₂
  let qWordFn : Word → Word := fun pkt => sndWord (sndWord pkt)
  let rawOutFn : Word → Word := fun pkt =>
    PNP.HeytingFPBinaryBridge.tapeWord
      (PNP.BinaryMachine.boundedRun M.passProg (M.passCoeff * (pkt.length + 1) ^ M.passDeg)
        (PNP.BinaryMachine.initial pkt)).1.2
  let liftedFn : Word → Word := fun pkt =>
    if (qWordFn pkt).length < W₁ ∧ qWordFn pkt = List.replicate (qWordFn pkt).length true then
      rawOutFn pkt
    else qWordFn pkt
  have hqWord : CorePolyTimeFn qWordFn := core_snd_of core_snd
  have hcond : CorePolyTimeFn (fun pkt =>
      [decide ((qWordFn pkt).length < W₁ ∧ qWordFn pkt = List.replicate (qWordFn pkt).length true)]) :=
    core_comp (core_eq_encFinUnary_lt W₁) hqWord
  have hlifted_core : CorePolyTimeFn liftedFn := by
    refine (core_iteBool hcond (runBM_extract_core M.passProg M.passCoeff M.passDeg) hqWord).of_eq fun pkt => ?_
    dsimp only [liftedFn]
    by_cases hc : (qWordFn pkt).length < W₁ ∧ qWordFn pkt = List.replicate (qWordFn pkt).length true
    · have hd : decide ((qWordFn pkt).length < W₁ ∧ qWordFn pkt = List.replicate (qWordFn pkt).length true) = true :=
        decide_eq_true hc
      rw [hd]; split_ifs <;> first | rfl | contradiction
    · have hd : decide ((qWordFn pkt).length < W₁ ∧ qWordFn pkt = List.replicate (qWordFn pkt).length true) = false :=
        decide_eq_false hc
      rw [hd]; split_ifs <;> first | rfl | contradiction
  obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn liftedFn).mp hlifted_core
  let M' : ClockedUniformBottleneckMachine W₂ :=
    { expC := M.expC
      expD := M.expD
      init := ⟨M.init.val, lt_of_lt_of_le M.init.isLt hle⟩
      accept := fun q => if hq : q.val < W₁ then M.accept ⟨q.val, hq⟩ else false
      passProg := w.prog
      passCoeff := w.coeff
      passDeg := w.deg }
  have hexp : ∀ n, M'.expBound n = M.expBound n := fun _ => rfl
  have hstep : ∀ x t (q : Fin W₂), t < 2 ^ M.expBound x.length →
      evalTransducer M'.passProg (M'.passPacket x t q)
        (M'.passClock (M'.passPacket x t q).length) =
        some (encFinUnary (if hq : q.val < W₁ then
          ⟨(M.passStep hW₁ x t ⟨q.val, hq⟩).val,
            lt_of_lt_of_le (M.passStep hW₁ x t ⟨q.val, hq⟩).isLt hle⟩ else q)) := by
    intro x t q ht
    have hspec := w.spec (M'.passPacket x t q)
    change evalTransducer M'.passProg (M'.passPacket x t q)
      (M'.passClock (M'.passPacket x t q).length) = some (liftedFn (M'.passPacket x t q)) at hspec
    rw [hspec]; congr 1
    have hqW : qWordFn (M'.passPacket x t q) = encFinUnary q := by
      simp [qWordFn, ClockedUniformBottleneckMachine.passPacket, sndWord_pairWord]
    dsimp only [liftedFn]
    rw [hqW]
    by_cases hq : q.val < W₁
    · have hcondTrue : (encFinUnary q).length < W₁ ∧
          encFinUnary q = List.replicate (encFinUnary q).length true := by
        simp [encFinUnary, hq]
      rw [show (if (encFinUnary q).length < W₁ ∧ encFinUnary q = List.replicate (encFinUnary q).length true
            then rawOutFn (M'.passPacket x t q) else encFinUnary q) = rawOutFn (M'.passPacket x t q)
          from ite_eq_left_iff.mpr fun h => absurd hcondTrue h]
      simp only [hq, ↓reduceDIte]
      have hMpkt : M'.passPacket x t q = M.passPacket x t ⟨q.val, hq⟩ := by
        simp [ClockedUniformBottleneckMachine.passPacket, hexp, encFinUnary]
      obtain ⟨q', hq'⟩ := hH x t ⟨q.val, hq⟩ ht
      have hstepM : M.passStep hW₁ x t ⟨q.val, hq⟩ = q' := by
        simp [ClockedUniformBottleneckMachine.passStep, hq']
      rw [hstepM]
      have hraw : rawOutFn (M'.passPacket x t q) = encFinUnary q' := by
        rw [hMpkt]
        unfold evalTransducer PNP.HeytingFPBinaryBridge.haltWordOutput at hq'
        split_ifs at hq'
        exact Option.some.inj hq'
      rw [hraw]; rfl
    · have hcondFalse : ¬ ((encFinUnary q).length < W₁ ∧
          encFinUnary q = List.replicate (encFinUnary q).length true) := by
        simp [encFinUnary, hq]
      simp [hcondFalse, hq]
  have hH' : M'.HaltsOnAll hW₂ := fun x t q ht => ⟨_, hstep x t q ht⟩
  have hps' : ∀ x t (q : Fin W₂), t < 2 ^ M.expBound x.length →
      M'.passStep hW₂ x t q =
        if hq : q.val < W₁ then ⟨(M.passStep hW₁ x t ⟨q.val, hq⟩).val,
          lt_of_lt_of_le (M.passStep hW₁ x t ⟨q.val, hq⟩).isLt hle⟩
        else q := fun x t q ht => by
    unfold ClockedUniformBottleneckMachine.passStep
    dsimp only
    rw [hstep x t q ht]
    exact decFinUnary_encFinUnary hW₂ _
  have hrun : ∀ x k, k ≤ 2 ^ M.expBound x.length →
      M'.runPasses hW₂ x k =
        ⟨(M.runPasses hW₁ x k).val, lt_of_lt_of_le (M.runPasses hW₁ x k).isLt hle⟩ := by
    intro x k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [ClockedUniformBottleneckMachine.runPasses]
      rw [ih (Nat.le_of_succ_le hk), hps' x k _ (Nat.lt_of_succ_le hk)]
      have hlt := (M.runPasses hW₁ x k).isLt
      simp [hlt]
  refine ⟨M', rfl, rfl, hH', hps', fun x => ?_⟩
  simp only [ClockedUniformBottleneckMachine.eval, hexp, hrun x _ le_rfl]
  have hlt := (M.runPasses hW₁ x (2 ^ M.expBound x.length)).isLt
  simp [M', hlt]

/-- Width monotonicity for `InClockedUniformBottleneck` (`W₁ ≤ W₂`). -/
theorem inClockedUniformBottleneck_mono {W₁ W₂ : ℕ} (hle : W₁ ≤ W₂) {L : List Bool → Bool}
    (h : InClockedUniformBottleneck W₁ L) : InClockedUniformBottleneck W₂ L := by
  obtain ⟨hW₁, M, hH, hE⟩ := h
  obtain ⟨M', _, _, hH', _, hEv⟩ := lift_bottleneck_width hW₁ hle M hH
  exact ⟨lt_of_lt_of_le hW₁ hle, M', hH', fun x => (hEv x).trans (hE x)⟩

/-- Width monotonicity for `InClockedUniformPermBottleneck` (`W₁ ≤ W₂`). -/
theorem inClockedUniformPermBottleneck_mono {W₁ W₂ : ℕ} (hle : W₁ ≤ W₂) {L : List Bool → Bool}
    (h : InClockedUniformPermBottleneck W₁ L) : InClockedUniformPermBottleneck W₂ L := by
  obtain ⟨hW₁, M, hH, hP, hE⟩ := h
  have hW₂ : 0 < W₂ := lt_of_lt_of_le hW₁ hle
  obtain ⟨M', hexpC, hexpD, hH', hps', hEv⟩ := lift_bottleneck_width hW₁ hle M hH
  refine ⟨hW₂, M', hH', fun x t ht => ?_, fun x => (hEv x).trans (hE x)⟩
  have ht' : t < 2 ^ M.expBound x.length := by
    simpa [ClockedUniformBottleneckMachine.expBound, hexpC, hexpD] using ht
  obtain ⟨hInj, hSurj⟩ := hP x t ht'
  constructor
  · intro q₁ q₂ heq
    rw [hps' x t q₁ ht', hps' x t q₂ ht'] at heq
    by_cases h1 : q₁.val < W₁ <;> by_cases h2 : q₂.val < W₁
    · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      have hfin : (⟨q₁.val, h1⟩ : Fin W₁) = ⟨q₂.val, h2⟩ := hInj (Fin.ext heq)
      exact Fin.ext (congrArg (fun z : Fin W₁ => z.val) hfin)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hlt := (M.passStep hW₁ x t ⟨q₁.val, h1⟩).isLt
      have hval := congrArg Fin.val heq
      dsimp only at hval; omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hlt := (M.passStep hW₁ x t ⟨q₂.val, h2⟩).isLt
      have hval := congrArg Fin.val heq
      dsimp only at hval; omega
    · simp only [h1, h2, ↓reduceDIte] at heq; exact heq
  · intro y
    by_cases hy : y.val < W₁
    · obtain ⟨q, hq⟩ := hSurj ⟨y.val, hy⟩
      refine ⟨⟨q.val, lt_of_lt_of_le q.isLt hle⟩, ?_⟩
      rw [hps' x t _ ht']
      simp [q.isLt, hq]
    · refine ⟨y, ?_⟩
      rw [hps' x t y ht']
      simp [hy]

end ClockedCF91Repair

end PNP.ClockedCF91BF99AndKV87SpaceRepair
