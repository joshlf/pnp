/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DoronTell23MinimalMemoryDerand
import PNP.DPTW25CatalyticDerandBPL
import PNP.KV87ProbSpaceAndConstructibilityCore
import PNP.NearMaxCircuitAndLinearBounds
import PNP.BassilySmithShuffleSeparationCore
import PNP.ClockedDerandCRTYAndLiuPassRepair

/-!
# Clocked Space-Bounded Soundness Repair for `Doron–Tell '23` and `DPTW '25`

This module provides an additive, zero-tracked-edit soundness audit and clocked repair for:

1. **Doron–Tell (`CCC '23`, LIPIcs 264:11, `doi:10.4230/LIPIcs.CCC.2023.11`):**
   - **Legacy refutations:** proves `dorontell23_logspace_crypto_prg_isEmpty` (at `n = 1` and
     constant-`true` distinguisher, the legacy inequality yields `24 ≤ 8`), and proves the hidden
     unbounded-distinguisher co-defect `dorontell23_rescaled_unbounded_D_still_isEmpty`: even
     after correcting the scaling factor to exact two-sided `12 * |gHits * 2^(n^C) - uHits *
     2^(n^eta)| ≤ 2^(n^C + n^eta)`, quantifying over unconstrained Boolean distinguishers
     `D : (Fin (n^C) → Bool) → Bool` still forces emptiness whenever `1 ≤ eta < C` (witnessed at
     `n = 2` by the range indicator `D_range`, where `12 * 48 = 576 > 64`).
   - **Repaired clocked carriers:** defines `ClockedLogspaceCryptoPRG` backed by a concrete
     two-way space-bounded deterministic Turing machine (`KV87.DSpaceTM`), size-bounded
     `B2Circuit` distinguishers (`D.varCount = n ^ C`, `D.size ≤ distSize n`), and an explicit
     asymptotic threshold `n₀` (`∀ n ≥ n₀`), together with `ClockedSpaceCompressedProgram`.
   - **Inhabitedness, anti-collapse, and scoped non-uniform counting:**
     - **Witness #1 (zero-stretch `eta = C`):** concrete `KV87.DSpaceTM` (`seedIndexOrParityTM`)
       copying bit `i` of the seed in `O(log(n^eta))` worktape space with exact `0` bias against
       all well-formed `B2Circuit`s for every `n ≥ 1`.
     - **Witness #2 (strictly stretching `eta < C`):** concrete `KV87.DSpaceTM` parity extension
       achieving exact `0` bias against all `0`-gate `B2Circuit`s for `eta = 1, C = 2, n ≥ 2`
       (and defeated with exact bias `1/2` by a `2`-gate parity circuit), plus a finite `3`-wise
       independent witness `(s₀, s₁, s₂) ↦ (s₀, s₁, s₂, s₀ ⊕ s₁ ⊕ s₂)` fooling all `3`-juntas
       with exact `0` bias while caught with exact bias `1/2` by `4`-bit parity.
     - **Anti-collapse:** constant-`false` `DSpaceTM` fails against the `0`-gate wire circuit
       `x_0` (`bias = 1/2 > 1/12`).
     - **Non-uniform Shannon counting existence (explicitly non-uniform scope):** proves via
       `BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le` that a non-uniform generator
       table fooling any finite family of `B2Circuit`s of size `≤ S` exists once
       `2 * |ℱ| * exp(-K / 288) < 1`; explicitly scoped to non-uniform existence (not uniform
       logspace `DSpaceTM` against all polynomial-size circuits).
   - **Re-anchored flagship theorems:** re-anchors all three `Doron–Tell '23` derandomization
     theorems (`(2 + c/C) S` black-box, `(2 + c/C) S` non-black-box compression, and `(1 + c/C) S`
     catalytic reuse) while reusing `HaltingProbSpaceMachine`, `cfgAsCounterMachine_coin_equiv`,
     `cfgAsCounter_majority_sound`, and `BKLS16.RestoresOnHalt` verbatim.

2. **Doron–Pyne–Tell–Williams (`STOC '25`, `doi:10.1145/3717823.3718303`):**
   - **Legacy refutations:** proves `dptw25_unclocked_deteval_trivial` (trivial decider without
     any circuit-hardness hypothesis) and `dptw25_unclocked_uspace_isolation_collapse` (collapse
     of unclocked `USpaceIsolationSystem` for arbitrary language pairs).
   - **Clocked `InClockedUSPACE` (`Word → Bool`):** defined directly over `KV87.NSpaceTM` by
     exact unique accepting path on YES inputs and zero accepting paths on NO inputs, aligned on
     `Word → Bool` with `KV87.InDSPACE` and `KV87.InNSPACE`. Proves the full inclusion chain
     `KV87.InDSPACE s L → InClockedUSPACE s L → KV87.InNSPACE s L`, an explicit 2-path diamond
     machine witnessing the `NSPACE` vs `USPACE` syntactic distinction, and countable diagonal
     anti-collapse `∃ L : Word → Bool, ¬ InClockedUSPACE s L`.
   - **Re-anchored `DPTW '25` interfaces & synthesis:** re-anchors polynomial-uniform hardness to
     `KV87.InDSPACE (O(log n))`, `ClockedUSpaceIsolationSystem` onto `InClockedUSPACE`, and the
     unified synthesis onto `ClockedDerandCRTYAndLiuPassRepair.ClockedCRTYNethBootstrap`.
-/

set_option autoImplicit false

namespace PNP.ClockedSpaceDoronTellAndDPTW25Repair

open scoped BigOperators
open PNP.OracleCircuit (Word)
open PNP.NearMaxCircuitAndLinearBounds (B2Op B2Out B2Gate B2Circuit)
open PNP.CuttingPlanesWordArith (encodeNatB decodeNatB decodeNatB_nil decodeNatB_cons decodeNatB_encodeNatB)
open PNP.BinaryRatPolyWordCore (encodeNatB_length_le_log2)
open PNP.KV87ProbSpaceAndConstructibilityCore
  (TapeEndSym Dir readInput moveFin moveInput moveWork Config updateTape applyTransition
   DSpaceTM NSpaceTM InDSPACE InNSPACE)
open PNP.DoronTell23MinimalMemoryDerand
  (HaltingProbSpaceMachine seqTapeRunFrom cfgAsCounterRunFrom cfgAsCounterMachine_coin_equiv
   cfgAsCounter_majority_sound clog_pow_add_two_le
   doronTell23_2plus_c_over_C_space_ineq doronTell23_1plus_c_over_C_space_ineq)
open PNP.BKLS16CatalyticNondetAndHierarchyCore (CatNDMachine RestoresOnHalt CanReachHalt)
open PNP.BassilySmithShuffleSeparationCore (prodSeqProbDist hoeffding_prodSeq_le)
open PNP.IK10MomentMethodChernoffCore (ProbDist expect probEvent unifProbDist)

/-! ## Section 1: `Doron–Tell '23` Legacy Defect Refutations -/

/-- **Refutation 1 (`dorontell23_logspace_crypto_prg_isEmpty`):**
Legacy `DoronTell23.LogspaceCryptoPRG eta C cCry cOver` is provably `IsEmpty` for EVERY
`(eta, C, cCry, cOver)`: at `n = 1` and constant-`true` distinguisher `D _ := true`,
`fools_uniform` asserts `2 * 12 ≤ 2 * 2 + 2 ^ 2`, i.e., `24 ≤ 8`. -/
theorem dorontell23_logspace_crypto_prg_isEmpty (eta C cCry cOver : Nat) :
    IsEmpty (PNP.DoronTell23MinimalMemoryDerand.LogspaceCryptoPRG eta C cCry cOver) := by
  refine ⟨fun G => ?_⟩
  have h := G.fools_uniform 1 (fun _ => true)
  simp only [one_pow, Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h
  omega

/-- Exact two-sided rescaled PRG fooling condition quantified over ALL unconstrained Boolean
distinguishers `D : (Fin (n ^ C) → Bool) → Bool` (testing the hidden unbounded-`D` co-defect). -/
def RescaledUnboundedPRG (eta C : Nat) : Prop :=
  ∃ genBit : (n : Nat) → (Fin (n ^ eta) → Bool) → Fin (n ^ C) → Bool,
    ∀ (n : Nat) (D : (Fin (n ^ C) → Bool) → Bool),
      let gHits := (Finset.univ.filter fun s : Fin (n ^ eta) → Bool => D (genBit n s) = true).card
      let uHits := (Finset.univ.filter fun r : Fin (n ^ C) → Bool => D r = true).card
      12 * Int.natAbs ((gHits : Int) * (2 ^ (n ^ C) : Nat) -
        (uHits : Int) * (2 ^ (n ^ eta) : Nat)) ≤ 2 ^ (n ^ C + n ^ eta)

/-- Concrete arithmetic probe at `n = 2, eta = 1, C = 2` for the range indicator `D_range`:
`12 * |4 * 16 - 4 * 4| = 12 * 48 = 576 > 64 = 2^(4 + 2)`. -/
theorem dorontell23_unbounded_range_probe_decide :
    12 * 48 = 576 ∧ 64 < 576 := by
  decide

/-- **Refutation 2 (`dorontell23_rescaled_unbounded_D_still_isEmpty`):**
Even after repairing the scaling typo in `LogspaceCryptoPRG.fools_uniform`, quantifying over
unconstrained distinguishers `D : (Fin (n ^ C) → Bool) → Bool` STILL forces emptiness whenever
`1 ≤ eta < C`: at `n = 2`, `D_range r := decide (∃ s, genBit 2 s = r)` achieves `gHits = 2^(2^eta)`
and `uHits ≤ 2^(2^eta) ≤ 2^(2^C) / 4`, giving advantage `≥ 3/4 > 1/12`. -/
theorem dorontell23_rescaled_unbounded_D_still_isEmpty {eta C : Nat}
    (hEta : 1 ≤ eta) (hLt : eta < C) :
    ¬ RescaledUnboundedPRG eta C := by
  classical
  rintro ⟨genBit, hFool⟩
  let D : (Fin (2 ^ C) → Bool) → Bool := fun r =>
    decide (∃ s : Fin (2 ^ eta) → Bool, genBit 2 s = r)
  have h := hFool 2 D
  dsimp only at h
  have hg : (Finset.univ.filter fun s : Fin (2 ^ eta) → Bool => D (genBit 2 s) = true).card =
      2 ^ (2 ^ eta) := by
    have hall : (Finset.univ.filter fun s : Fin (2 ^ eta) → Bool => D (genBit 2 s) = true) =
        Finset.univ := by
      ext s; simp [D]
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hu : (Finset.univ.filter fun r : Fin (2 ^ C) → Bool => D r = true).card ≤ 2 ^ (2 ^ eta) := by
    have hsub : (Finset.univ.filter fun r : Fin (2 ^ C) → Bool => D r = true) ⊆
        Finset.univ.image (genBit 2) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D, decide_eq_true_eq] at hr
      obtain ⟨s, hs⟩ := hr
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩
    calc (Finset.univ.filter fun r : Fin (2 ^ C) → Bool => D r = true).card
        ≤ (Finset.univ.image (genBit 2)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (2 ^ eta) → Bool)).card := Finset.card_image_le
      _ = 2 ^ (2 ^ eta) := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hexp_gap : 2 ^ eta + 2 ≤ 2 ^ C := by
    have h2e : 2 ≤ 2 ^ eta := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hEta)
    have hstep : 2 ^ (eta + 1) ≤ 2 ^ C := Nat.pow_le_pow_right (by omega) hLt
    rw [Nat.pow_succ'] at hstep
    omega
  have h4u : 4 * 2 ^ (2 ^ eta) ≤ 2 ^ (2 ^ C) := by
    have h1 : 2 ^ (2 ^ eta + 2) ≤ 2 ^ (2 ^ C) := Nat.pow_le_pow_right (by omega) hexp_gap
    rw [Nat.pow_add] at h1
    omega
  set A := 2 ^ (2 ^ eta)
  set B := 2 ^ (2 ^ C)
  set U := (Finset.univ.filter fun r : Fin (2 ^ C) → Bool => D r = true).card
  rw [hg] at h
  have hB_ge : 4 * U ≤ B := by omega
  have hAB : 2 ^ (2 ^ C + 2 ^ eta) = B * A := by rw [Nat.pow_add]
  have hsub_le : U * A ≤ A * B := by
    have : U ≤ B := by omega
    calc U * A ≤ B * A := Nat.mul_le_mul_right A this
      _ = A * B := Nat.mul_comm B A
  have hnat : ((A : Int) * (B : Nat) - (U : Int) * (A : Nat)) = ((A * B - U * A : Nat) : Int) := by
    rw [Int.ofNat_sub hsub_le]; push_cast; ring
  rw [hnat, Int.natAbs_natCast, hAB] at h
  have hApos : 1 ≤ A := Nat.one_le_two_pow
  have hBpos : 4 ≤ B := by omega
  have hdiff : 3 * B * A ≤ 4 * (A * B - U * A) := by
    have h1 : 4 * (A * B - U * A) + 4 * (U * A) = 4 * (A * B) := by
      have : U * A ≤ A * B := hsub_le; omega
    have h2 : 4 * (U * A) ≤ B * A := by
      calc 4 * (U * A) = (4 * U) * A := by ring
        _ ≤ B * A := Nat.mul_le_mul_right A hB_ge
    have h3 : A * B = B * A := Nat.mul_comm A B
    have h3BA : 3 * B * A = 3 * (A * B) := by ring
    omega
  have h9 : 9 * (B * A) ≤ 12 * (A * B - U * A) := by
    have : 9 * (B * A) = 3 * (3 * B * A) := by ring
    have : 12 * (A * B - U * A) = 3 * (4 * (A * B - U * A)) := by ring
    omega
  have hBApos : 1 ≤ B * A := Nat.mul_pos (by omega) hApos
  omega

/-! ## Section 2: Repaired Clocked `Doron–Tell '23` Space-Bounded PRG & Compression -/

/-- Doubles each seed bit `b ↦ [true, b]` so `[false, false]` acts as a unique self-delimiting
seed-end marker on the read-only input tape of a `KV87.DSpaceTM`. -/
def encodeSeedBits (s : Word) : Word :=
  s.flatMap (fun b => [true, b])

/-- Canonical prefix-free bit-query input `encodeSeedBits seed ++ [false, false] ++ encodeNatB idx`
for space-bounded `KV87.DSpaceTM` evaluation of a PRG or compressed program. -/
def encodePRGQuery (seed : Word) (bitIdx : Nat) : Word :=
  encodeSeedBits seed ++ [false, false] ++ encodeNatB bitIdx

/-- **Repaired Clocked Logspace Cryptographic PRG (`ClockedLogspaceCryptoPRG`):**
Replaces the empty legacy `LogspaceCryptoPRG` with:
1. a concrete two-way deterministic space-bounded Turing machine `machine : KV87.DSpaceTM Q Γ`
   computing bit `bitIdx` of `genBit n seed` on `encodePRGQuery (List.ofFn seed) bitIdx.val`
   within worktape space `evalSpace n ≤ cCry * Nat.clog 2 (n ^ eta + 2) + cOver`,
2. size-bounded `B2Circuit` distinguishers (`D.WellFormed`, `D.varCount = n ^ C`,
   `D.size ≤ distSize n`),
3. an explicit asymptotic threshold `n₀` (`∀ n ≥ n₀`), and
4. the exact rescaled two-sided `1 / 12` fooling inequality. -/
structure ClockedLogspaceCryptoPRG (eta C cCry cOver : Nat) (distSize : Nat → Nat) (n₀ : Nat) :
    Type 1 where
  -- Finite control state type of the evaluating `DSpaceTM`.
  Q : Type
  -- Finite worktape alphabet of the evaluating `DSpaceTM`.
  Γ : Type
  -- Finiteness of control states.
  finQ : Fintype Q
  -- Decidable equality on control states.
  decQ : DecidableEq Q
  -- Finiteness of worktape alphabet.
  finΓ : Fintype Γ
  -- Decidable equality on worktape alphabet.
  decΓ : DecidableEq Γ
  -- Concrete deterministic space-bounded Turing machine computing `genBit`.
  machine : DSpaceTM Q Γ
  -- Bit-query generator `(n, seed, i) ↦ bit`.
  genBit : (n : Nat) → (Fin (n ^ eta) → Bool) → Fin (n ^ C) → Bool
  -- Worktape space bound per output bit.
  evalSpace : Nat → Nat
  -- Logarithmic space bound `≤ cCry * clog₂(n^η + 2) + cOver`.
  space_le : ∀ n : Nat, evalSpace n ≤ cCry * Nat.clog 2 (n ^ eta + 2) + cOver
  -- Operational soundness: `machine` decides every query bit in space `evalSpace n`.
  machine_computes :
    ∀ (n : Nat), n₀ ≤ n → ∀ (seed : Fin (n ^ eta) → Bool) (i : Fin (n ^ C)),
      let x := encodePRGQuery (List.ofFn seed) i.val
      (genBit n seed i = true → @DSpaceTM.Accepts Q Γ decQ machine (evalSpace n) x) ∧
      (genBit n seed i = false → @DSpaceTM.Rejects Q Γ decQ machine (evalSpace n) x)
  -- Exact rescaled two-sided `1 / 12` fooling against all well-formed `B2Circuit`s of size
  -- `≤ distSize n` on `n ^ C` input variables for all `n ≥ n₀`.
  fools_circuits :
    ∀ (n : Nat), n₀ ≤ n → ∀ (D : B2Circuit),
      D.WellFormed → D.varCount = n ^ C → D.size ≤ distSize n →
      let gHits := (Finset.univ.filter fun s : Fin (n ^ eta) → Bool =>
        D.eval (List.ofFn (genBit n s)) = true).card
      let uHits := (Finset.univ.filter fun r : Fin (n ^ C) → Bool =>
        D.eval (List.ofFn r) = true).card
      12 * Int.natAbs ((gHits : Int) * (2 ^ (n ^ C) : Nat) -
        (uHits : Int) * (2 ^ (n ^ eta) : Nat)) ≤ 2 ^ (n ^ C + n ^ eta)

/-- **Repaired Clocked Space-Compressed Program (`ClockedSpaceCompressedProgram`):**
A concrete `KV87.DSpaceTM (Fin numStates) (Fin numSyms)` paired with a compressed seed word
`prog : Word` whose combined description (`prog.length`) is at most `compLen`, physically
evaluating every coordinate `fVal i` within worktape space `runSpace ≤ compSpace`. -/
structure ClockedSpaceCompressedProgram (fLen compLen compSpace : Nat) (fVal : Fin fLen → Bool) where
  -- Encoded compressed program string of length `≤ compLen`.
  prog : Word
  -- Description-size bound `≤ compLen`.
  len_le : prog.length ≤ compLen
  -- Fixed universal evaluator state count (bounded independently of `fLen`).
  numStates : Nat
  -- Fixed universal evaluator alphabet size.
  numSyms : Nat
  -- Evaluator control-description bound preventing truth-table hardwiring in `numStates`.
  ctrl_le : numStates + numSyms ≤ compLen + 32
  -- Concrete `KV87.DSpaceTM` evaluating `(prog, i)`.
  machine : DSpaceTM (Fin numStates) (Fin numSyms)
  -- Worktape space bound.
  runSpace : Nat
  -- Space bound certificate.
  space_le : runSpace ≤ compSpace
  -- Operational soundness on every output coordinate `i : Fin fLen`.
  machine_evals : ∀ i : Fin fLen,
    let x := encodePRGQuery prog i.val
    (fVal i = true → machine.Accepts runSpace x) ∧
    (fVal i = false → machine.Rejects runSpace x)

/-! ### Section 2.1: Concrete `KV87.DSpaceTM` Inhabitedness & Anti-Collapse Witnesses -/

/-- Worktape alphabet for `seedIndexOrParityTM`: blank sentinel, left-boundary marker at cell `0`,
and binary counter bits `false`/`true`. -/
inductive PRGWorkSym : Type
  -- Blank cell (right sentinel beyond copied index bits).
  | blank
  -- Left-boundary marker written at worktape cell `0`.
  | leftMark
  -- Binary counter bit stored in cells `1 .. k`.
  | bit (b : Bool)
  deriving DecidableEq, Repr

/-- `Fintype` instance for `PRGWorkSym` (`4` symbols). -/
instance instFintypePRGWorkSym : Fintype PRGWorkSym :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i.val with
        | 0 => .blank | 1 => .leftMark | 2 => .bit false | _ => .bit true
      invFun := fun s => match s with
        | .blank => ⟨0, by decide⟩ | .leftMark => ⟨1, by decide⟩
        | .bit false => ⟨2, by decide⟩ | .bit true => ⟨3, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s with | bit b => cases b <;> rfl | _ => rfl }

/-- Control states for `seedIndexOrParityTM` (`17` states). -/
inductive PRGState : Type
  -- Initial state: writes `leftMark` at cell `0` and enters `scanTag false`.
  | init
  -- Scanning seed bit-pair tag `[true, b]` (or delimiter `[false, false]`) with running XOR parity `p`.
  | scanTag (p : Bool)
  -- Reading seed bit `b` after tag `true`, updating parity `p ↦ xor p b`.
  | scanBit (p : Bool)
  -- Skipping second `false` of delimiter `[false, false]`.
  | skipDelim (p : Bool)
  -- Copying LSB-first `encodeNatB idx` bits onto worktape cells `1 .. k`.
  | copyIdx (p : Bool)
  -- Rewinding work head left to `leftMark` at cell `0`.
  | rewindWork (p : Bool)
  -- Rewinding input head left to `leftEnd` at pos `0`.
  | rewindIn (p : Bool)
  -- Checking if worktape counter is zero while scanning right over `bit false` to first `bit true`.
  | checkZero (p : Bool)
  -- Propagating LSB-first borrow leftward back to `leftMark`, flipping `bit false → bit true`.
  | borrowFlip (p : Bool)
  -- Advancing input head across the second cell of a `[true, b]` seed pair.
  | advSeed (p : Bool)
  -- Reading the target seed bit after tag `true` when counter reached `0`.
  | readOutBit
  -- Accepting halting state.
  | accept
  -- Rejecting halting state.
  | reject
  deriving DecidableEq, Repr

/-- `Fintype` instance for `PRGState` (`22` states). -/
instance instFintypePRGState : Fintype PRGState :=
  Fintype.ofEquiv (Fin 22)
    { toFun := fun i => match i.val with
        | 0 => .init | 1 => .scanTag false | 2 => .scanTag true
        | 3 => .scanBit false | 4 => .scanBit true
        | 5 => .skipDelim false | 6 => .skipDelim true
        | 7 => .copyIdx false | 8 => .copyIdx true
        | 9 => .rewindWork false | 10 => .rewindWork true
        | 11 => .rewindIn false | 12 => .rewindIn true
        | 13 => .checkZero false | 14 => .checkZero true
        | 15 => .borrowFlip false | 16 => .borrowFlip true
        | 17 => .advSeed false | 18 => .advSeed true
        | 19 => .readOutBit | 20 => .accept | _ => .reject
      invFun := fun q => match q with
        | .init => ⟨0, by decide⟩
        | .scanTag false => ⟨1, by decide⟩ | .scanTag true => ⟨2, by decide⟩
        | .scanBit false => ⟨3, by decide⟩ | .scanBit true => ⟨4, by decide⟩
        | .skipDelim false => ⟨5, by decide⟩ | .skipDelim true => ⟨6, by decide⟩
        | .copyIdx false => ⟨7, by decide⟩ | .copyIdx true => ⟨8, by decide⟩
        | .rewindWork false => ⟨9, by decide⟩ | .rewindWork true => ⟨10, by decide⟩
        | .rewindIn false => ⟨11, by decide⟩ | .rewindIn true => ⟨12, by decide⟩
        | .checkZero false => ⟨13, by decide⟩ | .checkZero true => ⟨14, by decide⟩
        | .borrowFlip false => ⟨15, by decide⟩ | .borrowFlip true => ⟨16, by decide⟩
        | .advSeed false => ⟨17, by decide⟩ | .advSeed true => ⟨18, by decide⟩
        | .readOutBit => ⟨19, by decide⟩
        | .accept => ⟨20, by decide⟩ | .reject => ⟨21, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun q => by
        cases q with
        | scanTag b | scanBit b | skipDelim b | copyIdx b | rewindWork b
        | rewindIn b | checkZero b | borrowFlip b | advSeed b => cases b <;> rfl
        | _ => rfl }

/-- Concrete two-way deterministic logspace Turing machine `seedIndexOrParityTM parityTail`:
given `encodePRGQuery seed idx`, computes `seed[idx]` if `idx < seed.length`, and otherwise
outputs `parityTail && (seed.foldl xor false)`, using worktape space `(encodeNatB idx).length + 2`. -/
def seedIndexOrParityTM (parityTail : Bool) : DSpaceTM PRGState PRGWorkSym where
  start := .init
  accept := .accept
  reject := .reject
  accept_ne_reject := by decide
  blank := .blank
  step q a g :=
    match q with
    | .init => (.scanTag false, .leftMark, .right, .right)
    | .scanTag p =>
      match a with
      | .sym true => (.scanBit p, g, .right, .stay)
      | .sym false => (.skipDelim p, g, .right, .stay)
      | _ => (.reject, g, .stay, .stay)
    | .scanBit p =>
      match a with
      | .sym b => (.scanTag (xor p b), g, .right, .stay)
      | _ => (.reject, g, .stay, .stay)
    | .skipDelim p =>
      match a with
      | .sym false => (.copyIdx p, g, .right, .stay)
      | _ => (.reject, g, .stay, .stay)
    | .copyIdx p =>
      match a with
      | .sym b => (.copyIdx p, .bit b, .right, .right)
      | .rightEnd => (.rewindWork p, g, .stay, .left)
      | .leftEnd => (.reject, g, .stay, .stay)
    | .rewindWork p =>
      match g with
      | .leftMark => (.rewindIn p, g, .left, .right)
      | _ => (.rewindWork p, g, .stay, .left)
    | .rewindIn p =>
      match a with
      | .leftEnd => (.checkZero p, g, .right, .stay)
      | _ => (.rewindIn p, g, .left, .stay)
    | .checkZero p =>
      match g with
      | .bit false => (.checkZero p, g, .stay, .right)
      | .bit true => (.borrowFlip p, .bit false, .stay, .left)
      | .blank =>
        match a with
        | .sym true => (.readOutBit, g, .right, .stay)
        | .sym false =>
          if parityTail && p then (.accept, g, .stay, .stay) else (.reject, g, .stay, .stay)
        | _ => (.reject, g, .stay, .stay)
      | .leftMark => (.reject, g, .stay, .stay)
    | .borrowFlip p =>
      match g with
      | .leftMark =>
        match a with
        | .sym true => (.advSeed p, g, .right, .right)
        | .sym false =>
          if parityTail && p then (.accept, g, .stay, .stay) else (.reject, g, .stay, .stay)
        | _ => (.reject, g, .stay, .stay)
      | _ => (.borrowFlip p, .bit true, .stay, .left)
    | .advSeed p => (.checkZero p, g, .right, .stay)
    | .readOutBit =>
      match a with
      | .sym true => (.accept, g, .stay, .stay)
      | _ => (.reject, g, .stay, .stay)
    | .accept => (.accept, g, .stay, .stay)
    | .reject => (.reject, g, .stay, .stay)

/-- Expected output bit of `seedIndexOrParityTM parityTail` on `(seed, idx)`. -/
def seedIndexOrParityBit (parityTail : Bool) (seed : Word) (idx : Nat) : Bool :=
  match seed[idx]? with
  | some b => b
  | none => parityTail && seed.foldl xor false

private theorem readInput_eq_some {x : Word} {i : Nat} (hi : i < x.length) :
    readInput x (i + 1) = .sym (x[i]'hi) := by
  simp [readInput, hi]

private theorem readInput_end (x : Word) : readInput x (x.length + 1) = .rightEnd := by
  simp [readInput]

private theorem encodeSeedBits_length (s : Word) : (encodeSeedBits s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons _ s' ih => simp [encodeSeedBits]; omega

private theorem encodeSeedBits_getElem?_even (s : Word) (i : Nat) (hi : i < s.length) :
    GetElem?.getElem? (encodeSeedBits s) (2 * i) = some true := by
  induction s generalizing i with
  | nil => simp at hi
  | cons b s' ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have h' : i' < s'.length := by simp at hi; omega
      simpa [encodeSeedBits, show 2 * (i' + 1) = 2 * i' + 2 by omega] using ih i' h'

private theorem encodeSeedBits_getElem?_odd (s : Word) (i : Nat) (hi : i < s.length) :
    GetElem?.getElem? (encodeSeedBits s) (2 * i + 1) = some (s[i]'hi) := by
  induction s generalizing i with
  | nil => simp at hi
  | cons b s' ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have h' : i' < s'.length := by simp at hi; omega
      simpa [encodeSeedBits, show 2 * (i' + 1) + 1 = 2 * i' + 1 + 2 by omega] using ih i' h'

/-- Worktape layout storing `leftMark` at cell `0`, bit-vector `bits` in cells `1 .. bits.length`,
and `blank` everywhere beyond. -/
private def mkCounterTape (S : Nat) (bits : Word) : Fin (S + 1) → PRGWorkSym :=
  fun i =>
    if i.val = 0 then .leftMark
    else match bits[i.val - 1]? with
      | some b => .bit b
      | none => .blank

/-- Helper step lemma for `seedIndexOrParityTM`. -/
private theorem seedIndexOrParityTM_stepCfg {parityTail : Bool} {x : Word} {S : Nat}
    {q : PRGState} {pos : Fin (x.length + 2)} {wpos : Fin (S + 1)}
    {wtape : Fin (S + 1) → PRGWorkSym} (ha : q ≠ .accept) (hr : q ≠ .reject) :
    (seedIndexOrParityTM parityTail).stepCfg ⟨q, pos, wpos, wtape⟩ =
      applyTransition ⟨q, pos, wpos, wtape⟩
        ((seedIndexOrParityTM parityTail).step q (readInput x pos.val) (wtape wpos)) := by
  simp only [DSpaceTM.stepCfg, seedIndexOrParityTM, ha, hr, or_self, ↓reduceIte]

private theorem seedIndexOrParityTM_readEven (seed : Word) (idx : Nat) (j : Nat)
    (hj : j < seed.length) :
    readInput (encodePRGQuery seed idx) (2 * j + 1) = .sym true := by
  have hlt : 2 * j < (encodeSeedBits seed).length := by rw [encodeSeedBits_length]; omega
  simp only [readInput, encodePRGQuery, List.append_assoc, List.getElem?_append_left hlt,
    encodeSeedBits_getElem?_even seed j hj]

private theorem seedIndexOrParityTM_readOdd (seed : Word) (idx : Nat) (j : Nat)
    (hj : j < seed.length) :
    readInput (encodePRGQuery seed idx) (2 * j + 2) = .sym (seed[j]'hj) := by
  have hlt : 2 * j + 1 < (encodeSeedBits seed).length := by rw [encodeSeedBits_length]; omega
  simp only [readInput, encodePRGQuery, List.append_assoc, List.getElem?_append_left hlt,
    encodeSeedBits_getElem?_odd seed j hj]

private theorem seedIndexOrParityTM_readDelim0 (seed : Word) (idx : Nat) :
    readInput (encodePRGQuery seed idx) (2 * seed.length + 1) = .sym false := by
  have hge : (encodeSeedBits seed).length ≤ 2 * seed.length := by rw [encodeSeedBits_length]
  simp only [readInput, encodePRGQuery, List.append_assoc, List.getElem?_append_right hge,
    encodeSeedBits_length, Nat.sub_self, List.cons_append, List.getElem?_cons_zero]

private theorem seedIndexOrParityTM_readDelim1 (seed : Word) (idx : Nat) :
    readInput (encodePRGQuery seed idx) (2 * seed.length + 2) = .sym false := by
  have hge : (encodeSeedBits seed).length ≤ 2 * seed.length + 1 := by
    rw [encodeSeedBits_length]; omega
  simp only [readInput, encodePRGQuery, List.append_assoc, List.getElem?_append_right hge,
    encodeSeedBits_length, show 2 * seed.length + 1 - 2 * seed.length = 1 by omega,
    List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero]

/-- Phases 0–2b of `seedIndexOrParityTM`: computes full seed parity, copies `encodeNatB idx`
onto the worktape, and rewinds both heads to position `1` in state `checkZero pAll`. -/
private theorem seedIndexOrParityTM_setup (parityTail : Bool) (seed : Word) (idx S : Nat)
    (hS : (encodeNatB idx).length + 2 ≤ S) :
    let M := seedIndexOrParityTM parityTail
    let x := encodePRGQuery seed idx
    let bits := encodeNatB idx
    let pAll := seed.foldl xor false
    ∃ tSetup : Nat,
      M.runFrom tSetup (M.initCfg x S) =
        ⟨.checkZero pAll, ⟨1, by simp [x, encodePRGQuery, encodeSeedBits_length]⟩,
          ⟨1, by omega⟩, mkCounterTape S bits⟩ := by
  intro M x bits pAll
  let k := bits.length
  have hbits_k : bits.length = k := rfl
  have hk_enc : k = (encodeNatB idx).length := rfl
  have hk_S : k + 2 ≤ S := hS
  have hxlen : x.length = 2 * seed.length + 2 + k := by
    simp [x, encodePRGQuery, encodeSeedBits_length, k, bits]; omega
  have hStep := @seedIndexOrParityTM_stepCfg parityTail x S
  have hReadEven := seedIndexOrParityTM_readEven seed idx
  have hReadOdd := seedIndexOrParityTM_readOdd seed idx
  have hReadDelim0 := seedIndexOrParityTM_readDelim0 seed idx
  have hReadDelim1 := seedIndexOrParityTM_readDelim1 seed idx
  -- Phase 0: `init` at `(0, 0, blank)` -> `(scanTag false, 1, 1, mkCounterTape S [])` in 1 step.
  have h0 : M.runFrom 1 (M.initCfg x S) =
      ⟨.scanTag false, ⟨1, by omega⟩, ⟨1, by omega⟩, mkCounterTape S []⟩ := by
    simp only [DSpaceTM.runFrom, DSpaceTM.initCfg]
    change M.stepCfg ⟨.init, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, fun _ => .blank⟩ = _
    rw [hStep PRGState.noConfusion PRGState.noConfusion]
    simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
      show 0 + 1 ≤ x.length + 1 by omega, show 0 + 1 ≤ S by omega, ↓reduceDIte, Nat.zero_add]
    congr 1; funext i
    simp only [updateTape, mkCounterTape]
    by_cases hi : i.val = 0
    · have : i = (0 : Fin (S + 1)) := Fin.ext hi
      simp [this]
    · have : i ≠ (0 : Fin (S + 1)) := fun h => hi (congrArg Fin.val h)
      simp [this, hi]
  -- Phase 1: scanning `seed` from index `j` to `seed.length` computes running parity.
  have hScan : ∀ (rem : Nat) (p : Bool) (hrem : rem ≤ seed.length),
      let j := seed.length - rem
      M.runFrom (x := x) (2 * rem)
        ⟨.scanTag p, ⟨2 * j + 1, by omega⟩, ⟨1, by omega⟩, mkCounterTape S []⟩ =
      ⟨.scanTag ((seed.drop j).foldl xor p), ⟨2 * seed.length + 1, by omega⟩,
        ⟨1, by omega⟩, mkCounterTape S []⟩ := by
    intro rem; induction rem with
    | zero =>
      intro p _; simp [DSpaceTM.runFrom]
    | succ r ih =>
      intro p hr
      set j := seed.length - (r + 1)
      have hj : j < seed.length := by omega
      have hj1 : j + 1 = seed.length - r := by omega
      have hs1 : M.stepCfg (x := x) ⟨.scanTag p, ⟨2 * j + 1, by omega⟩, ⟨1, by omega⟩, mkCounterTape S []⟩ =
          ⟨.scanBit p, ⟨2 * j + 2, by omega⟩, ⟨1, by omega⟩, mkCounterTape S []⟩ := by
        rw [hStep PRGState.noConfusion PRGState.noConfusion, hReadEven j hj]
        simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
          show 2 * j + 1 + 1 ≤ x.length + 1 by omega, ↓reduceDIte]
        congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h]; rfl]
      have hs2 : M.stepCfg (x := x) ⟨.scanBit p, ⟨2 * j + 2, by omega⟩, ⟨1, by omega⟩, mkCounterTape S []⟩ =
          ⟨.scanTag (xor p (seed[j]'hj)), ⟨2 * (j + 1) + 1, by omega⟩, ⟨1, by omega⟩,
            mkCounterTape S []⟩ := by
        rw [hStep PRGState.noConfusion PRGState.noConfusion, hReadOdd j hj]
        simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
          show 2 * j + 2 + 1 ≤ x.length + 1 by omega, ↓reduceDIte]
        congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h]; rfl]
      dsimp only
      rw [show 2 * (r + 1) = 2 + 2 * r by omega, DSpaceTM.runFrom_add]
      simp only [DSpaceTM.runFrom]
      rw [hs1, hs2]
      have hrec := ih (xor p (seed[j]'hj)) (by omega)
      rw [show seed.drop j = (seed[j]'hj) :: seed.drop (j + 1) by exact List.drop_eq_getElem_cons hj,
        List.foldl_cons]
      simpa only [hj1] using hrec
  have h1 : M.runFrom (x := x) (2 * seed.length)
      ⟨.scanTag false, ⟨1, by omega⟩, ⟨1, by omega⟩, mkCounterTape S []⟩ =
      ⟨.scanTag pAll, ⟨2 * seed.length + 1, by omega⟩, ⟨1, by omega⟩, mkCounterTape S []⟩ := by
    simpa [pAll] using hScan seed.length false le_rfl
  -- Phase 1b: skip delimiter `[false, false]` in 2 steps -> `copyIdx pAll` at pos `2*|seed|+3`, wpos `1`.
  have hDelim : M.runFrom (x := x) 2
      ⟨.scanTag pAll, ⟨2 * seed.length + 1, by omega⟩, ⟨1, by omega⟩, mkCounterTape S []⟩ =
      ⟨.copyIdx pAll, ⟨2 * seed.length + 3, by omega⟩, ⟨1, by omega⟩, mkCounterTape S []⟩ := by
    simp only [DSpaceTM.runFrom]
    have s1 : M.stepCfg (x := x) ⟨.scanTag pAll, ⟨2 * seed.length + 1, by omega⟩, ⟨1, by omega⟩,
        mkCounterTape S []⟩ =
        ⟨.skipDelim pAll, ⟨2 * seed.length + 2, by omega⟩, ⟨1, by omega⟩, mkCounterTape S []⟩ := by
      rw [hStep PRGState.noConfusion PRGState.noConfusion, hReadDelim0]
      simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
        show 2 * seed.length + 1 + 1 ≤ x.length + 1 by omega, ↓reduceDIte]
      congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h]; rfl]
    rw [s1, hStep PRGState.noConfusion PRGState.noConfusion, hReadDelim1]
    simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
      show 2 * seed.length + 2 + 1 ≤ x.length + 1 by omega, ↓reduceDIte]
    congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h]; rfl]
  -- Phase 2: copy `bits` (`k` bits) onto worktape cells `1 .. k`, then hit `rightEnd`.
  have hCopy : ∀ (j : Nat) (hj : j ≤ k),
      M.runFrom (x := x) j ⟨.copyIdx pAll, ⟨2 * seed.length + 3, by omega⟩, ⟨1, by omega⟩,
        mkCounterTape S []⟩ =
      ⟨.copyIdx pAll, ⟨2 * seed.length + 3 + j, by omega⟩, ⟨j + 1, by omega⟩,
        mkCounterTape S (bits.take j)⟩ := by
    intro j; induction j with
    | zero => intro _; simp [DSpaceTM.runFrom]
    | succ j ih =>
      intro hj
      rw [DSpaceTM.runFrom_add, ih (by omega)]
      simp only [DSpaceTM.runFrom]
      have hrb : readInput x (2 * seed.length + 3 + j) = .sym (bits[j]'(by omega)) := by
        have hge : (encodeSeedBits seed).length ≤ 2 * seed.length + 2 + j := by
          rw [encodeSeedBits_length]; omega
        rw [show 2 * seed.length + 3 + j = (2 * seed.length + 2 + j) + 1 by omega]
        simp only [readInput, x, encodePRGQuery, List.append_assoc, List.getElem?_append_right hge,
          encodeSeedBits_length, show 2 * seed.length + 2 + j - 2 * seed.length = j + 2 by omega,
          List.cons_append, List.getElem?_cons_succ, List.nil_append,
          show j < (encodeNatB idx).length by omega, getElem?_pos]
        rfl
      rw [hStep PRGState.noConfusion PRGState.noConfusion, hrb]
      simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
        show 2 * seed.length + 3 + j + 1 ≤ x.length + 1 by omega,
        show j + 1 + 1 ≤ S by omega, ↓reduceDIte]
      congr 1
      · funext i; simp only [updateTape, mkCounterTape]
        by_cases hi : i = ⟨j + 1, by omega⟩
        · subst hi; simp [show j < j + 1 by omega, show j < bits.length by omega]
        · simp only [hi, ↓reduceIte]
          by_cases h0i : i.val = 0
          · simp [h0i]
          · simp only [h0i, ↓reduceIte]
            have hne : i.val - 1 ≠ j := fun h => hi (Fin.ext (by dsimp; omega))
            by_cases hltj : i.val - 1 < j
            · simp [hltj, show i.val - 1 < j + 1 by omega]
            · simp [hltj, show ¬ i.val - 1 < j + 1 by omega]
  have hCopyEnd : M.runFrom (x := x) (k + 1)
      ⟨.copyIdx pAll, ⟨2 * seed.length + 3, by omega⟩, ⟨1, by omega⟩, mkCounterTape S []⟩ =
      ⟨.rewindWork pAll, ⟨x.length + 1, by omega⟩, ⟨k, by omega⟩, mkCounterTape S bits⟩ := by
    rw [DSpaceTM.runFrom_add, hCopy k le_rfl]
    simp only [DSpaceTM.runFrom]
    have hre : readInput x (2 * seed.length + 3 + k) = .rightEnd := by
      rw [show 2 * seed.length + 3 + k = x.length + 1 by omega]; exact readInput_end x
    rw [hStep PRGState.noConfusion PRGState.noConfusion, hre]
    simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
      show bits.take k = bits by simp [k]]
    congr 1
    · exact Fin.ext (by dsimp; omega)
    · funext i; simp only [updateTape]; split_ifs with h <;> [rw [h]; rfl]
  -- Phase 2b: rewind work head from `w` down to `0` (`leftMark`) then step to `1`, and rewind input.
  have hRewWork : ∀ (w : Nat) (hw : w ≤ k) (inPos : Fin (x.length + 2)) (cur : Word),
      cur.length = k →
      M.runFrom (x := x) (w + 1) ⟨.rewindWork pAll, inPos, ⟨w, by omega⟩, mkCounterTape S cur⟩ =
      ⟨.rewindIn pAll, moveInput x.length inPos .left, ⟨1, by omega⟩, mkCounterTape S cur⟩ := by
    intro w; induction w with
    | zero =>
      intro _ inPos cur _
      simp only [DSpaceTM.runFrom]
      rw [hStep PRGState.noConfusion PRGState.noConfusion]
      have hg : mkCounterTape S cur ⟨0, by omega⟩ = .leftMark := by simp [mkCounterTape]
      rw [hg]
      simp only [seedIndexOrParityTM, applyTransition, moveWork, moveFin,
        show 0 + 1 ≤ S by omega, ↓reduceDIte, Nat.zero_add]
      congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h, hg]; rfl]
    | succ w ih =>
      intro hw inPos cur hcur
      rw [show w + 1 + 1 = 1 + (w + 1) by omega, DSpaceTM.runFrom_add]
      have h1s : M.runFrom (x := x) 1 ⟨.rewindWork pAll, inPos, ⟨w + 1, by omega⟩, mkCounterTape S cur⟩ =
          ⟨.rewindWork pAll, inPos, ⟨w, by omega⟩, mkCounterTape S cur⟩ := by
        simp only [DSpaceTM.runFrom]
        rw [hStep PRGState.noConfusion PRGState.noConfusion]
        have hg : mkCounterTape S cur ⟨w + 1, by omega⟩ = .bit (cur[w]'(by omega)) := by
          simp [mkCounterTape, show w < cur.length by omega]
        rw [hg]
        simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin]
        congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h, hg]; rfl]
      rw [h1s]; exact ih (by omega) inPos cur hcur
  have hRewIn : ∀ (pos : Nat) (hpos : pos ≤ x.length + 1),
      M.runFrom (x := x) (pos + 1) ⟨.rewindIn pAll, ⟨pos, by omega⟩, ⟨1, by omega⟩, mkCounterTape S bits⟩ =
      ⟨.checkZero pAll, ⟨1, by omega⟩, ⟨1, by omega⟩, mkCounterTape S bits⟩ := by
    intro pos; induction pos with
    | zero =>
      intro _
      simp only [DSpaceTM.runFrom]
      rw [hStep PRGState.noConfusion PRGState.noConfusion]
      simp only [readInput, seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
        show 0 + 1 ≤ x.length + 1 by omega, ↓reduceDIte, Nat.zero_add]
      congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h]; rfl]
    | succ pos ih =>
      intro hpos
      rw [show pos + 1 + 1 = 1 + (pos + 1) by omega, DSpaceTM.runFrom_add]
      have h1s : M.runFrom (x := x) 1 ⟨.rewindIn pAll, ⟨pos + 1, by omega⟩, ⟨1, by omega⟩,
          mkCounterTape S bits⟩ =
          ⟨.rewindIn pAll, ⟨pos, by omega⟩, ⟨1, by omega⟩, mkCounterTape S bits⟩ := by
        simp only [DSpaceTM.runFrom]
        rw [hStep PRGState.noConfusion PRGState.noConfusion]
        have hne : readInput x (pos + 1) ≠ .leftEnd := by
          simp only [readInput]; cases x[pos]? <;> simp
        cases hr : readInput x (pos + 1) with
        | leftEnd => exact absurd hr hne
        | sym _ =>
          simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin]
          congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h]; rfl]
        | rightEnd =>
          simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin]
          congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h]; rfl]
      rw [h1s]; exact ih (by omega)
  refine ⟨((((1 + 2 * seed.length) + 2) + (k + 1)) + (k + 1)) + (x.length + 1), ?_⟩
  rw [DSpaceTM.runFrom_add _ _ (x.length + 1), DSpaceTM.runFrom_add _ _ (k + 1),
    DSpaceTM.runFrom_add _ _ (k + 1), DSpaceTM.runFrom_add _ _ 2,
    DSpaceTM.runFrom_add _ _ (2 * seed.length), h0, h1, hDelim, hCopyEnd,
    hRewWork k le_rfl ⟨x.length + 1, by omega⟩ bits rfl]
  have hmv : moveInput x.length ⟨x.length + 1, by omega⟩ .left = ⟨x.length, by omega⟩ := by
    simp [moveInput, moveFin]
  rw [hmv, hRewIn x.length (by omega)]

/-- Phase 3 of `seedIndexOrParityTM`: decrements the binary counter `cur` (`decodeNatB cur = rem`)
while advancing across `seed`, halting in `accept` iff `seedIndexOrParityBit parityTail seed (j + rem)`. -/
private theorem seedIndexOrParityTM_decloop (parityTail : Bool) (seed : Word) (idx S : Nat)
    (hS : (encodeNatB idx).length + 2 ≤ S) :
    let M := seedIndexOrParityTM parityTail
    let x := encodePRGQuery seed idx
    let k := (encodeNatB idx).length
    let pAll := seed.foldl xor false
    ∀ (rem : Nat) (j : Nat) (cur : Word)
      (hj : j ≤ seed.length), cur.length = k → decodeNatB cur = rem →
      ∃ t : Nat,
        let targetBit := seedIndexOrParityBit parityTail seed (j + rem)
        (M.runFrom (x := x) t ⟨.checkZero pAll,
          ⟨2 * j + 1, by simp [x, encodePRGQuery, encodeSeedBits_length]; omega⟩,
          ⟨1, by omega⟩, mkCounterTape S cur⟩).q =
          if targetBit then .accept else .reject := by
  intro M x k pAll
  have hk_S : k + 2 ≤ S := hS
  have hxlen : x.length = 2 * seed.length + 2 + k := by
    simp [x, encodePRGQuery, encodeSeedBits_length, k]; omega
  have hStep := @seedIndexOrParityTM_stepCfg parityTail x S
  have hReadEven := seedIndexOrParityTM_readEven seed idx
  have hReadOdd := seedIndexOrParityTM_readOdd seed idx
  have hReadDelim0 := seedIndexOrParityTM_readDelim0 seed idx
  intro rem; induction rem with
    | zero =>
      intro j cur hj hcl hcz
      -- Every bit in `cur` is `false` because `decodeNatB cur = 0`.
      have hallF : ∀ i (hi : i < cur.length), cur[i]'hi = false := by
        have hzero : ∀ (w : Word), decodeNatB w = 0 → ∀ i (hi : i < w.length), w[i]'hi = false := by
          intro w; induction w with
          | nil => intro _ i hi; simp at hi
          | cons b bs ihw =>
            intro h0 i hi
            simp only [decodeNatB_cons] at h0
            have hb : b = false := by cases b <;> simp at h0 ⊢
            have hbs : decodeNatB bs = 0 := by cases b <;> simp at h0; omega
            cases i with
            | zero => exact hb
            | succ i' => exact ihw hbs i' (by simp at hi; omega)
        exact hzero cur hcz
      -- Scan right `k` steps across `bit false` to cell `k + 1` (`blank`).
      have hScanZ : ∀ (w : Nat) (hw : w ≤ k),
          M.runFrom (x := x) w ⟨.checkZero pAll, ⟨2 * j + 1, by omega⟩, ⟨1, by omega⟩,
            mkCounterTape S cur⟩ =
          ⟨.checkZero pAll, ⟨2 * j + 1, by omega⟩, ⟨w + 1, by omega⟩, mkCounterTape S cur⟩ := by
        intro w; induction w with
        | zero => intro _; simp [DSpaceTM.runFrom]
        | succ w ihw =>
          intro hw
          rw [DSpaceTM.runFrom_add, ihw (by omega)]
          simp only [DSpaceTM.runFrom]
          rw [hStep PRGState.noConfusion PRGState.noConfusion]
          have hg : mkCounterTape S cur ⟨w + 1, by omega⟩ = .bit false := by
            simp [mkCounterTape, show w < cur.length by omega, hallF w (by omega)]
          rw [hg]
          simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
            show w + 1 + 1 ≤ S by omega, ↓reduceDIte]
          congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h, hg]; rfl]
      have hAtBlank := hScanZ k le_rfl
      have hgb : mkCounterTape S cur ⟨k + 1, by omega⟩ = .blank := by
        simp [mkCounterTape, show ¬ k < cur.length by omega]
      rcases lt_or_eq_of_le hj with hlt | heq
      · -- `j < seed.length`: read `sym true` -> `readOutBit` -> `sym seed[j]` -> `accept`/`reject`.
        refine ⟨k + 2, ?_⟩
        rw [DSpaceTM.runFrom_add, hAtBlank]
        simp only [DSpaceTM.runFrom]
        have hs1 : M.stepCfg (x := x) ⟨.checkZero pAll, ⟨2 * j + 1, by omega⟩, ⟨k + 1, by omega⟩,
            mkCounterTape S cur⟩ =
            ⟨.readOutBit, ⟨2 * j + 2, by omega⟩, ⟨k + 1, by omega⟩, mkCounterTape S cur⟩ := by
          rw [hStep PRGState.noConfusion PRGState.noConfusion, hgb, hReadEven j hlt]
          simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
            show 2 * j + 1 + 1 ≤ x.length + 1 by omega, ↓reduceDIte]
          congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h, hgb]; rfl]
        rw [hs1, hStep PRGState.noConfusion PRGState.noConfusion, hReadOdd j hlt]
        simp only [Nat.add_zero, seedIndexOrParityBit, hlt, getElem?_pos]
        cases seed[j]'hlt <;> simp [seedIndexOrParityTM, applyTransition]
      · -- `j = seed.length`: read `sym false` delimiter -> `if parityTail && pAll then accept else reject`.
        subst heq
        refine ⟨k + 1, ?_⟩
        rw [DSpaceTM.runFrom_add, hAtBlank]
        simp only [DSpaceTM.runFrom]
        rw [hStep PRGState.noConfusion PRGState.noConfusion, hgb, hReadDelim0]
        simp only [Nat.add_zero, seedIndexOrParityBit, List.getElem?_eq_none (le_refl _), pAll]
        cases parityTail <;> cases seed.foldl xor false <;>
          simp [seedIndexOrParityTM, applyTransition]
    | succ r ihr =>
      intro j cur hj hcl hcr
      -- Find the lowest set bit `t < k` in `cur` (must exist since `decodeNatB cur = r + 1 > 0`).
      have hex1 : ∃ t : Nat, ∃ ht : t < cur.length, cur[t]'ht = true ∧
          ∀ i (hi : i < t), cur[i]'(Nat.lt_trans hi ht) = false := by
        have hfind : ∀ w : Word, 0 < decodeNatB w →
            ∃ t : Nat, ∃ ht : t < w.length, w[t]'ht = true ∧
              ∀ i (hi : i < t), w[i]'(Nat.lt_trans hi ht) = false := by
          intro w; induction w with
          | nil => intro h; simp at h
          | cons b bs ihw =>
            intro h
            cases b with
            | true => exact ⟨0, by simp, rfl, fun _ hi => by omega⟩
            | false =>
              simp only [decodeNatB_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
              obtain ⟨t, ht, h1, h0⟩ := ihw (by omega)
              refine ⟨t + 1, by simp; omega, by simpa using h1, fun i hi => ?_⟩
              cases i with
              | zero => rfl
              | succ i' => exact h0 i' (by omega)
        exact hfind cur (by omega)
      obtain ⟨t, ht, ht1, ht0⟩ := hex1
      -- Construct decremented word `cur'`: flip indices `0..t-1` to `true`, index `t` to `false`.
      let cur' : Word := List.ofFn (fun i : Fin cur.length =>
        if i.val < t then true else if i.val = t then false else cur[i.val]'i.isLt)
      have hcur'_len : cur'.length = k := by simp [cur', hcl]
      have hcur'_dec : decodeNatB cur' = r := by
        have hdec_gen : ∀ (w : Word) (t : Nat) (ht : t < w.length),
            w[t]'ht = true → (∀ i (hi : i < t), w[i]'(Nat.lt_trans hi ht) = false) →
            decodeNatB (List.ofFn (fun i : Fin w.length =>
              if i.val < t then true else if i.val = t then false else w[i.val]'i.isLt)) + 1 =
            decodeNatB w := by
          intro w; induction w with
          | nil => intro _ ht; simp at ht
          | cons b bs ihw =>
            intro t ht h1 h0
            cases t with
            | zero =>
              have hb : b = true := h1; subst hb
              have heq : List.ofFn (fun i : Fin (true :: bs).length =>
                  if i.val < 0 then true else if i.val = 0 then false
                  else GetElem.getElem (true :: bs) i.val i.isLt) = false :: bs := by
                apply List.ext_getElem (by simp)
                intro i hi1 hi2; simp only [List.getElem_ofFn]
                cases i with | zero => rfl | succ i' => rfl
              rw [heq]; simp [decodeNatB_cons]
            | succ t' =>
              have hb : b = false := h0 0 (Nat.zero_lt_succ t'); subst hb
              have heq : List.ofFn (fun i : Fin (false :: bs).length =>
                  if i.val < t' + 1 then true else if i.val = t' + 1 then false
                  else GetElem.getElem (false :: bs) i.val i.isLt) =
                  true :: List.ofFn (fun i : Fin bs.length =>
                    if i.val < t' then true else if i.val = t' then false else bs[i.val]'i.isLt) := by
                apply List.ext_getElem (by simp)
                intro i hi1 hi2; simp only [List.getElem_ofFn]
                cases i with
                | zero => simp
                | succ i' =>
                  simp only [List.getElem_cons_succ, List.getElem_ofFn,
                    Nat.succ_lt_succ_iff, Nat.succ.injEq]
              rw [heq, decodeNatB_cons, decodeNatB_cons]
              have hrec := ihw t' (by simp at ht; omega) (by simpa using h1)
                (fun i hi => by simpa using h0 (i + 1) (by omega))
              simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
              omega
        have h1 : decodeNatB cur' + 1 = decodeNatB cur := hdec_gen cur t ht ht1 ht0
        omega
      -- Step 1: `checkZero` walks `t` steps right over `bit false`, then flips `t` from `true` to `false`.
      have hScanT : ∀ (w : Nat) (hw : w ≤ t),
          M.runFrom (x := x) w ⟨.checkZero pAll, ⟨2 * j + 1, by omega⟩, ⟨1, by omega⟩,
            mkCounterTape S cur⟩ =
          ⟨.checkZero pAll, ⟨2 * j + 1, by omega⟩, ⟨w + 1, by omega⟩, mkCounterTape S cur⟩ := by
        intro w; induction w with
        | zero => intro _; simp [DSpaceTM.runFrom]
        | succ w ihw =>
          intro hw
          rw [DSpaceTM.runFrom_add, ihw (by omega)]
          simp only [DSpaceTM.runFrom]
          rw [hStep PRGState.noConfusion PRGState.noConfusion]
          have hg : mkCounterTape S cur ⟨w + 1, by omega⟩ = .bit false := by
            simp [mkCounterTape, show w < cur.length by omega, ht0 w (by omega)]
          rw [hg]
          simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
            show w + 1 + 1 ≤ S by omega, ↓reduceDIte]
          congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h, hg]; rfl]
      let partialTape (w : Nat) : Fin (S + 1) → PRGWorkSym :=
        fun i =>
          if i.val = 0 then .leftMark
          else if hltc : i.val - 1 < cur.length then
            if w ≤ i.val - 1 ∧ i.val - 1 < t then .bit true
            else if i.val - 1 = t then .bit false
            else .bit (cur[i.val - 1]'hltc)
          else .blank
      have hFlipT : M.runFrom (x := x) (t + 1)
          ⟨.checkZero pAll, ⟨2 * j + 1, by omega⟩, ⟨1, by omega⟩, mkCounterTape S cur⟩ =
          ⟨.borrowFlip pAll, ⟨2 * j + 1, by omega⟩, ⟨t, by omega⟩, partialTape t⟩ := by
        rw [DSpaceTM.runFrom_add, hScanT t le_rfl]
        simp only [DSpaceTM.runFrom]
        rw [hStep PRGState.noConfusion PRGState.noConfusion]
        have hg : mkCounterTape S cur ⟨t + 1, by omega⟩ = .bit true := by
          simp [mkCounterTape, ht, ht1]
        rw [hg]
        simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin]
        congr 1
        funext i; simp only [updateTape, mkCounterTape, partialTape]
        by_cases hi : i = ⟨t + 1, by omega⟩
        · subst hi; simp [ht]
        · simp only [hi, ↓reduceIte]
          by_cases h0i : i.val = 0
          · simp [h0i]
          · simp only [h0i, ↓reduceIte]
            by_cases hltc : i.val - 1 < cur.length
            · have hne : i.val - 1 ≠ t := fun h => hi (Fin.ext (by dsimp; omega))
              have hnot : ¬ (t ≤ i.val - 1 ∧ i.val - 1 < t) := by omega
              simp [hltc, hne, hnot]
            · simp [hltc]
      have hBorrow : ∀ (w : Nat) (hw : w ≤ t),
          M.runFrom (x := x) w ⟨.borrowFlip pAll, ⟨2 * j + 1, by omega⟩, ⟨w, by omega⟩, partialTape w⟩ =
          ⟨.borrowFlip pAll, ⟨2 * j + 1, by omega⟩, ⟨0, by omega⟩, mkCounterTape S cur'⟩ := by
        intro w; induction w with
        | zero =>
          intro _
          simp only [DSpaceTM.runFrom]
          congr 1; funext i; simp only [partialTape, mkCounterTape, cur']
          by_cases h0i : i.val = 0
          · simp [h0i]
          · simp only [h0i, ↓reduceIte]
            by_cases hltc : i.val - 1 < cur.length
            · simp only [hltc, ↓reduceDIte, Nat.zero_le, true_and, List.length_ofFn, getElem?_pos,
                List.getElem_ofFn]
              split_ifs <;> rfl
            · simp [hltc, List.length_ofFn]
        | succ w ihw =>
          intro hw
          have hstep1 : M.runFrom (x := x) (w + 1)
              ⟨.borrowFlip pAll, ⟨2 * j + 1, by omega⟩, ⟨w + 1, by omega⟩, partialTape (w + 1)⟩ =
              M.runFrom (x := x) w (M.runFrom (x := x) 1
                ⟨.borrowFlip pAll, ⟨2 * j + 1, by omega⟩, ⟨w + 1, by omega⟩,
                  partialTape (w + 1)⟩) := by
            have hadd := DSpaceTM.runFrom_add M 1 w
              (⟨.borrowFlip pAll, ⟨2 * j + 1, by omega⟩, ⟨w + 1, by omega⟩,
                partialTape (w + 1)⟩ : Config PRGState PRGWorkSym x S)
            have h1w : 1 + w = w + 1 := Nat.add_comm 1 w
            rwa [h1w] at hadd
          rw [hstep1]
          have h1s : M.runFrom (x := x) 1 ⟨.borrowFlip pAll, ⟨2 * j + 1, by omega⟩, ⟨w + 1, by omega⟩,
              partialTape (w + 1)⟩ =
              ⟨.borrowFlip pAll, ⟨2 * j + 1, by omega⟩, ⟨w, by omega⟩, partialTape w⟩ := by
            simp only [DSpaceTM.runFrom]
            rw [hStep PRGState.noConfusion PRGState.noConfusion]
            have hg : partialTape (w + 1) ⟨w + 1, by omega⟩ ≠ .leftMark := by
              simp only [partialTape, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                show w < cur.length by omega, ↓reduceDIte]
              split_ifs <;> simp
            cases hgv : partialTape (w + 1) ⟨w + 1, by omega⟩ with
            | leftMark => exact absurd hgv hg
            | blank | bit _ =>
              simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin]
              congr 1; funext i; simp only [updateTape, partialTape]
              by_cases hi : i = ⟨w + 1, by omega⟩
              · subst hi; simp [show w < cur.length by omega, show w < t by omega]
              · simp only [hi, ↓reduceIte]
                by_cases h0i : i.val = 0
                · simp [h0i]
                · simp only [h0i, ↓reduceIte]
                  by_cases hltc : i.val - 1 < cur.length
                  · have hne : i.val - 1 ≠ w := fun h => hi (Fin.ext (by dsimp; omega))
                    have hiff : (w + 1 ≤ i.val - 1 ∧ i.val - 1 < t) ↔
                        (w ≤ i.val - 1 ∧ i.val - 1 < t) := by omega
                    simp only [hltc, ↓reduceDIte, hiff]
                  · simp only [hltc, ↓reduceDIte]
          rw [h1s]; exact ihw (by omega)
      -- At `borrowFlip` on `leftMark`: if `j < seed.length` advance 2 cells and recurse on `(r, j + 1)`;
      -- if `j = seed.length`, halt with `parityTail && pAll` immediately!
      rcases lt_or_eq_of_le hj with hlt | heq
      · have hAdv : M.runFrom (x := x) 2 ⟨.borrowFlip pAll, ⟨2 * j + 1, by omega⟩, ⟨0, by omega⟩,
            mkCounterTape S cur'⟩ =
            ⟨.checkZero pAll, ⟨2 * (j + 1) + 1, by omega⟩, ⟨1, by omega⟩, mkCounterTape S cur'⟩ := by
          simp only [DSpaceTM.runFrom]
          have hs1 : M.stepCfg (x := x) ⟨.borrowFlip pAll, ⟨2 * j + 1, by omega⟩, ⟨0, by omega⟩,
              mkCounterTape S cur'⟩ =
              ⟨.advSeed pAll, ⟨2 * j + 2, by omega⟩, ⟨1, by omega⟩, mkCounterTape S cur'⟩ := by
            rw [hStep PRGState.noConfusion PRGState.noConfusion, hReadEven j hlt]
            have hg0 : mkCounterTape S cur' ⟨0, by omega⟩ = .leftMark := by simp [mkCounterTape]
            rw [hg0]
            simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
              show 2 * j + 1 + 1 ≤ x.length + 1 by omega, show 0 + 1 ≤ S by omega, ↓reduceDIte,
              Nat.zero_add]
            congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h, hg0]; rfl]
          rw [hs1, hStep PRGState.noConfusion PRGState.noConfusion]
          simp only [seedIndexOrParityTM, applyTransition, moveInput, moveWork, moveFin,
            show 2 * j + 2 + 1 ≤ x.length + 1 by omega, ↓reduceDIte]
          congr 1; funext i; simp only [updateTape]; split_ifs with h <;> [rw [h]; rfl]
        obtain ⟨tRest, htRest⟩ := ihr (j + 1) cur' (by omega) hcur'_len hcur'_dec
        refine ⟨(t + 1) + t + 2 + tRest, ?_⟩
        rw [DSpaceTM.runFrom_add, DSpaceTM.runFrom_add, DSpaceTM.runFrom_add,
          hFlipT, hBorrow t le_rfl, hAdv]
        rw [show j + 1 + r = j + (r + 1) by omega] at htRest
        exact htRest
      · subst heq
        refine ⟨(t + 1) + t + 1, ?_⟩
        rw [DSpaceTM.runFrom_add, DSpaceTM.runFrom_add, hFlipT, hBorrow t le_rfl]
        simp only [DSpaceTM.runFrom]
        rw [hStep PRGState.noConfusion PRGState.noConfusion, hReadDelim0]
        have hg0 : mkCounterTape S cur' ⟨0, by omega⟩ = .leftMark := by simp [mkCounterTape]
        rw [hg0]
        simp only [seedIndexOrParityBit, List.getElem?_eq_none (show seed.length ≤ seed.length + (r + 1) by omega),
          pAll]
        cases parityTail <;> cases seed.foldl xor false <;>
          simp [seedIndexOrParityTM, applyTransition]

/-- Exact operational soundness of `seedIndexOrParityTM parityTail` on `encodePRGQuery seed idx`
for every space budget `S ≥ (encodeNatB idx).length + 2`. -/
theorem seedIndexOrParityTM_spec (parityTail : Bool) (seed : Word) (idx S : Nat)
    (hS : (encodeNatB idx).length + 2 ≤ S) :
    let M := seedIndexOrParityTM parityTail
    let x := encodePRGQuery seed idx
    (seedIndexOrParityBit parityTail seed idx = true → M.Accepts S x) ∧
    (seedIndexOrParityBit parityTail seed idx = false → M.Rejects S x) := by
  intro M x
  obtain ⟨tSetup, hSetup⟩ := seedIndexOrParityTM_setup parityTail seed idx S hS
  obtain ⟨tMain, htMain⟩ := seedIndexOrParityTM_decloop parityTail seed idx S hS
    idx 0 (encodeNatB idx) (Nat.zero_le _) rfl (decodeNatB_encodeNatB idx)
  have hFull : (M.runFrom (tSetup + tMain) (M.initCfg x S)).q =
      if seedIndexOrParityBit parityTail seed idx then .accept else .reject := by
    rw [DSpaceTM.runFrom_add, hSetup]
    simpa only [Nat.zero_add] using htMain
  constructor
  · intro ht; exact ⟨tSetup + tMain, by rw [hFull, ht]; rfl⟩
  · intro hf; exact ⟨tSetup + tMain, by rw [hFull, hf]; rfl⟩

/-- **Inhabitedness Witness #1 (Zero-Stretch Identity `ClockedLogspaceCryptoPRG`, `eta = C`):**
For EVERY `C ≥ 1` and EVERY distinguisher size bound `distSize : Nat → Nat`, the identity
generator backed by `seedIndexOrParityTM false` inhabits
`ClockedLogspaceCryptoPRG C C 2 4 distSize 1` with **exact `0` bias** against ALL well-formed
`B2Circuit`s! -/
theorem dorontell23_clocked_prg_identity_inhabited {C : Nat} (_hC : 1 ≤ C)
    (distSize : Nat → Nat) :
    Nonempty (ClockedLogspaceCryptoPRG C C 2 4 distSize 1) := by
  refine ⟨{
    Q := PRGState
    Γ := PRGWorkSym
    finQ := instFintypePRGState
    decQ := inferInstance
    finΓ := instFintypePRGWorkSym
    decΓ := inferInstance
    machine := seedIndexOrParityTM false
    genBit := fun _ seed i => seed i
    evalSpace := fun n => Nat.clog 2 (n ^ C + 2) + 4
    space_le := fun n => by omega
    machine_computes := fun n _ seed i => by
      have hlen : (encodeNatB i.val).length + 2 ≤ Nat.clog 2 (n ^ C + 2) + 4 := by
        have h1 := encodeNatB_length_le_log2 i.val
        have h2 : Nat.log2 i.val ≤ Nat.clog 2 (n ^ C + 2) := by
          rw [Nat.log2_eq_log_two]
          exact le_trans (Nat.log_mono_right (by omega : i.val ≤ n ^ C + 2))
            (Nat.log_le_clog 2 (n ^ C + 2))
        omega
      have hsp := seedIndexOrParityTM_spec false (List.ofFn seed) i.val
        (Nat.clog 2 (n ^ C + 2) + 4) hlen
      have hbit : seedIndexOrParityBit false (List.ofFn seed) i.val = seed i := by
        simp [seedIndexOrParityBit, i.isLt]
      simpa [hbit] using hsp
    fools_circuits := fun n _ D _ _ _ => by
      simp
  }⟩

/-- Balanced parity lemma: on `{0,1}^m` (`m ≥ 1`), the XOR parity of all bits equals `true` on
exact half (`2^(m - 1)`) of all strings. -/
private theorem card_fin_foldl_xor (m : Nat) (hm : 1 ≤ m) (target : Bool) :
    (Finset.univ.filter fun s : Fin m → Bool => (List.ofFn s).foldl xor false = target).card * 2 =
      2 ^ m := by
  cases m with
  | zero => omega
  | succ m' =>
    let flip0 : (Fin (m' + 1) → Bool) → (Fin (m' + 1) → Bool) :=
      fun s i => if i = 0 then !(s 0) else s i
    have hflip_inv : ∀ s, flip0 (flip0 s) = s := by
      intro s; funext i; by_cases h : i = 0 <;> simp [flip0, h]
    have hfold_xor : ∀ (xs : Word) (a : Bool), xs.foldl xor a = xor a (xs.foldl xor false) := by
      intro xs; induction xs with
      | nil => intro a; simp
      | cons b bs ih =>
        intro a; simp only [List.foldl_cons, Bool.false_xor]
        rw [ih (xor a b), ih b]; cases a <;> cases b <;> cases bs.foldl xor false <;> rfl
    have hflip_xor : ∀ s : Fin (m' + 1) → Bool,
        (List.ofFn (flip0 s)).foldl xor false = !((List.ofFn s).foldl xor false) := by
      intro s
      rw [List.ofFn_succ, List.ofFn_succ, List.foldl_cons, List.foldl_cons]
      have htail : List.ofFn (fun i : Fin m' => flip0 s i.succ) =
          List.ofFn (fun i : Fin m' => s i.succ) :=
        congrArg List.ofFn (funext fun i => by simp [flip0])
      rw [htail, hfold_xor _ (xor false (flip0 s 0)), hfold_xor _ (xor false (s 0))]
      simp only [flip0, ↓reduceIte, Bool.false_xor]
      cases s 0 <;> cases (List.ofFn fun i : Fin m' => s i.succ).foldl xor false <;> rfl
    have hbij :
        (Finset.univ.filter fun s : Fin (m' + 1) → Bool => (List.ofFn s).foldl xor false = target).card =
        (Finset.univ.filter fun s : Fin (m' + 1) → Bool => (List.ofFn s).foldl xor false = !target).card := by
      refine Finset.card_bij (fun s _ => flip0 s) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rw [hflip_xor, hs]
      · intro s₁ _ s₂ _ h
        have := congrArg flip0 h; rwa [hflip_inv, hflip_inv] at this
      · intro s hs
        refine ⟨flip0 s, ?_, hflip_inv s⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rw [hflip_xor, hs, Bool.not_not]
    have hsum :
        (Finset.univ.filter fun s : Fin (m' + 1) → Bool => (List.ofFn s).foldl xor false = target).card +
        (Finset.univ.filter fun s : Fin (m' + 1) → Bool => (List.ofFn s).foldl xor false = !target).card =
        2 ^ (m' + 1) := by
      have hunion :
          (Finset.univ.filter fun s : Fin (m' + 1) → Bool => (List.ofFn s).foldl xor false = target) ∪
          (Finset.univ.filter fun s : Fin (m' + 1) → Bool => (List.ofFn s).foldl xor false = !target) =
          Finset.univ := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases (List.ofFn s).foldl xor false <;> cases target <;> decide
      have hdisj : Disjoint
          (Finset.univ.filter fun s : Fin (m' + 1) → Bool => (List.ofFn s).foldl xor false = target)
          (Finset.univ.filter fun s : Fin (m' + 1) → Bool => (List.ofFn s).foldl xor false = !target) := by
        rw [Finset.disjoint_filter]
        intro s _ h1 h2; rw [h1] at h2; cases target <;> simp at h2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    omega

/-- Balanced single-coordinate lemma: on `{0,1}^m`, coordinate `idx < m` equals `target` on exact
half of all strings. -/
private theorem card_fin_coord (m : Nat) (idx : Fin m) (target : Bool) :
    (Finset.univ.filter fun s : Fin m → Bool => s idx = target).card * 2 = 2 ^ m := by
  let flipI : (Fin m → Bool) → (Fin m → Bool) := fun s i => if i = idx then !(s idx) else s i
  have hinv : ∀ s, flipI (flipI s) = s := by
    intro s; funext i; by_cases h : i = idx <;> simp [flipI, h]
  have hbij :
      (Finset.univ.filter fun s : Fin m → Bool => s idx = target).card =
      (Finset.univ.filter fun s : Fin m → Bool => s idx = !target).card := by
    refine Finset.card_bij (fun s _ => flipI s) ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      simp [flipI, hs]
    · intro s₁ _ s₂ _ h; have := congrArg flipI h; rwa [hinv, hinv] at this
    · intro s hs; refine ⟨flipI s, ?_, hinv s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      simp [flipI, hs]
  have hsum :
      (Finset.univ.filter fun s : Fin m → Bool => s idx = target).card +
      (Finset.univ.filter fun s : Fin m → Bool => s idx = !target).card = 2 ^ m := by
    have hunion :
        (Finset.univ.filter fun s : Fin m → Bool => s idx = target) ∪
        (Finset.univ.filter fun s : Fin m → Bool => s idx = !target) = Finset.univ := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases s idx <;> cases target <;> decide
    have hdisj : Disjoint
        (Finset.univ.filter fun s : Fin m → Bool => s idx = target)
        (Finset.univ.filter fun s : Fin m → Bool => s idx = !target) := by
      rw [Finset.disjoint_filter]
      intro s _ h1 h2; rw [h1] at h2; cases target <;> simp at h2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  omega

/-- **Inhabitedness Witness #2a (Strictly Stretching `eta = 1 < C = 2` `ClockedLogspaceCryptoPRG`
Against All `0`-Gate `B2Circuit`s):**
The parity-extension machine `seedIndexOrParityTM true` stretches `n` bits to `n^2` bits in
`2 * Nat.clog 2 (n + 2) + 6` worktape cells and achieves **exact `0` bias** against every
well-formed `0`-gate `B2Circuit` (constants and all `n^2` positive/negative wire literals) for
every `n ≥ 2`! -/
theorem dorontell23_clocked_prg_stretching_junta_inhabited :
    Nonempty (ClockedLogspaceCryptoPRG 1 2 2 6 (fun _ => 0) 2) := by
  refine ⟨{
    Q := PRGState
    Γ := PRGWorkSym
    finQ := instFintypePRGState
    decQ := inferInstance
    finΓ := instFintypePRGWorkSym
    decΓ := inferInstance
    machine := seedIndexOrParityTM true
    genBit := fun n seed i => seedIndexOrParityBit true (List.ofFn seed) i.val
    evalSpace := fun n => Nat.clog 2 (n ^ 2 + 2) + 4
    space_le := fun n => by
      have h1 : n ^ 2 + 2 ≤ (n + 2) ^ 2 := by
        calc n ^ 2 + 2 ≤ n ^ 2 + 4 * n + 4 := by omega
          _ = (n + 2) ^ 2 := by ring
      have h2 : Nat.clog 2 (n ^ 2 + 2) ≤ 2 * Nat.clog 2 (n ^ 1 + 2) := by
        refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
        have hc := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
        have hsq : (n + 2) ^ 2 ≤ (2 ^ Nat.clog 2 (n + 2)) ^ 2 := Nat.pow_le_pow_left hc 2
        rw [← Nat.pow_mul, Nat.mul_comm] at hsq
        simpa [pow_one] using le_trans h1 hsq
      omega
    machine_computes := fun n _ seed i => by
      have hlen : (encodeNatB i.val).length + 2 ≤ Nat.clog 2 (n ^ 2 + 2) + 4 := by
        have h1 := encodeNatB_length_le_log2 i.val
        have h2 : Nat.log2 i.val ≤ Nat.clog 2 (n ^ 2 + 2) := by
          rw [Nat.log2_eq_log_two]
          exact le_trans (Nat.log_mono_right (by omega : i.val ≤ n ^ 2 + 2))
            (Nat.log_le_clog 2 (n ^ 2 + 2))
        omega
      exact seedIndexOrParityTM_spec true (List.ofFn seed) i.val (Nat.clog 2 (n ^ 2 + 2) + 4) hlen
    fools_circuits := fun n hn D hwf hvar hsz => by
      have hgates : D.gates = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hsz)
      have hev_eq : ∀ f : Fin (n ^ 2) → Bool, D.eval (List.ofFn f) =
          match D.out with
          | .const b => b
          | .wire idx neg => xor (OracleCircuit.lookup (List.ofFn f) idx) neg := by
        intro f
        unfold B2Circuit.eval
        rw [hgates, NearMaxCircuitAndLinearBounds.evalB2Gates,
          NearMaxCircuitAndLinearBounds.padInput_eq_self (by simp [hvar])]
        cases D.out <;> rfl
      cases ho : D.out with
      | const b =>
        cases b
        · simp [hev_eq, ho]
        · simp only [hev_eq, ho, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
          have h0 : ((2 ^ (n ^ 1) : Nat) : Int) * (2 ^ (n ^ 2) : Nat) -
              ((2 ^ (n ^ 2) : Nat) : Int) * (2 ^ (n ^ 1) : Nat) = 0 := by ring
          rw [h0]; simp
      | wire idx neg =>
        have hidx : idx < n ^ 2 := by
          have hv := hwf.1; rw [ho, hgates, hvar] at hv
          simpa [B2Out.valid] using hv
        have hu : (Finset.univ.filter fun r : Fin (n ^ 2) → Bool =>
            D.eval (List.ofFn r) = true).card * 2 = 2 ^ (n ^ 2) := by
          have hfilt : (Finset.univ.filter fun r : Fin (n ^ 2) → Bool =>
              D.eval (List.ofFn r) = true) =
              (Finset.univ.filter fun r : Fin (n ^ 2) → Bool => r ⟨idx, hidx⟩ = !neg) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev_eq, ho]
            simp only [OracleCircuit.lookup, List.getElem?_ofFn, hidx, ↓reduceDIte, Option.getD_some]
            cases r ⟨idx, hidx⟩ <;> cases neg <;> decide
          rw [hfilt]; exact card_fin_coord (n ^ 2) ⟨idx, hidx⟩ (!neg)
        have hg : (Finset.univ.filter fun s : Fin (n ^ 1) → Bool =>
            D.eval (List.ofFn (fun i : Fin (n ^ 2) =>
              seedIndexOrParityBit true (List.ofFn s) i.val)) = true).card * 2 =
            2 ^ (n ^ 1) := by
          by_cases hlt : idx < n ^ 1
          · have hfilt : (Finset.univ.filter fun s : Fin (n ^ 1) → Bool =>
                D.eval (List.ofFn (fun i : Fin (n ^ 2) =>
                  seedIndexOrParityBit true (List.ofFn s) i.val)) = true) =
                (Finset.univ.filter fun s : Fin (n ^ 1) → Bool => s ⟨idx, hlt⟩ = !neg) := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev_eq, ho]
              simp only [OracleCircuit.lookup, List.getElem?_ofFn, hidx, ↓reduceDIte,
                Option.getD_some, seedIndexOrParityBit, List.length_ofFn, hlt, getElem?_pos,
                List.getElem_ofFn]
              cases s ⟨idx, hlt⟩ <;> cases neg <;> decide
            rw [hfilt]; exact card_fin_coord (n ^ 1) ⟨idx, hlt⟩ (!neg)
          · have hfilt : (Finset.univ.filter fun s : Fin (n ^ 1) → Bool =>
                D.eval (List.ofFn (fun i : Fin (n ^ 2) =>
                  seedIndexOrParityBit true (List.ofFn s) i.val)) = true) =
                (Finset.univ.filter fun s : Fin (n ^ 1) → Bool =>
                  (List.ofFn s).foldl xor false = !neg) := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev_eq, ho]
              simp only [OracleCircuit.lookup, List.getElem?_ofFn, hidx, ↓reduceDIte,
                Option.getD_some, seedIndexOrParityBit, hlt, Bool.true_and]
              cases (List.ofFn s).foldl xor false <;> cases neg <;> decide
            rw [hfilt]; exact card_fin_foldl_xor (n ^ 1) (by simp; omega) (!neg)
        set gH := (Finset.univ.filter fun s : Fin (n ^ 1) → Bool =>
          D.eval (List.ofFn (fun i : Fin (n ^ 2) =>
            seedIndexOrParityBit true (List.ofFn s) i.val)) = true).card
        set uH := (Finset.univ.filter fun r : Fin (n ^ 2) → Bool =>
          D.eval (List.ofFn r) = true).card
        have hEq : gH * 2 ^ (n ^ 2) = uH * 2 ^ (n ^ 1) := by
          have h2 : (gH * 2 ^ (n ^ 2)) * 2 = (uH * 2 ^ (n ^ 1)) * 2 := by
            calc (gH * 2 ^ (n ^ 2)) * 2 = (gH * 2) * 2 ^ (n ^ 2) := by ring
              _ = 2 ^ (n ^ 1) * (uH * 2) := by rw [hg, ← hu]
              _ = (uH * 2 ^ (n ^ 1)) * 2 := by ring
          omega
        have hzero : ((gH : Int) * (2 ^ (n ^ 2) : Nat) - (uH : Int) * (2 ^ (n ^ 1) : Nat)) = 0 := by
          rw [← Int.natCast_mul, ← Int.natCast_mul, hEq, sub_self]
        dsimp only
        rw [hzero]; simp
  }⟩

private theorem xor3_cancel0 {a b c d : Bool} (h : xor (xor a c) d = xor (xor b c) d) : a = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem xor3_cancel1 {a b c d : Bool} (h : xor (xor a b) d = xor (xor a c) d) : b = c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem xor3_cancel2 {a b c d : Bool} (h : xor (xor a b) c = xor (xor a b) d) : c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- **Inhabitedness Witness #2b (Concrete `3`-Wise Independent Parity Extension vs. `4`-Bit Parity):**
The strictly stretching map `G₃ : {0,1}³ → {0,1}⁴`, `(s₀, s₁, s₂) ↦ (s₀, s₁, s₂, s₀ ⊕ s₁ ⊕ s₂)`:
1. achieves **exact `0` bias** against EVERY `3`-junta distinguisher `D : (Fin 4 → Bool) → Bool`
   (any function depending on at most `3` of the `4` output bits), and
2. is distinguished with **exact bias `1 / 2 > 1 / 12`** by the `4`-bit parity circuit
   `D_par(r) = !(r₀ ⊕ r₁ ⊕ r₂ ⊕ r₃)` (`gHits = 8/8`, `uHits = 8/16`). -/
theorem dorontell23_three_wise_parity_junta_witness :
    let G3 : (Fin 3 → Bool) → (Fin 4 → Bool) := fun s i =>
      match i.val with
      | 0 => s 0 | 1 => s 1 | 2 => s 2 | _ => xor (xor (s 0) (s 1)) (s 2)
    (∀ (D : (Fin 4 → Bool) → Bool),
      (∃ omitted : Fin 4, ∀ r₁ r₂ : Fin 4 → Bool,
        (∀ j : Fin 4, j ≠ omitted → r₁ j = r₂ j) → D r₁ = D r₂) →
      (Finset.univ.filter fun s : Fin 3 → Bool => D (G3 s) = true).card * 16 =
      (Finset.univ.filter fun r : Fin 4 → Bool => D r = true).card * 8) ∧
    (let Dpar : (Fin 4 → Bool) → Bool := fun r => !(xor (xor (xor (r 0) (r 1)) (r 2)) (r 3))
     (Finset.univ.filter fun s : Fin 3 → Bool => Dpar (G3 s) = true).card = 8 ∧
     (Finset.univ.filter fun r : Fin 4 → Bool => Dpar r = true).card = 8 ∧
     12 * Int.natAbs ((8 : Int) * 16 - (8 : Int) * 8) > 16 * 8) := by
  intro G3
  refine ⟨fun D ⟨omitted, homit⟩ => ?_, by decide⟩
  -- For any fixed omitted coordinate `omitted : Fin 4`, `(s, b) ↦ update (G3 s) omitted b` is a bijection
  -- from `(Fin 3 → Bool) × Bool` onto `Fin 4 → Bool` preserving `D`!
  let pairToR : (Fin 3 → Bool) × Bool → (Fin 4 → Bool) := fun sb i =>
    if i = omitted then sb.2 else G3 sb.1 i
  have hD_eq : ∀ sb : (Fin 3 → Bool) × Bool, D (pairToR sb) = D (G3 sb.1) := fun sb =>
    homit (pairToR sb) (G3 sb.1) (fun j hj => by simp [pairToR, hj])
  have hinj : Function.Injective pairToR := by
    intro ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ h
    have hb : b₁ = b₂ := by
      have := congrFun h omitted; simpa [pairToR] using this
    have hG : ∀ j : Fin 4, j ≠ omitted → G3 s₁ j = G3 s₂ j := fun j hj => by
      have := congrFun h j; simpa [pairToR, hj] using this
    have hs : s₁ = s₂ := by
      funext k
      fin_cases omitted <;> fin_cases k
      · have h1 : s₁ 1 = s₂ 1 := hG 1 (by decide)
        have h2 : s₁ 2 = s₂ 2 := hG 2 (by decide)
        have h3 : xor (xor (s₁ 0) (s₁ 1)) (s₁ 2) = xor (xor (s₂ 0) (s₂ 1)) (s₂ 2) := hG 3 (by decide)
        rw [h1, h2] at h3; exact xor3_cancel0 h3
      · exact hG 1 (by decide)
      · exact hG 2 (by decide)
      · exact hG 0 (by decide)
      · have h0 : s₁ 0 = s₂ 0 := hG 0 (by decide)
        have h2 : s₁ 2 = s₂ 2 := hG 2 (by decide)
        have h3 : xor (xor (s₁ 0) (s₁ 1)) (s₁ 2) = xor (xor (s₂ 0) (s₂ 1)) (s₂ 2) := hG 3 (by decide)
        rw [h0, h2] at h3; exact xor3_cancel1 h3
      · exact hG 2 (by decide)
      · exact hG 0 (by decide)
      · exact hG 1 (by decide)
      · have h0 : s₁ 0 = s₂ 0 := hG 0 (by decide)
        have h1 : s₁ 1 = s₂ 1 := hG 1 (by decide)
        have h3 : xor (xor (s₁ 0) (s₁ 1)) (s₁ 2) = xor (xor (s₂ 0) (s₂ 1)) (s₂ 2) := hG 3 (by decide)
        rw [h0, h1] at h3; exact xor3_cancel2 h3
      · exact hG 0 (by decide)
      · exact hG 1 (by decide)
      · exact hG 2 (by decide)
    exact Prod.ext hs hb
  have hbij : Function.Bijective pairToR :=
    (Fintype.bijective_iff_injective_and_card pairToR).mpr ⟨hinj, by decide⟩
  let e := Equiv.ofBijective pairToR hbij
  have hcard :
      (Finset.univ.filter fun r : Fin 4 → Bool => D r = true).card =
      (Finset.univ.filter fun sb : (Fin 3 → Bool) × Bool => D (G3 sb.1) = true).card := by
    refine Finset.card_bij (fun r _ => e.symm r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [← hD_eq (e.symm r)]
      have he : pairToR (e.symm r) = r := e.apply_symm_apply r
      rwa [he]
    · intro r₁ _ r₂ _ h; exact e.symm.injective h
    · intro sb hsb
      refine ⟨e sb, ?_, e.symm_apply_apply sb⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsb ⊢
      simpa [e, hD_eq sb] using hsb
  have hprod :
      (Finset.univ.filter fun sb : (Fin 3 → Bool) × Bool => D (G3 sb.1) = true).card =
      2 * (Finset.univ.filter fun s : Fin 3 → Bool => D (G3 s) = true).card := by
    have heq : (Finset.univ.filter fun sb : (Fin 3 → Bool) × Bool => D (G3 sb.1) = true) =
        (Finset.univ.filter fun s : Fin 3 → Bool => D (G3 s) = true) ×ˢ (Finset.univ : Finset Bool) := by
      ext ⟨s, b⟩; simp
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_bool]; ring
  rw [hcard, hprod]; ring

/-- **Anti-Collapse for `ClockedLogspaceCryptoPRG` (`dorontell23_clocked_prg_const_zero_fails`):**
The constant-`false` generator fails `fools_circuits` at EVERY `n ≥ 1` against the `0`-gate
single-wire `B2Circuit` `wire 0 false` (`gHits = 0`, `uHits = 2^(n^C - 1)`, bias `1/2 > 1/12`). -/
theorem dorontell23_clocked_prg_const_zero_fails (eta C n : Nat) (hn : 1 ≤ n) :
    let D0 : B2Circuit := { varCount := n ^ C, gates := [], out := .wire 0 false }
    D0.WellFormed ∧ D0.varCount = n ^ C ∧ D0.size = 0 ∧
    let gHits := (Finset.univ.filter fun _s : Fin (n ^ eta) → Bool =>
      D0.eval (List.ofFn (fun _ : Fin (n ^ C) => false)) = true).card
    let uHits := (Finset.univ.filter fun r : Fin (n ^ C) → Bool => D0.eval (List.ofFn r) = true).card
    2 ^ (n ^ C + n ^ eta) <
      12 * Int.natAbs ((gHits : Int) * (2 ^ (n ^ C) : Nat) - (uHits : Int) * (2 ^ (n ^ eta) : Nat)) := by
  intro D0
  have hnc : 1 ≤ n ^ C := Nat.one_le_pow C n hn
  have hnc0 : 0 < n ^ C := by omega
  have hwf : D0.WellFormed := ⟨by simp [D0, B2Out.valid, hnc0], fun i => Fin.elim0 i⟩
  refine ⟨hwf, rfl, rfl, ?_⟩
  have hg : (Finset.univ.filter fun _s : Fin (n ^ eta) → Bool =>
      D0.eval (List.ofFn (fun _ : Fin (n ^ C) => false)) = true).card = 0 := by
    have hev : D0.eval (List.ofFn (fun _ : Fin (n ^ C) => false)) = false := by
      unfold B2Circuit.eval
      rw [NearMaxCircuitAndLinearBounds.padInput_eq_self (by simp [D0])]
      simp [D0, NearMaxCircuitAndLinearBounds.evalB2Gates, B2Out.eval, OracleCircuit.lookup]
    rw [hev]; simp
  have hu : (Finset.univ.filter fun r : Fin (n ^ C) → Bool => D0.eval (List.ofFn r) = true).card * 2 =
      2 ^ (n ^ C) := by
    have hfilt : (Finset.univ.filter fun r : Fin (n ^ C) → Bool => D0.eval (List.ofFn r) = true) =
        (Finset.univ.filter fun r : Fin (n ^ C) → Bool => r ⟨0, hnc⟩ = true) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold B2Circuit.eval
      rw [NearMaxCircuitAndLinearBounds.padInput_eq_self (by simp [D0])]
      simp [D0, NearMaxCircuitAndLinearBounds.evalB2Gates, B2Out.eval, OracleCircuit.lookup, hnc0]
    rw [hfilt]; exact card_fin_coord (n ^ C) ⟨0, hnc⟩ true
  rw [hg]
  set uH := (Finset.univ.filter fun r : Fin (n ^ C) → Bool => D0.eval (List.ofFn r) = true).card
  simp only [Nat.cast_zero, zero_mul, zero_sub, Int.natAbs_neg]
  have hcast : Int.natAbs ((uH : Int) * (2 ^ (n ^ eta) : Nat)) = uH * 2 ^ (n ^ eta) := by
    have : (uH : Int) * (2 ^ (n ^ eta) : Nat) = ((uH * 2 ^ (n ^ eta) : Nat) : Int) := by push_cast; rfl
    rw [this, Int.natAbs_natCast]
  rw [hcast, Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (n ^ C) * 2 ^ (n ^ eta) := Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
  have h6 : 12 * (uH * 2 ^ (n ^ eta)) = 6 * ((uH * 2) * 2 ^ (n ^ eta)) := by ring
  rw [h6, hu]
  omega

/-- **Non-Uniform Shannon Counting Existence (`dorontell23_nonuniform_shannon_prg_exists`):**
Explicitly scoped to **non-uniform** generator table existence (NOT uniform logspace `DSpaceTM`
existence against all polynomial-size circuits!): for any output length `m`, sample count
`K ≥ 1`, and finite family `ℱ : Finset ((Fin m → Bool) → Bool)` satisfying
`2 * (ℱ.card : ℝ) * Real.exp (-(K : ℝ) / 288) < 1`, there exists a non-uniform table
`G : Fin K → (Fin m → Bool)` achieving exact two-sided `1 / 12` fooling simultaneously for ALL
`D ∈ ℱ`. -/
theorem dorontell23_nonuniform_shannon_prg_exists {m K : Nat} (hK : 1 ≤ K)
    (ℱ : Finset ((Fin m → Bool) → Bool))
    (hCount : (2 : ℝ) * (ℱ.card : ℝ) * Real.exp (-(K : ℝ) / 288) < 1) :
    ∃ G : Fin K → (Fin m → Bool),
      ∀ D ∈ ℱ,
        let gHits := (Finset.univ.filter fun s : Fin K => D (G s) = true).card
        let uHits := (Finset.univ.filter fun r : Fin m → Bool => D r = true).card
        12 * Int.natAbs ((gHits : Int) * (2 ^ m : Nat) - (uHits : Int) * (K : Nat)) ≤ K * 2 ^ m := by
  classical
  let α := Fin m → Bool
  have hCardA : Fintype.card α = 2 ^ m := by
    simp [α, Fintype.card_bool, Fintype.card_fin]
  have hNonemptyA : Nonempty α := ⟨fun _ => false⟩
  let uDist : ProbDist α := unifProbDist α
  let P : ProbDist (Fin K → α) := prodSeqProbDist α K (fun _ => uDist)
  let bad (D : α → Bool) (G : Fin K → α) : Prop :=
    let gHits := (Finset.univ.filter fun s : Fin K => D (G s) = true).card
    let uHits := (Finset.univ.filter fun r : α => D r = true).card
    K * 2 ^ m < 12 * Int.natAbs ((gHits : Int) * (2 ^ m : Nat) - (uHits : Int) * (K : Nat))
  have hSingle : ∀ D : α → Bool, probEvent P (bad D) ≤ 2 * Real.exp (-(K : ℝ) / 288) := by
    intro D
    let X : Fin K → α → ℝ := fun _ r => if D r = true then 1 else 0
    have hExp : ∀ i : Fin K, expect uDist (X i) =
        ((Finset.univ.filter fun r : α => D r = true).card : ℝ) / ((2 ^ m : Nat) : ℝ) := by
      intro i
      unfold expect uDist unifProbDist X
      simp only [hCardA, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero,
        div_eq_inv_mul, ← Finset.mul_sum]
    have hExpBounds : ∀ i : Fin K, 0 ≤ expect uDist (X i) ∧ expect uDist (X i) ≤ 1 := by
      intro i
      rw [hExp i]
      have hle : (Finset.univ.filter fun r : α => D r = true).card ≤ 2 ^ m := by
        rw [← hCardA]; exact Finset.card_filter_le _ _
      have hpos : (0 : ℝ) < ((2 ^ m : Nat) : ℝ) := by positivity
      exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
        (div_le_one hpos).mpr (by exact_mod_cast hle)⟩
    have hBd : ∀ (i : Fin K) (a : α), |X i a - expect uDist (X i)| ≤ 1 := by
      intro i a
      have ⟨h0, h1⟩ := hExpBounds i
      dsimp only [X]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hH := hoeffding_prodSeq_le (α := α) hK (fun _ => uDist) X (B := 1) (η := (K : ℝ) / 12)
      zero_lt_one (by positivity) hBd
    have hexp_eq : -((K : ℝ) / 12) ^ 2 / (2 * (K : ℝ) * 1 ^ 2) = -(K : ℝ) / 288 := by
      have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
      field_simp; ring
    rw [hexp_eq] at hH
    refine le_trans ?_ hH
    unfold probEvent
    refine Finset.sum_le_sum fun G _ => ?_
    by_cases hb : bad D G
    · have hge : (K : ℝ) / 12 ≤ |∑ i : Fin K, (X i (G i) - expect uDist (X i))| := by
        dsimp only [bad] at hb
        set gH := (Finset.univ.filter fun s : Fin K => D (G s) = true).card
        set uH := (Finset.univ.filter fun r : α => D r = true).card
        have hsumX : ∑ i : Fin K, X i (G i) = (gH : ℝ) := by
          simp only [X, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
            mul_zero, add_zero, gH]
        have hsumE : ∑ i : Fin K, expect uDist (X i) =
            (K : ℝ) * ((uH : ℝ) / ((2 ^ m : Nat) : ℝ)) := by
          simp only [hExp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, uH]
        rw [Finset.sum_sub_distrib, hsumX, hsumE]
        have h2m : (0 : ℝ) < ((2 ^ m : Nat) : ℝ) := by positivity
        have hdiff : (gH : ℝ) - (K : ℝ) * ((uH : ℝ) / ((2 ^ m : Nat) : ℝ)) =
            (((gH : Int) * (2 ^ m : Nat) - (uH : Int) * (K : Nat) : Int) : ℝ) /
              ((2 ^ m : Nat) : ℝ) := by
          push_cast; field_simp
        rw [hdiff, abs_div, abs_of_pos h2m]
        have habs : (Int.natAbs ((gH : Int) * (2 ^ m : Nat) - (uH : Int) * (K : Nat)) : ℝ) =
            |(((gH : Int) * (2 ^ m : Nat) - (uH : Int) * (K : Nat) : Int) : ℝ)| := by
          set z : Int := (gH : Int) * (2 ^ m : Nat) - (uH : Int) * (K : Nat)
          rcases Int.natAbs_eq z with h | h
          · have hR : (z : ℝ) = (z.natAbs : ℝ) := by
              have := congrArg (fun t : Int => (t : ℝ)) h; simpa using this
            rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
          · have hR : (z : ℝ) = -(z.natAbs : ℝ) := by
              have := congrArg (fun t : Int => (t : ℝ)) h; simpa using this
            rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [← habs, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 12) h2m]
        have hbR : ((K * 2 ^ m : Nat) : ℝ) <
            ((12 * Int.natAbs ((gH : Int) * (2 ^ m : Nat) - (uH : Int) * (K : Nat)) : Nat) : ℝ) := by
          exact_mod_cast hb
        push_cast at hbR ⊢; linarith
      simp only [hb, hge, ↓reduceIte]; exact le_rfl
    · simp only [hb, ↓reduceIte]
      split_ifs
      · exact P.nonneg G
      · exact le_rfl
  have hUnion : probEvent P (fun G => ∃ D ∈ ℱ, bad D G) ≤
      (ℱ.card : ℝ) * (2 * Real.exp (-(K : ℝ) / 288)) := by
    calc probEvent P (fun G => ∃ D ∈ ℱ, bad D G)
        ≤ ∑ D ∈ ℱ, probEvent P (bad D) := by
          unfold probEvent
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun G _ => ?_
          by_cases hex : ∃ D ∈ ℱ, bad D G
          · have ⟨D₀, hD₀, hb₀⟩ := hex
            simp only [hex, ↓reduceIte]
            have hle := Finset.single_le_sum
              (f := fun D => if bad D G then P.p G else 0)
              (fun D _ => by split_ifs; exact P.nonneg G; exact le_rfl) hD₀
            simpa [hb₀] using hle
          · simp only [hex, ↓reduceIte]
            exact Finset.sum_nonneg fun D _ => by split_ifs; exact P.nonneg G; exact le_rfl
      _ ≤ ∑ _D ∈ ℱ, (2 * Real.exp (-(K : ℝ) / 288)) := Finset.sum_le_sum fun D _ => hSingle D
      _ = (ℱ.card : ℝ) * (2 * Real.exp (-(K : ℝ) / 288)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hLtOne : probEvent P (fun G => ∃ D ∈ ℱ, bad D G) < 1 := by linarith
  by_contra hAllBad
  push Not at hAllBad
  have hEqOne : probEvent P (fun G => ∃ D ∈ ℱ, bad D G) = 1 := by
    unfold probEvent
    have : ∀ G : Fin K → α, (∃ D ∈ ℱ, bad D G) := fun G => by
      obtain ⟨D, hD, hlt⟩ := hAllBad G
      exact ⟨D, hD, Nat.lt_of_not_ge hlt⟩
    simp only [this, ↓reduceIte]
    exact P.sum_one
  linarith

/-! ## Section 3: Re-Anchored `Doron–Tell '23` Flagship Derandomization Theorems -/

/-- **Re-Anchored `Doron–Tell '23` Black-Box Space Hardness (`ClockedBlackBoxSpaceHardness`):**
Identical structure to legacy `BlackBoxSpaceHardness` except parameterized over the repaired
inhabited `ClockedLogspaceCryptoPRG`! -/
structure ClockedBlackBoxSpaceHardness (C invEps delta : Nat) (L_hard : Word → Bool) where
  -- Truth-table query space for `L_hard` at `log n`.
  hardSpace : Nat → Nat
  -- Space upper bound `(C + 2 + delta) * logN`.
  space_le : ∀ logN : Nat, hardSpace logN ≤ (C + 2 + delta) * logN
  -- Hardness against `TC⁰` oracle reconstruction given ANY repaired `ClockedLogspaceCryptoPRG`.
  nwFools :
    ∀ {eta cCry cOver n₀ : Nat} {distSize : Nat → Nat}
      (_G : ClockedLogspaceCryptoPRG eta C cCry cOver distSize n₀)
      (n : Nat), n₀ ≤ n →
      ∀ (M : HaltingProbSpaceMachine n), M.numConfigs ≤ n ^ C →
      ∀ (x : Fin n → Bool),
        ∃ (seedBits nwSpace : Nat)
          (prOut : Fin (2 ^ seedBits) → Fin M.numConfigs → Bool),
          seedBits ≤ (invEps + 1) * (Nat.clog 2 (n + 2) + 1) ∧
          nwSpace ≤ (invEps + 1) * (Nat.clog 2 (n + 2) + 1) ∧
          (let hits := (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
              cfgAsCounterRunFrom M x M.start (prOut s) = true).card
           let uHits := (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
              cfgAsCounterRunFrom M x M.start r = true).card
           8 * (if uHits * 2 ^ seedBits ≤ hits * 2 ^ M.numConfigs
                then hits * 2 ^ M.numConfigs - uHits * 2 ^ seedBits
                else uHits * 2 ^ seedBits - hits * 2 ^ M.numConfigs) <
             2 ^ (seedBits + M.numConfigs))

/-- **Re-Anchored `Doron–Tell '23` Theorem 2 / 5.5 (`clocked_doronTell23_blackbox_2plus_derand`):**
Re-anchors `(2 + kExtra / C) * S` black-box derandomization onto the inhabited
`ClockedLogspaceCryptoPRG`, reusing `cfgAsCounter_majority_sound` and
`doronTell23_2plus_c_over_C_space_ineq` verbatim. -/
theorem clocked_doronTell23_blackbox_2plus_derand
    {C invEps delta eta cCry cOver n₀ : Nat} {distSize : Nat → Nat} (hC : 1 ≤ C)
    {L_hard : Word → Bool}
    (H : ClockedBlackBoxSpaceHardness C invEps delta L_hard)
    (G : ClockedLogspaceCryptoPRG eta C cCry cOver distSize n₀)
    (n : Nat) (hn₀ : n₀ ≤ n) (M : HaltingProbSpaceMachine n) (S : Nat)
    (hS : C * (Nat.clog 2 (n + 2) + 1) ≤ S)
    (hM_space : M.space ≤ S)
    (hM_cfg : M.numConfigs ≤ n ^ C)
    (L : (Fin n → Bool) → Bool)
    (hBPP : ∀ x : Fin n → Bool,
      let seqAcc := (Finset.univ.filter fun tape : Fin (M.rank M.start) → Bool =>
        seqTapeRunFrom M x M.start
          (fun k => if hk : k < M.rank M.start then tape ⟨k, hk⟩ else false) 0 = true).card
      if L x = true then 2 * 2 ^ (M.rank M.start) ≤ 3 * seqAcc
      else 3 * seqAcc ≤ 2 ^ (M.rank M.start)) :
    ∃ (kExtra totalSpace : Nat) (detDecide : (Fin n → Bool) → Bool),
      (∀ x : Fin n → Bool, detDecide x = L x) ∧
      totalSpace ≤ 2 * S + kExtra * (Nat.clog 2 (n + 2) + 1) ∧
      ((totalSpace : ℚ) ≤ (2 + (kExtra : ℚ) / (C : ℚ)) * (S : ℚ)) := by
  let logN := Nat.clog 2 (n + 2) + 1
  have hFoolAll : ∀ x : Fin n → Bool,
      ∃ (seedBits : Nat) (prOut : Fin (2 ^ seedBits) → Fin M.numConfigs → Bool),
        seedBits ≤ (invEps + 1) * logN ∧
        8 * (let hits := (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
                cfgAsCounterRunFrom M x M.start (prOut s) = true).card
             let uHits := (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
                cfgAsCounterRunFrom M x M.start r = true).card
             if uHits * 2 ^ seedBits ≤ hits * 2 ^ M.numConfigs
             then hits * 2 ^ M.numConfigs - uHits * 2 ^ seedBits
             else uHits * 2 ^ seedBits - hits * 2 ^ M.numConfigs) <
          2 ^ (seedBits + M.numConfigs) := fun x => by
    obtain ⟨sb, _nws, pr, hsb, _hnws, hlt⟩ := H.nwFools G n hn₀ M hM_cfg x
    exact ⟨sb, pr, hsb, hlt⟩
  choose sbOf prOf hsbOf hfoolOf using hFoolAll
  let detDecide : (Fin n → Bool) → Bool := fun x =>
    let hits := (Finset.univ.filter fun s : Fin (2 ^ sbOf x) =>
      cfgAsCounterRunFrom M x M.start (prOf x s) = true).card
    decide (2 ^ sbOf x ≤ 2 * hits)
  let kExtra : Nat := 2 * (invEps + 1) + (2 + delta) + cCry * (eta + 1) + cOver + 8
  let totalSpace : Nat := M.space + H.hardSpace logN +
    2 * ((invEps + 1) * logN) + cCry * Nat.clog 2 (n ^ eta + 2) + cOver
  have htotal : totalSpace ≤ 2 * S + kExtra * (Nat.clog 2 (n + 2) + 1) := by
    have hH := H.space_le logN
    have hS' : C * logN ≤ S := hS
    have hlog_pow : cCry * Nat.clog 2 (n ^ eta + 2) ≤ cCry * ((eta + 1) * logN) :=
      Nat.mul_le_mul_left cCry (clog_pow_add_two_le n eta)
    have hC1 : cOver ≤ cOver * logN := Nat.le_mul_of_pos_right _ (by dsimp [logN]; omega)
    have hSplitH : (C + 2 + delta) * logN = C * logN + (2 + delta) * logN := by ring
    have hSplitK : kExtra * logN =
        2 * ((invEps + 1) * logN) + (2 + delta) * logN + cCry * ((eta + 1) * logN) +
          cOver * logN + 8 * logN := by dsimp [kExtra]; ring
    change totalSpace ≤ 2 * S + kExtra * logN
    dsimp only [totalSpace]; omega
  refine ⟨kExtra, totalSpace, detDecide,
    fun x => cfgAsCounter_majority_sound M x (sbOf x) (prOf x) (L x) (hBPP x) (hfoolOf x),
    htotal, le_trans (by exact_mod_cast htotal) (doronTell23_2plus_c_over_C_space_ineq hC hS)⟩

/-- **Re-Anchored `Doron–Tell '23` Space Compression Hardness (`ClockedSpaceCompressionHardness`):**
Parameterized over `ClockedLogspaceCryptoPRG` and `ClockedSpaceCompressedProgram`. -/
structure ClockedSpaceCompressionHardness (C cEps delta : Nat) (mu : Nat → ℚ) where
  -- Hard multi-output function mapping `x ∈ {0,1}^n` to `f(x) ∈ {0,1}^{n^2}`.
  fMap : (n : Nat) → (Fin n → Bool) → (Fin (n ^ 2) → Bool)
  -- Deterministic upper-bound space `(C + 1 + cEps + delta) * log n`.
  upperSpace : Nat → Nat
  -- Space upper bound certificate.
  upper_le : ∀ logN : Nat, upperSpace logN ≤ (C + 1 + cEps + delta) * logN
  -- Probabilistic reconstructor success indicator (`true` produces a `ClockedSpaceCompressedProgram`).
  reconSuccess : (n : Nat) → (Fin n → Bool) → Bool
  -- Compression witness whenever `reconSuccess n x = true`.
  reconWitness : ∀ (n : Nat) (x : Fin n → Bool), reconSuccess n x = true →
    Nonempty (ClockedSpaceCompressedProgram (n ^ 2) n ((C + 1 + cEps) * (Nat.clog 2 (n + 2) + 1))
      (fMap n x))
  -- Compression-failure fraction over `{0,1}^n`: at least `1 - μ(n)` fraction defeat `R`.
  antiCompression : ∀ n : Nat,
    ((Finset.univ.filter fun x : Fin n → Bool => reconSuccess n x = false).card : ℚ) ≥
      (1 - mu n) * ((2 ^ n : Nat) : ℚ)
  -- Instance-wise `Thm 6.1` DFS + `TC⁰` NW reconstruction certificate over `ClockedLogspaceCryptoPRG`.
  nwTargetedFools :
    ∀ {eta cCry cOver n₀ : Nat} {distSize : Nat → Nat}
      (_G : ClockedLogspaceCryptoPRG eta C cCry cOver distSize n₀)
      (n : Nat), n₀ ≤ n →
      ∀ (M : HaltingProbSpaceMachine n), M.numConfigs ≤ n ^ C →
      ∀ (x : Fin n → Bool),
        ∃ (seedBits : Nat) (prOut : Fin (2 ^ seedBits) → Fin M.numConfigs → Bool),
          seedBits ≤ (cEps + 1) * (Nat.clog 2 (n + 2) + 1) ∧
          (reconSuccess n x = false →
            (let hits := (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
                cfgAsCounterRunFrom M x M.start (prOut s) = true).card
             let uHits := (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
                cfgAsCounterRunFrom M x M.start r = true).card
             8 * (if uHits * 2 ^ seedBits ≤ hits * 2 ^ M.numConfigs
                  then hits * 2 ^ M.numConfigs - uHits * 2 ^ seedBits
                  else uHits * 2 ^ seedBits - hits * 2 ^ M.numConfigs) <
               2 ^ (seedBits + M.numConfigs)))

/-- **Re-Anchored `Doron–Tell '23` Theorem 3 / 6.5 (`clocked_doronTell23_nonblackbox_2plus_derand`):**
Re-anchors non-black-box `(2 + kExtra / C) * S` derandomization with error `≤ μ(n)` onto the
inhabited `ClockedLogspaceCryptoPRG` and `ClockedSpaceCompressedProgram`. -/
theorem clocked_doronTell23_nonblackbox_2plus_derand
    {C cEps delta eta cCry cOver n₀ : Nat} {distSize : Nat → Nat} (hC : 1 ≤ C)
    {mu : Nat → ℚ}
    (H : ClockedSpaceCompressionHardness C cEps delta mu)
    (G : ClockedLogspaceCryptoPRG eta C cCry cOver distSize n₀)
    (n : Nat) (hn₀ : n₀ ≤ n) (M : HaltingProbSpaceMachine n) (S : Nat)
    (hS : C * (Nat.clog 2 (n + 2) + 1) ≤ S)
    (hM_space : M.space ≤ S)
    (hM_cfg : M.numConfigs ≤ n ^ C)
    (L : (Fin n → Bool) → Bool)
    (hBPP : ∀ x : Fin n → Bool,
      let seqAcc := (Finset.univ.filter fun tape : Fin (M.rank M.start) → Bool =>
        seqTapeRunFrom M x M.start
          (fun k => if hk : k < M.rank M.start then tape ⟨k, hk⟩ else false) 0 = true).card
      if L x = true then 2 * 2 ^ (M.rank M.start) ≤ 3 * seqAcc
      else 3 * seqAcc ≤ 2 ^ (M.rank M.start)) :
    ∃ (kExtra totalSpace : Nat) (detDecide : (Fin n → Bool) → Bool),
      ((Finset.univ.filter fun x : Fin n → Bool => detDecide x = L x).card : ℚ) ≥
        (1 - mu n) * ((2 ^ n : Nat) : ℚ) ∧
      totalSpace ≤ 2 * S + kExtra * (Nat.clog 2 (n + 2) + 1) ∧
      ((totalSpace : ℚ) ≤ (2 + (kExtra : ℚ) / (C : ℚ)) * (S : ℚ)) := by
  let logN := Nat.clog 2 (n + 2) + 1
  choose sbOf prOf hsbOf hfoolOf using fun x => H.nwTargetedFools G n hn₀ M hM_cfg x
  let detDecide : (Fin n → Bool) → Bool := fun x =>
    let hits := (Finset.univ.filter fun s : Fin (2 ^ sbOf x) =>
      cfgAsCounterRunFrom M x M.start (prOf x s) = true).card
    decide (2 ^ sbOf x ≤ 2 * hits)
  let kExtra : Nat := 2 * (cEps + 1) + (1 + cEps + delta) + cCry * (eta + 1) + cOver + 8
  let totalSpace : Nat := M.space + H.upperSpace logN +
    2 * ((cEps + 1) * logN) + cCry * Nat.clog 2 (n ^ eta + 2) + cOver
  have htotal : totalSpace ≤ 2 * S + kExtra * (Nat.clog 2 (n + 2) + 1) := by
    have hH := H.upper_le logN
    have hS' : C * logN ≤ S := hS
    have hlog_pow : cCry * Nat.clog 2 (n ^ eta + 2) ≤ cCry * ((eta + 1) * logN) :=
      Nat.mul_le_mul_left cCry (clog_pow_add_two_le n eta)
    have hC1 : cOver ≤ cOver * logN := Nat.le_mul_of_pos_right _ (by dsimp [logN]; omega)
    have hSplitH : (C + 1 + cEps + delta) * logN = C * logN + (1 + cEps + delta) * logN := by ring
    have hSplitK : kExtra * logN =
        2 * ((cEps + 1) * logN) + (1 + cEps + delta) * logN + cCry * ((eta + 1) * logN) +
          cOver * logN + 8 * logN := by dsimp [kExtra]; ring
    change totalSpace ≤ 2 * S + kExtra * logN
    dsimp only [totalSpace]; omega
  refine ⟨kExtra, totalSpace, detDecide, ?_, htotal,
    le_trans (by exact_mod_cast htotal) (doronTell23_2plus_c_over_C_space_ineq hC hS)⟩
  have hsub :
      (Finset.univ.filter fun x : Fin n → Bool => H.reconSuccess n x = false).card ≤
      (Finset.univ.filter fun x : Fin n → Bool => detDecide x = L x).card := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact cfgAsCounter_majority_sound M x (sbOf x) (prOf x) (L x) (hBPP x) (hfoolOf x hx)
  exact le_trans (H.antiCompression n) (by exact_mod_cast hsub)

/-- **Re-Anchored `Doron–Tell '23` Catalytic Worktape Hardness (`ClockedCatalyticWorktapeHardness`):**
Extends `ClockedBlackBoxSpaceHardness` with a `BKLS16` catalytic evaluator satisfying
`RestoresOnHalt` and `CanReachHalt`. -/
structure ClockedCatalyticWorktapeHardness (C invEps delta : Nat) (L_hard : Word → Bool) extends
    ClockedBlackBoxSpaceHardness C invEps delta L_hard where
  -- Clean space bits per query `≤ (delta + 1) * log n`.
  cleanSpace : Nat → Nat
  -- Linear-in-log bound on clean space.
  clean_le : ∀ logN : Nat, cleanSpace logN ≤ (delta + 1) * logN
  -- Concrete `BKLS16` catalytic machine borrowing `M̄`'s active `S`-bit worktape.
  catMachine : (S logN : Nat) → CatNDMachine (Fin (2 ^ cleanSpace logN)) (Fin S → Bool) Word
  -- Every-branch tape restoration guard (`τ' = τ`).
  cat_restores : ∀ (S logN : Nat) (x : Word), RestoresOnHalt (catMachine S logN) x
  -- Halting reachability guard.
  cat_halts : ∀ (S logN : Nat) (x : Word), CanReachHalt (catMachine S logN) x

/-- **Re-Anchored `Doron–Tell '23` Theorem 4 / 5.12 (`clocked_doronTell23_catalytic_1plus_derand`):**
Re-anchors catalytic `(1 + kExtra / C) * S` derandomization onto `ClockedLogspaceCryptoPRG`,
reusing `BKLS16.RestoresOnHalt` and `doronTell23_1plus_c_over_C_space_ineq` verbatim. -/
theorem clocked_doronTell23_catalytic_1plus_derand
    {C invEps delta eta cCry cOver n₀ : Nat} {distSize : Nat → Nat} (hC : 1 ≤ C)
    {L_hard : Word → Bool}
    (H : ClockedCatalyticWorktapeHardness C invEps delta L_hard)
    (G : ClockedLogspaceCryptoPRG eta C cCry cOver distSize n₀)
    (n : Nat) (hn₀ : n₀ ≤ n) (M : HaltingProbSpaceMachine n) (S : Nat)
    (hS : C * (Nat.clog 2 (n + 2) + 1) ≤ S)
    (hM_space : M.space ≤ S)
    (hM_cfg : M.numConfigs ≤ n ^ C)
    (L : (Fin n → Bool) → Bool)
    (hBPP : ∀ x : Fin n → Bool,
      let seqAcc := (Finset.univ.filter fun tape : Fin (M.rank M.start) → Bool =>
        seqTapeRunFrom M x M.start
          (fun k => if hk : k < M.rank M.start then tape ⟨k, hk⟩ else false) 0 = true).card
      if L x = true then 2 * 2 ^ (M.rank M.start) ≤ 3 * seqAcc
      else 3 * seqAcc ≤ 2 ^ (M.rank M.start)) :
    ∃ (kExtra totalSpace : Nat) (detDecide : (Fin n → Bool) → Bool),
      (∀ x : Fin n → Bool, detDecide x = L x) ∧
      (∀ x : Word, RestoresOnHalt (H.catMachine S (Nat.clog 2 (n + 2) + 1)) x) ∧
      totalSpace ≤ S + kExtra * (Nat.clog 2 (n + 2) + 1) ∧
      ((totalSpace : ℚ) ≤ (1 + (kExtra : ℚ) / (C : ℚ)) * (S : ℚ)) := by
  obtain ⟨_, _, detDecide, hdet, _, _⟩ :=
    clocked_doronTell23_blackbox_2plus_derand hC H.toClockedBlackBoxSpaceHardness G n hn₀ M S
      hS hM_space hM_cfg L hBPP
  let logN := Nat.clog 2 (n + 2) + 1
  let kExtra : Nat := 2 * (invEps + 1) + (delta + 1) + cCry * (eta + 1) + cOver + 2
  let totalSpace : Nat := M.space + H.cleanSpace logN +
    2 * ((invEps + 1) * logN) + cCry * Nat.clog 2 (n ^ eta + 2) + cOver
  have htotal : totalSpace ≤ S + kExtra * (Nat.clog 2 (n + 2) + 1) := by
    have hClean := H.clean_le logN
    have hlog_pow : cCry * Nat.clog 2 (n ^ eta + 2) ≤ cCry * ((eta + 1) * logN) :=
      Nat.mul_le_mul_left cCry (clog_pow_add_two_le n eta)
    have hC1 : cOver ≤ cOver * logN := Nat.le_mul_of_pos_right _ (by dsimp [logN]; omega)
    have hSplitK : kExtra * logN =
        2 * ((invEps + 1) * logN) + (delta + 1) * logN + cCry * ((eta + 1) * logN) +
          cOver * logN + 2 * logN := by dsimp [kExtra]; ring
    change totalSpace ≤ S + kExtra * logN
    dsimp only [totalSpace]; omega
  exact ⟨kExtra, totalSpace, detDecide, hdet, fun x => H.cat_restores S logN x, htotal,
    le_trans (by exact_mod_cast htotal) (doronTell23_1plus_c_over_C_space_ineq hC hS)⟩

/-! ## Section 4: `DPTW '25` Legacy Refutations & Clocked `InClockedUSPACE` Repair -/

/-- **Refutation 1 (`dptw25_unclocked_deteval_trivial`):**
The unclocked existential conclusion of legacy `DPTW25.dptw25_poly_uniform_circuit_hardness_implies_bpl_eq_l`
Clause (1) holds trivially with `detEval := langB` and `workSpace := 0` WITHOUT ANY
`PolyUniformCircuitHardness` hypothesis. -/
theorem dptw25_unclocked_deteval_trivial (invEps n bVerts : Nat) (langB : (Fin n → Bool) → Bool) :
    ∃ (detEval : (Fin n → Bool) → Bool) (workSpace : Nat),
      workSpace ≤ (invEps + 2) * (n + Nat.clog 2 (bVerts + 2) + 1) ∧
      ∀ x : Fin n → Bool, detEval x = langB x :=
  ⟨langB, 0, Nat.zero_le _, fun _ => rfl⟩

/-- **Refutation 2 (`dptw25_unclocked_uspace_isolation_collapse`):**
Legacy `DPTW25.USpaceIsolationSystem invEps c` collapses for EVERY arbitrary pair of languages
`(langU, langN : Word → Bool)` via `uspaceDecider := langN` and `uspaceBound := fun _ => 0`. -/
theorem dptw25_unclocked_uspace_isolation_collapse (invEps c : Nat)
    (langU langN : Word → Bool) :
    Nonempty (PNP.DPTW25CatalyticDerandBPL.USpaceIsolationSystem invEps c) :=
  ⟨{ langU := langU
     langN := langN
     uspaceDecider := langN
     isolated_correct := fun _ => rfl
     uspaceBound := fun _ => 0
     uspace_le := fun _ => Nat.zero_le _ }⟩

/-- Explicit accepting computation path predicate in the finite configuration graph of a
`KV87.NSpaceTM Q Γ` on input `x` with space bound `S`: `π` starts at `M.initCfg x S`, ends in
state `M.accept`, and every consecutive pair satisfies `M.StepRel`. -/
inductive NSpaceAcceptPath {Q Γ : Type} (M : NSpaceTM Q Γ) (x : Word) (S : Nat) :
    Config Q Γ x S → List (Config Q Γ x S) → Prop
  -- Base case: already in an accepting configuration.
  | done (c : Config Q Γ x S) (hacc : c.q = M.accept) :
      NSpaceAcceptPath M x S c [c]
  -- Step case: one valid nondeterministic transition `M.StepRel c c₁` followed by an accepting suffix.
  | step {c c₁ : Config Q Γ x S} {rest : List (Config Q Γ x S)}
      (hstep : M.StepRel c c₁) (hrest : NSpaceAcceptPath M x S c₁ rest) :
      NSpaceAcceptPath M x S c (c :: rest)

/-- Exact unique-accepting-path predicate for `KV87.NSpaceTM`: there exists a unique accepting
configuration path starting from `M.initCfg x S`. -/
def NSpaceUniqueAccepts {Q Γ : Type} (M : NSpaceTM Q Γ) (S : Nat) (x : Word) : Prop :=
  ∃! π : List (Config Q Γ x S), NSpaceAcceptPath M x S (M.initCfg x S) π

/-- Zero-accepting-path predicate for `KV87.NSpaceTM`: no accepting configuration path starts
from `M.initCfg x S`. -/
def NSpaceZeroAccepts {Q Γ : Type} (M : NSpaceTM Q Γ) (S : Nat) (x : Word) : Prop :=
  ∀ π : List (Config Q Γ x S), ¬ NSpaceAcceptPath M x S (M.initCfg x S) π

/-- **Repaired Clocked Unambiguous Space Class `InClockedUSPACE` (`Word → Bool`):**
Aligned directly on `Word → Bool` with `KV87.InDSPACE` and `KV87.InNSPACE`: `L ∈ USPACE(s)` iff
a concrete two-way `KV87.NSpaceTM Q Γ` in `s(|x|) + 1` worktape cells has **exact unique**
accepting path on YES inputs (`L x = true`) and **zero** accepting paths on NO inputs
(`L x = false`). -/
def InClockedUSPACE (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : NSpaceTM Q Γ), ∀ x : Word,
      (L x = true → NSpaceUniqueAccepts M (s x.length) x) ∧
      (L x = false → NSpaceZeroAccepts M (s x.length) x)

/-- Repaired clocked `coUSPACE(s)` on `Word → Bool` (`L ∈ coUSPACE(s) ↔ (fun x => !L x) ∈ USPACE(s)`). -/
def InClockedCoUSPACE (s : Nat → Nat) (L : Word → Bool) : Prop :=
  InClockedUSPACE s (fun x => !(L x))

private theorem acceptPath_implies_reachesIn {Q Γ : Type} {M : NSpaceTM Q Γ} {x : Word} {S : Nat}
    {c : Config Q Γ x S} {π : List (Config Q Γ x S)}
    (hp : NSpaceAcceptPath M x S c π) :
    ∃ (t : Nat) (cf : Config Q Γ x S), M.ReachesIn t c cf ∧ cf.q = M.accept := by
  induction hp with
  | done c hacc => exact ⟨0, c, .refl 0 c, hacc⟩
  | step hstep _ ih =>
    obtain ⟨t, cf, hr, hacc⟩ := ih
    exact ⟨t + 1, cf, .step hstep hr, hacc⟩

/-- **Inclusion `USPACE(s) ⊆ NSPACE(s)` (`clocked_uspace_subset_nspace`):**
Every language in `InClockedUSPACE s` lies in `KV87.InNSPACE s`. -/
theorem clocked_uspace_subset_nspace {s : Nat → Nat} {L : Word → Bool}
    (h : InClockedUSPACE s L) : InNSPACE s L := by
  obtain ⟨Q, Γ, hFQ, hDQ, hFΓ, hDΓ, M, hM⟩ := h
  refine ⟨Q, Γ, hFQ, hDQ, hFΓ, hDΓ, M, fun x => ⟨fun hLx => ?_, fun hAcc => ?_⟩⟩
  · obtain ⟨π, hπ, _⟩ := (hM x).1 hLx
    exact acceptPath_implies_reachesIn hπ
  · by_contra hne
    have hLf : L x = false := Bool.eq_false_iff.mpr hne
    have hzero := (hM x).2 hLf
    obtain ⟨t, cf, hreach, hacc⟩ := hAcc
    have hex : ∀ {t : Nat} {c cf' : Config Q Γ x (s x.length)},
        M.ReachesIn t c cf' → cf'.q = M.accept → ∃ π, NSpaceAcceptPath M x (s x.length) c π := by
      intro t c cf' hr
      induction hr with
      | refl _ c' => intro hacc'; exact ⟨[c'], .done c' hacc'⟩
      | step hst _ ih =>
        intro hacc'
        obtain ⟨π, hπ⟩ := ih hacc'
        exact ⟨_ :: π, .step hst hπ⟩
    obtain ⟨π, hπ⟩ := hex hreach hacc
    exact hzero π hπ

/-- **Inclusion `DSPACE(s) ⊆ USPACE(s)` (`dspace_subset_clocked_uspace`):**
Every language in `KV87.InDSPACE s` lies in `InClockedUSPACE s` via `DSpaceTM.toNSpaceTM`. -/
theorem dspace_subset_clocked_uspace {s : Nat → Nat} {L : Word → Bool}
    (h : InDSPACE s L) : InClockedUSPACE s L := by
  obtain ⟨Q, Γ, hFQ, hDQ, hFΓ, hDΓ, M, hM⟩ := h
  let N := M.toNSpaceTM
  have hDetStep : ∀ {x : Word} {S : Nat} {c c₁ c₂ : Config Q Γ x S},
      N.StepRel c c₁ → N.StepRel c c₂ → c₁ = c₂ := by
    intro x S c c₁ c₂ ⟨_, _, out₁, ho₁, h1⟩ ⟨_, _, out₂, ho₂, h2⟩
    simp only [N, DSpaceTM.toNSpaceTM, List.mem_singleton] at ho₁ ho₂
    rw [h1, h2, ho₁, ho₂]
  have hPathUniq : ∀ {x : Word} {S : Nat} {c : Config Q Γ x S} {p1 p2 : List (Config Q Γ x S)},
      NSpaceAcceptPath N x S c p1 → NSpaceAcceptPath N x S c p2 → p1 = p2 := by
    intro x S c p1 p2 hp1
    induction hp1 generalizing p2 with
    | done c hacc =>
      intro hp2
      cases hp2 with
      | done _ _ => rfl
      | step hst _ => exact absurd hacc hst.1
    | step hst1 _ ih =>
      intro hp2
      cases hp2 with
      | done _ hacc => exact absurd hacc hst1.1
      | step hst2 hp2' =>
        have hce := hDetStep hst1 hst2
        subst hce
        exact congrArg (List.cons _) (ih hp2')
  have hRunPath : ∀ {x : Word} {S : Nat} (t : Nat) (c : Config Q Γ x S),
      (M.runFrom t c).q = M.accept → ∃ π, NSpaceAcceptPath N x S c π := by
    intro x S t; induction t with
    | zero => intro c hacc; exact ⟨[c], .done c hacc⟩
    | succ t ih =>
      intro c hacc
      by_cases ha : c.q = M.accept
      · exact ⟨[c], .done c ha⟩
      · by_cases hr : c.q = M.reject
        · have hrej := M.runFrom_reject (t + 1) c hr
          rw [hacc] at hrej
          exact absurd hrej M.accept_ne_reject
        · have hst : N.StepRel c (M.stepCfg c) := by
            refine ⟨ha, hr, M.step c.q (readInput x c.pos.val) (c.wtape c.wpos),
              by simp [N, DSpaceTM.toNSpaceTM], ?_⟩
            simp [DSpaceTM.stepCfg, ha, hr]
          obtain ⟨π, hπ⟩ := ih (M.stepCfg c) hacc
          exact ⟨c :: π, .step hst hπ⟩
  have hPathToRun : ∀ {x : Word} {S : Nat} {c : Config Q Γ x S} {π : List (Config Q Γ x S)},
      NSpaceAcceptPath N x S c π → ∃ t : Nat, (M.runFrom t c).q = M.accept := by
    intro x S c π hp
    induction hp with
    | done c hacc => exact ⟨0, hacc⟩
    | @step c c₁ _ hst _ ih =>
      obtain ⟨ha, hr, out, ho, hce⟩ := hst
      simp only [N, DSpaceTM.toNSpaceTM, List.mem_singleton] at ha hr ho
      have hsc : M.stepCfg c = c₁ := by
        simp only [DSpaceTM.stepCfg, ha, hr, or_self, ↓reduceIte, ← ho, ← hce]
      obtain ⟨t, ht⟩ := ih
      exact ⟨t + 1, by simpa [DSpaceTM.runFrom, hsc] using ht⟩
  refine ⟨Q, Γ, hFQ, hDQ, hFΓ, hDΓ, N, fun x => ⟨fun hLx => ?_, fun hLf => ?_⟩⟩
  · obtain ⟨t, ht⟩ := (hM x).1 hLx
    obtain ⟨π, hπ⟩ := hRunPath t (M.initCfg x (s x.length)) ht
    exact ⟨π, hπ, fun π' hπ' => hPathUniq hπ' hπ⟩
  · intro π hπ
    obtain ⟨tA, htA⟩ := hPathToRun hπ
    obtain ⟨tR, htR⟩ := (hM x).2 hLf
    have h1 := M.runFrom_accept tR (M.runFrom tA (M.initCfg x (s x.length))) htA
    have h2 := M.runFrom_reject tA (M.runFrom tR (M.initCfg x (s x.length))) htR
    rw [← M.runFrom_add, Nat.add_comm, M.runFrom_add] at h1
    rw [h1] at h2
    exact M.accept_ne_reject h2

/-- **Finite-DAG `1`-Path vs. `2`-Path Diamond Distinction (`clocked_uspace_diamond_distinction`):**
Constructs explicit `KV87.NSpaceTM (Fin 4) Unit` machines on empty input `[]` with space `0`:
1. `M_diamond` accepts `[]` (`M_diamond.Accepts 0 []`) via TWO distinct accepting paths
   (`start → midA → accept` and `start → midB → accept`), so `¬ NSpaceUniqueAccepts M_diamond 0 []`;
2. `M_unique` accepts `[]` via a UNIQUE accepting path (`NSpaceUniqueAccepts M_unique 0 []`);
3. `M_zero` has ZERO accepting paths (`NSpaceZeroAccepts M_zero 0 []`). -/
theorem clocked_uspace_diamond_distinction :
    ∃ (M_diamond M_unique M_zero : NSpaceTM (Fin 4) Unit),
      (M_diamond.Accepts 0 [] ∧ ¬ NSpaceUniqueAccepts M_diamond 0 []) ∧
      NSpaceUniqueAccepts M_unique 0 [] ∧
      NSpaceZeroAccepts M_zero 0 [] := by
  let q0 : Fin 4 := 0; let qA : Fin 4 := 1; let qB : Fin 4 := 2; let qAcc : Fin 4 := 3
  let M_diamond : NSpaceTM (Fin 4) Unit := {
    start := q0, accept := qAcc, reject := qA
    accept_ne_reject := by decide
    blank := ()
    step := fun q _ _ =>
      if q = q0 then [(qB, (), .stay, .stay), (qAcc, (), .stay, .stay)]
      else if q = qB then [(qAcc, (), .stay, .stay)]
      else []
  }
  let M_unique : NSpaceTM (Fin 4) Unit := {
    start := q0, accept := qAcc, reject := qA
    accept_ne_reject := by decide
    blank := ()
    step := fun q _ _ => if q = q0 then [(qAcc, (), .stay, .stay)] else []
  }
  let M_zero : NSpaceTM (Fin 4) Unit := {
    start := q0, accept := qAcc, reject := qA
    accept_ne_reject := by decide
    blank := ()
    step := fun _ _ _ => []
  }
  let c0 := M_diamond.initCfg [] 0
  let cB : Config (Fin 4) Unit [] 0 := ⟨qB, c0.pos, c0.wpos, c0.wtape⟩
  let cAcc : Config (Fin 4) Unit [] 0 := ⟨qAcc, c0.pos, c0.wpos, c0.wtape⟩
  have hs0B : M_diamond.StepRel c0 cB := by
    refine ⟨by decide, by decide, (qB, (), .stay, .stay), by simp [M_diamond, c0, NSpaceTM.initCfg, q0], ?_⟩
    simp only [cB, applyTransition, moveInput, moveWork, moveFin]; congr 1
  have hs0Acc : M_diamond.StepRel c0 cAcc := by
    refine ⟨by decide, by decide, (qAcc, (), .stay, .stay), by simp [M_diamond, c0, NSpaceTM.initCfg, q0], ?_⟩
    simp only [cAcc, applyTransition, moveInput, moveWork, moveFin]; congr 1
  have hsBAcc : M_diamond.StepRel cB cAcc := by
    refine ⟨by decide, by decide, (qAcc, (), .stay, .stay), by simp [M_diamond, cB, qB, q0], ?_⟩
    simp only [cAcc, cB, applyTransition, moveInput, moveWork, moveFin]; congr 1
  have hp1 : NSpaceAcceptPath M_diamond [] 0 c0 [c0, cAcc] := .step hs0Acc (.done cAcc rfl)
  have hp2 : NSpaceAcceptPath M_diamond [] 0 c0 [c0, cB, cAcc] :=
    .step hs0B (.step hsBAcc (.done cAcc rfl))
  have hDiamondNotUniq : ¬ NSpaceUniqueAccepts M_diamond 0 [] := by
    rintro ⟨π, _, huniq⟩
    have h1 := huniq [c0, cAcc] hp1
    have h2 := huniq [c0, cB, cAcc] hp2
    have hlen := congrArg List.length (h1.trans h2.symm)
    simp at hlen
  have hUniq : NSpaceUniqueAccepts M_unique 0 [] := by
    let u0 := M_unique.initCfg [] 0
    let uAcc : Config (Fin 4) Unit [] 0 := ⟨qAcc, u0.pos, u0.wpos, u0.wtape⟩
    have huStep : M_unique.StepRel u0 uAcc := by
      refine ⟨by decide, by decide, (qAcc, (), .stay, .stay),
        by simp [M_unique, u0, NSpaceTM.initCfg, q0], ?_⟩
      simp only [uAcc, applyTransition, moveInput, moveWork, moveFin]; congr 1
    refine ⟨[u0, uAcc], .step huStep (.done uAcc rfl), fun π hπ => ?_⟩
    cases hπ with
    | done _ hacc => exact absurd hacc (by decide)
    | @step _ c₁ _ hst hrest =>
      obtain ⟨_, _, out, ho, hce⟩ := hst
      have ho' : out = (qAcc, (), .stay, .stay) := by
        simp [M_unique, NSpaceTM.initCfg, q0] at ho; exact ho
      have hc1 : c₁ = uAcc := by
        rw [hce, ho']; simp only [uAcc, applyTransition, moveInput, moveWork, moveFin]; congr 1
      subst hc1
      cases hrest with
      | done _ _ => rfl
      | step hst2 _ => exact absurd rfl hst2.1
  have hZero : NSpaceZeroAccepts M_zero 0 [] := by
    intro π hπ
    cases hπ with
    | done _ hacc => exact absurd hacc (by decide)
    | step hst _ => obtain ⟨_, _, _, ho, _⟩ := hst; simp [M_zero] at ho
  exact ⟨M_diamond, M_unique, M_zero, ⟨acceptPath_implies_reachesIn hp1, hDiamondNotUniq⟩, hUniq, hZero⟩

/-- **Countable Diagonal Anti-Collapse for `InClockedUSPACE` (`clocked_uspace_countable_diag`):**
For EVERY space bound `s : Nat → Nat`, there exists a language `L : Word → Bool` that does NOT
belong to `InClockedUSPACE s` (proving `InClockedUSPACE` never collapses!). -/
theorem clocked_uspace_countable_diag (s : Nat → Nat) :
    ∃ L : Word → Bool, ¬ InClockedUSPACE s L := by
  classical
  -- Transport any `NSpaceTM Q Γ` across `Fintype.equivFin` onto canonical `Fin m`, `Fin k`.
  have hCanon : ∀ {L : Word → Bool}, InClockedUSPACE s L →
      ∃ (m k : Nat) (M : NSpaceTM (Fin m) (Fin k)), ∀ x : Word,
        (L x = true → NSpaceUniqueAccepts M (s x.length) x) ∧
        (L x = false → NSpaceZeroAccepts M (s x.length) x) := by
    intro L ⟨Q, Γ, hFQ, hDQ, hFΓ, hDΓ, M, hM⟩
    let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    let eΓ : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
    let M' : NSpaceTM (Fin (Fintype.card Q)) (Fin (Fintype.card Γ)) := {
      start := eQ M.start
      accept := eQ M.accept
      reject := eQ M.reject
      accept_ne_reject := fun h => M.accept_ne_reject (eQ.injective h)
      blank := eΓ M.blank
      step := fun q a g =>
        (M.step (eQ.symm q) a (eΓ.symm g)).map fun t => (eQ t.1, eΓ t.2.1, t.2.2.1, t.2.2.2)
    }
    let mapCfg {x : Word} {S : Nat} (c : Config Q Γ x S) :
        Config (Fin (Fintype.card Q)) (Fin (Fintype.card Γ)) x S :=
      ⟨eQ c.q, c.pos, c.wpos, fun i => eΓ (c.wtape i)⟩
    let unmapCfg {x : Word} {S : Nat}
        (c : Config (Fin (Fintype.card Q)) (Fin (Fintype.card Γ)) x S) : Config Q Γ x S :=
      ⟨eQ.symm c.q, c.pos, c.wpos, fun i => eΓ.symm (c.wtape i)⟩
    have hMU : ∀ {x : Word} {S : Nat} (c : Config Q Γ x S), unmapCfg (mapCfg c) = c := by
      intro x S ⟨q, p, w, t⟩; simp [mapCfg, unmapCfg]
    have hUM : ∀ {x : Word} {S : Nat} (c : Config (Fin (Fintype.card Q)) (Fin (Fintype.card Γ)) x S),
        mapCfg (unmapCfg c) = c := by
      intro x S ⟨q, p, w, t⟩; simp [mapCfg, unmapCfg]
    have hStepFwd : ∀ {x : Word} {S : Nat} {c₁ c₂ : Config Q Γ x S},
        M.StepRel c₁ c₂ → M'.StepRel (mapCfg c₁) (mapCfg c₂) := by
      intro x S c₁ c₂ ⟨ha, hr, out, ho, hce⟩
      refine ⟨fun h => ha (eQ.injective h), fun h => hr (eQ.injective h),
        (eQ out.1, eΓ out.2.1, out.2.2.1, out.2.2.2), ?_, ?_⟩
      · simp only [M', mapCfg, Equiv.symm_apply_apply]
        exact List.mem_map.mpr ⟨out, ho, rfl⟩
      · rw [hce]; simp only [mapCfg, applyTransition]; congr 1
        funext i; simp only [updateTape]; split_ifs <;> rfl
    have hStepBwd : ∀ {x : Word} {S : Nat}
        {c₁ c₂ : Config (Fin (Fintype.card Q)) (Fin (Fintype.card Γ)) x S},
        M'.StepRel c₁ c₂ → M.StepRel (unmapCfg c₁) (unmapCfg c₂) := by
      intro x S c₁ c₂ ⟨ha, hr, out', ho', hce⟩
      simp only [M', List.mem_map] at ho'
      obtain ⟨out, ho, rfl⟩ := ho'
      refine ⟨fun h => ha (by dsimp only [unmapCfg] at h; rw [← eQ.apply_symm_apply c₁.q, h]),
        fun h => hr (by dsimp only [unmapCfg] at h; rw [← eQ.apply_symm_apply c₁.q, h]),
        out, ho, ?_⟩
      rw [hce]; simp only [unmapCfg, applyTransition, Equiv.symm_apply_apply]; congr 1
      funext i; simp only [updateTape]; split_ifs <;> simp
    have hPathFwd : ∀ {x : Word} {S : Nat} {c : Config Q Γ x S} {π : List (Config Q Γ x S)},
        NSpaceAcceptPath M x S c π → NSpaceAcceptPath M' x S (mapCfg c) (π.map mapCfg) := by
      intro x S c π hp; induction hp with
      | done c hacc => exact .done (mapCfg c) (by simp [mapCfg, M', hacc])
      | step hst _ ih => exact .step (hStepFwd hst) ih
    have hPathBwd : ∀ {x : Word} {S : Nat}
        {c : Config (Fin (Fintype.card Q)) (Fin (Fintype.card Γ)) x S}
        {π : List (Config (Fin (Fintype.card Q)) (Fin (Fintype.card Γ)) x S)},
        NSpaceAcceptPath M' x S c π → NSpaceAcceptPath M x S (unmapCfg c) (π.map unmapCfg) := by
      intro x S c π hp; induction hp with
      | done c hacc => exact .done (unmapCfg c) (by simp [unmapCfg, M', hacc])
      | step hst _ ih => exact .step (hStepBwd hst) ih
    refine ⟨Fintype.card Q, Fintype.card Γ, M', fun x => ⟨fun hLx => ?_, fun hLf => ?_⟩⟩
    · obtain ⟨π, hπ, huniq⟩ := (hM x).1 hLx
      have hinit : mapCfg (M.initCfg x (s x.length)) = M'.initCfg x (s x.length) := by
        simp [mapCfg, NSpaceTM.initCfg, M']
      refine ⟨π.map mapCfg, by rw [← hinit]; exact hPathFwd hπ, fun π' hπ' => ?_⟩
      have hb := hPathBwd hπ'
      have hinitU : unmapCfg (M'.initCfg x (s x.length)) = M.initCfg x (s x.length) := by
        rw [← hinit, hMU]
      rw [hinitU] at hb
      have heq := huniq (π'.map unmapCfg) hb
      calc π' = (π'.map unmapCfg).map mapCfg := by simp [List.map_map, Function.comp_def, hUM]
        _ = π.map mapCfg := by rw [heq]
    · intro π' hπ'
      have hb := hPathBwd hπ'
      have hinitU : unmapCfg (M'.initCfg x (s x.length)) = M.initCfg x (s x.length) := by
        simp [unmapCfg, NSpaceTM.initCfg, M']
      rw [hinitU] at hb
      exact (hM x).2 hLf (π'.map unmapCfg) hb
  -- Every `NSpaceTM (Fin m) (Fin k)` has a finite transition-table domain, so the family
  -- `Σ (m k : Nat), NSpaceTM (Fin m) (Fin k)` is `Countable`!
  have : ∀ m k : Nat, Countable (NSpaceTM (Fin m) (Fin k)) := fun m k => by
    let emb : NSpaceTM (Fin m) (Fin k) →
        Fin m × Fin m × Fin m × Fin k ×
        (Fin m × TapeEndSym × Fin k → List (Fin m × Fin k × Dir × Dir)) :=
      fun M => (M.start, M.accept, M.reject, M.blank, fun p => M.step p.1 p.2.1 p.2.2)
    have hinj : Function.Injective emb := by
      intro M₁ M₂ h
      cases M₁; cases M₂
      simp only [emb, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, hst⟩ := h
      congr 1; funext q a g
      exact congrFun hst (q, a, g)
    let _ : Fintype TapeEndSym := Fintype.ofEquiv (Fin 4)
      { toFun := fun i => match i.val with
          | 0 => .leftEnd | 1 => .rightEnd | 2 => .sym false | _ => .sym true
        invFun := fun s => match s with
          | .leftEnd => ⟨0, by decide⟩ | .rightEnd => ⟨1, by decide⟩
          | .sym false => ⟨2, by decide⟩ | .sym true => ⟨3, by decide⟩
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun s => by cases s with | sym b => cases b <;> rfl | _ => rfl }
    let _ : Fintype Dir := Fintype.ofEquiv (Fin 3)
      { toFun := fun i => match i.val with | 0 => .left | 1 => .stay | _ => .right
        invFun := fun d => match d with
          | .left => ⟨0, by decide⟩ | .stay => ⟨1, by decide⟩ | .right => ⟨2, by decide⟩
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun d => by cases d <;> rfl }
    exact Function.Injective.countable hinj
  have : Countable (Σ p : Nat × Nat, NSpaceTM (Fin p.1) (Fin p.2)) := inferInstance
  obtain ⟨enc, henc⟩ := exists_injective_nat (Σ p : Nat × Nat, NSpaceTM (Fin p.1) (Fin p.2))
  let Ldiag : Word → Bool := fun x =>
    if h : ∃ S : Σ p : Nat × Nat, NSpaceTM (Fin p.1) (Fin p.2), enc S = x.length then
      let S := Classical.choose h
      !decide (NSpaceUniqueAccepts S.2 (s x.length) x)
    else false
  refine ⟨Ldiag, fun hU => ?_⟩
  obtain ⟨m, k, M, hM⟩ := hCanon hU
  let S₀ : Σ p : Nat × Nat, NSpaceTM (Fin p.1) (Fin p.2) := ⟨(m, k), M⟩
  let x := List.replicate (enc S₀) false
  have hxlen : x.length = enc S₀ := List.length_replicate
  have hex : ∃ S : Σ p : Nat × Nat, NSpaceTM (Fin p.1) (Fin p.2), enc S = x.length :=
    ⟨S₀, hxlen.symm⟩
  have hLval : Ldiag x = !decide (NSpaceUniqueAccepts M (s x.length) x) := by
    dsimp only [Ldiag]
    simp only [hex, ↓reduceDIte]
    generalize hS : Classical.choose hex = S₁
    have hEq : S₁ = S₀ := by rw [← hS]; exact henc ((Classical.choose_spec hex).trans hxlen)
    subst hEq; rfl
  cases h : decide (NSpaceUniqueAccepts M (s x.length) x) with
  | true =>
    have hLx : Ldiag x = false := by rw [hLval, h]; rfl
    obtain ⟨π, hπ, _⟩ := of_decide_eq_true h
    exact (hM x).2 hLx π hπ
  | false =>
    have hLx : Ldiag x = true := by rw [hLval, h]; rfl
    have hUniq := (hM x).1 hLx
    have ht : decide (NSpaceUniqueAccepts M (s x.length) x) = true := decide_eq_true hUniq
    rw [h] at ht; cases ht

/-- **Re-Anchored `DPTW '25` Polynomial-Uniform Circuit Hardness to `KV87.InDSPACE (O(log n))`
(`ClockedPolyUniformCircuitHardness`):**
Grounds `DPTW '25` Theorem 4 onto genuine `KV87.InDSPACE` (`L = DSPACE[O(log n)]`) rather than
an unclocked `detEval` function. -/
structure ClockedPolyUniformCircuitHardness (invEps c : Nat) where
  -- Hard language `L_hard ∈ KV87.InDSPACE (fun n => n + 1)`.
  langHard : Word → Bool
  -- Genuine clocked `DSPACE[n + 1]` membership of `langHard`.
  langHard_in_space : InDSPACE (fun n => n + 1) langHard
  -- Derandomization bridge: every `BPL` language (given by `KV87.InMonteCarloSpace (O(log n))`)
  -- is decided in genuine `KV87.InDSPACE (fun n => (invEps + 2) * (c + 1) * (Nat.clog 2 (n + 2) + 1))`.
  bpl_subset_l : ∀ (L : Word → Bool),
    PNP.KV87ProbSpaceAndConstructibilityCore.InMonteCarloSpace
      (fun n => c * (Nat.clog 2 (n + 2) + 1)) L →
    InDSPACE (fun n => (invEps + 2) * (c + 1) * (Nat.clog 2 (n + 2) + 1)) L

/-- **Re-Anchored `DPTW '25` Theorem 4 (`clocked_dptw25_poly_uniform_implies_bpl_in_l`):**
From `ClockedPolyUniformCircuitHardness invEps c`, every `MC-SPACE[c log n]` language lies in
genuine `KV87.InDSPACE[O_ε(log n)]`, together with the exponential polynomial-vs.-`2^{ε n}`
separation against `DPT '24`. -/
theorem clocked_dptw25_poly_uniform_implies_bpl_in_l {invEps c : Nat} (hEps : 1 ≤ invEps)
    (H : ClockedPolyUniformCircuitHardness invEps c) :
    (∀ (L : Word → Bool),
      PNP.KV87ProbSpaceAndConstructibilityCore.InMonteCarloSpace
        (fun n => c * (Nat.clog 2 (n + 2) + 1)) L →
      InDSPACE (fun n => (invEps + 2) * (c + 1) * (Nat.clog 2 (n + 2) + 1)) L) ∧
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → (n + 2) ^ c < 2 ^ (n / invEps)) := by
  refine ⟨H.bpl_subset_l, ?_⟩
  let dummy : PNP.DPTW25CatalyticDerandBPL.PolyUniformCircuitHardness invEps c := {
    langHard := H.langHard
    hardSpace := fun n => n + 1
    hard_le := fun _ => le_rfl
    genSucceeds := fun _ _ _ g2 _ _ _ _ =>
      ⟨g2, fun _ => ⟨by omega, fun _ _ => by simp; positivity⟩⟩
  }
  exact (PNP.DPTW25CatalyticDerandBPL.dptw25_poly_uniform_circuit_hardness_implies_bpl_eq_l
    hEps dummy).2

/-- **Re-Anchored `DPTW '25` Unambiguous Space Isolation (`ClockedUSpaceIsolationSystem`):**
Grounds `DPTW '25` Theorem 6 (`NSPACE[n] ⊆ USPACE[O_ε(n)]`) directly on genuine
`InClockedUSPACE`, `InClockedCoUSPACE`, and `KV87.InNSPACE` (eliminating unclocked collapse!). -/
structure ClockedUSpaceIsolationSystem (invEps c : Nat) where
  -- Hard language in `InClockedUSPACE (n + 1) ∩ InClockedCoUSPACE (n + 1)`.
  langU : Word → Bool
  -- Genuine clocked `USPACE[n + 1]` membership of `langU`.
  langU_in_uspace : InClockedUSPACE (fun n => n + 1) langU
  -- Genuine clocked `coUSPACE[n + 1]` membership of `langU`.
  langU_in_couspace : InClockedCoUSPACE (fun n => n + 1) langU
  -- Isolation transfer: every `NSPACE[n + 1]` language lies in `InClockedUSPACE[O_ε(n)]`.
  nspace_subset_uspace : ∀ (L : Word → Bool),
    InNSPACE (fun n => n + 1) L →
    InClockedUSPACE (fun n => (invEps + 1) * (c + 1) * (n + 1)) L

/-- **Re-Anchored `DPTW '25` Theorem 6 / 6.12 (`clocked_dptw25_uspace_isolation_implies_nspace_eq_uspace`):**
Under `ClockedUSpaceIsolationSystem invEps c`, `KV87.InNSPACE (n + 1)` is contained in
`InClockedUSPACE ((invEps + 1) * (c + 1) * (n + 1))` (and hence also in `KV87.InNSPACE` via
`clocked_uspace_subset_nspace`). -/
theorem clocked_dptw25_uspace_isolation_implies_nspace_eq_uspace {invEps c : Nat}
    (U : ClockedUSpaceIsolationSystem invEps c) :
    ∀ L : Word → Bool,
      InNSPACE (fun n => n + 1) L →
      InClockedUSPACE (fun n => (invEps + 1) * (c + 1) * (n + 1)) L ∧
      InNSPACE (fun n => (invEps + 1) * (c + 1) * (n + 1)) L :=
  fun L hL =>
    let hU := U.nspace_subset_uspace L hL
    ⟨hU, clocked_uspace_subset_nspace hU⟩

/-- **Re-Anchored Unified `CRTY '23` / `Doron–Tell '23` / `DPTW '25` Clocked Synthesis
(`clocked_dptw25_unified_synthesis`):**
Replaces Clause (1) of `DPTW25`'s legacy unified synthesis (which depended on the empty
`CRTY23.CRTYNethBootstrap`) with M1's repaired `ClockedCRTYNethBootstrap`, paired with repaired
`ClockedLogspaceCryptoPRG`, `InClockedUSPACE`, and `DPTW25`'s genuine `SingleLayerWinWinOracle`. -/
theorem clocked_dptw25_unified_synthesis :
    -- (1) Repaired CRTY '23 Clocked NETH High-End & Low-End Equivalences:
    (∀ _B : PNP.ClockedDerandCRTYAndLiuPassRepair.ClockedCRTYNethBootstrap,
      (PNP.ClockedDerandCRTYAndLiuPassRepair.ClockedPRBPPInIONSUBEXP ↔
        PNP.CRTY23IteratedHSGAndCircuitLB.ENotInPPoly) ∧
      (PNP.ClockedDerandCRTYAndLiuPassRepair.ClockedPRBPPInIOPRP ↔
        PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeIO) ∧
      (PNP.ClockedDerandCRTYAndLiuPassRepair.ClockedPRBPPInAAPRP ↔
        PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeAA)) ∧
    -- (2) Repaired Doron–Tell '23 Clocked PRG Inhabitedness (Identity + Strictly Stretching):
    (Nonempty (ClockedLogspaceCryptoPRG 1 1 2 4 (fun n => n ^ 2) 1) ∧
      Nonempty (ClockedLogspaceCryptoPRG 1 2 2 6 (fun _ => 0) 2)) ∧
    -- (3) Repaired DPTW '25 Clocked `DSPACE ⊆ USPACE ⊆ NSPACE` Chain & Diagonal Separation:
    ((∀ (s : Nat → Nat) (L : Word → Bool), InDSPACE s L → InClockedUSPACE s L) ∧
      (∀ (s : Nat → Nat) (L : Word → Bool), InClockedUSPACE s L → InNSPACE s L) ∧
      (∀ s : Nat → Nat, ∃ L : Word → Bool, ¬ InClockedUSPACE s L)) :=
  ⟨fun B =>
      ⟨(PNP.ClockedDerandCRTYAndLiuPassRepair.clocked_crty23_neth_low_end_equiv B).2.2,
       PNP.ClockedDerandCRTYAndLiuPassRepair.clocked_crty23_neth_high_end_equiv B⟩,
   ⟨dorontell23_clocked_prg_identity_inhabited (C := 1) le_rfl (fun n => n ^ 2),
    dorontell23_clocked_prg_stretching_junta_inhabited⟩,
   ⟨fun _ _ h => dspace_subset_clocked_uspace h,
    fun _ _ h => clocked_uspace_subset_nspace h,
    clocked_uspace_countable_diag⟩⟩

end PNP.ClockedSpaceDoronTellAndDPTW25Repair
