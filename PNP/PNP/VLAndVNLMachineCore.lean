/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLVNLSecondOrderAxioms

/-!
# Concrete `O(log n)`-Space Machines (`L`, `NL`), Immerman–Szelepcsényi, & `NC²` DAG Circuits

This module defines concrete, finite-program `O(log n)`-space deterministic and nondeterministic
register/pointer machines together with fan-in-2 Boolean DAG circuits, and proves the classical
structural inclusions needed for Cook–Nguyen witnessing and characterization of `VL`, `VNL`, and
`VNC²`:

1. **Mixed-Radix Configuration Space (`Section 1`):**
   Bijective encoding of `(pc, regs)` into `[0, prog.length * B^r)` where `B = (n + 2)^k`, with
   initial all-zero configuration mapped to vertex `0` and single-input configuration `(0, i, 0, …)`
   mapped to vertex `i`.
2. **Deterministic `O(log n)`-Space Register Machines (`Section 2`):**
   Concrete instruction set `LSInstr` (`setConst`, `setLen`, `copy`, `inc`, `dec`, `add`, `mul`,
   `divMod`, `branchEq`, `branchLt`, `branchInput`, `halt`), `LSMachine`, `InL`,
   `LogSpaceWitnessable`, structured single-exit block combinators with frame isolation, and a
   deterministic `O(log n)`-space machine computing `evalPath`.
3. **Nondeterministic `O(log n)`-Space Register Machines (`Section 3`):**
   `NLInstr` (exact extension of `LSInstr` with `nondetBranch`), `NLMachine`, explicit finite
   configuration graph `nlStep`, reachability `GraphReachIn` / `NLReachIn`, constructive
   finite-pigeonhole cycle elimination (`nlReachIn_cycle_elim`), `InNL`, `NLWitnessable`,
   `inL_subset_inNL`, and paired `(M_pos, M_neg)` subroutine-inlining combinators.
4. **Immerman–Szelepcsényi Theorem (`Section 4`):**
   Explicit inductive-counting `NLMachine` over the `V`-vertex configuration graph proving
   `complementNL_correct` and `inNL_eq_coNL : ∀ L, InNL L ↔ InNL (fun x => !L x)`, together with
   paired `(evalConn, ¬evalConn)` machines. For an independent Lean 4 formalization of
   Immerman–Szelepcsényi in descriptive complexity (`FO + TC`), see
   `PierreSenellart/descriptive-complexity` (`ImmermanSzelepcsenyi.lean`).
5. **Fan-in-2 Boolean DAG Circuits (`Section 5`):**
   `NC2Gate` / `NC2Circuit` with explicit wire sharing, `O(log² n)` depth, and polynomial gate
   count (`InNC2Circuit`, `NC2Witnessable`), reusable Savitch repeated-squaring DAG combinators,
   and `inNL_subset_inNC2Circuit : ∀ L, InNL L → InNC2Circuit L`.

All definitions and proofs are constructive and choice-free (`[propext, Quot.sound]`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Arithmetic Bounds & Mixed-Radix Configuration Encoding -/
/-- Register modulus `B = (n + 2)^k` for an `O(log n)`-space machine on inputs of length `n`. -/
def lsRegBound (k n : Nat) : Nat := (n + 2) ^ k
/-- `lsRegBound k n` is always positive. -/
theorem lsRegBound_pos (k n : Nat) : 0 < lsRegBound k n := Nat.pow_pos (by omega)
/-- Whenever `1 ≤ k`, `n + 2 ≤ lsRegBound k n`. -/
theorem lsRegBound_ge_add_two {k : Nat} (hk : 1 ≤ k) (n : Nat) : n + 2 ≤ lsRegBound k n := by
  calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
    _ ≤ (n + 2) ^ k := Nat.pow_le_pow_right (by omega) hk
/-- Monotonicity of `lsRegBound` in the exponent `k`. -/
theorem lsRegBound_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) (n : Nat) : lsRegBound k₁ n ≤ lsRegBound k₂ n :=
  Nat.pow_le_pow_right (by omega) h
/-- Total configuration-space size `progLen * B^r`. -/
def lsConfigCount (progLen r k n : Nat) : Nat := progLen * (lsRegBound k n) ^ r
/-- Upper bound `a < 2 ^ (Nat.log2 a + 1)` for all `a : Nat`. -/
theorem lt_pow_succ_log2_cn (a : Nat) : a < 2 ^ (Nat.log2 a + 1) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
      rcases Decidable.em (a < 2) with h2 | h2
      · cases a with
        | zero => decide
        | succ a' =>
            have ha' : a' = 0 := by omega
            subst ha'; decide
      · rw [Nat.log2_def]; simp only [show 2 ≤ a by omega, ↓reduceIte]
        have := ih (a / 2) (by omega); rw [Nat.pow_succ]; omega
/-- Upper bound `Nat.log2 m ≤ k` whenever `m < 2 ^ k`. -/
theorem log2_le_of_lt_pow_cn : ∀ (k m : Nat), m < 2 ^ k → Nat.log2 m ≤ k
  | 0, m, hm => by
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0; rfl
  | k + 1, m, hm => by
      rcases Decidable.em (m < 2) with h2 | h2
      · cases m with
        | zero => exact Nat.zero_le _
        | succ m' =>
            have hm' : m' = 0 := by omega
            subst hm'; exact Nat.zero_le _
      · rw [Nat.log2_def]; simp only [show 2 ≤ m by omega, ↓reduceIte]
        have := log2_le_of_lt_pow_cn k (m / 2) (by rw [Nat.pow_succ] at hm; omega); omega
/-- Monotonicity of `Nat.log2`. -/
theorem log2_mono_cn {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ a' =>
      rcases Decidable.em (Nat.log2 (a' + 1) ≤ Nat.log2 b) with hle | hgt
      · exact hle
      · have := Nat.log2_self_le (show a' + 1 ≠ 0 by omega); have := lt_pow_succ_log2_cn b
        have : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 (a' + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
/-- Logarithmic product bound `Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 2`. -/
theorem log2_mul_le_cn (a b : Nat) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 2 := by
  apply log2_le_of_lt_pow_cn
  calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt (lt_pow_succ_log2_cn a) (lt_pow_succ_log2_cn b)
    _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by rw [← Nat.pow_add]; congr 1; omega
/-- Logarithmic power bound `Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 2)`. -/
theorem log2_pow_le_cn (a : Nat) : ∀ k : Nat, Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 2)
  | 0 => by simp only [Nat.pow_zero, Nat.zero_mul]; decide
  | k + 1 => by
      rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]; have := log2_mul_le_cn (a ^ k) a
      have := log2_pow_le_cn a k; omega
/-- Every `a` satisfies `a < (n + 2) ^ (Nat.log2 a + 1)`. -/
theorem lt_base_pow_succ_log2 (a n : Nat) : a < (n + 2) ^ (Nat.log2 a + 1) :=
  Nat.lt_of_lt_of_le (lt_pow_succ_log2_cn a) (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) _)
/-- Well-formed register assignment: registers `< r` are `< B` and registers `≥ r` are `0`. -/
def ValidRegs (B r : Nat) (regs : Nat → Nat) : Prop := ∀ j : Nat, (j < r → regs j < B) ∧ (r ≤ j → regs j = 0)
/-- The all-zero register assignment. -/
def zeroRegs : Nat → Nat := fun _ => 0
/-- `zeroRegs` satisfies `ValidRegs B r` whenever `0 < B`. -/
theorem validRegs_zeroRegs {B r : Nat} (hB : 0 < B) : ValidRegs B r zeroRegs := fun _ => ⟨fun _ => hB, fun _ => rfl⟩
/-- Single-register assignment placing `i` in register `0` and `0` elsewhere. -/
def reg0Init (i : Nat) : Nat → Nat := fun j => if j = 0 then i else 0
/-- `reg0Init i` satisfies `ValidRegs B r` when `1 ≤ r` and `i < B`. -/
theorem validRegs_reg0Init {B r i : Nat} (hr : 1 ≤ r) (hi : i < B) : ValidRegs B r (reg0Init i) := fun j => by
  rcases Decidable.em (j = 0) with rfl | hj
  · exact ⟨fun _ => hi, fun h => by omega⟩
  · exact ⟨fun _ => by simp [reg0Init, hj]; omega, fun _ => by simp [reg0Init, hj]⟩
/-- Updates register `dst` to `val % B` if `dst < r`, leaving all other registers unchanged. -/
def updateReg (r B : Nat) (regs : Nat → Nat) (dst val : Nat) : Nat → Nat :=
  fun j => if j = dst ∧ dst < r then val % B else regs j
/-- `updateReg` preserves `ValidRegs B r` whenever `0 < B`. -/
theorem validRegs_updateReg {B r : Nat} (hB : 0 < B) {regs : Nat → Nat}
    (h : ValidRegs B r regs) (dst val : Nat) : ValidRegs B r (updateReg r B regs dst val) := fun j => by
  dsimp only [updateReg]; split_ifs with hc; exact ⟨fun _ => Nat.mod_lt val hB, fun hge => by omega⟩; exact h j
/-- Reading `updateReg` at `dst` when `dst < r` returns `val % B`. -/
theorem updateReg_same {r B dst val : Nat} (hdst : dst < r) (regs : Nat → Nat) :
    updateReg r B regs dst val dst = val % B := by simp [updateReg, hdst]
/-- Reading `updateReg` at `j ≠ dst` returns `regs j`. -/
theorem updateReg_ne {r B dst val j : Nat} (hne : j ≠ dst) (regs : Nat → Nat) :
    updateReg r B regs dst val j = regs j := by simp [updateReg, hne]
/-- Mixed-radix encoding of registers `0 .. r - 1` into `[0, B^r)`. -/
def encodeRegs (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | r + 1, regs => encodeRegs B r regs + (regs r % B) * B ^ r
/-- `encodeRegs B r regs < B ^ r` whenever `0 < B`. -/
theorem encodeRegs_lt (B : Nat) (hB : 0 < B) (regs : Nat → Nat) : ∀ r : Nat, encodeRegs B r regs < B ^ r
  | 0 => by simp [encodeRegs]
  | r + 1 => by
      have ih := encodeRegs_lt B hB regs r
      have h1 : (regs r % B + 1) * B ^ r ≤ B * B ^ r := Nat.mul_le_mul_right (B ^ r) (Nat.mod_lt _ hB)
      dsimp only [encodeRegs]; rw [Nat.pow_succ, Nat.mul_comm (B ^ r) B]; rw [Nat.add_mul, Nat.one_mul] at h1; omega
/-- Decodes register `j` (`j < r`) from a mixed-radix configuration code `c`. -/
def decodeRegs (B r c : Nat) : Nat → Nat := fun j => if j < r then (c / B ^ j) % B else 0
/-- `decodeRegs B r c` always satisfies `ValidRegs B r` when `0 < B`. -/
theorem validRegs_decodeRegs {B : Nat} (hB : 0 < B) (r c : Nat) : ValidRegs B r (decodeRegs B r c) := fun j => by
  dsimp only [decodeRegs]; split_ifs with hlt
  · exact ⟨fun _ => Nat.mod_lt _ hB, fun hge => by omega⟩
  · exact ⟨fun h => absurd h hlt, fun _ => rfl⟩
/-- Encodes `(pc, regs)` as `pc * B^r + encodeRegs B r regs`. -/
def encodeCfg (B r pc : Nat) (regs : Nat → Nat) : Nat := pc * B ^ r + encodeRegs B r regs
/-- Decodes program counter `pc` from configuration code `c`. -/
def pcOf (B r c : Nat) : Nat := c / B ^ r
/-- `encodeCfg B r pc regs < progLen * B ^ r` whenever `pc < progLen` and `0 < B`. -/
theorem encodeCfg_lt {B progLen r pc : Nat} (hB : 0 < B) (hpc : pc < progLen) (regs : Nat → Nat) :
    encodeCfg B r pc regs < progLen * B ^ r := by
  have := encodeRegs_lt B hB regs r
  have h2 : (pc + 1) * B ^ r ≤ progLen * B ^ r := Nat.mul_le_mul_right (B ^ r) hpc
  dsimp only [encodeCfg]; rw [Nat.add_mul, Nat.one_mul] at h2; omega
/-- `pcOf` inverts `encodeCfg`. -/
theorem pcOf_encodeCfg {B : Nat} (hB : 0 < B) (r pc : Nat) (regs : Nat → Nat) :
    pcOf B r (encodeCfg B r pc regs) = pc := by
  dsimp only [pcOf, encodeCfg]
  rw [Nat.mul_comm pc (B ^ r), Nat.mul_add_div (Nat.pow_pos hB), Nat.div_eq_of_lt (encodeRegs_lt B hB regs r),
    Nat.add_zero]
private theorem encodeRegs_div_pow (B : Nat) (hB : 0 < B) (regs : Nat → Nat) :
    ∀ (r j : Nat), j < r → (encodeRegs B r regs / B ^ j) % B = regs j % B
  | 0, _, hj => by omega
  | r + 1, j, hj => by
      dsimp only [encodeRegs]
      rcases Decidable.em (j = r) with rfl | hne
      · rw [Nat.add_comm, Nat.mul_comm (regs j % B) (B ^ j), Nat.mul_add_div (Nat.pow_pos hB),
          Nat.div_eq_of_lt (encodeRegs_lt B hB regs j), Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hB)]
      · have hsplit : B ^ r = B ^ j * (B * B ^ (r - j - 1)) := by
          conv_lhs => rw [show r = j + (1 + (r - j - 1)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
        have hmul : encodeRegs B r regs + (regs r % B) * B ^ r =
            B ^ j * ((regs r % B) * (B * B ^ (r - j - 1))) + encodeRegs B r regs := by
          rw [hsplit, Nat.add_comm]; congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (regs r % B) (B ^ j), Nat.mul_assoc]
        rw [hmul, Nat.mul_add_div (Nat.pow_pos hB),
          show (regs r % B) * (B * B ^ (r - j - 1)) = B * ((regs r % B) * B ^ (r - j - 1)) by
            rw [← Nat.mul_assoc, Nat.mul_comm (regs r % B) B, Nat.mul_assoc],
          Nat.mul_add_mod]
        exact encodeRegs_div_pow B hB regs r j (by omega)
/-- `decodeRegs` inverts `encodeCfg` on all valid register assignments. -/
theorem decodeRegs_encodeCfg {B : Nat} (hB : 0 < B) (r pc : Nat) {regs : Nat → Nat}
    (hregs : ValidRegs B r regs) : decodeRegs B r (encodeCfg B r pc regs) = regs := by
  funext j; dsimp only [decodeRegs, encodeCfg]; split_ifs with hj
  · have hsplit : B ^ r = B ^ j * (B * B ^ (r - j - 1)) := by
      conv_lhs => rw [show r = j + (1 + (r - j - 1)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hmul : pc * B ^ r + encodeRegs B r regs = B ^ j * (pc * (B * B ^ (r - j - 1))) + encodeRegs B r regs := by
      rw [hsplit]; congr 1; rw [← Nat.mul_assoc, Nat.mul_comm pc (B ^ j), Nat.mul_assoc]
    rw [hmul, Nat.mul_add_div (Nat.pow_pos hB),
      show pc * (B * B ^ (r - j - 1)) = B * (pc * B ^ (r - j - 1)) by
        rw [← Nat.mul_assoc, Nat.mul_comm pc B, Nat.mul_assoc],
      Nat.mul_add_mod, encodeRegs_div_pow B hB regs r j hj, Nat.mod_eq_of_lt ((hregs j).1 hj)]
  · exact ((hregs j).2 (by omega)).symm
private theorem encodeRegs_decodeRegs (B : Nat) (hB : 0 < B) :
    ∀ (r c : Nat), encodeRegs B r (decodeRegs B r c) = c % B ^ r
  | 0, c => by simp [encodeRegs, Nat.mod_one]
  | r + 1, c => by
      dsimp only [encodeRegs]
      have haux : ∀ k ≤ r, encodeRegs B k (decodeRegs B (r + 1) c) = encodeRegs B k (decodeRegs B r c) := fun k => by
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
            intro hk; dsimp only [encodeRegs]; rw [ih (by omega)]
            simp [decodeRegs, show k < r by omega, show k < r + 1 by omega]
      rw [haux r (Nat.le_refl r), encodeRegs_decodeRegs B hB r c,
        show decodeRegs B (r + 1) c r = (c / B ^ r) % B by simp [decodeRegs], Nat.mod_eq_of_lt (Nat.mod_lt _ hB)]
      have hpos : 0 < B ^ r := Nat.pow_pos hB; have hlt1 : c % B ^ r < B ^ r := Nat.mod_lt c hpos
      have h1 := Nat.div_add_mod c (B ^ r); have h2 := Nat.div_add_mod (c / B ^ r) B
      have hrem_lt : c % B ^ r + (c / B ^ r) % B * B ^ r < B ^ (r + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (B ^ r) B]
        have hle := Nat.mul_le_mul_right (B ^ r) (Nat.add_one_le_of_lt (Nat.mod_lt (c / B ^ r) hB))
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
      have hdecomp : c = B ^ (r + 1) * ((c / B ^ r) / B) + (c % B ^ r + (c / B ^ r) % B * B ^ r) := by
        rw [Nat.pow_succ]
        have hmul : B ^ r * (c / B ^ r) = B ^ r * B * ((c / B ^ r) / B) + (c / B ^ r) % B * B ^ r := by
          conv_lhs => rw [← h2]; rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (B ^ r) ((c / B ^ r) % B)]
        omega
      conv_rhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
/-- `encodeCfg` inverts `(pcOf, decodeRegs)` for every configuration code `c`. -/
theorem encodeCfg_decode {B : Nat} (hB : 0 < B) (r c : Nat) :
    encodeCfg B r (pcOf B r c) (decodeRegs B r c) = c := by
  dsimp only [encodeCfg, pcOf]
  rw [encodeRegs_decodeRegs B hB r c, Nat.mul_comm (c / B ^ r) (B ^ r)]
  exact Nat.div_add_mod c (B ^ r)
/-- All-zero configuration `(0, zeroRegs)` encodes to `0`. -/
@[simp] theorem encodeCfg_zero (B r : Nat) : encodeCfg B r 0 zeroRegs = 0 := by
  dsimp only [encodeCfg]; rw [Nat.zero_mul, Nat.zero_add]
  induction r with
  | zero => rfl
  | succ r ih => simp [encodeRegs, zeroRegs, ih]
/-- Initial configuration with `reg[0] = i < B` and all other registers `0` encodes to `i`. -/
theorem encodeCfg_reg0Init {B r i : Nat} (hr : 1 ≤ r) (hi : i < B) :
    encodeCfg B r 0 (reg0Init i) = i := by
  dsimp only [encodeCfg]; rw [Nat.zero_mul, Nat.zero_add]
  cases r with
  | zero => omega
  | succ r =>
      induction r with
      | zero => simp [encodeRegs, reg0Init, Nat.mod_eq_of_lt hi]
      | succ r ih =>
          change encodeRegs B (r + 1) (reg0Init i) + (reg0Init i (r + 1) % B) * B ^ (r + 1) = i
          rw [ih (by omega)]
          simp [reg0Init]
/-- `encodeRegs` depends only on registers `< r`. -/
theorem encodeRegs_congr (B : Nat) {regs₁ regs₂ : Nat → Nat} :
    ∀ r : Nat, (∀ j < r, regs₁ j = regs₂ j) → encodeRegs B r regs₁ = encodeRegs B r regs₂
  | 0, _ => rfl
  | r + 1, h => by
      dsimp only [encodeRegs]
      rw [encodeRegs_congr B r (fun j hj => h j (Nat.lt_succ_of_lt hj)), h r (Nat.lt_succ_self r)]
/-- Equality of `encodeCfg` values implies equality of `pc` and all registers `< r`. -/
theorem encodeCfg_inj {B : Nat} (hB : 0 < B) {r pc₁ pc₂ : Nat} {regs₁ regs₂ : Nat → Nat}
    (h₁ : ValidRegs B r regs₁) (h₂ : ValidRegs B r regs₂)
    (heq : encodeCfg B r pc₁ regs₁ = encodeCfg B r pc₂ regs₂) :
    pc₁ = pc₂ ∧ regs₁ = regs₂ := by
  constructor
  · have hpc := congrArg (pcOf B r) heq
    rwa [pcOf_encodeCfg hB, pcOf_encodeCfg hB] at hpc
  · have hrg := congrArg (decodeRegs B r) heq
    rwa [decodeRegs_encodeCfg hB r pc₁ h₁, decodeRegs_encodeCfg hB r pc₂ h₂] at hrg

/-! ## Section 2: Deterministic `O(log n)`-Space Register Machines (`LSMachine`, `InL`) -/

/-- Concrete instruction set for a deterministic `O(log n)`-space register/pointer machine. -/
inductive LSInstr : Type where
  | setConst (dst : Nat) (val : Nat) (next : Nat)
  | setLen (dst : Nat) (next : Nat)
  | copy (dst src : Nat) (next : Nat)
  | inc (dst : Nat) (next : Nat)
  | dec (dst : Nat) (next : Nat)
  | add (dst a b : Nat) (next : Nat)
  | mul (dst a b : Nat) (next : Nat)
  | divMod (dstQ dstR a b : Nat) (next : Nat)
  | branchEq (a b nextEq nextNe : Nat)
  | branchLt (a b nextLt nextGe : Nat)
  | branchInput (idxReg next1 next0 : Nat)
  | halt (accept : Bool)
  deriving DecidableEq, Repr
/-- Checks that every register index in an `LSInstr` is `< r` and every jump target is `< lim`. -/
def LSInstr.valid (r lim : Nat) : LSInstr → Bool
  | .setConst dst _ nxt | .setLen dst nxt | .inc dst nxt | .dec dst nxt =>
      decide (dst < r) && decide (nxt < lim)
  | .copy dst src nxt => decide (dst < r) && decide (src < r) && decide (nxt < lim)
  | .add dst a b nxt | .mul dst a b nxt =>
      decide (dst < r) && decide (a < r) && decide (b < r) && decide (nxt < lim)
  | .divMod q rm a b nxt =>
      decide (q < r) && decide (rm < r) && decide (a < r) && decide (b < r) && decide (nxt < lim)
  | .branchEq a b n1 n2 | .branchLt a b n1 n2 =>
      decide (a < r) && decide (b < r) && decide (n1 < lim) && decide (n2 < lim)
  | .branchInput a n1 n0 =>
      decide (a < r) && decide (n1 < lim) && decide (n0 < lim)
  | .halt _ => true
/-- Maps jump targets of an `LSInstr` via `f`. -/
def LSInstr.mapTarget (f : Nat → Nat) : LSInstr → LSInstr
  | .setConst d v n => .setConst d v (f n)
  | .setLen d n => .setLen d (f n)
  | .copy d s n => .copy d s (f n)
  | .inc d n => .inc d (f n)
  | .dec d n => .dec d (f n)
  | .add d a b n => .add d a b (f n)
  | .mul d a b n => .mul d a b (f n)
  | .divMod q rm a b n => .divMod q rm a b (f n)
  | .branchEq a b n1 n2 => .branchEq a b (f n1) (f n2)
  | .branchLt a b n1 n2 => .branchLt a b (f n1) (f n2)
  | .branchInput a n1 n0 => .branchInput a (f n1) (f n0)
  | .halt b => .halt b
/-- Shifts all jump targets of an `LSInstr` by `+ off`. -/
def LSInstr.shift (off : Nat) (ins : LSInstr) : LSInstr :=
  ins.mapTarget (· + off)
/-- Checks whether an `LSInstr` writes to any register `< bound`. -/
def LSInstr.preservesBelow (bound : Nat) : LSInstr → Bool
  | .setConst d _ _ | .setLen d _ | .copy d _ _ | .inc d _ | .dec d _
  | .add d _ _ _ | .mul d _ _ _ => decide (bound ≤ d)
  | .divMod q rm _ _ _ => decide (bound ≤ q) && decide (bound ≤ rm)
  | .branchEq _ _ _ _ | .branchLt _ _ _ _ | .branchInput _ _ _ | .halt _ => true
/-- Checks that an `LSInstr` is not a `halt`. -/
def LSInstr.isNonHalt : LSInstr → Bool
  | .halt _ => false
  | _ => true
/-- Largest immediate constant appearing in an `LSInstr`. -/
def LSInstr.maxConst : LSInstr → Nat
  | .setConst _ v _ => v
  | _ => 0

/-- Deterministic `O(log n)`-space register/pointer machine. -/
structure LSMachine where
  -- numRegs / spaceExp / prog
  numRegs : Nat
  -- Polynomial space exponent `k` (`B = (n + 2)^k`).
  spaceExp : Nat
  -- Finite instruction sequence.
  prog : List LSInstr
  deriving DecidableEq, Repr
/-- Configuration-space size `prog.length * ((n + 2)^spaceExp)^numRegs` of an `LSMachine`. -/
def LSMachine.configCount (M : LSMachine) (n : Nat) : Nat :=
  lsConfigCount M.prog.length M.numRegs M.spaceExp n
/-- Well-formedness of an `LSMachine`. -/
def LSMachine.WellFormed (M : LSMachine) : Prop :=
  0 < M.prog.length ∧ 1 ≤ M.spaceExp ∧ ∀ ins ∈ M.prog, ins.valid M.numRegs M.prog.length = true
/-- Single-step state transition of an `LSInstr` on `(pc, regs)` modulo `B` with `r` registers. -/
def lsExecInstr (progLen r B : Nat) (x : Word) (pc : Nat) (regs : Nat → Nat) : LSInstr → Nat × (Nat → Nat)
  | .setConst dst val nxt => (if nxt < progLen then nxt else pc, updateReg r B regs dst val)
  | .setLen dst nxt => (if nxt < progLen then nxt else pc, updateReg r B regs dst x.length)
  | .copy dst src nxt => (if nxt < progLen then nxt else pc, updateReg r B regs dst (regs src))
  | .inc dst nxt => (if nxt < progLen then nxt else pc, updateReg r B regs dst (regs dst + 1))
  | .dec dst nxt => (if nxt < progLen then nxt else pc, updateReg r B regs dst (regs dst - 1))
  | .add dst a b nxt => (if nxt < progLen then nxt else pc, updateReg r B regs dst (regs a + regs b))
  | .mul dst a b nxt => (if nxt < progLen then nxt else pc, updateReg r B regs dst (regs a * regs b))
  | .divMod dstQ dstR a b nxt =>
      let ra := regs a; let rb := regs b
      (if nxt < progLen then nxt else pc,
        updateReg r B (updateReg r B regs dstQ (if rb = 0 then 0 else ra / rb)) dstR
          (if rb = 0 then 0 else ra % rb))
  | .branchEq a b nEq nNe => (let nxt := if regs a = regs b then nEq else nNe; if nxt < progLen then nxt else pc, regs)
  | .branchLt a b nLt nGe => (let nxt := if regs a < regs b then nLt else nGe; if nxt < progLen then nxt else pc, regs)
  | .branchInput idxReg n1 n0 =>
      (let nxt := if OracleCircuit.lookup x (regs idxReg) then n1 else n0; if nxt < progLen then nxt else pc, regs)
  | .halt _ => (pc, regs)
/-- `lsExecInstr` preserves `pc < progLen` and `ValidRegs B r`. -/
theorem lsExecInstr_valid {progLen r B : Nat} (hB : 0 < B) (x : Word)
    {pc : Nat} (hpc : pc < progLen) {regs : Nat → Nat} (hregs : ValidRegs B r regs) (ins : LSInstr) :
    (lsExecInstr progLen r B x pc regs ins).1 < progLen ∧
    ValidRegs B r (lsExecInstr progLen r B x pc regs ins).2 := by
  cases ins <;> dsimp only [lsExecInstr]
  all_goals first
    | exact ⟨hpc, hregs⟩
    | exact ⟨by split_ifs <;> assumption, hregs⟩
    | exact ⟨by split_ifs with h; exact h; exact hpc, validRegs_updateReg hB hregs _ _⟩
    | exact ⟨by split_ifs with h; exact h; exact hpc,
        validRegs_updateReg hB (validRegs_updateReg hB hregs _ _) _ _⟩
/-- Single deterministic step on `(pc, regs)` for program `prog`. -/
def lsStepState (prog : List LSInstr) (r B : Nat) (x : Word) (st : Nat × (Nat → Nat)) : Nat × (Nat → Nat) :=
  match prog[st.1]? with | none => st | some ins => lsExecInstr prog.length r B x st.1 st.2 ins
/-- Iterated `t`-step deterministic execution on `(pc, regs)`. -/
def lsRunState (prog : List LSInstr) (r B : Nat) (x : Word) : Nat × (Nat → Nat) → Nat → Nat × (Nat → Nat)
  | st, 0 => st
  | st, t + 1 => lsRunState prog r B x (lsStepState prog r B x st) t
/-- Additive composition of `lsRunState`. -/
theorem lsRunState_add (prog : List LSInstr) (r B : Nat) (x : Word) (st : Nat × (Nat → Nat)) (t₁ t₂ : Nat) :
    lsRunState prog r B x st (t₁ + t₂) = lsRunState prog r B x (lsRunState prog r B x st t₁) t₂ := by
  induction t₁ generalizing st with
  | zero => simp [lsRunState]
  | succ t₁ ih => rw [Nat.succ_add]; dsimp only [lsRunState]; exact ih _
/-- Single deterministic step on configuration code `c < prog.length * B ^ r`. -/
def lsStepCfg (prog : List LSInstr) (r B : Nat) (x : Word) (c : Nat) : Nat :=
  let st' := lsStepState prog r B x (pcOf B r c, decodeRegs B r c); encodeCfg B r st'.1 st'.2
/-- `lsStepCfg` preserves `< prog.length * B ^ r`. -/
theorem lsStepCfg_lt (prog : List LSInstr) (r B : Nat) (hB : 0 < B) (x : Word)
    {c : Nat} (hc : c < prog.length * B ^ r) : lsStepCfg prog r B x c < prog.length * B ^ r := by
  dsimp only [lsStepCfg, lsStepState]
  have hpc : pcOf B r c < prog.length := by dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  cases h : prog[pcOf B r c]? with
  | none => exact encodeCfg_lt hB hpc _
  | some ins => exact encodeCfg_lt hB (lsExecInstr_valid hB x hpc (validRegs_decodeRegs hB r c) ins).1 _
/-- Exact commutation between `lsStepCfg` and `lsStepState`. -/
theorem lsStepCfg_encodeCfg (prog : List LSInstr) (r B : Nat) (hB : 0 < B) (x : Word)
    {pc : Nat} {regs : Nat → Nat} (hregs : ValidRegs B r regs) :
    lsStepCfg prog r B x (encodeCfg B r pc regs) =
      let st' := lsStepState prog r B x (pc, regs); encodeCfg B r st'.1 st'.2 := by
  dsimp only [lsStepCfg]; rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r pc hregs]
/-- Iterated `t`-step deterministic execution on configuration codes. -/
def lsRunCfg (prog : List LSInstr) (r B : Nat) (x : Word) : Nat → Nat → Nat
  | c, 0 => c
  | c, t + 1 => lsRunCfg prog r B x (lsStepCfg prog r B x c) t
/-- Exact commutation between `lsRunCfg` and `lsRunState`. -/
theorem lsRunCfg_encodeCfg (prog : List LSInstr) (r B : Nat) (hB : 0 < B) (x : Word) (t : Nat) :
    ∀ {pc : Nat} {regs : Nat → Nat}, pc < prog.length → ValidRegs B r regs →
      lsRunCfg prog r B x (encodeCfg B r pc regs) t =
        let st' := lsRunState prog r B x (pc, regs) t; encodeCfg B r st'.1 st'.2 := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
      intro pc regs hpc hregs; dsimp only [lsRunCfg, lsRunState]
      rw [lsStepCfg_encodeCfg prog r B hB x hregs]
      have hst_ok : (lsStepState prog r B x (pc, regs)).1 < prog.length ∧
          ValidRegs B r (lsStepState prog r B x (pc, regs)).2 := by
        dsimp only [lsStepState]
        cases h : prog[pc]? with | none => exact ⟨hpc, hregs⟩ | some ins => exact lsExecInstr_valid hB x hpc hregs ins
      exact ih hst_ok.1 hst_ok.2
/-- Checks whether configuration code `c` is at a `.halt b` instruction. -/
def lsIsHaltWith (prog : List LSInstr) (r B : Nat) (c : Nat) (b : Bool) : Bool :=
  match prog[pcOf B r c]? with | some (.halt b') => b' == b | _ => false
/-- `M` halts with Boolean answer `b` starting from configuration `c0` within `V = configCount`
steps. -/
def lsHaltsWithFrom (M : LSMachine) (x : Word) (c0 : Nat) (b : Bool) : Prop :=
  lsIsHaltWith M.prog M.numRegs (lsRegBound M.spaceExp x.length)
    (lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x c0 (M.configCount x.length)) b = true
/-- `M` halts with Boolean answer `b` from the initial all-zero configuration `0`. -/
def lsHaltsWith (M : LSMachine) (x : Word) (b : Bool) : Prop := lsHaltsWithFrom M x 0 b
/-- Language class `L` (`InL`): languages decided by a well-formed deterministic `O(log n)`-space
register machine that halts with `L x` on every input `x`. -/
def InL (L : Word → Bool) : Prop := ∃ M : LSMachine, M.WellFormed ∧ ∀ x : Word, lsHaltsWith M x (L x)
/-- Multi-bit string function `G : Word → Word` of length `lenFn |x|` whose `i`-th bit is computed
by a well-formed deterministic `O(log n)`-space machine starting with `i` in `reg[0]`. -/
def LogSpaceWitnessable (G : Word → Word) (lenFn : Nat → Nat) : Prop :=
  (∀ x : Word, (G x).length = lenFn x.length) ∧
  ∃ M : LSMachine, M.WellFormed ∧ 1 ≤ M.numRegs ∧
    (∀ n, lenFn n ≤ lsRegBound M.spaceExp n) ∧
    ∀ (x : Word) (i : Nat), i < lenFn x.length →
      lsHaltsWithFrom M x i (OracleCircuit.lookup (G x) i)

/-! ### 2.1: Constructive Finite Pigeonhole & Deterministic Halt Convergence -/
/-- Helper converting `GetElem?.getElem? l i = some x` into `l[i]'hi = x`. -/
private theorem getElem_eq_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α}
    (hi : i < l.length) (h : GetElem?.getElem? l i = some x) : l[i]'hi = x := by
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h; exact h
/-- Constructive finite pigeonhole on `List Nat`: any list of length `> V` with all elements `< V`
contains a repeated element split as `l₁ ++ a :: l₂ ++ a :: l₃`. -/
theorem list_pigeonhole_lt :
    ∀ (V : Nat) (l : List Nat), V < l.length → (∀ a ∈ l, a < V) →
      ∃ (a : Nat) (l₁ l₂ l₃ : List Nat), l = l₁ ++ a :: l₂ ++ a :: l₃
  | 0, [], hlen, _ => by simp at hlen
  | 0, a :: _, _, hlt => absurd (hlt a List.mem_cons_self) (Nat.not_lt_zero _)
  | V + 1, [], hlen, _ => by simp at hlen
  | V + 1, a :: rest, hlen, hlt => by
      rcases Decidable.em (a ∈ rest) with hmem | hnotmem
      · obtain ⟨l₂, l₃, hrest⟩ := List.append_of_mem hmem; exact ⟨a, [], l₂, l₃, by simp [hrest]⟩
      · let swap (u : Nat) : Nat := if u = V then a else u
        have hne_a : ∀ u ∈ rest, u ≠ a := fun u hu h => hnotmem (h ▸ hu)
        have hswap_lt : ∀ u ∈ rest, swap u < V := fun u hu => by
          have := hlt u (List.mem_cons_of_mem _ hu); have := hlt a List.mem_cons_self
          have := hne_a u hu; dsimp only [swap]; split_ifs <;> omega
        have hswap_inj : ∀ u₁ u₂, u₁ ∈ rest → u₂ ∈ rest → swap u₁ = swap u₂ → u₁ = u₂ := fun u₁ u₂ hu₁ hu₂ hEq => by
          have h1 := hne_a u₁ hu₁; have h2 := hne_a u₂ hu₂; dsimp only [swap] at hEq
          split_ifs at hEq with c1 c2 <;> simp_all
        obtain ⟨b, m₁, m₂, m₃, hmeq⟩ := list_pigeonhole_lt V (rest.map swap) (by simp at hlen ⊢; omega)
          (fun b hb => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb; exact hswap_lt u hu)
        let k₁ := m₁.length; let k₂ := k₁ + 1 + m₂.length
        have hk1 : k₁ < rest.length := by have := congrArg List.length hmeq; simp at this; omega
        have hk2 : k₂ < rest.length := by have := congrArg List.length hmeq; simp at this; omega
        have hget1 : swap rest[k₁] = b := by
          have h1 : GetElem?.getElem? (rest.map swap) k₁ = some b := by
            rw [hmeq, List.getElem?_append_left (by simp [k₁]),
              List.getElem?_append_right (show m₁.length ≤ k₁ by rfl),
              show k₁ - m₁.length = 0 by omega, List.getElem?_cons_zero]
          rwa [List.getElem?_map, List.getElem?_eq_getElem hk1, Option.map_some, Option.some.injEq] at h1
        have hget2 : swap rest[k₂] = b := by
          have h2 : GetElem?.getElem? (rest.map swap) k₂ = some b := by
            rw [hmeq, List.getElem?_append_right (show (m₁ ++ b :: m₂).length ≤ k₂ by simp [k₂, k₁]; omega),
              show k₂ - (m₁ ++ b :: m₂).length = 0 by simp [k₂, k₁]; omega, List.getElem?_cons_zero]
          rwa [List.getElem?_map, List.getElem?_eq_getElem hk2, Option.map_some, Option.some.injEq] at h2
        have hreq := hswap_inj _ _ (List.getElem_mem hk1) (List.getElem_mem hk2) (hget1.trans hget2.symm)
        let u := rest[k₁]; let p₁ := rest.take k₁; let d₁ := rest.drop (k₁ + 1)
        refine ⟨u, a :: p₁, d₁.take m₂.length, rest.drop (k₂ + 1), ?_⟩
        have hs1 : rest = p₁ ++ u :: d₁ := by
          have := (List.take_append_drop k₁ rest).symm; rwa [List.drop_eq_getElem_cons hk1] at this
        have hlen_drop : m₂.length < d₁.length := by dsimp only [d₁]; rw [List.length_drop]; omega
        have hget_drop : d₁[m₂.length] = u := getElem_eq_of_getElem? hlen_drop (by
          dsimp only [d₁]; rw [List.getElem?_drop, show k₁ + 1 + m₂.length = k₂ by rfl, List.getElem?_eq_getElem hk2]
          exact congrArg some hreq.symm)
        have hs2 : d₁ = d₁.take m₂.length ++ u :: rest.drop (k₂ + 1) := by
          have := (List.take_append_drop m₂.length d₁).symm
          rw [List.drop_eq_getElem_cons hlen_drop, hget_drop, List.drop_drop] at this; exact this
        rw [hs2] at hs1; simpa [List.cons_append, List.append_assoc] using congrArg (a :: ·) hs1
/-- Fixed-point convergence by finite pigeonhole: if a self-map `f` on `[0, V)` reaches a fixed
point `y` in some finite number of steps `t`, then `f^[V] c0 = y`. -/
theorem iter_fixed_within_bound (f : Nat → Nat) (V : Nat)
    (hf : ∀ u < V, f u < V) {c0 y : Nat} (hc0 : c0 < V) (hfix : f y = y) :
    ∀ t : Nat, f^[t] c0 = y → f^[V] c0 = y := by
  have hiter_lt : ∀ k : Nat, f^[k] c0 < V := fun k => by
    induction k with | zero => exact hc0 | succ k ih => rw [Function.iterate_succ_apply']; exact hf _ ih
  have hiter_fix : ∀ k : Nat, f^[k] y = y := fun k => by
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  intro t ht; induction t using Nat.strong_induction_on with
  | h t ih =>
      rcases Decidable.em (t ≤ V) with hle | hgt
      · rw [show V = (V - t) + t by omega, Function.iterate_add_apply, ht, hiter_fix]
      · let trace := (List.range (V + 1)).map fun k => f^[k] c0
        obtain ⟨a, l₁, l₂, l₃, hteq⟩ := list_pigeonhole_lt V trace (by simp [trace])
          (fun u hu => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; exact hiter_lt k)
        let i := l₁.length; let j := l₁.length + 1 + l₂.length
        have hjV : j ≤ V := by have := congrArg List.length hteq; simp [trace] at this; omega
        have hfi : f^[i] c0 = a := by
          have h1 : GetElem?.getElem? trace i = some a := by
            rw [hteq, List.getElem?_append_left (by simp [i]), List.getElem?_append_right (show l₁.length ≤ i by rfl),
              show i - l₁.length = 0 by omega, List.getElem?_cons_zero]
          rwa [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.some.injEq] at h1
        have hfj : f^[j] c0 = a := by
          have h2 : GetElem?.getElem? trace j = some a := by
            rw [hteq, List.getElem?_append_right (show (l₁ ++ a :: l₂).length ≤ j by simp [j]; omega),
              show j - (l₁ ++ a :: l₂).length = 0 by simp [j]; omega, List.getElem?_cons_zero]
          rwa [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.some.injEq] at h2
        exact ih (t - (j - i)) (by omega) (by
          rw [show t - (j - i) = (t - j) + i by omega, Function.iterate_add_apply, hfi, ← hfj,
            ← Function.iterate_add_apply, show (t - j) + j = t by omega, ht])
/-- If a deterministic `LSMachine` reaches a `.halt b` state in ANY finite number of steps `t`,
then it halts with `b` within `V = M.configCount x.length` steps (`lsHaltsWithFrom M x c0 b`). -/
theorem lsHaltsWithFrom_of_runState (M : LSMachine) (_hM : M.WellFormed) (x : Word)
    {pc0 : Nat} {regs0 : Nat → Nat}
    (hpc0 : pc0 < M.prog.length) (hregs0 : ValidRegs (lsRegBound M.spaceExp x.length) M.numRegs regs0)
    (b : Bool) (t : Nat)
    (hreach : let st := lsRunState M.prog M.numRegs (lsRegBound M.spaceExp x.length) x (pc0, regs0) t
      M.prog[st.1]? = some (.halt b)) :
    lsHaltsWithFrom M x (encodeCfg (lsRegBound M.spaceExp x.length) M.numRegs pc0 regs0) b := by
  let B := lsRegBound M.spaceExp x.length; let V := M.configCount x.length
  have hB := lsRegBound_pos M.spaceExp x.length
  have hstep_eq : ∀ k c, lsRunCfg M.prog M.numRegs B x c k = (lsStepCfg M.prog M.numRegs B x)^[k] c := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro c; dsimp only [lsRunCfg]; rw [ih, Function.iterate_succ_apply]
  set st := lsRunState M.prog M.numRegs B x (pc0, regs0) t
  have hst_ok : st.1 < M.prog.length ∧ ValidRegs B M.numRegs st.2 := by
    have hgen : ∀ k pc regs, pc < M.prog.length → ValidRegs B M.numRegs regs →
        (lsRunState M.prog M.numRegs B x (pc, regs) k).1 < M.prog.length ∧
        ValidRegs B M.numRegs (lsRunState M.prog M.numRegs B x (pc, regs) k).2 := fun k => by
      induction k with
      | zero => exact fun _ _ h1 h2 => ⟨h1, h2⟩
      | succ k ih =>
          intro pc regs h1 h2; dsimp only [lsRunState]
          have hs : (lsStepState M.prog M.numRegs B x (pc, regs)).1 < M.prog.length ∧
              ValidRegs B M.numRegs (lsStepState M.prog M.numRegs B x (pc, regs)).2 := by
            dsimp only [lsStepState]
            cases M.prog[pc]? with | none => exact ⟨h1, h2⟩ | some ins => exact lsExecInstr_valid hB x h1 h2 ins
          exact ih _ _ hs.1 hs.2
    exact hgen t pc0 regs0 hpc0 hregs0
  let y := encodeCfg B M.numRegs st.1 st.2
  have hfix : lsStepCfg M.prog M.numRegs B x y = y := by
    dsimp only [y]; rw [lsStepCfg_encodeCfg M.prog M.numRegs B hB x hst_ok.2]
    dsimp only [lsStepState]; rw [hreach]; rfl
  have hV := iter_fixed_within_bound (lsStepCfg M.prog M.numRegs B x) V
    (fun u hu => lsStepCfg_lt M.prog M.numRegs B hB x hu) (encodeCfg_lt hB hpc0 regs0) hfix t
    (by rw [← hstep_eq, lsRunCfg_encodeCfg M.prog M.numRegs B hB x t hpc0 hregs0])
  dsimp only [lsHaltsWithFrom, lsIsHaltWith]
  change (match M.prog[pcOf B M.numRegs (lsRunCfg M.prog M.numRegs B x (encodeCfg B M.numRegs pc0 regs0) V)]? with
    | some (.halt b') => b' == b | _ => false) = true
  rw [hstep_eq, hV]; dsimp only [y]; rw [pcOf_encodeCfg hB, hreach]; exact beq_self_eq_true b

/-! ### 2.2: Structured Single-Exit `LSBlock` Combinators & `evalPath` in `LSMachine` -/
/-- A single-exit `LSBlock` `b` placed at offset `off` inside ambient program `P`: every
instruction `b[i]` sits shifted at `P[off + i]`. -/
def LSBlockAt (P : List LSInstr) (off : Nat) (b : List LSInstr) : Prop :=
  off + b.length ≤ P.length ∧
  ∀ i : Nat, (hi : i < b.length) → P[off + i]? = some (b[i].shift off)
/-- Well-formedness of a single-exit `LSBlock` `b`: uses registers `< r`, jump targets `≤ b.length`,
contains no `.halt`, and preserves all registers `< base`. -/
def LSBlockValid (r base : Nat) (b : List LSInstr) : Prop :=
  ∀ ins ∈ b, ins.valid r (b.length + 1) = true ∧ ins.isNonHalt = true ∧ ins.preservesBelow base = true
/-- Deterministic execution specification for a single-exit `LSBlock`. -/
def LSReaches (P : List LSInstr) (r B : Nat) (x : Word)
    (pc₁ : Nat) (regs₁ : Nat → Nat) (pc₂ : Nat) (regs₂ : Nat → Nat) : Prop :=
  ∃ t : Nat, lsRunState P r B x (pc₁, regs₁) t = (pc₂, regs₂)
/-- Reflexivity of `LSReaches`. -/
theorem lsReaches_refl (P : List LSInstr) (r B : Nat) (x : Word) (pc : Nat) (regs : Nat → Nat) :
    LSReaches P r B x pc regs pc regs := ⟨0, rfl⟩
/-- Transitivity of `LSReaches`. -/
theorem lsReaches_trans {P : List LSInstr} {r B : Nat} {x : Word} {p₁ p₂ p₃ : Nat} {r₁ r₂ r₃ : Nat → Nat}
    (h₁ : LSReaches P r B x p₁ r₁ p₂ r₂) (h₂ : LSReaches P r B x p₂ r₂ p₃ r₃) :
    LSReaches P r B x p₁ r₁ p₃ r₃ := by
  obtain ⟨t₁, ht₁⟩ := h₁; obtain ⟨t₂, ht₂⟩ := h₂; exact ⟨t₁ + t₂, by rw [lsRunState_add, ht₁, ht₂]⟩
/-- Single step of `LSReaches`. -/
theorem lsReaches_step {P : List LSInstr} {r B : Nat} {x : Word} {p₁ p₂ : Nat} {r₁ r₂ : Nat → Nat}
    (h : lsStepState P r B x (p₁, r₁) = (p₂, r₂)) : LSReaches P r B x p₁ r₁ p₂ r₂ := ⟨1, by simp [lsRunState, h]⟩
/-- Rewrites start and end offsets in `LSReaches`. -/
theorem lsReaches_congr {P : List LSInstr} {r B : Nat} {x : Word} {p₁ p₁' p₂ p₂' : Nat}
    {r₁ r₂ : Nat → Nat} (h : LSReaches P r B x p₁ r₁ p₂ r₂) (h1 : p₁ = p₁') (h2 : p₂ = p₂') :
    LSReaches P r B x p₁' r₁ p₂' r₂ := h1 ▸ h2 ▸ h
/-- Sequential composition of two single-exit `LSBlock`s. -/
def lsSeq (b₁ b₂ : List LSInstr) : List LSInstr := b₁ ++ b₂.map (LSInstr.shift b₁.length)
/-- Length of `lsSeq b₁ b₂`. -/
@[simp] theorem lsSeq_length (b₁ b₂ : List LSInstr) : (lsSeq b₁ b₂).length = b₁.length + b₂.length := by simp [lsSeq]
/-- Map composition on `LSInstr.shift`. -/
theorem LSInstr.shift_shift (a b : Nat) (ins : LSInstr) : (ins.shift a).shift b = ins.shift (a + b) := by
  cases ins <;> simp [LSInstr.shift, LSInstr.mapTarget, Nat.add_assoc]
/-- Left sub-block extraction from `LSBlockAt P off (lsSeq b₁ b₂)`. -/
theorem lsBlockAt_seq_left {P : List LSInstr} {off : Nat} {b₁ b₂ : List LSInstr}
    (h : LSBlockAt P off (lsSeq b₁ b₂)) : LSBlockAt P off b₁ :=
  ⟨by have := h.1; simp at this; omega, fun i hi => by
    have h1 := h.2 i (by simp; omega); simp only [lsSeq, List.getElem_append_left hi] at h1; exact h1⟩
/-- Right sub-block extraction from `LSBlockAt P off (lsSeq b₁ b₂)`. -/
theorem lsBlockAt_seq_right {P : List LSInstr} {off : Nat} {b₁ b₂ : List LSInstr}
    (h : LSBlockAt P off (lsSeq b₁ b₂)) : LSBlockAt P (off + b₁.length) b₂ :=
  ⟨by have := h.1; simp at this; omega, fun i hi => by
    have h1 := h.2 (b₁.length + i) (by simp; omega)
    rw [show off + (b₁.length + i) = off + b₁.length + i by omega] at h1
    simpa [lsSeq, List.getElem_append_right (Nat.le_add_right b₁.length i),
      Nat.add_sub_cancel_left, List.getElem_map, LSInstr.shift_shift, Nat.add_comm b₁.length off] using h1⟩
/-- Composes reachability across `lsSeq b₁ b₂`. -/
theorem lsReaches_seq {P : List LSInstr} {r B off : Nat} {x : Word} {b₁ b₂ : List LSInstr}
    {regs regs₁ regs₂ : Nat → Nat} (h1 : LSReaches P r B x off regs (off + b₁.length) regs₁)
    (h2 : LSReaches P r B x (off + b₁.length) regs₁ (off + b₁.length + b₂.length) regs₂) :
    LSReaches P r B x off regs (off + (lsSeq b₁ b₂).length) regs₂ := by
  rw [lsSeq_length, ← Nat.add_assoc]; exact lsReaches_trans h1 h2
/-- Unconditional jump instruction (requires `0 < r` for `valid`). -/
def lsJump (target : Nat) : LSInstr := .branchEq 0 0 target target
/-- Generic conditional single-exit `LSBlock` parameterized by a 2-way branch builder `br nT nE`. -/
def lsIf (br : Nat → Nat → LSInstr) (bT bE : List LSInstr) : List LSInstr :=
  [br 1 (1 + bT.length + 1)] ++ bT.map (LSInstr.shift 1) ++
    [lsJump (1 + bT.length + 1 + bE.length)] ++ bE.map (LSInstr.shift (1 + bT.length + 1))
/-- Length of `lsIf`. -/
@[simp] theorem lsIf_length (br : Nat → Nat → LSInstr) (bT bE : List LSInstr) :
    (lsIf br bT bE).length = 1 + bT.length + 1 + bE.length := by simp [lsIf]; omega
/-- Conditional `if regs[a] = regs[b] then bT else bE` single-exit `LSBlock`. -/
def lsIfEq (a b : Nat) (bT bE : List LSInstr) : List LSInstr := lsIf (.branchEq a b) bT bE
/-- Conditional `if regs[a] < regs[b] then bT else bE` single-exit `LSBlock`. -/
def lsIfLt (a b : Nat) (bT bE : List LSInstr) : List LSInstr := lsIf (.branchLt a b) bT bE
/-- Conditional `if x[regs[idxReg]] then b1 else b0` single-exit `LSBlock`. -/
def lsIfInput (idxReg : Nat) (b1 b0 : List LSInstr) : List LSInstr := lsIf (.branchInput idxReg) b1 b0
/-- Length of `lsIfEq`. -/
@[simp] theorem lsIfEq_length (a b : Nat) (bT bE : List LSInstr) :
    (lsIfEq a b bT bE).length = 1 + bT.length + 1 + bE.length := lsIf_length _ _ _
/-- Length of `lsIfLt`. -/
@[simp] theorem lsIfLt_length (a b : Nat) (bT bE : List LSInstr) :
    (lsIfLt a b bT bE).length = 1 + bT.length + 1 + bE.length := lsIf_length _ _ _
/-- Length of `lsIfInput`. -/
@[simp] theorem lsIfInput_length (a : Nat) (b1 b0 : List LSInstr) :
    (lsIfInput a b1 b0).length = 1 + b1.length + 1 + b0.length := lsIf_length _ _ _
/-- `while regs[iReg] < regs[boundReg] do body` single-exit `LSBlock`. -/
def lsWhileLt (iReg boundReg : Nat) (body : List LSInstr) : List LSInstr :=
  [.branchLt iReg boundReg 1 (1 + body.length + 1)] ++ body.map (LSInstr.shift 1) ++ [lsJump 0]
/-- Length of `lsWhileLt`. -/
@[simp] theorem lsWhileLt_length (iReg boundReg : Nat) (body : List LSInstr) :
    (lsWhileLt iReg boundReg body).length = 1 + body.length + 1 := by simp [lsWhileLt]; omega
/-- `LSInstr.valid` is monotone in `r` and `lim`. -/
theorem LSInstr.valid_mono {r₁ r₂ l₁ l₂ : Nat} (hr : r₁ ≤ r₂) (hl : l₁ ≤ l₂) :
    ∀ ins : LSInstr, ins.valid r₁ l₁ = true → ins.valid r₂ l₂ = true := fun ins h => by
  cases ins <;> simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;> omega
/-- `LSInstr.valid` under shifting by `off`. -/
theorem LSInstr.valid_shift {r lim off : Nat} (ins : LSInstr) (h : ins.valid r lim = true) :
    (ins.shift off).valid r (lim + off) = true := by
  cases ins <;> simp only [LSInstr.shift, LSInstr.mapTarget, LSInstr.valid,
    Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;> omega
/-- `LSInstr.isNonHalt` is preserved by `shift`. -/
theorem LSInstr.isNonHalt_shift (off : Nat) (ins : LSInstr) : (ins.shift off).isNonHalt = ins.isNonHalt := by
  cases ins <;> rfl
/-- `LSInstr.preservesBelow` is preserved by `shift`. -/
theorem LSInstr.preservesBelow_shift (bound off : Nat) (ins : LSInstr) :
    (ins.shift off).preservesBelow bound = ins.preservesBelow bound := by cases ins <;> rfl
/-- `LSBlockValid` is monotone in `r` and antitone in `base`. -/
theorem lsBlockValid_mono {r₁ r₂ b₁ b₂ : Nat} (hr : r₁ ≤ r₂) (hb : b₂ ≤ b₁)
    {blk : List LSInstr} (h : LSBlockValid r₁ b₁ blk) : LSBlockValid r₂ b₂ blk := fun ins hins => by
  obtain ⟨hv, hnh, hp⟩ := h ins hins; refine ⟨LSInstr.valid_mono hr (Nat.le_refl _) ins hv, hnh, ?_⟩
  cases ins <;> simp only [LSInstr.preservesBelow, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢ <;> omega
private theorem lsBlockValid_shift_mem {r base off lim : Nat} {b : List LSInstr}
    (h : LSBlockValid r base b) (hlim : b.length + 1 + off ≤ lim) :
    ∀ ins ∈ b.map (LSInstr.shift off),
      ins.valid r lim = true ∧ ins.isNonHalt = true ∧ ins.preservesBelow base = true := by
  intro ins hins; obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hins; obtain ⟨hv, hnh, hp⟩ := h i₀ hi₀
  exact ⟨LSInstr.valid_mono (Nat.le_refl r) hlim _ (LSInstr.valid_shift i₀ hv),
    by rw [LSInstr.isNonHalt_shift]; exact hnh, by rw [LSInstr.preservesBelow_shift]; exact hp⟩
/-- `LSBlockValid` for `lsSeq`. -/
theorem lsBlockValid_seq {r base : Nat} {b₁ b₂ : List LSInstr}
    (h₁ : LSBlockValid r base b₁) (h₂ : LSBlockValid r base b₂) : LSBlockValid r base (lsSeq b₁ b₂) := by
  intro ins hins; rcases List.mem_append.mp hins with h | h
  · obtain ⟨hv, hnh, hp⟩ := h₁ ins h; exact ⟨LSInstr.valid_mono (Nat.le_refl r) (by simp) ins hv, hnh, hp⟩
  · exact lsBlockValid_shift_mem h₂ (by simp [lsSeq_length]; omega) ins h
/-- `LSBlockValid` for `lsIf`. -/
theorem lsBlockValid_if {r base : Nat} (hr : 1 ≤ r) {br : Nat → Nat → LSInstr}
    (hbr : ∀ n1 n2, (br n1 n2).valid r (max n1 n2 + 1) = true ∧
      (br n1 n2).isNonHalt = true ∧ (br n1 n2).preservesBelow base = true)
    {bT bE : List LSInstr} (hT : LSBlockValid r base bT) (hE : LSBlockValid r base bE) :
    LSBlockValid r base (lsIf br bT bE) := by
  intro ins hins; dsimp only [lsIf] at hins; simp only [List.mem_append, List.mem_singleton, List.mem_map] at hins
  rcases hins with ((rfl | h) | rfl) | h
  · obtain ⟨hv, hnh, hp⟩ := hbr 1 (1 + bT.length + 1)
    exact ⟨LSInstr.valid_mono (Nat.le_refl r) (by simp [lsIf_length]) _ hv, hnh, hp⟩
  · exact lsBlockValid_shift_mem hT (by simp [lsIf_length]; omega) ins (List.mem_map.mpr h)
  · exact ⟨by simp [lsJump, LSInstr.valid]; omega, rfl, rfl⟩
  · exact lsBlockValid_shift_mem hE (by simp [lsIf_length]; omega) ins (List.mem_map.mpr h)
/-- `LSBlockValid` for `lsIfEq`. -/
theorem lsBlockValid_ifEq {r base a b : Nat} (hr : 1 ≤ r) (ha : a < r) (hb : b < r)
    {bT bE : List LSInstr} (hT : LSBlockValid r base bT) (hE : LSBlockValid r base bE) :
    LSBlockValid r base (lsIfEq a b bT bE) :=
  lsBlockValid_if hr (fun _ _ => ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩) hT hE
/-- `LSBlockValid` for `lsIfLt`. -/
theorem lsBlockValid_ifLt {r base a b : Nat} (hr : 1 ≤ r) (ha : a < r) (hb : b < r)
    {bT bE : List LSInstr} (hT : LSBlockValid r base bT) (hE : LSBlockValid r base bE) :
    LSBlockValid r base (lsIfLt a b bT bE) :=
  lsBlockValid_if hr (fun _ _ => ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩) hT hE
/-- `LSBlockValid` for `lsIfInput`. -/
theorem lsBlockValid_ifInput {r base idxReg : Nat} (hr : 1 ≤ r) (ha : idxReg < r)
    {b1 b0 : List LSInstr} (h1 : LSBlockValid r base b1) (h0 : LSBlockValid r base b0) :
    LSBlockValid r base (lsIfInput idxReg b1 b0) :=
  lsBlockValid_if hr (fun _ _ => ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩) h1 h0
/-- `LSBlockValid` for `lsWhileLt`. -/
theorem lsBlockValid_whileLt {r base iReg boundReg : Nat} (hr : 1 ≤ r) (hi : iReg < r) (hb : boundReg < r)
    {body : List LSInstr} (hBody : LSBlockValid r base body) : LSBlockValid r base (lsWhileLt iReg boundReg body) := by
  intro ins hins; dsimp only [lsWhileLt] at hins
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at hins
  rcases hins with (rfl | h) | rfl
  · exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩
  · exact lsBlockValid_shift_mem hBody (by simp [lsWhileLt_length]) ins (List.mem_map.mpr h)
  · exact ⟨by simp [lsJump, LSInstr.valid]; omega, rfl, rfl⟩
/-- `LSBlockAt` extraction for the `then` branch of `lsIf`. -/
theorem lsBlockAt_if_then {P : List LSInstr} {off : Nat} {br : Nat → Nat → LSInstr}
    {bT bE : List LSInstr} (h : LSBlockAt P off (lsIf br bT bE)) : LSBlockAt P (off + 1) bT :=
  ⟨by have := h.1; simp at this; omega, fun i hi => by
    have h1 := h.2 (1 + i) (by simp; omega); rw [show off + (1 + i) = off + 1 + i by omega] at h1
    let blk := lsIf br bT bE
    have hget := getElem_eq_of_getElem? (l := blk) (i := 1 + i) (by simp [blk]; omega) (by
      dsimp only [blk, lsIf]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some])
    change P[off + 1 + i]? = some (blk[1 + i]'(by simp [blk]; omega) |>.shift off) at h1
    rwa [hget, LSInstr.shift_shift, Nat.add_comm 1 off] at h1⟩
/-- `LSBlockAt` extraction for the `else` branch of `lsIf`. -/
theorem lsBlockAt_if_else {P : List LSInstr} {off : Nat} {br : Nat → Nat → LSInstr}
    {bT bE : List LSInstr} (h : LSBlockAt P off (lsIf br bT bE)) :
    LSBlockAt P (off + 1 + bT.length + 1) bE :=
  ⟨by have := h.1; simp at this; omega, fun i hi => by
    have h1 := h.2 (1 + bT.length + 1 + i) (by simp; omega)
    rw [show off + (1 + bT.length + 1 + i) = off + 1 + bT.length + 1 + i by omega] at h1
    let blk := lsIf br bT bE
    have hget := getElem_eq_of_getElem? (l := blk) (i := 1 + bT.length + 1 + i) (by simp [blk]; omega) (by
      dsimp only [blk, lsIf]
      have hpre : ([br 1 (1 + bT.length + 1)] ++ bT.map (LSInstr.shift 1) ++
          [lsJump (1 + bT.length + 1 + bE.length)]).length = 1 + bT.length + 1 := by simp; omega
      rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some])
    change P[off + 1 + bT.length + 1 + i]? =
      some (blk[1 + bT.length + 1 + i]'(by simp [blk]; omega) |>.shift off) at h1
    rwa [hget, LSInstr.shift_shift, show 1 + bT.length + 1 + off = off + 1 + bT.length + 1 by omega] at h1⟩
/-- `LSBlockAt` extraction for the body of `lsWhileLt`. -/
theorem lsBlockAt_whileLt_body {P : List LSInstr} {off iReg bReg : Nat} {body : List LSInstr}
    (h : LSBlockAt P off (lsWhileLt iReg bReg body)) : LSBlockAt P (off + 1) body :=
  ⟨by have := h.1; simp at this; omega, fun i hi => by
    have h1 := h.2 (1 + i) (by simp; omega); rw [show off + (1 + i) = off + 1 + i by omega] at h1
    let blk := lsWhileLt iReg bReg body
    have hget := getElem_eq_of_getElem? (l := blk) (i := 1 + i) (by simp [blk]; omega) (by
      dsimp only [blk, lsWhileLt]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
        List.length_singleton, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some])
    change P[off + 1 + i]? = some (blk[1 + i]'(by simp [blk]; omega) |>.shift off) at h1
    rwa [hget, LSInstr.shift_shift, Nat.add_comm 1 off] at h1⟩
/-- Generic reachability rule for `lsIf` when `br` branches to `n1` on `cond` and `n2` otherwise. -/
theorem lsReaches_if {P : List LSInstr} {r B off : Nat} {x : Word}
    {br : Nat → Nat → LSInstr} {cond : Bool} {bT bE : List LSInstr} {regs regs' : Nat → Nat}
    (hAt : LSBlockAt P off (lsIf br bT bE)) (hExit : off + (lsIf br bT bE).length < P.length)
    (hBr : ∀ n1 n2, (br n1 n2).shift off = br (n1 + off) (n2 + off) ∧
      lsExecInstr P.length r B x off regs (br (n1 + off) (n2 + off)) =
        (if (if cond then n1 + off else n2 + off) < P.length
         then (if cond then n1 + off else n2 + off) else off, regs))
    (hT : cond = true → LSReaches P r B x (off + 1) regs (off + 1 + bT.length) regs')
    (hE : cond = false →
      LSReaches P r B x (off + 1 + bT.length + 1) regs (off + (lsIf br bT bE).length) regs') :
    LSReaches P r B x off regs (off + (lsIf br bT bE).length) regs' := by
  have hlen : (lsIf br bT bE).length = 1 + bT.length + 1 + bE.length := lsIf_length br bT bE
  obtain ⟨hsh, hexec⟩ := hBr 1 (1 + bT.length + 1)
  have hp0 : P[off]? = some (br (1 + off) (1 + bT.length + 1 + off)) := by
    have := hAt.2 0 (by simp); simpa [lsIf, hsh] using this
  cases hc : cond
  case true =>
      have hs1 : LSReaches P r B x off regs (off + 1) regs := lsReaches_step (by
        change (match P[off]? with | none => (off, regs) | some ins => lsExecInstr P.length r B x off regs ins) = _
        rw [hp0]; dsimp only; rw [hexec, hc]; simp only [↓reduceIte]; split_ifs <;> exact Prod.ext (by omega) rfl)
      have hjmp : P[off + 1 + bT.length]? = some (lsJump (off + (lsIf br bT bE).length)) := by
        have h1 := hAt.2 (1 + bT.length) (by rw [hlen]; omega)
        rw [show off + (1 + bT.length) = off + 1 + bT.length by omega] at h1
        have hget := getElem_eq_of_getElem? (l := lsIf br bT bE) (i := 1 + bT.length) (by rw [hlen]; omega) (by
          dsimp only [lsIf]
          have hpre : ([br 1 (1 + bT.length + 1)] ++ bT.map (LSInstr.shift 1)).length = 1 + bT.length := by simp; omega
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
            hpre, Nat.sub_self, List.getElem?_cons_zero])
        rw [hget] at h1; simpa [lsJump, LSInstr.shift, LSInstr.mapTarget, hlen, Nat.add_comm] using h1
      have hs2 : LSReaches P r B x (off + 1 + bT.length) regs' (off + (lsIf br bT bE).length) regs' :=
        lsReaches_step (by
          dsimp only [lsStepState]; rw [hjmp]; dsimp only [lsJump, lsExecInstr]; simp only [hExit, ↓reduceIte])
      exact lsReaches_trans hs1 (lsReaches_trans (hT hc) hs2)
  case false =>
      have hs1 : LSReaches P r B x off regs (off + 1 + bT.length + 1) regs := lsReaches_step (by
        change (match P[off]? with | none => (off, regs) | some ins => lsExecInstr P.length r B x off regs ins) = _
        rw [hp0]; dsimp only; rw [hexec, hc]; simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> exact Prod.ext (by omega) rfl)
      exact lsReaches_trans hs1 (hE hc)
/-- Reachability rule for `lsIfEq`. -/
theorem lsReaches_ifEq {P : List LSInstr} {r B off a b : Nat} {x : Word}
    {bT bE : List LSInstr} {regs regs' : Nat → Nat}
    (hAt : LSBlockAt P off (lsIfEq a b bT bE))
    (hExit : off + (lsIfEq a b bT bE).length < P.length)
    (hT : regs a = regs b → LSReaches P r B x (off + 1) regs (off + 1 + bT.length) regs')
    (hE : regs a ≠ regs b →
      LSReaches P r B x (off + 1 + bT.length + 1) regs (off + (lsIfEq a b bT bE).length) regs') :
    LSReaches P r B x off regs (off + (lsIfEq a b bT bE).length) regs' :=
  lsReaches_if (cond := decide (regs a = regs b)) hAt hExit
    (fun _ _ => ⟨rfl, by dsimp only [lsExecInstr]; cases Decidable.em (regs a = regs b) <;> simp [*]⟩)
    (fun h => hT (of_decide_eq_true h)) (fun h => hE (of_decide_eq_false h))
/-- Reachability rule for `lsIfLt`. -/
theorem lsReaches_ifLt {P : List LSInstr} {r B off a b : Nat} {x : Word}
    {bT bE : List LSInstr} {regs regs' : Nat → Nat}
    (hAt : LSBlockAt P off (lsIfLt a b bT bE))
    (hExit : off + (lsIfLt a b bT bE).length < P.length)
    (hT : regs a < regs b → LSReaches P r B x (off + 1) regs (off + 1 + bT.length) regs')
    (hE : ¬(regs a < regs b) →
      LSReaches P r B x (off + 1 + bT.length + 1) regs (off + (lsIfLt a b bT bE).length) regs') :
    LSReaches P r B x off regs (off + (lsIfLt a b bT bE).length) regs' :=
  lsReaches_if (cond := decide (regs a < regs b)) hAt hExit
    (fun _ _ => ⟨rfl, by dsimp only [lsExecInstr]; cases Decidable.em (regs a < regs b) <;> simp [*]⟩)
    (fun h => hT (of_decide_eq_true h)) (fun h => hE (of_decide_eq_false h))
/-- Reachability rule for `lsIfInput`. -/
theorem lsReaches_ifInput {P : List LSInstr} {r B off a : Nat} {x : Word}
    {b1 b0 : List LSInstr} {regs regs' : Nat → Nat}
    (hAt : LSBlockAt P off (lsIfInput a b1 b0)) (hExit : off + (lsIfInput a b1 b0).length < P.length)
    (h1 : OracleCircuit.lookup x (regs a) = true → LSReaches P r B x (off + 1) regs (off + 1 + b1.length) regs')
    (h0 : OracleCircuit.lookup x (regs a) = false →
      LSReaches P r B x (off + 1 + b1.length + 1) regs (off + (lsIfInput a b1 b0).length) regs') :
    LSReaches P r B x off regs (off + (lsIfInput a b1 b0).length) regs' :=
  lsReaches_if (cond := OracleCircuit.lookup x (regs a)) hAt hExit (fun _ _ => ⟨rfl, rfl⟩) h1 h0
/-- Induction rule for `lsWhileLt`. -/
theorem lsReaches_whileLt {P : List LSInstr} {r B off iReg bReg : Nat} {x : Word} {body : List LSInstr}
    (hAt : LSBlockAt P off (lsWhileLt iReg bReg body)) (hExit : off + (lsWhileLt iReg bReg body).length < P.length)
    (Inv Post : (Nat → Nat) → Prop)
    (hStep : ∀ regs, Inv regs → regs iReg < regs bReg →
      ∃ regs', LSReaches P r B x (off + 1) regs (off + 1 + body.length) regs' ∧
        Inv regs' ∧ regs' bReg - regs' iReg < regs bReg - regs iReg)
    (hDone : ∀ regs, Inv regs → ¬(regs iReg < regs bReg) → Post regs) :
    ∀ regs, Inv regs →
      ∃ regs', LSReaches P r B x off regs (off + (lsWhileLt iReg bReg body).length) regs' ∧ Post regs' := by
  have h0 : P[off]? = some (.branchLt iReg bReg (1 + off) (1 + body.length + 1 + off)) := by
    have := hAt.2 0 (by simp); simpa [lsWhileLt, LSInstr.shift, LSInstr.mapTarget] using this
  have hback : P[off + 1 + body.length]? = some (lsJump off) := by
    have h1 := hAt.2 (1 + body.length) (by simp)
    rw [show off + (1 + body.length) = off + 1 + body.length by omega] at h1
    let blk := lsWhileLt iReg bReg body
    have hget : blk[1 + body.length]'(by simp [blk]) = lsJump 0 := getElem_eq_of_getElem? (by simp [blk]) (by
      dsimp only [blk, lsWhileLt]
      have hpre : ([LSInstr.branchLt iReg bReg 1 (1 + body.length + 1)] ++
          body.map (LSInstr.shift 1)).length = 1 + body.length := by simp; omega
      rw [List.getElem?_append_right (by omega), hpre, Nat.sub_self, List.getElem?_cons_zero])
    change P[off + 1 + body.length]? = some (blk[1 + body.length]'(by simp [blk]) |>.shift off) at h1
    rw [hget] at h1; simpa [lsJump, LSInstr.shift, LSInstr.mapTarget, Nat.add_comm] using h1
  have hlen : (lsWhileLt iReg bReg body).length = 1 + body.length + 1 := lsWhileLt_length _ _ _
  have haux : ∀ k regs, Inv regs → regs bReg - regs iReg ≤ k →
      ∃ regs', LSReaches P r B x off regs (off + (lsWhileLt iReg bReg body).length) regs' ∧ Post regs' := fun k => by
    induction k with
    | zero =>
        intro regs hInv hle; have hnotlt : ¬(regs iReg < regs bReg) := by omega
        refine ⟨regs, lsReaches_step ?_, hDone regs hInv hnotlt⟩
        dsimp only [lsStepState]; rw [h0]; dsimp only [lsExecInstr]
        simp only [hnotlt, ↓reduceIte, hExit,
          show 1 + body.length + 1 + off = off + (lsWhileLt iReg bReg body).length by omega]
    | succ k ih =>
        intro regs hInv hle; rcases Decidable.em (regs iReg < regs bReg) with hlt | hge
        · obtain ⟨regs₁, hBody, hInv₁, _⟩ := hStep regs hInv hlt
          have hs1 : LSReaches P r B x off regs (off + 1) regs := lsReaches_step (by
            dsimp only [lsStepState]; rw [h0]; dsimp only [lsExecInstr]
            simp only [hlt, ↓reduceIte, show 1 + off = off + 1 by omega, show off + 1 < P.length by omega])
          have hs2 : LSReaches P r B x (off + 1 + body.length) regs₁ off regs₁ := lsReaches_step (by
            dsimp only [lsStepState]; rw [hback]; dsimp only [lsJump, lsExecInstr]
            simp only [↓reduceIte, show off < P.length by omega])
          obtain ⟨regs₂, hRest, hPost⟩ := ih regs₁ hInv₁ (by omega)
          exact ⟨regs₂, lsReaches_trans hs1 (lsReaches_trans hBody (lsReaches_trans hs2 hRest)), hPost⟩
        · refine ⟨regs, lsReaches_step ?_, hDone regs hInv hge⟩
          dsimp only [lsStepState]; rw [h0]; dsimp only [lsExecInstr]
          simp only [hge, ↓reduceIte, hExit,
            show 1 + body.length + 1 + off = off + (lsWhileLt iReg bReg body).length by omega]
  intro regs hInv; exact haux (regs bReg - regs iReg) regs hInv (Nat.le_refl _)
/-- Single non-branching step lemma for `[ins]` at `off` targeting `1`. -/
theorem lsReaches_det1 {P : List LSInstr} {r B off : Nat} {x : Word} {ins : LSInstr} {regs regs' : Nat → Nat}
    (hAt : LSBlockAt P off [ins]) (_hExit : off + 1 < P.length)
    (hStep : lsExecInstr P.length r B x off regs (ins.shift off) = (off + 1, regs')) :
    LSReaches P r B x off regs (off + 1) regs' :=
  lsReaches_step (by have h0 : P[off]? = some (ins.shift off) := by have := hAt.2 0 (by simp); simpa using this
                     dsimp only [lsStepState]; rw [h0]; exact hStep)
/-- Single-step reachability for `.setConst`. -/
theorem lsReaches_setConst {P : List LSInstr} {r B off dst val : Nat} {x : Word} {regs : Nat → Nat}
    (hAt : LSBlockAt P off [.setConst dst val 1]) (hExit : off + 1 < P.length) :
    LSReaches P r B x off regs (off + 1) (updateReg r B regs dst val) :=
  lsReaches_det1 hAt hExit (by simp [LSInstr.shift, LSInstr.mapTarget, lsExecInstr, Nat.add_comm 1 off, hExit])
/-- Single-step reachability for `.setLen`. -/
theorem lsReaches_setLen {P : List LSInstr} {r B off dst : Nat} {x : Word} {regs : Nat → Nat}
    (hAt : LSBlockAt P off [.setLen dst 1]) (hExit : off + 1 < P.length) :
    LSReaches P r B x off regs (off + 1) (updateReg r B regs dst x.length) :=
  lsReaches_det1 hAt hExit (by simp [LSInstr.shift, LSInstr.mapTarget, lsExecInstr, Nat.add_comm 1 off, hExit])
/-- Single-step reachability for `.copy`. -/
theorem lsReaches_copy {P : List LSInstr} {r B off dst src : Nat} {x : Word} {regs : Nat → Nat}
    (hAt : LSBlockAt P off [.copy dst src 1]) (hExit : off + 1 < P.length) :
    LSReaches P r B x off regs (off + 1) (updateReg r B regs dst (regs src)) :=
  lsReaches_det1 hAt hExit (by simp [LSInstr.shift, LSInstr.mapTarget, lsExecInstr, Nat.add_comm 1 off, hExit])
/-- Single-step reachability for `.inc`. -/
theorem lsReaches_inc {P : List LSInstr} {r B off dst : Nat} {x : Word} {regs : Nat → Nat}
    (hAt : LSBlockAt P off [.inc dst 1]) (hExit : off + 1 < P.length) :
    LSReaches P r B x off regs (off + 1) (updateReg r B regs dst (regs dst + 1)) :=
  lsReaches_det1 hAt hExit (by simp [LSInstr.shift, LSInstr.mapTarget, lsExecInstr, Nat.add_comm 1 off, hExit])
/-- Single-step reachability for `.add`. -/
theorem lsReaches_add {P : List LSInstr} {r B off dst a b : Nat} {x : Word} {regs : Nat → Nat}
    (hAt : LSBlockAt P off [.add dst a b 1]) (hExit : off + 1 < P.length) :
    LSReaches P r B x off regs (off + 1) (updateReg r B regs dst (regs a + regs b)) :=
  lsReaches_det1 hAt hExit (by simp [LSInstr.shift, LSInstr.mapTarget, lsExecInstr, Nat.add_comm 1 off, hExit])
/-- Single-step reachability for `.mul`. -/
theorem lsReaches_mul {P : List LSInstr} {r B off dst a b : Nat} {x : Word} {regs : Nat → Nat}
    (hAt : LSBlockAt P off [.mul dst a b 1]) (hExit : off + 1 < P.length) :
    LSReaches P r B x off regs (off + 1) (updateReg r B regs dst (regs a * regs b)) :=
  lsReaches_det1 hAt hExit (by simp [LSInstr.shift, LSInstr.mapTarget, lsExecInstr, Nat.add_comm 1 off, hExit])
/-- Single-step reachability for `.divMod` (non-zero divisor). -/
theorem lsReaches_divMod {P : List LSInstr} {r B off dstQ dstR a b : Nat} {x : Word} {regs : Nat → Nat}
    (hAt : LSBlockAt P off [.divMod dstQ dstR a b 1]) (hExit : off + 1 < P.length) (hb : regs b ≠ 0) :
    LSReaches P r B x off regs (off + 1)
      (updateReg r B (updateReg r B regs dstQ (regs a / regs b)) dstR (regs a % regs b)) :=
  lsReaches_det1 hAt hExit
    (by simp [LSInstr.shift, LSInstr.mapTarget, lsExecInstr, hb, Nat.add_comm 1 off, hExit])
/-- Wraps a single-exit `LSBlock` `b` that writes `0` or `1` to `outReg` into a full halting `LSMachine`. -/
def lsBlockToMachine (r spaceExp outReg tmpReg : Nat) (b : List LSInstr) : LSMachine :=
  let L := b.length
  { numRegs := r, spaceExp := spaceExp
    prog := b ++ [.setConst tmpReg 1 (L + 1), .branchEq outReg tmpReg (L + 2) (L + 3), .halt true, .halt false] }
/-- `lsBlockToMachine` produces a well-formed `LSMachine`. -/
theorem lsBlockToMachine_wf {r spaceExp outReg tmpReg : Nat} (hk : 1 ≤ spaceExp) (hout : outReg < r)
    (htmp : tmpReg < r) {b : List LSInstr} (hb : LSBlockValid r 0 b) :
    (lsBlockToMachine r spaceExp outReg tmpReg b).WellFormed := by
  refine ⟨by simp [lsBlockToMachine], hk, fun ins hins => ?_⟩
  dsimp only [lsBlockToMachine] at hins ⊢
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with h1 | rfl | rfl | rfl | rfl
  · exact LSInstr.valid_mono (Nat.le_refl r) (by simp) ins (hb ins h1).1
  · simp [LSInstr.valid, htmp]
  · simp [LSInstr.valid, hout, htmp]
  · rfl
  · rfl
/-- If `b` deterministically reaches exit with `regs' outReg = if ans then 1 else 0`, then
`lsBlockToMachine` halts with `ans`. -/
theorem lsBlockToMachine_halts {r spaceExp outReg tmpReg : Nat} (hk : 1 ≤ spaceExp)
    (hout : outReg < r) (htmp : tmpReg < r) (hne : outReg ≠ tmpReg) {b : List LSInstr} (hb : LSBlockValid r 0 b)
    (x : Word) {regs0 regs1 : Nat → Nat} (hregs0 : ValidRegs (lsRegBound spaceExp x.length) r regs0) (ans : Bool)
    (hreach : LSReaches (lsBlockToMachine r spaceExp outReg tmpReg b).prog r
      (lsRegBound spaceExp x.length) x 0 regs0 b.length regs1)
    (houtVal : regs1 outReg = if ans then 1 else 0) :
    lsHaltsWithFrom (lsBlockToMachine r spaceExp outReg tmpReg b) x
      (encodeCfg (lsRegBound spaceExp x.length) r 0 regs0) ans := by
  let M := lsBlockToMachine r spaceExp outReg tmpReg b; have hM := lsBlockToMachine_wf hk hout htmp hb
  let B := lsRegBound spaceExp x.length; have hB2 : 2 ≤ B := Nat.le_trans (by omega) (lsRegBound_ge_add_two hk x.length)
  let L := b.length; have hplen : M.prog.length = L + 4 := by simp [M, lsBlockToMachine, L]
  have hpL : M.prog[L]? = some (.setConst tmpReg 1 (L + 1)) := by simp [M, lsBlockToMachine, L]
  have hpL1 : M.prog[L + 1]? = some (.branchEq outReg tmpReg (L + 2) (L + 3)) := by simp [M, lsBlockToMachine, L]
  let regs2 := updateReg r B regs1 tmpReg 1
  have hs1 : LSReaches M.prog r B x L regs1 (L + 1) regs2 := lsReaches_step (by
    dsimp only [lsStepState]; rw [hpL]; dsimp only [lsExecInstr, regs2]; simp [hplen])
  have htmp2 : regs2 tmpReg = 1 := by dsimp only [regs2]; rw [updateReg_same htmp, Nat.mod_eq_of_lt (by omega)]
  have hout2 : regs2 outReg = if ans then 1 else 0 := by dsimp only [regs2]; rw [updateReg_ne hne, houtVal]
  cases ans with
  | true =>
      have hs2 : LSReaches M.prog r B x (L + 1) regs2 (L + 2) regs2 := lsReaches_step (by
        dsimp only [lsStepState]; rw [hpL1]; dsimp only [lsExecInstr]; simp [hout2, htmp2, hplen])
      obtain ⟨t, ht⟩ := lsReaches_trans hreach (lsReaches_trans hs1 hs2)
      change lsRunState M.prog M.numRegs (lsRegBound M.spaceExp x.length) x (0, regs0) t = (L + 2, regs2) at ht
      exact lsHaltsWithFrom_of_runState M hM x (by omega) hregs0 true t
        (by dsimp only; rw [ht]; simp [M, lsBlockToMachine, L])
  | false =>
      have hs2 : LSReaches M.prog r B x (L + 1) regs2 (L + 3) regs2 := lsReaches_step (by
        dsimp only [lsStepState]; rw [hpL1]; dsimp only [lsExecInstr]; simp [hout2, htmp2, hplen])
      obtain ⟨t, ht⟩ := lsReaches_trans hreach (lsReaches_trans hs1 hs2)
      change lsRunState M.prog M.numRegs (lsRegBound M.spaceExp x.length) x (0, regs0) t = (L + 3, regs2) at ht
      exact lsHaltsWithFrom_of_runState M hM x (by omega) hregs0 false t
        (by dsimp only; rw [ht]; simp [M, lsBlockToMachine, L])
/-- `LSBlockAt` holds at offset `0` for `b` inside `lsBlockToMachine`. -/
theorem lsBlockAt_toMachine (r spaceExp outReg tmpReg : Nat) (b : List LSInstr) :
    LSBlockAt (lsBlockToMachine r spaceExp outReg tmpReg b).prog 0 b :=
  ⟨by simp [lsBlockToMachine], fun i hi => by
    have hsh : ∀ ins : LSInstr, ins.shift 0 = ins := fun ins => by cases ins <;> simp [LSInstr.shift, LSInstr.mapTarget]
    simp only [Nat.zero_add, lsBlockToMachine, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hsh]⟩

/-- Frame-preserving deterministic `LS` bit oracle. -/
structure LSBitOracle (pred : Word → (Nat → Nat) → Nat → Bool) where
  -- Number of scratch registers required above `baseReg`.
  scratch : Nat
  -- Minimum space exponent `k` ensuring zero arithmetic overflow when `B ≥ (n + 2)^k`.
  minExp : Nat
  -- Builds the single-exit `LSBlock` for `(baseReg, idxReg, outReg)`.
  build : (baseReg idxReg outReg : Nat) → List LSInstr
  -- Structural validity of the built block.
  valid : ∀ (baseReg idxReg outReg : Nat), idxReg < baseReg → outReg < baseReg →
    LSBlockValid (baseReg + scratch) 0 (build baseReg idxReg outReg)
  -- Exact deterministic semantics preserving all registers `< baseReg` other than `outReg`.
  spec : ∀ (baseReg idxReg outReg r B : Nat) (x : Word) (P : List LSInstr) (off : Nat)
    (regs : Nat → Nat),
    idxReg < baseReg → outReg < baseReg → baseReg + scratch ≤ r →
    lsRegBound minExp x.length ≤ B → ValidRegs B r regs →
    LSBlockAt P off (build baseReg idxReg outReg) →
    off + (build baseReg idxReg outReg).length < P.length →
    ∃ regs',
      LSReaches P r B x off regs (off + (build baseReg idxReg outReg).length) regs' ∧
      ValidRegs B r regs' ∧
      regs' outReg = (if pred x regs (regs idxReg) then 1 else 0) ∧
      ∀ j < baseReg, j ≠ outReg → regs' j = regs j
/-- Input word `X₀` as an `LSBitOracle` (`OracleCircuit.lookup x idx`). -/
def lsInputOracle : LSBitOracle (fun x _ idx => OracleCircuit.lookup x idx) where
  scratch := 0; minExp := 1
  build := fun _ idxReg outReg => lsIfInput idxReg [.setConst outReg 1 1] [.setConst outReg 0 1]
  valid := fun _ _ _ _ _ => lsBlockValid_ifInput (by omega) (by omega)
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩)
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩)
  spec := fun _ idxReg outReg r B x P off regs _ ho hr hB hregs hAt hExit => by
    have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two (Nat.le_refl 1) x.length) hB)
    let ans := OracleCircuit.lookup x (regs idxReg); let regs' := updateReg r B regs outReg (if ans then 1 else 0)
    refine ⟨regs', ?_, validRegs_updateReg (by omega) hregs _ _,
      by dsimp only [regs']; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by split <;> omega)],
      fun j _ hne => updateReg_ne hne regs⟩
    refine lsReaches_ifInput hAt hExit
      (fun h1 => by
        simpa [regs', ans, h1] using lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs)
          (lsBlockAt_if_then hAt) (by simp [lsIfInput] at hExit; omega))
      (fun h0 => by
        have hr0 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs)
          (lsBlockAt_if_else hAt) (by simp [lsIfInput] at hExit; omega)
        simpa [regs', ans, h0, lsIfInput_length, Nat.add_assoc] using hr0)
/-- Constant-false `LSBitOracle` (for unused string variables `U ≠ 0`). -/
def lsFalseOracle : LSBitOracle (fun _ _ _ => false) where
  scratch := 0; minExp := 1; build := fun _ _ outReg => [.setConst outReg 0 1]
  valid := fun _ _ _ _ _ _ h => by
    rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩
  spec := fun _ _ outReg r B x P off regs _ ho hr hB hregs hAt hExit => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    exact ⟨updateReg r B regs outReg 0, lsReaches_setConst hAt hExit, validRegs_updateReg hB0 hregs _ _,
      by rw [updateReg_same (by omega), Nat.zero_mod]; rfl, fun j _ hne => updateReg_ne hne regs⟩
/-- Inner edge-search loop body for `lsEvalPathBlock`. -/
def lsEvalPathInner {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : LSBitOracle ePred) (base regA : Nat) : List LSInstr :=
  let rOne := base + 1; let rCur := base + 5; let rW := base + 6
  let rEidx := base + 7; let rBit := base + 8
  lsSeq [.mul rEidx rCur regA 1]
    (lsSeq [.add rEidx rEidx rW 1]
      (lsSeq (eOracle.build (base + 9) rEidx rBit)
        (lsIfEq rBit rOne (lsSeq [.copy rCur rW 1] [.copy rW regA 1]) [.inc rW 1])))
/-- Length of `lsEvalPathInner`. -/
@[simp] theorem lsEvalPathInner_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : LSBitOracle ePred) (base regA : Nat) :
    (lsEvalPathInner eOracle base regA).length =
      1 + 1 + (eOracle.build (base + 9) (base + 7) (base + 8)).length + 5 := by
  simp [lsEvalPathInner, lsSeq_length, lsIfEq_length]; omega
/-- Outer step loop body for `lsEvalPathBlock`. -/
def lsEvalPathOuter {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : LSBitOracle ePred) (base regA : Nat) : List LSInstr :=
  let rStep := base + 4; let rW := base + 6
  lsSeq [.setConst rW 0 1]
    (lsSeq (lsWhileLt rW regA (lsEvalPathInner eOracle base regA)) [.inc rStep 1])
/-- Length of `lsEvalPathOuter`. -/
@[simp] theorem lsEvalPathOuter_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : LSBitOracle ePred) (base regA : Nat) :
    (lsEvalPathOuter eOracle base regA).length =
      4 + (lsEvalPathInner eOracle base regA).length := by
  simp [lsEvalPathOuter, lsSeq_length, lsWhileLt_length]; omega
/-- Loop wrapper branch of `lsEvalPathMain`. -/
def lsEvalPathLoop {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : LSBitOracle ePred) (base regA outReg : Nat) : List LSInstr :=
  let rT := base + 2; let rV := base + 3; let rStep := base + 4; let rCur := base + 5
  lsSeq [.setConst rCur 0 1]
    (lsSeq [.setConst rStep 0 1]
      (lsSeq (lsWhileLt rStep rT (lsEvalPathOuter eOracle base regA))
        (lsIfEq rCur rV [.setConst outReg 1 1] [.setConst outReg 0 1])))
/-- Length of `lsEvalPathLoop`. -/
@[simp] theorem lsEvalPathLoop_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : LSBitOracle ePred) (base regA outReg : Nat) :
    (lsEvalPathLoop eOracle base regA outReg).length =
      8 + (lsEvalPathOuter eOracle base regA).length := by
  simp [lsEvalPathLoop, lsSeq_length, lsWhileLt_length, lsIfEq_length]; omega
/-- Non-zero vertex main branch of `lsEvalPathBlock`. -/
def lsEvalPathMain {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : LSBitOracle ePred) (base regA regS regIdx outReg : Nat) : List LSInstr :=
  let rT := base + 2; let rV := base + 3
  lsSeq [.divMod rT rV regIdx regA 1]
    (lsIfLt regS rT [.setConst outReg 0 1] (lsEvalPathLoop eOracle base regA outReg))
/-- Length of `lsEvalPathMain`. -/
@[simp] theorem lsEvalPathMain_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : LSBitOracle ePred) (base regA regS regIdx outReg : Nat) :
    (lsEvalPathMain eOracle base regA regS regIdx outReg).length =
      4 + (lsEvalPathLoop eOracle base regA outReg).length := by
  simp [lsEvalPathMain, lsSeq_length, lsIfLt_length]; omega
/-- Deterministic `O(log n)`-space `LSBlock` computing bit `idx` of `evalPath e a s`. -/
def lsEvalPathBlock {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : LSBitOracle ePred) (base regA regS regIdx outReg : Nat) : List LSInstr :=
  let rZero := base; let rOne := base + 1
  lsSeq [.setConst rZero 0 1]
    (lsSeq [.setConst rOne 1 1]
      (lsIfEq regA rZero [.setConst outReg 0 1]
        (lsEvalPathMain eOracle base regA regS regIdx outReg)))
/-- Length of `lsEvalPathBlock`. -/
@[simp] theorem lsEvalPathBlock_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : LSBitOracle ePred) (base regA regS regIdx outReg : Nat) :
    (lsEvalPathBlock eOracle base regA regS regIdx outReg).length =
      5 + (lsEvalPathMain eOracle base regA regS regIdx outReg).length := by
  simp [lsEvalPathBlock, lsSeq_length, lsIfEq_length]; omega
/-- `lsEvalPathBlock` is valid over `base + 9 + eOracle.scratch` registers. -/
theorem lsEvalPathBlock_valid {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : LSBitOracle ePred) {base regA regS regIdx outReg : Nat}
    (hA : regA < base) (hS : regS < base) (hIdx : regIdx < base) (hOut : outReg < base) :
    LSBlockValid (base + 9 + eOracle.scratch) 0
      (lsEvalPathBlock eOracle base regA regS regIdx outReg) := by
  let R := base + 9 + eOracle.scratch; have hR1 : 1 ≤ R := by omega
  have hS1 : ∀ ins : LSInstr, ins.valid R 2 = true → ins.isNonHalt = true → LSBlockValid R 0 [ins] :=
    fun ins h1 h2 i hi => by
      rcases List.mem_singleton.mp hi with rfl; exact ⟨h1, h2, by cases i <;> simp [LSInstr.preservesBelow]⟩
  have hV : ∀ ins : LSInstr, ins.valid R 2 = true → ins.isNonHalt = true → LSBlockValid R 0 [ins] := hS1
  have hE := lsBlockValid_mono (Nat.le_refl R) (Nat.le_refl 0)
    (eOracle.valid (base + 9) (base + 7) (base + 8) (by omega) (by omega))
  dsimp only [lsEvalPathBlock, lsEvalPathMain, lsEvalPathLoop, lsEvalPathOuter, lsEvalPathInner]
  refine lsBlockValid_seq (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl)
    (lsBlockValid_seq (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl) ?_)
  refine lsBlockValid_ifEq hR1 (by omega) (by omega) (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl) ?_
  refine lsBlockValid_seq (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl) ?_
  refine lsBlockValid_ifLt hR1 (by omega) (by omega) (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl) ?_
  refine lsBlockValid_seq (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl)
    (lsBlockValid_seq (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl) (lsBlockValid_seq ?_ ?_))
  · refine lsBlockValid_whileLt hR1 (by omega) (by omega)
      (lsBlockValid_seq (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl) (lsBlockValid_seq ?_
        (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl)))
    refine lsBlockValid_whileLt hR1 (by omega) (by omega) (lsBlockValid_seq
      (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl) (lsBlockValid_seq
        (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl) (lsBlockValid_seq hE ?_)))
    exact lsBlockValid_ifEq hR1 (by omega) (by omega) (lsBlockValid_seq
      (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl) (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl))
      (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl)
  · exact lsBlockValid_ifEq hR1 (by omega) (by omega)
      (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl) (hS1 _ (by simp [LSInstr.valid, R]; omega) rfl)
/-- Exact deterministic correctness of `lsEvalPathBlock`: computes
`OracleCircuit.lookup (evalPath e a s) idx` in `O(log n)` space whenever `a * a < B`, `s + 1 < B`,
and `ePred` agrees with `e` on `< a * a`. -/
theorem lsEvalPathBlock_spec {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : LSBitOracle ePred)
    {base regA regS regIdx outReg r B : Nat} {x e : Word} {P : List LSInstr} {off : Nat} {regs : Nat → Nat}
    (hA : regA < base) (hS : regS < base) (hIdx : regIdx < base) (hOut : outReg < base)
    (_hOutA : outReg ≠ regA) (_hOutS : outReg ≠ regS)
    (hr : base + 9 + eOracle.scratch ≤ r) (hB_orc : lsRegBound eOracle.minExp x.length ≤ B) (hB2 : 2 ≤ B)
    (hAa : regs regA * regs regA < B) (hS1 : regs regS + 1 < B) (hregs : ValidRegs B r regs)
    (heAgree : ∀ (rg : Nat → Nat) (k : Nat),
      (∀ j < base, j ≠ outReg → rg j = regs j) → k < regs regA * regs regA → ePred x rg k = OracleCircuit.lookup e k)
    (hAt : LSBlockAt P off (lsEvalPathBlock eOracle base regA regS regIdx outReg))
    (hExit : off + (lsEvalPathBlock eOracle base regA regS regIdx outReg).length < P.length) :
    ∃ regs', LSReaches P r B x off regs (off + (lsEvalPathBlock eOracle base regA regS regIdx outReg).length) regs' ∧
      ValidRegs B r regs' ∧
      regs' outReg = (if OracleCircuit.lookup (evalPath e (regs regA) (regs regS)) (regs regIdx) then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → regs' j = regs j := by
  have hB0 : 0 < B := by omega
  set a := regs regA; set s := regs regS; set idx := regs regIdx
  let rZero := base; let rOne := base + 1; let rT := base + 2; let rV := base + 3
  let rStep := base + 4; let rCur := base + 5; let rW := base + 6; let rEidx := base + 7; let rBit := base + 8
  set bMain := lsEvalPathMain eOracle base regA regS regIdx outReg
  set bIfA := lsIfEq regA rZero [.setConst outReg 0 1] bMain
  have hAtIfA : LSBlockAt P (off + 2) bIfA := lsBlockAt_seq_right (lsBlockAt_seq_right hAt)
  have hLenBlock : (lsEvalPathBlock eOracle base regA regS regIdx outReg).length = 2 + bIfA.length := by
    have hm : (lsEvalPathMain eOracle base regA regS regIdx outReg).length = bMain.length := rfl
    dsimp only [bIfA]; rw [lsEvalPathBlock_length, lsIfEq_length, hm]; simp only [List.length_singleton]; omega
  let regs0 := updateReg r B regs rZero 0; let regs1 := updateReg r B regs0 rOne 1
  have hregs1 : ValidRegs B r regs1 := validRegs_updateReg hB0 (validRegs_updateReg hB0 hregs _ _) _ _
  have hS0 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs)
    (lsBlockAt_seq_left hAt : LSBlockAt P off [.setConst rZero 0 1]) (by omega)
  have hS1_r := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs0)
    (lsBlockAt_seq_left (lsBlockAt_seq_right hAt) : LSBlockAt P (off + 1) [.setConst rOne 1 1]) (by omega)
  have hr1_below : ∀ j < base, regs1 j = regs j := fun j hj => by
    dsimp only [regs1, regs0]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
  have hr1_zero : regs1 rZero = 0 := by
    dsimp only [regs1, regs0]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
  have hr1_one : regs1 rOne = 1 := by dsimp only [regs1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hFinish : ∀ regs', LSReaches P r B x (off + 2) regs1 (off + 2 + bIfA.length) regs' →
      LSReaches P r B x off regs (off + (lsEvalPathBlock eOracle base regA regS regIdx outReg).length) regs' :=
    fun regs' h => by
      rw [hLenBlock, show off + (2 + bIfA.length) = off + 2 + bIfA.length by omega]
      exact lsReaches_trans hS0 (lsReaches_trans hS1_r h)
  have hIfExit : off + 2 + bIfA.length < P.length := by rw [hLenBlock] at hExit; omega
  rcases Decidable.em (a = 0) with ha0 | ha_pos
  · have hlu0 : OracleCircuit.lookup (evalPath e a s) idx = false := by
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_eq_none (by rw [evalPath_length, ha0, Nat.mul_zero]; exact Nat.zero_le _)]; rfl
    let regs' := updateReg r B regs1 outReg 0
    have hIf := lsReaches_ifEq (r := r) (B := B) (x := x) (regs := regs1) hAtIfA hIfExit
      (fun _ => lsReaches_setConst (lsBlockAt_if_then hAtIfA)
        (by dsimp only [bIfA] at hIfExit; rw [lsIfEq_length, List.length_singleton] at hIfExit; omega))
      (fun hne => absurd (by rw [hr1_below regA hA, hr1_zero]; exact ha0) hne)
    exact ⟨regs', hFinish regs' hIf, validRegs_updateReg hB0 hregs1 _ _,
      by dsimp [regs']; rw [updateReg_same (by omega), Nat.zero_mod, hlu0]; rfl,
      fun j hj hne => by dsimp [regs']; rw [updateReg_ne hne, hr1_below j hj]⟩
  · have ha_gt0 : 0 < a := by omega
    have hAtMain : LSBlockAt P (off + 5) bMain := lsBlockAt_if_else hAtIfA
    let offM := off + 5; set bLoop := lsEvalPathLoop eOracle base regA outReg
    have hAtIfS : LSBlockAt P (offM + 1) (lsIfLt regS rT [.setConst outReg 0 1] bLoop) :=
      lsBlockAt_seq_right hAtMain
    let tVal := idx / a; let vVal := idx % a
    have htVal_lt : tVal < B := Nat.lt_of_le_of_lt (Nat.div_le_self idx a) ((hregs regIdx).1 (by omega))
    have hvVal_lt : vVal < a := Nat.mod_lt idx ha_gt0; have ha_lt_B : a < B := (hregs regA).1 (by omega)
    let regs2 := updateReg r B (updateReg r B regs1 rT tVal) rV vVal
    have hregs2 : ValidRegs B r regs2 := validRegs_updateReg hB0 (validRegs_updateReg hB0 hregs1 _ _) _ _
    have hMainExit : offM + 1 + (lsIfLt regS rT [.setConst outReg 0 1] bLoop).length < P.length := by
      have h1 := lsEvalPathBlock_length eOracle base regA regS regIdx outReg
      have h2 := lsEvalPathMain_length eOracle base regA regS regIdx outReg
      have hl : (lsEvalPathLoop eOracle base regA outReg).length = bLoop.length := rfl
      rw [lsIfLt_length, List.length_singleton]; dsimp only [offM]; omega
    have hStepDiv : LSReaches P r B x offM regs1 (offM + 1) regs2 := by
      have h := lsReaches_divMod (r := r) (B := B) (x := x) (regs := regs1)
        (lsBlockAt_seq_left hAtMain : LSBlockAt P offM [.divMod rT rV regIdx regA 1])
        (by rw [lsIfLt_length, List.length_singleton] at hMainExit; omega) (by rw [hr1_below regA hA]; exact ha_pos)
      simpa [hr1_below regIdx hIdx, hr1_below regA hA, regs2, tVal, vVal] using h
    have hr2_below : ∀ j < base, regs2 j = regs j := fun j hj => by
      dsimp [regs2]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hr1_below j hj]
    have hr2_one : regs2 rOne = 1 := by dsimp [regs2]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hr1_one]
    have hr2_T : regs2 rT = tVal := by
      dsimp [regs2]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt htVal_lt]
    have hr2_V : regs2 rV = vVal := by dsimp [regs2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
    have hMainStep : ∀ regs', LSReaches P r B x (offM + 1) regs2 (offM + bMain.length) regs' →
        LSReaches P r B x (off + 2) regs1 (off + 2 + bIfA.length) regs' := fun regs' hS =>
      lsReaches_ifEq hAtIfA hIfExit (fun heq => absurd (by rw [hr1_below regA hA, hr1_zero] at heq; exact heq) ha_pos)
        (fun _ => by have hlen : offM + bMain.length = off + 2 + bIfA.length := by
                       dsimp only [bIfA, offM]; rw [lsIfEq_length, List.length_singleton]; omega
                     exact hlen ▸ lsReaches_trans hStepDiv hS)
    rcases Decidable.em (s < tVal) with hst | hts
    · have hidx_ge : (s + 1) * a ≤ idx := by
        have h1 : (s + 1) * a ≤ tVal * a := Nat.mul_le_mul_right a hst
        have h2 := Nat.div_add_mod idx a; rw [Nat.mul_comm a tVal] at h2; omega
      have hlu0 : OracleCircuit.lookup (evalPath e a s) idx = false := by
        dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_none (by rw [evalPath_length]; exact hidx_ge)]; rfl
      let regs' := updateReg r B regs2 outReg 0
      have hIfS := lsReaches_ifLt (r := r) (B := B) (x := x) (regs := regs2) hAtIfS hMainExit
        (fun _ => lsReaches_setConst (lsBlockAt_if_then hAtIfS)
          (by rw [lsIfLt_length, List.length_singleton] at hMainExit; omega))
        (fun hnot => absurd (by rw [hr2_below regS hS, hr2_T]; exact hst) hnot)
      have hlenS : offM + 1 + (lsIfLt regS rT [.setConst outReg 0 1] bLoop).length = offM + bMain.length := by
        dsimp only [bMain, bLoop]; rw [lsEvalPathMain_length, lsIfLt_length, List.length_singleton]; omega
      exact ⟨regs', hFinish regs' (hMainStep regs' (hlenS ▸ hIfS)), validRegs_updateReg hB0 hregs2 _ _,
        by dsimp [regs']; rw [updateReg_same (by omega), Nat.zero_mod, hlu0]; rfl,
        fun j hj hne => by dsimp [regs']; rw [updateReg_ne hne, hr2_below j hj]⟩
    · have hlu_path : OracleCircuit.lookup (evalPath e a s) idx = decide (vVal = evalPathPos e a tVal) := by
        have hdecomp : tVal * a + vVal = idx := by
          dsimp [tVal, vVal]; rw [Nat.mul_comm (idx / a) a]; exact Nat.div_add_mod idx a
        rw [← hdecomp]; exact evalPath_lookup e a s tVal vVal (by omega) hvVal_lt
      have hAtLoopWrap : LSBlockAt P (offM + 4) bLoop := by
        simpa [lsIfLt_length, List.length_singleton] using lsBlockAt_if_else hAtIfS
      let offL0 := offM + 4; set bInner := lsEvalPathInner eOracle base regA
      set bOuter := lsEvalPathOuter eOracle base regA
      have hAtOuterAndEnd := lsBlockAt_seq_right (lsBlockAt_seq_right hAtLoopWrap)
      have hAtOuterLoop : LSBlockAt P (offL0 + 2) (lsWhileLt rStep rT bOuter) := lsBlockAt_seq_left hAtOuterAndEnd
      have hAtFinalEq : LSBlockAt P (offL0 + 2 + (lsWhileLt rStep rT bOuter).length)
          (lsIfEq rCur rV [.setConst outReg 1 1] [.setConst outReg 0 1]) := lsBlockAt_seq_right hAtOuterAndEnd
      let regs2a := updateReg r B regs2 rCur 0; let regs3 := updateReg r B regs2a rStep 0
      have hregs3 : ValidRegs B r regs3 := validRegs_updateReg hB0 (validRegs_updateReg hB0 hregs2 _ _) _ _
      have hlenB : (lsEvalPathBlock eOracle base regA regS regIdx outReg).length = 17 + bOuter.length := by
        have hbo : (lsEvalPathOuter eOracle base regA).length = bOuter.length := rfl
        rw [lsEvalPathBlock_length, lsEvalPathMain_length, lsEvalPathLoop_length, hbo]; omega
      have hOuterExitLt : offL0 + 2 + (lsWhileLt rStep rT bOuter).length < P.length := by
        rw [lsWhileLt_length]; dsimp only [offL0, offM]; omega
      have hStepCur := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs2)
        (lsBlockAt_seq_left hAtLoopWrap : LSBlockAt P offL0 [.setConst rCur 0 1])
        (by rw [lsWhileLt_length] at hOuterExitLt; omega)
      have hStepSt := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs2a)
        (lsBlockAt_seq_left (lsBlockAt_seq_right hAtLoopWrap) : LSBlockAt P (offL0 + 1) [.setConst rStep 0 1])
        (by rw [lsWhileLt_length] at hOuterExitLt; omega)
      let OuterInv (rg : Nat → Nat) : Prop := ValidRegs B r rg ∧ (∀ j < base, rg j = regs j) ∧
        rg rOne = 1 ∧ rg rT = tVal ∧ rg rV = vVal ∧ rg rStep ≤ tVal ∧ rg rCur = evalPathPos e a (rg rStep)
      have hOuterInit : OuterInv regs3 := by
        have hne0 : ∀ j < base + 4, regs3 j = regs2 j := fun j hj => by
          dsimp only [regs3, regs2a]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
        exact ⟨hregs3, fun j hj => by rw [hne0 j (by omega), hr2_below j hj], by rw [hne0 _ (by omega), hr2_one],
          by rw [hne0 _ (by omega), hr2_T], by rw [hne0 _ (by omega), hr2_V],
          by dsimp only [regs3]; rw [updateReg_same (by omega), Nat.zero_mod]; exact Nat.zero_le _,
          by dsimp only [regs3, regs2a]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod,
               updateReg_same (by omega), Nat.zero_mod]; rfl⟩
      have hOuterLoop := lsReaches_whileLt (r := r) (B := B) (x := x) hAtOuterLoop hOuterExitLt
        OuterInv (fun rg => OuterInv rg ∧ rg rStep = tVal)
        (fun rg hInv hlt => by
          obtain ⟨hvr, hbel, h1, hT, hV, _, hcur⟩ := hInv
          have hAtBody : LSBlockAt P (offL0 + 3) bOuter :=
            show LSBlockAt P (offL0 + 2 + 1) bOuter from lsBlockAt_whileLt_body hAtOuterLoop
          have hAtInner : LSBlockAt P (offL0 + 4) (lsWhileLt rW regA bInner) :=
            lsBlockAt_seq_left (lsBlockAt_seq_right hAtBody)
          have hInnerExitLt : offL0 + 4 + (lsWhileLt rW regA bInner).length < P.length := by
            have hlenO : bOuter.length = 4 + bInner.length := by
              dsimp only [bOuter, bInner]; rw [lsEvalPathOuter_length]
            rw [lsWhileLt_length] at hOuterExitLt ⊢; omega
          let rg1 := updateReg r B rg rW 0
          have hSetW := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg)
            (lsBlockAt_seq_left hAtBody : LSBlockAt P (offL0 + 3) [.setConst rW 0 1])
            (by rw [lsWhileLt_length] at hInnerExitLt; omega)
          let u0 := evalPathPos e a (rg rStep); have hu0_lt : u0 < a := evalPathPos_lt e a ha_gt0 _
          let InnerInv (rg' : Nat → Nat) : Prop := ValidRegs B r rg' ∧ (∀ j < base, rg' j = regs j) ∧
            rg' rOne = 1 ∧ rg' rT = tVal ∧ rg' rV = vVal ∧ rg' rStep = rg rStep ∧ rg' rW ≤ a ∧
            ((rg' rW < a ∧ rg' rCur = u0 ∧ ∀ w < rg' rW, OracleCircuit.lookup e (u0 * a + w) = false) ∨
             (rg' rW = a ∧ rg' rCur = evalDetStep e a u0))
          have hInnerInit : InnerInv rg1 := by
            have hne1 : ∀ j, j ≠ rW → rg1 j = rg j := fun j hj => by dsimp only [rg1]; rw [updateReg_ne hj]
            have hw0 : rg1 rW = 0 := by dsimp [rg1]; rw [updateReg_same (by omega), Nat.zero_mod]
            exact ⟨validRegs_updateReg hB0 hvr _ _, fun j hj => by rw [hne1 j (by omega), hbel j hj],
              by rw [hne1 _ (by omega), h1], by rw [hne1 _ (by omega), hT], by rw [hne1 _ (by omega), hV],
              by rw [hne1 _ (by omega)], by rw [hw0]; exact Nat.zero_le _,
              Or.inl ⟨by rw [hw0]; exact ha_gt0, by rw [hne1 _ (by omega), hcur], fun w hw => by rw [hw0] at hw; omega⟩⟩
          have hInnerLoop := lsReaches_whileLt (r := r) (B := B) (x := x) hAtInner hInnerExitLt
            InnerInv (fun rg' => InnerInv rg' ∧ rg' rCur = evalDetStep e a u0)
            (fun rg' hI hWlt => by
              obtain ⟨hvr', hbel', h1', hT', hV', hSt', _, hCase⟩ := hI
              have ha_rg' : rg' regA = a := hbel' regA hA
              have hW_lt_a : rg' rW < a := by rw [ha_rg'] at hWlt; exact hWlt
              have ⟨hCur', hMin⟩ : rg' rCur = u0 ∧ ∀ w < rg' rW, OracleCircuit.lookup e (u0 * a + w) = false := by
                rcases hCase with ⟨_, hC, hM⟩ | ⟨_, _⟩; exact ⟨hC, hM⟩; omega
              have hAtIB : LSBlockAt P (offL0 + 5) bInner := lsBlockAt_whileLt_body hAtInner
              have hAtOrc : LSBlockAt P (offL0 + 7) (eOracle.build (base + 9) rEidx rBit) :=
                lsBlockAt_seq_left (lsBlockAt_seq_right (lsBlockAt_seq_right hAtIB))
              have hAtIfBit : LSBlockAt P (offL0 + 7 + (eOracle.build (base + 9) rEidx rBit).length)
                  (lsIfEq rBit rOne (lsSeq [.copy rCur rW 1] [.copy rW regA 1]) [.inc rW 1]) :=
                lsBlockAt_seq_right (lsBlockAt_seq_right (lsBlockAt_seq_right hAtIB))
              have heidx_lt_aa : u0 * a + rg' rW < a * a := by
                have hle : (u0 + 1) * a ≤ a * a := Nat.mul_le_mul_right a hu0_lt
                rw [Nat.add_mul, Nat.one_mul] at hle; omega
              have heidx_lt_B : u0 * a + rg' rW < B := Nat.lt_trans heidx_lt_aa hAa
              have hInnerLen : bInner.length = 1 + 1 + (eOracle.build (base + 9) rEidx rBit).length + 5 := by
                dsimp only [bInner]; rw [lsEvalPathInner_length]
              have hOrcLt : offL0 + 7 + (eOracle.build (base + 9) rEidx rBit).length < P.length := by
                rw [lsWhileLt_length] at hInnerExitLt; omega
              let rg_m := updateReg r B rg' rEidx (u0 * a); let rg_e := updateReg r B rg_m rEidx (u0 * a + rg' rW)
              have hrg_e_vr : ValidRegs B r rg_e := validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr' _ _) _ _
              have hSMul : LSReaches P r B x (offL0 + 5) rg' (offL0 + 6) rg_m := lsReaches_congr (by
                simpa [rCur, rEidx, hCur', ha_rg', rg_m] using
                  lsReaches_mul (r := r) (B := B) (x := x) (regs := rg') (lsBlockAt_seq_left hAtIB)
                    (by rw [lsWhileLt_length] at hInnerExitLt; omega)) rfl (by omega)
              have hSAdd : LSReaches P r B x (offL0 + 6) rg_m (offL0 + 7) rg_e := by
                have hu0a : u0 * a < B := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) heidx_lt_B
                have hAtAdd : LSBlockAt P (offL0 + 6) [.add rEidx rEidx rW 1] :=
                  lsBlockAt_seq_left (lsBlockAt_seq_right hAtIB)
                exact lsReaches_congr (by
                  simpa [rEidx, rW, rg_m, updateReg_same (show base + 7 < r by omega),
                    updateReg_ne (show base + 6 ≠ base + 7 by omega), Nat.mod_eq_of_lt hu0a, rg_e] using
                    lsReaches_add (r := r) (B := B) (x := x) (regs := rg_m) hAtAdd (by omega))
                  (by omega) (by omega)
              have hrg_e_eq : ∀ j, j ≠ rEidx → rg_e j = rg' j := fun j hj => by
                dsimp only [rg_e, rg_m]; rw [updateReg_ne hj, updateReg_ne hj]
              have hrg_e_idx : rg_e rEidx = u0 * a + rg' rW := by
                dsimp only [rg_e]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt heidx_lt_B]
              obtain ⟨rg_o, hStepOrc, hrg_o_vr, hrg_o_bit, hrg_o_pres⟩ := eOracle.spec (base + 9) rEidx rBit
                r B x P (offL0 + 7) rg_e (by omega) (by omega) hr hB_orc hrg_e_vr hAtOrc hOrcLt
              have hbit_eq : rg_o rBit = (if OracleCircuit.lookup e (u0 * a + rg' rW) then 1 else 0) := by
                rw [hrg_o_bit, hrg_e_idx, heAgree rg_e (u0 * a + rg' rW)
                  (fun j hj _ => by rw [hrg_e_eq j (by omega), hbel' j hj]) heidx_lt_aa]
              have hrgo_eq : ∀ j < base + 7, rg_o j = rg' j := fun j hj => by
                rw [hrg_o_pres j (by omega) (by omega), hrg_e_eq j (by omega)]
              have hEndInner : ∀ rg_f,
                  LSReaches P r B x (offL0 + 7 + (eOracle.build (base + 9) rEidx rBit).length) rg_o
                    (offL0 + 7 + (eOracle.build (base + 9) rEidx rBit).length + 5) rg_f →
                  LSReaches P r B x (offL0 + 5) rg' (offL0 + 5 + bInner.length) rg_f := fun rg_f htail => by
                have hc := lsReaches_trans hSMul (lsReaches_trans hSAdd (lsReaches_trans hStepOrc htail))
                rwa [hInnerLen, show offL0 + 5 + (1 + 1 + (eOracle.build (base + 9) rEidx rBit).length + 5) =
                  offL0 + 7 + (eOracle.build (base + 9) rEidx rBit).length + 5 by omega]
              have hIfBitExit : offL0 + 7 + (eOracle.build (base + 9) rEidx rBit).length +
                  (lsIfEq rBit rOne (lsSeq [.copy rCur rW 1] [.copy rW regA 1]) [.inc rW 1]).length < P.length := by
                rw [lsIfEq_length, lsSeq_length]; simp only [List.length_singleton]
                rw [lsWhileLt_length] at hInnerExitLt; omega
              cases hedge : OracleCircuit.lookup e (u0 * a + rg' rW) with
              | true =>
                  have hdet_eq := (evalDetStep_eq_iff e a u0 (rg' rW) hW_lt_a).mpr (Or.inl ⟨hedge, hMin⟩)
                  let rg_f1 := updateReg r B rg_o rCur (rg' rW); let rg_f := updateReg r B rg_f1 rW a
                  have hne : ∀ j < base + 5, rg_f j = rg' j := fun j hj => by
                    dsimp [rg_f, rg_f1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hrgo_eq j (by omega)]
                  refine ⟨rg_f, hEndInner rg_f ?_,
                    ⟨validRegs_updateReg hB0 (validRegs_updateReg hB0 hrg_o_vr _ _) _ _,
                      fun j hj => by rw [hne j (by omega), hbel' j hj], by rw [hne _ (by omega), h1'],
                      by rw [hne _ (by omega), hT'], by rw [hne _ (by omega), hV'], by rw [hne _ (by omega), hSt'],
                      by dsimp [rg_f]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt ha_lt_B],
                      Or.inr ⟨by dsimp [rg_f]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt ha_lt_B],
                        by dsimp [rg_f, rg_f1]; rw [updateReg_ne (by omega), updateReg_same (by omega),
                             Nat.mod_eq_of_lt (by omega), hdet_eq]⟩⟩,
                    by rw [hne regA (by omega), ha_rg']; dsimp [rg_f]
                       rw [updateReg_same (by omega), Nat.mod_eq_of_lt ha_lt_B]; omega⟩
                  · refine lsReaches_ifEq hAtIfBit hIfBitExit (fun _ => by
                      have hAtT := lsBlockAt_if_then hAtIfBit
                      have hExT : offL0 + 7 + (eOracle.build (base + 9) rEidx rBit).length + 1 + 1 < P.length := by
                        rw [lsIfEq_length, lsSeq_length] at hIfBitExit
                        simp only [List.length_singleton] at hIfBitExit; omega
                      have hs1 :=
                        lsReaches_copy (r := r) (B := B) (x := x) (regs := rg_o) (lsBlockAt_seq_left hAtT) hExT
                      have hs2 := lsReaches_copy (r := r) (B := B) (x := x) (regs := rg_f1)
                        (lsBlockAt_seq_right hAtT) (by
                          rw [lsIfEq_length, lsSeq_length] at hIfBitExit; dsimp [rEidx, rBit] at hIfBitExit ⊢; omega)
                      simp only [rW, hrgo_eq rW (by omega)] at hs1
                      simp only [rW, rg_f1, updateReg_ne (show regA ≠ rCur by omega),
                        hrgo_eq regA (by omega), ha_rg'] at hs2
                      exact lsReaches_congr (lsReaches_trans hs1 hs2) rfl (by simp [lsSeq_length]))
                      (fun hne0 => absurd (by rw [hbit_eq, hedge, hrgo_eq rOne (by omega), h1']; rfl) hne0)
              | false =>
                  let rg_f := updateReg r B rg_o rW (rg' rW + 1)
                  have hrgfW : rg_f rW = rg' rW + 1 := by
                    dsimp [rg_f]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
                  have hrgfC : rg_f rCur = u0 := by
                    dsimp [rg_f]; rw [updateReg_ne (by omega), hrgo_eq rCur (by omega), hCur']
                  have hne : ∀ j < base + 5, rg_f j = rg' j := fun j hj => by
                    dsimp [rg_f]; rw [updateReg_ne (by omega), hrgo_eq j (by omega)]
                  refine ⟨rg_f, hEndInner rg_f ?_,
                    ⟨validRegs_updateReg hB0 hrg_o_vr _ _, fun j hj => by rw [hne j (by omega), hbel' j hj],
                      by rw [hne _ (by omega), h1'], by rw [hne _ (by omega), hT'], by rw [hne _ (by omega), hV'],
                      by rw [hne _ (by omega), hSt'], by rw [hrgfW]; omega, ?_⟩,
                    by rw [hne regA (by omega), ha_rg', hrgfW]; omega⟩
                  · refine lsReaches_ifEq hAtIfBit hIfBitExit
                      (fun heq => by rw [hbit_eq, hedge, hrgo_eq rOne (by omega), h1'] at heq; cases heq)
                      (fun _ => by
                        have h1 := lsReaches_inc (r := r) (B := B) (x := x) (regs := rg_o)
                          (lsBlockAt_if_else hAtIfBit) (by
                            rw [lsIfEq_length, lsSeq_length] at hIfBitExit; dsimp [rEidx, rBit] at hIfBitExit ⊢
                            simp only [lsSeq_length, List.length_singleton] at hIfBitExit ⊢; omega)
                        exact lsReaches_congr (by simpa [rW, hrgo_eq rW (by omega), rg_f] using h1)
                          (by simp only [lsSeq_length, List.length_singleton])
                          (by rw [lsIfEq_length, lsSeq_length]; simp only [List.length_singleton]))
                  · have hMin' : ∀ w < rg' rW + 1, OracleCircuit.lookup e (u0 * a + w) = false := fun w hw => by
                      rcases Decidable.em (w < rg' rW) with h1 | h2
                      · exact hMin w h1
                      · rw [show w = rg' rW by omega]; exact hedge
                    rcases Decidable.em (rg' rW + 1 < a) with hlt' | heq'
                    · left; exact ⟨by rw [hrgfW]; exact hlt', hrgfC, fun w hw => hMin' w (by rwa [hrgfW] at hw)⟩
                    · right; refine ⟨by rw [hrgfW]; omega, ?_⟩; rw [hrgfC]; symm
                      exact (evalDetStep_eq_iff e a u0 u0 hu0_lt).mpr (Or.inr ⟨fun w hw => hMin' w (by omega), rfl⟩))
            (fun rg' hI _ => ⟨hI, by
              rcases hI.2.2.2.2.2.2.2 with ⟨_, _⟩ | ⟨_, hcur'⟩
              · have := hI.2.2.2.2.2.2.1; rw [hI.2.1 regA hA] at *; omega
              · exact hcur'⟩) rg1 hInnerInit
          obtain ⟨rg2, hStepInner, hI2, hCur2⟩ := hInnerLoop; let rg3 := updateReg r B rg2 rStep (rg rStep + 1)
          have hst1_lt : rg rStep + 1 < B := by have := (hvr rT).1 (by omega); omega
          have hStepInc : LSReaches P r B x (offL0 + 4 + (lsWhileLt rW regA bInner).length) rg2
              (offL0 + 4 + (lsWhileLt rW regA bInner).length + 1) rg3 := by
            have h := lsReaches_inc (r := r) (B := B) (x := x) (regs := rg2)
              (lsBlockAt_seq_right (lsBlockAt_seq_right hAtBody) :
                LSBlockAt P (offL0 + 4 + (lsWhileLt rW regA bInner).length) [.inc rStep 1])
              (by rw [lsWhileLt_length] at hOuterExitLt ⊢; dsimp [bOuter] at hOuterExitLt
                  rw [lsEvalPathOuter_length] at hOuterExitLt; dsimp [bInner] at hOuterExitLt ⊢; omega)
            have hst2 : rg2 (base + 4) = rg (base + 4) := hI2.2.2.2.2.2.1; simpa [rStep, hst2, rg3] using h
          have hStepOuterOne : LSReaches P r B x (offL0 + 3) rg (offL0 + 3 + bOuter.length) rg3 := by
            have hlen : offL0 + 4 + (lsWhileLt rW regA bInner).length + 1 = offL0 + 3 + bOuter.length := by
              dsimp only [bOuter, bInner]; rw [lsEvalPathOuter_length, lsWhileLt_length]; omega
            exact hlen ▸ lsReaches_trans hSetW (lsReaches_trans hStepInner hStepInc)
          have hst_lt_tVal : rg rStep < tVal := by rw [← hT]; exact hlt
          have hst3 : rg3 rStep = rg rStep + 1 := by
            dsimp only [rg3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hst1_lt]
          have hne3 : ∀ j, j ≠ rStep → rg3 j = rg2 j := fun j hj => by dsimp only [rg3]; rw [updateReg_ne hj]
          refine ⟨rg3, hStepOuterOne,
            ⟨validRegs_updateReg hB0 hI2.1 _ _, fun j hj => by rw [hne3 j (by omega), hI2.2.1 j hj],
              by rw [hne3 _ (by omega), hI2.2.2.1], by rw [hne3 _ (by omega), hI2.2.2.2.1],
              by rw [hne3 _ (by omega), hI2.2.2.2.2.1], by rw [hst3]; exact hst_lt_tVal,
              by rw [hst3, hne3 rCur (by omega), hCur2]; rfl⟩,
            by have hT3 : rg3 rT = tVal := by rw [hne3 _ (by omega), hI2.2.2.2.1]
               rw [hst3, hT3, hT]; exact Nat.sub_succ_lt_self _ _ hst_lt_tVal⟩)
        (fun rg hInv hnotlt => ⟨hInv,
          Nat.le_antisymm hInv.2.2.2.2.2.1 (Nat.not_lt.mp (by rw [← hInv.2.2.2.1]; exact hnotlt))⟩)
        regs3 hOuterInit
      obtain ⟨regs4, hStepOuter, hInv4, hStepEq⟩ := hOuterLoop
      have hCur4 : regs4 rCur = evalPathPos e a tVal := by rw [hInv4.2.2.2.2.2.2, hStepEq]
      have hV4 : regs4 rV = vVal := hInv4.2.2.2.2.1
      let ans := decide (vVal = evalPathPos e a tVal); let regs' := updateReg r B regs4 outReg (if ans then 1 else 0)
      have hExitF : offL0 + 2 + (lsWhileLt rStep rT bOuter).length +
          (lsIfEq rCur rV [.setConst outReg 1 1] [.setConst outReg 0 1]).length < P.length := by
        rw [lsWhileLt_length, lsIfEq_length]; simp only [List.length_singleton]; dsimp only [offL0, offM]; omega
      have hStepFinal : LSReaches P r B x (offL0 + 2 + (lsWhileLt rStep rT bOuter).length) regs4
          (offL0 + 2 + (lsWhileLt rStep rT bOuter).length +
            (lsIfEq rCur rV [.setConst outReg 1 1] [.setConst outReg 0 1]).length) regs' :=
        lsReaches_ifEq hAtFinalEq hExitF
          (fun heq => by
            have hans : ans = true := decide_eq_true (by rw [← hV4, ← hCur4]; exact heq.symm)
            have h1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs4) (lsBlockAt_if_then hAtFinalEq)
              (by rw [lsIfEq_length, List.length_singleton] at hExitF; omega)
            rw [show updateReg r B regs4 outReg 1 = regs' by dsimp only [regs']; rw [hans]; rfl] at h1
            exact lsReaches_congr h1 rfl (by simp only [List.length_singleton]))
          (fun hne => by
            have hans : ans = false := decide_eq_false (fun h => hne (by rw [hCur4, hV4, h]))
            have h1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs4) (lsBlockAt_if_else hAtFinalEq)
              (by rw [lsIfEq_length, List.length_singleton] at hExitF; omega)
            rw [show updateReg r B regs4 outReg 0 = regs' by dsimp only [regs']; rw [hans]; rfl] at h1
            exact lsReaches_congr h1 rfl (by rw [lsIfEq_length]; simp only [List.length_singleton]))
      have hIfS : LSReaches P r B x (offM + 1) regs2 (offM + bMain.length) regs' := by
        have hlenS : offM + 1 + (lsIfLt regS rT [.setConst outReg 0 1] bLoop).length = offM + bMain.length := by
          dsimp only [bMain, bLoop]; rw [lsEvalPathMain_length, lsIfLt_length, List.length_singleton]; omega
        rw [← hlenS]; refine lsReaches_ifLt hAtIfS hMainExit
          (fun hlt => absurd (by rw [hr2_below regS hS, hr2_T] at hlt; exact hlt) hts)
          (fun _ => by
            have h1 := lsReaches_trans hStepCur (lsReaches_trans hStepSt (lsReaches_trans hStepOuter hStepFinal))
            have hbo : (lsEvalPathOuter eOracle base regA).length = bOuter.length := rfl
            have hlen : offL0 + 2 + (lsWhileLt rStep rT bOuter).length +
                (lsIfEq rCur rV [.setConst outReg 1 1] [.setConst outReg 0 1]).length =
                offM + 1 + (lsIfLt regS rT [.setConst outReg 0 1] bLoop).length := by
              dsimp only [bLoop]; rw [lsIfLt_length, lsEvalPathLoop_length, hbo, lsWhileLt_length, lsIfEq_length]
              simp only [List.length_singleton, offL0]; omega
            exact hlen ▸ h1)
      exact ⟨regs', hFinish regs' (hMainStep regs' hIfS), validRegs_updateReg hB0 hInv4.1 _ _,
        by dsimp [regs']; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by split <;> omega), hlu_path],
        fun j hj hne => by dsimp [regs']; rw [updateReg_ne hne, hInv4.2.1 j hj]⟩

/-! ## Section 3: Nondeterministic `O(log n)`-Space Register Machines (`NLMachine`, `InNL`) -/

/-- Nondeterministic `O(log n)`-space instruction set: exact extension of `LSInstr` with
`nondetBranch next₁ next₂`. -/
inductive NLInstr : Type where
  | det (ins : LSInstr)
  | nondetBranch (next₁ next₂ : Nat)
  deriving DecidableEq, Repr
/-- Validity of an `NLInstr` over `r` registers and jump bound `lim`. -/
def NLInstr.valid (r lim : Nat) : NLInstr → Bool
  | .det ins => ins.valid r lim
  | .nondetBranch n1 n2 => decide (n1 < lim) && decide (n2 < lim)
/-- Maps jump targets of an `NLInstr` via `f`. -/
def NLInstr.mapTarget (f : Nat → Nat) : NLInstr → NLInstr
  | .det ins => .det (ins.mapTarget f)
  | .nondetBranch n1 n2 => .nondetBranch (f n1) (f n2)
/-- Shifts jump targets of an `NLInstr` by `+ off`. -/
def NLInstr.shift (off : Nat) (ins : NLInstr) : NLInstr :=
  ins.mapTarget (· + off)
/-- Checks whether an `NLInstr` is not `.det (.halt true)`. -/
def NLInstr.isNonAccept : NLInstr → Bool
  | .det (.halt true) => false
  | _ => true

/-- Nondeterministic `O(log n)`-space register/pointer machine. -/
structure NLMachine where
  -- Number of bounded registers `r`.
  numRegs : Nat
  -- Polynomial space exponent `k` (`B = (n + 2)^k`).
  spaceExp : Nat
  -- Finite nondeterministic instruction sequence.
  prog : List NLInstr
  deriving DecidableEq, Repr
/-- Configuration-space size `prog.length * ((n + 2)^spaceExp)^numRegs` of an `NLMachine`. -/
def NLMachine.configCount (M : NLMachine) (n : Nat) : Nat :=
  lsConfigCount M.prog.length M.numRegs M.spaceExp n
/-- Well-formedness of an `NLMachine`. -/
def NLMachine.WellFormed (M : NLMachine) : Prop :=
  0 < M.prog.length ∧ 1 ≤ M.spaceExp ∧
  ∀ ins ∈ M.prog, ins.valid M.numRegs M.prog.length = true
/-- Embeds any deterministic `LSMachine` directly into an `NLMachine`. -/
def LSMachine.toNLMachine (M : LSMachine) : NLMachine :=
  { numRegs := M.numRegs, spaceExp := M.spaceExp, prog := M.prog.map NLInstr.det }
/-- `LSMachine.toNLMachine` preserves `WellFormed`. -/
theorem LSMachine.toNLMachine_wf {M : LSMachine} (hM : M.WellFormed) :
    M.toNLMachine.WellFormed := by
  refine ⟨by simp [toNLMachine]; exact hM.1, hM.2.1, fun ins hins => ?_⟩
  obtain ⟨ins₀, h0, rfl⟩ := List.mem_map.mp hins
  simpa [toNLMachine, NLInstr.valid] using hM.2.2 ins₀ h0
/-- Explicit finite configuration-graph adjacency predicate `nlStep prog r B x c₁ c₂ : Bool` on
`V = prog.length * B ^ r` vertices. -/
def nlStep (prog : List NLInstr) (r B : Nat) (x : Word) (c₁ c₂ : Nat) : Bool :=
  let V := prog.length * B ^ r
  if c₁ < V ∧ c₂ < V then
    let pc := pcOf B r c₁; let regs := decodeRegs B r c₁
    match prog[pc]? with
    | none => false
    | some (.det ins) =>
        let st' := lsExecInstr prog.length r B x pc regs ins
        decide (c₂ = encodeCfg B r st'.1 st'.2)
    | some (.nondetBranch n1 n2) =>
        let p1 := if n1 < prog.length then n1 else pc
        let p2 := if n2 < prog.length then n2 else pc
        decide (c₂ = encodeCfg B r p1 regs ∨ c₂ = encodeCfg B r p2 regs)
  else false
/-- Every true `nlStep` edge has both endpoints `< prog.length * B ^ r`. -/
theorem nlStep_lt (prog : List NLInstr) (r B : Nat) (x : Word) {c₁ c₂ : Nat}
    (h : nlStep prog r B x c₁ c₂ = true) : c₁ < prog.length * B ^ r ∧ c₂ < prog.length * B ^ r := by
  dsimp only [nlStep] at h; split_ifs at h with hc; exact hc
/-- Checks whether configuration code `c` is at an accepting `.det (.halt true)` instruction. -/
def NLMachine.isAcceptCfg (M : NLMachine) (n c : Nat) : Bool :=
  let B := lsRegBound M.spaceExp n
  match M.prog[pcOf B M.numRegs c]? with | some (.det (.halt true)) => true | _ => false
/-- `k`-step reachability in a finite directed graph `edge` on `[0, V)`. -/
def GraphReachIn (edge : Nat → Nat → Bool) (V : Nat) : Nat → Nat → Nat → Prop
  | 0, u, v => u < V ∧ u = v
  | k + 1, u, v => GraphReachIn edge V k u v ∨ ∃ w < V, GraphReachIn edge V k u w ∧ edge w v = true
/-- Computable BFS row of vertices reachable from `u` in `≤ k` steps in graph `edge` on `[0, V)`. -/
def graphReachRow (edge : Nat → Nat → Bool) (V u : Nat) : Nat → Word
  | 0 => (List.range V).map fun v => decide (u < V ∧ u = v)
  | k + 1 =>
      let prev := graphReachRow edge V u k
      (List.range V).map fun v =>
        OracleCircuit.lookup prev v || (List.range V).any fun w => OracleCircuit.lookup prev w && edge w v
/-- Every `graphReachRow` has length `V`. -/
@[simp] theorem graphReachRow_length (edge : Nat → Nat → Bool) (V u : Nat) :
    ∀ k : Nat, (graphReachRow edge V u k).length = V
  | 0 => by simp [graphReachRow]
  | _ + 1 => by simp [graphReachRow]
/-- Computable `Bool` decision procedure for `GraphReachIn edge V k u v`. -/
def graphReachBool (edge : Nat → Nat → Bool) (V k u v : Nat) : Bool := OracleCircuit.lookup (graphReachRow edge V u k) v
/-- Exact agreement between computable `graphReachBool` and `GraphReachIn`. -/
theorem graphReachBool_eq_true_iff (edge : Nat → Nat → Bool) (V : Nat)
    (hedge : ∀ w v, w < V → edge w v = true → v < V) (u : Nat) :
    ∀ (k v : Nat), graphReachBool edge V k u v = true ↔ GraphReachIn edge V k u v
  | 0, v => by
      dsimp only [graphReachBool, graphReachRow, GraphReachIn, OracleCircuit.lookup]
      rcases Decidable.em (v < V) with hv | hv
      · rw [List.getElem?_eq_getElem (by simp; exact hv), Option.getD_some,
          List.getElem_map, List.getElem_range, decide_eq_true_eq]
      · rw [List.getElem?_eq_none (by simp; omega)]; exact ⟨by simp, fun ⟨hu, rfl⟩ => absurd hu hv⟩
  | k + 1, v => by
      have ih := graphReachBool_eq_true_iff edge V hedge u k
      dsimp only [graphReachBool, graphReachRow, OracleCircuit.lookup] at ih ⊢
      rcases Decidable.em (v < V) with hv | hv
      · rw [List.getElem?_eq_getElem (by simp; exact hv), Option.getD_some,
          List.getElem_map, List.getElem_range, Bool.or_eq_true, List.any_eq_true, ih v]
        constructor
        · rintro (h1 | ⟨w, hw, h2⟩); exact Or.inl h1
          rw [Bool.and_eq_true] at h2; exact Or.inr ⟨w, List.mem_range.mp hw, (ih w).mp h2.1, h2.2⟩
        · rintro (h1 | ⟨w, hw, h2, h3⟩); exact Or.inl h1
          exact Or.inr ⟨w, List.mem_range.mpr hw, by rw [Bool.and_eq_true]; exact ⟨(ih w).mpr h2, h3⟩⟩
      · rw [List.getElem?_eq_none (by simp; omega)]; simp only [Option.getD_none, Bool.false_eq_true, false_iff]
        intro h; have hlt : ∀ m v', GraphReachIn edge V m u v' → v' < V := fun m => by
          induction m with
          | zero => exact fun _ ⟨h1, rfl⟩ => h1
          | succ m ihm => rintro v' (h1 | ⟨w, hw, _, h2⟩); exact ihm v' h1; exact hedge w v' hw h2
        exact hv (hlt (k + 1) v h)
/-- Endpoints of `GraphReachIn` stay `< V` whenever edges target `< V`. -/
theorem graphReachIn_lt {edge : Nat → Nat → Bool} {V : Nat}
    (hedge : ∀ w v, w < V → edge w v = true → v < V) {k u v : Nat}
    (h : GraphReachIn edge V k u v) : u < V ∧ v < V := by
  induction k generalizing v with
  | zero => rcases h with ⟨hu, rfl⟩; exact ⟨hu, hu⟩
  | succ k ih => rcases h with h1 | ⟨w, hw, h1, h2⟩; exact ih h1; exact ⟨(ih h1).1, hedge w v hw h2⟩
/-- Monotonicity of `GraphReachIn` in the step bound `k`. -/
theorem graphReachIn_mono {edge : Nat → Nat → Bool} {V k₁ k₂ u v : Nat}
    (hle : k₁ ≤ k₂) (h : GraphReachIn edge V k₁ u v) : GraphReachIn edge V k₂ u v := by
  induction hle with | refl => exact h | step _ ih => exact Or.inl ih
/-- Transitivity (path concatenation) of `GraphReachIn`. -/
theorem graphReachIn_trans {edge : Nat → Nat → Bool} {V k₁ k₂ u w v : Nat}
    (h₁ : GraphReachIn edge V k₁ u w) (h₂ : GraphReachIn edge V k₂ w v) :
    GraphReachIn edge V (k₁ + k₂) u v := by
  induction k₂ generalizing v with
  | zero => rcases h₂ with ⟨_, rfl⟩; simpa using h₁
  | succ k₂ ih =>
      rw [Nat.add_succ]
      rcases h₂ with h2 | ⟨z, hz, h2, h3⟩; exact Or.inl (ih h2); exact Or.inr ⟨z, hz, ih h2, h3⟩
/-- Left-step unfolding of `GraphReachIn`. -/
theorem graphReachIn_succ_left {edge : Nat → Nat → Bool} {V : Nat}
    (hedge : ∀ w v, w < V → edge w v = true → v < V) {k u v : Nat} :
    GraphReachIn edge V (k + 1) u v ↔
      (u < V ∧ u = v) ∨ ∃ w < V, u < V ∧ edge u w = true ∧ GraphReachIn edge V k w v := by
  induction k generalizing v with
  | zero =>
      dsimp only [GraphReachIn]; constructor
      · rintro (h | ⟨w, _, ⟨hu, rfl⟩, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨v, hedge u v hu he, hu, he, hedge u v hu he, rfl⟩
      · rintro (h | ⟨w, _, hu, he, _, rfl⟩); exact Or.inl h; exact Or.inr ⟨u, hu, ⟨hu, rfl⟩, he⟩
  | succ k ih =>
      constructor
      · intro h; rcases h with h1 | ⟨z, hz, h1, h2⟩
        · rcases (ih (v := v)).mp h1 with h0 | ⟨w, hw, hu, he, hwr⟩
          · exact Or.inl h0
          · exact Or.inr ⟨w, hw, hu, he, Or.inl hwr⟩
        · rcases (ih (v := z)).mp h1 with hzr | ⟨w, hw, hu, he, hwr⟩
          · obtain ⟨hu, rfl⟩ := hzr; have hv := hedge u v hu h2
            exact Or.inr ⟨v, hv, hu, h2, graphReachIn_mono (Nat.zero_le (k + 1)) ⟨hv, rfl⟩⟩
          · exact Or.inr ⟨w, hw, hu, he, Or.inr ⟨z, hz, hwr, h2⟩⟩
      · rintro (⟨hu, rfl⟩ | ⟨w, hw, hu, he, hwr⟩)
        · exact graphReachIn_mono (Nat.zero_le _) ⟨hu, rfl⟩
        · have hs1 : GraphReachIn edge V 1 u w := Or.inr ⟨u, hu, ⟨hu, rfl⟩, he⟩
          simpa [Nat.add_comm] using graphReachIn_trans hs1 hwr

/-! ### 3.1: Finite-Pigeonhole Cycle Elimination, `InNL`, `NLWitnessable`, & `L ⊆ NL` -/
/-- Valid path list invariant for finite graph reachability. -/
def ValidGraphPath (edge : Nat → Nat → Bool) (V u v : Nat) (l : List Nat) : Prop :=
  1 ≤ l.length ∧ l.head? = some u ∧ l.getLast? = some v ∧
  (∀ a ∈ l, a < V) ∧ ∀ i, (hi : i + 1 < l.length) → edge l[i] l[i + 1] = true
/-- Extracts a `ValidGraphPath` from `GraphReachIn edge V k u v`. -/
theorem graphReachIn_witness_list (edge : Nat → Nat → Bool) (V : Nat)
    (hedge : ∀ w v, w < V → edge w v = true → v < V) :
    ∀ {k u v : Nat}, GraphReachIn edge V k u v →
      ∃ l : List Nat, l.length ≤ k + 1 ∧ ValidGraphPath edge V u v l
  | 0, u, _, ⟨hu, rfl⟩ => ⟨[u], by simp, by simp [ValidGraphPath, hu]⟩
  | k + 1, u, v, h => by
      rcases h with h1 | ⟨w, hw, h1, h2⟩
      · obtain ⟨l, _, hval⟩ := graphReachIn_witness_list edge V hedge h1; exact ⟨l, by omega, hval⟩
      · obtain ⟨l, _, h1len, hhead, hlast, hlt, hadj⟩ := graphReachIn_witness_list edge V hedge h1
        have hv : v < V := hedge w v hw h2
        refine ⟨l ++ [v], by simp; omega, by simp, ?_, by simp, ?_, ?_⟩
        · cases l with | nil => simp at h1len | cons _ _ => simpa using hhead
        · rintro a ha; rcases List.mem_append.mp ha with ha1 | ha2
          · exact hlt a ha1
          · rcases List.mem_singleton.mp ha2 with rfl; exact hv
        · intro i hi; simp only [List.length_append, List.length_singleton] at hi
          rcases Decidable.em (i + 1 < l.length) with hlt1 | hge1
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt1]; exact hadj i hlt1
          · have hi_eq : i = l.length - 1 := by omega
            have hl0 := List.ne_nil_of_length_pos h1len
            have hlast_eq : l[i] = w := by
              have h1 := (List.getLast_eq_getElem hl0).symm.trans
                (Option.some.inj (hlast ▸ List.getLast?_eq_some_getLast hl0)).symm
              subst hi_eq; exact h1
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega), List.getElem_singleton]
            simpa [hlast_eq] using h2
/-- Converts a `ValidGraphPath` of length `m + 1` into `GraphReachIn edge V m u v`. -/
theorem graphReachIn_of_validPath (edge : Nat → Nat → Bool) (V : Nat) :
    ∀ (m : Nat) {u v : Nat} (l : List Nat), l.length = m + 1 → ValidGraphPath edge V u v l →
      GraphReachIn edge V m u v
  | 0, u, v, [a], _, ⟨_, hhead, hlast, hlt, _⟩ => by
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
      subst hhead; exact ⟨hlt a List.mem_cons_self, hlast⟩
  | 0, _, _, [], hlen, _ | 0, _, _, _ :: _ :: _, hlen, _ => by simp at hlen
  | m + 1, u, v, l, hlen, ⟨_, hhead, hlast, hlt, hadj⟩ => by
      have hne := List.ne_nil_of_length_pos (by omega : 0 < l.length)
      have hdl_len : l.dropLast.length = m + 1 := by simp [hlen]
      let w := l[m]'(by omega); have hw := hlt w (List.getElem_mem (by omega))
      have hvl : l.getLast hne = v := (Option.some.inj (hlast ▸ List.getLast?_eq_some_getLast hne)).symm
      have hlast_eq : l[m + 1]'(by omega) = v := by
        have := List.getLast_eq_getElem hne; simp only [hlen, Nat.add_sub_cancel] at this; rw [← this, hvl]
      have hedge_wv : edge w v = true := by simpa [w, hlast_eq] using hadj m (by omega)
      have hdl_val : ValidGraphPath edge V u w l.dropLast := by
        refine ⟨by omega, ?_, ?_, fun a ha => hlt a (List.mem_of_mem_dropLast ha), fun i hi => ?_⟩
        · have : 2 ≤ l.length := by omega
          cases l with | nil => contradiction | cons _ r => cases r <;> simp_all
        · have hdl_ne := List.ne_nil_of_length_pos (by omega : 0 < l.dropLast.length)
          rw [List.getLast?_eq_some_getLast hdl_ne, List.getLast_eq_getElem hdl_ne, List.getElem_dropLast (by omega)]
          simp [w, hdl_len]
        · rw [List.getElem_dropLast (by omega), List.getElem_dropLast (by omega)]; exact hadj i (by simp at hi; omega)
      exact Or.inr ⟨w, hw, graphReachIn_of_validPath edge V m l.dropLast hdl_len hdl_val, hedge_wv⟩
/-- Finite-pigeonhole cycle elimination: reachability in arbitrarily many steps collapses to
reachability within `V` steps. -/
theorem graphReachIn_cycle_elim (edge : Nat → Nat → Bool) (V : Nat)
    (hedge : ∀ w v, w < V → edge w v = true → v < V) (u v : Nat) :
    (∃ k, GraphReachIn edge V k u v) ↔ GraphReachIn edge V V u v := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨V, h⟩⟩
  obtain ⟨l, _, hval⟩ := graphReachIn_witness_list edge V hedge hk
  have haux : ∀ n (l : List Nat), l.length ≤ n → ValidGraphPath edge V u v l → GraphReachIn edge V V u v := fun n => by
    induction n with
    | zero => intro l _ hv; have := hv.1; omega
    | succ n ih =>
        intro l hl hv; rcases Decidable.em (l.length ≤ V) with hle | hgt
        · exact graphReachIn_mono (by omega)
            (graphReachIn_of_validPath edge V (l.length - 1) l (by have := hv.1; omega) hv)
        · obtain ⟨a, l₁, l₂, l₃, hsplit⟩ := list_pigeonhole_lt V l (by omega) hv.2.2.2.1
          let l' := l₁ ++ a :: l₃; obtain ⟨_, hh, hgl, hlt, hadj⟩ := hv
          have hval' : ValidGraphPath edge V u v l' := by
            refine ⟨by simp [l']; omega, ?_, ?_, fun b hb => ?_, fun i hi => ?_⟩
            · cases l₁ <;> simpa [l', hsplit] using hh
            · have hs1 := List.getLast?_append_of_ne_nil (l₁ ++ a :: l₂) (by simp : a :: l₃ ≠ [])
              have hs2 := List.getLast?_append_of_ne_nil l₁ (by simp : a :: l₃ ≠ [])
              rw [hsplit] at hgl; rw [hs2, ← hs1, hgl]
            · apply hlt; rw [hsplit]; simp only [l', List.mem_append, List.mem_cons] at hb ⊢; tauto
            · have hl' : ∀ j (hj : j < l'.length), l'[j]'hj = if j < l₁.length
                  then l[j]'(by rw [hsplit]; simp only [l', List.length_append, List.length_cons] at hj ⊢; omega)
                  else l[j + (l₂.length + 1)]'(by
                    rw [hsplit]; simp only [l', List.length_append, List.length_cons] at hj ⊢; omega) := by
                intro j hj; apply Option.some.inj; dsimp only [l']; split_ifs with hlt
                · rw [← List.getElem?_eq_getElem hj, ← List.getElem?_eq_getElem,
                    List.getElem?_append_left hlt, hsplit, List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left hlt]
                · rw [← List.getElem?_eq_getElem hj, ← List.getElem?_eq_getElem,
                    List.getElem?_append_right (Nat.le_of_not_lt hlt), hsplit,
                    List.getElem?_append_right (by simp; omega)]
                  congr 1; simp only [List.length_append, List.length_cons]; omega
              rw [hl' i (by omega), hl' (i + 1) hi]; split_ifs with h2 h1
              · exact hadj i _
              · have heq_a : l[i + 1 + (l₂.length + 1)]'(by
                    rw [hsplit]; simp only [l', List.length_append, List.length_cons] at hi ⊢; omega) =
                    l[i + 1]'(by rw [hsplit]; simp only [l', List.length_append, List.length_cons] at hi ⊢; omega) := by
                  apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hsplit,
                    List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_right (by omega),
                    show i + 1 + (l₂.length + 1) - (l₁ ++ a :: l₂).length = 0 by simp; omega,
                    show i + 1 - l₁.length = 0 by omega]; rfl
                rw [heq_a]; exact hadj i _
              · omega
              · have he := hadj (i + (l₂.length + 1))
                  (by rw [hsplit]; simp only [l', List.length_append, List.length_cons] at hi ⊢; omega)
                simpa only [Nat.add_right_comm] using he
          exact ih l'
            (by rw [hsplit] at hl; simp only [l', List.length_append, List.length_cons] at hl ⊢; omega) hval'
  exact haux l.length l (Nat.le_refl _) hval
/-- `k`-step reachability inside nondeterministic machine `M` on input `x`. -/
def NLReachIn (M : NLMachine) (x : Word) (k c₁ c₂ : Nat) : Prop :=
  GraphReachIn (nlStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) x) (M.configCount x.length) k c₁ c₂
/-- Unbounded reachability inside nondeterministic machine `M` on input `x`. -/
def NLReaches (M : NLMachine) (x : Word) (c₁ c₂ : Nat) : Prop := ∃ k, NLReachIn M x k c₁ c₂
/-- Cycle elimination for `NLMachine`: unbounded reachability equals `configCount`-bounded reachability. -/
theorem nlReachIn_cycle_elim (M : NLMachine) (x : Word) (c₁ c₂ : Nat) :
    NLReaches M x c₁ c₂ ↔ NLReachIn M x (M.configCount x.length) c₁ c₂ :=
  graphReachIn_cycle_elim (nlStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) x)
    (M.configCount x.length) (fun _ _ _ h => (nlStep_lt _ _ _ _ h).2) c₁ c₂
/-- `M` accepts from initial configuration `c₀` if some accepting `.det (.halt true)` configuration
is reachable within `M.configCount x.length` steps. -/
def nlAcceptsFrom (M : NLMachine) (x : Word) (c₀ : Nat) : Prop :=
  ∃ cAcc < M.configCount x.length, NLReachIn M x (M.configCount x.length) c₀ cAcc ∧ M.isAcceptCfg x.length cAcc = true
/-- Language class `NL` (`InNL`): languages accepted by a well-formed `O(log n)`-space
nondeterministic register machine starting from configuration `0`. -/
def InNL (L : Word → Bool) : Prop := ∃ M : NLMachine, M.WellFormed ∧ ∀ x : Word, L x = true ↔ nlAcceptsFrom M x 0
/-- Multi-bit string function `G : Word → Word` witnessable in `NL`. -/
def NLWitnessable (G : Word → Word) (lenFn : Nat → Nat) : Prop :=
  (∀ x : Word, (G x).length = lenFn x.length) ∧
  ∃ (Mpos Mneg : NLMachine), Mpos.WellFormed ∧ Mneg.WellFormed ∧ 1 ≤ Mpos.numRegs ∧ 1 ≤ Mneg.numRegs ∧
    (∀ n, lenFn n ≤ lsRegBound Mpos.spaceExp n) ∧ (∀ n, lenFn n ≤ lsRegBound Mneg.spaceExp n) ∧
    ∀ (x : Word) (i : Nat), i < lenFn x.length →
      (OracleCircuit.lookup (G x) i = true ↔ nlAcceptsFrom Mpos x i) ∧
      (OracleCircuit.lookup (G x) i = false ↔ nlAcceptsFrom Mneg x i)
/-- Every `lsRunCfg` trace of deterministic machine `M` yields an `NLReachIn` trace in `M.toNLMachine`. -/
theorem lsRunCfg_to_nlReachIn (M : LSMachine) (hM : M.WellFormed) (x : Word) :
    ∀ (k c₀ : Nat), c₀ < M.configCount x.length →
      NLReachIn M.toNLMachine x k c₀ (lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x c₀ k)
  | 0, c₀, hc₀ =>
      ⟨by simpa [LSMachine.toNLMachine, NLMachine.configCount, LSMachine.configCount, lsConfigCount] using hc₀, rfl⟩
  | k + 1, c₀, hc₀ => by
      let B := lsRegBound M.spaceExp x.length; have hB : 0 < B := lsRegBound_pos _ _
      let c₁ := lsStepCfg M.prog M.numRegs B x c₀; have hc₁ := lsStepCfg_lt M.prog M.numRegs B hB x hc₀
      have hih := lsRunCfg_to_nlReachIn M hM x k c₁ hc₁
      have hc₀' : c₀ < M.prog.length * B ^ M.numRegs := by simpa [LSMachine.configCount, lsConfigCount] using hc₀
      have hc₁' : c₁ < M.prog.length * B ^ M.numRegs := by simpa [LSMachine.configCount, lsConfigCount] using hc₁
      have hV_eq : M.toNLMachine.configCount x.length = M.prog.length * B ^ M.numRegs := by
        simp [LSMachine.toNLMachine, NLMachine.configCount, lsConfigCount, B]
      have hpc : pcOf B M.numRegs c₀ < M.prog.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hedge : nlStep M.toNLMachine.prog M.numRegs B x c₀ c₁ = true := by
        dsimp only [nlStep, LSMachine.toNLMachine]
        simp only [List.length_map, hc₀', hc₁', and_self, ↓reduceIte,
          List.getElem?_map, List.getElem?_eq_getElem hpc, Option.map_some]
        dsimp only [c₁, lsStepCfg, lsStepState]; simp only [List.getElem?_eq_getElem hpc, decide_eq_true_eq]
      have h1 : GraphReachIn (nlStep M.toNLMachine.prog M.toNLMachine.numRegs
          (lsRegBound M.toNLMachine.spaceExp x.length) x) (M.toNLMachine.configCount x.length) 1 c₀ c₁ :=
        Or.inr ⟨c₀, hV_eq ▸ hc₀', ⟨hV_eq ▸ hc₀', rfl⟩, hedge⟩
      simpa [lsRunCfg, NLReachIn, Nat.add_comm 1 k] using graphReachIn_trans h1 hih
/-- Every `NLReachIn` path inside `M.toNLMachine` follows `lsRunCfg`. -/
theorem nlReachIn_det_unique (M : LSMachine) (x : Word) :
    ∀ {k c₀ c' : Nat}, NLReachIn M.toNLMachine x k c₀ c' →
      ∃ t ≤ k, c' = lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x c₀ t
  | 0, _, _, h => ⟨0, Nat.le_refl 0, h.2.symm⟩
  | k + 1, c₀, c', h => by
      rcases h with h1 | ⟨w, _, h1, hedge⟩
      · obtain ⟨t, ht, hreq⟩ := nlReachIn_det_unique M x h1; exact ⟨t, Nat.le_succ_of_le ht, hreq⟩
      · obtain ⟨t, ht, hreq⟩ := nlReachIn_det_unique M x h1
        have hstep : c' = lsStepCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x w := by
          dsimp only [nlStep] at hedge; split_ifs at hedge with hlt
          have hpc : pcOf (lsRegBound M.spaceExp x.length) M.numRegs w < M.prog.length := by
            dsimp only [pcOf]
            exact Nat.div_lt_of_lt_mul (by simp [LSMachine.toNLMachine] at hlt; rw [Nat.mul_comm]; exact hlt.1)
          simp only [LSMachine.toNLMachine, List.getElem?_map, List.getElem?_eq_getElem hpc,
            Option.map_some, decide_eq_true_eq, List.length_map] at hedge
          dsimp only [lsStepCfg, lsStepState]; rw [List.getElem?_eq_getElem hpc]; exact hedge
        have hrun : lsStepCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x
            (lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x c₀ t) =
            lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x c₀ (t + 1) := by
          clear h1 hedge hstep hreq ht
          induction t generalizing c₀ with | zero => rfl | succ _ ih => dsimp [lsRunCfg]; exact ih _
        rw [hstep, hreq, hrun]; exact ⟨t + 1, Nat.succ_le_succ ht, rfl⟩
/-- Once deterministic `M` reaches `.halt b`, `lsRunCfg` stays at the same configuration forever. -/
theorem lsRunCfg_halt_stable (M : LSMachine) (x : Word) :
    ∀ {c : Nat} {b : Bool}, lsIsHaltWith M.prog M.numRegs (lsRegBound M.spaceExp x.length) c b = true →
      ∀ t : Nat, lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x c t = c := by
  intro c b hc t
  have hfix : lsStepCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x c = c := by
    dsimp only [lsIsHaltWith] at hc
    cases hp : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs c]? with
    | none => rw [hp] at hc; cases hc
    | some ins => rw [hp] at hc; cases ins with
      | halt accept => dsimp [lsStepCfg, lsStepState]; rw [hp]; exact encodeCfg_decode (lsRegBound_pos _ _) _ _
      | _ => simp at hc
  induction t with | zero => rfl | succ t ih => dsimp [lsRunCfg]; rw [hfix, ih]
/-- Additive composition of `lsRunCfg`. -/
theorem lsRunCfg_add (prog : List LSInstr) (r B : Nat) (x : Word) (c : Nat) :
    ∀ t₁ t₂ : Nat, lsRunCfg prog r B x c (t₁ + t₂) = lsRunCfg prog r B x (lsRunCfg prog r B x c t₁) t₂
  | 0, _ => by rw [Nat.zero_add]; rfl
  | t₁ + 1, t₂ => by rw [Nat.succ_add]; dsimp [lsRunCfg]; exact lsRunCfg_add prog r B x _ t₁ t₂
/-- Exact correspondence between deterministic acceptance and `nlAcceptsFrom M.toNLMachine`. -/
theorem lsHaltsWithFrom_iff_nlAcceptsFrom (M : LSMachine) (hM : M.WellFormed) (x : Word)
    {c₀ : Nat} (hc₀ : c₀ < M.configCount x.length) :
    lsHaltsWithFrom M x c₀ true ↔ nlAcceptsFrom M.toNLMachine x c₀ := by
  let B := lsRegBound M.spaceExp x.length; let V := M.configCount x.length
  have hB := lsRegBound_pos M.spaceExp x.length
  have hV_eq : M.toNLMachine.configCount x.length = V := by
    simp [LSMachine.toNLMachine, NLMachine.configCount, LSMachine.configCount, lsConfigCount, V]
  constructor
  · intro h; let cEnd := lsRunCfg M.prog M.numRegs B x c₀ V
    have hlt_run : ∀ k c, c < V → lsRunCfg M.prog M.numRegs B x c k < V := fun k => by
      induction k with | zero => exact fun _ hc => hc | succ k ih => exact fun c hc => ih _ (lsStepCfg_lt _ _ _ hB x hc)
    have hacc : M.toNLMachine.isAcceptCfg x.length cEnd = true := by
      dsimp only [lsHaltsWithFrom, lsIsHaltWith] at h; dsimp only [NLMachine.isAcceptCfg, LSMachine.toNLMachine]
      rw [List.getElem?_map]; cases hp : M.prog[pcOf B M.numRegs cEnd]? with
      | none => rw [hp] at h; cases h
      | some ins => rw [hp] at h; cases ins with | halt b => cases b <;> simp at h ⊢ | _ => simp at h
    exact ⟨cEnd, hV_eq ▸ hlt_run V c₀ hc₀, hV_eq ▸ lsRunCfg_to_nlReachIn M hM x V c₀ hc₀, hacc⟩
  · rintro ⟨cAcc, _, hreach, hacc⟩; obtain ⟨t, ht, hceq⟩ := nlReachIn_det_unique M x hreach
    have hhalt : lsIsHaltWith M.prog M.numRegs B cAcc true = true := by
      dsimp only [NLMachine.isAcceptCfg, LSMachine.toNLMachine] at hacc; dsimp only [lsIsHaltWith]
      rw [List.getElem?_map] at hacc; cases hp : M.prog[pcOf B M.numRegs cAcc]? with
      | none => rw [hp] at hacc; cases hacc
      | some ins => rw [hp] at hacc; cases ins with | halt b => cases b <;> simp at hacc ⊢ | _ => simp at hacc
    have hsub : V = t + (V - t) := by rw [hV_eq] at ht; omega
    change lsIsHaltWith M.prog M.numRegs B (lsRunCfg M.prog M.numRegs B x c₀ V) true = true
    rw [hsub, lsRunCfg_add, ← hceq, lsRunCfg_halt_stable M x hhalt (V - t)]; exact hhalt
/-- Inclusion `L ⊆ NL` (`InL L → InNL L`). -/
theorem inL_subset_inNL : ∀ L : Word → Bool, InL L → InNL L := by
  rintro L ⟨M, hM, hL⟩; refine ⟨M.toNLMachine, M.toNLMachine_wf hM, fun x => ?_⟩
  have hiff := lsHaltsWithFrom_iff_nlAcceptsFrom M hM x (Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _)))
  refine ⟨fun hl => hiff.mp (hl ▸ hL x), fun ha => ?_⟩
  have h1 := hiff.mpr ha; cases hb : L x; swap; rfl
  have h2 := hL x; rw [hb] at h2; dsimp only [lsHaltsWith, lsHaltsWithFrom, lsIsHaltWith] at h1 h2
  cases hp : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs
    (lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x 0 (M.configCount x.length))]? with
  | none => rw [hp] at h1; cases h1
  | some ins => rw [hp] at h1 h2; cases ins with | halt b => cases b <;> simp_all | _ => simp at h1

/-! ### 3.2: Compositional `NLBlock` Reasoning & Unified `NLBitOracle` -/
/-- `NLInstr.valid` is monotone in `r` and `lim`. -/
theorem NLInstr.valid_mono {r₁ r₂ l₁ l₂ : Nat} (hr : r₁ ≤ r₂) (hl : l₁ ≤ l₂) :
    ∀ ins : NLInstr, ins.valid r₁ l₁ = true → ins.valid r₂ l₂ = true
  | .det i, h => LSInstr.valid_mono hr hl i h
  | .nondetBranch _ _, h => by
      simp only [NLInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; omega
/-- `NLInstr.valid` under shifting by `off`. -/
theorem NLInstr.valid_shift {r lim off : Nat} :
    ∀ ins : NLInstr, ins.valid r lim = true → (ins.shift off).valid r (lim + off) = true
  | .det i, h => LSInstr.valid_shift i h
  | .nondetBranch _ _, h => by
      simp only [NLInstr.shift, NLInstr.mapTarget, NLInstr.valid,
        Bool.and_eq_true, decide_eq_true_eq] at h ⊢; omega
/-- `NLInstr.mapTarget` composition for `shift`. -/
theorem NLInstr.shift_shift (a b : Nat) : ∀ ins : NLInstr, (ins.shift a).shift b = ins.shift (a + b)
  | .det i => by
      simp only [NLInstr.shift, NLInstr.mapTarget]
      congr 1; cases i <;> simp [LSInstr.mapTarget, Nat.add_assoc]
  | .nondetBranch _ _ => by simp [NLInstr.shift, NLInstr.mapTarget, Nat.add_assoc]
/-- Structural validity of an `NLBlock` over `r` registers, preserving registers `< base`,
never branching outside `[0, blk.length]`, and containing no accepting `.det (.halt true)`. -/
def NLBlockValid (r base : Nat) (blk : List NLInstr) : Prop :=
  ∀ ins ∈ blk, ins.valid r (blk.length + 1) = true ∧ ins.isNonAccept = true ∧
    match ins with
    | .det i => i.isNonHalt = true ∧ i.preservesBelow base = true
    | .nondetBranch _ _ => True
/-- Placement predicate: shifted `blk` sits at `[off, off + blk.length)` inside `P`. -/
def NLBlockAt (P : List NLInstr) (off : Nat) (blk : List NLInstr) : Prop :=
  off + blk.length ≤ P.length ∧
  ∀ i (hi : i < blk.length), P[off + i]? = some (blk[i].shift off)
/-- Lifts a valid `LSBlock` via `.det` to `NLBlockValid`. -/
theorem nlBlockValid_of_ls {r base : Nat} {b : List LSInstr} (hb : LSBlockValid r base b) :
    NLBlockValid r base (b.map NLInstr.det) := by
  intro ins hins
  obtain ⟨ins₀, h0, rfl⟩ := List.mem_map.mp hins
  obtain ⟨hv, hnh, hp⟩ := hb ins₀ h0
  refine ⟨by simpa [NLInstr.valid, List.length_map] using hv, ?_, hnh, hp⟩
  cases ins₀ <;> first | rfl | (simp [LSInstr.isNonHalt] at hnh)
/-- Lifts `LSBlockAt` to `NLBlockAt` under `List.map NLInstr.det`. -/
theorem nlBlockAt_of_ls {P : List LSInstr} {off : Nat} {b : List LSInstr}
    (h : LSBlockAt P off b) : NLBlockAt (P.map NLInstr.det) off (b.map NLInstr.det) := by
  refine ⟨by simp; exact h.1, fun i hi => ?_⟩
  rw [List.length_map] at hi
  rw [List.getElem?_map, h.2 i hi, List.getElem_map]; rfl

/-- Bounded-pc nondeterministic execution steps inside `[lo, hi)`: every step except possibly
the final destination has `lo ≤ pcOf B r c < hi`. -/
inductive NLBlockSteps (P : List NLInstr) (r B : Nat) (x : Word) (lo hi : Nat) :
    Nat → Nat → Nat → Prop where
  | refl {c : Nat} (hc : c < P.length * B ^ r) : NLBlockSteps P r B x lo hi 0 c c
  | step {k c₁ c₂ c₃ : Nat}
      (hIn : lo ≤ pcOf B r c₁ ∧ pcOf B r c₁ < hi)
      (hEdge : nlStep P r B x c₁ c₂ = true)
      (hRest : NLBlockSteps P r B x lo hi k c₂ c₃) :
      NLBlockSteps P r B x lo hi (k + 1) c₁ c₃
/-- Every `NLBlockSteps` trace yields an `NLReachIn` trace. -/
theorem nlBlockSteps_to_reachIn (P : List NLInstr) (r B : Nat) (x : Word) (lo hi : Nat) :
    ∀ {k c₁ c₂ : Nat}, NLBlockSteps P r B x lo hi k c₁ c₂ →
      GraphReachIn (nlStep P r B x) (P.length * B ^ r) k c₁ c₂
  | 0, c, _, .refl hc => ⟨hc, rfl⟩
  | k + 1, c₁, c₃, .step _ hedge hrest => by
      have h1 : GraphReachIn (nlStep P r B x) (P.length * B ^ r) 1 c₁ _ :=
        Or.inr ⟨c₁, (nlStep_lt _ _ _ _ hedge).1, ⟨(nlStep_lt _ _ _ _ hedge).1, rfl⟩, hedge⟩
      simpa [Nat.add_comm 1 k] using graphReachIn_trans h1 (nlBlockSteps_to_reachIn _ _ _ _ _ _ hrest)
/-- Sequential composition of `NLBlockSteps`. -/
theorem nlBlockSteps_trans {P : List NLInstr} {r B : Nat} {x : Word} {lo hi k₁ k₂ c₁ c₂ c₃ : Nat}
    (h1 : NLBlockSteps P r B x lo hi k₁ c₁ c₂)
    (h2 : NLBlockSteps P r B x lo hi k₂ c₂ c₃) :
    NLBlockSteps P r B x lo hi (k₁ + k₂) c₁ c₃ := by
  induction h1 with
  | refl => simpa using h2
  | step hIn hEdge _ ih =>
      rw [Nat.succ_add]; exact .step hIn hEdge (ih h2)
/-- Interval widening for `NLBlockSteps`. -/
theorem nlBlockSteps_mono_bounds {P : List NLInstr} {r B : Nat} {x : Word}
    {lo₁ hi₁ lo₂ hi₂ k c₁ c₂ : Nat} (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂)
    (h : NLBlockSteps P r B x lo₁ hi₁ k c₁ c₂) :
    NLBlockSteps P r B x lo₂ hi₂ k c₁ c₂ := by
  induction h with
  | refl hc => exact .refl hc
  | step hIn hEdge _ ih => exact .step ⟨by omega, by omega⟩ hEdge ih
/-- On a valid block `[off, off + blk.length)`, any `nlStep` from `pc ∈ [off, off + blk.length)`
lands at `pc' ∈ [off, off + blk.length]` and modifies no registers outside `base`. -/
theorem nlStep_in_block {P : List NLInstr} {r base B off : Nat} (hB : 0 < B) (x : Word)
    {blk : List NLInstr} (hVal : NLBlockValid r base blk) (hAt : NLBlockAt P off blk)
    {c₁ c₂ : Nat} (hIn : off ≤ pcOf B r c₁ ∧ pcOf B r c₁ < off + blk.length)
    (hedge : nlStep P r B x c₁ c₂ = true) :
    off ≤ pcOf B r c₂ ∧ pcOf B r c₂ ≤ off + blk.length ∧
    (∀ j < base, decodeRegs B r c₂ j = decodeRegs B r c₁ j) := by
  let idx := pcOf B r c₁ - off; have hidx : idx < blk.length := by omega
  have hp : P[pcOf B r c₁]? = some (blk[idx].shift off) := by
    rw [show pcOf B r c₁ = off + idx by omega]; exact hAt.2 idx hidx
  obtain ⟨hv, _, hdet⟩ := hVal blk[idx] (List.getElem_mem hidx)
  dsimp only [nlStep] at hedge; split_ifs at hedge with hc; rw [hp] at hedge
  cases hins : blk[idx] with
  | det i =>
      rw [hins] at hv hdet hedge; simp only [NLInstr.shift, NLInstr.mapTarget, decide_eq_true_eq] at hedge; subst hedge
      have hiv := LSInstr.valid_shift (off := off) i hv; have hpres := hdet.2
      have hst_ok := lsExecInstr_valid hB x (show pcOf B r c₁ < P.length by have := hAt.1; omega)
        (validRegs_decodeRegs hB r c₁) (i.shift off)
      have hdec := decodeRegs_encodeCfg hB r
        (lsExecInstr P.length r B x (pcOf B r c₁) (decodeRegs B r c₁) (i.shift off)).1 hst_ok.2
      dsimp only [LSInstr.shift] at hdec; rw [pcOf_encodeCfg hB]
      refine ⟨?_, ?_, fun j hj => ?_⟩ <;> (try rw [hdec]) <;> cases i <;>
        simp only [LSInstr.shift, LSInstr.mapTarget, lsExecInstr, LSInstr.valid,
          LSInstr.preservesBelow, Bool.and_eq_true, decide_eq_true_eq] at hv hiv hpres ⊢ <;>
        try (repeat' split_ifs) <;> try omega
      all_goals
        first
        | (cases hdet.1; done)
        | (rw [updateReg_ne (by omega)]; first | done | (rw [updateReg_ne (by omega)]))
  | nondetBranch n1 n2 =>
      rw [hins] at hedge hv
      simp only [NLInstr.shift, NLInstr.mapTarget, NLInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hedge hv
      have hp12 : off ≤ (if n1 + off < P.length then n1 + off else pcOf B r c₁) ∧
          (if n1 + off < P.length then n1 + off else pcOf B r c₁) ≤ off + blk.length ∧
          off ≤ (if n2 + off < P.length then n2 + off else pcOf B r c₁) ∧
          (if n2 + off < P.length then n2 + off else pcOf B r c₁) ≤ off + blk.length := by split_ifs <;> omega
      rcases hedge with rfl | rfl <;>
        (rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ (validRegs_decodeRegs hB r c₁)]; exact by simp_all)
/-- First-exit decomposition from a `GraphReachIn` path starting in `[off, off + blk.length)` and
ending at any configuration whose `pc ∉ [off, off + blk.length)`. -/
theorem nlGraphReach_firstExit {P : List NLInstr} {r base B off k c₁ c₂ : Nat}
    (hB : 0 < B) (x : Word) {blk : List NLInstr}
    (hVal : NLBlockValid r base blk) (hAt : NLBlockAt P off blk)
    (hStart : off ≤ pcOf B r c₁ ∧ pcOf B r c₁ < off + blk.length)
    (hEnd : ¬(off ≤ pcOf B r c₂ ∧ pcOf B r c₂ < off + blk.length))
    (hReach : GraphReachIn (nlStep P r B x) (P.length * B ^ r) k c₁ c₂) :
    ∃ k₁ k₂ cMid, k₁ + k₂ ≤ k ∧ 1 ≤ k₁ ∧
      NLBlockSteps P r B x off (off + blk.length) k₁ c₁ cMid ∧
      pcOf B r cMid = off + blk.length ∧
      GraphReachIn (nlStep P r B x) (P.length * B ^ r) k₂ cMid c₂ := by
  induction k generalizing c₁ with
  | zero => rcases hReach with ⟨_, rfl⟩; exact absurd hStart hEnd
  | succ k ih =>
      rcases (graphReachIn_succ_left (fun _ _ _ h => (nlStep_lt _ _ _ _ h).2)).mp hReach with
        ⟨_, rfl⟩ | ⟨w, hw, _, hedge, hwc₂⟩
      · exact absurd hStart hEnd
      · have hstep := nlStep_in_block hB x hVal hAt hStart hedge
        rcases Decidable.em (off ≤ pcOf B r w ∧ pcOf B r w < off + blk.length) with hwIn | hwOut
        · obtain ⟨k₁, k₂, cMid, hle, hk1, hbs, hpc, hrest⟩ := ih hwIn hwc₂
          exact ⟨k₁ + 1, k₂, cMid, by omega, by omega, .step hStart hedge hbs, hpc, hrest⟩
        · have hpcMid : pcOf B r w = off + blk.length := by omega
          exact ⟨1, k, w, by omega, by omega,
            .step hStart hedge (.refl (nlStep_lt _ _ _ _ hedge).2), hpcMid, hwc₂⟩
/-- Splits an `NLBlockSteps` trace over a wide interval `[lo, hi]` when starting inside a valid
sub-block `[off, off + blk.length)` and ending outside it. -/
theorem nlBlockSteps_firstExit {P : List NLInstr} {r base B lo hi off k c₁ c₂ : Nat}
    (hB : 0 < B) (x : Word) {blk : List NLInstr}
    (hVal : NLBlockValid r base blk) (hAt : NLBlockAt P off blk)
    (hStart : off ≤ pcOf B r c₁ ∧ pcOf B r c₁ < off + blk.length)
    (hEnd : ¬(off ≤ pcOf B r c₂ ∧ pcOf B r c₂ < off + blk.length))
    (hSteps : NLBlockSteps P r B x lo hi k c₁ c₂) :
    ∃ k₁ k₂ cMid, k₁ + k₂ = k ∧ 1 ≤ k₁ ∧
      NLBlockSteps P r B x off (off + blk.length) k₁ c₁ cMid ∧
      pcOf B r cMid = off + blk.length ∧
      NLBlockSteps P r B x lo hi k₂ cMid c₂ := by
  induction hSteps with
  | refl => exact absurd hStart hEnd
  | @step k' c₁ w c₃ _ hedge hrest ih =>
      have hstep := nlStep_in_block hB x hVal hAt hStart hedge
      rcases Decidable.em (off ≤ pcOf B r w ∧ pcOf B r w < off + blk.length) with hwIn | hwOut
      · obtain ⟨k₁, k₂, cMid, hsum, hk1, hbs, hpc, htail⟩ := ih hwIn hEnd
        exact ⟨k₁ + 1, k₂, cMid, by omega, by omega, .step hStart hedge hbs, hpc, htail⟩
      · have hpcMid : pcOf B r w = off + blk.length := by omega
        exact ⟨1, k', w, by omega, by omega,
          .step hStart hedge (.refl (nlStep_lt _ _ _ _ hedge).2), hpcMid, hrest⟩
/-- Monotonicity of `NLBlockValid` in `r` and antitonicity in `base`. -/
theorem nlBlockValid_mono {r₁ r₂ b₁ b₂ : Nat} (hr : r₁ ≤ r₂) (hb : b₂ ≤ b₁)
    {blk : List NLInstr} (h : NLBlockValid r₁ b₁ blk) : NLBlockValid r₂ b₂ blk := by
  intro ins hins; obtain ⟨hv, hna, hdet⟩ := h ins hins
  refine ⟨NLInstr.valid_mono hr (Nat.le_refl _) ins hv, hna, ?_⟩
  cases ins with
  | nondetBranch _ _ => trivial
  | det i =>
      refine ⟨hdet.1, ?_⟩
      have hp := hdet.2
      cases i <;> simp only [LSInstr.preservesBelow, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢ <;> omega
/-- At `pc = blk.length` inside `blk ++ [.halt false]`, `lsRunState` stays stationary forever. -/
theorem lsRunState_haltTail_stable (blk : List LSInstr) (r B : Nat) (x : Word) (regs : Nat → Nat) :
    ∀ t, lsRunState (blk ++ [.halt false]) r B x (blk.length, regs) t = (blk.length, regs)
  | 0 => rfl
  | t + 1 => by
      dsimp only [lsRunState, lsStepState]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      exact lsRunState_haltTail_stable blk r B x regs t
/-- `LSBlockAt (blk ++ [.halt false]) 0 blk` always holds. -/
theorem lsBlockAt_haltTail (blk : List LSInstr) :
    LSBlockAt (blk ++ [.halt false]) 0 blk := by
  refine ⟨by simp, fun i hi => ?_⟩
  have hsh : ∀ ins : LSInstr, ins.shift 0 = ins := fun ins => by
    cases ins <;> simp [LSInstr.shift, LSInstr.mapTarget]
  simp only [Nat.zero_add, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hsh]
/-- Every `NLBlockSteps` trace ends at a valid configuration `< P.length * B ^ r`. -/
theorem nlBlockSteps_dst_lt {P : List NLInstr} {r B : Nat} {x : Word} {lo hi : Nat} :
    ∀ {k c₁ c₂ : Nat}, NLBlockSteps P r B x lo hi k c₁ c₂ → c₂ < P.length * B ^ r
  | _, _, _, .refl hc => hc
  | _, _, _, .step _ _ hrest => nlBlockSteps_dst_lt hrest
/-- Shared single-step correspondence between `blk ++ [.halt false]` and its `.det`-lifted
placement inside `P` at `off`. -/
theorem lsStep_det_nl_iff {P : List NLInstr} {r B off : Nat} (hB : 0 < B) (x : Word)
    {blk : List LSInstr} (hVal : LSBlockValid r 0 blk) (hAtNl : NLBlockAt P off (blk.map NLInstr.det))
    (hExit : off + blk.length < P.length) {pc : Nat} (hpc : pc < blk.length)
    {regs : Nat → Nat} (hvr : ValidRegs B r regs) :
    let Pls := blk ++ [.halt false]; let st' := lsStepState Pls r B x (pc, regs)
    st'.1 ≤ blk.length ∧ ValidRegs B r st'.2 ∧
      ∀ c₂, nlStep P r B x (encodeCfg B r (off + pc) regs) c₂ = true ↔ c₂ = encodeCfg B r (off + st'.1) st'.2 := by
  let Pls := blk ++ [.halt false]
  have hp_ls : Pls[pc]? = some blk[pc] := by
    simp [Pls, List.getElem?_append_left hpc, List.getElem?_eq_getElem hpc]
  have hp_nl : P[off + pc]? = some (.det (blk[pc].shift off)) := by
    have h := hAtNl.2 pc (by simpa using hpc); rwa [List.getElem_map] at h
  have hst_ls : lsStepState Pls r B x (pc, regs) = lsExecInstr Pls.length r B x pc regs blk[pc] := by
    dsimp only [lsStepState]; rw [hp_ls]
  have hst_ok := lsExecInstr_valid hB x (show pc < Pls.length by simp [Pls]; omega) hvr blk[pc]
  obtain ⟨hv, hnh, _⟩ := hVal blk[pc] (List.getElem_mem hpc); have hiv := LSInstr.valid_shift (off := off) blk[pc] hv
  have hpc_le : (lsStepState Pls r B x (pc, regs)).1 ≤ blk.length := by
    rw [hst_ls]; cases hins : blk[pc] <;> simp only [hins, lsExecInstr, LSInstr.valid, LSInstr.isNonHalt,
      Bool.and_eq_true, decide_eq_true_eq] at hv hnh ⊢ <;> try (repeat' split_ifs) <;> try omega
  have hsh_eq : lsExecInstr P.length r B x (off + pc) regs (blk[pc].shift off) =
      (off + (lsExecInstr Pls.length r B x pc regs blk[pc]).1,
       (lsExecInstr Pls.length r B x pc regs blk[pc]).2) := by
    have hpls : Pls.length = blk.length + 1 := by simp [Pls]
    cases hins : blk[pc] <;> simp only [hins, LSInstr.shift, LSInstr.mapTarget, lsExecInstr, LSInstr.valid,
      Bool.and_eq_true, decide_eq_true_eq] at hv hiv ⊢ <;> try (repeat' split_ifs) <;> exact Prod.ext (by omega) rfl
  refine ⟨hpc_le, by rw [hst_ls]; exact hst_ok.2, fun c₂ => ?_⟩
  have hc1 : encodeCfg B r (off + pc) regs < P.length * B ^ r := encodeCfg_lt hB (by omega) regs
  dsimp only [nlStep]; constructor
  · intro h; split_ifs at h with hc; rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr, hp_nl] at h
    dsimp only at h ⊢; rw [hsh_eq, ← hst_ls, decide_eq_true_eq] at h; exact h
  · rintro rfl
    have hc2 : encodeCfg B r (off + (lsStepState Pls r B x (pc, regs)).1)
        (lsStepState Pls r B x (pc, regs)).2 < P.length * B ^ r := encodeCfg_lt hB (by omega) _
    dsimp only [Pls] at hc2; simp only [hc1, hc2, and_self, ↓reduceIte]
    rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr, hp_nl]; dsimp only; rw [hsh_eq, ← hst_ls, decide_eq_true_eq]
/-- Completeness for `.det` lifting via `blk ++ [.halt false]`. -/
theorem lsReaches_haltTail_to_nlBlockSteps {P : List NLInstr} {r B off : Nat}
    (hB : 0 < B) (x : Word) {blk : List LSInstr}
    (hVal : LSBlockValid r 0 blk) (hAtNl : NLBlockAt P off (blk.map NLInstr.det))
    (hExit : off + blk.length < P.length) {regs₁ regs₂ : Nat → Nat} (hr₁ : ValidRegs B r regs₁)
    (hReach : LSReaches (blk ++ [.halt false]) r B x 0 regs₁ blk.length regs₂) :
    ∃ k, NLBlockSteps P r B x off (off + blk.length) k
      (encodeCfg B r off regs₁) (encodeCfg B r (off + blk.length) regs₂) := by
  let Pls := blk ++ [.halt false]
  have haux : ∀ k pc regs, pc < blk.length → ValidRegs B r regs →
      (lsRunState Pls r B x (pc, regs) k).1 = blk.length →
      ∃ m, NLBlockSteps P r B x off (off + blk.length) m
        (encodeCfg B r (off + pc) regs)
        (encodeCfg B r (off + blk.length) (lsRunState Pls r B x (pc, regs) k).2) := fun k => by
    induction k with
    | zero => intro pc _ hlt _ heq; dsimp [lsRunState] at heq; omega
    | succ k ih =>
        intro pc regs hlt hvr hgoal
        obtain ⟨hle, hvr', hiff⟩ := lsStep_det_nl_iff hB x hVal hAtNl hExit hlt hvr
        have hIn : off ≤ pcOf B r (encodeCfg B r (off + pc) regs) ∧
            pcOf B r (encodeCfg B r (off + pc) regs) < off + blk.length := by rw [pcOf_encodeCfg hB]; omega
        let st' := lsStepState Pls r B x (pc, regs)
        have hedge := (hiff (encodeCfg B r (off + st'.1) st'.2)).mpr rfl
        rcases Decidable.em (st'.1 < blk.length) with hlt' | hge'
        · obtain ⟨m, hm⟩ := ih st'.1 st'.2 hlt' hvr' hgoal; exact ⟨m + 1, .step hIn hedge hm⟩
        · have hst_eq : st'.1 = blk.length := by dsimp only [st', Pls] at hle hge' ⊢; omega
          have hst_eta : lsRunState Pls r B x st' k = (blk.length, st'.2) := by
            rw [show st' = (blk.length, st'.2) from Prod.ext hst_eq rfl]
            exact lsRunState_haltTail_stable blk r B x st'.2 k
          have hedge' : nlStep P r B x (encodeCfg B r (off + pc) regs)
              (encodeCfg B r (off + blk.length) st'.2) = true := by
            simpa [st', hst_eq] using hedge
          dsimp only [lsRunState]
          change ∃ m, NLBlockSteps P r B x off (off + blk.length) m (encodeCfg B r (off + pc) regs)
            (encodeCfg B r (off + blk.length) (lsRunState Pls r B x st' k).2)
          rw [hst_eta]; exact ⟨1, .step hIn hedge' (.refl (encodeCfg_lt hB hExit _))⟩
  obtain ⟨t, ht⟩ := hReach
  rcases Decidable.em (blk.length = 0) with hb0 | hb_pos
  · have ht0 : lsRunState Pls r B x (0, regs₁) t = (0, regs₁) := by
      have : (0 : Nat) = blk.length := hb0.symm; rw [this, lsRunState_haltTail_stable blk r B x regs₁ t]
    rw [ht0, Prod.mk.injEq] at ht
    exact ⟨0, by rw [hb0, ht.2]; exact .refl (encodeCfg_lt hB (by rw [hb0] at hExit; exact hExit) _)⟩
  · obtain ⟨m, hm⟩ := haux t 0 regs₁ (by omega) hr₁ (by rw [ht]); rw [ht] at hm; exact ⟨m, by simpa using hm⟩
/-- Soundness for `.det` lifting: any `NLBlockSteps` trace reaching `off + blk.length` follows
`lsRunState (blk ++ [.halt false])` uniquely. -/
theorem nlBlockSteps_det_to_lsRunState {P : List NLInstr} {r B off : Nat}
    (hB : 0 < B) (x : Word) {blk : List LSInstr}
    (hVal : LSBlockValid r 0 blk) (hAtNl : NLBlockAt P off (blk.map NLInstr.det))
    (hExit : off + blk.length < P.length) :
    ∀ {k pc : Nat} {regs : Nat → Nat} {cOut : Nat},
      pc ≤ blk.length → ValidRegs B r regs →
      NLBlockSteps P r B x off (off + blk.length) k (encodeCfg B r (off + pc) regs) cOut →
      pcOf B r cOut = off + blk.length →
      ∃ t, lsRunState (blk ++ [.halt false]) r B x (pc, regs) t = (blk.length, decodeRegs B r cOut) := by
  intro k; induction k with
  | zero =>
      intro pc regs cOut _ hvr hsteps hpcOut; cases hsteps
      rw [pcOf_encodeCfg hB] at hpcOut
      have heq : pc = blk.length := by omega
      subst heq
      rw [decodeRegs_encodeCfg hB r _ hvr]; exact ⟨0, rfl⟩
  | succ k ih =>
      intro pc regs cOut _ hvr hsteps hpcOut
      cases hsteps with
      | @step _ _ w _ hIn hedge hrest =>
          rw [pcOf_encodeCfg hB] at hIn
          obtain ⟨hle, hvr', hiff⟩ := lsStep_det_nl_iff hB x hVal hAtNl hExit (by omega : pc < blk.length) hvr
          rw [(hiff w).mp hedge] at hrest
          obtain ⟨t, ht⟩ := ih hle hvr' hrest hpcOut
          exact ⟨t + 1, by dsimp only [lsRunState]; exact ht⟩

/-- Frame-preserving nondeterministic `O(log n)`-space bit oracle (self-certifying on exit):
every exiting trace writes `pred x regs (regs idxReg)` to `outReg` while preserving registers
`< baseReg` (`≠ outReg`), and at least one trace reaches the exit. -/
structure NLBitOracle (pred : Word → (Nat → Nat) → Nat → Bool) where
  -- Number of scratch registers required above `baseReg`.
  scratch : Nat
  -- Minimum space exponent `k` ensuring `B ≥ (n + 2)^k`.
  minExp : Nat
  -- Builds the single-exit `NLBlock` for `(baseReg, idxReg, outReg)`.
  build : (baseReg idxReg outReg : Nat) → List NLInstr
  -- Structural validity of the built block.
  valid : ∀ (baseReg idxReg outReg : Nat), idxReg < baseReg → outReg < baseReg →
    NLBlockValid (baseReg + scratch) 0 (build baseReg idxReg outReg)
  -- Soundness on exit.
  sound : ∀ (baseReg idxReg outReg r B : Nat) (x : Word) (P : List NLInstr) (off k : Nat)
    (regs : Nat → Nat) (cOut : Nat),
    idxReg < baseReg → outReg < baseReg → baseReg + scratch ≤ r →
    lsRegBound minExp x.length ≤ B → ValidRegs B r regs →
    NLBlockAt P off (build baseReg idxReg outReg) →
    NLBlockSteps P r B x off (off + (build baseReg idxReg outReg).length) k
      (encodeCfg B r off regs) cOut →
    pcOf B r cOut = off + (build baseReg idxReg outReg).length →
    let rg' := decodeRegs B r cOut
    rg' outReg = (if pred x regs (regs idxReg) then 1 else 0) ∧
    ∀ j < baseReg, j ≠ outReg → rg' j = regs j
  -- Completeness.
  complete : ∀ (baseReg idxReg outReg r B : Nat) (x : Word) (P : List NLInstr) (off : Nat)
    (regs : Nat → Nat),
    idxReg < baseReg → outReg < baseReg → baseReg + scratch ≤ r →
    lsRegBound minExp x.length ≤ B → ValidRegs B r regs →
    NLBlockAt P off (build baseReg idxReg outReg) →
    off + (build baseReg idxReg outReg).length < P.length →
    ∃ k cOut,
      NLBlockSteps P r B x off (off + (build baseReg idxReg outReg).length) k
        (encodeCfg B r off regs) cOut ∧
      pcOf B r cOut = off + (build baseReg idxReg outReg).length
/-- Lifts any deterministic `LSBitOracle pred` into a self-certifying `NLBitOracle pred`. -/
def nlBitOracle_of_ls {pred : Word → (Nat → Nat) → Nat → Bool} (O : LSBitOracle pred) : NLBitOracle pred where
  scratch := O.scratch; minExp := O.minExp; build := fun b i o => (O.build b i o).map NLInstr.det
  valid := fun b i o hi ho => nlBlockValid_of_ls (O.valid b i o hi ho)
  sound := fun base idxReg outReg r B x P off k regs cOut hi ho hr hB hvr hAt hSteps hpcOut => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB; set blk := O.build base idxReg outReg
    have hVal : LSBlockValid r 0 blk := lsBlockValid_mono hr (Nat.le_refl 0) (O.valid base idxReg outReg hi ho)
    have hAt' : NLBlockAt P off (blk.map NLInstr.det) := hAt
    have hExit : off + blk.length < P.length := by
      have hcOut := nlBlockSteps_dst_lt hSteps
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      rw [hpcOut, List.length_map] at hpcLt; exact hpcLt
    obtain ⟨regs', ⟨t2, ht2⟩, _, hout', hpres'⟩ := O.spec base idxReg outReg r B x
      (blk ++ [.halt false]) 0 regs hi ho hr hB hvr (lsBlockAt_haltTail blk) (by simp [blk])
    obtain ⟨t1, ht1⟩ := nlBlockSteps_det_to_lsRunState hB0 x hVal hAt' hExit (Nat.zero_le blk.length) hvr
      (by simpa [blk] using hSteps) (by simpa [blk] using hpcOut)
    let tmax := max t1 t2
    have hm1 : lsRunState (blk ++ [.halt false]) r B x (0, regs) tmax = (blk.length, decodeRegs B r cOut) := by
      rw [show tmax = t1 + (tmax - t1) by omega, lsRunState_add, ht1, lsRunState_haltTail_stable]
    have hm2 : lsRunState (blk ++ [.halt false]) r B x (0, regs) tmax = (blk.length, regs') := by
      rw [show tmax = t2 + (tmax - t2) by omega, lsRunState_add]
      rw [show (0 + (O.build base idxReg outReg).length : Nat) = blk.length by simp [blk]] at ht2
      rw [ht2, lsRunState_haltTail_stable]
    have hrg_eq : decodeRegs B r cOut = regs' := congrArg Prod.snd (hm1.symm.trans hm2)
    rw [hrg_eq]; exact ⟨hout', hpres'⟩
  complete := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hExit => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB; set blk := O.build base idxReg outReg
    have hVal : LSBlockValid r 0 blk := lsBlockValid_mono hr (Nat.le_refl 0) (O.valid base idxReg outReg hi ho)
    obtain ⟨regs', hReachLs, _, _, _⟩ := O.spec base idxReg outReg r B x (blk ++ [.halt false])
      0 regs hi ho hr hB hvr (lsBlockAt_haltTail blk) (by simp [blk])
    have hExit' : off + blk.length < P.length := by simpa [blk, List.length_map] using hExit
    obtain ⟨k, hk⟩ := lsReaches_haltTail_to_nlBlockSteps hB0 x hVal hAt hExit' hvr (by simpa [blk] using hReachLs)
    exact ⟨k, encodeCfg B r (off + blk.length) regs', by simpa [blk, List.length_map] using hk,
      by rw [pcOf_encodeCfg hB0, List.length_map]⟩
/-- Input word `X₀` lifted to `NLBitOracle`. -/
def nlInputOracle : NLBitOracle (fun x _ idx => OracleCircuit.lookup x idx) :=
  nlBitOracle_of_ls lsInputOracle
/-- Constant-false `NLBitOracle`. -/
def nlFalseOracle : NLBitOracle (fun _ _ _ => false) :=
  nlBitOracle_of_ls lsFalseOracle
/-- Every trace inside a valid `NLBlock` preserves registers `< base`. -/
theorem nlBlockSteps_preservesBelow {P : List NLInstr} {r base B off : Nat} (hB : 0 < B) (x : Word)
    {blk : List NLInstr} (hVal : NLBlockValid r base blk) (hAt : NLBlockAt P off blk) :
    ∀ {k c₁ c₂ : Nat}, NLBlockSteps P r B x off (off + blk.length) k c₁ c₂ →
      ∀ j < base, decodeRegs B r c₂ j = decodeRegs B r c₁ j
  | _, _, _, .refl _ => fun _ _ => rfl
  | _, _, _, .step hIn hedge hrest => fun j hj =>
      (nlBlockSteps_preservesBelow hB x hVal hAt hrest j hj).trans
        ((nlStep_in_block hB x hVal hAt hIn hedge).2.2 j hj)
/-- Helper lifting shifted sub-block placement from `NLBlockAt P off blk`. -/
private theorem nlBlockAt_sub {P blk sub : List NLInstr} {off subOff : Nat}
    (h : NLBlockAt P off blk) (hlen : subOff + sub.length ≤ blk.length)
    (hget : ∀ i (hi : i < sub.length), GetElem?.getElem? blk (subOff + i) = some (sub[i].shift subOff)) :
    NLBlockAt P (off + subOff) sub := by
  refine ⟨by have := h.1; omega, fun i hi => ?_⟩
  have h1 := h.2 (subOff + i) (by omega); rw [← Nat.add_assoc] at h1
  have h2 := getElem_eq_of_getElem? (l := blk) (i := subOff + i) (by omega) (hget i hi)
  rwa [h2, NLInstr.shift_shift, Nat.add_comm subOff off] at h1
private theorem nlBlockValid_shift_mem {r base off lim : Nat} {b : List NLInstr}
    (h : NLBlockValid r base b) (hlim : b.length + 1 + off ≤ lim) :
    ∀ ins ∈ b.map (NLInstr.shift off), ins.valid r lim = true ∧ ins.isNonAccept = true ∧
      match ins with | .det i => i.isNonHalt = true ∧ i.preservesBelow base = true | .nondetBranch _ _ => True := by
  intro ins hins; obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hins; obtain ⟨hv, hna, hdet⟩ := h i₀ hi₀
  refine ⟨NLInstr.valid_mono (Nat.le_refl r) hlim _ (NLInstr.valid_shift i₀ hv), ?_, ?_⟩
  · cases i₀ with
    | nondetBranch _ _ => rfl
    | det i => cases i <;> first | rfl | exact hna
  · cases i₀ with
    | nondetBranch _ _ => trivial
    | det i =>
        dsimp only [NLInstr.shift, NLInstr.mapTarget]
        exact ⟨by cases i <;> exact hdet.1, by cases i <;> exact hdet.2⟩
/-- Sequential composition of two `NLBlock`s. -/
def nlSeq (b₁ b₂ : List NLInstr) : List NLInstr := b₁ ++ b₂.map (NLInstr.shift b₁.length)
/-- Length of `nlSeq`. -/
@[simp] theorem nlSeq_length (b₁ b₂ : List NLInstr) : (nlSeq b₁ b₂).length = b₁.length + b₂.length := by simp [nlSeq]
/-- Validity of `nlSeq`. -/
theorem nlBlockValid_seq {r base : Nat} {b₁ b₂ : List NLInstr}
    (h₁ : NLBlockValid r base b₁) (h₂ : NLBlockValid r base b₂) : NLBlockValid r base (nlSeq b₁ b₂) := by
  intro ins hins; rcases List.mem_append.mp hins with h | h
  · obtain ⟨hv, hna, hdet⟩ := h₁ ins h; exact ⟨NLInstr.valid_mono (Nat.le_refl r) (by simp) ins hv, hna, hdet⟩
  · exact nlBlockValid_shift_mem h₂ (by simp; omega) ins h
/-- Left sub-block placement of `nlSeq`. -/
theorem nlBlockAt_seq_left {P : List NLInstr} {off : Nat} {b₁ b₂ : List NLInstr}
    (h : NLBlockAt P off (nlSeq b₁ b₂)) : NLBlockAt P off b₁ := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  simpa [nlSeq, List.getElem_append_left hi] using h.2 i (by simp; omega)
/-- Right sub-block placement of `nlSeq`. -/
theorem nlBlockAt_seq_right {P : List NLInstr} {off : Nat} {b₁ b₂ : List NLInstr}
    (h : NLBlockAt P off (nlSeq b₁ b₂)) : NLBlockAt P (off + b₁.length) b₂ :=
  nlBlockAt_sub h (by simp) fun i hi => by
    simp [nlSeq, List.getElem?_append_right (Nat.le_add_right _ _), List.getElem?_eq_getElem hi]
/-- Completeness for `nlSeq`: concatenates exiting traces of `b₁` and `b₂`. -/
theorem nlBlockSteps_seq {P : List NLInstr} {r B off k₁ k₂ : Nat} {x : Word} {b₁ b₂ : List NLInstr} {c₀ c₁ c₂ : Nat}
    (h1 : NLBlockSteps P r B x off (off + b₁.length) k₁ c₀ c₁)
    (h2 : NLBlockSteps P r B x (off + b₁.length) (off + b₁.length + b₂.length) k₂ c₁ c₂) :
    NLBlockSteps P r B x off (off + (nlSeq b₁ b₂).length) (k₁ + k₂) c₀ c₂ := by
  rw [nlSeq_length, ← Nat.add_assoc]
  exact nlBlockSteps_trans (nlBlockSteps_mono_bounds (Nat.le_refl _) (by omega) h1)
    (nlBlockSteps_mono_bounds (by omega) (Nat.le_refl _) h2)
/-- Soundness decomposition for `nlSeq`: any trace exiting `nlSeq b₁ b₂` splits at `off + b₁.length`. -/
theorem nlBlockSteps_seq_split {P : List NLInstr} {r base B off k c₀ cOut : Nat} (hB : 0 < B) (x : Word)
    {b₁ b₂ : List NLInstr} (hV1 : NLBlockValid r base b₁) (hV2 : NLBlockValid r base b₂)
    (hAt : NLBlockAt P off (nlSeq b₁ b₂))
    (hSteps : NLBlockSteps P r B x off (off + (nlSeq b₁ b₂).length) k c₀ cOut)
    (hpc0 : pcOf B r c₀ = off) (hpcOut : pcOf B r cOut = off + (nlSeq b₁ b₂).length) :
    ∃ k₁ k₂ cMid, k₁ + k₂ = k ∧ NLBlockSteps P r B x off (off + b₁.length) k₁ c₀ cMid ∧
      pcOf B r cMid = off + b₁.length ∧
      NLBlockSteps P r B x (off + b₁.length) (off + b₁.length + b₂.length) k₂ cMid cOut := by
  have hc0_lt : c₀ < P.length * B ^ r := by
    cases hSteps with | refl hc => exact hc | step _ h _ => exact (nlStep_lt _ _ _ _ h).1
  rcases Nat.eq_zero_or_pos b₁.length with hb1 | hb1
  · exact ⟨0, k, c₀, by omega, .refl hc0_lt, by omega, by simpa [hb1, nlSeq_length] using hSteps⟩
  · obtain ⟨k₁, k₂, cMid, hsum, _, hs1, hpcMid, hrest⟩ := nlBlockSteps_firstExit hB x hV1 (nlBlockAt_seq_left hAt)
      (by omega) (by rw [hpcOut, nlSeq_length]; omega) hSteps
    rcases Nat.eq_zero_or_pos b₂.length with hb2 | hb2
    · cases hrest with
      | refl => exact ⟨k₁, 0, cOut, by omega, hs1, hpcMid, .refl (nlBlockSteps_dst_lt hs1)⟩
      | step hIn _ _ => rw [hpcMid, nlSeq_length, hb2] at hIn; omega
    · obtain ⟨k2a, k2b, cMid2, hsum2, _, hs2, hpc2, htail⟩ := nlBlockSteps_firstExit hB x hV2
        (nlBlockAt_seq_right hAt) (by omega) (by rw [hpcOut, nlSeq_length]; omega) hrest
      cases htail with
      | refl => exact ⟨k₁, k₂, cMid, hsum, hs1, hpcMid, by simpa [← hsum2] using hs2⟩
      | step hIn _ _ => rw [hpc2, nlSeq_length] at hIn; omega
/-- Unconditional `NLInstr` jump to `target`. -/
def nlJump (target : Nat) : NLInstr := .det (.branchEq 0 0 target target)
/-- Unrecoverable abort self-loop block `[nlJump 0]`. -/
def nlAbort : List NLInstr := [nlJump 0]
/-- Validity of `nlAbort`. -/
theorem nlBlockValid_abort {r base : Nat} (hr : 1 ≤ r) : NLBlockValid r base nlAbort := fun ins h => by
  rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [nlJump, NLInstr.valid, LSInstr.valid]; omega, rfl, rfl, rfl⟩
/-- Soundness of `nlAbort`: no trace can reach `off + nlAbort.length` from `off`. -/
theorem nlBlockSteps_abort_false {P : List NLInstr} {r B off : Nat} (hB : 0 < B) (x : Word)
    (hAt : NLBlockAt P off nlAbort) :
    ∀ {k c₀ cOut : Nat}, NLBlockSteps P r B x off (off + nlAbort.length) k c₀ cOut →
      pcOf B r c₀ = off → pcOf B r cOut = off + nlAbort.length → False
  | 0, _, _, .refl _, h0, h1 => by simp [nlAbort] at h1; omega
  | _ + 1, _, _, .step _ hedge hrest, h0, h1 => by
      have hp : P[off]? = some (nlJump off) := by
        simpa [nlAbort, nlJump, NLInstr.shift, NLInstr.mapTarget, LSInstr.shift, LSInstr.mapTarget] using
          hAt.2 0 (by simp [nlAbort])
      dsimp only [nlStep] at hedge; split_ifs at hedge with hc; rw [h0, hp] at hedge
      simp only [nlJump, lsExecInstr, decide_eq_true_eq] at hedge
      split_ifs at hedge <;> (subst hedge; exact nlBlockSteps_abort_false hB x hAt hrest (pcOf_encodeCfg hB r _ _) h1)
/-- Generic 2-way branching `NLBlock` combinator parameterized by header instruction `hdr n1 n2`. -/
def nlBranch2 (hdr : Nat → Nat → NLInstr) (b₁ b₂ : List NLInstr) : List NLInstr :=
  [hdr 1 (1 + b₁.length + 1)] ++ b₁.map (NLInstr.shift 1) ++
    [nlJump (1 + b₁.length + 1 + b₂.length)] ++ b₂.map (NLInstr.shift (1 + b₁.length + 1))
/-- Length of `nlBranch2`. -/
@[simp] theorem nlBranch2_length (hdr : Nat → Nat → NLInstr) (b₁ b₂ : List NLInstr) :
    (nlBranch2 hdr b₁ b₂).length = 1 + b₁.length + 1 + b₂.length := by simp [nlBranch2]; omega
/-- Nondeterministic choice between `b₁` and `b₂`. -/
def nlChoice (b₁ b₂ : List NLInstr) : List NLInstr := nlBranch2 .nondetBranch b₁ b₂
/-- Conditional equality branch `if regs[a] = regs[b] then bT else bE` as an `NLBlock`. -/
def nlIfEq (a b : Nat) (bT bE : List NLInstr) : List NLInstr :=
  nlBranch2 (fun n1 n2 => .det (.branchEq a b n1 n2)) bT bE
/-- Conditional strict-inequality branch `if regs[a] < regs[b] then bT else bE` as an `NLBlock`. -/
def nlIfLt (a b : Nat) (bT bE : List NLInstr) : List NLInstr :=
  nlBranch2 (fun n1 n2 => .det (.branchLt a b n1 n2)) bT bE
/-- Validity of `nlBranch2`. -/
theorem nlBlockValid_branch2 {r base : Nat} (hr : 1 ≤ r) {hdr : Nat → Nat → NLInstr}
    (hhdr : ∀ n1 n2, (hdr n1 n2).valid r (max n1 n2 + 1) = true ∧ (hdr n1 n2).isNonAccept = true ∧
      match hdr n1 n2 with | .det i => i.isNonHalt = true ∧ i.preservesBelow base = true | .nondetBranch _ _ => True)
    {b₁ b₂ : List NLInstr} (h₁ : NLBlockValid r base b₁) (h₂ : NLBlockValid r base b₂) :
    NLBlockValid r base (nlBranch2 hdr b₁ b₂) := by
  intro ins hins; dsimp only [nlBranch2] at hins
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at hins
  rcases hins with ((rfl | h) | rfl) | h
  · obtain ⟨hv, hna, hdet⟩ := hhdr 1 (1 + b₁.length + 1)
    exact ⟨NLInstr.valid_mono (Nat.le_refl r) (by simp) _ hv, hna, hdet⟩
  · exact nlBlockValid_shift_mem h₁ (by simp; omega) ins (List.mem_map.mpr h)
  · exact ⟨by simp [nlJump, NLInstr.valid, LSInstr.valid]; omega, rfl, rfl, rfl⟩
  · exact nlBlockValid_shift_mem h₂ (by simp; omega) ins (List.mem_map.mpr h)
/-- Left branch placement of `nlBranch2`. -/
theorem nlBlockAt_branch2_left {P : List NLInstr} {off : Nat} {hdr : Nat → Nat → NLInstr}
    {b₁ b₂ : List NLInstr} (h : NLBlockAt P off (nlBranch2 hdr b₁ b₂)) : NLBlockAt P (off + 1) b₁ :=
  nlBlockAt_sub h (by simp; omega) fun i hi => by
    dsimp only [nlBranch2]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some]
private theorem nlStep_det_at {P : List NLInstr} {r B : Nat} {x : Word} {c1 c2 : Nat}
    (hc1 : c1 < P.length * B ^ r) (hc2 : c2 < P.length * B ^ r) {ins : LSInstr}
    (hp : P[pcOf B r c1]? = some (.det ins))
    (heq : c2 = encodeCfg B r (lsExecInstr P.length r B x (pcOf B r c1) (decodeRegs B r c1) ins).1
        (lsExecInstr P.length r B x (pcOf B r c1) (decodeRegs B r c1) ins).2) : nlStep P r B x c1 c2 = true := by
  dsimp only [nlStep]; split_ifs with h; rw [hp]; exact decide_eq_true heq; exact absurd ⟨hc1, hc2⟩ h
private theorem nlStep_jump_at {P : List NLInstr} {r B tgt : Nat} (x : Word) {c1 : Nat}
    (hB : 0 < B) (hc1 : c1 < P.length * B ^ r) (htgt : tgt < P.length) (hp : P[pcOf B r c1]? = some (nlJump tgt)) :
    nlStep P r B x c1 (encodeCfg B r tgt (decodeRegs B r c1)) = true :=
  nlStep_det_at hc1 (encodeCfg_lt hB htgt _) hp (by dsimp only [nlJump, lsExecInstr]; simp only [htgt, ↓reduceIte])
/-- Right branch placement of `nlBranch2`. -/
theorem nlBlockAt_branch2_right {P : List NLInstr} {off : Nat} {hdr : Nat → Nat → NLInstr}
    {b₁ b₂ : List NLInstr} (h : NLBlockAt P off (nlBranch2 hdr b₁ b₂)) :
    NLBlockAt P (off + 1 + b₁.length + 1) b₂ := by
  rw [show off + 1 + b₁.length + 1 = off + (1 + b₁.length + 1) by omega]
  exact nlBlockAt_sub h (by simp) fun i hi => by
    dsimp only [nlBranch2]
    have hpre : ([hdr 1 (1 + b₁.length + 1)] ++ b₁.map (NLInstr.shift 1) ++
        [nlJump (1 + b₁.length + 1 + b₂.length)]).length = 1 + b₁.length + 1 := by simp; omega
    rw [List.getElem?_append_right (by rw [hpre]; omega), hpre, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
private theorem nlBlockAt_branch2_jump {P : List NLInstr} {off : Nat} {hdr : Nat → Nat → NLInstr}
    {b₁ b₂ : List NLInstr} (h : NLBlockAt P off (nlBranch2 hdr b₁ b₂)) :
    P[off + 1 + b₁.length]? = some (nlJump (off + (nlBranch2 hdr b₁ b₂).length)) := by
  have h1 := h.2 (1 + b₁.length) (by simp; omega)
  rw [show off + (1 + b₁.length) = off + 1 + b₁.length by omega] at h1
  have hpre : ([hdr 1 (1 + b₁.length + 1)] ++ b₁.map (NLInstr.shift 1)).length = 1 + b₁.length := by simp; omega
  have hget := getElem_eq_of_getElem? (l := nlBranch2 hdr b₁ b₂) (i := 1 + b₁.length) (by simp; omega) (by
    dsimp only [nlBranch2]; rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by rw [hpre]), hpre, Nat.sub_self, List.getElem?_cons_zero])
  rw [hget] at h1
  simpa [nlJump, NLInstr.shift, NLInstr.mapTarget, LSInstr.shift, LSInstr.mapTarget, Nat.add_comm] using h1
/-- Entering branch 1 of `nlBranch2` with an exiting trace of `b₁` yields an exiting trace of `nlBranch2`. -/
theorem nlBlockSteps_branch2_left {P : List NLInstr} {r B off k : Nat} {x : Word}
    {hdr : Nat → Nat → NLInstr} {b₁ b₂ : List NLInstr} {regs : Nat → Nat} {cOut : Nat}
    (hB : 0 < B) (hAt : NLBlockAt P off (nlBranch2 hdr b₁ b₂))
    (hExit : off + (nlBranch2 hdr b₁ b₂).length < P.length)
    (hStep0 : nlStep P r B x (encodeCfg B r off regs) (encodeCfg B r (off + 1) regs) = true)
    (hB1 : NLBlockSteps P r B x (off + 1) (off + 1 + b₁.length) k (encodeCfg B r (off + 1) regs) cOut)
    (hpc : pcOf B r cOut = off + 1 + b₁.length) :
    ∃ k', NLBlockSteps P r B x off (off + (nlBranch2 hdr b₁ b₂).length) k' (encodeCfg B r off regs)
      (encodeCfg B r (off + (nlBranch2 hdr b₁ b₂).length) (decodeRegs B r cOut)) := by
  have hc1 : encodeCfg B r (off + 1) regs < P.length * B ^ r :=
    encodeCfg_lt hB (by rw [nlBranch2_length] at hExit; omega) regs
  have hcEnd : encodeCfg B r (off + (nlBranch2 hdr b₁ b₂).length) (decodeRegs B r cOut) < P.length * B ^ r :=
    encodeCfg_lt hB hExit (decodeRegs B r cOut)
  have hedgeJ := nlStep_jump_at x hB (nlBlockSteps_dst_lt hB1) hExit (by rw [hpc]; exact nlBlockAt_branch2_jump hAt)
  exact ⟨_, nlBlockSteps_trans
    (nlBlockSteps_trans (.step (by rw [pcOf_encodeCfg hB, nlBranch2_length]; omega) hStep0 (.refl hc1))
      (nlBlockSteps_mono_bounds (by omega) (by rw [nlBranch2_length]; omega) hB1))
    (.step (by rw [hpc, nlBranch2_length]; omega) hedgeJ (.refl hcEnd))⟩
/-- Soundness decomposition inside branch 1 or branch 2 of `nlBranch2`. -/
theorem nlBlockSteps_branch2_elim {P : List NLInstr} {r base B off k : Nat} (hB : 0 < B) (x : Word)
    {hdr : Nat → Nat → NLInstr} {b₁ b₂ : List NLInstr} (hV1 : NLBlockValid r base b₁) (hV2 : NLBlockValid r base b₂)
    (hAt : NLBlockAt P off (nlBranch2 hdr b₁ b₂)) {c₁ cOut : Nat}
    (hSteps : NLBlockSteps P r B x off (off + (nlBranch2 hdr b₁ b₂).length) k c₁ cOut)
    (hpcOut : pcOf B r cOut = off + (nlBranch2 hdr b₁ b₂).length) :
    (pcOf B r c₁ = off + 1 → ∃ k₁ cMid, NLBlockSteps P r B x (off + 1) (off + 1 + b₁.length) k₁ c₁ cMid ∧
      pcOf B r cMid = off + 1 + b₁.length ∧ decodeRegs B r cOut = decodeRegs B r cMid) ∧
    (pcOf B r c₁ = off + 1 + b₁.length + 1 →
      NLBlockSteps P r B x (off + 1 + b₁.length + 1) (off + (nlBranch2 hdr b₁ b₂).length) k c₁ cOut) := by
  have hk0 : ∀ {m a b}, NLBlockSteps P r B x off (off + (nlBranch2 hdr b₁ b₂).length) m a b →
      pcOf B r a = off + (nlBranch2 hdr b₁ b₂).length → a = b := fun hs ha => by
    cases hs with | refl => rfl | step hIn _ _ => omega
  constructor
  · intro hpc1
    have hAfterJump : ∀ cMid m1 m2, NLBlockSteps P r B x (off + 1) (off + 1 + b₁.length) m1 c₁ cMid →
        pcOf B r cMid = off + 1 + b₁.length →
        NLBlockSteps P r B x off (off + (nlBranch2 hdr b₁ b₂).length) m2 cMid cOut →
        ∃ k₁ cM, NLBlockSteps P r B x (off + 1) (off + 1 + b₁.length) k₁ c₁ cM ∧
          pcOf B r cM = off + 1 + b₁.length ∧ decodeRegs B r cOut = decodeRegs B r cM := by
      intro cMid m1 _ hs1 hpcM hrest; cases hrest with
      | refl => rw [hpcM, nlBranch2_length] at hpcOut; omega
      | step _ hedge hrest2 =>
          have hExit : off + (nlBranch2 hdr b₁ b₂).length < P.length := by
            by_contra hno
            have hstuck : ∀ m u, pcOf B r u = off + 1 + b₁.length →
                NLBlockSteps P r B x off (off + (nlBranch2 hdr b₁ b₂).length) m u cOut → False := fun m => by
              induction m with
              | zero => intro u hu hr; cases hr; rw [hu, nlBranch2_length] at hpcOut; omega
              | succ m ih =>
                  intro u hu hr; cases hr with
                  | step _ he hrm =>
                      dsimp only [nlStep] at he; split_ifs at he with hcu
                      rw [hu, nlBlockAt_branch2_jump hAt] at he; simp only [nlJump, lsExecInstr, hno, ↓reduceIte] at he
                      exact ih _ (by rw [of_decide_eq_true he, pcOf_encodeCfg hB]) hrm
            exact hstuck _ _ hpcM (.step (by rw [hpcM, nlBranch2_length]; omega) hedge hrest2)
          dsimp only [nlStep] at hedge; split_ifs at hedge with hc; rw [hpcM, nlBlockAt_branch2_jump hAt] at hedge
          simp only [nlJump, lsExecInstr, hExit, ↓reduceIte, decide_eq_true_eq] at hedge
          rw [← hk0 hrest2 (by rw [hedge, pcOf_encodeCfg hB]), hedge,
            decodeRegs_encodeCfg hB r _ (validRegs_decodeRegs hB r cMid)]
          exact ⟨m1, cMid, hs1, hpcM, rfl⟩
    rcases Nat.eq_zero_or_pos b₁.length with hb1 | hb1
    · have hc1_lt : c₁ < P.length * B ^ r := by
        cases hSteps with | refl hc => exact hc | step _ h _ => exact (nlStep_lt _ _ _ _ h).1
      exact hAfterJump c₁ 0 k (.refl hc1_lt) (by rw [hpc1, hb1, Nat.add_zero]) hSteps
    · obtain ⟨k₁, k₂, cMid, _, _, hs1, hpcMid, hrest⟩ := nlBlockSteps_firstExit hB x hV1
        (nlBlockAt_branch2_left hAt) (by omega) (by rw [hpcOut, nlBranch2_length]; omega) hSteps
      exact hAfterJump cMid k₁ k₂ hs1 hpcMid hrest
  · intro hpc2; rcases Nat.eq_zero_or_pos b₂.length with hb2 | hb2
    · cases hSteps with | refl hc => exact .refl hc | step hIn _ _ => rw [nlBranch2_length] at hIn; omega
    · obtain ⟨k1, k2, cMid, hsum, _, hs2, hpcMid, htail⟩ := nlBlockSteps_firstExit hB x hV2
        (nlBlockAt_branch2_right hAt) (by omega) (by rw [hpcOut, nlBranch2_length]; omega) hSteps
      cases htail with
      | refl => rw [show off + (nlBranch2 hdr b₁ b₂).length = off + 1 + b₁.length + 1 + b₂.length by
                    rw [nlBranch2_length]; omega, show k = k1 by omega]; exact hs2
      | step hIn _ _ => rw [hpcMid, nlBranch2_length] at hIn; omega
/-- While loop `while regs[iReg] < regs[bReg] do body` in `NLBlock`. -/
def nlWhileLt (iReg bReg : Nat) (body : List NLInstr) : List NLInstr :=
  [.det (.branchLt iReg bReg 1 (1 + body.length + 1))] ++ body.map (NLInstr.shift 1) ++ [nlJump 0]
/-- Length of `nlWhileLt`. -/
@[simp] theorem nlWhileLt_length (iReg bReg : Nat) (body : List NLInstr) :
    (nlWhileLt iReg bReg body).length = 1 + body.length + 1 := by simp [nlWhileLt]; omega
/-- Validity of `nlWhileLt`. -/
theorem nlBlockValid_whileLt {r base iReg bReg : Nat} (hr : 1 ≤ r) (hi : iReg < r) (hb : bReg < r)
    {body : List NLInstr} (hBody : NLBlockValid r base body) : NLBlockValid r base (nlWhileLt iReg bReg body) := by
  intro ins hins; dsimp only [nlWhileLt] at hins; simp only [List.mem_append, List.mem_singleton, List.mem_map] at hins
  rcases hins with (rfl | h) | rfl
  · exact ⟨by simp [NLInstr.valid, LSInstr.valid, hi, hb], rfl, rfl, rfl⟩
  · exact nlBlockValid_shift_mem hBody (by simp) ins (List.mem_map.mpr h)
  · exact ⟨by simp [nlJump, NLInstr.valid, LSInstr.valid]; omega, rfl, rfl, rfl⟩
/-- Body placement inside `nlWhileLt`. -/
theorem nlBlockAt_whileLt_body {P : List NLInstr} {off iReg bReg : Nat} {body : List NLInstr}
    (h : NLBlockAt P off (nlWhileLt iReg bReg body)) : NLBlockAt P (off + 1) body :=
  nlBlockAt_sub h (by simp) fun i hi => by
    dsimp only [nlWhileLt]; rw [List.singleton_append, List.cons_append, Nat.add_comm 1 i,
      List.getElem?_cons_succ, List.getElem?_append_left (by simp [hi]), List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some]
private theorem nlWhileLt_hdr_at {P : List NLInstr} {off iReg bReg : Nat} {body : List NLInstr}
    (hAt : NLBlockAt P off (nlWhileLt iReg bReg body)) :
    P[off]? = some (.det (.branchLt iReg bReg (off + 1) (1 + body.length + 1 + off))) := by
  simpa [nlWhileLt, NLInstr.shift, NLInstr.mapTarget, LSInstr.shift, LSInstr.mapTarget, Nat.add_comm 1 off] using
    hAt.2 0 (by simp)
private theorem nlWhileLt_jump_at {P : List NLInstr} {off iReg bReg : Nat} {body : List NLInstr}
    (hAt : NLBlockAt P off (nlWhileLt iReg bReg body)) : P[off + 1 + body.length]? = some (nlJump off) := by
  have h1 := hAt.2 (1 + body.length) (by simp)
  rw [show off + (1 + body.length) = off + 1 + body.length by omega] at h1
  have hget := getElem_eq_of_getElem? (l := nlWhileLt iReg bReg body) (i := 1 + body.length) (by simp) (by
    dsimp only [nlWhileLt]; rw [List.singleton_append, List.cons_append, Nat.add_comm 1 body.length,
      List.getElem?_cons_succ, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self,
      List.getElem?_cons_zero])
  rw [hget] at h1
  simpa [nlJump, NLInstr.shift, NLInstr.mapTarget, LSInstr.shift, LSInstr.mapTarget, Nat.add_comm] using h1
private theorem nlStep_branchLt_at {P : List NLInstr} {r B off iReg bReg n1 n2 : Nat} (x : Word)
    {regs : Nat → Nat} (hB : 0 < B) (hvr : ValidRegs B r regs) (hc0 : encodeCfg B r off regs < P.length * B ^ r)
    (hp : P[off]? = some (.det (.branchLt iReg bReg n1 n2))) {tgt : Nat} (htgt : tgt < P.length)
    (hbr : tgt = if regs iReg < regs bReg then n1 else n2) :
    nlStep P r B x (encodeCfg B r off regs) (encodeCfg B r tgt regs) = true :=
  nlStep_det_at hc0 (encodeCfg_lt hB htgt _) (by rw [pcOf_encodeCfg hB]; exact hp) (by
    rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr]; dsimp only [lsExecInstr]; rw [← hbr]
    simp only [htgt, ↓reduceIte])
/-- Inductive soundness rule for `nlWhileLt`. -/
theorem nlBlockSteps_whileLt_sound {P : List NLInstr} {r base B off iReg bReg : Nat}
    (hB : 0 < B) (x : Word) {body : List NLInstr} (hBody : NLBlockValid r base body)
    (hAt : NLBlockAt P off (nlWhileLt iReg bReg body)) (hExit : off + (nlWhileLt iReg bReg body).length < P.length)
    (Inv : (Nat → Nat) → Prop)
    (hStep : ∀ regs k1 cMid, ValidRegs B r regs → Inv regs → regs iReg < regs bReg →
      NLBlockSteps P r B x (off + 1) (off + 1 + body.length) k1 (encodeCfg B r (off + 1) regs) cMid →
      pcOf B r cMid = off + 1 + body.length → Inv (decodeRegs B r cMid)) :
    ∀ k regs cOut, ValidRegs B r regs → Inv regs →
      NLBlockSteps P r B x off (off + (nlWhileLt iReg bReg body).length) k (encodeCfg B r off regs) cOut →
      pcOf B r cOut = off + (nlWhileLt iReg bReg body).length →
      Inv (decodeRegs B r cOut) ∧ ¬(decodeRegs B r cOut iReg < decodeRegs B r cOut bReg) := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
      intro regs cOut hvr hInv hSteps hpcOut; have hp0 := nlWhileLt_hdr_at hAt; have hback := nlWhileLt_jump_at hAt
      cases hSteps with
      | refl => rw [pcOf_encodeCfg hB, nlWhileLt_length] at hpcOut; omega
      | @step k' _ w _ hIn hedge hrest =>
          dsimp only [nlStep] at hedge; split_ifs at hedge with hc
          rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr, hp0] at hedge; simp only [lsExecInstr] at hedge
          rcases Decidable.em (regs iReg < regs bReg) with hlt | hge
          · simp only [hlt, ↓reduceIte, show off + 1 < P.length by rw [nlWhileLt_length] at hExit; omega] at hedge
            have hSub : ∀ cMid m1 m2,
                NLBlockSteps P r B x (off + 1) (off + 1 + body.length) m1 (encodeCfg B r (off + 1) regs) cMid →
                pcOf B r cMid = off + 1 + body.length →
                NLBlockSteps P r B x off (off + (nlWhileLt iReg bReg body).length) m2 cMid cOut → m2 ≤ k' →
                Inv (decodeRegs B r cOut) ∧ ¬(decodeRegs B r cOut iReg < decodeRegs B r cOut bReg) := by
              intro cMid m1 _ hs1 hpcM hrest' hm2; have hInvM := hStep regs m1 cMid hvr hInv hlt hs1 hpcM
              cases hrest' with
              | refl => rw [hpcM, nlWhileLt_length] at hpcOut; omega
              | @step m2' _ w2 _ _ hedge2 hrest2 =>
                  dsimp only [nlStep] at hedge2; split_ifs at hedge2 with hc2; rw [hpcM, hback] at hedge2
                  simp only [nlJump, lsExecInstr, show off < P.length by omega, ↓reduceIte, decide_eq_true_eq] at hedge2
                  rw [hedge2] at hrest2
                  exact ih m2' (by omega) (decodeRegs B r cMid) cOut (validRegs_decodeRegs hB r cMid)
                    hInvM hrest2 hpcOut
            rcases Nat.eq_zero_or_pos body.length with hb0 | hbpos
            · rw [of_decide_eq_true hedge] at hrest
              exact hSub (encodeCfg B r (off + 1) regs) 0 k' (.refl (encodeCfg_lt hB (by omega) _))
                (by rw [pcOf_encodeCfg hB, hb0, Nat.add_zero]) hrest (Nat.le_refl k')
            · obtain ⟨m1, m2, cMid, _, _, hs1, hpcM, htail⟩ := nlBlockSteps_firstExit hB x hBody
                (nlBlockAt_whileLt_body hAt) (by rw [of_decide_eq_true hedge, pcOf_encodeCfg hB]; omega)
                (by rw [hpcOut, nlWhileLt_length]; omega) hrest
              exact hSub cMid m1 m2 (of_decide_eq_true hedge ▸ hs1) hpcM htail (by omega)
          · simp only [hge, ↓reduceIte, show 1 + body.length + 1 + off = off + (nlWhileLt iReg bReg body).length by
                rw [nlWhileLt_length]; omega, hExit] at hedge
            cases hrest with
            | refl => rw [of_decide_eq_true hedge, decodeRegs_encodeCfg hB r _ hvr]; exact ⟨hInv, hge⟩
            | step hIn' _ _ => rw [of_decide_eq_true hedge, pcOf_encodeCfg hB] at hIn'; omega
/-- Completeness rule for `nlWhileLt` by loop measure `regs bReg - regs iReg`. -/
theorem nlBlockSteps_whileLt_complete {P : List NLInstr} {r B off iReg bReg : Nat}
    (hB : 0 < B) (x : Word) {body : List NLInstr} (hAt : NLBlockAt P off (nlWhileLt iReg bReg body))
    (hExit : off + (nlWhileLt iReg bReg body).length < P.length) (Inv : (Nat → Nat) → Prop)
    (hStep : ∀ regs, ValidRegs B r regs → Inv regs → regs iReg < regs bReg →
      ∃ k1 regs', NLBlockSteps P r B x (off + 1) (off + 1 + body.length) k1
        (encodeCfg B r (off + 1) regs) (encodeCfg B r (off + 1 + body.length) regs') ∧
        ValidRegs B r regs' ∧ Inv regs' ∧ regs' bReg - regs' iReg < regs bReg - regs iReg) :
    ∀ regs, ValidRegs B r regs → Inv regs →
      ∃ k regs', NLBlockSteps P r B x off (off + (nlWhileLt iReg bReg body).length) k
        (encodeCfg B r off regs) (encodeCfg B r (off + (nlWhileLt iReg bReg body).length) regs') ∧
        Inv regs' ∧ ¬(regs' iReg < regs' bReg) := by
  have hp0 := nlWhileLt_hdr_at hAt; have hback := nlWhileLt_jump_at hAt
  have hL : off + (nlWhileLt iReg bReg body).length = 1 + body.length + 1 + off := by rw [nlWhileLt_length]; omega
  have hc0 : ∀ rg, encodeCfg B r off rg < P.length * B ^ r := fun _ => encodeCfg_lt hB (by omega) _
  have hc1 : ∀ rg, encodeCfg B r (off + 1) rg < P.length * B ^ r := fun _ =>
    encodeCfg_lt hB (by rw [nlWhileLt_length] at hExit; omega) _
  have haux : ∀ bound regs, ValidRegs B r regs → Inv regs → regs bReg - regs iReg ≤ bound →
      ∃ k regs', NLBlockSteps P r B x off (off + (nlWhileLt iReg bReg body).length) k
        (encodeCfg B r off regs) (encodeCfg B r (off + (nlWhileLt iReg bReg body).length) regs') ∧
        Inv regs' ∧ ¬(regs' iReg < regs' bReg) := fun bound => by
    induction bound with
    | zero =>
        intro regs hvr hInv hle; have hnot : ¬(regs iReg < regs bReg) := by omega
        have he := nlStep_branchLt_at x hB hvr (hc0 regs) hp0 hExit (by simp [hnot]; omega)
        exact ⟨1, regs, .step (by rw [pcOf_encodeCfg hB, nlWhileLt_length]; omega) he
          (.refl (encodeCfg_lt hB hExit _)), hInv, hnot⟩
    | succ bound ih =>
        intro regs hvr hInv hle; rcases Decidable.em (regs iReg < regs bReg) with hlt | hge
        · obtain ⟨k1, regs', hB1, hvr', hInv', hdec⟩ := hStep regs hvr hInv hlt
          have hs1 := nlStep_branchLt_at x hB hvr (hc0 regs) hp0
            (by rw [nlWhileLt_length] at hExit; omega : off + 1 < P.length) (by simp [hlt])
          have hsrc2 : encodeCfg B r (off + 1 + body.length) regs' < P.length * B ^ r :=
            encodeCfg_lt hB (by rw [nlWhileLt_length] at hExit; omega) regs'
          have hs2 := nlStep_jump_at x hB (tgt := off) hsrc2 (by omega) (by rw [pcOf_encodeCfg hB]; exact hback)
          rw [decodeRegs_encodeCfg hB r _ hvr'] at hs2
          obtain ⟨k2, regs2, hRest, hInv2, hnot2⟩ := ih regs' hvr' hInv' (by omega)
          exact ⟨_, regs2, nlBlockSteps_trans (nlBlockSteps_trans (nlBlockSteps_trans
            (.step (by rw [pcOf_encodeCfg hB, nlWhileLt_length]; omega) hs1 (.refl (hc1 regs)))
            (nlBlockSteps_mono_bounds (by omega) (by rw [nlWhileLt_length]; omega) hB1))
            (.step (by rw [pcOf_encodeCfg hB, nlWhileLt_length]; omega) hs2 (.refl (hc0 regs'))))
            hRest, hInv2, hnot2⟩
        · have he := nlStep_branchLt_at x hB hvr (hc0 regs) hp0 hExit (by simp [hge]; omega)
          exact ⟨1, regs, .step (by rw [pcOf_encodeCfg hB, nlWhileLt_length]; omega) he
            (.refl (encodeCfg_lt hB hExit _)), hInv, hge⟩
  exact fun regs hvr hInv => haux _ regs hvr hInv (Nat.le_refl _)
/-- Wraps an `NLBlock` whose output bit is in `outReg` into a halting `NLMachine`. -/
def nlBlockToMachine (r spaceExp outReg tmpReg : Nat) (blk : List NLInstr) : NLMachine :=
  let L := blk.length
  { numRegs := r, spaceExp := spaceExp
    prog := blk ++ [.det (.setConst tmpReg 1 (L + 1)),
      .det (.branchEq outReg tmpReg (L + 2) (L + 3)), .det (.halt true), .det (.halt false)] }
/-- Well-formedness of `nlBlockToMachine`. -/
theorem nlBlockToMachine_wf {r spaceExp outReg tmpReg : Nat} (hk : 1 ≤ spaceExp)
    (hout : outReg < r) (htmp : tmpReg < r) {blk : List NLInstr} (hb : NLBlockValid r 0 blk) :
    (nlBlockToMachine r spaceExp outReg tmpReg blk).WellFormed := by
  refine ⟨by simp [nlBlockToMachine], hk, fun ins hins => ?_⟩
  dsimp [nlBlockToMachine] at hins ⊢; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with h1 | rfl | rfl | rfl | rfl
  · exact NLInstr.valid_mono (Nat.le_refl r) (by simp) ins (hb ins h1).1
  · simp [NLInstr.valid, LSInstr.valid, htmp]
  · simp [NLInstr.valid, LSInstr.valid, hout, htmp]
  · rfl
  · rfl
/-- Placement of `blk` at offset `0` in `nlBlockToMachine`. -/
theorem nlBlockAt_toMachine (r spaceExp outReg tmpReg : Nat) (blk : List NLInstr) :
    NLBlockAt (nlBlockToMachine r spaceExp outReg tmpReg blk).prog 0 blk := by
  refine ⟨by simp [nlBlockToMachine], fun i hi => ?_⟩
  have hsh : ∀ ins : NLInstr, ins.shift 0 = ins := fun ins => by
    cases ins with
    | det i => simp [NLInstr.shift, NLInstr.mapTarget]; cases i <;> simp [LSInstr.mapTarget]
    | nondetBranch _ _ => simp [NLInstr.shift, NLInstr.mapTarget]
  simp only [Nat.zero_add, nlBlockToMachine, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hsh]
/-- Exact acceptance characterization of `nlBlockToMachine`: `M` accepts iff `blk` has an exiting
trace with `outReg = 1`. -/
theorem nlBlockToMachine_acceptsFrom_iff {r spaceExp outReg tmpReg : Nat} (hk : 1 ≤ spaceExp)
    (hout : outReg < r) (htmp : tmpReg < r) (hne : outReg ≠ tmpReg)
    {blk : List NLInstr} (hb : NLBlockValid r 0 blk) (x : Word)
    {regs₀ : Nat → Nat} (hvr₀ : ValidRegs (lsRegBound spaceExp x.length) r regs₀) :
    nlAcceptsFrom (nlBlockToMachine r spaceExp outReg tmpReg blk) x
        (encodeCfg (lsRegBound spaceExp x.length) r 0 regs₀) ↔
      ∃ k cOut, NLBlockSteps (nlBlockToMachine r spaceExp outReg tmpReg blk).prog
          r (lsRegBound spaceExp x.length) x 0 blk.length k
          (encodeCfg (lsRegBound spaceExp x.length) r 0 regs₀) cOut ∧
        pcOf (lsRegBound spaceExp x.length) r cOut = blk.length ∧
        decodeRegs (lsRegBound spaceExp x.length) r cOut outReg = 1 := by
  let _ := hvr₀; let M := nlBlockToMachine r spaceExp outReg tmpReg blk
  let B := lsRegBound spaceExp x.length; let L := blk.length
  have hB : 0 < B := lsRegBound_pos _ _
  have hB2 : 2 ≤ B := by have := lsRegBound_ge_add_two hk x.length; dsimp only [B]; omega
  have hM := nlBlockToMachine_wf hk hout htmp hb; have hplen : M.prog.length = L + 4 := by simp [M, nlBlockToMachine, L]
  have hpL : M.prog[L]? = some (.det (.setConst tmpReg 1 (L + 1))) := by simp [M, nlBlockToMachine, L]
  have hpL1 : M.prog[L + 1]? = some (.det (.branchEq outReg tmpReg (L + 2) (L + 3))) := by
    simp [M, nlBlockToMachine, L]
  have hpL2 : M.prog[L + 2]? = some (.det (.halt true)) := by simp [M, nlBlockToMachine, L]
  have hpL3 : M.prog[L + 3]? = some (.det (.halt false)) := by simp [M, nlBlockToMachine, L]
  constructor
  · rintro ⟨cAcc, _, hreach, hacc⟩
    have hpcAcc : pcOf B r cAcc = L + 2 := by
      change (match M.prog[pcOf B r cAcc]? with | some (.det (.halt true)) => true | _ => false) = true at hacc
      cases hp : M.prog[pcOf B r cAcc]? with
      | none => rw [hp] at hacc; simp at hacc
      | some ins =>
          have hEq : ins = .det (.halt true) := by
            rw [hp] at hacc; cases ins with | nondetBranch _ _ => simp at hacc | det i =>
              cases i with | halt b => (cases b <;> first | rfl | (simp at hacc)) | _ => simp at hacc
          subst hEq
          have hlt_p : pcOf B r cAcc < L + 4 := by rcases List.getElem?_eq_some_iff.mp hp with ⟨hlt, _⟩; omega
          rcases Decidable.em (pcOf B r cAcc < L) with hL | hge
          · rw [show M.prog[pcOf B r cAcc]? = some blk[pcOf B r cAcc] by
                simp [M, nlBlockToMachine, List.getElem?_append_left hL, List.getElem?_eq_getElem hL],
              Option.some.injEq] at hp
            have := (hb _ (List.getElem_mem hL)).2.1; rw [hp] at this; cases this
          · rcases (show pcOf B r cAcc = L ∨ pcOf B r cAcc = L + 1 ∨
                pcOf B r cAcc = L + 2 ∨ pcOf B r cAcc = L + 3 by omega) with
              h | h | h | h <;> first | exact h | (rw [h] at hp; simp [hpL, hpL1, hpL3] at hp)
    have hTail : ∀ cMid k2, GraphReachIn (nlStep M.prog r B x) (M.prog.length * B ^ r) k2 cMid cAcc →
        pcOf B r cMid = L → decodeRegs B r cMid outReg = 1 := by
      intro cMid k2 hr2 hpcM; cases k2 with
      | zero => rcases hr2 with ⟨_, rfl⟩; rw [hpcM] at hpcAcc; omega
      | succ k2' =>
          have h1 := (graphReachIn_succ_left (fun _ _ _ h => (nlStep_lt _ _ _ _ h).2)).mp hr2
          rcases h1 with ⟨_, rfl⟩ | ⟨w1, _, _, he1, hr1⟩
          · rw [hpcM] at hpcAcc; omega
          · dsimp [nlStep] at he1; split_ifs at he1 with hc1
            rw [hpcM, hpL] at he1; simp [lsExecInstr, hplen, decide_eq_true_eq] at he1
            cases k2' with
            | zero => rcases hr1 with ⟨_, rfl⟩; rw [he1, pcOf_encodeCfg hB] at hpcAcc; omega
            | succ k2'' =>
                have h2 := (graphReachIn_succ_left (fun _ _ _ h => (nlStep_lt _ _ _ _ h).2)).mp hr1
                rcases h2 with ⟨_, rfl⟩ | ⟨w2, _, _, he2, hr2'⟩
                · rw [he1, pcOf_encodeCfg hB] at hpcAcc; omega
                · dsimp [nlStep] at he2; split_ifs at he2 with hc2
                  have hvr1 : ValidRegs B r (updateReg r B (decodeRegs B r cMid) tmpReg 1) :=
                    validRegs_updateReg hB (validRegs_decodeRegs hB r cMid) _ _
                  rw [he1, pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr1, hpL1] at he2
                  simp only [lsExecInstr, updateReg_ne hne, updateReg_same htmp,
                    Nat.mod_eq_of_lt (by omega : 1 < B), decide_eq_true_eq] at he2
                  by_contra hnot1
                  have he2' : w2 = encodeCfg B r (L + 3) (updateReg r B (decodeRegs B r cMid) tmpReg 1) := by
                    simpa [hnot1, show L + 3 < M.prog.length by omega] using he2
                  have hstuck : ∀ m c, GraphReachIn (nlStep M.prog r B x) (M.prog.length * B ^ r) m c cAcc →
                      pcOf B r c = L + 3 → False := fun m => by
                    induction m with
                    | zero => intro c ⟨_, rfl⟩ hc3; rw [hc3] at hpcAcc; omega
                    | succ m ihm =>
                        intro c hm hc3
                        have h3 := (graphReachIn_succ_left (fun _ _ _ h => (nlStep_lt _ _ _ _ h).2)).mp hm
                        rcases h3 with ⟨_, rfl⟩ | ⟨w, _, _, hew, hmw⟩
                        · rw [hc3] at hpcAcc; omega
                        · dsimp [nlStep] at hew; split_ifs at hew with hcw
                          rw [hc3, hpL3] at hew; dsimp [lsExecInstr] at hew
                          exact ihm w hmw (by rw [of_decide_eq_true hew, pcOf_encodeCfg hB])
                  exact hstuck _ _ hr2' (by rw [he2', pcOf_encodeCfg hB])
    rcases Nat.eq_zero_or_pos blk.length with hb0 | hbpos
    · exact ⟨0, encodeCfg B r 0 regs₀, .refl (encodeCfg_lt hB (by rw [hplen]; omega) _),
        by rw [pcOf_encodeCfg hB]; exact hb0.symm, hTail _ _ hreach (by rw [pcOf_encodeCfg hB]; exact hb0.symm)⟩
    · have hreach' :
          GraphReachIn (nlStep M.prog r B x) (M.prog.length * B ^ r) (M.configCount x.length)
            (encodeCfg B r 0 regs₀) cAcc := hreach
      obtain ⟨k1, k2, cMid, _, _, hs1, hpcM, hr2⟩ :=
        nlGraphReach_firstExit hB x hb (nlBlockAt_toMachine r spaceExp outReg tmpReg blk)
          (by rw [pcOf_encodeCfg hB]; omega) (by rw [hpcAcc]; omega) hreach'
      rw [Nat.zero_add] at hs1 hpcM; exact ⟨k1, cMid, by simpa [B] using hs1, hpcM, hTail cMid k2 hr2 hpcM⟩
  · rintro ⟨k, cOut, hsteps, hpcOut, hout1⟩
    let rg2 := updateReg r B (decodeRegs B r cOut) tmpReg 1
    let c1 := encodeCfg B r (L + 1) rg2; let c2 := encodeCfg B r (L + 2) rg2
    have hE1 : nlStep M.prog r B x cOut c1 = true :=
      nlStep_det_at (nlBlockSteps_dst_lt hsteps) (encodeCfg_lt hB (by rw [hplen]; omega) _)
        (by rw [hpcOut]; exact hpL) (by rw [hpcOut]; simp [lsExecInstr, c1, rg2, show L + 1 < M.prog.length by omega])
    have hE2 : nlStep M.prog r B x c1 c2 = true :=
      nlStep_det_at (encodeCfg_lt (r := r) (pc := L + 1) hB (by rw [hplen]; omega) _)
        (encodeCfg_lt (r := r) (pc := L + 2) hB (by rw [hplen]; omega) _)
        (by dsimp only [c1]; rw [pcOf_encodeCfg hB]; exact hpL1) (by
          have hdec : decodeRegs B r c1 = rg2 := decodeRegs_encodeCfg hB r _
            (validRegs_updateReg hB (validRegs_decodeRegs hB r cOut) _ _)
          dsimp only [c1]; rw [pcOf_encodeCfg hB, show decodeRegs B r (encodeCfg B r (L + 1) rg2) = rg2 from hdec]
          have heq1 : rg2 outReg = rg2 tmpReg := by
            dsimp only [rg2]; rw [updateReg_ne hne, updateReg_same htmp, Nat.mod_eq_of_lt (by omega : 1 < B), hout1]
          dsimp only [lsExecInstr, c2]; simp only [heq1, ↓reduceIte, show L + 2 < M.prog.length by omega])
    have h12 : GraphReachIn (nlStep M.prog r B x) (M.prog.length * B ^ r) 2 cOut c2 :=
      Or.inr ⟨c1, encodeCfg_lt hB (by omega) _,
        Or.inr ⟨cOut, nlBlockSteps_dst_lt hsteps, ⟨nlBlockSteps_dst_lt hsteps, rfl⟩, hE1⟩, hE2⟩
    have hMcfg : M.configCount x.length = M.prog.length * B ^ r := rfl
    have hc2_reach : NLReachIn M x (M.configCount x.length) (encodeCfg B r 0 regs₀) c2 :=
      (nlReachIn_cycle_elim M x (encodeCfg B r 0 regs₀) c2).mp ⟨k + 2, by
        change GraphReachIn (nlStep M.prog r B x) (M.configCount x.length) (k + 2) _ _
        rw [hMcfg]; exact graphReachIn_trans (nlBlockSteps_to_reachIn M.prog r B x 0 L hsteps) h12⟩
    exact ⟨c2, by rw [hMcfg]; exact encodeCfg_lt hB (by omega) _, hc2_reach, by
      change (match M.prog[pcOf B r c2]? with | some (.det (.halt true)) => true | _ => false) = true
      rw [pcOf_encodeCfg hB, hpL2]⟩

/-- Nondeterministically guesses a register value `regs[rGuess] < regs[rBound]`, diverging if none exists. -/
def nlGuessLt (rGuess rBound : Nat) : List NLInstr :=
  [.det (.setConst rGuess 0 1), .det (.branchLt rGuess rBound 2 1),
   .nondetBranch 5 3, .det (.inc rGuess 4), .det (.branchLt rGuess rBound 2 4)]

/-- Length of `nlGuessLt`. -/
@[simp] theorem nlGuessLt_length (rGuess rBound : Nat) : (nlGuessLt rGuess rBound).length = 5 := rfl

/-- Validity of `nlGuessLt`. -/
theorem nlBlockValid_guessLt {r base rGuess rBound : Nat} (hg : rGuess < r) (hb : rBound < r)
    (hpres : base ≤ rGuess) : NLBlockValid r base (nlGuessLt rGuess rBound) := by
  intro ins hins; dsimp only [nlGuessLt] at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl <;>
    simp [NLInstr.valid, LSInstr.valid, NLInstr.isNonAccept, LSInstr.isNonHalt, LSInstr.preservesBelow,
      hg, hb, hpres]

/-- Soundness of `nlGuessLt`: any exiting trace has `rg' rGuess < rg' rBound` and modifies only `rGuess`. -/
theorem nlBlockSteps_guessLt_sound {P : List NLInstr} {r B off rGuess rBound : Nat} (hB : 0 < B) (x : Word)
    (_hg : rGuess < r) (_hb : rBound < r) (_hne : rGuess ≠ rBound)
    (hAt : NLBlockAt P off (nlGuessLt rGuess rBound)) (hExit : off + 5 < P.length) :
    ∀ {k regs cOut}, ValidRegs B r regs →
      NLBlockSteps P r B x off (off + 5) k (encodeCfg B r off regs) cOut →
      pcOf B r cOut = off + 5 →
      let rg' := decodeRegs B r cOut
      rg' rGuess < rg' rBound ∧ ∀ j, j ≠ rGuess → rg' j = regs j := by
  have hp0 : P[off + 0]? = some (.det (.setConst rGuess 0 (1 + off))) := by
    simpa [nlGuessLt, NLInstr.shift, NLInstr.mapTarget, LSInstr.mapTarget] using hAt.2 0 (by simp)
  have hp1 : P[off + 1]? = some (.det (.branchLt rGuess rBound (2 + off) (1 + off))) := by
    simpa [nlGuessLt, NLInstr.shift, NLInstr.mapTarget, LSInstr.mapTarget] using hAt.2 1 (by simp)
  have hp2 : P[off + 2]? = some (.nondetBranch (5 + off) (3 + off)) := by
    simpa [nlGuessLt, NLInstr.shift, NLInstr.mapTarget] using hAt.2 2 (by simp)
  have hp3 : P[off + 3]? = some (.det (.inc rGuess (4 + off))) := by
    simpa [nlGuessLt, NLInstr.shift, NLInstr.mapTarget, LSInstr.mapTarget] using hAt.2 3 (by simp)
  have hp4 : P[off + 4]? = some (.det (.branchLt rGuess rBound (2 + off) (4 + off))) := by
    simpa [nlGuessLt, NLInstr.shift, NLInstr.mapTarget, LSInstr.mapTarget] using hAt.2 4 (by simp)
  have haux : ∀ k pc regs cOut, ValidRegs B r regs → pc ≤ 5 →
      (pc = 2 ∨ pc = 3 ∨ pc = 5 → regs rGuess < regs rBound) →
      NLBlockSteps P r B x off (off + 5) k (encodeCfg B r (off + pc) regs) cOut → pcOf B r cOut = off + 5 →
      let rg' := decodeRegs B r cOut; rg' rGuess < rg' rBound ∧ ∀ j, j ≠ rGuess → rg' j = regs j := by
    intro k; induction k with
    | zero =>
        intro pc regs cOut hvr _ hinv hst hpc; cases hst; rw [pcOf_encodeCfg hB] at hpc
        have h5 : pc = 5 := by omega
        subst h5; rw [decodeRegs_encodeCfg hB r _ hvr]; exact ⟨hinv (Or.inr (Or.inr rfl)), fun _ _ => rfl⟩
    | succ k ih =>
        intro pc regs cOut hvr hpc hinv hst hpcOut
        cases hst with | @step _ _ w _ hIn hedge hrest =>
          dsimp only [nlStep] at hedge; split_ifs at hedge with hc
          rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr] at hedge
          rcases (show pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hp0] at hedge
            simp only [lsExecInstr, show 1 + off = off + 1 by omega, show off + 1 < P.length by omega,
              ↓reduceIte, decide_eq_true_eq] at hedge
            have hvr1 := validRegs_updateReg hB hvr rGuess 0
            obtain ⟨hl, he⟩ := ih 1 (updateReg r B regs rGuess 0) cOut hvr1 (by omega) (fun h => by omega)
              (hedge ▸ hrest) hpcOut
            exact ⟨hl, fun j hj => (he j hj).trans (updateReg_ne hj regs)⟩
          · rw [hp1] at hedge; dsimp only [lsExecInstr] at hedge
            rcases Decidable.em (regs rGuess < regs rBound) with hlt | hlt
            · simp only [hlt, ↓reduceIte, show 2 + off = off + 2 by omega, show off + 2 < P.length by omega,
                decide_eq_true_eq] at hedge
              exact ih 2 regs cOut hvr (by omega) (fun _ => hlt) (hedge ▸ hrest) hpcOut
            · simp only [hlt, ↓reduceIte, show 1 + off = off + 1 by omega, show off + 1 < P.length by omega,
                decide_eq_true_eq] at hedge
              exact ih 1 regs cOut hvr (by omega) (fun h => by omega) (hedge ▸ hrest) hpcOut
          · rw [hp2] at hedge
            simp only [decide_eq_true_eq, show 5 + off = off + 5 by omega, show 3 + off = off + 3 by omega,
              show off + 5 < P.length by omega, show off + 3 < P.length by omega, ↓reduceIte] at hedge
            rcases hedge with rfl | rfl
            · exact ih 5 regs cOut hvr (by omega) (fun _ => hinv (Or.inl rfl)) hrest hpcOut
            · exact ih 3 regs cOut hvr (by omega) (fun _ => hinv (Or.inl rfl)) hrest hpcOut
          · rw [hp3] at hedge
            simp only [lsExecInstr, show 4 + off = off + 4 by omega, show off + 4 < P.length by omega,
              ↓reduceIte, decide_eq_true_eq] at hedge
            have hvr1 := validRegs_updateReg hB hvr rGuess (regs rGuess + 1)
            obtain ⟨hl, he⟩ := ih 4 (updateReg r B regs rGuess (regs rGuess + 1)) cOut hvr1 (by omega)
              (fun h => by omega) (hedge ▸ hrest) hpcOut
            exact ⟨hl, fun j hj => (he j hj).trans (updateReg_ne hj regs)⟩
          · rw [hp4] at hedge; dsimp only [lsExecInstr] at hedge
            rcases Decidable.em (regs rGuess < regs rBound) with hlt | hlt
            · simp only [hlt, ↓reduceIte, show 2 + off = off + 2 by omega, show off + 2 < P.length by omega,
                decide_eq_true_eq] at hedge
              exact ih 2 regs cOut hvr (by omega) (fun _ => hlt) (hedge ▸ hrest) hpcOut
            · simp only [hlt, ↓reduceIte, show 4 + off = off + 4 by omega, show off + 4 < P.length by omega,
                decide_eq_true_eq] at hedge
              exact ih 4 regs cOut hvr (by omega) (fun h => by omega) (hedge ▸ hrest) hpcOut
          · rw [pcOf_encodeCfg hB] at hIn; omega
  exact fun {k regs cOut} hvr hst hpc => haux k 0 regs cOut hvr (by omega) (fun h => by omega) hst hpc

/-- Completeness of `nlGuessLt`: any value `g < regs[rBound]` can be nondeterministically guessed. -/
theorem nlBlockSteps_guessLt_complete {P : List NLInstr} {r B off rGuess rBound : Nat} (hB : 0 < B) (x : Word)
    (hg : rGuess < r) (hb : rBound < r) (hne : rGuess ≠ rBound)
    (hAt : NLBlockAt P off (nlGuessLt rGuess rBound)) (hExit : off + 5 < P.length)
    {regs : Nat → Nat} (hvr : ValidRegs B r regs) {g : Nat} (hg_lt : g < regs rBound) :
    ∃ k, NLBlockSteps P r B x off (off + 5) k
      (encodeCfg B r off regs) (encodeCfg B r (off + 5) (updateReg r B regs rGuess g)) := by
  have hp0 : P[off]? = some (.det (.setConst rGuess 0 (off + 1))) := by
    simpa [nlGuessLt, NLInstr.shift, NLInstr.mapTarget, LSInstr.mapTarget, Nat.add_comm] using hAt.2 0 (by simp)
  have hp1 : P[off + 1]? = some (.det (.branchLt rGuess rBound (off + 2) (off + 1))) := by
    simpa [nlGuessLt, NLInstr.shift, NLInstr.mapTarget, LSInstr.mapTarget, Nat.add_comm] using hAt.2 1 (by simp)
  have hp2 : P[off + 2]? = some (.nondetBranch (off + 5) (off + 3)) := by
    simpa [nlGuessLt, NLInstr.shift, NLInstr.mapTarget, Nat.add_comm] using hAt.2 2 (by simp)
  have hp3 : P[off + 3]? = some (.det (.inc rGuess (off + 4))) := by
    simpa [nlGuessLt, NLInstr.shift, NLInstr.mapTarget, LSInstr.mapTarget, Nat.add_comm] using hAt.2 3 (by simp)
  have hp4 : P[off + 4]? = some (.det (.branchLt rGuess rBound (off + 2) (off + 4))) := by
    simpa [nlGuessLt, NLInstr.shift, NLInstr.mapTarget, LSInstr.mapTarget, Nat.add_comm] using hAt.2 4 (by simp)
  have hlt_B : ∀ v ≤ g, v < B := fun v hv => Nat.lt_trans (Nat.lt_of_le_of_lt hv hg_lt) ((hvr rBound).1 hb)
  have hup : ∀ v w, updateReg r B (updateReg r B regs rGuess v) rGuess w = updateReg r B regs rGuess w := fun v w => by
    funext j; dsimp only [updateReg]; split_ifs <;> rfl
  let rg0 := updateReg r B regs rGuess 0
  have hvr0 := validRegs_updateReg hB hvr rGuess 0
  have h01 : nlStep P r B x (encodeCfg B r off regs) (encodeCfg B r (off + 1) rg0) = true :=
    nlStep_det_at (encodeCfg_lt hB (by omega) _) (encodeCfg_lt hB (by omega) _) (by rw [pcOf_encodeCfg hB]; exact hp0)
      (by rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr]
          simp [lsExecInstr, rg0, show off + 1 < P.length by omega])
  have h12 : nlStep P r B x (encodeCfg B r (off + 1) rg0) (encodeCfg B r (off + 2) rg0) = true :=
    nlStep_det_at (encodeCfg_lt hB (by omega) _) (encodeCfg_lt hB (by omega) _) (by rw [pcOf_encodeCfg hB]; exact hp1)
      (by rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr0]; dsimp only [lsExecInstr]
          simp [rg0, updateReg_ne hne.symm, updateReg_same hg,
            show 0 < regs rBound by omega, show off + 2 < P.length by omega])
  have hloop : ∀ v ≤ g, ∃ k, NLBlockSteps P r B x off (off + 5) k
      (encodeCfg B r (off + 2) rg0) (encodeCfg B r (off + 2) (updateReg r B regs rGuess v)) := by
    intro v hv; induction v with
    | zero => exact ⟨0, .refl (encodeCfg_lt hB (by omega) _)⟩
    | succ v ih =>
        obtain ⟨k, hk⟩ := ih (by omega)
        let rgv := updateReg r B regs rGuess v; let rgv1 := updateReg r B regs rGuess (v + 1)
        have hvrv := validRegs_updateReg hB hvr rGuess v; have hvrv1 := validRegs_updateReg hB hvr rGuess (v + 1)
        have h23 : nlStep P r B x (encodeCfg B r (off + 2) rgv) (encodeCfg B r (off + 3) rgv) = true := by
          have hc2 := encodeCfg_lt (progLen := P.length) (r := r) (pc := off + 2) hB (by omega) rgv
          have hc3 := encodeCfg_lt (progLen := P.length) (r := r) (pc := off + 3) hB (by omega) rgv
          dsimp only [nlStep]; simp only [hc2, hc3, and_self, ↓reduceIte, pcOf_encodeCfg hB]
          rw [decodeRegs_encodeCfg hB r _ hvrv, hp2]
          simp only [show off + 3 < P.length by omega, show off + 5 < P.length by omega, ↓reduceIte,
            decide_eq_true_eq]
          exact Or.inr rfl
        have h34 : nlStep P r B x (encodeCfg B r (off + 3) rgv) (encodeCfg B r (off + 4) rgv1) = true :=
          nlStep_det_at (encodeCfg_lt hB (by omega) _) (encodeCfg_lt hB (by omega) _)
            (by rw [pcOf_encodeCfg hB]; exact hp3)
            (by rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvrv]; dsimp only [lsExecInstr, rgv, rgv1]
                have hrgv : updateReg r B regs rGuess v rGuess = v := by
                  rw [updateReg_same hg, Nat.mod_eq_of_lt (hlt_B v (by omega))]
                have hoff4 : off + 4 < P.length := by omega
                rw [hup, hrgv]; simp only [hoff4, ↓reduceIte])
        have h42 : nlStep P r B x (encodeCfg B r (off + 4) rgv1) (encodeCfg B r (off + 2) rgv1) = true :=
          nlStep_det_at (encodeCfg_lt hB (by omega) _) (encodeCfg_lt hB (by omega) _)
            (by rw [pcOf_encodeCfg hB]; exact hp4)
            (by rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvrv1]; dsimp only [lsExecInstr]
                simp [rgv1, updateReg_ne hne.symm, updateReg_same hg,
                  Nat.mod_eq_of_lt (hlt_B (v + 1) hv), show v + 1 < regs rBound by omega,
                  show off + 2 < P.length by omega])
        exact ⟨k + 3, nlBlockSteps_trans hk (.step (by rw [pcOf_encodeCfg hB]; omega) h23
          (.step (by rw [pcOf_encodeCfg hB]; omega) h34
            (.step (by rw [pcOf_encodeCfg hB]; omega) h42 (.refl (encodeCfg_lt hB (by omega) _)))))⟩
  obtain ⟨kl, hkl⟩ := hloop g (Nat.le_refl g)
  let rgg := updateReg r B regs rGuess g; have hvrg := validRegs_updateReg hB hvr rGuess g
  have h25 : nlStep P r B x (encodeCfg B r (off + 2) rgg) (encodeCfg B r (off + 5) rgg) = true := by
    have hc2 := encodeCfg_lt (progLen := P.length) (r := r) (pc := off + 2) hB (by omega) rgg
    have hc5 := encodeCfg_lt (progLen := P.length) (r := r) (pc := off + 5) hB (by omega) rgg
    dsimp only [nlStep]; simp only [hc2, hc5, and_self, ↓reduceIte, pcOf_encodeCfg hB]
    rw [decodeRegs_encodeCfg hB r _ hvrg, hp2]
    simp only [show off + 5 < P.length by omega, ↓reduceIte, decide_eq_true_eq]
    exact Or.inl rfl
  exact ⟨_, nlBlockSteps_trans
    (.step (by rw [pcOf_encodeCfg hB]; omega) h01 (.step (by rw [pcOf_encodeCfg hB]; omega) h12 hkl))
    (.step (by rw [pcOf_encodeCfg hB]; omega) h25 (.refl (encodeCfg_lt hB (by omega) _)))⟩

/-! ## Section 4: Immerman–Szelepcsényi Theorem (`NL = co-NL`) & `nlEvalConnOracle` -/

/-- Auxiliary power multiplier: `k` consecutive multiplications `regs[rOut] *= regs[rBase]`. -/
def lsMulPowAux (rOut rBase : Nat) : Nat → List LSInstr
  | 0 => []
  | k + 1 => lsSeq (lsMulPowAux rOut rBase k) [.mul rOut rOut rBase 1]

/-- Length of `lsMulPowAux`. -/
@[simp] theorem lsMulPowAux_length (rOut rBase k : Nat) : (lsMulPowAux rOut rBase k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [lsMulPowAux, lsSeq_length, ih]

/-- Validity of `lsMulPowAux`. -/
theorem lsBlockValid_mulPowAux {r base rOut rBase : Nat} (ho : rOut < r) (hb : rBase < r) (hp : base ≤ rOut) :
    ∀ k, LSBlockValid r base (lsMulPowAux rOut rBase k)
  | 0 => fun _ h => by cases h
  | k + 1 => lsBlockValid_seq (lsBlockValid_mulPowAux ho hb hp k)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, ho, hb], rfl,
        by simp [LSInstr.preservesBelow, hp]⟩)

/-- Reachability specification for `lsMulPowAux`: multiplies `rOut` by `(regs rBase) ^ k` when no overflow. -/
theorem lsReaches_mulPowAux {P : List LSInstr} {r B off rOut rBase : Nat} {x : Word} (hB : 0 < B)
    (ho : rOut < r) (hne : rBase ≠ rOut) :
    ∀ (k : Nat) {regs : Nat → Nat}, ValidRegs B r regs →
      regs rOut * (regs rBase) ^ k < B → LSBlockAt P off (lsMulPowAux rOut rBase k) →
      off + k < P.length →
      LSReaches P r B x off regs (off + k) (updateReg r B regs rOut (regs rOut * (regs rBase) ^ k))
  | 0, regs, hvr, _, _, _ => by
      have heq : updateReg r B regs rOut (regs rOut * (regs rBase) ^ 0) = regs := by
        funext j; dsimp [updateReg]; split_ifs with h
        · rcases h with ⟨rfl, _⟩; simp [Nat.mod_eq_of_lt ((hvr j).1 ho)]
        · rfl
      rw [Nat.add_zero, heq]; exact lsReaches_refl _ _ _ _ _ _
  | k + 1, regs, hvr, hlt, hAt, hEx => by
      have hsub : regs rOut * (regs rBase) ^ k < B := by
        cases h0 : regs rBase with
        | zero => cases k with | zero => simpa using (hvr rOut).1 ho | succ _ => simp [hB]
        | succ m =>
            have hle : (m + 1) ^ k ≤ (m + 1) ^ (k + 1) := by
              rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
            rw [h0] at hlt
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hlt
      have h1 := lsReaches_mulPowAux (x := x) hB ho hne k hvr hsub (lsBlockAt_seq_left hAt) (by omega)
      let rg1 := updateReg r B regs rOut (regs rOut * (regs rBase) ^ k)
      have h2 := lsReaches_mul (r := r) (B := B) (x := x) (regs := rg1)
        (by simpa [lsMulPowAux_length] using lsBlockAt_seq_right hAt) (by omega)
      have hrg1_o : rg1 rOut = regs rOut * (regs rBase) ^ k := by simp [rg1, updateReg_same ho, Nat.mod_eq_of_lt hsub]
      have hrg1_b : rg1 rBase = regs rBase := updateReg_ne hne regs
      have hup : updateReg r B rg1 rOut (rg1 rOut * rg1 rBase) =
          updateReg r B regs rOut (regs rOut * (regs rBase) ^ (k + 1)) := by
        funext j; dsimp only [updateReg]; split_ifs with h
        · rw [hrg1_o, hrg1_b, Nat.mul_assoc, ← Nat.pow_succ]
        · exact updateReg_ne (fun hEq => h ⟨hEq, ho⟩) regs
      rw [hup] at h2; rw [show off + (k + 1) = off + k + 1 by omega]; exact lsReaches_trans h1 h2

/-- Computes `B := (x.length + 2) ^ kExp` into `rOut`, using `rTmp` as scratch. -/
def lsPowNBlock (rOut rTmp kExp : Nat) : List LSInstr :=
  lsSeq [.setLen rTmp 1] (lsSeq [.setConst rOut 2 1]
    (lsSeq [.add rTmp rTmp rOut 1] (lsSeq [.setConst rOut 1 1] (lsMulPowAux rOut rTmp kExp))))

/-- Length of `lsPowNBlock`. -/
@[simp] theorem lsPowNBlock_length (rOut rTmp kExp : Nat) : (lsPowNBlock rOut rTmp kExp).length = 4 + kExp := by
  simp [lsPowNBlock, lsSeq_length]; omega

/-- Validity of `lsPowNBlock`. -/
theorem lsBlockValid_powN {r base rOut rTmp kExp : Nat} (ho : rOut < r) (ht : rTmp < r)
    (hpO : base ≤ rOut) (hpT : base ≤ rTmp) : LSBlockValid r base (lsPowNBlock rOut rTmp kExp) := by
  have h1 : ∀ ins : LSInstr, ins.valid r 2 = true → ins.isNonHalt = true → ins.preservesBelow base = true →
      LSBlockValid r base [ins] := fun ins a b c i hi => by rcases List.mem_singleton.mp hi with rfl; exact ⟨a, b, c⟩
  exact lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, ht]) rfl (by simp [LSInstr.preservesBelow, hpT]))
    (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, ho]) rfl (by simp [LSInstr.preservesBelow, hpO]))
      (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, ht, ho]) rfl (by simp [LSInstr.preservesBelow, hpT]))
        (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, ho]) rfl (by simp [LSInstr.preservesBelow, hpO]))
          (lsBlockValid_mulPowAux ho ht hpO kExp))))

/-- Specification of `lsPowNBlock`: writes `lsRegBound kExp x.length` into `rOut`. -/
theorem lsReaches_powN {P : List LSInstr} {r base B off rOut rTmp kExp : Nat} {x : Word}
    (hB : 0 < B) (ho : rOut < r) (ht : rTmp < r) (hne : rOut ≠ rTmp) (hpO : base ≤ rOut) (hpT : base ≤ rTmp)
    (hBound : lsRegBound kExp x.length < B) (hN2 : x.length + 2 < B) {regs : Nat → Nat} (hvr : ValidRegs B r regs)
    (hAt : LSBlockAt P off (lsPowNBlock rOut rTmp kExp)) (hEx : off + (4 + kExp) < P.length) :
    ∃ regs', LSReaches P r B x off regs (off + 4 + kExp) regs' ∧ ValidRegs B r regs' ∧
      regs' rOut = lsRegBound kExp x.length ∧ ∀ j < base, regs' j = regs j := by
  have hs1 := lsReaches_setLen (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_seq_left hAt) (by omega)
  let rg1 := updateReg r B regs rTmp x.length
  have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
  have hs2 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1) (lsBlockAt_seq_left hA1) (by omega)
  let rg2 := updateReg r B rg1 rOut 2
  have hA2 := lsBlockAt_seq_right hA1; rw [List.length_singleton, Nat.add_assoc] at hA2
  have hs3 := lsReaches_add (r := r) (B := B) (x := x) (regs := rg2) (lsBlockAt_seq_left hA2) (by omega)
  let rg3 := updateReg r B rg2 rTmp (rg2 rTmp + rg2 rOut)
  have hA3 := lsBlockAt_seq_right hA2; rw [List.length_singleton, Nat.add_assoc] at hA3
  have hs4 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg3) (lsBlockAt_seq_left hA3) (by omega)
  let rg4 := updateReg r B rg3 rOut 1
  have hA4 := lsBlockAt_seq_right hA3; rw [List.length_singleton, Nat.add_assoc] at hA4
  have hvr4 : ValidRegs B r rg4 := validRegs_updateReg hB
    (validRegs_updateReg hB (validRegs_updateReg hB (validRegs_updateReg hB hvr _ _) _ _) _ _) _ _
  have hrg4_t : rg4 rTmp = x.length + 2 := by
    dsimp [rg4, rg3, rg2, rg1]
    rw [updateReg_ne hne.symm, updateReg_same ht, updateReg_ne hne.symm, updateReg_same ht, updateReg_same ho,
      Nat.mod_eq_of_lt (by omega : x.length < B), Nat.mod_eq_of_lt (by omega : 2 < B), Nat.mod_eq_of_lt hN2]
  have hrg4_o : rg4 rOut = 1 := by dsimp [rg4]; rw [updateReg_same ho, Nat.mod_eq_of_lt (by omega)]
  have hmul := lsReaches_mulPowAux (x := x) hB ho hne.symm kExp hvr4
    (by rw [hrg4_o, hrg4_t, Nat.one_mul]; exact hBound) (by simpa [Nat.add_assoc] using hA4) (by omega)
  let rg5 := updateReg r B rg4 rOut (rg4 rOut * (rg4 rTmp) ^ kExp)
  refine ⟨rg5, ?_, validRegs_updateReg hB hvr4 _ _, ?_, ?_⟩
  · have htr := lsReaches_trans hs1 (lsReaches_trans hs2 (lsReaches_trans hs3 (lsReaches_trans hs4 hmul)))
    simpa [Nat.add_assoc] using htr
  · dsimp [rg5, lsRegBound] at hBound ⊢
    rw [updateReg_same ho, hrg4_o, hrg4_t, Nat.one_mul, Nat.mod_eq_of_lt hBound]
  · intro j hj; dsimp [rg5, rg4, rg3, rg2, rg1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_ne (by omega), updateReg_ne (by omega)]

/-- Decodes `m` mixed-radix digits from `rQ` (radix `rB`) into `rRegBase + offset .. rRegBase + offset + m - 1`,
leaving `rQ = origQ / Bsim^m`. -/
def lsDecodeAt (rQ rB rRegBase offset : Nat) : Nat → List LSInstr
  | 0 => []
  | m + 1 => lsSeq [.divMod rQ (rRegBase + offset) rQ rB 1] (lsDecodeAt rQ rB rRegBase (offset + 1) m)

/-- Length of `lsDecodeAt`. -/
@[simp] theorem lsDecodeAt_length (rQ rB rRegBase offset m : Nat) :
    (lsDecodeAt rQ rB rRegBase offset m).length = m := by
  induction m generalizing offset with
  | zero => rfl
  | succ m ih => simp [lsDecodeAt, lsSeq_length, ih]; omega

/-- Validity of `lsDecodeAt`. -/
theorem lsBlockValid_decodeAt {r base rQ rB rRegBase : Nat} (hq : rQ < r) (hb : rB < r) (hpQ : base ≤ rQ) :
    ∀ offset m, rRegBase + offset + m ≤ r → base ≤ rRegBase + offset →
      LSBlockValid r base (lsDecodeAt rQ rB rRegBase offset m)
  | _, 0, _, _ => fun _ h => by cases h
  | offset, m + 1, hr, hlo =>
      lsBlockValid_seq (fun _ h => by
        rcases List.mem_singleton.mp h with rfl
        exact ⟨by simp [LSInstr.valid, hq, hb]; omega, rfl, by simp [LSInstr.preservesBelow, hpQ, hlo]⟩)
        (lsBlockValid_decodeAt hq hb hpQ (offset + 1) m (by omega) (by omega))

/-- Specification of `lsDecodeAt`: extracts `pcOf Bsim rM c` and digits `decodeRegs Bsim rM c (offset + j)`. -/
theorem lsReaches_decodeAt {P : List LSInstr} {r B Bsim rM off rQ rB rRegBase : Nat} {x : Word}
    (hB : 0 < B) (hBsim : 0 < Bsim) (hBsim_lt : Bsim < B) (hq : rQ < r) (hb : rB < r) (hneQB : rQ ≠ rB) :
    ∀ (offset m c : Nat) {regs : Nat → Nat},
      offset + m = rM → rRegBase + rM ≤ r → c < B →
      (∀ i < m, rQ ≠ rRegBase + offset + i ∧ rB ≠ rRegBase + offset + i) →
      ValidRegs B r regs → regs rQ = c / Bsim ^ offset → regs rB = Bsim →
      LSBlockAt P off (lsDecodeAt rQ rB rRegBase offset m) → off + m < P.length →
      ∃ regs', LSReaches P r B x off regs (off + m) regs' ∧ ValidRegs B r regs' ∧
        regs' rQ = pcOf Bsim rM c ∧ (∀ j < m, regs' (rRegBase + offset + j) = decodeRegs Bsim rM c (offset + j)) ∧
        (∀ k, k ≠ rQ → (∀ j < m, k ≠ rRegBase + offset + j) → regs' k = regs k)
  | offset, 0, c, regs, hsum, _, _, _, hvr, hqval, _, _, _ => by
      subst hsum; exact ⟨regs, by simpa using lsReaches_refl _ _ _ _ _ _, hvr,
        by simpa [pcOf, Nat.add_zero] using hqval, fun _ h => by omega, fun _ _ _ => rfl⟩
  | offset, m + 1, c, regs, hsum, hrm, hc, hdisj, hvr, hqval, hbval, hAt, hEx => by
      have hrD : rRegBase + offset < r := by omega
      have hneQD : rQ ≠ rRegBase + offset := by simpa using (hdisj 0 (by omega)).1
      have hneBD : rB ≠ rRegBase + offset := by simpa using (hdisj 0 (by omega)).2
      have hs1 := lsReaches_divMod (r := r) (B := B) (x := x) (regs := regs)
        (lsBlockAt_seq_left hAt) (by omega) (by rw [hbval]; omega)
      let rg1 := updateReg r B (updateReg r B regs rQ (regs rQ / regs rB)) (rRegBase + offset) (regs rQ % regs rB)
      have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB (validRegs_updateReg hB hvr _ _) _ _
      have hdiv_eq : regs rQ / regs rB = c / Bsim ^ (offset + 1) := by
        rw [hqval, hbval, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      have hq1 : rg1 rQ = c / Bsim ^ (offset + 1) := by
        have hlt : c / Bsim ^ (offset + 1) < B := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc
        dsimp [rg1]; rw [updateReg_ne hneQD, updateReg_same hq, hdiv_eq, Nat.mod_eq_of_lt hlt]
      have hb1 : rg1 rB = Bsim := by
        dsimp [rg1]; rw [updateReg_ne hneBD, updateReg_ne hneQB.symm, hbval]
      have hd0 : rg1 (rRegBase + offset) = decodeRegs Bsim rM c offset := by
        dsimp [rg1, decodeRegs]; rw [updateReg_same hrD, hqval, hbval,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hBsim) hBsim_lt)]
        simp only [show offset < rM by omega, ↓reduceIte]
      have hAtR : LSBlockAt P (off + 1) (lsDecodeAt rQ rB rRegBase (offset + 1) m) := by
        simpa using lsBlockAt_seq_right hAt
      obtain ⟨regs', hs2, hvr', hq', hd', hpres'⟩ := lsReaches_decodeAt hB hBsim hBsim_lt hq hb hneQB
        (offset + 1) m c (by omega) hrm hc
        (fun i hi => by have := hdisj (1 + i) (by omega); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
        hvr1 hq1 hb1 hAtR (by omega)
      refine ⟨regs', by rw [show off + (m + 1) = off + 1 + m by omega]; exact lsReaches_trans hs1 hs2,
        hvr', hq', ?_, ?_⟩
      · intro j hj; cases j with
        | zero =>
            rw [Nat.add_zero, hpres' _ hneQD.symm (fun l _ => by omega)]; exact hd0
        | succ j =>
            have := hd' j (by omega); simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
      · intro k hkQ hkD
        rw [hpres' k hkQ (fun j hj => by
          have := hkD (1 + j) (by omega); simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)]
        dsimp [rg1]; rw [updateReg_ne (by simpa using hkD 0 (by omega)), updateReg_ne hkQ]

/-- Encodes `(rAcc, rRegBase + 0 .. rRegBase + m - 1)` in Horner order into `rAcc := origAcc * Bsim^m + encodeRegs`. -/
def lsEncodeAt (rAcc rB rRegBase : Nat) : Nat → List LSInstr
  | 0 => []
  | m + 1 => lsSeq (lsSeq [.mul rAcc rAcc rB 1] [.add rAcc rAcc (rRegBase + m) 1]) (lsEncodeAt rAcc rB rRegBase m)

/-- Length of `lsEncodeAt`. -/
@[simp] theorem lsEncodeAt_length (rAcc rB rRegBase m : Nat) :
    (lsEncodeAt rAcc rB rRegBase m).length = 2 * m := by
  induction m with | zero => rfl | succ m ih => simp [lsEncodeAt, lsSeq_length, ih]; omega

/-- Validity of `lsEncodeAt`. -/
theorem lsBlockValid_encodeAt {r base rAcc rB rRegBase : Nat} (ha : rAcc < r) (hb : rB < r) (hpA : base ≤ rAcc) :
    ∀ m, rRegBase + m ≤ r → LSBlockValid r base (lsEncodeAt rAcc rB rRegBase m)
  | 0, _ => fun _ h => by cases h
  | m + 1, hr =>
      lsBlockValid_seq
        (lsBlockValid_seq
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, ha, hb], rfl,
            by simp [LSInstr.preservesBelow, hpA]⟩)
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, ha]; omega, rfl,
            by simp [LSInstr.preservesBelow, hpA]⟩))
        (lsBlockValid_encodeAt ha hb hpA m (by omega))

/-- Specification of `lsEncodeAt`: computes `regs rAcc * Bsim^m + encodeRegs Bsim m (fun j => regs (rRegBase + j))`. -/
theorem lsReaches_encodeAt {P : List LSInstr} {r B Bsim off rAcc rB rRegBase : Nat} {x : Word}
    (hB : 0 < B) (hBsim : 0 < Bsim) (ha : rAcc < r) (hb : rB < r) (hneAB : rAcc ≠ rB) :
    ∀ (m : Nat) {regs : Nat → Nat},
      rRegBase + m ≤ r → (∀ j < m, rAcc ≠ rRegBase + j ∧ regs (rRegBase + j) < Bsim) →
      ValidRegs B r regs → regs rB = Bsim →
      regs rAcc * Bsim ^ m + encodeRegs Bsim m (fun j => regs (rRegBase + j)) < B →
      LSBlockAt P off (lsEncodeAt rAcc rB rRegBase m) → off + 2 * m < P.length →
      ∃ regs', LSReaches P r B x off regs (off + 2 * m) regs' ∧ ValidRegs B r regs' ∧
        regs' rAcc = regs rAcc * Bsim ^ m + encodeRegs Bsim m (fun j => regs (rRegBase + j)) ∧
        ∀ k, k ≠ rAcc → regs' k = regs k
  | 0, regs, _, _, hvr, _, _, _, _ => by
      exact ⟨regs, by simpa using lsReaches_refl _ _ _ _ _ _, hvr, by simp [encodeRegs], fun _ _ => rfl⟩
  | m + 1, regs, hm, hreg, hvr, hbval, hlt, hAt, hEx => by
      have hrm : rRegBase + m < r := by omega
      have hneAm : rAcc ≠ rRegBase + m := (hreg m (by omega)).1
      have hm_lt : regs (rRegBase + m) < Bsim := (hreg m (by omega)).2
      have hmul_lt : regs rAcc * Bsim < B := by
        have h1 : regs rAcc * Bsim ≤ regs rAcc * Bsim ^ (m + 1) :=
          Nat.mul_le_mul_left _ (by rw [Nat.pow_succ']; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hBsim))
        omega
      have hstep1_lt : regs rAcc * Bsim + regs (rRegBase + m) < B := by
        have hpos : 1 ≤ Bsim ^ m := Nat.pow_pos hBsim
        have h1 : regs rAcc * Bsim + regs (rRegBase + m) ≤ (regs rAcc * Bsim + regs (rRegBase + m)) * Bsim ^ m :=
          Nat.le_mul_of_pos_right _ hpos
        rw [Nat.add_mul, Nat.mul_assoc] at h1
        have h2 : regs (rRegBase + m) ≤ regs (rRegBase + m) * Bsim ^ m := Nat.le_mul_of_pos_right _ hpos
        have hlt' := hlt
        dsimp only [encodeRegs] at hlt'
        rw [Nat.mod_eq_of_lt hm_lt, Nat.pow_succ'] at hlt'
        omega
      have hs1 := lsReaches_mul (r := r) (B := B) (x := x) (regs := regs)
        (lsBlockAt_seq_left (lsBlockAt_seq_left hAt)) (by omega)
      let rg1 := updateReg r B regs rAcc (regs rAcc * regs rB)
      have hA_add := lsBlockAt_seq_right (lsBlockAt_seq_left hAt); rw [List.length_singleton] at hA_add
      have hs2 := lsReaches_add (r := r) (B := B) (x := x) (regs := rg1) hA_add (by omega)
      let rg2 := updateReg r B rg1 rAcc (rg1 rAcc + rg1 (rRegBase + m))
      have hrg2_a : rg2 rAcc = regs rAcc * Bsim + regs (rRegBase + m) := by
        dsimp [rg2, rg1]; rw [updateReg_same ha, updateReg_same ha, updateReg_ne hneAm.symm, hbval,
          Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hstep1_lt]
      have hrg2_ne : ∀ k, k ≠ rAcc → rg2 k = regs k := fun k hk => by
        dsimp [rg2, rg1]; rw [updateReg_ne hk, updateReg_ne hk]
      have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB (validRegs_updateReg hB hvr _ _) _ _
      have hrec_lt : rg2 rAcc * Bsim ^ m + encodeRegs Bsim m (fun j => rg2 (rRegBase + j)) < B := by
        have heq : encodeRegs Bsim m (fun j => rg2 (rRegBase + j)) = encodeRegs Bsim m (fun j => regs (rRegBase + j)) :=
          encodeRegs_congr Bsim m fun j hj => hrg2_ne _ (hreg j (by omega)).1.symm
        rw [hrg2_a, heq, Nat.add_mul, Nat.mul_assoc]
        have hlt' := hlt
        dsimp only [encodeRegs] at hlt'
        rw [Nat.mod_eq_of_lt hm_lt, Nat.pow_succ'] at hlt'
        omega
      have hAtR : LSBlockAt P (off + 2) (lsEncodeAt rAcc rB rRegBase m) := by
        simpa [lsSeq_length] using lsBlockAt_seq_right hAt
      obtain ⟨regs', hs3, hvr', hacc', hpres'⟩ := lsReaches_encodeAt hB hBsim ha hb hneAB m (by omega)
        (fun j hj => ⟨(hreg j (by omega)).1, by rw [hrg2_ne _ (hreg j (by omega)).1.symm]; exact (hreg j (by omega)).2⟩)
        hvr2 (by rw [hrg2_ne _ hneAB.symm, hbval]) hrec_lt hAtR (by omega)
      refine ⟨regs', ?_, hvr', ?_, fun k hk => (hpres' k hk).trans (hrg2_ne k hk)⟩
      · have h12 := lsReaches_trans hs1 hs2
        rw [show off + 2 * (m + 1) = off + 2 + 2 * m by omega]
        exact lsReaches_trans (by simpa using h12) hs3
      · have heq : encodeRegs Bsim m (fun j => rg2 (rRegBase + j)) = encodeRegs Bsim m (fun j => regs (rRegBase + j)) :=
          encodeRegs_congr Bsim m fun j hj => hrg2_ne _ (hreg j (by omega)).1.symm
        rw [hacc', hrg2_a, heq, Nat.add_mul, Nat.mul_assoc]
        dsimp only [encodeRegs]; rw [Nat.mod_eq_of_lt hm_lt, Nat.pow_succ']; omega

end PNP.VLVNLSecondOrder
